module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.TopPrimesEngine
public import Strategy.Proofs.SecondPrimeFourTwentyFirsts
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.OneRestrainedAndTopPrimeCoupling
public import Strategy.Proofs.RadicalRegimeWorldRecord43_72
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
import Assumptions.Proofs.AcquaahKonyagin
import Assumptions.Proofs.Sylvester
import Strategy.Proofs.OmegaSixComplete
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`Poly` Sub-Cubic Shattering (`8/25 + δ`), Unconditional `4/13` & `2/11`, Fixed-`g` Belyi–Granville, & Global `8/17` Top-Two Product

Formalizes completely in Lean `v4.37.0` (zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`,
zero `native_decide`, zero new global `instance` [`IMP-06`]):

- **Block 1 (`TP-U1` & `TP-U2`)**:
  - `parity_elimination_q_sq_lt_54_t_pow_four`: pure-`ℕ` mod-`r^2` quadratic parity elimination
    `q ^ 2 < 54 * t ^ 4` for ALL `e₀ = 1` Euler generators (no `q % 3` restriction).
  - `alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths`: 100% unconditional
    `4/13` (`P₁(n)^13 < 6561 * n^4`) and `6/13` (`(P.p * q)^13 < 38095 * n^6`) world records
    for ALL `e₀ = 1` OPNs, plus `15/26` radical for `q % 3 = 2`.
- **Block 2 (`TP-U3` & `TP-U5`)**:
  - `odd_perfect_second_prime_pow_eleven_lt`: 100% unconditional `P₂(n)^11 < 1000 * n^2` (`2/11`).
  - `odd_perfect_top_k_and_top_four_prod_pow_72_lt`: unconditional `43/72` top-`k` and top-`4`
    prime product upgrades.
- **Block 3 (`TP-U4`)**:
  - `alpha_one_e0_two_unconditional_subcubic_atlas`: complete unconditional sub-cubic atlas
    for `e₀ = 2` (`f ≤ 1`, `f = 1 ⇒ 3/10`, `f = 0, q₀ ∣ t ⇒ 4/13`, `f = 0, β₂ = 0 ⇒ 8/25`).
- **Block 4 (`TP-ABC1` & `TP-ABC2` — HEADLINE)**:
  - `odd_perfect_largest_prime_sub_cubic_global_zero_poly`: global 0-`Poly` shattering of
    Acquaah–Konyagin's `1/3` barrier (`P₁(n) ≤ C * n^(8/25 + δ)` for EVERY OPN, zero residual pocket).
  - `odd_perfect_largest_prime_33_103_global_zero_poly`: concrete rational `33/103 < 1/3`.
- **Block 5 (`TP-ABC3`)**:
  - `granville_rad_phi5_add_const_of_effective_abc`: 0-`Poly` universal Belyi–Granville
    `q^(3 - δ) < C_g * rad(Φ₅(q) + g)` for ALL `g ≥ 1` via `G_{5,g}(X) = (X^5 + g X)^4`.
  - `top_prime_four_thirteenths_zero_poly_residual_isolation` &
    `top_prime_nine_twentyninths_zero_poly_residual_isolation`.
- **Block 6 (`TP-ABC4` & Anti-Spoof)**:
  - `odd_perfect_top_two_primes_prod_eight_seventeenths_zero_poly`: global 0-`Poly` `8/17`
    shattering of `P₁(n) * P₂(n)`.
  - `descartesSpoof_top_prime_e0_two_filter`: anti-spoof verification on `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Private Helpers (`_zpe`) -/

private theorem m_pos_zpe {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_zpe {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_pow_lt_sigma_zpe {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_prime_pow_one_eq_zpe {q : ℕ} (hq : q.Prime) :
    σ 1 q = q + 1 := by
  rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, add_comm]

private theorem sigma_prime_pow_two_eq_zpe {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_four_eq_zpe {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem two_mul_quad_lt_three_sq_zpe {x : ℕ} (hx : 3 ≤ x) :
    2 * (x ^ 2 + x + 1) < 3 * x ^ 2 := by
  have h1 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  rw [sq]; omega

private theorem two_mul_sigma_lt_three_mul_zpe {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := sigma_one_prime_pow_geom_eq hq k
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [pow_succ'] at hgeom
    omega
  have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : q * (2 * σ 1 (q ^ k)) < q * (3 * q ^ k) := by
    calc
      q * (2 * σ 1 (q ^ k)) = (2 * q) * σ 1 (q ^ k) := by ring
      _ ≤ 3 * (q - 1) * σ 1 (q ^ k) := Nat.mul_le_mul_right _ hq_le
      _ = 3 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 3 * (q * q ^ k) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = q * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_lt_two_mul_zpe {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h := two_mul_sigma_lt_three_mul_zpe hq hq3 k
  omega

private theorem prime_dvd_finset_prod_zpe {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem coprime_prod_prime_pow_zpe (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_zpe (T : Finset ℕ) (f : ℕ → ℕ)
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

private theorem sigma_sq_eq_prod_components_zpe {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ r ∈ M.primeFactors, σ 1 (r ^ (2 * M.factorization r)) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [sigma_one_eq_prod_primeFactors hM2, Nat.primeFactors_pow M (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem thirteen_le_sigma_sq_of_three_le_zpe {B : ℕ} (hB3 : 3 ≤ B) :
    13 ≤ σ 1 (B ^ 2) := by
  have hB2_ne0 : B ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hB_lt_B2 : B < B ^ 2 := by nlinarith
  have hsub : ({1, B, B ^ 2} : Finset ℕ) ⊆ (B ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hB2_ne0⟩
    rcases hd with hd | hd | hd
    · rw [hd]; exact one_dvd _
    · rw [hd]; exact dvd_pow_self B (by decide)
    · rw [hd]
  have hsum_le : ∑ d ∈ ({1, B, B ^ 2} : Finset ℕ), d ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hne1 : (1 : ℕ) ∉ ({B, B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne2 : B ∉ ({B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hsum_le
  have hB2_9 : 9 ≤ B ^ 2 := by nlinarith
  omega

private theorem odd_prime_ge_of_gt_zpe {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a + 2 ≤ b := by
  have := Nat.odd_iff.mp ha
  have := Nat.odd_iff.mp hb
  omega

/-! ### Block 1 (`TP-U1` & `TP-U2`) — Pure-`ℕ` Mod-`r^2` Parity Elimination & Unconditional `4/13` / `6/13` -/

/-- Case 1 (`|S| = 1, a = 1`): proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_sq_case1_zpe {q r B t t_B t_C : ℕ}
    (hr3 : 3 ≤ r) (htB13 : 13 ≤ t_B) (htC1 : 1 ≤ t_C) (ht_eq : t = t_B * t_C)
    (htB_lt : t_B < 2 * B ^ 2)
    (hσr : r ^ 2 + r + 1 = t_C * q ^ 2)
    (hmaster : 2 * B ^ 2 * r ^ 2 < t_B * (r ^ 2 + r + 1) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  have hq2_lt_2r2 : q ^ 2 < 2 * r ^ 2 := by
    have hq2_le : q ^ 2 ≤ t_C * q ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (q ^ 2) htC1
    have hr1_lt : r + 1 < r ^ 2 := by nlinarith
    omega
  have hr2_lt : r ^ 2 < t_B * (r + 1) + 2 * t * q := by
    have hstep : (t_B + 1) * r ^ 2 ≤ 2 * B ^ 2 * r ^ 2 :=
      Nat.mul_le_mul_right (r ^ 2) (by omega)
    have h1 : t_B * r ^ 2 + r ^ 2 = (t_B + 1) * r ^ 2 := by ring
    have h2 : t_B * (r ^ 2 + r + 1) = t_B * r ^ 2 + t_B * (r + 1) := by ring
    omega
  have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
  by_cases hr_le : r ≤ 2 * t_B
  · have hr2_le : r ^ 2 ≤ 4 * t_B ^ 2 := by
      have h := Nat.pow_le_pow_left hr_le 2; linarith
    have htB2_le : t_B ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left htB_le_t 2
    have hq2_8 : q ^ 2 < 8 * t ^ 2 := by omega
    have h8_lt : 8 * t ^ 2 < 54 * t ^ 4 := by
      calc 8 * t ^ 2 < (54 * t ^ 2) * t ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by omega : 8 < 54 * t ^ 2) (by positivity)
        _ = 54 * t ^ 4 := by ring
    exact lt_trans hq2_8 h8_lt
  · have h2tB_lt : 2 * t_B * (r + 1) < r ^ 2 := by
      have h1 : 2 * t_B + 1 ≤ r := by omega
      have h2 : (2 * t_B + 1) * (r + 1) ≤ r * (r + 1) := Nat.mul_le_mul_right (r + 1) h1
      have h3 : (2 * t_B + 1) * (r + 1) = 2 * t_B * (r + 1) + r + 1 := by ring
      have h4 : r * (r + 1) = r ^ 2 + r := by ring
      omega
    have hr2_lt_4tq : r ^ 2 < 4 * t * q := by linarith
    have hq_lt_8t : q < 8 * t := by
      have hmul : q * q < q * (8 * t) := by
        calc q * q = q ^ 2 := by ring
          _ < 2 * r ^ 2 := hq2_lt_2r2
          _ < 2 * (4 * t * q) := Nat.mul_lt_mul_of_pos_left hr2_lt_4tq (by decide)
          _ = q * (8 * t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_64 : q ^ 2 < 64 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_lt_8t (by decide : 2 ≠ 0)
      have hrhs : (8 * t) ^ 2 = 64 * t ^ 2 := by ring
      rwa [hrhs] at h
    have h64_lt : 64 * t ^ 2 < 54 * t ^ 4 := by
      calc 64 * t ^ 2 < (54 * t ^ 2) * t ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by omega : 64 < 54 * t ^ 2) (by positivity)
        _ = 54 * t ^ 4 := by ring
    exact lt_trans hq2_64 h64_lt

/-- Case 2 (`|S| = 1, a ≥ 2`): proves `q ^ 2 < 54 * t ^ 4` sharply using `2 * q ^ 2 < 3 * R`. -/
private theorem parity_sq_case2_zpe {q r a B t t_B t_C : ℕ}
    (hq3 : 3 ≤ q) (hr_pr : r.Prime) (hr_od : Odd r) (hr3 : 3 ≤ r) (ha2 : 2 ≤ a)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (htC1 : 1 ≤ t_C) (ht_eq : t = t_B * t_C)
    (hσr : σ 1 (r ^ (2 * a)) = t_C * q ^ 2)
    (hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a))
    (hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  set R : ℕ := r ^ (2 * a)
  set sig : ℕ := σ 1 R
  set Δ : ℕ := 2 * B ^ 2 * R - t_B * sig
  have hΔ_eq : 2 * B ^ 2 * R = t_B * sig + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom : 1 + (r - 1) * sig = r * R := by
    have h := sigma_one_prime_pow_geom_eq hr_pr (2 * a); rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r - 1) * R + t_B = t_B * r * R + (r - 1) * Δ := by
    calc 2 * B ^ 2 * (r - 1) * R + t_B = (r - 1) * (2 * B ^ 2 * R) + t_B := by ring
      _ = (r - 1) * (t_B * sig + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r - 1) * sig) + (r - 1) * Δ := by ring
      _ = t_B * (r * R) + (r - 1) * Δ := by rw [hgeom]
      _ = t_B * r * R + (r - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r - 1) ≠ t_B * r := by
    intro heq
    have hod : Odd (t_B * r) := htB_od.mul hr_od
    have hev : Even (2 * B ^ 2 * (r - 1)) := ⟨B ^ 2 * (r - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  have h2q2_lt_3R : 2 * q ^ 2 < 3 * R := by
    have hq2_le : q ^ 2 ≤ sig := by
      rw [hσr]; simpa only [one_mul] using Nat.mul_le_mul_right (q ^ 2) htC1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq2_le)
      (two_mul_sigma_lt_three_mul_zpe hr_pr hr3 (2 * a))
  rcases lt_or_gt_of_ne hne with h2A | h2B
  · have hR_lt_tB : R < t_B := by
      have h1 : (2 * B ^ 2 * (r - 1) + 1) * R ≤ t_B * r * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (2 * B ^ 2 * (r - 1) + 1) * R = 2 * B ^ 2 * (r - 1) * R + R := by ring
      have h3 : 0 < (r - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have ht_le_t4 : t ≤ t ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 4)
    omega
  · have hR_lt : R < 2 * r * t * q := by
      have h1 : (t_B * r + 1) * R ≤ 2 * B ^ 2 * (r - 1) * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (t_B * r + 1) * R = t_B * r * R + R := by ring
      have hR_le : R < (r - 1) * Δ := by omega
      calc R < (r - 1) * Δ := hR_le
        _ < (r - 1) * (2 * t * q) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by omega)
        _ < r * (2 * t * q) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
        _ = 2 * r * t * q := by ring
    have hr4_le_R : r ^ 4 ≤ R := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hR3_lt : R ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : R ^ 4 < 16 * r ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hR_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r * t * q) ^ 4 = 16 * r ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hmul : R * R ^ 3 < R * (16 * t ^ 4 * q ^ 4) := by
        calc R * R ^ 3 = R ^ 4 := by ring
          _ < 16 * r ^ 4 * t ^ 4 * q ^ 4 := h4
          _ = r ^ 4 * (16 * t ^ 4 * q ^ 4) := by ring
          _ ≤ R * (16 * t ^ 4 * q ^ 4) := Nat.mul_le_mul_right _ hr4_le_R
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h6 : 8 * q ^ 6 < 27 * R ^ 3 := by
      have h := Nat.pow_lt_pow_left h2q2_lt_3R (by decide : 3 ≠ 0)
      have hlhs : (2 * q ^ 2) ^ 3 = 8 * q ^ 6 := by ring
      have hrhs : (3 * R) ^ 3 = 27 * R ^ 3 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (8 * q ^ 4) * q ^ 2 < (8 * q ^ 4) * (54 * t ^ 4) := by
      calc (8 * q ^ 4) * q ^ 2 = 8 * q ^ 6 := by ring
        _ < 27 * R ^ 3 := h6
        _ < 27 * (16 * t ^ 4 * q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
        _ = (8 * q ^ 4) * (54 * t ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Case 3 (`|S| = 2, a₁ = a₂ = 1`, ordered `r₁ < r₂`): proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_sq_case3_ordered_zpe {q r₁ r₂ B t t_B t₁ t₂ : ℕ}
    (hr1_3 : 3 ≤ r₁) (hr1_od : Odd r₁) (hr2_od : Odd r₂) (hr12 : r₁ < r₂)
    (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂) (ht2_od : Odd t₂)
    (ht_eq : t = t_B * t₁ * t₂) (htB_lt : t_B < 2 * B ^ 2)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = t₁ * q) (hσ2 : r₂ ^ 2 + r₂ + 1 = t₂ * q)
    (hmaster : 2 * B ^ 2 * r₁ ^ 2 * r₂ ^ 2 <
      t_B * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  have hr12_2 : r₁ + 2 ≤ r₂ := odd_prime_ge_of_gt_zpe hr1_od hr2_od hr12
  have hr2_5 : 5 ≤ r₂ := by omega
  have hpoly : r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1) <
      3 * r₁ * r₂ ^ 2 := by
    have hpart1 : r₁ ^ 2 * (r₂ + 1) < r₁ * r₂ ^ 2 := by
      have h1 : r₁ * (r₂ + 1) < r₂ ^ 2 := by nlinarith
      calc r₁ ^ 2 * (r₂ + 1) = r₁ * (r₁ * (r₂ + 1)) := by ring
        _ < r₁ * r₂ ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have hpart2 : (r₁ + 1) * (r₂ + 1) < (r₁ - 1) * r₂ ^ 2 := by
      have h1 : r₁ + 1 ≤ 2 * (r₁ - 1) := by omega
      have h2 : 2 * (r₂ + 1) < r₂ ^ 2 := by nlinarith
      calc (r₁ + 1) * (r₂ + 1) ≤ (2 * (r₁ - 1)) * (r₂ + 1) := Nat.mul_le_mul_right _ h1
        _ = (r₁ - 1) * (2 * (r₂ + 1)) := by ring
        _ < (r₁ - 1) * r₂ ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have hsum : r₂ ^ 2 * (r₁ + 1) + (r₁ - 1) * r₂ ^ 2 = 2 * r₁ * r₂ ^ 2 := by
      have hr1_sub : (r₁ - 1) + (r₁ + 1) = 2 * r₁ := by omega
      calc r₂ ^ 2 * (r₁ + 1) + (r₁ - 1) * r₂ ^ 2 = ((r₁ - 1) + (r₁ + 1)) * r₂ ^ 2 := by ring
        _ = 2 * r₁ * r₂ ^ 2 := by rw [hr1_sub]
    linarith
  have hmain_lt : r₁ ^ 2 * r₂ ^ 2 < 3 * t_B * r₁ * r₂ ^ 2 + 2 * t * q := by
    have hstep : (t_B + 1) * (r₁ ^ 2 * r₂ ^ 2) ≤ 2 * B ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
      have h := Nat.mul_le_mul_right (r₁ ^ 2 * r₂ ^ 2) (by omega : t_B + 1 ≤ 2 * B ^ 2)
      linarith
    have hexp : t_B * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) =
        t_B * r₁ ^ 2 * r₂ ^ 2 +
          t_B * (r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1)) := by ring
    have hmul : t_B * (r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1)) <
        t_B * (3 * r₁ * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
    have h1 : (t_B + 1) * (r₁ ^ 2 * r₂ ^ 2) = t_B * r₁ ^ 2 * r₂ ^ 2 + r₁ ^ 2 * r₂ ^ 2 := by ring
    have h2 : t_B * (3 * r₁ * r₂ ^ 2) = 3 * t_B * r₁ * r₂ ^ 2 := by ring
    omega
  by_cases hr1_le : r₁ ≤ 6 * t_B
  · -- Since `r₁ < r₂`, `q ≤ t₁ * q < t₂ * q` ⇒ `2 ≤ t₂`, and `Odd t₂` ⇒ `3 ≤ t₂` ⇒ `3 * t_B ≤ t`.
    have ht2_gt1 : 1 < t₂ := by
      have hlt_sq : r₁ ^ 2 + r₁ + 1 < r₂ ^ 2 + r₂ + 1 := by nlinarith
      have h1 : 1 * q ≤ t₁ * q := Nat.mul_le_mul_right q ht1_1
      have h2 : 1 * q < t₂ * q := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have ht2_3 : 3 ≤ t₂ := by have := Nat.odd_iff.mp ht2_od; omega
    have h3tB_le_t : 3 * t_B ≤ t := by
      rw [ht_eq]
      calc 3 * t_B = t_B * 1 * 3 := by ring
        _ ≤ t_B * t₁ * t₂ := Nat.mul_le_mul (Nat.mul_le_mul_left t_B ht1_1) ht2_3
    have h2q_lt : 2 * q < 108 * t_B ^ 2 := by
      have hq_le : q ≤ r₁ ^ 2 + r₁ + 1 := by
        rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
      have h2r : 2 * (r₁ ^ 2 + r₁ + 1) < 3 * r₁ ^ 2 := two_mul_quad_lt_three_sq_zpe hr1_3
      have hr2_le : r₁ ^ 2 ≤ 36 * t_B ^ 2 := by
        have h := Nat.pow_le_pow_left hr1_le 2; linarith
      omega
    have hq_lt : q < 54 * t_B ^ 2 := by omega
    have hq2_lt : q ^ 2 < 2916 * t_B ^ 4 := by
      have h := Nat.pow_lt_pow_left hq_lt (by decide : 2 ≠ 0)
      have hrhs : (54 * t_B ^ 2) ^ 2 = 2916 * t_B ^ 4 := by ring
      rwa [hrhs] at h
    have h4374 : 54 * (3 * t_B) ^ 4 ≤ 54 * t ^ 4 :=
      Nat.mul_le_mul_left 54 (Nat.pow_le_pow_left h3tB_le_t 4)
    have hid : 54 * (3 * t_B) ^ 4 = 4374 * t_B ^ 4 := by ring
    omega
  · have h6tB_lt : 6 * t_B * r₁ * r₂ ^ 2 < r₁ ^ 2 * r₂ ^ 2 := by
      have h1 : 6 * t_B < r₁ := by omega
      have h2 : (6 * t_B) * (r₁ * r₂ ^ 2) < r₁ * (r₁ * r₂ ^ 2) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by omega) (pow_pos (by omega) 2))
      linarith
    have hr12_lt : r₁ ^ 2 * r₂ ^ 2 < 4 * t * q := by linarith
    have hq_lt_16t : q < 16 * t := by
      have hq1_lt : q < 2 * r₁ ^ 2 := by
        have h1 : q ≤ t₁ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
        have h2 : r₁ + 1 < r₁ ^ 2 := by nlinarith
        omega
      have hq2_lt : q < 2 * r₂ ^ 2 := by
        have h1 : q ≤ t₂ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht2_1
        have h2 : r₂ + 1 < r₂ ^ 2 := by nlinarith
        omega
      have hmul : q * q < q * (16 * t) := by
        calc q * q < (2 * r₁ ^ 2) * (2 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq1_lt hq2_lt
          _ = 4 * (r₁ ^ 2 * r₂ ^ 2) := by ring
          _ < 4 * (4 * t * q) := Nat.mul_lt_mul_of_pos_left hr12_lt (by decide)
          _ = q * (16 * t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_256 : q ^ 2 < 256 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_lt_16t (by decide : 2 ≠ 0)
      have hrhs : (16 * t) ^ 2 = 256 * t ^ 2 := by ring
      rwa [hrhs] at h
    have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
    have h256_lt : 256 * t ^ 2 < 54 * t ^ 4 := by
      calc 256 * t ^ 2 < (54 * t ^ 2) * t ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by omega : 256 < 54 * t ^ 2) (by positivity)
        _ = 54 * t ^ 4 := by ring
    exact lt_trans hq2_256 h256_lt

/-- Helper for Case 5A: given `R₁ < 2 * t_B * r₂` and `2 ≤ a₂`, proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_sq_case5A_step_zpe {q r₁ a₁ r₂ a₂ t t_B t₁ t₂ : ℕ}
    (hr1_pr : r₁.Prime) (hr1_3 : 3 ≤ r₁) (hr2_pr : r₂.Prime) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂) (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hR1_lt : r₁ ^ (2 * a₁) < 2 * t_B * r₂) :
    q ^ 2 < 54 * t ^ 4 := by
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  have hR1_4 : R₁ ^ 4 < 16 * t_B ^ 4 * t₂ * q := by
    have h4 : R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left hR1_lt (by decide : 4 ≠ 0)
      have hrhs : (2 * t_B * r₂) ^ 4 = 16 * t_B ^ 4 * r₂ ^ 4 := by ring
      rwa [hrhs] at h
    have hr2_4_lt : r₂ ^ 4 < t₂ * q := by
      rw [← hσ2]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
        (prime_pow_lt_sigma_zpe hr2_pr (by omega))
    calc R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := h4
      _ < 16 * t_B ^ 4 * (t₂ * q) := Nat.mul_lt_mul_of_pos_left hr2_4_lt (by positivity)
      _ = 16 * t_B ^ 4 * t₂ * q := by ring
  have h2q_lt : 2 * q < 3 * R₁ := by
    have hq_le : q ≤ σ 1 R₁ := by
      rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le)
      (two_mul_sigma_lt_three_mul_zpe hr1_pr hr1_3 (2 * a₁))
  have hq3_lt : q ^ 3 < 81 * t_B ^ 4 * t₂ := by
    have h4 : 16 * q ^ 4 < 81 * R₁ ^ 4 := by
      have h := Nat.pow_lt_pow_left h2q_lt (by decide : 4 ≠ 0)
      have hlhs : (2 * q) ^ 4 = 16 * q ^ 4 := by ring
      have hrhs : (3 * R₁) ^ 4 = 81 * R₁ ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (16 * q) * q ^ 3 < (16 * q) * (81 * t_B ^ 4 * t₂) := by
      calc (16 * q) * q ^ 3 = 16 * q ^ 4 := by ring
        _ < 81 * R₁ ^ 4 := h4
        _ < 81 * (16 * t_B ^ 4 * t₂ * q) := Nat.mul_lt_mul_of_pos_left hR1_4 (by decide)
        _ = (16 * q) * (81 * t_B ^ 4 * t₂) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq3_t5 : q ^ 3 < 81 * t ^ 5 := by
    have hle : t_B ^ 4 * t₂ ≤ t ^ 5 := by
      rw [ht_eq]
      have h1 : 1 ≤ t_B * t₁ ^ 5 * t₂ ^ 4 :=
        Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos ht1_1 5)) (pow_pos ht2_1 4)
      calc t_B ^ 4 * t₂ = (t_B ^ 4 * t₂) * 1 := (mul_one _).symm
        _ ≤ (t_B ^ 4 * t₂) * (t_B * t₁ ^ 5 * t₂ ^ 4) := Nat.mul_le_mul_left _ h1
        _ = (t_B * t₁ * t₂) ^ 5 := by ring
    calc q ^ 3 < 81 * (t_B ^ 4 * t₂) := by linarith
      _ ≤ 81 * t ^ 5 := Nat.mul_le_mul_left 81 hle
  have hq6_lt : (q ^ 2) ^ 3 < (54 * t ^ 4) ^ 3 := by
    have hsq : q ^ 6 < 6561 * t ^ 10 := by
      have h := Nat.pow_lt_pow_left hq3_t5 (by decide : 2 ≠ 0)
      have hlhs : (q ^ 3) ^ 2 = q ^ 6 := by ring
      have hrhs : (81 * t ^ 5) ^ 2 = 6561 * t ^ 10 := by ring
      rwa [hlhs, hrhs] at h
    have ht2 : 6561 < 54 ^ 3 * t ^ 2 := by
      have h13 : 13 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht13 2
      have hnum : 6561 < 54 ^ 3 * 13 ^ 2 := by norm_num
      nlinarith
    calc (q ^ 2) ^ 3 = q ^ 6 := by ring
      _ < 6561 * t ^ 10 := hsq
      _ < (54 ^ 3 * t ^ 2) * t ^ 10 := Nat.mul_lt_mul_of_pos_right ht2 (pow_pos (by omega) 10)
      _ = (54 * t ^ 4) ^ 3 := by ring
  by_contra hge
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3) hq6_lt

/-- Case 5 (`|S| = 2, a₁ ≥ 2, a₂ ≥ 2`): proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_sq_case5_zpe {q r₁ a₁ r₂ a₂ B t t_B t₁ t₂ : ℕ}
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂))
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set R₂ : ℕ := r₂ ^ (2 * a₂)
  set sig₁ : ℕ := σ 1 R₁
  set sig₂ : ℕ := σ 1 R₂
  set Δ : ℕ := 2 * B ^ 2 * R₁ * R₂ - t_B * sig₁ * sig₂
  have hΔ_eq : 2 * B ^ 2 * R₁ * R₂ = t_B * sig₁ * sig₂ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom1 : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁); rwa [pow_succ'] at h
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂); rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
      t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) =
      t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by
    calc 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1)
          = (r₁ - 1) * (r₂ - 1) * (2 * B ^ 2 * R₁ * R₂) +
              t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by ring
      _ = (r₁ - 1) * (r₂ - 1) * (t_B * sig₁ * sig₂ + Δ) +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by rw [hΔ_eq]
      _ = t_B * ((1 + (r₁ - 1) * sig₁) * (1 + (r₂ - 1) * sig₂)) +
            (r₁ - 1) * (r₂ - 1) * Δ := by ring
      _ = t_B * ((r₁ * R₁) * (r₂ * R₂)) + (r₁ - 1) * (r₂ - 1) * Δ := by rw [hgeom1, hgeom2]
      _ = t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) ≠ t_B * r₁ * r₂ := by
    intro heq
    have hod : Odd (t_B * r₁ * r₂) := (htB_od.mul hr1_od).mul hr2_od
    have hev : Even (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) := ⟨B ^ 2 * (r₁ - 1) * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with h5A | h5B
  · have hR1R2_lt : R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) ≤
          (t_B * r₁ * r₂) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (t_B * r₁ * r₂) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ := by ring
      have h4 : 0 < (r₁ - 1) * (r₂ - 1) * Δ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hΔ_pos
      have hstep : R₁ * R₂ < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by omega
      have hsum_lt : (r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1 < r₁ * R₁ + r₂ * R₂ := by omega
      exact lt_trans hstep (Nat.mul_lt_mul_of_pos_left hsum_lt (by omega))
    rcases le_total (r₁ * R₁) (r₂ * R₂) with hle | hle
    · have hR1_lt : R₁ < 2 * t_B * r₂ := by
        have hmul : R₂ * R₁ < R₂ * (2 * t_B * r₂) := by
          calc R₂ * R₁ = R₁ * R₂ := by ring
            _ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₂ * R₂)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₂ * (2 * t_B * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_sq_case5A_step_zpe hr1_pr hr1_3 hr2_pr ha2_2 htB13 ht1_1 ht2_1
        ht_eq hσ1 hσ2 hR1_lt
    · have hR2_lt : R₂ < 2 * t_B * r₁ := by
        have hmul : R₁ * R₂ < R₁ * (2 * t_B * r₁) := by
          calc R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₁ * R₁)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₁ * (2 * t_B * r₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_sq_case5A_step_zpe hr2_pr hr2_3 hr1_pr ha1_2 htB13 ht2_1 ht1_1
        (by rw [ht_eq]; ring) hσ2 hσ1 hR2_lt
  · have hR1R2_lt : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * (2 * t * q) := by
      have h1 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) ≤
          (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) :=
        Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ := by ring
      have hpos : 0 < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) :=
        Nat.mul_pos (by omega) (by omega)
      have hstep : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * Δ := by omega
      exact lt_trans hstep
        (Nat.mul_lt_mul_of_pos_left hΔ_lt (Nat.mul_pos (by omega) (by omega)))
    have hsig_lt : sig₁ * sig₂ < 2 * r₁ * r₂ * t * q := by
      have hmul : ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂) <
          ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by
        calc ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂)
              = ((r₁ - 1) * sig₁) * ((r₂ - 1) * sig₂) := by ring
          _ < (r₁ * R₁) * (r₂ * R₂) := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          _ = (r₁ * r₂) * (R₁ * R₂) := by ring
          _ < (r₁ * r₂) * ((r₁ - 1) * (r₂ - 1) * (2 * t * q)) :=
              Nat.mul_lt_mul_of_pos_left hR1R2_lt (Nat.mul_pos hr1_pr.pos hr2_pr.pos)
          _ = ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsig3_lt : (sig₁ * sig₂) ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : (sig₁ * sig₂) ^ 4 < 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r₁ * r₂ * t * q) ^ 4 = 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hr1_4_lt : r₁ ^ 4 < sig₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
          (prime_pow_lt_sigma_zpe hr1_pr (by omega))
      have hr2_4_lt : r₂ ^ 4 < sig₂ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
          (prime_pow_lt_sigma_zpe hr2_pr (by omega))
      have hprod_lt : r₁ ^ 4 * r₂ ^ 4 < sig₁ * sig₂ :=
        Nat.mul_lt_mul_of_lt_of_lt hr1_4_lt hr2_4_lt
      have hmul : (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) := by
        have ht_pos : 0 < t := by
          rw [ht_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) ht1_1) ht2_1
        have hq_pos : 0 < q := by
          have hσ1_pos : 0 < sig₁ := lt_of_le_of_lt (Nat.zero_le _) (prime_pow_lt_sigma_zpe hr1_pr (by omega))
          rw [hσ1] at hσ1_pos
          exact Nat.pos_of_mul_pos_left hσ1_pos
        calc (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 = (sig₁ * sig₂) ^ 4 := by ring
          _ < (r₁ ^ 4 * r₂ ^ 4) * (16 * t ^ 4 * q ^ 4) := by linarith
          _ < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hprod_lt
                (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos ht_pos 4)) (pow_pos hq_pos 4))
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_le : q ^ 2 ≤ sig₁ * sig₂ := by
      rw [hσ1, hσ2]
      have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
      have h2 : 1 * q ^ 2 ≤ (t₁ * t₂) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h1
      linarith
    have hq2_lt : q ^ 2 < 16 * t ^ 4 := by
      have hmul : q ^ 4 * q ^ 2 < q ^ 4 * (16 * t ^ 4) := by
        calc q ^ 4 * q ^ 2 = (q ^ 2) ^ 3 := by ring
          _ ≤ (sig₁ * sig₂) ^ 3 := Nat.pow_le_pow_left hq2_le 3
          _ < 16 * t ^ 4 * q ^ 4 := hsig3_lt
          _ = q ^ 4 * (16 * t ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega

/-- Pure-`ℕ` mod-`r^2` quadratic elimination helper when `r ^ 2 ∣ h` (`p = 2 * w * r^2 - 1`),
`p * k = q^2 + q + 1`, `r^2 + r + 1 = t_r * q`, with Oracle-1's `t_r = 1` vs `3 ≤ t_r` split:
gives `q ^ 2 < 54 * t ^ 4`. -/
private theorem mod_r_sq_dvd_h_bound_zpe {p q r k t t_r w : ℕ}
    (hr3 : 3 ≤ r) (_hk1 : 1 ≤ k) (ht13 : 13 ≤ t) (htr1 : 1 ≤ t_r) (htr_od : Odd t_r)
    (htr_le : t_r ≤ t) (hw1 : 1 ≤ w)
    (hp_eq : p + 1 = 2 * w * r ^ 2)
    (hpk : p * k = q ^ 2 + q + 1)
    (hσr : r ^ 2 + r + 1 = t_r * q) :
    q ^ 2 < 54 * t ^ 4 := by
  -- Identity over `ℤ`: `(2*w*r^2 - 1)*(k*t_r^2) = (r^2+r+1)^2 + t_r*(r^2+r+1) + t_r^2`.
  have hkt_eq : (2 * w * r ^ 2 - 1) * (k * t_r ^ 2) =
      (r ^ 2 + r + 1) ^ 2 + t_r * (r ^ 2 + r + 1) + t_r ^ 2 := by
    have hp_sub : p = 2 * w * r ^ 2 - 1 := by omega
    rw [← hp_sub]
    calc p * (k * t_r ^ 2) = (p * k) * t_r ^ 2 := by ring
      _ = (q ^ 2 + q + 1) * t_r ^ 2 := by rw [hpk]
      _ = (t_r * q) ^ 2 + t_r * (t_r * q) + t_r ^ 2 := by ring
      _ = (r ^ 2 + r + 1) ^ 2 + t_r * (r ^ 2 + r + 1) + t_r ^ 2 := by rw [← hσr]
  have h2wr2_ge1 : 1 ≤ 2 * w * r ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) hw1) (pow_pos (by omega) 2)
  have hr2_dvd : r ^ 2 ∣ k * t_r ^ 2 + (t_r + 2) * r + (t_r ^ 2 + t_r + 1) := by
    have hid : 2 * w * (k * t_r ^ 2) * r ^ 2 =
        r ^ 2 * (r ^ 2 + 2 * r + t_r + 3) + (k * t_r ^ 2 + (t_r + 2) * r + (t_r ^ 2 + t_r + 1)) := by
      zify [h2wr2_ge1] at hkt_eq ⊢
      linarith
    exact (Nat.dvd_add_right (dvd_mul_right (r ^ 2) _)).mp
      ⟨2 * w * (k * t_r ^ 2), by rw [← hid]; ring⟩
  obtain ⟨A, hA_eq⟩ := hr2_dvd
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hp
    · rw [mul_zero] at hA_eq; omega
    · exact hp
  -- Exact quotient identity over `ℤ` (verified by SymPy in `audit_o1.py`):
  -- `(2*w*A - 1)*r^2 - A = (2*w*(t_r+2) + 2)*r + 2*w*(t_r^2+t_r+1) + t_r + 3`.
  have hquot : ((2 * (w : ℤ) * (A : ℤ) - 1) * (r : ℤ) ^ 2 - (A : ℤ)) =
      (2 * (w : ℤ) * ((t_r : ℤ) + 2) + 2) * (r : ℤ) +
        2 * (w : ℤ) * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) + (t_r : ℤ) + 3 := by
    have hktZ : (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) * ((k : ℤ) * (t_r : ℤ) ^ 2) =
        ((r : ℤ) ^ 2 + (r : ℤ) + 1) ^ 2 + (t_r : ℤ) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) + (t_r : ℤ) ^ 2 := by
      zify [h2wr2_ge1] at hkt_eq; exact hkt_eq
    have hAZ : (k : ℤ) * (t_r : ℤ) ^ 2 =
        (r : ℤ) ^ 2 * (A : ℤ) - ((t_r : ℤ) + 2) * (r : ℤ) - ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) := by
      have h := congrArg (Nat.cast (R := ℤ)) hA_eq
      push_cast at h; linarith
    have hmul : (r : ℤ) ^ 2 * (((2 * (w : ℤ) * (A : ℤ) - 1) * (r : ℤ) ^ 2 - (A : ℤ)) -
        ((2 * (w : ℤ) * ((t_r : ℤ) + 2) + 2) * (r : ℤ) +
          2 * (w : ℤ) * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) + (t_r : ℤ) + 3)) = 0 := by
      linear_combination hktZ - (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) * hAZ
    have hr2_ne : ((r : ℤ) ^ 2) ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp hmul).resolve_left hr2_ne
    linarith
  -- Since `A ≥ 1`, `(A - 1) * (2*w*r^2 - 1) ≥ 0`, giving the `A = 1` lower bound:
  have hmain_Z : (w : ℤ) * (2 * (r : ℤ) ^ 2 - 2 * ((t_r : ℤ) + 2) * (r : ℤ) -
      2 * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1)) ≤ (r : ℤ) ^ 2 + 2 * (r : ℤ) + (t_r : ℤ) + 4 := by
    have hnonneg : (0 : ℤ) ≤ ((A : ℤ) - 1) * (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) := by
      have hA_sub : (0 : ℤ) ≤ (A : ℤ) - 1 := by omega
      have h2wr2 : (1 : ℤ) ≤ 2 * (w : ℤ) * (r : ℤ) ^ 2 := by nlinarith
      exact mul_nonneg hA_sub (by linarith)
    linarith
  have hquad_Z : (r : ℤ) ^ 2 ≤ (2 * (t_r : ℤ) + 6) * (r : ℤ) + 2 * (t_r : ℤ) ^ 2 + 3 * (t_r : ℤ) + 6 := by
    by_contra hgt
    push Not at hgt
    have hpos : (r : ℤ) ^ 2 + 2 * (r : ℤ) + (t_r : ℤ) + 4 <
        2 * (r : ℤ) ^ 2 - 2 * ((t_r : ℤ) + 2) * (r : ℤ) - 2 * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) := by
      linarith
    have hw_ge : (1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw1
    have hpos2 : (0 : ℤ) < 2 * (r : ℤ) ^ 2 - 2 * ((t_r : ℤ) + 2) * (r : ℤ) -
        2 * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) := by
      have : (0 : ℤ) ≤ (r : ℤ) ^ 2 + 2 * (r : ℤ) + (t_r : ℤ) + 4 := by positivity
      linarith
    have hmul : 1 * (2 * (r : ℤ) ^ 2 - 2 * ((t_r : ℤ) + 2) * (r : ℤ) -
        2 * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1)) ≤
        (w : ℤ) * (2 * (r : ℤ) ^ 2 - 2 * ((t_r : ℤ) + 2) * (r : ℤ) -
          2 * ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_right hw_ge hpos2.le
    linarith
  -- Oracle-1 split: `t_r = 1` (`r ≤ 9 ⇒ q ≤ 91`) vs `3 ≤ t_r` (`r < 5 * t_r ⇒ q < 27 * t_r`).
  by_cases htr_eq1 : t_r = 1
  · subst htr_eq1
    norm_num at hquad_Z
    have hr_le9 : r ≤ 9 := by
      by_contra h10
      have hr10 : (10 : ℤ) ≤ (r : ℤ) := by omega
      nlinarith
    have hq_le91 : q ≤ 91 := by
      have hr2 : r ^ 2 ≤ 81 := by nlinarith
      omega
    have ht4 : 13 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht13 4
    have hnum : 91 ^ 2 < 54 * 13 ^ 4 := by norm_num
    nlinarith
  · have htr3 : 3 ≤ t_r := by have := Nat.odd_iff.mp htr_od; omega
    have hr_lt : r < 5 * t_r := by
      by_contra hge
      have h5 : 5 * (t_r : ℤ) ≤ (r : ℤ) := by omega
      have h3 : (3 : ℤ) ≤ (t_r : ℤ) := by exact_mod_cast htr3
      nlinarith
    have hq_lt : q < 27 * t_r := by
      have h1 : t_r * q < t_r * (27 * t_r) := by
        rw [← hσr]
        have hr2_lt : r ^ 2 < 25 * t_r ^ 2 := by
          have h := Nat.pow_lt_pow_left hr_lt (by decide : 2 ≠ 0)
          have hrhs : (5 * t_r) ^ 2 = 25 * t_r ^ 2 := by ring
          rwa [hrhs] at h
        have h2 : 5 * t_r + 1 < 2 * t_r ^ 2 := by nlinarith
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left h1
    have hq_27t : q < 27 * t := lt_of_lt_of_le hq_lt (Nat.mul_le_mul_left 27 htr_le)
    have hq2_729 : q ^ 2 < 729 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_27t (by decide : 2 ≠ 0)
      have hrhs : (27 * t) ^ 2 = 729 * t ^ 2 := by ring
      rwa [hrhs] at h
    have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
    calc q ^ 2 < 729 * t ^ 2 := hq2_729
      _ < (54 * t ^ 2) * t ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by omega : 729 < 54 * t ^ 2) (by positivity)
      _ = 54 * t ^ 4 := by ring

/-- Pure-`ℕ` mod-`r^2` elimination when `r ^ 2 ∣ k`: gives `q ^ 2 < 54 * t ^ 4`. -/
private theorem mod_r_sq_dvd_k_bound_zpe {p q r k t t_r : ℕ}
    (hr3 : 3 ≤ r) (ht13 : 13 ≤ t) (htr1 : 1 ≤ t_r) (htr_od : Odd t_r) (htr_le : t_r ≤ t)
    (hpk : p * k = q ^ 2 + q + 1) (hσr : r ^ 2 + r + 1 = t_r * q) (hr2_k : r ^ 2 ∣ k) :
    q ^ 2 < 54 * t ^ 4 := by
  have hr2_dvd : r ^ 2 ∣ (t_r + 2) * r + (t_r ^ 2 + t_r + 1) := by
    have hd1 : r ^ 2 ∣ t_r ^ 2 * (q ^ 2 + q + 1) := by
      rw [← hpk]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr2_k p) (t_r ^ 2)
    have hid : t_r ^ 2 * (q ^ 2 + q + 1) =
        r ^ 2 * (r ^ 2 + 2 * r + t_r + 3) + ((t_r + 2) * r + (t_r ^ 2 + t_r + 1)) := by
      calc t_r ^ 2 * (q ^ 2 + q + 1) = (t_r * q) ^ 2 + t_r * (t_r * q) + t_r ^ 2 := by ring
        _ = (r ^ 2 + r + 1) ^ 2 + t_r * (r ^ 2 + r + 1) + t_r ^ 2 := by rw [← hσr]
        _ = r ^ 2 * (r ^ 2 + 2 * r + t_r + 3) + ((t_r + 2) * r + (t_r ^ 2 + t_r + 1)) := by ring
    rw [hid] at hd1
    exact (Nat.dvd_add_right (dvd_mul_right (r ^ 2) _)).mp hd1
  have hle : r ^ 2 ≤ (t_r + 2) * r + (t_r ^ 2 + t_r + 1) :=
    Nat.le_of_dvd (by positivity) hr2_dvd
  by_cases htr_eq1 : t_r = 1
  · subst htr_eq1
    have hr_le3 : r ≤ 3 := by nlinarith
    have hr_eq3 : r = 3 := by omega
    rw [hr_eq3] at hr2_dvd
    norm_num at hr2_dvd
  · have htr3 : 3 ≤ t_r := by have := Nat.odd_iff.mp htr_od; omega
    have hr_lt : r < 3 * t_r := by
      by_contra hge
      have h3r : 3 * t_r ≤ r := by omega
      have hZ : (r : ℤ) ^ 2 ≤ ((t_r : ℤ) + 2) * (r : ℤ) + ((t_r : ℤ) ^ 2 + (t_r : ℤ) + 1) := by
        exact_mod_cast hle
      nlinarith
    have hq_lt : q < 11 * t_r := by
      have h1 : t_r * q < t_r * (11 * t_r) := by
        rw [← hσr]
        have hr2_lt : r ^ 2 < 9 * t_r ^ 2 := by
          have h := Nat.pow_lt_pow_left hr_lt (by decide : 2 ≠ 0)
          have hrhs : (3 * t_r) ^ 2 = 9 * t_r ^ 2 := by ring
          rwa [hrhs] at h
        have h2 : 3 * t_r + 1 < 2 * t_r ^ 2 := by nlinarith
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left h1
    have hq_11t : q < 11 * t := lt_of_lt_of_le hq_lt (Nat.mul_le_mul_left 11 htr_le)
    have hq2_121 : q ^ 2 < 121 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_11t (by decide : 2 ≠ 0)
      have hrhs : (11 * t) ^ 2 = 121 * t ^ 2 := by ring
      rwa [hrhs] at h
    have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
    calc q ^ 2 < 121 * t ^ 2 := hq2_121
      _ < (54 * t ^ 2) * t ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by omega : 121 < 54 * t ^ 2) (by positivity)
      _ = 54 * t ^ 4 := by ring

/-- Case 4 (`|S| = 2, a₁ ≥ 2, a₂ = 1`): couples sharp Case 4B with mod-`r₂^2` quadratic elimination
to prove `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_sq_case4_zpe {p q r₁ a₁ r₂ B k h t t_B t₁ t₂ : ℕ}
    (hq3 : 3 ≤ q) (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_3 : 3 ≤ r₂)
    (hk1 : 1 ≤ k) (h2h : 2 * h = p + 1) (hpk : p * k = q ^ 2 + q + 1)
    (hr2_dvd_kth : r₂ ^ 2 ∣ k * t * h)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂) (ht2_od : Odd t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : r₂ ^ 2 + r₂ + 1 = t₂ * q)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2)
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2 <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht2_le_t : t₂ ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t_B * t₁ := Nat.mul_pos (by omega) ht1_1
    have h2 : 1 * t₂ ≤ (t_B * t₁) * t₂ := Nat.mul_le_mul_right t₂ h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  -- Subcase 4.0: `r₂ ∣ t` ⇒ `q < 2 * t ^ 2` ⇒ `q ^ 2 < 4 * t ^ 4 < 54 * t ^ 4`.
  by_cases hr2_t : r₂ ∣ t
  · have hr2_le_t : r₂ ≤ t := Nat.le_of_dvd (by omega) hr2_t
    have hq_lt : q < 2 * t ^ 2 := by
      have hq_le : q ≤ r₂ ^ 2 + r₂ + 1 := by
        rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right q ht2_1
      have hr2_sq : r₂ ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hr2_le_t 2
      have hr2_1 : r₂ + 1 < r₂ ^ 2 := by nlinarith
      omega
    have hq2_4 : q ^ 2 < 4 * t ^ 4 := by
      have h := Nat.pow_lt_pow_left hq_lt (by decide : 2 ≠ 0)
      have hrhs : (2 * t ^ 2) ^ 2 = 4 * t ^ 4 := by ring
      rwa [hrhs] at h
    omega
  -- Now `¬ (r₂ ∣ t)`, so `r₂ ^ 2 ∣ k * h`.
  have hr2_kh : r₂ ^ 2 ∣ k * h := by
    have hcop : Nat.Coprime (r₂ ^ 2) t := (hr2_pr.coprime_iff_not_dvd.mpr hr2_t).pow_left 2
    have h1 : r₂ ^ 2 ∣ t * (k * h) := by convert hr2_dvd_kth using 1; ring
    exact hcop.dvd_of_dvd_mul_left h1
  -- Subcase 4.1: `r₂ ^ 2 ∣ h`.
  by_cases hr2_h2 : r₂ ^ 2 ∣ h
  · obtain ⟨w, hw⟩ := hr2_h2
    have hw1 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with rfl | hp
      · rw [mul_zero] at hw; omega
      · exact hp
    exact mod_r_sq_dvd_h_bound_zpe hr2_3 hk1 ht13 ht2_1 ht2_od ht2_le_t hw1
      (by rw [← h2h, hw]; ring) hpk hσ2
  -- Subcase 4.2: `r₂ ^ 2 ∣ k`.
  by_cases hr2_k2 : r₂ ^ 2 ∣ k
  · exact mod_r_sq_dvd_k_bound_zpe hr2_3 ht13 ht2_1 ht2_od ht2_le_t hpk hσ2 hr2_k2
  -- Subcase 4.3: `r₂ ∣ k` (since `r₂ ^ 2 ∣ k * h` and `¬ (r₂ ^ 2 ∣ h)`).
  have hr2_k : r₂ ∣ k := by
    by_contra hnd
    exact hr2_h2 (((hr2_pr.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_left hr2_kh)
  -- Since `r₂ ∣ k ∣ q^2 + q + 1`, we get `r₂ ∣ t₂^2 + t₂ + 1` ⇒ `2 * q < 27 * t₂^3`!
  have hr2_dvd_t2 : r₂ ∣ t₂ ^ 2 + t₂ + 1 := by
    have hd1 : r₂ ∣ t₂ ^ 2 * (q ^ 2 + q + 1) := by
      rw [← hpk]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr2_k p) (t₂ ^ 2)
    have hid : t₂ ^ 2 * (q ^ 2 + q + 1) =
        r₂ * (r₂ ^ 3 + 2 * r₂ ^ 2 + (t₂ + 3) * r₂ + (t₂ + 2)) + (t₂ ^ 2 + t₂ + 1) := by
      calc t₂ ^ 2 * (q ^ 2 + q + 1) = (t₂ * q) ^ 2 + t₂ * (t₂ * q) + t₂ ^ 2 := by ring
        _ = (r₂ ^ 2 + r₂ + 1) ^ 2 + t₂ * (r₂ ^ 2 + r₂ + 1) + t₂ ^ 2 := by rw [← hσ2]
        _ = r₂ * (r₂ ^ 3 + 2 * r₂ ^ 2 + (t₂ + 3) * r₂ + (t₂ + 2)) + (t₂ ^ 2 + t₂ + 1) := by ring
    rw [hid] at hd1
    exact (Nat.dvd_add_right (dvd_mul_right r₂ _)).mp hd1
  have hr2_le_3t2 : r₂ ≤ 3 * t₂ ^ 2 := by
    have h1 : r₂ ≤ t₂ ^ 2 + t₂ + 1 := Nat.le_of_dvd (by positivity) hr2_dvd_t2
    have h2 : t₂ ≤ t₂ ^ 2 := Nat.le_self_pow (by decide) t₂
    have h3 : 1 ≤ t₂ ^ 2 := Nat.one_le_pow 2 t₂ ht2_1
    omega
  have h2q_lt_27 : 2 * q < 27 * t₂ ^ 3 := by
    have hmul : t₂ * (2 * q) < t₂ * (27 * t₂ ^ 3) := by
      calc t₂ * (2 * q) = 2 * (t₂ * q) := by ring
        _ = 2 * (r₂ ^ 2 + r₂ + 1) := by rw [← hσ2]
        _ < 3 * r₂ ^ 2 := two_mul_quad_lt_three_sq_zpe hr2_3
        _ ≤ 3 * (3 * t₂ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hr2_le_3t2 2)
        _ = t₂ * (27 * t₂ ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Split `r₂ < 2 * t₂` vs `2 * t₂ ≤ r₂`.
  by_cases hr2_sm : r₂ < 2 * t₂
  · have hq_lt_6t : q < 6 * t := by
      have hmul : t₂ * (2 * q) < t₂ * (12 * t₂) := by
        calc t₂ * (2 * q) = 2 * (r₂ ^ 2 + r₂ + 1) := by rw [hσ2]; ring
          _ < 3 * r₂ ^ 2 := two_mul_quad_lt_three_sq_zpe hr2_3
          _ < 3 * (2 * t₂) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hr2_sm (by decide)) (by decide)
          _ = t₂ * (12 * t₂) := by ring
      have h2q : 2 * q < 12 * t₂ := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hq2_36 : q ^ 2 < 36 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_lt_6t (by decide : 2 ≠ 0)
      have hrhs : (6 * t) ^ 2 = 36 * t ^ 2 := by ring
      rwa [hrhs] at h
    have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
    calc q ^ 2 < 36 * t ^ 2 := hq2_36
      _ < (54 * t ^ 2) * t ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by omega : 36 < 54 * t ^ 2) (by positivity)
      _ = 54 * t ^ 4 := by ring
  -- Now `2 * t₂ ≤ r₂`: run Branch 4A / Sharp Branch 4B!
  have h2t2_le : 2 * t₂ ≤ r₂ := by omega
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set sig₁ : ℕ := σ 1 R₁
  have htB_sig1_lt : t_B * sig₁ < 2 * B ^ 2 * R₁ := by
    have hmul : r₂ ^ 2 * (t_B * sig₁) < r₂ ^ 2 * (2 * B ^ 2 * R₁) := by
      have hpos : 0 < t_B * sig₁ :=
        Nat.mul_pos (by omega) (by rw [hσ1]; exact Nat.mul_pos ht1_1 (by omega))
      calc r₂ ^ 2 * (t_B * sig₁) = (t_B * sig₁) * r₂ ^ 2 := by ring
        _ < (t_B * sig₁) * (r₂ ^ 2 + r₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        _ = t_B * sig₁ * (r₂ ^ 2 + r₂ + 1) := by ring
        _ < 2 * B ^ 2 * R₁ * r₂ ^ 2 := hmaster_gt
        _ = r₂ ^ 2 * (2 * B ^ 2 * R₁) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  set Δ : ℕ := 2 * B ^ 2 * R₁ - t_B * sig₁
  have hΔ_eq : 2 * B ^ 2 * R₁ = t_B * sig₁ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁); rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by
    calc 2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = (r₁ - 1) * (2 * B ^ 2 * R₁) + t_B := by ring
      _ = (r₁ - 1) * (t_B * sig₁ + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r₁ - 1) * sig₁) + (r₁ - 1) * Δ := by ring
      _ = t_B * (r₁ * R₁) + (r₁ - 1) * Δ := by rw [hgeom]
      _ = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) ≠ t_B * r₁ := by
    intro heq
    have hod : Odd (t_B * r₁) := htB_od.mul hr1_od
    have hev : Even (2 * B ^ 2 * (r₁ - 1)) := ⟨B ^ 2 * (r₁ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with h4A | h4B
  · -- Branch 4A: `R₁ < t_B ⇒ q < 2 * t ⇒ q ^ 2 < 4 * t ^ 2 < 54 * t ^ 4`.
    have hR1_lt_tB : R₁ < t_B := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ ≤ t_B * r₁ * R₁ :=
        Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ = 2 * B ^ 2 * (r₁ - 1) * R₁ + R₁ := by ring
      have h3 : 0 < (r₁ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have hq_le_sig1 : q ≤ sig₁ := by
      rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    have hq_lt_2t : q < 2 * t :=
      lt_of_le_of_lt hq_le_sig1
        (lt_trans (sigma_prime_pow_lt_two_mul_zpe hr1_pr hr1_3 (2 * a₁))
          (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hR1_lt_tB htB_le_t) (by decide)))
    have hq2_4 : q ^ 2 < 4 * t ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_lt_2t (by decide : 2 ≠ 0)
      have hrhs : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      rwa [hrhs] at h
    have ht2_ge : 169 ≤ t ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left ht13 2)
    calc q ^ 2 < 4 * t ^ 2 := hq2_4
      _ < (54 * t ^ 2) * t ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by omega : 4 < 54 * t ^ 2) (by positivity)
      _ = 54 * t ^ 4 := by ring
  · -- Sharp Branch 4B: `4 * t₂^2 * q < 729 * t_B^4 * t₁`, coupled with `(2*q < 27*t₂^3)^2`!
    have hR1_lt_Δ : R₁ < (r₁ - 1) * Δ := by
      have h1 : (t_B * r₁ + 1) * R₁ ≤ 2 * B ^ 2 * (r₁ - 1) * R₁ :=
        Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (t_B * r₁ + 1) * R₁ = t_B * r₁ * R₁ + R₁ := by ring
      omega
    have hsig1_lt : sig₁ < r₁ * Δ := by
      have hmul : (r₁ - 1) * sig₁ < (r₁ - 1) * (r₁ * Δ) := by
        calc (r₁ - 1) * sig₁ < 1 + (r₁ - 1) * sig₁ := by omega
          _ = r₁ * R₁ := hgeom
          _ < r₁ * ((r₁ - 1) * Δ) := Nat.mul_lt_mul_of_pos_left hR1_lt_Δ hr1_pr.pos
          _ = (r₁ - 1) * (r₁ * Δ) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hΔr2_lt : Δ * r₂ < 3 * t_B * t₁ * q := by
      have h1 : Δ * r₂ ^ 2 < t_B * sig₁ * (r₂ + 1) + 2 * t * q := by
        have hlhs : 2 * B ^ 2 * R₁ * r₂ ^ 2 = t_B * sig₁ * r₂ ^ 2 + Δ * r₂ ^ 2 := by
          calc 2 * B ^ 2 * R₁ * r₂ ^ 2 = (t_B * sig₁ + Δ) * r₂ ^ 2 := by rw [← hΔ_eq]
            _ = t_B * sig₁ * r₂ ^ 2 + Δ * r₂ ^ 2 := by ring
        have hrhs : t_B * sig₁ * (r₂ ^ 2 + r₂ + 1) =
            t_B * sig₁ * r₂ ^ 2 + t_B * sig₁ * (r₂ + 1) := by ring
        omega
      have h2 : t_B * sig₁ * (r₂ + 1) + 2 * t * q = t_B * t₁ * q * (r₂ + 1 + 2 * t₂) := by
        rw [hσ1, ht_eq]; ring
      have h3 : r₂ + 1 + 2 * t₂ < 3 * r₂ := by omega
      have hmul : r₂ * (Δ * r₂) < r₂ * (3 * t_B * t₁ * q) := by
        calc r₂ * (Δ * r₂) = Δ * r₂ ^ 2 := by ring
          _ < t_B * t₁ * q * (r₂ + 1 + 2 * t₂) := by rwa [← h2]
          _ < t_B * t₁ * q * (3 * r₂) :=
              Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos (Nat.mul_pos (by omega) ht1_1) (by omega))
          _ = r₂ * (3 * t_B * t₁ * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsig1_r2 : sig₁ * r₂ < 3 * r₁ * t_B * t₁ * q := by
      calc sig₁ * r₂ < (r₁ * Δ) * r₂ := Nat.mul_lt_mul_of_pos_right hsig1_lt hr2_pr.pos
        _ = r₁ * (Δ * r₂) := by ring
        _ < r₁ * (3 * t_B * t₁ * q) := Nat.mul_lt_mul_of_pos_left hΔr2_lt hr1_pr.pos
        _ = 3 * r₁ * t_B * t₁ * q := by ring
    have hr2_4 : r₂ ^ 4 < 81 * t_B ^ 4 * t₁ * q := by
      have h4 : sig₁ ^ 4 * r₂ ^ 4 < 81 * r₁ ^ 4 * t_B ^ 4 * t₁ ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig1_r2 (by decide : 4 ≠ 0)
        have hlhs : (sig₁ * r₂) ^ 4 = sig₁ ^ 4 * r₂ ^ 4 := by ring
        have hrhs : (3 * r₁ * t_B * t₁ * q) ^ 4 = 81 * r₁ ^ 4 * t_B ^ 4 * t₁ ^ 4 * q ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hr1_4_lt : r₁ ^ 4 < sig₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
          (prime_pow_lt_sigma_zpe hr1_pr (by omega))
      have hsig3 : sig₁ ^ 3 * r₂ ^ 4 < 81 * t_B ^ 4 * t₁ ^ 4 * q ^ 4 := by
        have hmul : sig₁ * (sig₁ ^ 3 * r₂ ^ 4) < sig₁ * (81 * t_B ^ 4 * t₁ ^ 4 * q ^ 4) := by
          calc sig₁ * (sig₁ ^ 3 * r₂ ^ 4) = sig₁ ^ 4 * r₂ ^ 4 := by ring
            _ < r₁ ^ 4 * (81 * t_B ^ 4 * t₁ ^ 4 * q ^ 4) := by linarith
            _ < sig₁ * (81 * t_B ^ 4 * t₁ ^ 4 * q ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hr1_4_lt (by positivity)
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : (t₁ ^ 3 * q ^ 3) * r₂ ^ 4 < (t₁ ^ 3 * q ^ 3) * (81 * t_B ^ 4 * t₁ * q) := by
        calc (t₁ ^ 3 * q ^ 3) * r₂ ^ 4 = (t₁ * q) ^ 3 * r₂ ^ 4 := by ring
          _ = sig₁ ^ 3 * r₂ ^ 4 := by rw [← hσ1]
          _ < 81 * t_B ^ 4 * t₁ ^ 4 * q ^ 4 := hsig3
          _ = (t₁ ^ 3 * q ^ 3) * (81 * t_B ^ 4 * t₁ * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h4B_sharp : 4 * t₂ ^ 2 * q < 729 * t_B ^ 4 * t₁ := by
      have h2tq : 2 * t₂ * q < 3 * r₂ ^ 2 := by
        rw [show 2 * t₂ * q = 2 * (t₂ * q) by ring, ← hσ2]
        exact two_mul_quad_lt_three_sq_zpe hr2_3
      have hsq : 4 * t₂ ^ 2 * q ^ 2 < 9 * r₂ ^ 4 := by
        have h := Nat.pow_lt_pow_left h2tq (by decide : 2 ≠ 0)
        have hlhs : (2 * t₂ * q) ^ 2 = 4 * t₂ ^ 2 * q ^ 2 := by ring
        have hrhs : (3 * r₂ ^ 2) ^ 2 = 9 * r₂ ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : q * (4 * t₂ ^ 2 * q) < q * (729 * t_B ^ 4 * t₁) := by
        calc q * (4 * t₂ ^ 2 * q) = 4 * t₂ ^ 2 * q ^ 2 := by ring
          _ < 9 * r₂ ^ 4 := hsq
          _ < 9 * (81 * t_B ^ 4 * t₁ * q) := Nat.mul_lt_mul_of_pos_left hr2_4 (by decide)
          _ = q * (729 * t_B ^ 4 * t₁) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Couple `(4 * t₂^2 * q < 729 * t_B^4 * t₁) * (2 * q < 27 * t₂^3)^2` ⇒ `16 * q^3 < 729^2 * t^4`!
    have h16q3 : 16 * q ^ 3 < 729 ^ 2 * t ^ 4 := by
      have hsq2 : 4 * q ^ 2 < 729 * t₂ ^ 6 := by
        have h := Nat.pow_lt_pow_left h2q_lt_27 (by decide : 2 ≠ 0)
        have hlhs : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
        have hrhs : (27 * t₂ ^ 3) ^ 2 = 729 * t₂ ^ 6 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : t₂ ^ 2 * (16 * q ^ 3) < t₂ ^ 2 * (729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4)) := by
        calc t₂ ^ 2 * (16 * q ^ 3) = (4 * t₂ ^ 2 * q) * (4 * q ^ 2) := by ring
          _ < (729 * t_B ^ 4 * t₁) * (729 * t₂ ^ 6) := Nat.mul_lt_mul_of_lt_of_lt h4B_sharp hsq2
          _ = t₂ ^ 2 * (729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4)) := by ring
      have hstep : 16 * q ^ 3 < 729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4) := Nat.lt_of_mul_lt_mul_left hmul
      have ht_le : t_B ^ 4 * t₁ * t₂ ^ 4 ≤ t ^ 4 := by
        rw [ht_eq]
        have h1 : 1 ≤ t₁ ^ 3 := Nat.one_le_pow 3 t₁ ht1_1
        calc t_B ^ 4 * t₁ * t₂ ^ 4 = (t_B ^ 4 * t₁ * t₂ ^ 4) * 1 := (mul_one _).symm
          _ ≤ (t_B ^ 4 * t₁ * t₂ ^ 4) * t₁ ^ 3 := Nat.mul_le_mul_left _ h1
          _ = (t_B * t₁ * t₂) ^ 4 := by ring
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_left _ ht_le)
    -- Cube-compare `16 * q^3 < 729^2 * t^4` with `54 * t^4`:
    have hq6_lt : (q ^ 2) ^ 3 < (54 * t ^ 4) ^ 3 := by
      have hsq : 256 * q ^ 6 < 729 ^ 4 * t ^ 8 := by
        have h := Nat.pow_lt_pow_left h16q3 (by decide : 2 ≠ 0)
        have hlhs : (16 * q ^ 3) ^ 2 = 256 * q ^ 6 := by ring
        have hrhs : (729 ^ 2 * t ^ 4) ^ 2 = 729 ^ 4 * t ^ 8 := by ring
        rwa [hlhs, hrhs] at h
      have hconst : 729 ^ 4 ≤ 256 * 54 ^ 3 * 13 ^ 4 := by norm_num
      have ht4 : 13 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht13 4
      have hmul : 256 * (q ^ 2) ^ 3 < 256 * (54 * t ^ 4) ^ 3 := by
        calc 256 * (q ^ 2) ^ 3 = 256 * q ^ 6 := by ring
          _ < 729 ^ 4 * t ^ 8 := hsq
          _ ≤ (256 * 54 ^ 3 * 13 ^ 4) * t ^ 8 := Nat.mul_le_mul_right _ hconst
          _ ≤ (256 * 54 ^ 3 * t ^ 4) * t ^ 8 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht4)
          _ = 256 * (54 * t ^ 4) ^ 3 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3) hq6_lt

/-- **Block 1 (`TP-U1`)**: Universal squarefree parity-elimination upgrade (all `q % 3`):
`q ^ 2 < 54 * (σ 1 ((P.m / q) ^ 2) / q ^ 2) ^ 4`. -/
theorem parity_elimination_q_sq_lt_54_t_pow_four {n q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_m : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd : P.p ∣ q ^ 2 + q + 1) (hq_lt : q < P.p) :
    q ^ 2 < 54 * (σ 1 ((P.m / q) ^ 2) / q ^ 2) ^ 4 := by
  classical
  obtain ⟨hm_eq, hm'_pos, _, _, hω_m', hpk, hk1, hk_od, _, _, hσm'_eq, ht3, ht_od,
    hσm'_lt, h2m'2, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq_m he1 hp_dvd
  set m' : ℕ := P.m / q
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q ^ 2
  set h : ℕ := (P.p + 1) / 2
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm'2_kth : m' ^ 2 = k * t * h := by
    have hmul : 2 * m' ^ 2 = 2 * (k * t * h) := by
      calc 2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
        _ = k * t * (2 * h) := by rw [← h2h]
        _ = 2 * (k * t * h) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have hq_od : Odd q := by
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_m) (by decide)) _
    exact odd_of_dvd_odd_zpe hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_od; omega
  -- Trivial case: `q ∣ t`.
  by_cases hq_dvd_t : q ∣ t
  · have hq_le_t : q ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
    have hq2_le : q ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hq_le_t 2
    have ht2_le : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
    have ht4_pos : 0 < t ^ 4 := pow_pos (by omega) 4
    omega
  -- Main case: `¬ (q ∣ t)`.
  have hk_le : k ≤ q - 2 := by
    have hp_od : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hqp2 : q + 2 ≤ P.p := odd_prime_ge_of_gt_zpe hq_od hp_od hq_lt
    have hk_lt_q : k < q := by
      by_contra hge
      have hq_le_k : q ≤ k := by omega
      have hprod : (q + 2) * q ≤ P.p * k := Nat.mul_le_mul hqp2 hq_le_k
      have h1 : (q + 2) * q = q ^ 2 + 2 * q := by ring
      omega
    have := Nat.odd_iff.mp hk_od
    have := Nat.odd_iff.mp hq_od
    omega
  have h2m'2_upper : 2 * m' ^ 2 < σ 1 (m' ^ 2) + 2 * t * q := by
    have h1 : 2 * m' ^ 2 = t * (q ^ 2 + q + 1 + k) := by
      calc 2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
        _ = t * (P.p * k + k) := by ring
        _ = t * (q ^ 2 + q + 1 + k) := by rw [hpk]
    have h2 : q ^ 2 + q + 1 + k < q ^ 2 + 2 * q := by omega
    calc 2 * m' ^ 2 = t * (q ^ 2 + q + 1 + k) := h1
      _ < t * (q ^ 2 + 2 * q) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = t * q ^ 2 + 2 * t * q := by ring
      _ = σ 1 (m' ^ 2) + 2 * t * q := by rw [hσm'_eq]
  set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'2_prod : σ 1 (m' ^ 2) =
      ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
    sigma_sq_eq_prod_components_zpe hm'_pos
  have hS_nonempty : S.Nonempty := by
    have hq_dvd_prod : q ∣ ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
      rw [← hm'2_prod, hσm'_eq]; exact ⟨t * q, by ring⟩
    obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod_zpe m'.primeFactors _ hq_pr hq_dvd_prod
    exact ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hqr⟩⟩
  have hS_card_le2 : S.card ≤ 2 := by
    have hq_card_dvd : q ^ S.card ∣ σ 1 (m' ^ 2) := by
      have h1 : (∏ _r ∈ S, q) ∣ ∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r)) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
      have h2 : (∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r))) ∣
          ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
        ⟨∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)), by
          rw [mul_comm, Finset.prod_sdiff hS_sub]⟩
      rw [Finset.prod_const] at h1
      rw [hm'2_prod]
      exact dvd_trans h1 h2
    have hcop_qt : Nat.Coprime (q ^ S.card) t :=
      (hq_pr.coprime_iff_not_dvd.mpr hq_dvd_t).pow_left S.card
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp
      (hcop_qt.dvd_of_dvd_mul_left (hσm'_eq ▸ hq_card_dvd))
  set B : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
  set C : ℕ := ∏ r ∈ S, r ^ m'.factorization r
  have hm'_BC : m' = B * C := by
    dsimp only [B, C]
    rw [Finset.prod_sdiff hS_sub]
    have hself := Nat.prod_factorization_pow_eq_self hm'_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact hself.symm
  have hpr_all : ∀ r ∈ m'.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have h1 : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' q
      exact dvd_mul_of_dvd_right (dvd_pow h1 (by decide)) _
    have hr_od : Odd r := odd_of_dvd_odd_zpe hodd hr_dvd_n
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
    have hfa : 1 ≤ m'.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
    exact ⟨hr_pr, hr_od, hr3, hfa⟩
  have hcop_BC : Nat.Coprime B C :=
    coprime_prod_prime_pow_zpe (m'.primeFactors \ S) S _ _ Finset.sdiff_disjoint
      (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
      (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
  have hB_pos : 0 < B :=
    Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (Finset.mem_sdiff.mp hr).1).1.pos _
  have hB3 : 3 ≤ B := by
    have hcard_sdiff : (m'.primeFactors \ S).card = omega m' - S.card := by
      unfold omega
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (m'.primeFactors \ S).card)
    obtain ⟨hb_pr, _, hb3, hb_e⟩ := hpr_all b (Finset.mem_sdiff.mp hb_mem).1
    have hb_dvd_B : b ∣ B :=
      dvd_trans (dvd_pow_self b (by omega)) (Finset.dvd_prod_of_mem _ hb_mem)
    exact le_trans hb3 (Nat.le_of_dvd hB_pos hb_dvd_B)
  set t_B : ℕ := σ 1 (B ^ 2)
  have htB13 : 13 ≤ t_B := thirteen_le_sigma_sq_of_three_le_zpe hB3
  have hσm'_BC : σ 1 (m' ^ 2) = t_B * σ 1 (C ^ 2) := by
    have hm'2_BC : m' ^ 2 = B ^ 2 * C ^ 2 := by rw [hm'_BC]; ring
    rw [hm'2_BC, isMultiplicative_sigma.map_mul_of_coprime (hcop_BC.pow 2 2)]
  have htB_od : Odd t_B := by
    have hσm'_od : Odd (σ 1 (m' ^ 2)) := by rw [hσm'_eq]; exact ht_od.mul hq_od.pow
    exact odd_of_dvd_odd_zpe hσm'_od ⟨σ 1 (C ^ 2), hσm'_BC⟩
  have htB_lt : t_B < 2 * B ^ 2 := by
    have hC2_pos : 0 < C ^ 2 :=
      pow_pos (Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (hS_sub hr)).1.pos _) 2
    have hC2_le : C ^ 2 ≤ σ 1 (C ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hC2_pos.ne'⟩)
    have hmul : C ^ 2 * t_B < C ^ 2 * (2 * B ^ 2) := by
      calc C ^ 2 * t_B = t_B * C ^ 2 := by ring
        _ ≤ t_B * σ 1 (C ^ 2) := Nat.mul_le_mul_left t_B hC2_le
        _ = σ 1 (m' ^ 2) := hσm'_BC.symm
        _ < 2 * m' ^ 2 := hσm'_lt
        _ = C ^ 2 * (2 * B ^ 2) := by rw [hm'_BC]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcop_q_tB : Nat.Coprime q t_B := by
    have hB2_eq : B ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
      dsimp only [B]; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have htB_prod : t_B = ∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)) := by
      dsimp only [t_B]; rw [hB2_eq]
      exact sigma_one_prod_prime_pow_zpe (m'.primeFactors \ S) _
        (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
    rw [htB_prod]
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_in : r ∈ m'.primeFactors := (Finset.mem_sdiff.mp hr).1
    have hr_notS : r ∉ S := (Finset.mem_sdiff.mp hr).2
    exact hq_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ hr_notS (Finset.mem_filter.mpr ⟨hr_in, hdiv⟩)
  have hS_cases : S.card = 1 ∨ S.card = 2 := by
    have hpos : 0 < S.card := hS_nonempty.card_pos; omega
  rcases hS_cases with hcard1 | hcard2
  · obtain ⟨r, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hr_S : r ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self r
    obtain ⟨hr_pr, hr_od, hr3, ha1⟩ := hpr_all r (hS_sub hr_S)
    set a : ℕ := m'.factorization r
    have hC_eq : C = r ^ a := by dsimp only [C, a]; rw [hS_eq, Finset.prod_singleton]
    have hC2_eq : C ^ 2 = r ^ (2 * a) := by rw [hC_eq, ← pow_mul, mul_comm]
    have hq2_dvd_σC : q ^ 2 ∣ σ 1 (r ^ (2 * a)) := by
      have h1 : q ^ 2 ∣ t_B * σ 1 (r ^ (2 * a)) := ⟨t, by rw [← hC2_eq, ← hσm'_BC, hσm'_eq]; ring⟩
      exact (hcop_q_tB.pow_left 2).dvd_of_dvd_mul_left h1
    set t_C : ℕ := σ 1 (r ^ (2 * a)) / q ^ 2
    have hσr_eq : σ 1 (r ^ (2 * a)) = t_C * q ^ 2 := (Nat.div_mul_cancel hq2_dvd_σC).symm
    have ht_eq : t = t_B * t_C := by
      have hmul : q ^ 2 * t = q ^ 2 * (t_B * t_C) := by
        calc q ^ 2 * t = t * q ^ 2 := by ring
          _ = σ 1 (m' ^ 2) := hσm'_eq.symm
          _ = t_B * σ 1 (r ^ (2 * a)) := by rw [hσm'_BC, hC2_eq]
          _ = t_B * (t_C * q ^ 2) := by rw [hσr_eq]
          _ = q ^ 2 * (t_B * t_C) := by ring
      exact Nat.mul_left_cancel (pow_pos hq_pr.pos 2) hmul
    have htC1 : 1 ≤ t_C := by
      rcases Nat.eq_zero_or_pos t_C with h0 | hp
      · rw [h0, mul_zero] at ht_eq; omega
      · exact hp
    have hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a) := by
      have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [← h1, ← hC2_eq, ← hσm'_BC]; exact hσm'_lt
    have hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q := by
      have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [← h1, ← hC2_eq, ← hσm'_BC]; exact h2m'2_upper
    by_cases ha_ge2 : 2 ≤ a
    · exact parity_sq_case2_zpe hq3 hr_pr hr_od hr3 ha_ge2 htB13 htB_od htC1 ht_eq
        hσr_eq hmaster_gt hmaster_lt
    · have ha_eq1 : a = 1 := by omega
      have hσ2 : σ 1 (r ^ (2 * a)) = r ^ 2 + r + 1 := by
        rw [ha_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr_pr
      rw [hσ2] at hσr_eq hmaster_lt
      rw [ha_eq1, mul_one] at hmaster_lt
      exact parity_sq_case1_zpe hr3 htB13 htC1 ht_eq htB_lt hσr_eq hmaster_lt
  · obtain ⟨r₁, r₂, hr_ne, hS_eq⟩ := Finset.card_eq_two.mp hcard2
    have hr1_S : r₁ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self r₁ {r₂}
    have hr2_S : r₂ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
    obtain ⟨hr1_pr, hr1_od, hr1_3, ha1_1⟩ := hpr_all r₁ (hS_sub hr1_S)
    obtain ⟨hr2_pr, hr2_od, hr2_3, ha2_1⟩ := hpr_all r₂ (hS_sub hr2_S)
    set a₁ : ℕ := m'.factorization r₁
    set a₂ : ℕ := m'.factorization r₂
    have hC_eq : C = r₁ ^ a₁ * r₂ ^ a₂ := by
      dsimp only [C, a₁, a₂]; rw [hS_eq, Finset.prod_pair hr_ne]
    have hC2_eq : C ^ 2 = r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      rw [hC_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm a₁ 2, mul_comm a₂ 2]
    have hcop_r1r2 : Nat.Coprime (r₁ ^ (2 * a₁)) (r₂ ^ (2 * a₂)) :=
      ((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow (2 * a₁) (2 * a₂)
    have hσC_eq : σ 1 (C ^ 2) = σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by
      rw [hC2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_r1r2]
    have hq_dvd_σ1 : q ∣ σ 1 (r₁ ^ (2 * a₁)) := (Finset.mem_filter.mp hr1_S).2
    have hq_dvd_σ2 : q ∣ σ 1 (r₂ ^ (2 * a₂)) := (Finset.mem_filter.mp hr2_S).2
    set t₁ : ℕ := σ 1 (r₁ ^ (2 * a₁)) / q
    set t₂ : ℕ := σ 1 (r₂ ^ (2 * a₂)) / q
    have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q := (Nat.div_mul_cancel hq_dvd_σ1).symm
    have hσ2_eq : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q := (Nat.div_mul_cancel hq_dvd_σ2).symm
    have ht_eq : t = t_B * t₁ * t₂ := by
      have hmul : q ^ 2 * t = q ^ 2 * (t_B * t₁ * t₂) := by
        calc q ^ 2 * t = t * q ^ 2 := by ring
          _ = σ 1 (m' ^ 2) := hσm'_eq.symm
          _ = t_B * (σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) := by rw [hσm'_BC, hσC_eq]
          _ = t_B * ((t₁ * q) * (t₂ * q)) := by rw [hσ1_eq, hσ2_eq]
          _ = q ^ 2 * (t_B * t₁ * t₂) := by ring
      exact Nat.mul_left_cancel (pow_pos hq_pr.pos 2) hmul
    have ht1_1 : 1 ≤ t₁ := by
      rcases Nat.eq_zero_or_pos t₁ with h0 | hp
      · rw [h0, mul_zero, zero_mul] at ht_eq; omega
      · exact hp
    have ht2_1 : 1 ≤ t₂ := by
      rcases Nat.eq_zero_or_pos t₂ with h0 | hp
      · rw [h0, mul_zero] at ht_eq; omega
      · exact hp
    have ht1_od : Odd t₁ := odd_of_dvd_odd_zpe ht_od ⟨t_B * t₂, by rw [ht_eq]; ring⟩
    have ht2_od : Odd t₂ := odd_of_dvd_odd_zpe ht_od ⟨t_B * t₁, by rw [ht_eq]; ring⟩
    have hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
        2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      have hlhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
        rw [hσm'_BC, hσC_eq]; ring
      have hrhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
        rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [hlhs, hrhs]; exact hσm'_lt
    have hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
        t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q := by
      have hlhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
        rw [hm'_BC, mul_pow, hC2_eq]; ring
      have hrhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
        rw [hσm'_BC, hσC_eq]; ring
      rw [hlhs, hrhs]; exact h2m'2_upper
    have hr1_sq_dvd : r₁ ^ 2 ∣ k * t * h := by
      rw [← hm'2_kth]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors (hS_sub hr1_S)) 2
    have hr2_sq_dvd : r₂ ^ 2 ∣ k * t * h := by
      rw [← hm'2_kth]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors (hS_sub hr2_S)) 2
    by_cases ha1_ge2 : 2 ≤ a₁ <;> by_cases ha2_ge2 : 2 ≤ a₂
    · exact parity_sq_case5_zpe hr1_pr hr1_od hr1_3 ha1_ge2 hr2_pr hr2_od hr2_3 ha2_ge2
        htB13 htB_od ht1_1 ht2_1 ht_eq hσ1_eq hσ2_eq hmaster_gt hmaster_lt
    · have ha2_eq1 : a₂ = 1 := by omega
      have hσr2 : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr2_pr
      rw [hσr2] at hσ2_eq hmaster_gt hmaster_lt
      rw [ha2_eq1, mul_one] at hmaster_gt hmaster_lt
      exact parity_sq_case4_zpe hq3 hr1_pr hr1_od hr1_3 ha1_ge2 hr2_pr hr2_3 hk1 h2h hpk
        hr2_sq_dvd htB13 htB_od ht1_1 ht2_1 ht2_od ht_eq hσ1_eq hσ2_eq hmaster_gt hmaster_lt
    · have ha1_eq1 : a₁ = 1 := by omega
      have hσr1 : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr1_pr
      rw [hσr1] at hσ1_eq hmaster_gt hmaster_lt
      rw [ha1_eq1, mul_one] at hmaster_gt hmaster_lt
      have hgt' : t_B * σ 1 (r₂ ^ (2 * a₂)) * (r₁ ^ 2 + r₁ + 1) <
          2 * B ^ 2 * r₂ ^ (2 * a₂) * r₁ ^ 2 := by linarith
      have hlt' : 2 * B ^ 2 * r₂ ^ (2 * a₂) * r₁ ^ 2 <
          t_B * σ 1 (r₂ ^ (2 * a₂)) * (r₁ ^ 2 + r₁ + 1) + 2 * t * q := by linarith
      exact parity_sq_case4_zpe hq3 hr2_pr hr2_od hr2_3 ha2_ge2 hr1_pr hr1_3 hk1 h2h hpk
        hr1_sq_dvd htB13 htB_od ht2_1 ht1_1 ht1_od (by rw [ht_eq]; ring) hσ2_eq hσ1_eq hgt' hlt'
    · have ha1_eq1 : a₁ = 1 := by omega
      have ha2_eq1 : a₂ = 1 := by omega
      have hσr1 : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr1_pr
      have hσr2 : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr2_pr
      rw [hσr1] at hσ1_eq hmaster_lt
      rw [hσr2] at hσ2_eq hmaster_lt
      rw [ha1_eq1, ha2_eq1, mul_one] at hmaster_lt
      rcases lt_or_gt_of_ne hr_ne with hr12 | hr21
      · exact parity_sq_case3_ordered_zpe hr1_3 hr1_od hr2_od hr12 htB13 ht1_1 ht2_1 ht2_od
          ht_eq htB_lt hσ1_eq hσ2_eq hmaster_lt
      · have hlt' : 2 * B ^ 2 * r₂ ^ 2 * r₁ ^ 2 <
            t_B * (r₂ ^ 2 + r₂ + 1) * (r₁ ^ 2 + r₁ + 1) + 2 * t * q := by linarith
        exact parity_sq_case3_ordered_zpe hr2_3 hr2_od hr1_od hr21 htB13 ht2_1 ht1_1 ht1_od
          (by rw [ht_eq]; ring) htB_lt hσ2_eq hσ1_eq hlt'

/-- **Block 1 (`TP-U2`)**: 100% unconditional `4/13` largest-prime & `6/13` pair-product
world record for ALL `e₀ = 1` OPNs (NO `q % 3` or `q < P.p` restriction!), plus `15/26` radical
for `q % 3 = 2`. -/
theorem alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_m : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd : P.p ∣ q ^ 2 + q + 1) :
    P.p ^ 13 < 6561 * n ^ 4 ∧
    (nthLargestPrimeFactor n 1) ^ 13 < 6561 * n ^ 4 ∧
    (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧
    (P.p * q) ^ 13 < 38095 * n ^ 6 ∧
    (q < P.p → ((q ^ 2 + q + 1) / P.p) ^ 4 * P.p ^ 8 * q ^ 10 < 864 * n ^ 4) ∧
    (q % 3 = 2 → 3 ^ 5 * (radical n) ^ 52 < 10 ^ 13 * n ^ 30) := by
  obtain ⟨_, _, _, _, _, hpk, hk1, _, _, _, _, ht3, _, _, _, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq_m he1 hp_dvd
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  set t : ℕ := σ 1 ((P.m / q) ^ 2) / q ^ 2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have hq_od : Odd q := by
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_m) (by decide)) _
    exact odd_of_dvd_odd_zpe hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_od; omega
  have hp_neq : P.p ≠ q := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq_m)
  -- Core triple: `P.p ^ 13 < 6561 * n ^ 4`, `(P.p * q) ^ 26 < 2^13 * 3^11 * n^12`, and `q < P.p → ...`
  have hcore : P.p ^ 13 < 6561 * n ^ 4 ∧
      (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧
      (q < P.p → k ^ 4 * P.p ^ 8 * q ^ 10 < 864 * n ^ 4) := by
    rcases lt_or_gt_of_ne hp_neq with hp_lt_q | hq_lt_p
    · -- Case `P.p < q`: `3 * P.p * q ^ 4 < 2 * n`.
      have h3pq4 : 3 * P.p * q ^ 4 < 2 * n := by
        rw [h2n]
        have h1 : q ^ 2 < q ^ 2 + q + 1 := by omega
        have h2 : P.p < P.p + 1 := Nat.lt_succ_self _
        have h12 : (q ^ 2 * 3) * P.p < ((q ^ 2 + q + 1) * 3) * (P.p + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right h1 (by decide)) h2
        calc 3 * P.p * q ^ 4 = q ^ 2 * ((q ^ 2 * 3) * P.p) := by ring
          _ < q ^ 2 * (((q ^ 2 + q + 1) * 3) * (P.p + 1)) :=
              Nat.mul_lt_mul_of_pos_left h12 (pow_pos hq_pr.pos 2)
          _ = q ^ 2 * (q ^ 2 + q + 1) * 3 * (P.p + 1) := by ring
          _ ≤ q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht3)
      have hp5_lt : P.p ^ 5 < n := by
        have hq4_gt : P.p ^ 4 < q ^ 4 := Nat.pow_lt_pow_left hp_lt_q (by decide)
        have h1 : 3 * P.p ^ 5 < 2 * n := by
          calc 3 * P.p ^ 5 = 3 * P.p * P.p ^ 4 := by ring
            _ < 3 * P.p * q ^ 4 := Nat.mul_lt_mul_of_pos_left hq4_gt (Nat.mul_pos (by decide) P.hp_prime.pos)
            _ < 2 * n := h3pq4
        omega
      have hp13 : P.p ^ 13 < 6561 * n ^ 4 := by
        have h15 : P.p ^ 15 < n ^ 3 := by
          have h := Nat.pow_lt_pow_left hp5_lt (by decide : 3 ≠ 0)
          have hlhs : (P.p ^ 5) ^ 3 = P.p ^ 15 := by ring
          rwa [hlhs] at h
        have h13_15 : P.p ^ 13 ≤ P.p ^ 15 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
        have hn3_4 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hperf.2 (by decide)
        have hn4_pos : 0 < n ^ 4 := pow_pos hperf.2 4
        omega
      have hpq26 : (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 := by
        have h9pq5 : 9 * (P.p * q) ^ 5 < 4 * n ^ 2 := by
          have hp3_q3 : P.p ^ 3 < q ^ 3 := Nat.pow_lt_pow_left hp_lt_q (by decide)
          have hsq : 9 * P.p ^ 2 * q ^ 8 < 4 * n ^ 2 := by
            have h := Nat.pow_lt_pow_left h3pq4 (by decide : 2 ≠ 0)
            have hlhs : (3 * P.p * q ^ 4) ^ 2 = 9 * P.p ^ 2 * q ^ 8 := by ring
            have hrhs : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
            rwa [hlhs, hrhs] at h
          calc 9 * (P.p * q) ^ 5 = (9 * P.p ^ 2 * q ^ 5) * P.p ^ 3 := by ring
            _ < (9 * P.p ^ 2 * q ^ 5) * q ^ 3 :=
                Nat.mul_lt_mul_of_pos_left hp3_q3
                  (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 2)) (pow_pos hq_pr.pos 5))
            _ = 9 * P.p ^ 2 * q ^ 8 := by ring
            _ < 4 * n ^ 2 := hsq
        have hpow6 : 9 ^ 6 * (P.p * q) ^ 30 < 4 ^ 6 * n ^ 12 := by
          have h := Nat.pow_lt_pow_left h9pq5 (by decide : 6 ≠ 0)
          have hlhs : (9 * (P.p * q) ^ 5) ^ 6 = 9 ^ 6 * (P.p * q) ^ 30 := by ring
          have hrhs : (4 * n ^ 2) ^ 6 = 4 ^ 6 * n ^ 12 := by ring
          rwa [hlhs, hrhs] at h
        have h30 : (P.p * q) ^ 30 < n ^ 12 := by
          have h4_9 : 4 ^ 6 ≤ 9 ^ 6 := by decide
          have : 9 ^ 6 * (P.p * q) ^ 30 < 9 ^ 6 * n ^ 12 :=
            lt_of_lt_of_le hpow6 (Nat.mul_le_mul_right _ h4_9)
          exact Nat.lt_of_mul_lt_mul_left this
        have h26_30 : (P.p * q) ^ 26 ≤ (P.p * q) ^ 30 :=
          Nat.pow_le_pow_right (Nat.mul_pos P.hp_prime.pos hq_pr.pos) (by decide)
        have hconst : 1 ≤ 2 ^ 13 * 3 ^ 11 := by decide
        have hn12 : n ^ 12 ≤ 2 ^ 13 * 3 ^ 11 * n ^ 12 := by
          simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 12) hconst
        exact lt_of_le_of_lt h26_30 (lt_of_lt_of_le h30 hn12)
      exact ⟨hp13, hpq26, fun hq_lt ↦ absurd hq_lt (not_lt.mpr hp_lt_q.le)⟩
    · -- Case `q < P.p`: use `parity_elimination_q_sq_lt_54_t_pow_four`!
      have hq2_54 : q ^ 2 < 54 * t ^ 4 :=
        parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hq_m he1 hp_dvd hq_lt_p
      have hbase : k * P.p ^ 2 * q ^ 2 * t < 2 * n := by
        rw [h2n, ← hpk]
        have hp_lt : P.p < P.p + 1 := Nat.lt_succ_self _
        calc k * P.p ^ 2 * q ^ 2 * t = (q ^ 2 * (P.p * k) * t) * P.p := by ring
          _ < (q ^ 2 * (P.p * k) * t) * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left hp_lt
                (Nat.mul_pos (Nat.mul_pos (pow_pos hq_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega))
          _ = q ^ 2 * (P.p * k) * t * (P.p + 1) := by ring
      have hpow4 : k ^ 4 * P.p ^ 8 * q ^ 8 * t ^ 4 < 16 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left hbase (by decide : 4 ≠ 0)
        have hlhs : (k * P.p ^ 2 * q ^ 2 * t) ^ 4 = k ^ 4 * P.p ^ 8 * q ^ 8 * t ^ 4 := by ring
        have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have h864 : k ^ 4 * P.p ^ 8 * q ^ 10 < 864 * n ^ 4 := by
        have hmul : t ^ 4 * (k ^ 4 * P.p ^ 8 * q ^ 10) < t ^ 4 * (864 * n ^ 4) := by
          calc t ^ 4 * (k ^ 4 * P.p ^ 8 * q ^ 10) = (k ^ 4 * P.p ^ 8 * q ^ 8 * t ^ 4) * q ^ 2 := by ring
            _ < (16 * n ^ 4) * (54 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt hpow4 hq2_54
            _ = t ^ 4 * (864 * n ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h2kp : 2 * k * P.p < 3 * q ^ 2 := by
        rw [show 2 * k * P.p = 2 * (P.p * k) by ring, hpk]
        exact two_mul_quad_lt_three_sq_zpe hq3
      have hp13 : P.p ^ 13 < 6561 * n ^ 4 := by
        have h5 : 32 * k ^ 5 * P.p ^ 5 < 243 * q ^ 10 := by
          have h := Nat.pow_lt_pow_left h2kp (by decide : 5 ≠ 0)
          have hlhs : (2 * k * P.p) ^ 5 = 32 * k ^ 5 * P.p ^ 5 := by ring
          have hrhs : (3 * q ^ 2) ^ 5 = 243 * q ^ 10 := by ring
          rwa [hlhs, hrhs] at h
        have hmul : (32 * q ^ 10) * (k ^ 9 * P.p ^ 13) < (32 * q ^ 10) * (6561 * n ^ 4) := by
          calc (32 * q ^ 10) * (k ^ 9 * P.p ^ 13)
                = (32 * k ^ 5 * P.p ^ 5) * (k ^ 4 * P.p ^ 8 * q ^ 10) := by ring
            _ < (243 * q ^ 10) * (864 * n ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h5 h864
            _ = (32 * q ^ 10) * (6561 * n ^ 4) := by ring
        have hk9p13 : k ^ 9 * P.p ^ 13 < 6561 * n ^ 4 := Nat.lt_of_mul_lt_mul_left hmul
        have hk9 : 1 ≤ k ^ 9 := Nat.one_le_pow 9 k hk1
        exact lt_of_le_of_lt (by simpa only [one_mul] using Nat.mul_le_mul_right (P.p ^ 13) hk9) hk9p13
      have hpq26 : (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 := by
        have hcube : k ^ 12 * P.p ^ 24 * q ^ 30 < 864 ^ 3 * n ^ 12 := by
          have h := Nat.pow_lt_pow_left h864 (by decide : 3 ≠ 0)
          have hlhs : (k ^ 4 * P.p ^ 8 * q ^ 10) ^ 3 = k ^ 12 * P.p ^ 24 * q ^ 30 := by ring
          have hrhs : (864 * n ^ 4) ^ 3 = 864 ^ 3 * n ^ 12 := by ring
          rwa [hlhs, hrhs] at h
        have hsq : 4 * k ^ 2 * P.p ^ 2 < 9 * q ^ 4 := by
          have h := Nat.pow_lt_pow_left h2kp (by decide : 2 ≠ 0)
          have hlhs : (2 * k * P.p) ^ 2 = 4 * k ^ 2 * P.p ^ 2 := by ring
          have hrhs : (3 * q ^ 2) ^ 2 = 9 * q ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        have hmul : (4 * q ^ 4) * (k ^ 14 * (P.p * q) ^ 26) <
            (4 * q ^ 4) * (2 ^ 13 * 3 ^ 11 * n ^ 12) := by
          calc (4 * q ^ 4) * (k ^ 14 * (P.p * q) ^ 26)
                = (k ^ 12 * P.p ^ 24 * q ^ 30) * (4 * k ^ 2 * P.p ^ 2) := by ring
            _ < (864 ^ 3 * n ^ 12) * (9 * q ^ 4) := Nat.mul_lt_mul_of_lt_of_lt hcube hsq
            _ = (4 * q ^ 4) * (2 ^ 13 * 3 ^ 11 * n ^ 12) := by ring
        have hk14 : k ^ 14 * (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 :=
          Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_le_of_lt
          (by simpa only [one_mul] using Nat.mul_le_mul_right ((P.p * q) ^ 26) (Nat.one_le_pow 14 k hk1)) hk14
      exact ⟨hp13, hpq26, fun _ ↦ h864⟩
  -- Deduce `P₁(n) ^ 13 < 6561 * n ^ 4`, `(P.p * q) ^ 13 < 38095 * n ^ 6`, and `q % 3 = 2` radical!
  have hP1_13 : (nthLargestPrimeFactor n 1) ^ 13 < 6561 * n ^ 4 := by
    by_cases hP1_eq : nthLargestPrimeFactor n 1 = P.p
    · rw [hP1_eq]; exact hcore.1
    · have hn_ne : n.primeFactors.Nonempty := by
        rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
      have hmem := nthLargestPrimeFactor_one_mem_primeFactors hn_ne
      have h4 := non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hmem hP1_eq
      have h16 : (nthLargestPrimeFactor n 1) ^ 16 < n ^ 4 := by
        have h := Nat.pow_lt_pow_left h4 (by decide : 4 ≠ 0)
        have hlhs : ((nthLargestPrimeFactor n 1) ^ 4) ^ 4 = (nthLargestPrimeFactor n 1) ^ 16 := by ring
        rwa [hlhs] at h
      have h13_16 : (nthLargestPrimeFactor n 1) ^ 13 ≤ (nthLargestPrimeFactor n 1) ^ 16 :=
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hmem).pos (by decide)
      have hn4_pos : 0 < n ^ 4 := pow_pos hperf.2 4
      omega
  have hpq13 : (P.p * q) ^ 13 < 38095 * n ^ 6 := by
    have hsq : ((P.p * q) ^ 13) ^ 2 < (38095 * n ^ 6) ^ 2 := by
      have hconst : 2 ^ 13 * 3 ^ 11 < 38095 ^ 2 := by norm_num
      calc ((P.p * q) ^ 13) ^ 2 = (P.p * q) ^ 26 := by ring
        _ < 2 ^ 13 * 3 ^ 11 * n ^ 12 := hcore.2.1
        _ < 38095 ^ 2 * n ^ 12 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos hperf.2 12)
        _ = (38095 * n ^ 6) ^ 2 := by ring
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hsq
  have hrad_52 : q % 3 = 2 → 3 ^ 5 * (radical n) ^ 52 < 10 ^ 13 * n ^ 30 := by
    intro hmod2
    have hp_dvd_σ : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [he1, mul_one, sigma_prime_pow_two_eq_zpe hq_pr]; exact hp_dvd
    have hrad4 := ((alpha_one_q0_mod3_eq2_unconditional_radical
      hodd hperf P hα1 hq_m hp_dvd_σ hmod2).2.2.2 he1).1
    have hpow13 : 3 ^ 13 * (radical n) ^ 52 < 10 ^ 13 * P.p ^ 13 * n ^ 26 := by
      have h := Nat.pow_lt_pow_left hrad4 (by decide : 13 ≠ 0)
      have hlhs : (3 * (radical n) ^ 4) ^ 13 = 3 ^ 13 * (radical n) ^ 52 := by ring
      have hrhs : (10 * P.p * n ^ 2) ^ 13 = 10 ^ 13 * P.p ^ 13 * n ^ 26 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : 3 ^ 8 * (3 ^ 5 * (radical n) ^ 52) < 3 ^ 8 * (10 ^ 13 * n ^ 30) := by
      calc 3 ^ 8 * (3 ^ 5 * (radical n) ^ 52) = 3 ^ 13 * (radical n) ^ 52 := by ring
        _ < 10 ^ 13 * P.p ^ 13 * n ^ 26 := hpow13
        _ < 10 ^ 13 * (6561 * n ^ 4) * n ^ 26 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hcore.1 (by positivity))
              (pow_pos hperf.2 26)
        _ = 3 ^ 8 * (10 ^ 13 * n ^ 30) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hcore.1, hP1_13, hcore.2.1, hpq13, hcore.2.2, hrad_52⟩

/-! ### Block 2 (`TP-U3` & `TP-U5`) — Unconditional `P₂(n)^11 < 1000 * n^2` (`2/11`) & `43/72` Top-`k` -/

private theorem odd_sigma_one_sq_of_odd_zpe {b : ℕ} (hb_odd : Odd b) : Odd (σ 1 (b ^ 2)) := by
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb_odd; omega
  rw [sigma_sq_eq_prod_components_zpe hb_pos]
  have hodd_prod : ∀ S : Finset ℕ, (∀ r ∈ S, Odd (σ 1 (r ^ (2 * b.factorization r)))) →
      Odd (∏ r ∈ S, σ 1 (r ^ (2 * b.factorization r))) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty]; exact odd_one
    | insert a s ha ih =>
      intro h; rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
  refine hodd_prod b.primeFactors fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_od : Odd r := odd_of_dvd_odd_zpe hb_odd (Nat.dvd_of_mem_primeFactors hr)
  rw [sigma_one_prime_pow hr_pr]
  have hsum_odd : ∀ k : ℕ, Odd (∑ i ∈ Finset.range (2 * k + 1), r ^ i) := by
    intro k
    induction k with
    | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := hr_od.pow (n := 2 * k + 1)
      obtain ⟨w, hw⟩ := hr_od.pow (n := 2 * k + 1 + 1)
      exact ⟨u + v + w + 1, by rw [hu, hv, hw]; ring⟩
  exact hsum_odd (b.factorization r)

private theorem prime_sq_dvd_finset_prod_zpe {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p ^ 2 ∣ f x) ∨ (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ p ∣ f y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self p (by decide)) hdvd) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hpa : p ∣ f a
    · by_cases hp2a : p ^ 2 ∣ f a
      · exact Or.inl ⟨a, Finset.mem_insert_self a s, hp2a⟩
      · obtain ⟨u, hu⟩ := hpa
        have hpu : ¬ (p ∣ u) := fun h ↦ hp2a (by rw [sq, hu]; exact mul_dvd_mul_left p h)
        have hp_rest : p ∣ ∏ x ∈ s, f x := by
          have h1 : p * p ∣ p * (u * ∏ x ∈ s, f x) := by rw [← sq, ← mul_assoc, ← hu]; exact hdvd
          have h2 : p ∣ u * ∏ x ∈ s, f x := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
          exact (hp.coprime_iff_not_dvd.mpr hpu).dvd_of_dvd_mul_left h2
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_zpe s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem prime_mul_prime_dvd_finset_prod_zpe {α : Type*} (s : Finset α) (f : α → ℕ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p * q ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p * q ∣ f x) ∨ (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ q ∣ f y) := by
  by_cases hpq : p = q
  · subst hpq; rw [← sq] at hdvd ⊢; exact prime_sq_dvd_finset_prod_zpe s f hp hdvd
  · obtain ⟨x, hx, hpx⟩ := prime_dvd_finset_prod_zpe s f hp (dvd_trans (dvd_mul_right p q) hdvd)
    obtain ⟨y, hy, hqy⟩ := prime_dvd_finset_prod_zpe s f hq (dvd_trans (dvd_mul_left q p) hdvd)
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl ⟨x, hx, ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpx hqy⟩
    · exact Or.inr ⟨x, hx, y, hy, hxy, hpx, hqy⟩

private theorem top_primes_lower_bounds_zpe (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    6 ≤ omega n ∧ ¬ (105 ∣ n) ∧
    11 ≤ nthLargestPrimeFactor n 4 ∧
    13 ≤ nthLargestPrimeFactor n 3 ∧
    17 ≤ nthLargestPrimeFactor n 2 ∧
    19 ≤ nthLargestPrimeFactor n 1 := by
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have h105 : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  set P₄ := nthLargestPrimeFactor n 4
  set P₅ := nthLargestPrimeFactor n 5
  set P₆ := nthLargestPrimeFactor n 6
  obtain ⟨_, _, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨_, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨_, _, hP₃_od, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  obtain ⟨_, hP₄_pr, hP₄_od, _, hP₄_dvd⟩ := hspec.2.1 4 (by decide) (by omega)
  obtain ⟨_, _, hP₅_od, _, hP₅_dvd⟩ := hspec.2.1 5 (by decide) (by omega)
  obtain ⟨_, _, hP₆_od, hP₆_3, hP₆_dvd⟩ := hspec.2.1 6 (by decide) (by omega)
  have h12 : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have h23 : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have h34 : P₄ < P₃ := hspec.2.2 3 4 (by decide) (by decide) (by omega)
  have h45 : P₅ < P₄ := hspec.2.2 4 5 (by decide) (by decide) (by omega)
  have h56 : P₆ < P₅ := hspec.2.2 5 6 (by decide) (by decide) (by omega)
  have hP₅_5 : 5 ≤ P₅ := by have := odd_prime_ge_of_gt_zpe hP₆_od hP₅_od h56; omega
  have hP₄_7 : 7 ≤ P₄ := by have := odd_prime_ge_of_gt_zpe hP₅_od hP₄_od h45; omega
  have hP₄_ne7 : P₄ ≠ 7 := by
    intro h7
    have hP₆_eq3 : P₆ = 3 := by
      have := Nat.odd_iff.mp hP₆_od; have := Nat.odd_iff.mp hP₅_od; omega
    have hP₅_eq5 : P₅ = 5 := by have := Nat.odd_iff.mp hP₅_od; omega
    change P₆ ∣ n at hP₆_dvd; rw [hP₆_eq3] at hP₆_dvd
    change P₅ ∣ n at hP₅_dvd; rw [hP₅_eq5] at hP₅_dvd
    change P₄ ∣ n at hP₄_dvd; rw [h7] at hP₄_dvd
    have h15 : 3 * 5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hP₆_dvd hP₅_dvd
    exact h105 ((by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd h15 hP₄_dvd)
  have hP₄_ne9 : P₄ ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hP₄_pr)
  have hP₄_11 : 11 ≤ P₄ := by have := Nat.odd_iff.mp hP₄_od; omega
  have hP₃_13 : 13 ≤ P₃ := by have := odd_prime_ge_of_gt_zpe hP₄_od hP₃_od h34; omega
  have hP₂_ne15 : P₂ ≠ 15 := fun h15 ↦ (by decide : ¬ Nat.Prime 15) (h15 ▸ hP₂_pr)
  have hP₂_17 : 17 ≤ P₂ := by
    have := odd_prime_ge_of_gt_zpe hP₃_od hP₂_od h23
    have := Nat.odd_iff.mp hP₂_od
    omega
  have hP₁_19 : 19 ≤ P₁ := by have := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od h12; omega
  exact ⟨hω6, h105, hP₄_11, hP₃_13, hP₂_17, hP₁_19⟩

private theorem primeFactors_le_top_two_zpe {n : ℕ} (hω2 : 2 ≤ omega n) :
    (∀ r ∈ n.primeFactors, r ≤ nthLargestPrimeFactor n 1) ∧
    (∀ r ∈ n.primeFactors, r ≠ nthLargestPrimeFactor n 1 → r ≤ nthLargestPrimeFactor n 2) := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have hgetD : ∀ (M : List ℕ) (i d : ℕ) (hi : i < M.length), M.getD i d = M[i] := by
    intro M
    induction M with
    | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons hd tl ih =>
      intro i d hi
      cases i with
      | zero => rfl
      | succ i => exact ih i d (Nat.lt_of_succ_lt_succ hi)
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact hgetD L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact hgetD L 1 0 h1
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  constructor
  · intro r hr
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP1]
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · exact le_rfl
    · exact hge 0 i h0 hi hip
  · intro r hr hne
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP2]
    rcases i with _ | _ | i
    · exact absurd hP1.symm hne
    · exact le_rfl
    · exact hge 1 (i + 2) h1 hi (by omega)

/-- Reduction from `A * P₂ ^ 6 < C * n` to `P₂ ^ 22 < 1000000 * n ^ 4` when `17 ≤ P₂`. -/
private theorem p2_pow_22_of_mul_pow_6_lt_zpe {P₂ n A C : ℕ}
    (hP₂ : 17 ≤ P₂) (hC : C ^ 4 ≤ 1000000 * A ^ 4 * 17 ^ 2)
    (h : A * P₂ ^ 6 < C * n) : P₂ ^ 22 < 1000000 * n ^ 4 := by
  have h4 : A ^ 4 * P₂ ^ 24 < C ^ 4 * n ^ 4 := by
    have hpow := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    have hlhs : (A * P₂ ^ 6) ^ 4 = A ^ 4 * P₂ ^ 24 := by ring
    have hrhs : (C * n) ^ 4 = C ^ 4 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at hpow
  have h17 : 17 ^ 2 ≤ P₂ ^ 2 := Nat.pow_le_pow_left hP₂ 2
  have hmul : (A ^ 4 * 17 ^ 2) * P₂ ^ 22 < (A ^ 4 * 17 ^ 2) * (1000000 * n ^ 4) := by
    calc (A ^ 4 * 17 ^ 2) * P₂ ^ 22 = A ^ 4 * (17 ^ 2 * P₂ ^ 22) := by ring
      _ ≤ A ^ 4 * (P₂ ^ 2 * P₂ ^ 22) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h17)
      _ = A ^ 4 * P₂ ^ 24 := by ring
      _ < C ^ 4 * n ^ 4 := h4
      _ ≤ (1000000 * A ^ 4 * 17 ^ 2) * n ^ 4 := Nat.mul_le_mul_right _ hC
      _ = (A ^ 4 * 17 ^ 2) * (1000000 * n ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem p2_pow_22_of_pow_6_lt_zpe {P₂ n C : ℕ}
    (hP₂ : 17 ≤ P₂) (hC : C ^ 4 ≤ 1000000 * 17 ^ 2) (h : P₂ ^ 6 < C * n) :
    P₂ ^ 22 < 1000000 * n ^ 4 :=
  p2_pow_22_of_mul_pow_6_lt_zpe (A := 1) hP₂ (by simpa only [one_pow, mul_one] using hC)
    (by simpa only [one_mul] using h)

/-- Single-prime engine for `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem engine_single_prime_22_zpe {n P₁ P₂ Q b c r a : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr_pr : r.Prime) (hr_od : Odd r) (hr3 : 3 ≤ r) (hr_lt : r < P₂) (hP₂_od : Odd P₂)
    (ha1 : 1 ≤ a) (hb_pos : 0 < b) (ha_eq : a = b.factorization r)
    (hσb_eq : σ 1 (b ^ 2) = c * P₁ * Q) (hσb_od : Odd (σ 1 (b ^ 2)))
    (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n)
    (hdvd_r : P₁ * Q ∣ σ 1 (r ^ (2 * a))) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_one : a = 1 := by omega
    rw [ha_one, mul_one, sigma_prime_pow_two_eq_zpe hr_pr] at hdvd_r
    have hle := Nat.le_of_dvd (by positivity) hdvd_r
    have h1 : P₂ ^ 2 ≤ P₁ * Q := by rw [sq]; exact Nat.mul_le_mul (le_trans hP₂_le_Q hQ_le_P₁) hP₂_le_Q
    have hr2 : r + 2 ≤ P₂ := odd_prime_ge_of_gt_zpe hr_od hP₂_od hr_lt
    nlinarith
  have hra_dvd : r ^ a ∣ b := ha_eq ▸ Nat.ordProj_dvd b r
  set b₀ : ℕ := b / r ^ a
  have hb_eq : b = b₀ * r ^ a := (Nat.div_mul_cancel hra_dvd).symm
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos hra_dvd) (pow_pos hr_pr.pos a)
  have hcop_b₀r : Nat.Coprime b₀ r := by
    rw [Nat.coprime_comm]
    refine hr_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
    have hra1 : r ^ (a + 1) ∣ b := by
      rw [hb_eq, pow_succ]; obtain ⟨u, hu⟩ := hdiv; exact ⟨u, by rw [hu]; ring⟩
    have hle : a + 1 ≤ b.factorization r := (hr_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp hra1
    omega
  set R : ℕ := r ^ (2 * a)
  set sig : ℕ := σ 1 R
  set c₀ : ℕ := σ 1 (b₀ ^ 2)
  set c₁ : ℕ := sig / (P₁ * Q)
  have hb2_eq : b ^ 2 = b₀ ^ 2 * R := by
    dsimp only [R]; rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  have hσb_split : σ 1 (b ^ 2) = c₀ * sig := by
    rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_b₀r.pow_left 2).pow_right (2 * a))]
  have hsig_eq : sig = c₁ * (P₁ * Q) := (Nat.div_mul_cancel hdvd_r).symm
  have hc_eq : c = c₀ * c₁ := by
    have hmul : (P₁ * Q) * c = (P₁ * Q) * (c₀ * c₁) := by
      calc (P₁ * Q) * c = c * P₁ * Q := by ring
        _ = σ 1 (b ^ 2) := hσb_eq.symm
        _ = c₀ * (c₁ * (P₁ * Q)) := by rw [hσb_split, hsig_eq]
        _ = (P₁ * Q) * (c₀ * c₁) := by ring
    exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pos hQ_pos) hmul
  have hc₀_od : Odd c₀ := odd_of_dvd_odd_zpe hσb_od ⟨sig, hσb_split⟩
  have hc₁_pos : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | hp
    · rw [h0, zero_mul] at hsig_eq
      have := prime_pow_lt_sigma_zpe hr_pr (by omega : 1 ≤ 2 * a)
      dsimp only [sig, R] at hsig_eq; omega
    · exact hp
  have hc₀_le_c : c₀ ≤ c := by
    rw [hc_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀ hc₁_pos
  have h2PQ_lt : 2 * P₁ * Q < 3 * R := by
    have hle : P₁ * Q ≤ sig := by
      rw [hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right (P₁ * Q) hc₁_pos
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
      (two_mul_sigma_lt_three_mul_zpe hr_pr hr3 (2 * a))
  set Δ : ℕ := 2 * b ^ 2 - σ 1 (b ^ 2)
  have hΔ_eq : 2 * b₀ ^ 2 * R = c₀ * sig + Δ := by
    dsimp only [Δ]; rw [mul_assoc, ← hb2_eq, ← hσb_split]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom : 1 + (r - 1) * sig = r * R := by
    have h := sigma_one_prime_pow_geom_eq hr_pr (2 * a); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r - 1) * R + c₀ = c₀ * r * R + (r - 1) * Δ := by
    calc 2 * b₀ ^ 2 * (r - 1) * R + c₀ = (r - 1) * (2 * b₀ ^ 2 * R) + c₀ := by ring
      _ = (r - 1) * (c₀ * sig + Δ) + c₀ := by rw [hΔ_eq]
      _ = c₀ * (1 + (r - 1) * sig) + (r - 1) * Δ := by ring
      _ = c₀ * (r * R) + (r - 1) * Δ := by rw [hgeom]
      _ = c₀ * r * R + (r - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r - 1) ≠ c₀ * r := by
    intro heq
    have hod : Odd (c₀ * r) := hc₀_od.mul hr_od
    have hev : Even (2 * b₀ ^ 2 * (r - 1)) := ⟨b₀ ^ 2 * (r - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hR_lt_c₀ : R < c₀ := by
      have h1 : (2 * b₀ ^ 2 * (r - 1) + 1) * R ≤ c₀ * r * R := Nat.mul_le_mul_right R (by omega)
      have h2 : (2 * b₀ ^ 2 * (r - 1) + 1) * R = 2 * b₀ ^ 2 * (r - 1) * R + R := by ring
      have h3 : 0 < (r - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have hP₂_7 : 2 * P₂ ^ 7 < 6 * n := by
      calc 2 * P₂ ^ 7 = (2 * P₂ * P₂) * (P₂ * P₂ ^ 2 * P₂ ^ 2) := by ring
        _ ≤ (2 * P₁ * Q) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_trans hP₂_le_Q hQ_le_P₁)) hP₂_le_Q)
              (Nat.mul_le_mul (Nat.mul_le_mul_left P₂
                (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 2))
                (Nat.pow_le_pow_left hP₂_le_Q 2))
        _ < (3 * R) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_lt_mul_of_pos_right h2PQ_lt
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
        _ < (3 * c₀) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hR_lt_c₀ (by decide))
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
        _ ≤ (3 * c) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hc₀_le_c)
        _ = 3 * (c * P₂ * P₁ ^ 2 * Q ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
        _ = 6 * n := by ring
    have h6 : P₂ ^ 6 < 3 * n := by
      have hle : P₂ ^ 6 ≤ P₂ ^ 7 := Nat.pow_le_pow_right hP₂_pos (by decide)
      omega
    exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) h6
  · have hR_lt_rΔ : R < r * Δ := by
      have hc₀_pos : 0 < c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
      have h1 : (c₀ * r + 1) * R ≤ (2 * b₀ ^ 2 * (r - 1)) * R := Nat.mul_le_mul_right R (by omega)
      have h2 : (c₀ * r + 1) * R = c₀ * r * R + R := by ring
      have h3 : (2 * b₀ ^ 2 * (r - 1)) * R = 2 * b₀ ^ 2 * (r - 1) * R := by ring
      have hR_lt : R < (r - 1) * Δ := by
        rw [h2, h3] at h1
        have hlt1 : c₀ * r * R + R < c₀ * r * R + (r - 1) * Δ := by
          rw [← hid]; exact lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right hc₀_pos)
        exact Nat.lt_of_add_lt_add_left hlt1
      exact lt_trans hR_lt (Nat.mul_lt_mul_of_pos_right (by omega : r - 1 < r) hΔ_pos)
    have hP₂R_lt : P₂ * R < 2 * r * c * P₁ * Q := by
      calc P₂ * R < P₂ * (r * Δ) := Nat.mul_lt_mul_of_pos_left hR_lt_rΔ hP₂_pos
        _ = r * (P₂ * Δ) := by ring
        _ < r * (2 * c * P₁ * Q) := Nat.mul_lt_mul_of_pos_left hΔ_lt hr_pr.pos
        _ = 2 * r * c * P₁ * Q := by ring
    have hr4_le_R : r ^ 4 ≤ R := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hR3_lt : P₂ ^ 4 * R ^ 3 < 16 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
      have h4 : P₂ ^ 4 * R ^ 4 < 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
        have h := Nat.pow_lt_pow_left hP₂R_lt (by decide : 4 ≠ 0)
        have hlhs : (P₂ * R) ^ 4 = P₂ ^ 4 * R ^ 4 := by ring
        have hrhs : (2 * r * c * P₁ * Q) ^ 4 = 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : R * (P₂ ^ 4 * R ^ 3) < R * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by
        calc R * (P₂ ^ 4 * R ^ 3) = P₂ ^ 4 * R ^ 4 := by ring
          _ < 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := h4
          _ = r ^ 4 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by ring
          _ ≤ R * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_le_mul_right _ hr4_le_R
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hP₂4_lt : P₂ ^ 4 < 54 * c ^ 4 * P₁ * Q := by
      have h3 : 8 * P₁ ^ 3 * Q ^ 3 < 27 * R ^ 3 := by
        have h := Nat.pow_lt_pow_left h2PQ_lt (by decide : 3 ≠ 0)
        have hlhs : (2 * P₁ * Q) ^ 3 = 8 * P₁ ^ 3 * Q ^ 3 := by ring
        have hrhs : (3 * R) ^ 3 = 27 * R ^ 3 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (8 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 < (8 * P₁ ^ 3 * Q ^ 3) * (54 * c ^ 4 * P₁ * Q) := by
        calc (8 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 < (27 * R ^ 3) * P₂ ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h3 (pow_pos hP₂_pos 4)
          _ = 27 * (P₂ ^ 4 * R ^ 3) := by ring
          _ < 27 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
          _ = (8 * P₁ ^ 3 * Q ^ 3) * (54 * c ^ 4 * P₁ * Q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2n4 : c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h22 : P₂ ^ 22 < 864 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := by
        calc P₂ ^ 22 = P₂ ^ 8 * P₂ ^ 7 * P₂ ^ 7 := by ring
          _ ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 7))
                (Nat.pow_le_pow_left hP₂_le_Q 7)
      calc P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := hle
        _ = P₂ ^ 4 * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) := by ring
        _ < (54 * c ^ 4 * P₁ * Q) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) :=
            Nat.mul_lt_mul_of_pos_right hP₂4_lt
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 7)) (pow_pos hQ_pos 7))
        _ = 54 * (c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 54 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 864 * n ^ 4 := by ring
    omega

/-- Two-prime `a₁ = a₂ = 1` engine for `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem engine_two_primes_a1_a1_22_zpe {n P₁ P₂ Q b₀ c c₀ c₁ c₂ r₁ r₂ : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr1_3 : 3 ≤ r₁) (hr1_od : Odd r₁) (hr2_3 : 3 ≤ r₂) (hr2_od : Odd r₂) (hne : r₁ ≠ r₂)
    (hc₀_1 : 1 ≤ c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂) (hc₀_lt : c₀ < 2 * b₀ ^ 2)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * P₁) (hσ2 : r₂ ^ 2 + r₂ + 1 = c₂ * Q)
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 -
      c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  have hc₀_le_c : c₀ ≤ c := by
    rw [hc_eq]
    have h1 : 1 ≤ c₁ * c₂ := Nat.mul_pos hc₁_1 hc₂_1
    simpa only [mul_one, mul_assoc] using Nat.mul_le_mul_left c₀ h1
  have h2n4 : c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
    have hle : c₀ * P₂ * P₁ ^ 2 * Q ^ 2 ≤ c * P₂ * P₁ ^ 2 * Q ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc₀_le_c))
    have h := Nat.pow_lt_pow_left (lt_of_le_of_lt hle h2n_gt) (by decide : 4 ≠ 0)
    have hlhs : (c₀ * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
    have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  have hsmall : P₂ < 25 * c₀ ^ 2 → P₂ ^ 22 < 1000000 * n ^ 4 := by
    intro hlt
    have hsq : P₂ ^ 2 < 625 * c₀ ^ 4 := by
      have h := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have hrhs : (25 * c₀ ^ 2) ^ 2 = 625 * c₀ ^ 4 := by ring
      rwa [hrhs] at h
    have h22 : P₂ ^ 22 < 10000 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 := by
        calc P₂ ^ 22 = P₂ ^ 6 * P₂ ^ 8 * P₂ ^ 8 := by ring
          _ ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 8))
                (Nat.pow_le_pow_left hP₂_le_Q 8)
      calc P₂ ^ 22 ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 := hle
        _ = P₂ ^ 2 * (P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < (625 * c₀ ^ 4) * (P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) :=
            Nat.mul_lt_mul_of_pos_right hsq
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 8)) (pow_pos hQ_pos 8))
        _ = 625 * (c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 625 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 10000 * n ^ 4 := by ring
    omega
  have hlarge : ∀ u v : ℕ, 3 ≤ u → Odd u → Odd v → u < v → 5 * c₀ ≤ u →
      u * v = r₁ * r₂ → u + v = r₁ + r₂ → P₂ ^ 22 < 1000000 * n ^ 4 := by
    intro u v hu3 hu_od hv_od huv h5u hmul_eq hadd_eq
    have huv2 : u + 2 ≤ v := odd_prime_ge_of_gt_zpe hu_od hv_od huv
    have hv5 : 5 ≤ v := by omega
    have hpoly : u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1) < 3 * u * v ^ 2 := by
      have hpart1 : u ^ 2 * (v + 1) < u * v ^ 2 := by
        have h1 : u * (v + 1) < v ^ 2 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv2
          have hid : (u + 2 + d) ^ 2 = u * (u + 2 + d + 1) + (u + d * u + 4 + 4 * d + d ^ 2) := by ring
          omega
        calc u ^ 2 * (v + 1) = u * (u * (v + 1)) := by ring
          _ < u * v ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hpart2 : (u + 1) * (v + 1) < (u - 1) * v ^ 2 := by
        have h1 : u + 1 ≤ 2 * (u - 1) := by omega
        have h2 : 2 * (v + 1) < v ^ 2 := by
          have : 5 * v ≤ v * v := Nat.mul_le_mul_right v hv5
          rw [sq]; omega
        calc (u + 1) * (v + 1) ≤ (2 * (u - 1)) * (v + 1) := Nat.mul_le_mul_right _ h1
          _ = (u - 1) * (2 * (v + 1)) := by ring
          _ < (u - 1) * v ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      have hsum : v ^ 2 * (u + 1) + (u - 1) * v ^ 2 = 2 * u * v ^ 2 := by
        have hu_sub : (u - 1) + (u + 1) = 2 * u := by omega
        calc v ^ 2 * (u + 1) + (u - 1) * v ^ 2 = ((u - 1) + (u + 1)) * v ^ 2 := by ring
          _ = 2 * u * v ^ 2 := by rw [hu_sub]
      calc u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1)
            = u ^ 2 * (v + 1) + (v ^ 2 * (u + 1) + (u + 1) * (v + 1)) := by ring
        _ < u * v ^ 2 + (v ^ 2 * (u + 1) + (u - 1) * v ^ 2) :=
            Nat.add_lt_add hpart1 (Nat.add_lt_add_left hpart2 _)
        _ = 3 * u * v ^ 2 := by rw [hsum]; ring
    have hsym_sq : u ^ 2 * v ^ 2 = r₁ ^ 2 * r₂ ^ 2 := by
      calc u ^ 2 * v ^ 2 = (u * v) ^ 2 := by ring
        _ = (r₁ * r₂) ^ 2 := by rw [hmul_eq]
        _ = r₁ ^ 2 * r₂ ^ 2 := by ring
    have hsym_prod : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) = (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
      have h1 : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) + u * v =
          (u * v) ^ 2 + (u * v) * (u + v) + (u + v) ^ 2 + (u + v) + 1 := by ring
      have h2 : (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + r₁ * r₂ =
          (r₁ * r₂) ^ 2 + (r₁ * r₂) * (r₁ + r₂) + (r₁ + r₂) ^ 2 + (r₁ + r₂) + 1 := by ring
      have h3 : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) + u * v =
          (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + u * v := by
        rw [h1, hmul_eq, hadd_eq, ← h2]
      exact Nat.add_right_cancel h3
    set Δ := 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 - c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)
    have h5Δ_gt : 2 * u ^ 2 * v ^ 2 < 5 * Δ := by
      set M := u ^ 2 * v ^ 2
      set E := c₀ * (u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1))
      have hstep : c₀ * M + M ≤ 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        have h := Nat.mul_le_mul_right M (by omega : c₀ + 1 ≤ 2 * b₀ ^ 2)
        have hL : (c₀ + 1) * M = c₀ * M + M := by ring
        have hR : 2 * b₀ ^ 2 * M = 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by rw [hsym_sq]; ring
        rw [hL, hR] at h; exact h
      have hexp : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) = c₀ * M + E := by
        have h : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) =
            c₀ * ((u ^ 2 + u + 1) * (v ^ 2 + v + 1)) := by rw [hsym_prod]; ring
        dsimp only [M, E]; rw [h]; ring
      have hE_lt : 5 * E < 3 * M := by
        calc 5 * E < 5 * (c₀ * (3 * u * v ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpoly hc₀_1) (by decide)
          _ = (5 * c₀) * (3 * u * v ^ 2) := by ring
          _ ≤ u * (3 * u * v ^ 2) := Nat.mul_le_mul_right _ h5u
          _ = 3 * M := by dsimp only [M]; ring
      have hle_sub : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) ≤ 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        rw [hexp]; omega
      have hΔ_add : Δ + (c₀ * M + E) = 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        dsimp only [Δ]; rw [← hexp, Nat.sub_add_cancel hle_sub]
      have h5 : 2 * M < 5 * Δ := by omega
      simpa only [M, mul_assoc] using h5
    have h4cPQ : 4 * c₁ * c₂ * P₁ * Q < 9 * u ^ 2 * v ^ 2 := by
      have h1 : 2 * (r₁ ^ 2 + r₁ + 1) < 3 * r₁ ^ 2 := two_mul_quad_lt_three_sq_zpe hr1_3
      have h2 : 2 * (r₂ ^ 2 + r₂ + 1) < 3 * r₂ ^ 2 := two_mul_quad_lt_three_sq_zpe hr2_3
      calc 4 * c₁ * c₂ * P₁ * Q = (2 * (c₁ * P₁)) * (2 * (c₂ * Q)) := by ring
        _ = (2 * (r₁ ^ 2 + r₁ + 1)) * (2 * (r₂ ^ 2 + r₂ + 1)) := by rw [hσ1, hσ2]
        _ < (3 * r₁ ^ 2) * (3 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 9 * (r₁ ^ 2 * r₂ ^ 2) := by ring
        _ = 9 * u ^ 2 * v ^ 2 := by rw [← hsym_sq]; ring
    have h4P₂ : 4 * P₂ < 45 * c₀ := by
      have hmul : (2 * c₁ * c₂ * P₁ * Q) * (4 * P₂) < (2 * c₁ * c₂ * P₁ * Q) * (45 * c₀) := by
        calc (2 * c₁ * c₂ * P₁ * Q) * (4 * P₂) = 2 * P₂ * (4 * c₁ * c₂ * P₁ * Q) := by ring
          _ < 2 * P₂ * (9 * u ^ 2 * v ^ 2) := Nat.mul_lt_mul_of_pos_left h4cPQ (by omega)
          _ = 9 * P₂ * (2 * u ^ 2 * v ^ 2) := by ring
          _ < 9 * P₂ * (5 * Δ) := Nat.mul_lt_mul_of_pos_left h5Δ_gt (by omega)
          _ = 45 * (P₂ * Δ) := by ring
          _ < 45 * (2 * c * P₁ * Q) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by decide)
          _ = (2 * c₁ * c₂ * P₁ * Q) * (45 * c₀) := by rw [hc_eq]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h6 : 4 * P₂ ^ 6 < 90 * n := by
      have hle : P₂ ^ 5 ≤ P₂ * P₁ ^ 2 * Q ^ 2 := by
        calc P₂ ^ 5 = P₂ * P₂ ^ 2 * P₂ ^ 2 := by ring
          _ ≤ P₂ * P₁ ^ 2 * Q ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 2))
                (Nat.pow_le_pow_left hP₂_le_Q 2)
      calc 4 * P₂ ^ 6 = (4 * P₂) * P₂ ^ 5 := by ring
        _ ≤ (4 * P₂) * (P₂ * P₁ ^ 2 * Q ^ 2) := Nat.mul_le_mul_left _ hle
        _ < (45 * c₀) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_lt_mul_of_pos_right h4P₂
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
        _ ≤ (45 * c) * (P₂ * P₁ ^ 2 * Q ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 45 hc₀_le_c)
        _ = 45 * (c * P₂ * P₁ ^ 2 * Q ^ 2) := by ring
        _ < 45 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
        _ = 90 * n := by ring
    exact p2_pow_22_of_mul_pow_6_lt_zpe hP₂_17 (by norm_num) h6
  rcases lt_or_gt_of_ne hne with h12 | h21
  · by_cases h5 : r₁ < 5 * c₀
    · apply hsmall
      have hP₁_le : P₁ ≤ r₁ ^ 2 + r₁ + 1 := by
        rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
      have hquad : r₁ ^ 2 + r₁ + 1 < 25 * c₀ ^ 2 := by
        have h1 : r₁ + 1 ≤ 5 * c₀ := by omega
        have h2 : (r₁ + 1) ^ 2 ≤ (5 * c₀) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₁ + 1) ^ 2 = r₁ ^ 2 + 2 * r₁ + 1 := by ring
        have h4 : (5 * c₀) ^ 2 = 25 * c₀ ^ 2 := by ring
        omega
      omega
    · exact hlarge r₁ r₂ hr1_3 hr1_od hr2_od h12 (by omega) rfl rfl
  · by_cases h5 : r₂ < 5 * c₀
    · apply hsmall
      have hQ_le : Q ≤ r₂ ^ 2 + r₂ + 1 := by
        rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right Q hc₂_1
      have hquad : r₂ ^ 2 + r₂ + 1 < 25 * c₀ ^ 2 := by
        have h1 : r₂ + 1 ≤ 5 * c₀ := by omega
        have h2 : (r₂ + 1) ^ 2 ≤ (5 * c₀) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₂ + 1) ^ 2 = r₂ ^ 2 + 2 * r₂ + 1 := by ring
        have h4 : (5 * c₀) ^ 2 = 25 * c₀ ^ 2 := by ring
        omega
      omega
    · exact hlarge r₂ r₁ hr2_3 hr2_od hr1_od h21 (by omega) (mul_comm _ _) (add_comm _ _)

/-- Helper for Branch C2a (`R₂ < 2 * c₀ * r₁`) giving `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem engine_two_primes_ge2_a_step_22_zpe {n P₂ A B c c₀ c₁ c₂ r₁ a₁ r₂ a₂ : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_pr : r₁.Prime) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_3 : 3 ≤ r₂)
    (hc₀_1 : 1 ≤ c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = c₁ * A) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * B)
    (h2n_gt : c * P₂ * A ^ 2 * B ^ 2 < 2 * n)
    (hR2_lt : r₂ ^ (2 * a₂) < 2 * c₀ * r₁) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₂_pos : 0 < P₂ := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  set R₂ := r₂ ^ (2 * a₂)
  have hR2_4 : R₂ ^ 4 < 16 * c₀ ^ 4 * c₁ * A := by
    have h4 : R₂ ^ 4 < 16 * c₀ ^ 4 * r₁ ^ 4 := by
      have h := Nat.pow_lt_pow_left hR2_lt (by decide : 4 ≠ 0)
      have hrhs : (2 * c₀ * r₁) ^ 4 = 16 * c₀ ^ 4 * r₁ ^ 4 := by ring
      rwa [hrhs] at h
    have hr1_4 : r₁ ^ 4 < c₁ * A := by
      rw [← hσ1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
        (prime_pow_lt_sigma_zpe hr1_pr (by omega))
    calc R₂ ^ 4 < 16 * c₀ ^ 4 * r₁ ^ 4 := h4
      _ < 16 * c₀ ^ 4 * (c₁ * A) := Nat.mul_lt_mul_of_pos_left hr1_4 (by positivity)
      _ = 16 * c₀ ^ 4 * c₁ * A := by ring
  have h2B_lt : 2 * B < 3 * R₂ := by
    have hle : B ≤ σ 1 R₂ := by rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right B hc₂_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
      (two_mul_sigma_lt_three_mul_zpe hr2_pr hr2_3 (2 * a₂))
  have hB4_lt : B ^ 4 < 81 * c₀ ^ 4 * c₁ * A := by
    have h4 : 16 * B ^ 4 < 81 * R₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left h2B_lt (by decide : 4 ≠ 0)
      have hlhs : (2 * B) ^ 4 = 16 * B ^ 4 := by ring
      have hrhs : (3 * R₂) ^ 4 = 81 * R₂ ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : 16 * B ^ 4 < 16 * (81 * c₀ ^ 4 * c₁ * A) := by
      calc 16 * B ^ 4 < 81 * R₂ ^ 4 := h4
        _ < 81 * (16 * c₀ ^ 4 * c₁ * A) := Nat.mul_lt_mul_of_pos_left hR2_4 (by decide)
        _ = 16 * (81 * c₀ ^ 4 * c₁ * A) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2n4 : c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
    have hc_le : c₀ ^ 4 * c₁ ≤ c ^ 4 := by
      rw [hc_eq]
      have h1 : 1 ≤ c₁ ^ 3 * c₂ ^ 4 := Nat.mul_pos (pow_pos hc₁_1 3) (pow_pos hc₂_1 4)
      calc c₀ ^ 4 * c₁ = (c₀ ^ 4 * c₁) * 1 := (mul_one _).symm
        _ ≤ (c₀ ^ 4 * c₁) * (c₁ ^ 3 * c₂ ^ 4) := Nat.mul_le_mul_left _ h1
        _ = (c₀ * c₁ * c₂) ^ 4 := by ring
    have h4 : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * A ^ 2 * B ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    calc c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8
          = (c₀ ^ 4 * c₁) * (P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ ≤ c ^ 4 * (P₂ ^ 4 * A ^ 8 * B ^ 8) := Nat.mul_le_mul_right _ hc_le
      _ = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      _ < 16 * n ^ 4 := h4
  have h23 : P₂ ^ 23 < 1296 * n ^ 4 := by
    have hle : P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 := by
      calc P₂ ^ 23 = P₂ ^ 4 * P₂ ^ 7 * P₂ ^ 12 := by ring
        _ ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 7))
              (Nat.pow_le_pow_left hP₂_le_B 12)
    calc P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 := hle
      _ = B ^ 4 * (P₂ ^ 4 * A ^ 7 * B ^ 8) := by ring
      _ < (81 * c₀ ^ 4 * c₁ * A) * (P₂ ^ 4 * A ^ 7 * B ^ 8) :=
          Nat.mul_lt_mul_of_pos_right hB4_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 7)) (pow_pos hB_pos 8))
      _ = 81 * (c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ < 81 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
      _ = 1296 * n ^ 4 := by ring
  have hle22 : P₂ ^ 22 ≤ P₂ ^ 23 := Nat.pow_le_pow_right hP₂_pos (by decide)
  omega

/-- Two-prime `a₁ ≥ 2, a₂ ≥ 2` engine for `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem engine_two_primes_ge2_ge2_22_zpe {n P₁ P₂ Q b₀ c c₀ c₁ c₂ r₁ a₁ r₂ a₂ : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (hc₀_1 : 1 ≤ c₀) (hc₀_od : Odd c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = c₁ * P₁) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * Q)
    (hmaster_gt : c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂))
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) -
      c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  set R₁ := r₁ ^ (2 * a₁)
  set R₂ := r₂ ^ (2 * a₂)
  set sig₁ := σ 1 R₁
  set sig₂ := σ 1 R₂
  set Δ := 2 * b₀ ^ 2 * R₁ * R₂ - c₀ * sig₁ * sig₂
  have hΔ_eq : 2 * b₀ ^ 2 * R₁ * R₂ = c₀ * sig₁ * sig₂ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom1 : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁); rwa [pow_succ'] at h
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
      c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) =
      c₀ * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by
    calc 2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
            c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1)
          = (r₁ - 1) * (r₂ - 1) * (2 * b₀ ^ 2 * R₁ * R₂) +
              c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by ring
      _ = (r₁ - 1) * (r₂ - 1) * (c₀ * sig₁ * sig₂ + Δ) +
            c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by rw [hΔ_eq]
      _ = c₀ * ((1 + (r₁ - 1) * sig₁) * (1 + (r₂ - 1) * sig₂)) +
            (r₁ - 1) * (r₂ - 1) * Δ := by ring
      _ = c₀ * ((r₁ * R₁) * (r₂ * R₂)) + (r₁ - 1) * (r₂ - 1) * Δ := by rw [hgeom1, hgeom2]
      _ = c₀ * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) ≠ c₀ * r₁ * r₂ := by
    intro heq
    have hod : Odd (c₀ * r₁ * r₂) := (hc₀_od.mul hr1_od).mul hr2_od
    have hev : Even (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) := ⟨b₀ ^ 2 * (r₁ - 1) * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hR1R2_lt : R₁ * R₂ < c₀ * (r₁ * R₁ + r₂ * R₂) := by
      have h1 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) ≤
          (c₀ * r₁ * r₂) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) =
          2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (c₀ * r₁ * r₂) * (R₁ * R₂) = c₀ * r₁ * r₂ * R₁ * R₂ := by ring
      have h4 : 0 < (r₁ - 1) * (r₂ - 1) * Δ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hΔ_pos
      have hstep : R₁ * R₂ < c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by omega
      have hsum_lt : (r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1 < r₁ * R₁ + r₂ * R₂ := by omega
      exact lt_trans hstep (Nat.mul_lt_mul_of_pos_left hsum_lt hc₀_1)
    rcases le_total (r₂ * R₂) (r₁ * R₁) with hle | hle
    · have hR2_lt : R₂ < 2 * c₀ * r₁ := by
        have hmul : R₁ * R₂ < R₁ * (2 * c₀ * r₁) := by
          calc R₁ * R₂ < c₀ * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ c₀ * (2 * (r₁ * R₁)) := Nat.mul_le_mul_left c₀ (by omega)
            _ = R₁ * (2 * c₀ * r₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact engine_two_primes_ge2_a_step_22_zpe hP₂_17 (le_trans hP₂_le_Q hQ_le_P₁) hP₂_le_Q
        hr1_pr ha1_2 hr2_pr hr2_3 hc₀_1 hc₁_1 hc₂_1 hc_eq hσ1 hσ2 h2n_gt hR2_lt
    · have hR1_lt : R₁ < 2 * c₀ * r₂ := by
        have hmul : R₂ * R₁ < R₂ * (2 * c₀ * r₂) := by
          calc R₂ * R₁ = R₁ * R₂ := by ring
            _ < c₀ * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ c₀ * (2 * (r₂ * R₂)) := Nat.mul_le_mul_left c₀ (by omega)
            _ = R₂ * (2 * c₀ * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hc_eq' : c = c₀ * c₂ * c₁ := by rw [hc_eq]; ring
      have h2n_gt' : c * P₂ * Q ^ 2 * P₁ ^ 2 < 2 * n := by convert h2n_gt using 1; ring
      exact engine_two_primes_ge2_a_step_22_zpe hP₂_17 hP₂_le_Q (le_trans hP₂_le_Q hQ_le_P₁)
        hr2_pr ha2_2 hr1_pr hr1_3 hc₀_1 hc₂_1 hc₁_1 hc_eq' hσ2 hσ1 h2n_gt' hR1_lt
  · have hR1R2_lt : R₁ * R₂ < r₁ * r₂ * Δ := by
      have h1 : (c₀ * r₁ * r₂ + 1) * (R₁ * R₂) ≤
          (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (c₀ * r₁ * r₂ + 1) * (R₁ * R₂) = c₀ * r₁ * r₂ * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) =
          2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ := by ring
      have hpos : 0 < c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := Nat.mul_pos hc₀_1 (by omega)
      have hstep : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * Δ := by omega
      exact lt_trans hstep
        (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) hΔ_pos)
    have hP₂R_lt : P₂ * (R₁ * R₂) < 2 * r₁ * r₂ * c * P₁ * Q := by
      calc P₂ * (R₁ * R₂) < P₂ * (r₁ * r₂ * Δ) := Nat.mul_lt_mul_of_pos_left hR1R2_lt hP₂_pos
        _ = r₁ * r₂ * (P₂ * Δ) := by ring
        _ < r₁ * r₂ * (2 * c * P₁ * Q) :=
            Nat.mul_lt_mul_of_pos_left hΔ_lt (Nat.mul_pos hr1_pr.pos hr2_pr.pos)
        _ = 2 * r₁ * r₂ * c * P₁ * Q := by ring
    have hr1_4 : r₁ ^ 4 ≤ R₁ := Nat.pow_le_pow_right hr1_pr.pos (by omega)
    have hr2_4 : r₂ ^ 4 ≤ R₂ := Nat.pow_le_pow_right hr2_pr.pos (by omega)
    have hR3_lt : P₂ ^ 4 * (R₁ * R₂) ^ 3 < 16 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
      have h4 : P₂ ^ 4 * (R₁ * R₂) ^ 4 < 16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
        have h := Nat.pow_lt_pow_left hP₂R_lt (by decide : 4 ≠ 0)
        have hlhs : (P₂ * (R₁ * R₂)) ^ 4 = P₂ ^ 4 * (R₁ * R₂) ^ 4 := by ring
        have hrhs : (2 * r₁ * r₂ * c * P₁ * Q) ^ 4 =
            16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (R₁ * R₂) * (P₂ ^ 4 * (R₁ * R₂) ^ 3) <
          (R₁ * R₂) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by
        calc (R₁ * R₂) * (P₂ ^ 4 * (R₁ * R₂) ^ 3) = P₂ ^ 4 * (R₁ * R₂) ^ 4 := by ring
          _ < 16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := h4
          _ = (r₁ ^ 4 * r₂ ^ 4) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by ring
          _ ≤ (R₁ * R₂) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hr1_4 hr2_4)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h4PQ : 4 * P₁ * Q < 9 * (R₁ * R₂) := by
      have h1 : 2 * P₁ < 3 * R₁ := by
        have hle : P₁ ≤ sig₁ := by rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_zpe hr1_pr hr1_3 (2 * a₁))
      have h2 : 2 * Q < 3 * R₂ := by
        have hle : Q ≤ sig₂ := by rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right Q hc₂_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_zpe hr2_pr hr2_3 (2 * a₂))
      calc 4 * P₁ * Q = (2 * P₁) * (2 * Q) := by ring
        _ < (3 * R₁) * (3 * R₂) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 9 * (R₁ * R₂) := by ring
    have h4P₂4 : 4 * P₂ ^ 4 < 729 * c ^ 4 * P₁ * Q := by
      have h3 : 64 * P₁ ^ 3 * Q ^ 3 < 729 * (R₁ * R₂) ^ 3 := by
        have h := Nat.pow_lt_pow_left h4PQ (by decide : 3 ≠ 0)
        have hlhs : (4 * P₁ * Q) ^ 3 = 64 * P₁ ^ 3 * Q ^ 3 := by ring
        have hrhs : (9 * (R₁ * R₂)) ^ 3 = 729 * (R₁ * R₂) ^ 3 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (16 * P₁ ^ 3 * Q ^ 3) * (4 * P₂ ^ 4) <
          (16 * P₁ ^ 3 * Q ^ 3) * (729 * c ^ 4 * P₁ * Q) := by
        calc (16 * P₁ ^ 3 * Q ^ 3) * (4 * P₂ ^ 4) = (64 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 := by ring
          _ < (729 * (R₁ * R₂) ^ 3) * P₂ ^ 4 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hP₂_pos 4)
          _ = 729 * (P₂ ^ 4 * (R₁ * R₂) ^ 3) := by ring
          _ < 729 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
          _ = (16 * P₁ ^ 3 * Q ^ 3) * (729 * c ^ 4 * P₁ * Q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2n4 : c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h22 : 4 * P₂ ^ 22 < 11664 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := by
        calc P₂ ^ 22 = P₂ ^ 8 * P₂ ^ 7 * P₂ ^ 7 := by ring
          _ ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 7))
                (Nat.pow_le_pow_left hP₂_le_Q 7)
      calc 4 * P₂ ^ 22 ≤ (4 * P₂ ^ 4) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) := by
            have := Nat.mul_le_mul_left 4 hle; linarith
        _ < (729 * c ^ 4 * P₁ * Q) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) :=
            Nat.mul_lt_mul_of_pos_right h4P₂4
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 7)) (pow_pos hQ_pos 7))
        _ = 729 * (c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 729 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 11664 * n ^ 4 := by ring
    omega

/-- Helper A for Branch b-small: `r₁ ∣ c` gives `P₂ ^ 22 < 64 * n ^ 4 < 1000000 * n ^ 4`. -/
private theorem mixed_sm_of_dvd_c_zpe {n P₂ A B c c₁ r₁ : ℕ}
    (hP₂_pos : 0 < P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_3 : 3 ≤ r₁) (hc_pos : 0 < c) (hc₁_1 : 1 ≤ c₁)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * A)
    (h2n4 : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4)
    (hr1_c : r₁ ∣ c) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hr1_le_c : r₁ ≤ c := Nat.le_of_dvd hc_pos hr1_c
  have hP₂_lt : P₂ < 2 * c ^ 2 := by
    have hA_le : A ≤ r₁ ^ 2 + r₁ + 1 := by
      rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right A hc₁_1
    have hr1_sq : r₁ ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hr1_le_c 2
    have h1 : r₁ + 1 < r₁ ^ 2 := by nlinarith
    omega
  have hP₂2_lt : P₂ ^ 2 < 4 * c ^ 4 := by
    have h := Nat.pow_lt_pow_left hP₂_lt (by decide : 2 ≠ 0)
    have hrhs : (2 * c ^ 2) ^ 2 = 4 * c ^ 4 := by ring
    rwa [hrhs] at h
  have h22 : P₂ ^ 22 < 64 * n ^ 4 := by
    have hle : P₂ ^ 22 ≤ P₂ ^ 6 * A ^ 8 * B ^ 8 := by
      calc P₂ ^ 22 = P₂ ^ 6 * P₂ ^ 8 * P₂ ^ 8 := by ring
        _ ≤ P₂ ^ 6 * A ^ 8 * B ^ 8 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 8))
              (Nat.pow_le_pow_left hP₂_le_B 8)
    calc P₂ ^ 22 ≤ P₂ ^ 6 * A ^ 8 * B ^ 8 := hle
      _ = P₂ ^ 2 * (P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ < (4 * c ^ 4) * (P₂ ^ 4 * A ^ 8 * B ^ 8) :=
          Nat.mul_lt_mul_of_pos_right hP₂2_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos (by omega) 8)) (pow_pos (by omega) 8))
      _ = 4 * (c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ < 4 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
      _ = 64 * n ^ 4 := by ring
  omega

/-- Helper B for Branch b-small: `r₁ ∣ A ^ 2 + A + 1` (with `r₁ ^ 2 + r₁ + 1 = c₁ * A`)
yields `A < 18 * c₁ ^ 3`, coupled with `c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * c₂ * B` to give
`P₂ ^ 23 < 419904 * n ^ 4 ⇒ P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem mixed_sm_of_dvd_quad_zpe {n P₂ A B c c₀ c₁ c₂ r₁ : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_3 : 3 ≤ r₁) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * A)
    (hsm_bd : c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * c₂ * B)
    (h2n4 : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4)
    (hr1_quad : r₁ ∣ A ^ 2 + A + 1) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₂_pos : 0 < P₂ := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hr1_dvd_c1 : r₁ ∣ c₁ ^ 2 + c₁ + 1 := by
    have hd1 : r₁ ∣ c₁ ^ 2 * (A ^ 2 + A + 1) := dvd_mul_of_dvd_right hr1_quad (c₁ ^ 2)
    have hid : c₁ ^ 2 * (A ^ 2 + A + 1) =
        r₁ * (r₁ ^ 3 + 2 * r₁ ^ 2 + (c₁ + 3) * r₁ + (c₁ + 2)) + (c₁ ^ 2 + c₁ + 1) := by
      calc c₁ ^ 2 * (A ^ 2 + A + 1) = (c₁ * A) ^ 2 + c₁ * (c₁ * A) + c₁ ^ 2 := by ring
        _ = (r₁ ^ 2 + r₁ + 1) ^ 2 + c₁ * (r₁ ^ 2 + r₁ + 1) + c₁ ^ 2 := by rw [← hσ1]
        _ = r₁ * (r₁ ^ 3 + 2 * r₁ ^ 2 + (c₁ + 3) * r₁ + (c₁ + 2)) + (c₁ ^ 2 + c₁ + 1) := by ring
    rw [hid] at hd1
    exact (Nat.dvd_add_right (dvd_mul_right r₁ _)).mp hd1
  have hr1_le : r₁ ≤ 3 * c₁ ^ 2 := by
    have h1 : r₁ ≤ c₁ ^ 2 + c₁ + 1 := Nat.le_of_dvd (by positivity) hr1_dvd_c1
    have h2 : c₁ ≤ c₁ ^ 2 := Nat.le_self_pow (by decide) c₁
    have h3 : 1 ≤ c₁ ^ 2 := Nat.one_le_pow 2 c₁ hc₁_1
    omega
  have hA_lt : A < 18 * c₁ ^ 3 := by
    have hmul : c₁ * A < c₁ * (18 * c₁ ^ 3) := by
      calc c₁ * A = r₁ ^ 2 + r₁ + 1 := hσ1.symm
        _ < 2 * r₁ ^ 2 := by
            have h1 : r₁ + 1 < r₁ ^ 2 := by nlinarith
            omega
        _ ≤ 2 * (3 * c₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr1_le 2)
        _ = c₁ * (18 * c₁ ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hA4_lt : A ^ 4 < 26244 * c ^ 4 * B := by
    have hA2 : A ^ 2 < 324 * c₁ ^ 6 := by
      have h := Nat.pow_lt_pow_left hA_lt (by decide : 2 ≠ 0)
      have hrhs : (18 * c₁ ^ 3) ^ 2 = 324 * c₁ ^ 6 := by ring
      rwa [hrhs] at h
    have hmul : c₁ ^ 2 * A ^ 4 < c₁ ^ 2 * (26244 * c₀ ^ 4 * c₁ ^ 4 * c₂ * B) := by
      calc c₁ ^ 2 * A ^ 4 = (c₁ ^ 2 * A ^ 2) * A ^ 2 := by ring
        _ < (81 * c₀ ^ 4 * c₂ * B) * (324 * c₁ ^ 6) := Nat.mul_lt_mul_of_lt_of_lt hsm_bd hA2
        _ = c₁ ^ 2 * (26244 * c₀ ^ 4 * c₁ ^ 4 * c₂ * B) := by ring
    have hstep : A ^ 4 < 26244 * (c₀ ^ 4 * c₁ ^ 4 * c₂) * B := by
      have h := Nat.lt_of_mul_lt_mul_left hmul; linarith
    have hc_le : c₀ ^ 4 * c₁ ^ 4 * c₂ ≤ c ^ 4 := by
      rw [hc_eq]
      have h1 : 1 ≤ c₂ ^ 3 := Nat.one_le_pow 3 c₂ hc₂_1
      calc c₀ ^ 4 * c₁ ^ 4 * c₂ = (c₀ ^ 4 * c₁ ^ 4 * c₂) * 1 := (mul_one _).symm
        _ ≤ (c₀ ^ 4 * c₁ ^ 4 * c₂) * c₂ ^ 3 := Nat.mul_le_mul_left _ h1
        _ = (c₀ * c₁ * c₂) ^ 4 := by ring
    exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 26244 hc_le))
  have h23 : P₂ ^ 23 < 419904 * n ^ 4 := by
    have hle : P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 12 * B ^ 7 := by
      calc P₂ ^ 23 = P₂ ^ 4 * P₂ ^ 12 * P₂ ^ 7 := by ring
        _ ≤ P₂ ^ 4 * A ^ 12 * B ^ 7 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 12))
              (Nat.pow_le_pow_left hP₂_le_B 7)
    calc P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 12 * B ^ 7 := hle
      _ = A ^ 4 * (P₂ ^ 4 * A ^ 8 * B ^ 7) := by ring
      _ < (26244 * c ^ 4 * B) * (P₂ ^ 4 * A ^ 8 * B ^ 7) :=
          Nat.mul_lt_mul_of_pos_right hA4_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 8)) (pow_pos hB_pos 7))
      _ = 26244 * (c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ < 26244 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
      _ = 419904 * n ^ 4 := by ring
  have h17_mul : 17 * P₂ ^ 22 ≤ P₂ ^ 23 := by
    rw [show (23 : ℕ) = 1 + 22 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hP₂_17
  omega

/-- Helper C for Branch b-small in Regime III-2b (`A = P₁, B = P₂, r₁ ^ 2 ∣ P₂ ^ 2 + P₂ + 1`):
exact mod-`r₁^2` identity forces `r₁ < 8 * c₁ * w ⇒ P₂ < 8 * r₁ < 24 * c₀ * r₂ ⇒ P₂ ^ 23 < 5308416 * n ^ 4`. -/
private theorem mixed_sm_iii2b_A_eq_P1_zpe {n P₁ P₂ c₀ c₁ c₂ r₁ r₂ w : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁) (hr1_3 : 3 ≤ r₁) (hr1_lt_P₂ : r₁ < P₂)
    (hc₁_1 : 1 ≤ c₁) (hw_1 : 1 ≤ w)
    (h2wP2 : 2 * w * P₂ = P₁ + 1) (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * P₁)
    (hr1_sq_dvd : r₁ ^ 2 ∣ P₂ ^ 2 + P₂ + 1)
    (hsm : r₁ < 3 * c₀ * r₂) (hr2_4 : r₂ ^ 4 < c₂ * P₂)
    (h2n4 : c₀ ^ 4 * c₂ * P₂ ^ 4 * P₁ ^ 8 * P₂ ^ 8 < 16 * n ^ 4) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hP₂_pos : 0 < P₂ := by omega
  -- Mod-`r₁^2` reduction of `(2 * w * c₁) ^ 2 * (P₂ ^ 2 + P₂ + 1)`:
  have hX : 2 * w * c₁ * P₂ = r₁ ^ 2 + r₁ + (c₁ + 1) := by
    calc 2 * w * c₁ * P₂ = c₁ * (2 * w * P₂) := by ring
      _ = c₁ * (P₁ + 1) := by rw [h2wP2]
      _ = c₁ * P₁ + c₁ := by ring
      _ = r₁ ^ 2 + r₁ + (c₁ + 1) := by rw [← hσ1]; ring
  set rem : ℕ := (2 * c₁ * w + 2 * c₁ + 2) * r₁ +
      (4 * c₁ ^ 2 * w ^ 2 + 2 * c₁ ^ 2 * w + 2 * c₁ * w + c₁ ^ 2 + 2 * c₁ + 1)
  have hr1_dvd_rem : r₁ ^ 2 ∣ rem := by
    have hd : r₁ ^ 2 ∣ (2 * w * c₁) ^ 2 * (P₂ ^ 2 + P₂ + 1) :=
      dvd_mul_of_dvd_right hr1_sq_dvd ((2 * w * c₁) ^ 2)
    have hid : (2 * w * c₁) ^ 2 * (P₂ ^ 2 + P₂ + 1) =
        r₁ ^ 2 * (r₁ ^ 2 + 2 * r₁ + 2 * c₁ * w + 2 * c₁ + 3) + rem := by
      have h1 : (2 * w * c₁) ^ 2 * (P₂ ^ 2 + P₂ + 1) =
          (2 * w * c₁ * P₂) ^ 2 + (2 * w * c₁) * (2 * w * c₁ * P₂) + (2 * w * c₁) ^ 2 := by ring
      rw [h1, hX]; dsimp only [rem]; ring
    rw [hid] at hd
    exact (Nat.dvd_add_right (dvd_mul_right (r₁ ^ 2) _)).mp hd
  have hr1_le_rem : r₁ ^ 2 ≤ rem := Nat.le_of_dvd (by dsimp only [rem]; positivity) hr1_dvd_rem
  set U : ℕ := c₁ * w
  have hU1 : 1 ≤ U := Nat.mul_pos hc₁_1 hw_1
  have hc1_le_U : c₁ ≤ U := by dsimp only [U]; simpa only [mul_one] using Nat.mul_le_mul_left c₁ hw_1
  have hr1_lt_8U : r₁ < 8 * U := by
    have hrem_le : rem ≤ 6 * U * r₁ + 12 * U ^ 2 := by
      have hc1_sq : c₁ ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hc1_le_U 2
      have hU_le_U2 : U ≤ U ^ 2 := Nat.le_self_pow (by decide) U
      have h1_le_U2 : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U hU1
      have hc1U : c₁ * U ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right U hc1_le_U
      have hc1_le_U2 : c₁ ≤ U ^ 2 := le_trans hc1_le_U hU_le_U2
      have hrem_U : rem = (2 * U + 2 * c₁ + 2) * r₁ +
          (4 * U ^ 2 + 2 * (c₁ * U) + 2 * U + c₁ ^ 2 + 2 * c₁ + 1) := by
        dsimp only [rem, U]; ring
      have hlin : (2 * U + 2 * c₁ + 2) * r₁ ≤ 6 * U * r₁ :=
        Nat.mul_le_mul_right r₁ (by omega)
      have hconst_le : 4 * U ^ 2 + 2 * (c₁ * U) + 2 * U + c₁ ^ 2 + 2 * c₁ + 1 ≤ 12 * U ^ 2 := by
        have h2c : 2 * (c₁ * U) ≤ 2 * U ^ 2 := Nat.mul_le_mul_left 2 hc1U
        have h2U : 2 * U ≤ 2 * U ^ 2 := Nat.mul_le_mul_left 2 hU_le_U2
        have h2c1 : 2 * c₁ ≤ 2 * U ^ 2 := Nat.mul_le_mul_left 2 hc1_le_U2
        omega
      rw [hrem_U]
      exact Nat.add_le_add hlin hconst_le
    by_contra hge
    have h8U : 8 * U ≤ r₁ := by omega
    have h2 : 6 * U * r₁ + 12 * U ^ 2 < r₁ ^ 2 := by
      have h6 : 6 * U * r₁ * 8 ≤ 6 * r₁ ^ 2 := by
        calc 6 * U * r₁ * 8 = 6 * (8 * U) * r₁ := by ring
          _ ≤ 6 * r₁ * r₁ := Nat.mul_le_mul_right r₁ (Nat.mul_le_mul_left 6 h8U)
          _ = 6 * r₁ ^ 2 := by ring
      have h12 : 12 * U ^ 2 * 64 ≤ 12 * r₁ ^ 2 := by
        calc 12 * U ^ 2 * 64 = 12 * (8 * U) ^ 2 := by ring
          _ ≤ 12 * r₁ ^ 2 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left h8U 2)
      have h64 : 64 * (6 * U * r₁ + 12 * U ^ 2) < 64 * r₁ ^ 2 := by
        have hpos : 0 < r₁ ^ 2 := pow_pos (by omega) 2
        omega
      exact Nat.lt_of_mul_lt_mul_left h64
    omega
  have hc1_le_r1 : c₁ ≤ r₁ := by
    by_contra hgt
    have hge : r₁ + 1 ≤ c₁ := by omega
    have hr1_lt_P1 : r₁ + 1 ≤ P₁ := by omega
    have hprod : (r₁ + 1) * (r₁ + 1) ≤ c₁ * P₁ := Nat.mul_le_mul hge hr1_lt_P1
    have hid : (r₁ + 1) * (r₁ + 1) = r₁ ^ 2 + 2 * r₁ + 1 := by ring
    omega
  have hP₂_lt_8r1 : P₂ < 8 * r₁ := by
    have hmul : r₁ * P₂ < r₁ * (8 * r₁) := by
      calc r₁ * P₂ < (8 * U) * P₂ := Nat.mul_lt_mul_of_pos_right hr1_lt_8U hP₂_pos
        _ = 4 * (2 * w * c₁ * P₂) := by dsimp only [U]; ring
        _ = 4 * (r₁ ^ 2 + r₁ + (c₁ + 1)) := by rw [hX]
        _ ≤ 4 * (r₁ ^ 2 + 2 * r₁ + 1) := by omega
        _ < r₁ * (8 * r₁) := by
            have h3 : 3 ≤ r₁ := hr1_3
            have : 4 * (r₁ ^ 2 + 2 * r₁ + 1) < 8 * r₁ ^ 2 := by nlinarith
            linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hP₂_lt : P₂ < 24 * c₀ * r₂ := by
    calc P₂ < 8 * r₁ := hP₂_lt_8r1
      _ < 8 * (3 * c₀ * r₂) := Nat.mul_lt_mul_of_pos_left hsm (by decide)
      _ = 24 * c₀ * r₂ := by ring
  have hP₂4_lt : P₂ ^ 4 < 24 ^ 4 * c₀ ^ 4 * c₂ * P₂ := by
    have h4 : P₂ ^ 4 < 24 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left hP₂_lt (by decide : 4 ≠ 0)
      have hrhs : (24 * c₀ * r₂) ^ 4 = 24 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by ring
      rwa [hrhs] at h
    have hc₀_pos : 0 < c₀ := by
      rcases Nat.eq_zero_or_pos c₀ with rfl | hp
      · simp only [mul_zero, zero_mul] at hsm; omega
      · exact hp
    calc P₂ ^ 4 < 24 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := h4
      _ < 24 ^ 4 * c₀ ^ 4 * (c₂ * P₂) :=
          Nat.mul_lt_mul_of_pos_left hr2_4 (Nat.mul_pos (by decide) (pow_pos hc₀_pos 4))
      _ = 24 ^ 4 * c₀ ^ 4 * c₂ * P₂ := by ring
  have h23 : P₂ ^ 23 < 24 ^ 4 * 16 * n ^ 4 := by
    have hle : P₂ ^ 23 ≤ P₂ ^ 8 * P₁ ^ 8 * P₂ ^ 7 := by
      calc P₂ ^ 23 = P₂ ^ 8 * P₂ ^ 8 * P₂ ^ 7 := by ring
        _ ≤ P₂ ^ 8 * P₁ ^ 8 * P₂ ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_lt_P₁.le 8))
    calc P₂ ^ 23 ≤ P₂ ^ 8 * P₁ ^ 8 * P₂ ^ 7 := hle
      _ = P₂ ^ 4 * (P₂ ^ 4 * P₁ ^ 8 * P₂ ^ 7) := by ring
      _ < (24 ^ 4 * c₀ ^ 4 * c₂ * P₂) * (P₂ ^ 4 * P₁ ^ 8 * P₂ ^ 7) :=
          Nat.mul_lt_mul_of_pos_right hP₂4_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 8)) (pow_pos hP₂_pos 7))
      _ = 24 ^ 4 * (c₀ ^ 4 * c₂ * P₂ ^ 4 * P₁ ^ 8 * P₂ ^ 8) := by ring
      _ < 24 ^ 4 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
      _ = 24 ^ 4 * 16 * n ^ 4 := by ring
  have h17_mul : 17 * P₂ ^ 22 ≤ P₂ ^ 23 := by
    rw [show (23 : ℕ) = 1 + 22 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hP₂_17
  have hconst : 24 ^ 4 * 16 ≤ 17 * 1000000 := by norm_num
  have hn4_pos : 0 < n ^ 4 := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at h23; omega
    · exact pow_pos hp 4
  have h1 : 17 * P₂ ^ 22 < 17 * (1000000 * n ^ 4) :=
    lt_of_le_of_lt h17_mul (lt_of_lt_of_le h23
      (by calc 24 ^ 4 * 16 * n ^ 4 ≤ (17 * 1000000) * n ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = 17 * (1000000 * n ^ 4) := by ring))
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Two-prime mixed engine (`a₁ = 1, 2 ≤ a₂`) for `P₂ ^ 22 < 1000000 * n ^ 4`, parameterized
by the exact Branch b-small handler `hbranch_sm`. -/
private theorem engine_two_primes_mixed_22_zpe {n P₂ A B b₀ c c₀ c₁ c₂ r₁ r₂ a₂ : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_3 : 3 ≤ r₁) (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (hc₀_1 : 1 ≤ c₀) (hc₀_od : Odd c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * A) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * B)
    (hmaster_gt : c₀ * (r₁ ^ 2 + r₁ + 1) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ (2 * a₂))
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ (2 * a₂) -
      c₀ * (r₁ ^ 2 + r₁ + 1) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * A * B)
    (h2n_gt : c * P₂ * A ^ 2 * B ^ 2 < 2 * n)
    (hbranch_sm : r₁ < 3 * c₀ * r₂ → r₂ ^ 4 < c₂ * B →
      c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * c₂ * B →
      c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 →
      c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 →
      P₂ ^ 22 < 1000000 * n ^ 4) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hP₂_pos : 0 < P₂ := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  set R₂ := r₂ ^ (2 * a₂)
  set sig₂ := σ 1 R₂
  set Δ := 2 * b₀ ^ 2 * r₁ ^ 2 * R₂ - c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂
  have hΔ_eq : 2 * b₀ ^ 2 * r₁ ^ 2 * R₂ = c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂ + Δ := by
    dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1) =
      c₀ * r₂ * r₁ ^ 2 * R₂ + c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by
    calc 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1)
          = (r₂ - 1) * (2 * b₀ ^ 2 * r₁ ^ 2 * R₂) + c₀ * (r₁ ^ 2 + r₁ + 1) := by ring
      _ = (r₂ - 1) * (c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂ + Δ) + c₀ * (r₁ ^ 2 + r₁ + 1) := by rw [hΔ_eq]
      _ = c₀ * (r₁ ^ 2 + r₁ + 1) * (1 + (r₂ - 1) * sig₂) + (r₂ - 1) * Δ := by ring
      _ = c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ * R₂) + (r₂ - 1) * Δ := by rw [hgeom2]
      _ = c₀ * r₂ * r₁ ^ 2 * R₂ + c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r₂ - 1) ≠ c₀ * r₂ := by
    intro heq
    have hod : Odd (c₀ * r₂) := hc₀_od.mul hr2_od
    have hev : Even (2 * b₀ ^ 2 * (r₂ - 1)) := ⟨b₀ ^ 2 * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  have h2n4_full : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
    have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
    have hlhs : (c * P₂ * A ^ 2 * B ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
    have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  have h2n4 : c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
    have hc_le : c₀ ^ 4 * c₂ ≤ c ^ 4 := by
      rw [hc_eq]
      have h1 : 1 ≤ c₁ ^ 4 * c₂ ^ 3 := Nat.mul_pos (pow_pos hc₁_1 4) (pow_pos hc₂_1 3)
      calc c₀ ^ 4 * c₂ = (c₀ ^ 4 * c₂) * 1 := (mul_one _).symm
        _ ≤ (c₀ ^ 4 * c₂) * (c₁ ^ 4 * c₂ ^ 3) := Nat.mul_le_mul_left _ h1
        _ = (c₀ * c₁ * c₂) ^ 4 := by ring
    calc c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8
          = (c₀ ^ 4 * c₂) * (P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ ≤ c ^ 4 * (P₂ ^ 4 * A ^ 8 * B ^ 8) := Nat.mul_le_mul_right _ hc_le
      _ = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      _ < 16 * n ^ 4 := h2n4_full
  have hr2_4 : r₂ ^ 4 < c₂ * B := by
    rw [← hσ2]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
      (prime_pow_lt_sigma_zpe hr2_pr (by omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Branch a: `R₂ < 2 * c₀ ⇒ B < 3 * c ⇒ P₂ ^ 6 < 6 * n`.
    have hR2_lt : R₂ < 2 * c₀ := by
      have h1 : (2 * b₀ ^ 2 * (r₂ - 1) + 1) * (r₁ ^ 2 * R₂) ≤ (c₀ * r₂) * (r₁ ^ 2 * R₂) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * b₀ ^ 2 * (r₂ - 1) + 1) * (r₁ ^ 2 * R₂) =
          2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ := by ring
      have h3 : (c₀ * r₂) * (r₁ ^ 2 * R₂) = c₀ * r₂ * r₁ ^ 2 * R₂ := by ring
      have h4 : r₁ ^ 2 * R₂ < c₀ * (r₁ ^ 2 + r₁ + 1) := by
        rw [h2, h3] at h1
        have hpos : 0 < (r₂ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
        have hlt1 : 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ <
            2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1) := by rw [hid]; omega
        exact Nat.lt_of_add_lt_add_left hlt1
      have h5 : r₁ ^ 2 + r₁ + 1 < 2 * r₁ ^ 2 := by
        have : 3 * r₁ ≤ r₁ * r₁ := Nat.mul_le_mul_right r₁ hr1_3; rw [sq]; omega
      have hmul : r₁ ^ 2 * R₂ < r₁ ^ 2 * (2 * c₀) := by
        calc r₁ ^ 2 * R₂ < c₀ * (r₁ ^ 2 + r₁ + 1) := h4
          _ < c₀ * (2 * r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h5 hc₀_1
          _ = r₁ ^ 2 * (2 * c₀) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hB_lt : B < 3 * c := by
      have h2B : 2 * B < 3 * R₂ := by
        have hle : B ≤ sig₂ := by rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right B hc₂_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_zpe hr2_pr hr2_3 (2 * a₂))
      have hc₀_le_c : c₀ ≤ c := by
        rw [hc_eq]
        have h1 : 1 ≤ c₁ * c₂ := Nat.mul_pos hc₁_1 hc₂_1
        have h2 := Nat.mul_le_mul_left c₀ h1; linarith
      omega
    have h6 : P₂ ^ 6 < 6 * n := by
      have hle : P₂ ^ 6 ≤ B * (P₂ * A ^ 2 * B ^ 2) := by
        calc P₂ ^ 6 = P₂ * (P₂ * P₂ ^ 2 * P₂ ^ 2) := by ring
          _ ≤ B * (P₂ * A ^ 2 * B ^ 2) :=
              Nat.mul_le_mul hP₂_le_B
                (Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left hP₂_le_A 2))
                  (Nat.pow_le_pow_left hP₂_le_B 2))
      calc P₂ ^ 6 ≤ B * (P₂ * A ^ 2 * B ^ 2) := hle
        _ < (3 * c) * (P₂ * A ^ 2 * B ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hB_lt
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hA_pos 2)) (pow_pos hB_pos 2))
        _ = 3 * (c * P₂ * A ^ 2 * B ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
        _ = 6 * n := by ring
    exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) h6
  · by_cases hsm : r₁ < 3 * c₀ * r₂
    · have hc1A_lt : c₁ * A < 9 * c₀ ^ 2 * r₂ ^ 2 := by
        rw [← hσ1]
        have h1 : r₁ + 1 ≤ 3 * c₀ * r₂ := by omega
        have h2 : (r₁ + 1) ^ 2 ≤ (3 * c₀ * r₂) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₁ + 1) ^ 2 = r₁ ^ 2 + 2 * r₁ + 1 := by ring
        have h4 : (3 * c₀ * r₂) ^ 2 = 9 * c₀ ^ 2 * r₂ ^ 2 := by ring
        omega
      have hc1A2 : c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * c₂ * B := by
        have hsq : c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hc1A_lt (by decide : 2 ≠ 0)
          have hlhs : (c₁ * A) ^ 2 = c₁ ^ 2 * A ^ 2 := by ring
          have hrhs : (9 * c₀ ^ 2 * r₂ ^ 2) ^ 2 = 81 * c₀ ^ 4 * r₂ ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        calc c₁ ^ 2 * A ^ 2 < 81 * c₀ ^ 4 * r₂ ^ 4 := hsq
          _ < 81 * c₀ ^ 4 * (c₂ * B) := Nat.mul_lt_mul_of_pos_left hr2_4 (by positivity)
          _ = 81 * c₀ ^ 4 * c₂ * B := by ring
      exact hbranch_sm hsm hr2_4 hc1A2 h2n4_full h2n4
    · have h3le : 3 * c₀ * r₂ ≤ r₁ := by omega
      have h5r : 5 * r₁ ^ 2 * R₂ < 9 * r₂ * Δ := by
        have h1 : (c₀ * r₂ + 1) * (r₁ ^ 2 * R₂) ≤ (2 * b₀ ^ 2 * (r₂ - 1)) * (r₁ ^ 2 * R₂) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (c₀ * r₂ + 1) * (r₁ ^ 2 * R₂) = c₀ * r₂ * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ := by ring
        have h3 : (2 * b₀ ^ 2 * (r₂ - 1)) * (r₁ ^ 2 * R₂) = 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ := by ring
        have h4 : r₁ ^ 2 * R₂ < c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by
          have hc₀_pos : 0 < c₀ * (r₁ ^ 2 + r₁ + 1) := by positivity
          omega
        have hsub : 9 * (c₀ * r₂ * (r₁ + 1) * R₂) ≤ 4 * r₁ ^ 2 * R₂ := by
          have h3r1 : 3 * (r₁ + 1) ≤ 4 * r₁ := by omega
          calc 9 * (c₀ * r₂ * (r₁ + 1) * R₂) = (3 * c₀ * r₂) * (3 * (r₁ + 1)) * R₂ := by ring
            _ ≤ r₁ * (4 * r₁) * R₂ := Nat.mul_le_mul_right R₂ (Nat.mul_le_mul h3le h3r1)
            _ = 4 * r₁ ^ 2 * R₂ := by ring
        have hlt_r2 : (r₂ - 1) * Δ < r₂ * Δ := Nat.mul_lt_mul_of_pos_right (by omega : r₂ - 1 < r₂) hΔ_pos
        have h4' : 9 * (r₁ ^ 2 * R₂) < 9 * (c₀ * r₂ * (r₁ + 1) * R₂) + 9 * ((r₂ - 1) * Δ) := by
          have := Nat.mul_lt_mul_of_pos_left h4 (by decide : 0 < 9); rwa [Nat.mul_add] at this
        have hsub' : 9 * (c₀ * r₂ * (r₁ + 1) * R₂) ≤ 4 * (r₁ ^ 2 * R₂) := by
          simpa only [mul_assoc] using hsub
        have hlt_r2' : 9 * ((r₂ - 1) * Δ) < 9 * (r₂ * Δ) := Nat.mul_lt_mul_of_pos_left hlt_r2 (by decide)
        have h5' : 5 * (r₁ ^ 2 * R₂) < 9 * (r₂ * Δ) := by omega
        simpa only [mul_assoc] using h5'
      have h4AB : 4 * c₁ * c₂ * A * B < 9 * r₁ ^ 2 * R₂ := by
        have h1 : 2 * (c₁ * A) < 3 * r₁ ^ 2 := by rw [← hσ1]; exact two_mul_quad_lt_three_sq_zpe hr1_3
        have h2 : 2 * (c₂ * B) < 3 * R₂ := by
          rw [← hσ2]; exact two_mul_sigma_lt_three_mul_zpe hr2_pr hr2_3 (2 * a₂)
        calc 4 * c₁ * c₂ * A * B = (2 * (c₁ * A)) * (2 * (c₂ * B)) := by ring
          _ < (3 * r₁ ^ 2) * (3 * R₂) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 9 * r₁ ^ 2 * R₂ := by ring
      have h10P₂ : 10 * P₂ < 81 * c₀ * r₂ := by
        have hmul : (2 * c₁ * c₂ * A * B) * (10 * P₂) < (2 * c₁ * c₂ * A * B) * (81 * c₀ * r₂) := by
          calc (2 * c₁ * c₂ * A * B) * (10 * P₂) = 5 * P₂ * (4 * c₁ * c₂ * A * B) := by ring
            _ < 5 * P₂ * (9 * r₁ ^ 2 * R₂) := Nat.mul_lt_mul_of_pos_left h4AB (by omega)
            _ = 9 * P₂ * (5 * r₁ ^ 2 * R₂) := by ring
            _ < 9 * P₂ * (9 * r₂ * Δ) := Nat.mul_lt_mul_of_pos_left h5r (by omega)
            _ = 81 * r₂ * (P₂ * Δ) := by ring
            _ < 81 * r₂ * (2 * c * A * B) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by positivity)
            _ = (2 * c₁ * c₂ * A * B) * (81 * c₀ * r₂) := by rw [hc_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h10_4 : 10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * c₂ * B := by
        have h4 : 10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left h10P₂ (by decide : 4 ≠ 0)
          have hlhs : (10 * P₂) ^ 4 = 10 ^ 4 * P₂ ^ 4 := by ring
          have hrhs : (81 * c₀ * r₂) ^ 4 = 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        calc 10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := h4
          _ < 81 ^ 4 * c₀ ^ 4 * (c₂ * B) := Nat.mul_lt_mul_of_pos_left hr2_4 (by positivity)
          _ = 81 ^ 4 * c₀ ^ 4 * c₂ * B := by ring
      have h23 : 10 ^ 4 * P₂ ^ 23 < 81 ^ 4 * 16 * n ^ 4 := by
        have hle : P₂ ^ 23 ≤ P₂ ^ 8 * A ^ 8 * B ^ 7 := by
          calc P₂ ^ 23 = P₂ ^ 8 * P₂ ^ 8 * P₂ ^ 7 := by ring
            _ ≤ P₂ ^ 8 * A ^ 8 * B ^ 7 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 8))
                  (Nat.pow_le_pow_left hP₂_le_B 7)
        calc 10 ^ 4 * P₂ ^ 23 ≤ (10 ^ 4 * P₂ ^ 4) * (P₂ ^ 4 * A ^ 8 * B ^ 7) := by
              have := Nat.mul_le_mul_left (10 ^ 4) hle; linarith
          _ < (81 ^ 4 * c₀ ^ 4 * c₂ * B) * (P₂ ^ 4 * A ^ 8 * B ^ 7) :=
              Nat.mul_lt_mul_of_pos_right h10_4
                (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 8)) (pow_pos hB_pos 7))
          _ = 81 ^ 4 * (c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
          _ < 81 ^ 4 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
          _ = 81 ^ 4 * 16 * n ^ 4 := by ring
      have h17_mul : 10 ^ 4 * 17 * P₂ ^ 22 ≤ 10 ^ 4 * P₂ ^ 23 := by
        have : 17 * P₂ ^ 22 ≤ P₂ ^ 23 := by
          rw [show (23 : ℕ) = 1 + 22 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hP₂_17
        calc 10 ^ 4 * 17 * P₂ ^ 22 = 10 ^ 4 * (17 * P₂ ^ 22) := by ring
          _ ≤ 10 ^ 4 * P₂ ^ 23 := Nat.mul_le_mul_left _ this
      have hconst : 81 ^ 4 * 16 ≤ 1000000 * (10 ^ 4 * 17) := by norm_num
      have hmul : (10 ^ 4 * 17) * P₂ ^ 22 < (10 ^ 4 * 17) * (1000000 * n ^ 4) := by
        calc (10 ^ 4 * 17) * P₂ ^ 22 = 10 ^ 4 * 17 * P₂ ^ 22 := by ring
          _ ≤ 10 ^ 4 * P₂ ^ 23 := h17_mul
          _ < 81 ^ 4 * 16 * n ^ 4 := h23
          _ ≤ (1000000 * (10 ^ 4 * 17)) * n ^ 4 := Nat.mul_le_mul_right _ hconst
          _ = (10 ^ 4 * 17) * (1000000 * n ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul

/-- Unified parity elimination engine for `P₂ ^ 22 < 1000000 * n ^ 4` closing BOTH Regime II
and Regime III-2b! -/
private theorem parity_engine_p2_pow_22_zpe {n P₁ P₂ Q b c : ℕ}
    (hP₁_pr : P₁.Prime) (hQ_pr : Q.Prime)
    (hP₂_17 : 17 ≤ P₂) (hP₂_od : Odd P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hb_pos : 0 < b) (hb_od : Odd b) (hb_lt : ∀ r ∈ b.primeFactors, r < P₂)
    (hσb_eq : σ 1 (b ^ 2) = c * P₁ * Q) (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n)
    (hsm_P1 : ∀ {r₁ r₂ c₀ c₁ c₂ : ℕ}, r₁ ∈ b.primeFactors → r₁.Prime → Odd r₁ → 3 ≤ r₁ →
      1 ≤ c₀ → 1 ≤ c₁ → 1 ≤ c₂ → c = c₀ * c₁ * c₂ → r₁ ^ 2 + r₁ + 1 = c₁ * P₁ →
      r₁ < 3 * c₀ * r₂ → r₂ ^ 4 < c₂ * Q → c₁ ^ 2 * P₁ ^ 2 < 81 * c₀ ^ 4 * c₂ * Q →
      c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 →
      c₀ ^ 4 * c₂ * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 → P₂ ^ 22 < 1000000 * n ^ 4)
    (hsm_Q : ∀ {r₁ r₂ c₀ c₁ c₂ : ℕ}, r₁ ∈ b.primeFactors → r₁.Prime → Odd r₁ → 3 ≤ r₁ →
      1 ≤ c₀ → 1 ≤ c₁ → 1 ≤ c₂ → c = c₀ * c₁ * c₂ → r₁ ^ 2 + r₁ + 1 = c₁ * Q →
      r₁ < 3 * c₀ * r₂ → r₂ ^ 4 < c₂ * P₁ → c₁ ^ 2 * Q ^ 2 < 81 * c₀ ^ 4 * c₂ * P₁ →
      c ^ 4 * P₂ ^ 4 * Q ^ 8 * P₁ ^ 8 < 16 * n ^ 4 →
      c₀ ^ 4 * c₂ * P₂ ^ 4 * Q ^ 8 * P₁ ^ 8 < 16 * n ^ 4 → P₂ ^ 22 < 1000000 * n ^ 4) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hσb_od : Odd (σ 1 (b ^ 2)) := odd_sigma_one_sq_of_odd_zpe hb_od
  have hdvd_prod : P₁ * Q ∣ ∏ r ∈ b.primeFactors, σ 1 (r ^ (2 * b.factorization r)) := by
    rw [← sigma_sq_eq_prod_components_zpe hb_pos, hσb_eq]; exact ⟨c, by ring⟩
  rcases prime_mul_prime_dvd_finset_prod_zpe b.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * b.factorization r))) hP₁_pr hQ_pr hdvd_prod with
    ⟨r, hr_mem, hdvd_r⟩ | ⟨r₁, hr1_mem, r₂, hr2_mem, hne, hdvd_1, hdvd_2⟩
  · have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_od : Odd r := odd_of_dvd_odd_zpe hb_od (Nat.dvd_of_mem_primeFactors hr_mem)
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
    have ha1 : 1 ≤ b.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
    exact engine_single_prime_22_zpe hP₂_17 hP₂_le_Q hQ_le_P₁ hr_pr hr_od hr3 (hb_lt r hr_mem)
      hP₂_od ha1 hb_pos rfl hσb_eq hσb_od hσb_lt hΔ_lt h2n_gt hdvd_r
  · have hr1_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr1_mem
    have hr2_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr2_mem
    have hr1_od : Odd r₁ := odd_of_dvd_odd_zpe hb_od (Nat.dvd_of_mem_primeFactors hr1_mem)
    have hr2_od : Odd r₂ := odd_of_dvd_odd_zpe hb_od (Nat.dvd_of_mem_primeFactors hr2_mem)
    have hr1_3 : 3 ≤ r₁ := by have := hr1_pr.two_le; have := Nat.odd_iff.mp hr1_od; omega
    have hr2_3 : 3 ≤ r₂ := by have := hr2_pr.two_le; have := Nat.odd_iff.mp hr2_od; omega
    set a₁ := b.factorization r₁
    set a₂ := b.factorization r₂
    have ha1_1 : 1 ≤ a₁ :=
      (hr1_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr1_mem)
    have ha2_1 : 1 ≤ a₂ :=
      (hr2_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr2_mem)
    have hcop12 : Nat.Coprime (r₁ ^ a₁) (r₂ ^ a₂) :=
      ((Nat.coprime_primes hr1_pr hr2_pr).mpr hne).pow a₁ a₂
    have h12_dvd : r₁ ^ a₁ * r₂ ^ a₂ ∣ b :=
      hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd b r₁) (Nat.ordProj_dvd b r₂)
    set b₀ := b / (r₁ ^ a₁ * r₂ ^ a₂)
    have hb_eq : b = b₀ * (r₁ ^ a₁ * r₂ ^ a₂) := (Nat.div_mul_cancel h12_dvd).symm
    have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos h12_dvd)
      (Nat.mul_pos (pow_pos hr1_pr.pos a₁) (pow_pos hr2_pr.pos a₂))
    have hcop_b₀1 : Nat.Coprime b₀ r₁ := by
      rw [Nat.coprime_comm]
      refine hr1_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
      have h : r₁ ^ (a₁ + 1) ∣ b := by
        rw [hb_eq, pow_succ]; obtain ⟨u, hu⟩ := hdiv; exact ⟨u * r₂ ^ a₂, by rw [hu]; ring⟩
      have hle : a₁ + 1 ≤ b.factorization r₁ := (hr1_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
      omega
    have hcop_b₀2 : Nat.Coprime b₀ r₂ := by
      rw [Nat.coprime_comm]
      refine hr2_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
      have h : r₂ ^ (a₂ + 1) ∣ b := by
        rw [hb_eq, pow_succ]; obtain ⟨u, hu⟩ := hdiv; exact ⟨u * r₁ ^ a₁, by rw [hu]; ring⟩
      have hle : a₂ + 1 ≤ b.factorization r₂ := (hr2_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
      omega
    have hb2_eq : b ^ 2 = b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      rw [hb_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm a₁ 2, mul_comm a₂ 2]; ring
    set c₀ := σ 1 (b₀ ^ 2)
    set c₁ := σ 1 (r₁ ^ (2 * a₁)) / P₁
    set c₂ := σ 1 (r₂ ^ (2 * a₂)) / Q
    have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = c₁ * P₁ := (Nat.div_mul_cancel hdvd_1).symm
    have hσ2_eq : σ 1 (r₂ ^ (2 * a₂)) = c₂ * Q := (Nat.div_mul_cancel hdvd_2).symm
    have hσb_split : σ 1 (b ^ 2) = c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by
      have hcopA : Nat.Coprime (b₀ ^ 2) (r₁ ^ (2 * a₁)) := (hcop_b₀1.pow_left 2).pow_right (2 * a₁)
      have hcopB : Nat.Coprime (b₀ ^ 2 * r₁ ^ (2 * a₁)) (r₂ ^ (2 * a₂)) :=
        ((hcop_b₀2.pow_left 2).pow_right (2 * a₂)).mul_left
          (((Nat.coprime_primes hr1_pr hr2_pr).mpr hne).pow (2 * a₁) (2 * a₂))
      rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime hcopB,
        isMultiplicative_sigma.map_mul_of_coprime hcopA]
    have hc_eq : c = c₀ * c₁ * c₂ := by
      have hmul : (P₁ * Q) * c = (P₁ * Q) * (c₀ * c₁ * c₂) := by
        calc (P₁ * Q) * c = c * P₁ * Q := by ring
          _ = σ 1 (b ^ 2) := hσb_eq.symm
          _ = c₀ * (c₁ * P₁) * (c₂ * Q) := by rw [hσb_split, hσ1_eq, hσ2_eq]
          _ = (P₁ * Q) * (c₀ * c₁ * c₂) := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pr.pos hQ_pr.pos) hmul
    have hc₀_od : Odd c₀ :=
      odd_of_dvd_odd_zpe hσb_od ⟨σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)), by rw [hσb_split]; ring⟩
    have hc₀_1 : 1 ≤ c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
    have hc₁_1 : 1 ≤ c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h0 | hp
      · rw [h0, zero_mul] at hσ1_eq
        have := prime_pow_lt_sigma_zpe hr1_pr (by omega : 1 ≤ 2 * a₁); omega
      · exact hp
    have hc₂_1 : 1 ≤ c₂ := by
      rcases Nat.eq_zero_or_pos c₂ with h0 | hp
      · rw [h0, zero_mul] at hσ2_eq
        have := prime_pow_lt_sigma_zpe hr2_pr (by omega : 1 ≤ 2 * a₂); omega
      · exact hp
    have hmaster_gt : c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
        2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      have h2b : 2 * b ^ 2 = 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by rw [hb2_eq]; ring
      rwa [← hσb_split, ← h2b]
    have hΔ_lt' : P₂ * (2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) -
        c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * P₁ * Q := by
      have h2b : 2 * b ^ 2 = 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by rw [hb2_eq]; ring
      rwa [← hσb_split, ← h2b]
    have hc₀_lt : c₀ < 2 * b₀ ^ 2 := by
      have h1 : r₁ ^ (2 * a₁) < σ 1 (r₁ ^ (2 * a₁)) := prime_pow_lt_sigma_zpe hr1_pr (by omega)
      have h2 : r₂ ^ (2 * a₂) < σ 1 (r₂ ^ (2 * a₂)) := prime_pow_lt_sigma_zpe hr2_pr (by omega)
      have hmul : (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * c₀ <
          (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * (2 * b₀ ^ 2) := by
        calc (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * c₀ = c₀ * (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) := by ring
          _ < c₀ * (σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hc₀_1
          _ = c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by ring
          _ < 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := hmaster_gt
          _ = (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * (2 * b₀ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_cases ha1_ge2 : 2 ≤ a₁ <;> by_cases ha2_ge2 : 2 ≤ a₂
    · exact engine_two_primes_ge2_ge2_22_zpe hP₂_17 hP₂_le_Q hQ_le_P₁ hr1_pr hr1_od hr1_3 ha1_ge2
        hr2_pr hr2_od hr2_3 ha2_ge2 hc₀_1 hc₀_od hc₁_1 hc₂_1 hc_eq hσ1_eq hσ2_eq hmaster_gt
        hΔ_lt' h2n_gt
    · have ha2_eq1 : a₂ = 1 := by omega
      have hσ2_sq : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr2_pr
      rw [hσ2_sq] at hσ2_eq hmaster_gt hΔ_lt'
      rw [ha2_eq1, mul_one] at hmaster_gt hΔ_lt'
      have hgt' : c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁)) <
          2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) := by linarith
      have hΔ' : P₂ * (2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) -
          c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁))) < 2 * c * Q * P₁ := by
        have hL : 2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) = 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2 := by ring
        have hR : c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁)) =
            c₀ * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) := by ring
        have hRHS : 2 * c * Q * P₁ = 2 * c * P₁ * Q := by ring
        rw [hL, hR, hRHS]; exact hΔ_lt'
      exact engine_two_primes_mixed_22_zpe hP₂_17 hP₂_le_Q (le_trans hP₂_le_Q hQ_le_P₁)
        hr2_3 hr1_pr hr1_od hr1_3 ha1_ge2 hc₀_1 hc₀_od hc₂_1 hc₁_1
        (by rw [hc_eq]; ring) hσ2_eq hσ1_eq hgt' hΔ' (by convert h2n_gt using 1; ring)
        (fun hsm hr4 hcA h2f h2c ↦ hsm_Q hr2_mem hr2_pr hr2_od hr2_3 hc₀_1 hc₂_1 hc₁_1
          (by rw [hc_eq]; ring) hσ2_eq hsm hr4 hcA h2f h2c)
    · have ha1_eq1 : a₁ = 1 := by omega
      have hσ1_sq : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr1_pr
      rw [hσ1_sq] at hσ1_eq hmaster_gt hΔ_lt'
      rw [ha1_eq1, mul_one] at hmaster_gt hΔ_lt'
      exact engine_two_primes_mixed_22_zpe hP₂_17 (le_trans hP₂_le_Q hQ_le_P₁) hP₂_le_Q
        hr1_3 hr2_pr hr2_od hr2_3 ha2_ge2 hc₀_1 hc₀_od hc₁_1 hc₂_1
        hc_eq hσ1_eq hσ2_eq hmaster_gt hΔ_lt' h2n_gt
        (fun hsm hr4 hcA h2f h2c ↦ hsm_P1 hr1_mem hr1_pr hr1_od hr1_3 hc₀_1 hc₁_1 hc₂_1
          hc_eq hσ1_eq hsm hr4 hcA h2f h2c)
    · have ha1_eq1 : a₁ = 1 := by omega
      have ha2_eq1 : a₂ = 1 := by omega
      have hσ1_sq : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr1_pr
      have hσ2_sq : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hr2_pr
      rw [hσ1_sq] at hσ1_eq hΔ_lt'
      rw [hσ2_sq] at hσ2_eq hΔ_lt'
      rw [ha1_eq1, ha2_eq1, mul_one] at hΔ_lt'
      exact engine_two_primes_a1_a1_22_zpe hP₂_17 hP₂_le_Q hQ_le_P₁ hr1_3 hr1_od hr2_3 hr2_od hne
        hc₀_1 hc₁_1 hc₂_1 hc_eq hc₀_lt hσ1_eq hσ2_eq hΔ_lt' h2n_gt

private theorem regime_I_b3_impossible_zpe {P₁ P₂ : ℕ}
    (hP₁_od : Odd P₁) (hP₂_od : Odd P₂) (hP₂_3 : 3 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (h1 : P₁ ∣ P₂ ^ 2 + P₂ + 1) (h2 : P₂ ^ 2 ∣ P₁ ^ 2 + P₁ + 1) : False := by
  obtain ⟨k, hk⟩ := h1
  have hP₂_sum_od : Odd (P₂ ^ 2 + P₂ + 1) := by
    obtain ⟨u, rfl⟩ := hP₂_od; exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
  have hk_od : Odd k := odd_of_dvd_odd_zpe hP₂_sum_od ⟨P₁, by rw [hk, mul_comm]⟩
  have hP₂_2_le : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od hP₂_lt_P₁
  have hk_lt_P₂ : k < P₂ := by
    have hmul : P₁ * k < P₁ * P₂ := by
      calc P₁ * k = P₂ ^ 2 + P₂ + 1 := hk.symm
        _ < (P₂ + 2) * P₂ := by nlinarith
        _ ≤ P₁ * P₂ := Nat.mul_le_mul_right P₂ hP₂_2_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hk_le : k + 2 ≤ P₂ := odd_prime_ge_of_gt_zpe hk_od hP₂_od hk_lt_P₂
  have hcong : P₂ ^ 2 ∣ k ^ 2 + k + 1 + (k + 2) * P₂ := by
    have hmul_dvd : P₂ ^ 2 ∣ k ^ 2 * (P₁ ^ 2 + P₁ + 1) := dvd_mul_of_dvd_right h2 (k ^ 2)
    have hid : k ^ 2 * (P₁ ^ 2 + P₁ + 1) =
        P₂ ^ 2 * (P₂ ^ 2 + 2 * P₂ + 3 + k) + (k ^ 2 + k + 1 + (k + 2) * P₂) := by
      calc k ^ 2 * (P₁ ^ 2 + P₁ + 1) = (P₁ * k) ^ 2 + k * (P₁ * k) + k ^ 2 := by ring
        _ = (P₂ ^ 2 + P₂ + 1) ^ 2 + k * (P₂ ^ 2 + P₂ + 1) + k ^ 2 := by rw [← hk]
        _ = P₂ ^ 2 * (P₂ ^ 2 + 2 * P₂ + 3 + k) + (k ^ 2 + k + 1 + (k + 2) * P₂) := by ring
    rw [hid] at hmul_dvd
    exact (Nat.dvd_add_right (dvd_mul_right (P₂ ^ 2) _)).mp hmul_dvd
  have hlt2 : k ^ 2 + k + 1 + (k + 2) * P₂ < 2 * P₂ ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := hcong
  have hm1 : m = 1 := by
    have hpos : 0 < P₂ ^ 2 * m := by rw [← hm]; positivity
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp only [mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      · exact hp
    have hm_lt2 : m < 2 := by
      by_contra hge
      have h2le : 2 * P₂ ^ 2 ≤ P₂ ^ 2 * m := by
        have := Nat.mul_le_mul_left (P₂ ^ 2) (by omega : 2 ≤ m); linarith
      omega
    omega
  rw [hm1, mul_one] at hm
  have hsq : (2 * P₂ - (k + 2)) ^ 2 = 5 * k ^ 2 + 8 * k + 8 := by
    zify [show k + 2 ≤ 2 * P₂ by omega]
    have hmZ : (P₂ : ℤ) ^ 2 = (k : ℤ) ^ 2 + (k : ℤ) + 1 + ((k : ℤ) + 2) * (P₂ : ℤ) := by
      exact_mod_cast hm.symm
    linear_combination 4 * hmZ
  have hmod_rhs : (5 * k ^ 2 + 8 * k + 8) % 8 = 5 := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_od
    have hk8 : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hsq_mod : k ^ 2 % 8 = 1 := by rw [sq, Nat.mul_mod]; interval_cases h : k % 8 <;> omega
    have h1 : (5 * k ^ 2 + 8 * k + 8) % 8 = ((5 * k ^ 2) % 8 + (8 * k + 8) % 8) % 8 := by
      rw [add_assoc, Nat.add_mod]
    rw [h1, Nat.mul_mod, hsq_mod]; omega
  have hmod_lhs : ((2 * P₂ - (k + 2)) ^ 2) % 8 ≠ 5 := by
    set x := 2 * P₂ - (k + 2)
    have hx8 : x % 8 < 8 := Nat.mod_lt x (by decide)
    rw [sq, Nat.mul_mod]; interval_cases h : x % 8 <;> omega
  rw [hsq] at hmod_lhs
  exact hmod_lhs hmod_rhs

/-- **Regime II (`P.p = P₂, P.α = 1, e(P₁) = 1`)** for `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem regime_II_22_zpe {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_pr : P₁.Prime) (hP₁_od : Odd P₁) (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂)
    (hP₂_17 : 17 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp2 : P.p = P₂)
    (hP₁_m : P₁ ∈ P.m.primeFactors) (he1 : P.m.factorization P₁ = 1)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_zpe P
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  set b := P.m / P₁
  have hm_eq : P.m = P₁ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₁_m)) hP₁_pr.pos
  have hb_od : Odd b := by
    have hb_dvd_n : b ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right
        (dvd_pow ⟨P₁, by change P.m = b * P₁; rw [hm_eq, mul_comm]⟩ (by decide)) _
    exact odd_of_dvd_odd_zpe hodd hb_dvd_n
  have hcop_P1_b : Nat.Coprime P₁ b := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h2 : P₁ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₁ hd
    have := (hP₁_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
  have hcop_P2_b : Nat.Coprime P₂ b := by
    rw [← hp2]; exact P.hcop.coprime_dvd_right ⟨P₁, by change P.m = b * P₁; rw [hm_eq, mul_comm]⟩
  have hb_lt : ∀ r ∈ b.primeFactors, r < P₂ := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_b : r ∣ b := Nat.dvd_of_mem_primeFactors hr
    have hr_ne_P₁ : r ≠ P₁ := fun heq ↦ (hP₁_pr.coprime_iff_not_dvd.mp hcop_P1_b) (heq ▸ hr_dvd_b)
    have hr_ne_P₂ : r ≠ P₂ := fun heq ↦ (hP₂_pr.coprime_iff_not_dvd.mp hcop_P2_b) (heq ▸ hr_dvd_b)
    have hr_n : r ∈ n.primeFactors := by
      have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_b P₁
      refine Nat.mem_primeFactors.mpr ⟨hr_pr, ?_, hperf.2.ne'⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide)) _
    have := hle_P₂ r hr_n hr_ne_P₁; omega
  have hn_eq2 : n = P₂ * P₁ ^ 2 * b ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P₂ * P₁ ^ 2 * b ^ 2
    rw [hα1, pow_one, hp2, hm_eq]; ring
  have hcop_A_b2 : Nat.Coprime (P₂ * P₁ ^ 2) (b ^ 2) :=
    (hcop_P2_b.mul_left (hcop_P1_b.pow_left 2)).pow_right 2
  have hcop_P2_P12 : Nat.Coprime P₂ (P₁ ^ 2) :=
    ((Nat.coprime_primes hP₂_pr hP₁_pr).mpr hP₂_lt_P₁.ne).pow_right 2
  have hbal : (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2) = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by
    calc (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2)
          = σ 1 P₂ * σ 1 (P₁ ^ 2) * σ 1 (b ^ 2) := by
            rw [sigma_prime_pow_one_eq_zpe hP₂_pr, sigma_prime_pow_two_eq_zpe hP₁_pr]
      _ = σ 1 (P₂ * P₁ ^ 2) * σ 1 (b ^ 2) := by rw [isMultiplicative_sigma.map_mul_of_coprime hcop_P2_P12]
      _ = σ 1 (P₂ * P₁ ^ 2 * b ^ 2) := (isMultiplicative_sigma.map_mul_of_coprime hcop_A_b2).symm
      _ = 2 * n := by rw [← hn_eq2, hσ_n]
      _ = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by rw [hn_eq2]; ring
  have hcop_P1_P21 : Nat.Coprime P₁ (P₂ + 1) := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h2 := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od hP₂_lt_P₁
    have := Nat.le_of_dvd (Nat.succ_pos P₂) hd; omega
  have hcop_P1_sum : Nat.Coprime P₁ (P₁ ^ 2 + P₁ + 1) := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
    exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
  have hP₁2_dvd_σb : P₁ ^ 2 ∣ σ 1 (b ^ 2) :=
    ((hcop_P1_P21.mul_right hcop_P1_sum).pow_left 2).dvd_of_dvd_mul_left ⟨2 * P₂ * b ^ 2, by linarith⟩
  set c := σ 1 (b ^ 2) / P₁ ^ 2
  have hσb_eq : σ 1 (b ^ 2) = c * P₁ * P₁ := by
    have h' := (Nat.div_mul_cancel hP₁2_dvd_σb).symm
    change σ 1 (b ^ 2) = c * P₁ ^ 2 at h'; rw [h']; ring
  have h2P2b2 : 2 * P₂ * b ^ 2 = c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by
    have hmul : P₁ ^ 2 * (2 * P₂ * b ^ 2) = P₁ ^ 2 * (c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1)) := by
      calc P₁ ^ 2 * (2 * P₂ * b ^ 2) = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by ring
        _ = (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2) := hbal.symm
        _ = (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * (c * P₁ * P₁) := by rw [hσb_eq]
        _ = P₁ ^ 2 * (c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1)) := by ring
    exact Nat.mul_left_cancel (pow_pos hP₁_pr.pos 2) hmul
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, zero_mul, zero_mul] at h2P2b2
      have : 0 < 2 * P₂ * b ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) hP₂_pr.pos) (pow_pos hb_pos 2)
      omega
    · exact hp
  have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
    have hmul : P₂ * σ 1 (b ^ 2) < P₂ * (2 * b ^ 2) := by
      calc P₂ * σ 1 (b ^ 2) = c * P₂ * P₁ ^ 2 := by rw [hσb_eq]; ring
        _ < c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self P₂) (by omega)) hc_pos
        _ = 2 * P₂ * b ^ 2 := h2P2b2.symm
        _ = P₂ * (2 * b ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * P₁ := by
    have hP₂2 : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od hP₂_lt_P₁
    have hP₂Δ : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) = c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) := by
      have hsub : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) + P₂ * σ 1 (b ^ 2) = P₂ * (2 * b ^ 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hσb_lt)]
      have h1 : P₂ * (2 * b ^ 2) = c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by linarith
      have h2 : P₂ * σ 1 (b ^ 2) = c * P₂ * P₁ ^ 2 := by rw [hσb_eq]; ring
      have h3 : c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) =
          c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) + c * P₂ * P₁ ^ 2 := by ring
      omega
    rw [hP₂Δ]
    have hlt_sq : (P₂ + 1) * (P₁ + 1) < P₁ ^ 2 := by
      have h1 : (P₂ + 1) * (P₁ + 1) ≤ (P₁ - 1) * (P₁ + 1) :=
        Nat.mul_le_mul_right (P₁ + 1) (by omega)
      have h2 : (P₁ - 1) * (P₁ + 1) + 1 = P₁ ^ 2 := by zify [show 1 ≤ P₁ by omega]; ring
      omega
    calc c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) < c * (2 * P₁ ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hc_pos
      _ = 2 * c * P₁ * P₁ := by ring
  have h2n_gt : c * P₂ * P₁ ^ 2 * P₁ ^ 2 < 2 * n := by
    calc c * P₂ * P₁ ^ 2 * P₁ ^ 2 = P₂ * P₁ ^ 2 * σ 1 (b ^ 2) := by rw [hσb_eq]; ring
      _ < P₂ * P₁ ^ 2 * (2 * b ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos hP₂_pr.pos (pow_pos hP₁_pr.pos 2))
      _ = 2 * n := by rw [hn_eq2]; ring
  have hsm_II : ∀ {r₁ r₂ c₀ c₁ c₂ : ℕ}, r₁ ∈ b.primeFactors → r₁.Prime → Odd r₁ → 3 ≤ r₁ →
      1 ≤ c₀ → 1 ≤ c₁ → 1 ≤ c₂ → c = c₀ * c₁ * c₂ → r₁ ^ 2 + r₁ + 1 = c₁ * P₁ →
      r₁ < 3 * c₀ * r₂ → r₂ ^ 4 < c₂ * P₁ → c₁ ^ 2 * P₁ ^ 2 < 81 * c₀ ^ 4 * c₂ * P₁ →
      c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * P₁ ^ 8 < 16 * n ^ 4 →
      c₀ ^ 4 * c₂ * P₂ ^ 4 * P₁ ^ 8 * P₁ ^ 8 < 16 * n ^ 4 → P₂ ^ 22 < 1000000 * n ^ 4 := by
    intro r₁ r₂ c₀ c₁ c₂ hr1_mem hr1_pr hr1_od hr1_3 _ hc₁_1 hc₂_1 hc_eq hσ1 _ _ hcA h2f _
    have hr1_b2 : r₁ ^ 2 ∣ c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by
      rw [← h2P2b2]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr1_mem) 2) _
    by_cases hr1_c : r₁ ∣ c
    · exact mixed_sm_of_dvd_c_zpe hP₂_pr.pos hP₂_lt_P₁.le hP₂_lt_P₁.le hr1_3 hc_pos hc₁_1 hσ1 h2f hr1_c
    · have hr1_rest : r₁ ^ 2 ∣ (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) :=
        ((hr1_pr.coprime_iff_not_dvd.mpr hr1_c).pow_left 2).dvd_of_dvd_mul_left
          (by convert hr1_b2 using 1; ring)
      by_cases hr1_P2 : r₁ ^ 2 ∣ P₂ + 1
      · exfalso
        have h2_dvd : 2 ∣ P₂ + 1 := by obtain ⟨u, hu⟩ := hP₂_od; exact ⟨u + 1, by omega⟩
        have h2r : 2 * r₁ ^ 2 ∣ P₂ + 1 :=
          (hr1_od.pow.coprime_two_left).mul_dvd_of_dvd_of_dvd h2_dvd hr1_P2
        have h2r_le : 2 * r₁ ^ 2 ≤ P₂ + 1 := Nat.le_of_dvd (Nat.succ_pos P₂) h2r
        have hP₁_le : P₁ ≤ r₁ ^ 2 + r₁ + 1 := by
          rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
        nlinarith
      · have hr1_sum : r₁ ∣ P₁ ^ 2 + P₁ + 1 := by
          by_contra hnd
          exact hr1_P2 (((hr1_pr.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_right hr1_rest)
        exact mixed_sm_of_dvd_quad_zpe hP₂_17 hP₂_lt_P₁.le hP₂_lt_P₁.le hr1_3 hc₁_1 hc₂_1
          hc_eq hσ1 hcA h2f hr1_sum
  exact parity_engine_p2_pow_22_zpe hP₁_pr hP₁_pr hP₂_17 hP₂_od hP₂_lt_P₁.le le_rfl
    hb_pos hb_od hb_lt hσb_eq hσb_lt hΔ_lt h2n_gt hsm_II hsm_II

/-- **Regime III (`P.p = P₁, P.α = 1, e(P₂) = 1`)** for `P₂ ^ 22 < 1000000 * n ^ 4`. -/
private theorem regime_III_22_zpe {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_pr : P₁.Prime) (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂)
    (hP₂_17 : 17 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (he2 : P.m.factorization P₂ = 1)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    P₂ ^ 22 < 1000000 * n ^ 4 := by
  by_cases hp_dvd : P.p ∣ P₂ ^ 2 + P₂ + 1
  · -- Regime III-1: plug `TP-U1` (`P₂ ^ 2 < 54 * t ^ 4`)!
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
      alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2 hp_dvd
    set t := σ 1 ((P.m / P₂) ^ 2) / P₂ ^ 2
    have hq2_54 : P₂ ^ 2 < 54 * t ^ 4 :=
      parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hP₂_m he2 hp_dvd (by omega)
    have hP₂5t : P₂ ^ 5 * t < 2 * n := by
      rw [h2n]
      have h1 : P₂ ^ 2 < P₂ ^ 2 + P₂ + 1 := by omega
      have h2 : P₂ < P.p + 1 := by omega
      calc P₂ ^ 5 * t = (P₂ ^ 2 * t) * (P₂ ^ 2 * P₂) := by ring
        _ < (P₂ ^ 2 * t) * ((P₂ ^ 2 + P₂ + 1) * (P.p + 1)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2)
              (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (by omega))
        _ = P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) * t * (P.p + 1) := by ring
    have h20 : P₂ ^ 20 * t ^ 4 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left hP₂5t (by decide : 4 ≠ 0)
      have hlhs : (P₂ ^ 5 * t) ^ 4 = P₂ ^ 20 * t ^ 4 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h864 : P₂ ^ 22 < 864 * n ^ 4 := by
      have hmul : t ^ 4 * P₂ ^ 22 < t ^ 4 * (864 * n ^ 4) := by
        calc t ^ 4 * P₂ ^ 22 = (P₂ ^ 20 * t ^ 4) * P₂ ^ 2 := by ring
          _ < (16 * n ^ 4) * (54 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h20 hq2_54
          _ = t ^ 4 * (864 * n ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega
  · -- Regime III-2: `¬ (P₁ ∣ P₂ ^ 2 + P₂ + 1)`
    have hm_pos : 0 < P.m := m_pos_zpe P
    have hσ_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    set b := P.m / P₂
    have hm_eq : P.m = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_pr.pos
    have hb_od : Odd b := by
      have hb_dvd_n : b ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right
          (dvd_pow ⟨P₂, by change P.m = b * P₂; rw [hm_eq, mul_comm]⟩ (by decide)) _
      exact odd_of_dvd_odd_zpe hodd hb_dvd_n
    have hcop_P2_b : Nat.Coprime P₂ b := by
      refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h2 : P₂ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₂ hd
      have := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hcop_P1_b : Nat.Coprime P₁ b := by
      rw [← hp1]; exact P.hcop.coprime_dvd_right ⟨P₂, by change P.m = b * P₂; rw [hm_eq, mul_comm]⟩
    have hb_lt : ∀ r ∈ b.primeFactors, r < P₂ := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_b : r ∣ b := Nat.dvd_of_mem_primeFactors hr
      have hr_ne_P₁ : r ≠ P₁ := fun heq ↦ (hP₁_pr.coprime_iff_not_dvd.mp hcop_P1_b) (heq ▸ hr_dvd_b)
      have hr_ne_P₂ : r ≠ P₂ := fun heq ↦ (hP₂_pr.coprime_iff_not_dvd.mp hcop_P2_b) (heq ▸ hr_dvd_b)
      have hr_n : r ∈ n.primeFactors := by
        have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_b P₂
        refine Nat.mem_primeFactors.mpr ⟨hr_pr, ?_, hperf.2.ne'⟩
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide)) _
      have := hle_P₂ r hr_n hr_ne_P₁; omega
    have hn_eq3 : n = P₁ * P₂ ^ 2 * b ^ 2 := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = P₁ * P₂ ^ 2 * b ^ 2
      rw [hα1, pow_one, hp1, hm_eq]; ring
    set h := (P₁ + 1) / 2
    have h2h : 2 * h = P₁ + 1 := by have := P.hp4; omega
    have hh_pos : 0 < h := by omega
    have hcop_A_b2 : Nat.Coprime (P₁ * P₂ ^ 2) (b ^ 2) :=
      (hcop_P1_b.mul_left (hcop_P2_b.pow_left 2)).pow_right 2
    have hcop_P1_P22 : Nat.Coprime P₁ (P₂ ^ 2) :=
      ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow_right 2
    have hbal : h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P₁ * P₂ ^ 2 * b ^ 2 := by
      have h2bal : 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by
        calc 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
              = (2 * h) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
          _ = σ 1 P₁ * σ 1 (P₂ ^ 2) * σ 1 (b ^ 2) := by
              rw [h2h, sigma_prime_pow_one_eq_zpe hP₁_pr, sigma_prime_pow_two_eq_zpe hP₂_pr]
          _ = σ 1 (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) := by
              rw [isMultiplicative_sigma.map_mul_of_coprime hcop_P1_P22]
          _ = σ 1 (P₁ * P₂ ^ 2 * b ^ 2) :=
              (isMultiplicative_sigma.map_mul_of_coprime hcop_A_b2).symm
          _ = 2 * n := by rw [← hn_eq3, hσ_n]
          _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by rw [hn_eq3]
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2bal
    have hσb_pos : 0 < σ 1 (b ^ 2) := by
      obtain ⟨u, hu⟩ := odd_sigma_one_sq_of_odd_zpe hb_od; omega
    have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
      have hmul : (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) < (P₁ * P₂ ^ 2) * (2 * b ^ 2) := by
        have h1 : P₁ * P₂ ^ 2 < 2 * h * (P₂ ^ 2 + P₂ + 1) := by
          rw [h2h]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (by omega)
        calc (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) < (2 * h * (P₂ ^ 2 + P₂ + 1)) * σ 1 (b ^ 2) :=
              Nat.mul_lt_mul_of_pos_right h1 hσb_pos
          _ = 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) := by ring
          _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by rw [hbal]
          _ = (P₁ * P₂ ^ 2) * (2 * b ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcop_P1_h : Nat.Coprime P₁ h :=
      hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hh_pos hd; omega
    have hcop_P1_sum : Nat.Coprime P₁ (P₂ ^ 2 + P₂ + 1) :=
      hP₁_pr.coprime_iff_not_dvd.mpr (hp1 ▸ hp_dvd)
    have hP₁_dvd_σb : P₁ ∣ σ 1 (b ^ 2) :=
      (hcop_P1_h.mul_right hcop_P1_sum).dvd_of_dvd_mul_left ⟨P₂ ^ 2 * b ^ 2, by linarith⟩
    have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
      refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
      exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
    by_cases hP₂2_h : P₂ ^ 2 ∣ h
    · have hP₁_gt : P₂ ^ 2 < P₁ := by
        have hle := Nat.le_of_dvd hh_pos hP₂2_h
        have hsq_ge : 289 ≤ P₂ ^ 2 := le_trans (by decide : 289 ≤ 17 ^ 2) (Nat.pow_le_pow_left hP₂_17 2)
        omega
      have h2b2_gt : P₁ < 2 * b ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hP₁_dvd_σb) hσb_lt
      have hP6 : P₂ ^ 6 < 2 * n := by
        calc P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * P₂ ^ 2 := by ring
          _ < P₁ * P₂ ^ 2 * P₁ :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_right hP₁_gt (pow_pos hP₂_pr.pos 2)) hP₁_gt
          _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h2b2_gt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
          _ = 2 * n := by rw [hn_eq3]; ring
      exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
    · by_cases hP₂_h : P₂ ∣ h
      · set w := h / P₂
        have hh_eq : h = P₂ * w := (Nat.mul_div_cancel' hP₂_h).symm
        have hw_pos : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hh_pos hP₂_h) hP₂_pr.pos
        have hP₂_ndvd_w : ¬ (P₂ ∣ w) := fun hd ↦ hP₂2_h (by rw [hh_eq, sq]; exact mul_dvd_mul_left P₂ hd)
        have hbal' : w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P₁ * P₂ * b ^ 2 := by
          have hmul : P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = P₂ * (P₁ * P₂ * b ^ 2) := by
            calc P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                  = (P₂ * w) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
              _ = P₁ * P₂ ^ 2 * b ^ 2 := by rw [← hh_eq, hbal]
              _ = P₂ * (P₁ * P₂ * b ^ 2) := by ring
          exact Nat.mul_left_cancel hP₂_pr.pos hmul
        have hP₂_dvd_σb : P₂ ∣ σ 1 (b ^ 2) :=
          ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_w).mul_right hcop_P2_sum).dvd_of_dvd_mul_left
            ⟨P₁ * b ^ 2, by linarith⟩
        have hP₁P₂_dvd : P₁ * P₂ ∣ σ 1 (b ^ 2) :=
          ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').mul_dvd_of_dvd_of_dvd
            hP₁_dvd_σb hP₂_dvd_σb
        set c := σ 1 (b ^ 2) / (P₁ * P₂)
        have hσb_eq : σ 1 (b ^ 2) = c * P₁ * P₂ := by
          have h' := (Nat.div_mul_cancel hP₁P₂_dvd).symm
          change σ 1 (b ^ 2) = c * (P₁ * P₂) at h'; rw [h']; ring
        have hb2_eq : b ^ 2 = c * w * (P₂ ^ 2 + P₂ + 1) := by
          have hmul : (P₁ * P₂) * b ^ 2 = (P₁ * P₂) * (c * w * (P₂ ^ 2 + P₂ + 1)) := by
            calc (P₁ * P₂) * b ^ 2 = P₁ * P₂ * b ^ 2 := by ring
              _ = w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := hbal'.symm
              _ = w * (P₂ ^ 2 + P₂ + 1) * (c * P₁ * P₂) := by rw [hσb_eq]
              _ = (P₁ * P₂) * (c * w * (P₂ ^ 2 + P₂ + 1)) := by ring
          exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pr.pos hP₂_pr.pos) hmul
        have hc_pos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | hp
          · rw [h0, zero_mul, zero_mul] at hb2_eq; have := pow_pos hb_pos 2; omega
          · exact hp
        have h2wP2 : 2 * w * P₂ = P₁ + 1 := by rw [← h2h, hh_eq]; ring
        have hΔ_eq : 2 * b ^ 2 - σ 1 (b ^ 2) = c * (P₁ + P₂ + 1 + 2 * w) := by
          have h2b : 2 * b ^ 2 = c * P₁ * P₂ + c * (P₁ + P₂ + 1 + 2 * w) := by
            calc 2 * b ^ 2 = c * ((2 * w * P₂) * P₂ + (2 * w * P₂) + 2 * w) := by rw [hb2_eq]; ring
              _ = c * ((P₁ + 1) * P₂ + (P₁ + 1) + 2 * w) := by rw [h2wP2]
              _ = c * P₁ * P₂ + c * (P₁ + P₂ + 1 + 2 * w) := by ring
          rw [hσb_eq]; omega
        have hΔ_lt_2cP1 : 2 * b ^ 2 - σ 1 (b ^ 2) < 2 * c * P₁ := by
          rw [hΔ_eq]
          have hlin : P₁ + P₂ + 1 + 2 * w < 2 * P₁ := by
            obtain ⟨w', hw'⟩ := Nat.exists_eq_add_of_le hw_pos
            obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le hP₂_17
            have hrel : 2 * (1 + w') * (17 + q') = P₁ + 1 := by rw [← hw', ← hq']; exact h2wP2
            have hid : 2 * (1 + w') * (17 + q') = 2 * w' * q' + 34 * w' + 2 * q' + 34 := by ring
            omega
          calc c * (P₁ + P₂ + 1 + 2 * w) < c * (2 * P₁) := Nat.mul_lt_mul_of_pos_left hlin hc_pos
            _ = 2 * c * P₁ := by ring
        have hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * P₂ := by
          calc P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < P₂ * (2 * c * P₁) :=
                Nat.mul_lt_mul_of_pos_left hΔ_lt_2cP1 hP₂_pr.pos
            _ = 2 * c * P₁ * P₂ := by ring
        have h2n_gt : c * P₂ * P₁ ^ 2 * P₂ ^ 2 < 2 * n := by
          calc c * P₂ * P₁ ^ 2 * P₂ ^ 2 = P₁ * P₂ ^ 2 * σ 1 (b ^ 2) := by rw [hσb_eq]; ring
            _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
            _ = 2 * n := by rw [hn_eq3]; ring
        refine parity_engine_p2_pow_22_zpe hP₁_pr hP₂_pr hP₂_17 hP₂_od le_rfl hP₂_lt_P₁.le
          hb_pos hb_od hb_lt hσb_eq hσb_lt hΔ_lt h2n_gt ?_ ?_
        · intro r₁ r₂ c₀ c₁ c₂ hr1_mem hr1_pr hr1_od hr1_3 _ hc₁_1 _ _ hσ1 hsm hr4 _ h2f h2c
          have hr1_b2 : r₁ ^ 2 ∣ c * w * (P₂ ^ 2 + P₂ + 1) := by
            rw [← hb2_eq]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr1_mem) 2
          by_cases hr1_c : r₁ ∣ c
          · exact mixed_sm_of_dvd_c_zpe hP₂_pr.pos hP₂_lt_P₁.le le_rfl hr1_3 hc_pos hc₁_1 hσ1 h2f hr1_c
          · have hr1_wsum : r₁ ^ 2 ∣ w * (P₂ ^ 2 + P₂ + 1) :=
              ((hr1_pr.coprime_iff_not_dvd.mpr hr1_c).pow_left 2).dvd_of_dvd_mul_left
                (by convert hr1_b2 using 1; ring)
            by_cases hr1_w : r₁ ∣ w
            · exfalso
              have hr1_le_w : r₁ ≤ w := Nat.le_of_dvd hw_pos hr1_w
              have hr1_P₂ : r₁ + 2 ≤ P₂ := odd_prime_ge_of_gt_zpe hr1_od hP₂_od (hb_lt r₁ hr1_mem)
              have hP₁_le : P₁ ≤ r₁ ^ 2 + r₁ + 1 := by
                rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
              have h1 : 2 * r₁ * (r₁ + 2) ≤ 2 * w * P₂ :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr1_le_w) hr1_P₂
              have h2 : 2 * r₁ * (r₁ + 2) = 2 * r₁ ^ 2 + 4 * r₁ := by ring
              have h3 : 3 * r₁ ≤ r₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₁ hr1_3
              omega
            · have hr1_sq_sum : r₁ ^ 2 ∣ P₂ ^ 2 + P₂ + 1 :=
                ((hr1_pr.coprime_iff_not_dvd.mpr hr1_w).pow_left 2).dvd_of_dvd_mul_left hr1_wsum
              exact mixed_sm_iii2b_A_eq_P1_zpe hP₂_17 hP₂_lt_P₁ hr1_3 (hb_lt r₁ hr1_mem)
                hc₁_1 hw_pos h2wP2 hσ1 hr1_sq_sum hsm hr4 h2c
        · intro r₁ r₂ c₀ c₁ c₂ hr1_mem hr1_pr _ hr1_3 _ hc₁_1 hc₂_1 hc_eq hσ1 _ _ hcA h2f _
          have hr1_b2 : r₁ ^ 2 ∣ c * w * (P₂ ^ 2 + P₂ + 1) := by
            rw [← hb2_eq]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr1_mem) 2
          by_cases hr1_c : r₁ ∣ c
          · exact mixed_sm_of_dvd_c_zpe hP₂_pr.pos le_rfl hP₂_lt_P₁.le hr1_3 hc_pos hc₁_1 hσ1 h2f hr1_c
          · have hr1_wsum : r₁ ^ 2 ∣ w * (P₂ ^ 2 + P₂ + 1) :=
              ((hr1_pr.coprime_iff_not_dvd.mpr hr1_c).pow_left 2).dvd_of_dvd_mul_left
                (by convert hr1_b2 using 1; ring)
            by_cases hr1_w2 : r₁ ^ 2 ∣ w
            · have hw_ge : r₁ ^ 2 ≤ w := Nat.le_of_dvd hw_pos hr1_w2
              have hP₂_lt_2w : P₂ < 2 * w := by
                have hle : P₂ ≤ r₁ ^ 2 + r₁ + 1 := by
                  rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₂ hc₁_1
                have h1 : r₁ + 1 < r₁ ^ 2 := by
                  calc r₁ + 1 < 3 * r₁ := by omega
                    _ ≤ r₁ * r₁ := Nat.mul_le_mul_right r₁ hr1_3
                    _ = r₁ ^ 2 := (sq r₁).symm
                omega
              have hP₁_ge : P₂ ^ 2 ≤ P₁ := by
                have h1 : P₂ ^ 2 < 2 * w * P₂ := by
                  rw [sq]; exact Nat.mul_lt_mul_of_pos_right hP₂_lt_2w hP₂_pr.pos
                omega
              have hP7 : P₂ ^ 7 < 2 * n := by
                calc P₂ ^ 7 = 1 * P₂ * (P₂ ^ 2) ^ 2 * P₂ ^ 2 := by ring
                  _ ≤ c * P₂ * P₁ ^ 2 * P₂ ^ 2 :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right P₂ hc_pos)
                        (Nat.pow_le_pow_left hP₁_ge 2))
                  _ < 2 * n := h2n_gt
              have hP6 : P₂ ^ 6 < 2 * n :=
                lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by decide)) hP7
              exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
            · have hr1_sum : r₁ ∣ P₂ ^ 2 + P₂ + 1 := by
                by_contra hnd
                exact hr1_w2 (((hr1_pr.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_right hr1_wsum)
              exact mixed_sm_of_dvd_quad_zpe hP₂_17 le_rfl hP₂_lt_P₁.le hr1_3 hc₁_1 hc₂_1
                hc_eq hσ1 hcA h2f hr1_sum
      · have hP₂2_dvd_σb : P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
          (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_h).mul_right hcop_P2_sum).pow_left 2).dvd_of_dvd_mul_left
            ⟨P₁ * b ^ 2, by linarith⟩
        have hprod_dvd : P₁ * P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
          hcop_P1_P22.mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂2_dvd_σb
        have h2b2_gt : P₁ * P₂ ^ 2 < 2 * b ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hprod_dvd) hσb_lt
        have hP6 : P₂ ^ 6 < 2 * n := by
          calc P₂ ^ 6 = P₂ * P₂ ^ 2 * (P₂ * P₂ ^ 2) := by ring
            _ < P₁ * P₂ ^ 2 * (P₁ * P₂ ^ 2) :=
                Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ (pow_pos hP₂_pr.pos 2))
                  (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ (pow_pos hP₂_pr.pos 2))
            _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2b2_gt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
            _ = 2 * n := by rw [hn_eq3]; ring
        exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6

/-- **Block 2 (`TP-U3`)**: 100% unconditional second-largest prime world record
`(nthLargestPrimeFactor n 2) ^ 11 < 1000 * n ^ 2` (`2/11 = 0.1818 < 4/21 < 1/5`). -/
theorem odd_perfect_second_prime_pow_eleven_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 2) ^ 11 < 1000 * n ^ 2 := by
  suffices h22 : (nthLargestPrimeFactor n 2) ^ 22 < 1000000 * n ^ 4 by
    by_contra hge
    have hle : (1000 * n ^ 2) ^ 2 ≤ ((nthLargestPrimeFactor n 2) ^ 11) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    have h1 : (1000 * n ^ 2) ^ 2 = 1000000 * n ^ 4 := by ring
    have h2 : ((nthLargestPrimeFactor n 2) ^ 11) ^ 2 = (nthLargestPrimeFactor n 2) ^ 22 := by ring
    omega
  obtain ⟨hω6, _, _, _, hP₂_17, _⟩ := top_primes_lower_bounds_zpe n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_pr, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hle_P₂ := (primeFactors_le_top_two_zpe (by omega : 2 ≤ omega n)).2
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := m_pos_zpe P
  set v₁ := n.factorization P₁
  set v₂ := n.factorization P₂
  have hv₁_1 : 1 ≤ v₁ :=
    (hP₁_pr.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hP₁_mem)
  have hv₂_1 : 1 ≤ v₂ :=
    (hP₂_pr.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hP₂_mem)
  have hcop_12 : Nat.Coprime (P₁ ^ v₁) (P₂ ^ v₂) :=
    ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow v₁ v₂
  have hA_dvd : P₁ ^ v₁ * P₂ ^ v₂ ∣ n :=
    hcop_12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n P₁) (Nat.ordProj_dvd n P₂)
  set B := n / (P₁ ^ v₁ * P₂ ^ v₂)
  have hn_eq : n = P₁ ^ v₁ * P₂ ^ v₂ * B := (Nat.mul_div_cancel' hA_dvd).symm
  have hB_pos : 0 < B :=
    Nat.div_pos (Nat.le_of_dvd hperf.2 hA_dvd)
      (Nat.mul_pos (pow_pos hP₁_pr.pos v₁) (pow_pos hP₂_pr.pos v₂))
  have hcop_P1_B : Nat.Coprime P₁ B := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : P₁ ^ (v₁ + 1) ∣ n := by
      rw [hn_eq, pow_succ]; obtain ⟨u, hu⟩ := hd; exact ⟨u * P₂ ^ v₂, by rw [hu]; ring⟩
    have hle : v₁ + 1 ≤ n.factorization P₁ := (hP₁_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp h
    omega
  have hcop_P2_B : Nat.Coprime P₂ B := by
    refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : P₂ ^ (v₂ + 1) ∣ n := by
      rw [hn_eq, pow_succ]; obtain ⟨u, hu⟩ := hd; exact ⟨u * P₁ ^ v₁, by rw [hu]; ring⟩
    have hle : v₂ + 1 ≤ n.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp h
    omega
  have hcop_AB : Nat.Coprime (P₁ ^ v₁ * P₂ ^ v₂) B :=
    (hcop_P1_B.pow_left v₁).mul_left (hcop_P2_B.pow_left v₂)
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_eq : σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂) * σ 1 B = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := by
    calc σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂) * σ 1 B
          = σ 1 (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B := by rw [isMultiplicative_sigma.map_mul_of_coprime hcop_12]
      _ = σ 1 (P₁ ^ v₁ * P₂ ^ v₂ * B) := (isMultiplicative_sigma.map_mul_of_coprime hcop_AB).symm
      _ = 2 * n := by rw [← hn_eq, hσ_n]
      _ = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := by rw [hn_eq]; ring
  have hσB_pos : 0 < σ 1 B := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr hB_pos.ne'⟩
  have hσB_lt : σ 1 B < 2 * B := by
    have h1 : P₁ ^ v₁ < σ 1 (P₁ ^ v₁) := prime_pow_lt_sigma_zpe hP₁_pr hv₁_1
    have h2 : P₂ ^ v₂ < σ 1 (P₂ ^ v₂) := prime_pow_lt_sigma_zpe hP₂_pr hv₂_1
    have hmul : (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B < (P₁ ^ v₁ * P₂ ^ v₂) * (2 * B) := by
      calc (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B < (σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂)) * σ 1 B :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hσB_pos
        _ = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := hσ_eq
        _ = (P₁ ^ v₁ * P₂ ^ v₂) * (2 * B) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hval_spec : ∀ r ∈ n.primeFactors,
      (r = P.p ∧ n.factorization r = P.α) ∨
      (r ≠ P.p ∧ r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧
        1 ≤ P.m.factorization r) := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    by_cases hrp : r = P.p
    · left; refine ⟨hrp, ?_⟩
      have hm_r : P.m.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left
        intro hd; exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (hrp ▸ hd)
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
        hrp, P.hp_prime.factorization_self, smul_eq_mul, mul_one, ← hrp, hm_r, smul_zero, add_zero]
    · right
      have hr_m : r ∈ P.m.primeFactors := by
        have hpf := (omega_and_radical_eq_of_params n P).1
        rw [hpf, Finset.mem_insert] at hr; exact hr.resolve_left hrp
      have hp_r : P.p.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left
        intro hd; exact hrp ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hd)
      have hn_r : n.factorization r = 2 * P.m.factorization r := by
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
          hp_r, smul_zero, zero_add, smul_eq_mul]
      have he1 : 1 ≤ P.m.factorization r :=
        (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      exact ⟨hrp, hr_m, hn_r, he1⟩
  by_cases h6 : 6 ≤ v₁ + v₂
  · have hP₂6 : P₂ ^ 6 < 2 * n := by
      have hle : P₂ ^ 6 ≤ P₁ ^ v₁ * P₂ ^ v₂ := by
        calc P₂ ^ 6 ≤ P₂ ^ (v₁ + v₂) := Nat.pow_le_pow_right hP₂_pr.pos h6
          _ = P₂ ^ v₁ * P₂ ^ v₂ := pow_add P₂ v₁ v₂
          _ ≤ P₁ ^ v₁ * P₂ ^ v₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP₂_lt_P₁.le v₁)
      have hn_ge : P₁ ^ v₁ * P₂ ^ v₂ ≤ n := Nat.le_of_dvd hperf.2 hA_dvd
      omega
    exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP₂6
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hval_spec P₁ hP₁_mem with ⟨hp1, hv1_eq⟩ | ⟨_, hP₁_m, hv1_eq, he1_1⟩
  · rcases hval_spec P₂ hP₂_mem with ⟨hp2, _⟩ | ⟨_, hP₂_m, hv2_eq, he2_1⟩
    · omega
    · rcases hα_cases with hα1 | hα5
      · have hv1_1 : v₁ = 1 := by dsimp only [v₁]; rw [hv1_eq, hα1]
        have he2_cases : P.m.factorization P₂ = 1 ∨ P.m.factorization P₂ = 2 := by
          dsimp only [v₂] at h6; omega
        rcases he2_cases with he2_eq1 | he2_eq2
        · exact regime_III_22_zpe hodd hperf P hα1 hP₁_pr hP₂_pr hP₂_od hP₂_17 hP₂_lt_P₁
            hp1.symm hP₂_m he2_eq1 hle_P₂
        · have hv2_4 : v₂ = 4 := by dsimp only [v₂]; rw [hv2_eq, he2_eq2]
          rw [hv1_1, hv2_4, pow_one] at hn_eq hσ_eq
          rw [sigma_prime_pow_one_eq_zpe hP₁_pr] at hσ_eq
          have hP₂4_dvd : P₂ ^ 4 ∣ (P₁ + 1) * σ 1 B :=
            ((prime_coprime_sigma_one_prime_pow hP₂_pr 4).pow_left 4).dvd_of_dvd_mul_left ⟨2 * P₁ * B, by linarith⟩
          by_cases hP₂2_σB : P₂ ^ 2 ∣ σ 1 B
          · have h2B : P₂ ^ 2 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₂2_σB) hσB_lt
            have hP6 : P₂ ^ 6 < 2 * n := by
              calc P₂ ^ 6 = 1 * P₂ ^ 4 * P₂ ^ 2 := by ring
                _ < P₁ * P₂ ^ 4 * (2 * B) :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_right hP₁_pr.one_lt (pow_pos hP₂_pr.pos 4)) h2B
                _ = 2 * n := by rw [hn_eq]; ring
            exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
          · have hP₂3_dvd : P₂ ^ 3 ∣ P₁ + 1 := by
              by_cases hP₂_σB : P₂ ∣ σ 1 B
              · obtain ⟨u, hu⟩ := hP₂_σB
                have hnd : ¬ (P₂ ∣ u) := fun h ↦ hP₂2_σB (by rw [hu, sq]; exact mul_dvd_mul_left P₂ h)
                have h1 : P₂ * P₂ ^ 3 ∣ P₂ * ((P₁ + 1) * u) := by
                  rw [show P₂ * P₂ ^ 3 = P₂ ^ 4 by ring,
                    show P₂ * ((P₁ + 1) * u) = (P₁ + 1) * (P₂ * u) by ring, ← hu]; exact hP₂4_dvd
                exact ((hP₂_pr.coprime_iff_not_dvd.mpr hnd).pow_left 3).dvd_of_dvd_mul_right
                  ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1)
              · exact dvd_trans (Nat.pow_dvd_pow P₂ (by decide))
                  (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_σB).pow_left 4).dvd_of_dvd_mul_right hP₂4_dvd)
            have h2_dvd : 2 ∣ P₁ + 1 := by obtain ⟨u, hu⟩ := hP₁_od; exact ⟨u + 1, by dsimp only [P₁]; omega⟩
            have h2P₂3 : 2 * P₂ ^ 3 ∣ P₁ + 1 :=
              (hP₂_od.pow.coprime_two_left).mul_dvd_of_dvd_of_dvd h2_dvd hP₂3_dvd
            have hP₁_gt : P₂ ^ 3 < P₁ := by
              have hle := Nat.le_of_dvd (Nat.succ_pos P₁) h2P₂3
              have hge : 2 ≤ P₂ ^ 3 := le_trans (by decide : 2 ≤ 17 ^ 3) (Nat.pow_le_pow_left hP₂_17 3)
              omega
            have hP7 : P₂ ^ 7 < n := by
              calc P₂ ^ 7 = P₂ ^ 3 * P₂ ^ 4 * 1 := by ring
                _ < P₁ * P₂ ^ 4 * B :=
                    Nat.mul_lt_mul_of_lt_of_le
                      (Nat.mul_lt_mul_of_pos_right hP₁_gt (pow_pos hP₂_pr.pos 4)) hB_pos hB_pos
                _ = n := hn_eq.symm
            have hP6 : P₂ ^ 6 < 2 * n := by
              calc P₂ ^ 6 ≤ P₂ ^ 7 := Nat.pow_le_pow_right hP₂_pr.pos (by decide)
                _ < n := hP7
                _ ≤ 2 * n := Nat.le_mul_of_pos_left n (by decide)
            exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
      · exfalso; dsimp only [v₁, v₂] at h6; omega
  · rcases hval_spec P₂ hP₂_mem with ⟨hp2, hv2_eq⟩ | ⟨_, _, hv2_eq, he2_1⟩
    · rcases hα_cases with hα1 | hα5
      · have hv2_1 : v₂ = 1 := by dsimp only [v₂]; rw [hv2_eq, hα1]
        have he1_cases : P.m.factorization P₁ = 1 ∨ P.m.factorization P₁ = 2 := by
          dsimp only [v₁] at h6; omega
        rcases he1_cases with he1_eq1 | he1_eq2
        · exact regime_II_22_zpe hodd hperf P hα1 hP₁_pr hP₁_od hP₂_pr hP₂_od hP₂_17 hP₂_lt_P₁
            hp2.symm hP₁_m he1_eq1 hle_P₂
        · have hv1_4 : v₁ = 4 := by dsimp only [v₁]; rw [hv1_eq, he1_eq2]
          rw [hv1_4, hv2_1, pow_one] at hn_eq hσ_eq
          rw [sigma_prime_pow_one_eq_zpe hP₂_pr] at hσ_eq
          have hcop_P1_P21 : Nat.Coprime P₁ (P₂ + 1) := by
            refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
            have h2 := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od hP₂_lt_P₁
            have := Nat.le_of_dvd (Nat.succ_pos P₂) hd; omega
          have hP₁4_σB : P₁ ^ 4 ∣ σ 1 B :=
            (((prime_coprime_sigma_one_prime_pow hP₁_pr 4).mul_right hcop_P1_P21).pow_left 4).dvd_of_dvd_mul_left
              ⟨2 * P₂ * B, by linarith⟩
          have h2B : P₁ ^ 4 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₁4_σB) hσB_lt
          have hP6 : P₂ ^ 6 < 2 * n := by
            calc P₂ ^ 6 = P₂ ^ 4 * 1 * P₂ ^ 2 := by ring
              _ < P₁ ^ 4 * P₂ * (2 * B) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide)) hP₂_pr.one_lt)
                    (lt_trans (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide) |>.trans_le
                      (Nat.pow_le_pow_right hP₁_pr.pos (by decide : 2 ≤ 4))) h2B)
              _ = 2 * n := by rw [hn_eq]; ring
          exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
      · exfalso; dsimp only [v₁, v₂] at h6; omega
    · -- Regime I: `(v₁, v₂) = (2, 2)` ⇒ `P₂ ^ 6 < 2 * n`.
      have hv1_2 : v₁ = 2 := by dsimp only [v₁, v₂] at h6 ⊢; omega
      have hv2_2 : v₂ = 2 := by dsimp only [v₁, v₂] at h6 ⊢; omega
      rw [hv1_2, hv2_2] at hn_eq hσ_eq
      rw [sigma_prime_pow_two_eq_zpe hP₁_pr, sigma_prime_pow_two_eq_zpe hP₂_pr] at hσ_eq
      have hcop1 : Nat.Coprime P₁ (P₁ ^ 2 + P₁ + 1) := by
        refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
        have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
        exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
      have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
        refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
        have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
        exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
      have hP₁2_dvd : P₁ ^ 2 ∣ (P₂ ^ 2 + P₂ + 1) * σ 1 B :=
        (hcop1.pow_left 2).dvd_of_dvd_mul_left ⟨2 * P₂ ^ 2 * B, by linarith⟩
      have hP₂2_dvd : P₂ ^ 2 ∣ (P₁ ^ 2 + P₁ + 1) * σ 1 B :=
        (hcop2.pow_left 2).dvd_of_dvd_mul_left ⟨2 * P₁ ^ 2 * B, by linarith⟩
      by_cases hP₁_dvd : P₁ ∣ P₂ ^ 2 + P₂ + 1
      · have hP₁2_ndvd : ¬ (P₁ ^ 2 ∣ P₂ ^ 2 + P₂ + 1) := by
          intro hd
          have h2le : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_zpe hP₂_od hP₁_od hP₂_lt_P₁
          have hlt : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 := by nlinarith
          have := Nat.le_of_dvd (by positivity) hd; omega
        have hP₁_dvd_σB : P₁ ∣ σ 1 B := by
          obtain ⟨k, hk⟩ := hP₁_dvd
          have hnd : ¬ (P₁ ∣ k) := fun h ↦ hP₁2_ndvd (by rw [hk, sq]; exact mul_dvd_mul_left P₁ h)
          have h1 : P₁ * P₁ ∣ P₁ * (k * σ 1 B) := by rw [← sq, ← mul_assoc, ← hk]; exact hP₁2_dvd
          exact (hP₁_pr.coprime_iff_not_dvd.mpr hnd).dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hP₁_pr.pos).mp h1)
        by_cases hP₂2_dvd_sum : P₂ ^ 2 ∣ P₁ ^ 2 + P₁ + 1
        · exact False.elim (regime_I_b3_impossible_zpe hP₁_od hP₂_od (by omega) hP₂_lt_P₁
            hP₁_dvd hP₂2_dvd_sum)
        · have hP₂_dvd_σB : P₂ ∣ σ 1 B := by
            by_cases hP₂_dvd_sum : P₂ ∣ P₁ ^ 2 + P₁ + 1
            · obtain ⟨u, hu⟩ := hP₂_dvd_sum
              have hnd : ¬ (P₂ ∣ u) := fun h ↦ hP₂2_dvd_sum (by rw [hu, sq]; exact mul_dvd_mul_left P₂ h)
              have h1 : P₂ * P₂ ∣ P₂ * (u * σ 1 B) := by rw [← sq, ← mul_assoc, ← hu]; exact hP₂2_dvd
              exact (hP₂_pr.coprime_iff_not_dvd.mpr hnd).dvd_of_dvd_mul_left
                ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1)
            · exact dvd_trans (dvd_pow_self P₂ (by decide))
                (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_dvd_sum).pow_left 2).dvd_of_dvd_mul_left hP₂2_dvd)
          have hprod_dvd : P₁ * P₂ ∣ σ 1 B :=
            ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').mul_dvd_of_dvd_of_dvd
              hP₁_dvd_σB hP₂_dvd_σB
          have h2B_gt : P₁ * P₂ < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hprod_dvd) hσB_lt
          have hP6 : P₂ ^ 6 < 2 * n := by
            calc P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * (P₂ * P₂) := by ring
              _ < P₁ ^ 2 * P₂ ^ 2 * (P₁ * P₂) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                      (pow_pos hP₂_pr.pos 2))
                    (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ hP₂_pr.pos)
              _ < P₁ ^ 2 * P₂ ^ 2 * (2 * B) :=
                  Nat.mul_lt_mul_of_pos_left h2B_gt
                    (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
              _ = 2 * n := by rw [hn_eq]; ring
          exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6
      · have hP₁2_σB : P₁ ^ 2 ∣ σ 1 B :=
          ((hP₁_pr.coprime_iff_not_dvd.mpr hP₁_dvd).pow_left 2).dvd_of_dvd_mul_left hP₁2_dvd
        have h2B_gt : P₁ ^ 2 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₁2_σB) hσB_lt
        have hP6 : P₂ ^ 6 < 2 * n := by
          calc P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * P₂ ^ 2 := by ring
            _ < P₁ ^ 2 * P₂ ^ 2 * P₁ ^ 2 :=
                Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                    (pow_pos hP₂_pr.pos 2))
                  (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
            _ < P₁ ^ 2 * P₂ ^ 2 * (2 * B) :=
                Nat.mul_lt_mul_of_pos_left h2B_gt
                  (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
            _ = 2 * n := by rw [hn_eq]; ring
        exact p2_pow_22_of_pow_6_lt_zpe hP₂_17 (by norm_num) hP6

private theorem prod_top_m_le_radical_zpe {n m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hm_le : m ≤ omega n) :
    (∏ i ∈ Finset.Icc 1 m, nthLargestPrimeFactor n i) ≤ radical n := by
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n i) (Finset.Icc 1 m : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (hspec.2.2 i j hi'.1 hij (le_trans hj'.2 hm_le)).ne'
    · rfl
    · exact absurd heq (hspec.2.2 j i hj'.1 hji (le_trans hi'.2 hm_le)).ne
  set T := (Finset.Icc 1 m).image (fun i ↦ nthLargestPrimeFactor n i)
  have hT_sub : T ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' := Finset.mem_Icc.mp hi
    exact (hspec.2.1 i hi'.1 (le_trans hi'.2 hm_le)).1
  have hprod_eq : ∏ i ∈ Finset.Icc 1 m, nthLargestPrimeFactor n i = ∏ r ∈ T, r := by
    dsimp only [T]; rw [Finset.prod_image hinj]
  rw [hprod_eq]
  unfold radical
  have hsplit : (∏ r ∈ n.primeFactors \ T, r) * (∏ r ∈ T, r) = ∏ r ∈ n.primeFactors, r :=
    Finset.prod_sdiff hT_sub
  have hrest_pos : 1 ≤ ∏ r ∈ n.primeFactors \ T, r :=
    Finset.one_le_prod fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).one_le
  calc ∏ r ∈ T, r = 1 * ∏ r ∈ T, r := (one_mul _).symm
    _ ≤ (∏ r ∈ n.primeFactors \ T, r) * ∏ r ∈ T, r := Nat.mul_le_mul_right _ hrest_pos
    _ = ∏ r ∈ n.primeFactors, r := hsplit

/-- **Block 2 (`TP-U5`)**: Unconditional `43/72` lift of top-`k` and top-`4` prime products. -/
theorem odd_perfect_top_k_and_top_four_prod_pow_72_lt (n k : ℕ)
    (hodd : Odd n) (hperf : Nat.Perfect n) :
    (∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 72 < n ^ 43 ∧
    15 ^ 72 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
      nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 72 < n ^ 43 ∧
    (NielsenOmegaGeTenStmt →
      692835 ^ 72 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
        nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 72 < n ^ 43) := by
  have hrad := odd_perfect_radical_pow_72_lt_pow_43 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hω6, h105, _, _, _, _⟩ := top_primes_lower_bounds_zpe n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  set P₄ := nthLargestPrimeFactor n 4
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk_le : k ≤ omega n
    · exact lt_of_le_of_lt (Nat.pow_le_pow_left (prod_top_m_le_radical_zpe hodd hperf hk_le) 72) hrad
    · have hk_gt : omega n < k := by omega
      have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hprod0 : ∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i = 0 :=
        Finset.prod_eq_zero hk_mem (hspec.1 k (Or.inr hk_gt))
      rw [hprod0, zero_pow (by decide : 72 ≠ 0)]
      exact pow_pos hperf.2 43
  · have h6_le := prod_top_m_le_radical_zpe (m := 6) hodd hperf hω6
    have hIcc6 : ∏ i ∈ Finset.Icc 1 6, nthLargestPrimeFactor n i =
        (P₁ * P₂ * P₃ * P₄) * (nthLargestPrimeFactor n 5 * nthLargestPrimeFactor n 6) := by
      have hset : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
      rw [hset]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      ring
    obtain ⟨_, _, hP₅_od, _, _⟩ := hspec.2.1 5 (by decide) (by omega)
    obtain ⟨_, _, hP₆_od, hP₆_3, _⟩ := hspec.2.1 6 (by decide) (by omega)
    have h56 : nthLargestPrimeFactor n 6 < nthLargestPrimeFactor n 5 :=
      hspec.2.2 5 6 (by decide) (by decide) (by omega)
    have hP₅_5 : 5 ≤ nthLargestPrimeFactor n 5 := by
      have := odd_prime_ge_of_gt_zpe hP₆_od hP₅_od h56; omega
    have h15_le : 15 * (P₁ * P₂ * P₃ * P₄) ≤ radical n := by
      calc 15 * (P₁ * P₂ * P₃ * P₄) = (P₁ * P₂ * P₃ * P₄) * (5 * 3) := by ring
        _ ≤ (P₁ * P₂ * P₃ * P₄) * (nthLargestPrimeFactor n 5 * nthLargestPrimeFactor n 6) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hP₅_5 hP₆_3)
        _ = ∏ i ∈ Finset.Icc 1 6, nthLargestPrimeFactor n i := hIcc6.symm
        _ ≤ radical n := h6_le
    calc 15 ^ 72 * (P₁ * P₂ * P₃ * P₄) ^ 72 = (15 * (P₁ * P₂ * P₃ * P₄)) ^ 72 := (mul_pow _ _ 72).symm
      _ ≤ (radical n) ^ 72 := Nat.pow_le_pow_left h15_le 72
      _ < n ^ 43 := hrad
  · intro hN
    have hω10 : 10 ≤ omega n := hN n hodd hperf
    have h10_le := prod_top_m_le_radical_zpe (m := 10) hodd hperf hω10
    set P₅ := nthLargestPrimeFactor n 5
    set P₆ := nthLargestPrimeFactor n 6
    set P₇ := nthLargestPrimeFactor n 7
    set P₈ := nthLargestPrimeFactor n 8
    set P₉ := nthLargestPrimeFactor n 9
    set P₁₀ := nthLargestPrimeFactor n 10
    have hIcc10 : ∏ i ∈ Finset.Icc 1 10, nthLargestPrimeFactor n i =
        (P₁ * P₂ * P₃ * P₄) * (P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀) := by
      have hset : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hset]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      ring
    obtain ⟨_, _, hP₅_od, _, _⟩ := hspec.2.1 5 (by decide) (by omega)
    obtain ⟨_, hP₆_pr, hP₆_od, _, _⟩ := hspec.2.1 6 (by decide) (by omega)
    obtain ⟨_, _, hP₇_od, _, _⟩ := hspec.2.1 7 (by decide) (by omega)
    obtain ⟨_, hP₈_pr, hP₈_od, _, hP₈_dvd⟩ := hspec.2.1 8 (by decide) (by omega)
    obtain ⟨_, _, hP₉_od, _, hP₉_dvd⟩ := hspec.2.1 9 (by decide) (by omega)
    obtain ⟨_, _, hP₁₀_od, hP₁₀_3, hP₁₀_dvd⟩ := hspec.2.1 10 (by decide) (by omega)
    have h56 : P₆ < P₅ := hspec.2.2 5 6 (by decide) (by decide) (by omega)
    have h67 : P₇ < P₆ := hspec.2.2 6 7 (by decide) (by decide) (by omega)
    have h78 : P₈ < P₇ := hspec.2.2 7 8 (by decide) (by decide) (by omega)
    have h89 : P₉ < P₈ := hspec.2.2 8 9 (by decide) (by decide) (by omega)
    have h910 : P₁₀ < P₉ := hspec.2.2 9 10 (by decide) (by decide) (by omega)
    have hP₉_5 : 5 ≤ P₉ := by have := odd_prime_ge_of_gt_zpe hP₁₀_od hP₉_od h910; omega
    have hP₈_7 : 7 ≤ P₈ := by have := odd_prime_ge_of_gt_zpe hP₉_od hP₈_od h89; omega
    have hP₈_ne7 : P₈ ≠ 7 := by
      intro h7
      have hP₁₀_eq3 : P₁₀ = 3 := by
        have := Nat.odd_iff.mp hP₁₀_od; have := Nat.odd_iff.mp hP₉_od; omega
      have hP₉_eq5 : P₉ = 5 := by have := Nat.odd_iff.mp hP₉_od; omega
      change P₁₀ ∣ n at hP₁₀_dvd; rw [hP₁₀_eq3] at hP₁₀_dvd
      change P₉ ∣ n at hP₉_dvd; rw [hP₉_eq5] at hP₉_dvd
      change P₈ ∣ n at hP₈_dvd; rw [h7] at hP₈_dvd
      have h15 : 3 * 5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hP₁₀_dvd hP₉_dvd
      exact h105 ((by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd h15 hP₈_dvd)
    have hP₈_ne9 : P₈ ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hP₈_pr)
    have hP₈_11 : 11 ≤ P₈ := by have := Nat.odd_iff.mp hP₈_od; omega
    have hP₇_13 : 13 ≤ P₇ := by have := odd_prime_ge_of_gt_zpe hP₈_od hP₇_od h78; omega
    have hP₆_ne15 : P₆ ≠ 15 := fun h15 ↦ (by decide : ¬ Nat.Prime 15) (h15 ▸ hP₆_pr)
    have hP₆_17 : 17 ≤ P₆ := by
      have := odd_prime_ge_of_gt_zpe hP₇_od hP₆_od h67
      have := Nat.odd_iff.mp hP₆_od; omega
    have hP₅_19 : 19 ≤ P₅ := by have := odd_prime_ge_of_gt_zpe hP₆_od hP₅_od h56; omega
    have h692_le : 692835 ≤ P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀ := by
      have h1 : 19 * 17 * 13 * 11 * 5 * 3 = 692835 := by decide
      rw [← h1]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hP₅_19 hP₆_17) hP₇_13) hP₈_11) hP₉_5) hP₁₀_3
    have hprod_le : 692835 * (P₁ * P₂ * P₃ * P₄) ≤ radical n := by
      calc 692835 * (P₁ * P₂ * P₃ * P₄) = (P₁ * P₂ * P₃ * P₄) * 692835 := by ring
        _ ≤ (P₁ * P₂ * P₃ * P₄) * (P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀) := Nat.mul_le_mul_left _ h692_le
        _ = ∏ i ∈ Finset.Icc 1 10, nthLargestPrimeFactor n i := hIcc10.symm
        _ ≤ radical n := h10_le
    calc 692835 ^ 72 * (P₁ * P₂ * P₃ * P₄) ^ 72
          = (692835 * (P₁ * P₂ * P₃ * P₄)) ^ 72 := (mul_pow _ _ 72).symm
      _ ≤ (radical n) ^ 72 := Nat.pow_le_pow_left hprod_le 72
      _ < n ^ 43 := hrad

/-! ### Block 3 (`TP-U4`) — Unconditional `e₀ = 2` Sub-Cubic Atlas -/

/-- Pure-`ℕ` 4-factor Bernoulli bound: for any `S : Finset ℕ` with `S.card ≤ 4` and all
`r ∈ S` satisfying `3 ≤ r_min ≤ r`,
`r_min * (∏ r ∈ S, (r ^ 2 + r + 1) - ∏ r ∈ S, r ^ 2) < 11 * ∏ r ∈ S, r ^ 2`. -/
private theorem four_factor_bernoulli_zpe {S : Finset ℕ} {r_min : ℕ}
    (hcard : S.card ≤ 4) (hrmin3 : 3 ≤ r_min) (hle : ∀ r ∈ S, r_min ≤ r) :
    r_min * (∏ r ∈ S, (r ^ 2 + r + 1) - ∏ r ∈ S, r ^ 2) < 11 * ∏ r ∈ S, r ^ 2 := by
  set P_S := ∏ r ∈ S, r ^ 2
  set S_sum := ∏ r ∈ S, (r ^ 2 + r + 1)
  have hP_pos : 0 < P_S := Finset.prod_pos fun r hr ↦ pow_pos (by have := hle r hr; omega) 2
  have hP_le_S : P_S ≤ S_sum := Finset.prod_le_prod fun r _ ↦ by omega
  have hfactor : ∀ r ∈ S, (3 * r_min) * (r ^ 2 + r + 1) ≤ (3 * r_min + 4) * r ^ 2 := by
    intro r hr
    have hrm : r_min ≤ r := hle r hr
    have hr3 : 3 ≤ r := le_trans hrmin3 hrm
    have h1 : 3 * r_min * (r + 1) ≤ 4 * r ^ 2 := by nlinarith
    nlinarith
  have hprod_le : (3 * r_min) ^ S.card * S_sum ≤ (3 * r_min + 4) ^ S.card * P_S := by
    calc (3 * r_min) ^ S.card * S_sum
          = ∏ r ∈ S, ((3 * r_min) * (r ^ 2 + r + 1)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ r ∈ S, ((3 * r_min + 4) * r ^ 2) := Finset.prod_le_prod hfactor
      _ = (3 * r_min + 4) ^ S.card * P_S := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpow4 : (3 * r_min) ^ 4 * S_sum ≤ (3 * r_min + 4) ^ 4 * P_S := by
    have hdiff : (3 * r_min) ^ (4 - S.card) ≤ (3 * r_min + 4) ^ (4 - S.card) :=
      Nat.pow_le_pow_left (by omega) _
    calc (3 * r_min) ^ 4 * S_sum
          = (3 * r_min) ^ (4 - S.card) * ((3 * r_min) ^ S.card * S_sum) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
      _ ≤ (3 * r_min) ^ (4 - S.card) * ((3 * r_min + 4) ^ S.card * P_S) :=
            Nat.mul_le_mul_left _ hprod_le
      _ ≤ (3 * r_min + 4) ^ (4 - S.card) * ((3 * r_min + 4) ^ S.card * P_S) :=
            Nat.mul_le_mul_right _ hdiff
      _ = (3 * r_min + 4) ^ 4 * P_S := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
  have hpoly : r_min * ((3 * r_min + 4) ^ 4 - (3 * r_min) ^ 4) < 11 * (3 * r_min) ^ 4 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hrmin3
    have hle4 : (3 * (3 + y)) ^ 4 ≤ (3 * (3 + y) + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    zify [hle4]
    have hid : 11 * (3 * ((3 : ℤ) + (y : ℤ))) ^ 4 -
        ((3 : ℤ) + (y : ℤ)) * ((3 * ((3 : ℤ) + (y : ℤ)) + 4) ^ 4 - (3 * ((3 : ℤ) + (y : ℤ))) ^ 4) =
        ((3 : ℤ) + (y : ℤ)) * (459 * (y : ℤ) ^ 3 + 3267 * (y : ℤ) ^ 2 + 6441 * (y : ℤ) + 2057) := by
      ring
    have hy : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
    nlinarith
  have hmul : (3 * r_min) ^ 4 * (r_min * (S_sum - P_S)) < (3 * r_min) ^ 4 * (11 * P_S) := by
    have hsub1 : (3 * r_min) ^ 4 * (S_sum - P_S) ≤ ((3 * r_min + 4) ^ 4 - (3 * r_min) ^ 4) * P_S := by
      have h1 : (3 * r_min) ^ 4 * (S_sum - P_S) + (3 * r_min) ^ 4 * P_S = (3 * r_min) ^ 4 * S_sum := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hP_le_S]
      have h2 : ((3 * r_min + 4) ^ 4 - (3 * r_min) ^ 4) * P_S + (3 * r_min) ^ 4 * P_S =
          (3 * r_min + 4) ^ 4 * P_S := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 4)]
      omega
    calc (3 * r_min) ^ 4 * (r_min * (S_sum - P_S))
          = r_min * ((3 * r_min) ^ 4 * (S_sum - P_S)) := by ring
      _ ≤ r_min * (((3 * r_min + 4) ^ 4 - (3 * r_min) ^ 4) * P_S) := Nat.mul_le_mul_left r_min hsub1
      _ = (r_min * ((3 * r_min + 4) ^ 4 - (3 * r_min) ^ 4)) * P_S := by ring
      _ < (11 * (3 * r_min) ^ 4) * P_S := Nat.mul_lt_mul_of_pos_right hpoly hP_pos
      _ = (3 * r_min) ^ 4 * (11 * P_S) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Pure-`ℕ` impossibility of `q₀ ^ 2 ∣ (p + 1) / 2` when `g * p = q₀^4 + q₀^3 + q₀^2 + q₀ + 1`. -/
private theorem e0_two_not_q_sq_dvd_h_zpe {p q₀ g h : ℕ}
    (hp_pr : p.Prime) (hq₀_od : Odd q₀) (hq₀3 : 3 ≤ q₀)
    (h2h : 2 * h = p + 1) (hgp : g * p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hq2_dvd_h : q₀ ^ 2 ∣ h) : False := by
  have hh_pos : 0 < h := by have := hp_pr.two_le; omega
  have hq2_dvd_p1 : q₀ ^ 2 ∣ p + 1 := by rw [← h2h]; exact dvd_mul_of_dvd_right hq2_dvd_h 2
  by_cases hq3_eq : q₀ = 3
  · subst hq3_eq
    have hp_dvd_121 : p ∣ 11 ^ 2 := ⟨g, by norm_num at hgp; linarith⟩
    have hp_eq11 : p = 11 :=
      (Nat.prime_dvd_prime_iff_eq hp_pr (by norm_num : Nat.Prime 11)).mp
        (hp_pr.dvd_of_dvd_pow hp_dvd_121)
    have hh_eq6 : h = 6 := by omega
    rw [hh_eq6] at hq2_dvd_h
    norm_num at hq2_dvd_h
  · have hq₀5 : 5 ≤ q₀ := by have := Nat.odd_iff.mp hq₀_od; omega
    have hp_ge : 2 * q₀ ^ 2 - 1 ≤ p := by
      have hle := Nat.le_of_dvd hh_pos hq2_dvd_h; omega
    have hq2_dvd_g : q₀ ^ 2 ∣ q₀ + 1 + g := by
      have h1 : q₀ ^ 2 ∣ g * (p + 1) := dvd_mul_of_dvd_right hq2_dvd_p1 g
      have hid : g * (p + 1) = q₀ ^ 2 * (q₀ ^ 2 + q₀ + 1) + (q₀ + 1 + g) := by
        calc g * (p + 1) = g * p + g := by ring
          _ = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g := by rw [hgp]
          _ = q₀ ^ 2 * (q₀ ^ 2 + q₀ + 1) + (q₀ + 1 + g) := by ring
      rw [hid] at h1
      exact (Nat.dvd_add_right (dvd_mul_right (q₀ ^ 2) _)).mp h1
    have hg_ge : q₀ ^ 2 - q₀ - 1 ≤ g := by
      have hle := Nat.le_of_dvd (by positivity) hq2_dvd_g; omega
    have hprod_le : (q₀ ^ 2 - q₀ - 1) * (2 * q₀ ^ 2 - 1) ≤ g * p := Nat.mul_le_mul hg_ge hp_ge
    have hgap : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 < (q₀ ^ 2 - q₀ - 1) * (2 * q₀ ^ 2 - 1) := by
      rw [Nat.sub_sub]
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀5
      have h1 : (5 + y) + 1 ≤ (5 + y) ^ 2 := by nlinarith
      have h2 : 1 ≤ 2 * (5 + y) ^ 2 := by nlinarith
      zify [h1, h2]
      have hid : (((5 : ℤ) + (y : ℤ)) ^ 2 - (((5 : ℤ) + (y : ℤ)) + 1)) *
            (2 * ((5 : ℤ) + (y : ℤ)) ^ 2 - 1) -
          (((5 : ℤ) + (y : ℤ)) ^ 4 + ((5 : ℤ) + (y : ℤ)) ^ 3 +
            ((5 : ℤ) + (y : ℤ)) ^ 2 + ((5 : ℤ) + (y : ℤ)) + 1) =
          ((5 : ℤ) + (y : ℤ)) ^ 2 * ((y : ℤ) + 1) * ((y : ℤ) + 6) := by ring
      have hy : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
      have hpos : (0 : ℤ) < ((5 : ℤ) + (y : ℤ)) ^ 2 * ((y : ℤ) + 1) * ((y : ℤ) + 6) := by positivity
      linarith
    omega

/-- **Block 3 (`TP-U4`)**: Unconditional sub-cubic atlas for `e₀ = 2`:
`f ≤ 1`, `f = 1 ⇒ P.p ^ 10 < (2 * n) ^ 3`, `f = 0 ⇒ g ^ 2 * t * P.p ^ 3 < 3 * n`,
`f = 0 ∧ q₀ ∣ t ⇒ 2 * P.p ^ 13 < 243 * n ^ 4`, and
`f = 0 ∧ ¬ (q₀ ∣ t) ∧ β₂ = 0 ⇒ 2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8`. -/
theorem alpha_one_e0_two_unconditional_subcubic_atlas
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : P.m.factorization q₀ = 2) (hp_dvd : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) :
    let f := ((P.p + 1) / 2).factorization q₀
    let m' := P.m / q₀ ^ 2
    let t := σ 1 (m' ^ 2) / q₀ ^ 4
    let g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
    f ≤ 1 ∧
    (f = 1 → P.p ^ 10 < (2 * n) ^ 3) ∧
    (f = 0 → g ^ 2 * t * P.p ^ 3 < 3 * n ∧
      (q₀ ∣ t → 2 * P.p ^ 13 < 243 * n ^ 4) ∧
      (¬ (q₀ ∣ t) →
        (∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
          m'.factorization r = 1) →
        2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8)) := by
  intro f m' t g
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hσq4.symm ▸ hp_dvd
  obtain ⟨_, hq₀_od, hq₀3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hk1_raw, hk_od_raw,
    hcop_qk_raw, h2h, _, hd_eq_raw, hm2_hd, h2n_raw⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he2] using hcop_qm'_raw
  have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h := hσq_raw; rw [hσq4] at h; exact h.symm
  have hg1 : 1 ≤ g := by simpa only [hσq4] using hk1_raw
  have hg_od : Odd g := by simpa only [hσq4] using hk_od_raw
  have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
  have hd_eq : P.index = g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hd_eq_raw
  have h2n_eq : 2 * n = P.p * (P.p + 1) * g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using h2n_raw
  set h : ℕ := (P.p + 1) / 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have h2gp_lt : 2 * g * P.p < 3 * q₀ ^ 4 := by
    rw [mul_assoc, hgp]
    have h1 : 2 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) < q₀ ^ 4 := by
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
      have hid : (3 + y) ^ 4 = 2 * ((3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1) +
          (y ^ 4 + 10 * y ^ 3 + 34 * y ^ 2 + 40 * y + 1) := by ring
      omega
    omega
  -- Part 1: `f ≤ 1` (unconditional impossibility of `f ≥ 2`).
  have hf_le1 : f ≤ 1 := by
    by_contra hf_gt
    have hf2 : 2 ≤ f := by omega
    have hq2_dvd_h : q₀ ^ 2 ∣ h :=
      (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr hf2
    exact e0_two_not_q_sq_dvd_h_zpe P.hp_prime hq₀_od hq₀3 h2h hgp hq2_dvd_h
  -- Part 2: `f = 1 → P.p ^ 10 < (2 * n) ^ 3`.
  have hf1_imp : f = 1 → P.p ^ 10 < (2 * n) ^ 3 := by
    intro hf1
    have hq_dvd_h : q₀ ∣ h := by
      have h1 := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega : 1 ≤ f)
      simpa only [pow_one] using h1
    have hq2_ndvd_h : ¬ (q₀ ^ 2 ∣ h) := fun hd ↦ by
      have hle : 2 ≤ f := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hd
      omega
    have hq_dvd_p1 : q₀ ∣ P.p + 1 := by rw [← h2h]; exact dvd_mul_of_dvd_right hq_dvd_h 2
    have hq_dvd_g1 : q₀ ∣ g + 1 := by
      have h1 : q₀ ∣ g * (P.p + 1) := dvd_mul_of_dvd_right hq_dvd_p1 g
      have hid : g * (P.p + 1) = q₀ * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) + (g + 1) := by
        calc g * (P.p + 1) = g * P.p + g := by ring
          _ = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g := by rw [hgp]
          _ = q₀ * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) + (g + 1) := by ring
      rw [hid] at h1
      exact (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp h1
    have h2_dvd_g1 : 2 ∣ g + 1 := by obtain ⟨u, hu⟩ := hg_od; exact ⟨u + 1, by omega⟩
    have hg_ge : 2 * q₀ - 1 ≤ g := by
      have h2q : 2 * q₀ ∣ g + 1 := hq₀_od.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_g1 hq_dvd_g1
      have := Nat.le_of_dvd (Nat.succ_pos g) h2q; omega
    have hp_lt_q3 : P.p < q₀ ^ 3 := by
      have hmul : (2 * q₀ - 1) * P.p < (2 * q₀ - 1) * q₀ ^ 3 := by
        have hgap : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 < (2 * q₀ - 1) * q₀ ^ 3 := by
          obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
          have h1 : 1 ≤ 2 * (3 + y) := by omega
          zify [h1]
          have hid : (2 * ((3 : ℤ) + (y : ℤ)) - 1) * ((3 : ℤ) + (y : ℤ)) ^ 3 -
              (((3 : ℤ) + (y : ℤ)) ^ 4 + ((3 : ℤ) + (y : ℤ)) ^ 3 +
                ((3 : ℤ) + (y : ℤ)) ^ 2 + ((3 : ℤ) + (y : ℤ)) + 1) =
              (y : ℤ) ^ 4 + 10 * (y : ℤ) ^ 3 + 35 * (y : ℤ) ^ 2 + 47 * (y : ℤ) + 14 := by ring
          have hy : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
          nlinarith
        calc (2 * q₀ - 1) * P.p ≤ g * P.p := Nat.mul_le_mul_right P.p hg_ge
          _ = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hgp
          _ < (2 * q₀ - 1) * q₀ ^ 3 := hgap
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq3_dvd_d : q₀ ^ 3 ∣ P.index := by
      obtain ⟨h', hh'⟩ := hq_dvd_h
      have hnd : ¬ (q₀ ∣ h') := fun hd ↦ hq2_ndvd_h (by rw [hh', sq]; exact mul_dvd_mul_left q₀ hd)
      have hq4_dvd : q₀ ^ 4 ∣ h * P.index := by
        rw [← hm2_hd, hm_eq]; exact ⟨m' ^ 2, by ring⟩
      have h1 : q₀ * q₀ ^ 3 ∣ q₀ * (h' * P.index) := by
        rw [show q₀ * q₀ ^ 3 = q₀ ^ 4 by ring, ← mul_assoc, ← hh']; exact hq4_dvd
      exact ((hq₀_pr.coprime_iff_not_dvd.mpr hnd).pow_left 3).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hq₀_pr.pos).mp h1)
    have hq3g_le_d : q₀ ^ 3 * g ≤ P.index := by
      have hdvd : q₀ ^ 3 * g ∣ P.index :=
        (hcop_qg.pow_left 3).mul_dvd_of_dvd_of_dvd hq3_dvd_d ⟨σ 1 (m' ^ 2), hd_eq⟩
      exact Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)) hdvd
    have h2n_gt : P.p * q₀ ^ 7 < 2 * n := by
      have h2n_d : 2 * n = P.p * (P.p + 1) * P.index := by rw [h2n_eq, hd_eq]; ring
      rw [h2n_d]
      calc P.p * q₀ ^ 7 = P.p * q₀ ^ 4 * q₀ ^ 3 := by ring
        _ < P.p * (g * P.p) * q₀ ^ 3 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (by rw [hgp]; omega) P.hp_prime.pos)
              (pow_pos hq₀_pr.pos 3)
        _ = P.p * P.p * (q₀ ^ 3 * g) := by ring
        _ < P.p * (P.p + 1) * (q₀ ^ 3 * g) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos)
              (Nat.mul_pos (pow_pos hq₀_pr.pos 3) hg1)
        _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hq3g_le_d
    have hcube : (P.p * q₀ ^ 7) ^ 3 < (2 * n) ^ 3 := Nat.pow_lt_pow_left h2n_gt (by decide)
    have hp7 : P.p ^ 7 < q₀ ^ 21 := by
      have h := Nat.pow_lt_pow_left hp_lt_q3 (by decide : 7 ≠ 0)
      have hrhs : (q₀ ^ 3) ^ 7 = q₀ ^ 21 := by ring
      rwa [hrhs] at h
    calc P.p ^ 10 = P.p ^ 3 * P.p ^ 7 := by ring
      _ < P.p ^ 3 * q₀ ^ 21 := Nat.mul_lt_mul_of_pos_left hp7 (pow_pos P.hp_prime.pos 3)
      _ = (P.p * q₀ ^ 7) ^ 3 := by ring
      _ < (2 * n) ^ 3 := hcube
  -- Part 3: `f = 0`.
  have hf0_imp : f = 0 → g ^ 2 * t * P.p ^ 3 < 3 * n ∧
      (q₀ ∣ t → 2 * P.p ^ 13 < 243 * n ^ 4) ∧
      (¬ (q₀ ∣ t) →
        (∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
          m'.factorization r = 1) →
        2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8) := by
    intro hf0
    have hq_ndvd_h : ¬ (q₀ ∣ h) := fun hd ↦ by
      have hle : 1 ≤ f := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
      omega
    have hq4_dvd_σm' : q₀ ^ 4 ∣ σ 1 (m' ^ 2) := by
      have h1 : q₀ ^ 4 ∣ h * (g * σ 1 (m' ^ 2)) := by
        rw [← hd_eq, ← hm2_hd, hm_eq]; exact ⟨m' ^ 2, by ring⟩
      have hcop : Nat.Coprime (q₀ ^ 4) (h * g) :=
        ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
      exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
    have hσm'_eq : σ 1 (m' ^ 2) = t * q₀ ^ 4 := (Nat.div_mul_cancel hq4_dvd_σm').symm
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | hp
      · rw [h0, zero_mul] at hσm'_eq
        have hpos : 0 < σ 1 (m' ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
        omega
      · exact hp
    have h2m'2_eq : 2 * m' ^ 2 = g * t * (P.p + 1) := by
      have hmul : q₀ ^ 4 * (2 * m' ^ 2) = q₀ ^ 4 * (g * t * (P.p + 1)) := by
        calc q₀ ^ 4 * (2 * m' ^ 2) = 2 * P.m ^ 2 := by rw [hm_eq]; ring
          _ = 2 * (h * P.index) := by rw [hm2_hd]
          _ = (2 * h) * (g * σ 1 (m' ^ 2)) := by rw [hd_eq]; ring
          _ = (P.p + 1) * (g * (t * q₀ ^ 4)) := by rw [h2h, hσm'_eq]
          _ = q₀ ^ 4 * (g * t * (P.p + 1)) := by ring
      exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos 4) hmul
    have h2n_tg : 2 * n = P.p * (P.p + 1) * g * t * q₀ ^ 4 := by
      rw [h2n_eq, hσm'_eq]; ring
    have h2n_gt_core : t * g * P.p ^ 2 * q₀ ^ 4 < 2 * n := by
      rw [h2n_tg]
      calc t * g * P.p ^ 2 * q₀ ^ 4 = (P.p * g * t * q₀ ^ 4) * P.p := by ring
        _ < (P.p * g * t * q₀ ^ 4) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p)
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hg1) ht1) (pow_pos hq₀_pr.pos 4))
        _ = P.p * (P.p + 1) * g * t * q₀ ^ 4 := by ring
    -- Sub-part 3a: `g ^ 2 * t * P.p ^ 3 < 3 * n`.
    have h3a : g ^ 2 * t * P.p ^ 3 < 3 * n := by
      have hmul : 2 * (g ^ 2 * t * P.p ^ 3) < 2 * (3 * n) := by
        calc 2 * (g ^ 2 * t * P.p ^ 3) = (t * g * P.p ^ 2) * (2 * g * P.p) := by ring
          _ < (t * g * P.p ^ 2) * (3 * q₀ ^ 4) :=
              Nat.mul_lt_mul_of_pos_left h2gp_lt
                (Nat.mul_pos (Nat.mul_pos ht1 hg1) (pow_pos P.hp_prime.pos 2))
          _ = 3 * (t * g * P.p ^ 2 * q₀ ^ 4) := by ring
          _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt_core (by decide)
          _ = 2 * (3 * n) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Sub-part 3b: `q₀ ∣ t → 2 * P.p ^ 13 < 243 * n ^ 4`.
    have h3b : q₀ ∣ t → 2 * P.p ^ 13 < 243 * n ^ 4 := by
      intro hqt
      have hq_le_t : q₀ ≤ t := Nat.le_of_dvd ht1 hqt
      have hbase : g * P.p ^ 2 * q₀ ^ 5 < 2 * n := by
        calc g * P.p ^ 2 * q₀ ^ 5 = q₀ * (g * P.p ^ 2 * q₀ ^ 4) := by ring
          _ ≤ t * (g * P.p ^ 2 * q₀ ^ 4) := Nat.mul_le_mul_right _ hq_le_t
          _ = t * g * P.p ^ 2 * q₀ ^ 4 := by ring
          _ < 2 * n := h2n_gt_core
      have hpow4 : g ^ 4 * P.p ^ 8 * q₀ ^ 20 < 16 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left hbase (by decide : 4 ≠ 0)
        have hlhs : (g * P.p ^ 2 * q₀ ^ 5) ^ 4 = g ^ 4 * P.p ^ 8 * q₀ ^ 20 := by ring
        have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hpow5 : 32 * g ^ 5 * P.p ^ 5 < 243 * q₀ ^ 20 := by
        have h := Nat.pow_lt_pow_left h2gp_lt (by decide : 5 ≠ 0)
        have hlhs : (2 * g * P.p) ^ 5 = 32 * g ^ 5 * P.p ^ 5 := by ring
        have hrhs : (3 * q₀ ^ 4) ^ 5 = 243 * q₀ ^ 20 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (16 * q₀ ^ 20) * (2 * g ^ 9 * P.p ^ 13) < (16 * q₀ ^ 20) * (243 * n ^ 4) := by
        calc (16 * q₀ ^ 20) * (2 * g ^ 9 * P.p ^ 13)
              = (32 * g ^ 5 * P.p ^ 5) * (g ^ 4 * P.p ^ 8 * q₀ ^ 20) := by ring
          _ < (243 * q₀ ^ 20) * (16 * n ^ 4) := Nat.mul_lt_mul_of_lt_of_lt hpow5 hpow4
          _ = (16 * q₀ ^ 20) * (243 * n ^ 4) := by ring
      have hstep : 2 * g ^ 9 * P.p ^ 13 < 243 * n ^ 4 := Nat.lt_of_mul_lt_mul_left hmul
      have hg9 : 1 ≤ g ^ 9 := Nat.one_le_pow 9 g hg1
      calc 2 * P.p ^ 13 = 2 * 1 * P.p ^ 13 := by ring
        _ ≤ 2 * g ^ 9 * P.p ^ 13 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hg9)
        _ < 243 * n ^ 4 := hstep
    -- Sub-part 3c: `¬ (q₀ ∣ t) ∧ β₂ = 0 → 2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8`.
    have h3c : ¬ (q₀ ∣ t) →
        (∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
          m'.factorization r = 1) →
        2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8 := by
      classical
      intro hq_ndvd_t hβ2_zero
      by_cases hg_big : q₀ ^ 3 ≤ g
      · -- Easy branch `q₀ ^ 3 ≤ g`: `2 * P.p < 3 * q₀ ⇒ 64 * P.p ^ 9 < 2187 * n`.
        have h2p_lt : 2 * P.p < 3 * q₀ := by
          have hmul : q₀ ^ 3 * (2 * P.p) < q₀ ^ 3 * (3 * q₀) := by
            calc q₀ ^ 3 * (2 * P.p) = 2 * q₀ ^ 3 * P.p := by ring
              _ ≤ 2 * g * P.p := Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 hg_big)
              _ < 3 * q₀ ^ 4 := h2gp_lt
              _ = q₀ ^ 3 * (3 * q₀) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp2q7 : P.p ^ 2 * q₀ ^ 7 < 2 * n := by
          calc P.p ^ 2 * q₀ ^ 7 = 1 * q₀ ^ 3 * P.p ^ 2 * q₀ ^ 4 := by ring
            _ ≤ t * g * P.p ^ 2 * q₀ ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht1 hg_big))
            _ < 2 * n := h2n_gt_core
        have h64p9 : 64 * P.p ^ 9 < 2187 * n := by
          have h7 : 128 * P.p ^ 7 < 2187 * q₀ ^ 7 := by
            have h := Nat.pow_lt_pow_left h2p_lt (by decide : 7 ≠ 0)
            have hlhs : (2 * P.p) ^ 7 = 128 * P.p ^ 7 := by ring
            have hrhs : (3 * q₀) ^ 7 = 2187 * q₀ ^ 7 := by ring
            rwa [hlhs, hrhs] at h
          have hmul : 2 * (64 * P.p ^ 9) < 2 * (2187 * n) := by
            calc 2 * (64 * P.p ^ 9) = P.p ^ 2 * (128 * P.p ^ 7) := by ring
              _ < P.p ^ 2 * (2187 * q₀ ^ 7) := Nat.mul_lt_mul_of_pos_left h7 (pow_pos P.hp_prime.pos 2)
              _ = 2187 * (P.p ^ 2 * q₀ ^ 7) := by ring
              _ < 2187 * (2 * n) := Nat.mul_lt_mul_of_pos_left hp2q7 (by decide)
              _ = 2 * (2187 * n) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hcube : 64 ^ 3 * P.p ^ 27 < 2187 ^ 3 * n ^ 3 := by
          have h := Nat.pow_lt_pow_left h64p9 (by decide : 3 ≠ 0)
          have hlhs : (64 * P.p ^ 9) ^ 3 = 64 ^ 3 * P.p ^ 27 := by ring
          have hrhs : (2187 * n) ^ 3 = 2187 ^ 3 * n ^ 3 := by ring
          rwa [hlhs, hrhs] at h
        have hconst : 2 * 2187 ^ 3 ≤ 64 ^ 3 * (3 ^ 9 * 726 ^ 4) := by norm_num
        have hp25_27 : P.p ^ 25 ≤ P.p ^ 27 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
        have hn3_8 : n ^ 3 ≤ n ^ 8 := Nat.pow_le_pow_right hperf.2 (by decide)
        have hmul : 64 ^ 3 * (2 * P.p ^ 25) < 64 ^ 3 * (3 ^ 9 * 726 ^ 4 * n ^ 8) := by
          calc 64 ^ 3 * (2 * P.p ^ 25) ≤ 2 * (64 ^ 3 * P.p ^ 27) := by
                have := Nat.mul_le_mul_left (2 * 64 ^ 3) hp25_27; linarith
            _ < 2 * (2187 ^ 3 * n ^ 3) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
            _ = (2 * 2187 ^ 3) * n ^ 3 := by ring
            _ ≤ (64 ^ 3 * (3 ^ 9 * 726 ^ 4)) * n ^ 8 := Nat.mul_le_mul hconst hn3_8
            _ = 64 ^ 3 * (3 ^ 9 * 726 ^ 4 * n ^ 8) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · -- Main branch `g < q₀ ^ 3`: prove `q₀ < 726 * t ^ 2` via 4-factor Bernoulli!
        have hq₀_lt_726 : q₀ < 726 * t ^ 2 := by
          set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
          have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
          have hm'2_prod : σ 1 (m' ^ 2) =
              ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
            sigma_sq_eq_prod_components_zpe hm'_pos
          have hS_ne : S.Nonempty := by
            have hq_dvd_prod : q₀ ∣ ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
              rw [← hm'2_prod, hσm'_eq]; exact ⟨t * q₀ ^ 3, by ring⟩
            obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod_zpe m'.primeFactors _ hq₀_pr hq_dvd_prod
            exact ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hqr⟩⟩
          have hS_card4 : S.card ≤ 4 := by
            have hq_card_dvd : q₀ ^ S.card ∣ σ 1 (m' ^ 2) := by
              have h1 : (∏ _r ∈ S, q₀) ∣ ∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r)) :=
                Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
              have h2 : (∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r))) ∣
                  ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
                ⟨∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)), by
                  rw [mul_comm, Finset.prod_sdiff hS_sub]⟩
              rw [Finset.prod_const] at h1; rw [hm'2_prod]; exact dvd_trans h1 h2
            exact (Nat.pow_dvd_pow_iff_le_right hq₀_pr.one_lt).mp
              (((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_t).pow_left S.card).dvd_of_dvd_mul_left
                (hσm'_eq ▸ hq_card_dvd))
          have hpr_all : ∀ r ∈ m'.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ m'.factorization r := by
            intro r hr
            have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
            have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
            have hr_dvd_n : r ∣ n := by
              conv_rhs => rw [P.hn_eq]
              have h1 : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _
              exact dvd_mul_of_dvd_right (dvd_pow h1 (by decide)) _
            have hr_od : Odd r := odd_of_dvd_odd_zpe hodd hr_dvd_n
            have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
            have hfa : 1 ≤ m'.factorization r :=
              (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
            exact ⟨hr_pr, hr_od, hr3, hfa⟩
          set B : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
          set C : ℕ := ∏ r ∈ S, r ^ m'.factorization r
          have hm'_BC : m' = B * C := by
            dsimp only [B, C]; rw [Finset.prod_sdiff hS_sub]
            have hself := Nat.prod_factorization_pow_eq_self hm'_pos.ne'
            rw [Finsupp.prod, Nat.support_factorization] at hself; exact hself.symm
          have hcop_BC : Nat.Coprime B C :=
            coprime_prod_prime_pow_zpe (m'.primeFactors \ S) S _ _ Finset.sdiff_disjoint
              (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
              (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
          have hC2_eq : C ^ 2 = ∏ r ∈ S, r ^ 2 := by
            dsimp only [C]; rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            rw [hβ2_zero r (hS_sub hr) (Finset.mem_filter.mp hr).2, pow_one]
          set P_S : ℕ := ∏ r ∈ S, r ^ 2
          set S_sum : ℕ := ∏ r ∈ S, (r ^ 2 + r + 1)
          have hσC_eq : σ 1 (C ^ 2) = S_sum := by
            rw [hC2_eq]
            have h1 := sigma_one_prod_prime_pow_zpe S (fun _ ↦ 2)
              (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
            rw [h1]
            exact Finset.prod_congr rfl fun r hr ↦ sigma_prime_pow_two_eq_zpe (hpr_all r (hS_sub hr)).1
          set t_B : ℕ := σ 1 (B ^ 2)
          have hσm'_BC : σ 1 (m' ^ 2) = t_B * S_sum := by
            have hm'2_BC : m' ^ 2 = B ^ 2 * C ^ 2 := by rw [hm'_BC]; ring
            rw [hm'2_BC, isMultiplicative_sigma.map_mul_of_coprime (hcop_BC.pow 2 2), hσC_eq]
          have hB_pos : 0 < B :=
            Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (Finset.mem_sdiff.mp hr).1).1.pos _
          have htB_pos : 1 ≤ t_B := by
            dsimp only [t_B]; rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hB_pos.ne')⟩
          have htB_dvd_t : t_B ∣ t := by
            have hcop_q_tB : Nat.Coprime q₀ t_B := by
              have hB2_eq : B ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
                dsimp only [B]; rw [← Finset.prod_pow]
                refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
              have htB_prod : t_B = ∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)) := by
                dsimp only [t_B]; rw [hB2_eq]
                exact sigma_one_prod_prime_pow_zpe (m'.primeFactors \ S) _
                  (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
              rw [htB_prod]
              refine Nat.Coprime.prod_right fun r hr ↦ ?_
              have hr_in : r ∈ m'.primeFactors := (Finset.mem_sdiff.mp hr).1
              have hr_notS : r ∉ S := (Finset.mem_sdiff.mp hr).2
              exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ hr_notS (Finset.mem_filter.mpr ⟨hr_in, hdiv⟩)
            have h1 : t_B ∣ t * q₀ ^ 4 := ⟨S_sum, by rw [← hσm'_eq, hσm'_BC]⟩
            exact (hcop_q_tB.pow_left 4).symm.dvd_of_dvd_mul_right h1
          have htB_le_t : t_B ≤ t := Nat.le_of_dvd ht1 htB_dvd_t
          have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
            have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
              have hp_lt : P.p < σ 1 P.p := by rw [sigma_prime_pow_one_eq_zpe P.hp_prime]; omega
              have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
                rw [P.hsigma_m]; exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
              have hmul : P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) := by
                calc P.p * σ 1 (P.m ^ 2) < σ 1 P.p * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hp_lt hσm_pos
                  _ = σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by rw [hα1, pow_one]
                  _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
                  _ = P.p * (2 * P.m ^ 2) := by rw [hα1, pow_one]; dsimp only [OddPerfectParams.m]; ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ 4) * σ 1 (m' ^ 2) := by
              have hm2 : P.m ^ 2 = q₀ ^ 4 * m' ^ 2 := by rw [hm_eq]; ring
              rw [hm2]; exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_qm'.pow_left 4).pow_right 2)
            have hσm'_pos : 0 < σ 1 (m' ^ 2) := by rw [hσm'_eq]; exact Nat.mul_pos ht1 (pow_pos hq₀_pr.pos 4)
            have hmul : q₀ ^ 4 * σ 1 (m' ^ 2) < q₀ ^ 4 * (2 * m' ^ 2) := by
              calc q₀ ^ 4 * σ 1 (m' ^ 2) < σ 1 (q₀ ^ 4) * σ 1 (m' ^ 2) :=
                    Nat.mul_lt_mul_of_pos_right (prime_pow_lt_sigma_zpe hq₀_pr (by decide)) hσm'_pos
                _ = σ 1 (P.m ^ 2) := hσm_split.symm
                _ < 2 * P.m ^ 2 := hσm_lt
                _ = q₀ ^ 4 * (2 * m' ^ 2) := by rw [hm_eq]; ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have htB_lt : t_B < 2 * B ^ 2 := by
            have hP_pos : 0 < P_S := Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (hS_sub hr)).1.pos 2
            have hP_le : P_S ≤ S_sum := Finset.prod_le_prod fun r _ ↦ by omega
            have hmul : P_S * t_B < P_S * (2 * B ^ 2) := by
              calc P_S * t_B = t_B * P_S := by ring
                _ ≤ t_B * S_sum := Nat.mul_le_mul_left t_B hP_le
                _ = σ 1 (m' ^ 2) := hσm'_BC.symm
                _ < 2 * m' ^ 2 := hσm'_lt
                _ = P_S * (2 * B ^ 2) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h2B2_upper : 2 * B ^ 2 * P_S < t_B * S_sum + 3 * t * q₀ ^ 3 := by
            have h1 : 2 * m' ^ 2 = t * q₀ ^ 4 + t * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g) := by
              calc 2 * m' ^ 2 = g * t * (P.p + 1) := h2m'2_eq
                _ = t * (g * P.p + g) := by ring
                _ = t * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g) := by rw [hgp]
                _ = t * q₀ ^ 4 + t * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g) := by ring
            have h2 : q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g < 3 * q₀ ^ 3 := by
              have hq3_gt : q₀ ^ 2 + q₀ + 1 < q₀ ^ 3 := by
                obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
                have hid : (3 + y) ^ 3 = (3 + y) ^ 2 + (3 + y) + 1 +
                    (y ^ 3 + 8 * y ^ 2 + 20 * y + 14) := by ring
                omega
              omega
            have h3 : 2 * B ^ 2 * P_S = 2 * m' ^ 2 := by rw [hm'_BC, mul_pow, hC2_eq]; ring
            calc 2 * B ^ 2 * P_S = t * q₀ ^ 4 + t * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g) := by rw [h3, h1]
              _ = t_B * S_sum + t * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g) := by rw [← hσm'_eq, hσm'_BC]
              _ < t_B * S_sum + t * (3 * q₀ ^ 3) :=
                  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h2 ht1) _
              _ = t_B * S_sum + 3 * t * q₀ ^ 3 := by ring
          have hPS_lt : P_S < t_B * (S_sum - P_S) + 3 * t * q₀ ^ 3 := by
            have hP_le : P_S ≤ S_sum := Finset.prod_le_prod fun r _ ↦ by omega
            have hstep : (t_B + 1) * P_S ≤ 2 * B ^ 2 * P_S := Nat.mul_le_mul_right P_S (by omega)
            have h1 : t_B * (S_sum - P_S) + t_B * P_S = t_B * S_sum := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hP_le]
            have h2 : (t_B + 1) * P_S = t_B * P_S + P_S := by ring
            omega
          set r_min : ℕ := S.min' hS_ne
          have hrmin_mem : r_min ∈ S := Finset.min'_mem S hS_ne
          have hrmin3 : 3 ≤ r_min := (hpr_all r_min (hS_sub hrmin_mem)).2.2.1
          have hrmin_le : ∀ r ∈ S, r_min ≤ r := fun r hr ↦ Finset.min'_le S r hr
          by_cases hrmin_sm : r_min ≤ 22 * t_B
          · have hq₀_dvd_rmin : q₀ ∣ r_min ^ 2 + r_min + 1 := by
              have h := (Finset.mem_filter.mp hrmin_mem).2
              rw [hβ2_zero r_min (hS_sub hrmin_mem) h, mul_one,
                sigma_prime_pow_two_eq_zpe (hpr_all r_min (hS_sub hrmin_mem)).1] at h
              exact h
            have hq₀_le : q₀ ≤ r_min ^ 2 + r_min + 1 := Nat.le_of_dvd (by positivity) hq₀_dvd_rmin
            have h2q₀ : 2 * q₀ < 3 * r_min ^ 2 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq₀_le) (two_mul_quad_lt_three_sq_zpe hrmin3)
            have hr2_le : r_min ^ 2 ≤ 484 * t_B ^ 2 := by
              have h := Nat.pow_le_pow_left hrmin_sm 2
              have hrhs : (22 * t_B) ^ 2 = 484 * t_B ^ 2 := by ring
              rwa [hrhs] at h
            have htB2_le : t_B ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left htB_le_t 2
            omega
          · have hbern := four_factor_bernoulli_zpe hS_card4 hrmin3 hrmin_le
            have h2tB_sub : 2 * t_B * (S_sum - P_S) < P_S := by
              have hmul : r_min * (2 * t_B * (S_sum - P_S)) < r_min * P_S := by
                calc r_min * (2 * t_B * (S_sum - P_S)) = (2 * t_B) * (r_min * (S_sum - P_S)) := by ring
                  _ < (2 * t_B) * (11 * P_S) := Nat.mul_lt_mul_of_pos_left hbern (by omega)
                  _ = (22 * t_B) * P_S := by ring
                  _ < r_min * P_S := Nat.mul_lt_mul_of_pos_right (by omega)
                      (Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (hS_sub hr)).1.pos 2)
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hPS_6 : P_S < 6 * t * q₀ ^ 3 := by
              have h2_eq : 2 * (t_B * (S_sum - P_S)) = 2 * t_B * (S_sum - P_S) := by ring
              have h6_eq : 2 * (3 * t * q₀ ^ 3) = 6 * t * q₀ ^ 3 := by ring
              omega
            have h16S_81P : 16 * S_sum < 81 * P_S := by
              have h23 : 2 ^ S.card * S_sum < 3 ^ S.card * P_S := by
                have h1 : ∏ r ∈ S, (2 * (r ^ 2 + r + 1)) < ∏ r ∈ S, (3 * r ^ 2) :=
                  Finset.prod_lt_prod_of_nonempty₀ (fun r _ ↦ by positivity)
                    (fun r hr ↦ two_mul_quad_lt_three_sq_zpe (hpr_all r (hS_sub hr)).2.2.1) hS_ne
                rwa [Finset.prod_mul_distrib, Finset.prod_const,
                  Finset.prod_mul_distrib, Finset.prod_const] at h1
              have hpow : 2 ^ (4 - S.card) ≤ 3 ^ (4 - S.card) := Nat.pow_le_pow_left (by decide) _
              calc 16 * S_sum = 2 ^ (4 - S.card) * (2 ^ S.card * S_sum) := by
                    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hS_card4]; norm_num
                _ < 2 ^ (4 - S.card) * (3 ^ S.card * P_S) :=
                    Nat.mul_lt_mul_of_pos_left h23 (pow_pos (by decide) _)
                _ ≤ 3 ^ (4 - S.card) * (3 ^ S.card * P_S) := Nat.mul_le_mul_right _ hpow
                _ = 81 * P_S := by
                    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hS_card4]; norm_num
            have h16q₀ : 16 * q₀ < 486 * t_B := by
              have hmul : (t * q₀ ^ 3) * (16 * q₀) < (t * q₀ ^ 3) * (486 * t_B) := by
                calc (t * q₀ ^ 3) * (16 * q₀) = 16 * (t * q₀ ^ 4) := by ring
                  _ = 16 * (t_B * S_sum) := by rw [← hσm'_eq, hσm'_BC]
                  _ = t_B * (16 * S_sum) := by ring
                  _ < t_B * (81 * P_S) := Nat.mul_lt_mul_of_pos_left h16S_81P htB_pos
                  _ < t_B * (81 * (6 * t * q₀ ^ 3)) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hPS_6 (by decide)) htB_pos
                  _ = (t * q₀ ^ 3) * (486 * t_B) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have ht_le_t2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
            omega
        -- Combine `q₀ < 726 * t ^ 2`, `t * g * P.p ^ 2 * q₀ ^ 4 < 2 * n`, and `2 * g * P.p < 3 * q₀ ^ 4`!
        have hpow8 : t ^ 8 * g ^ 8 * P.p ^ 16 * q₀ ^ 32 < 256 * n ^ 8 := by
          have h := Nat.pow_lt_pow_left h2n_gt_core (by decide : 8 ≠ 0)
          have hlhs : (t * g * P.p ^ 2 * q₀ ^ 4) ^ 8 = t ^ 8 * g ^ 8 * P.p ^ 16 * q₀ ^ 32 := by ring
          have hrhs : (2 * n) ^ 8 = 256 * n ^ 8 := by ring
          rwa [hlhs, hrhs] at h
        have hq4_lt : q₀ ^ 4 < 726 ^ 4 * t ^ 8 := by
          have h := Nat.pow_lt_pow_left hq₀_lt_726 (by decide : 4 ≠ 0)
          have hrhs : (726 * t ^ 2) ^ 4 = 726 ^ 4 * t ^ 8 := by ring
          rwa [hrhs] at h
        have hpow9 : 512 * g ^ 9 * P.p ^ 9 < 3 ^ 9 * q₀ ^ 36 := by
          have h := Nat.pow_lt_pow_left h2gp_lt (by decide : 9 ≠ 0)
          have hlhs : (2 * g * P.p) ^ 9 = 512 * g ^ 9 * P.p ^ 9 := by ring
          have hrhs : (3 * q₀ ^ 4) ^ 9 = 3 ^ 9 * q₀ ^ 36 := by ring
          rwa [hlhs, hrhs] at h
        have hmul : (256 * t ^ 8 * q₀ ^ 36) * (2 * g ^ 17 * P.p ^ 25) <
            (256 * t ^ 8 * q₀ ^ 36) * (3 ^ 9 * 726 ^ 4 * n ^ 8) := by
          have hmid : q₀ ^ 36 * (g ^ 8 * P.p ^ 16) < 726 ^ 4 * (t ^ 8 * g ^ 8 * P.p ^ 16 * q₀ ^ 32) := by
            calc q₀ ^ 36 * (g ^ 8 * P.p ^ 16) = q₀ ^ 4 * (g ^ 8 * P.p ^ 16 * q₀ ^ 32) := by ring
              _ < (726 ^ 4 * t ^ 8) * (g ^ 8 * P.p ^ 16 * q₀ ^ 32) :=
                  Nat.mul_lt_mul_of_pos_right hq4_lt
                    (Nat.mul_pos (Nat.mul_pos (pow_pos hg1 8) (pow_pos P.hp_prime.pos 16))
                      (pow_pos hq₀_pr.pos 32))
              _ = 726 ^ 4 * (t ^ 8 * g ^ 8 * P.p ^ 16 * q₀ ^ 32) := by ring
          calc (256 * t ^ 8 * q₀ ^ 36) * (2 * g ^ 17 * P.p ^ 25)
                = t ^ 8 * (512 * g ^ 9 * P.p ^ 9) * (g ^ 8 * P.p ^ 16 * q₀ ^ 36) := by ring
            _ < t ^ 8 * (3 ^ 9 * q₀ ^ 36) * (g ^ 8 * P.p ^ 16 * q₀ ^ 36) :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hpow9 (pow_pos ht1 8))
                  (Nat.mul_pos (Nat.mul_pos (pow_pos hg1 8) (pow_pos P.hp_prime.pos 16))
                    (pow_pos hq₀_pr.pos 36))
            _ = (3 ^ 9 * t ^ 8 * q₀ ^ 36) * (q₀ ^ 36 * (g ^ 8 * P.p ^ 16)) := by ring
            _ < (3 ^ 9 * t ^ 8 * q₀ ^ 36) * (726 ^ 4 * (t ^ 8 * g ^ 8 * P.p ^ 16 * q₀ ^ 32)) :=
                Nat.mul_lt_mul_of_pos_left hmid
                  (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos ht1 8)) (pow_pos hq₀_pr.pos 36))
            _ < (3 ^ 9 * t ^ 8 * q₀ ^ 36) * (726 ^ 4 * (256 * n ^ 8)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpow8 (by positivity))
                  (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos ht1 8)) (pow_pos hq₀_pr.pos 36))
            _ = (256 * t ^ 8 * q₀ ^ 36) * (3 ^ 9 * 726 ^ 4 * n ^ 8) := by ring
        have hg17 : 2 * g ^ 17 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8 :=
          Nat.lt_of_mul_lt_mul_left hmul
        calc 2 * P.p ^ 25 = 2 * 1 * P.p ^ 25 := by ring
          _ ≤ 2 * g ^ 17 * P.p ^ 25 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.one_le_pow 17 g hg1))
          _ < 3 ^ 9 * 726 ^ 4 * n ^ 8 := hg17
    exact ⟨h3a, h3b, h3c⟩
  exact ⟨hf_le1, hf1_imp, hf0_imp⟩

/-! ### Block 4 (`TP-ABC1` & `TP-ABC2`): Global 0-`Poly` `8/25 + δ` (`33/103`) Shattering of `1/3` -/

/-- Convert a pure-`ℕ` inequality `x ^ a < C * y ^ b` into the real bound
`(x : ℝ) ≤ (C : ℝ) * (y : ℝ) ^ ((b : ℝ) / (a : ℝ))`. -/
private theorem nat_pow_lt_mul_pow_imp_rpow_zpe {x y C a b : ℕ}
    (hy : 1 ≤ y) (hC : 1 ≤ C) (ha : 0 < a) (h : x ^ a < C * y ^ b) :
    (x : ℝ) ≤ (C : ℝ) * (y : ℝ) ^ ((b : ℝ) / (a : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hr : (x : ℝ) ^ (a : ℝ) < (C : ℝ) * (y : ℝ) ^ (b : ℝ) := by
    have hc : ((x ^ a : ℕ) : ℝ) < ((C * y ^ b : ℕ) : ℝ) := Nat.cast_lt.mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast] using hc
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg x) _) hr (one_div_pos.mpr ha_pos)
  rw [← Real.rpow_mul (Nat.cast_nonneg x), mul_one_div_cancel ha_pos.ne', Real.rpow_one,
    Real.mul_rpow (by linarith) (Real.rpow_nonneg hy_pos.le _),
    ← Real.rpow_mul hy_pos.le] at hroot
  have hexp : (b : ℝ) * (1 / (a : ℝ)) = (b : ℝ) / (a : ℝ) := by ring
  rw [hexp] at hroot
  have hC_pow : (C : ℝ) ^ (1 / (a : ℝ)) ≤ (C : ℝ) := by
    have h1a : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one ha_pos]; exact_mod_cast ha
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC_ge1 h1a
  exact le_trans hroot.le (mul_le_mul_of_nonneg_right hC_pow (Real.rpow_nonneg hy_pos.le _))

/-- Pure-`ℕ` `β₂` radical-drop inequality for `e₀ = 2, f = 0, ¬ (q₀ ∣ t)` when at least one
prime `r ∣ m'` with `m'.factorization r ≥ 2` contributes to `q₀ ∣ σ 1 (r^(2 e_r))`:
there exists `β₂` with `1 ≤ β₂ ≤ 4` and
`2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4 < 9 * n ^ 2`. -/
private theorem e0_two_beta2_rad_drop_nat_zpe
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : P.m.factorization q₀ = 2) (hp_dvd : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hf0 : ((P.p + 1) / 2).factorization q₀ = 0)
    (hq_ndvd_t : ¬ (q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4))
    (hβ2_ex : ∃ r ∈ (P.m / q₀ ^ 2).primeFactors,
      q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) ∧
      2 ≤ (P.m / q₀ ^ 2).factorization r) :
    let m' := P.m / q₀ ^ 2
    let g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
    ∃ β₂ : ℕ, 1 ≤ β₂ ∧ β₂ ≤ 4 ∧
      2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4 < 9 * n ^ 2 := by
  intro m' g
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hσq4.symm ▸ hp_dvd
  obtain ⟨_, _, hq₀3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hk1_raw, _, hcop_qk_raw,
    h2h, _, hd_eq_raw, hm2_hd, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he2] using hcop_qm'_raw
  have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h := hσq_raw; rw [hσq4] at h; exact h.symm
  have hg1 : 1 ≤ g := by simpa only [hσq4] using hk1_raw
  have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
  have hd_eq : P.index = g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hd_eq_raw
  set h := (P.p + 1) / 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hq_ndvd_h : ¬ (q₀ ∣ h) := fun hd ↦ by
    have hle : 1 ≤ h.factorization q₀ :=
      (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
    omega
  have hq4_dvd_σm' : q₀ ^ 4 ∣ σ 1 (m' ^ 2) := by
    have h1 : q₀ ^ 4 ∣ h * (g * σ 1 (m' ^ 2)) := by
      rw [← hd_eq, ← hm2_hd, hm_eq]; exact ⟨m' ^ 2, by ring⟩
    have hcop : Nat.Coprime (q₀ ^ 4) (h * g) :=
      ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
    exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
  set t := σ 1 (m' ^ 2) / q₀ ^ 4
  have hσm'_eq : σ 1 (m' ^ 2) = t * q₀ ^ 4 := (Nat.div_mul_cancel hq4_dvd_σm').symm
  have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, zero_mul] at hσm'_eq; omega
    · exact hp
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
      have h2m : 2 * P.m ^ 2 = (P.p + 1) * P.index := by
        have h := P.hsigma_m; rw [hα1, pow_one] at h
        have hσ_idx : σ 1 (P.m ^ 2) = P.p * P.index := by
          rw [h]; dsimp only [OddPerfectParams.index]; ring
        have hσn : σ 1 n = 2 * n := by
          have hdiv := hperf.1
          have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
            rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          change σ 1 (P.p ^ P.α * P.m ^ 2) = _
          rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
            sigma_prime_pow_one_eq_zpe P.hp_prime]
        have hmul : P.p * (2 * P.m ^ 2) = P.p * ((P.p + 1) * P.index) := by
          calc P.p * (2 * P.m ^ 2) = 2 * (P.p ^ P.α * P.m ^ 2) := by rw [hα1, pow_one]; ring
            _ = 2 * n := by conv_rhs => rw [P.hn_eq]
            _ = σ 1 n := hσn.symm
            _ = (P.p + 1) * σ 1 (P.m ^ 2) := hmul_σ
            _ = (P.p + 1) * (P.p * P.index) := by rw [hσ_idx]
            _ = P.p * ((P.p + 1) * P.index) := by ring
        exact Nat.mul_left_cancel P.hp_prime.pos hmul
      have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
        have h := P.hsigma_m; rw [hα1, pow_one] at h
        rw [h]; dsimp only [OddPerfectParams.index]; ring
      have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
      calc σ 1 (P.m ^ 2) = P.p * P.index := hσ_eq
        _ < (P.p + 1) * P.index := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self P.p) hidx_pos
        _ = 2 * P.m ^ 2 := h2m.symm
    have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ 4) * σ 1 (m' ^ 2) := by
      have hm2 : P.m ^ 2 = q₀ ^ 4 * m' ^ 2 := by rw [hm_eq]; ring
      rw [hm2]
      exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_qm'.pow_left 4).pow_right 2)
    have hmul : q₀ ^ 4 * σ 1 (m' ^ 2) < q₀ ^ 4 * (2 * m' ^ 2) := by
      calc q₀ ^ 4 * σ 1 (m' ^ 2) < σ 1 (q₀ ^ 4) * σ 1 (m' ^ 2) :=
            Nat.mul_lt_mul_of_pos_right (prime_pow_lt_sigma_zpe hq₀_pr (by decide)) hσm'_pos
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = q₀ ^ 4 * (2 * m' ^ 2) := by rw [hm_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Split `m' = M_rest * M₂` along `S₂ := {r ∈ m'.primeFactors | q₀ ∣ σ(r^(2 e_r)) ∧ 2 ≤ e_r}`.
  set S₂ := m'.primeFactors.filter
    (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) ∧ 2 ≤ m'.factorization r)
  have hS₂_sub : S₂ ⊆ m'.primeFactors := Finset.filter_subset _ _
  obtain ⟨r₀, hr₀_m', hr₀_dvd, hr₀_ge2⟩ := hβ2_ex
  have hr₀_S₂ : r₀ ∈ S₂ := Finset.mem_filter.mpr ⟨hr₀_m', hr₀_dvd, hr₀_ge2⟩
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
  have hcop_split : Nat.Coprime M_rest M₂ := by
    dsimp only [M_rest, M₂]
    refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub hq)
    have hne : p ≠ q := fun heq ↦ (Finset.mem_sdiff.mp hp).2 (heq ▸ hq)
    exact ((Nat.coprime_primes hp_pr hq_pr).mpr hne).pow _ _
  have hσ_split : σ 1 (m' ^ 2) = σ 1 (M_rest ^ 2) * σ 1 (M₂ ^ 2) := by
    rw [hm'_split, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop_split.pow 2 2)
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
  have hσMrest_pos : 0 < σ 1 (M_rest ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hMrest_pos.ne')⟩
  set β₂ := (σ 1 (M₂ ^ 2)).factorization q₀
  -- Show `1 ≤ β₂` via `r₀ ∈ S₂`.
  have hβ₂_ge1 : 1 ≤ β₂ := by
    have hM₂_split : M₂ = r₀ ^ m'.factorization r₀ * ∏ r ∈ S₂.erase r₀, r ^ m'.factorization r :=
      (Finset.mul_prod_erase S₂ _ hr₀_S₂).symm
    have hcop_r₀ : Nat.Coprime (r₀ ^ m'.factorization r₀)
        (∏ r ∈ S₂.erase r₀, r ^ m'.factorization r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr₀_pr : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀_m'
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub (Finset.mem_erase.mp hr).2)
      exact ((Nat.coprime_primes hr₀_pr hr_pr).mpr (Finset.mem_erase.mp hr).1.symm).pow _ _
    have hσ_r₀_dvd : σ 1 (r₀ ^ (2 * m'.factorization r₀)) ∣ σ 1 (M₂ ^ 2) := by
      have hM₂2 : M₂ ^ 2 = r₀ ^ (2 * m'.factorization r₀) *
          (∏ r ∈ S₂.erase r₀, r ^ m'.factorization r) ^ 2 := by
        rw [hM₂_split, mul_pow, ← pow_mul, mul_comm (m'.factorization r₀) 2]
      rw [hM₂2, isMultiplicative_sigma.map_mul_of_coprime
        (by rw [mul_comm 2, pow_mul]; exact hcop_r₀.pow 2 2)]
      exact dvd_mul_right _ _
    exact (hq₀_pr.dvd_iff_one_le_factorization hσM₂_pos.ne').mp (dvd_trans hr₀_dvd hσ_r₀_dvd)
  -- Show `β₂ ≤ 4`.
  have hβ₂_le4 : β₂ ≤ 4 := by
    have hfac_m' : (σ 1 (m' ^ 2)).factorization q₀ = 4 := by
      rw [hσm'_eq, Nat.factorization_mul ht_pos.ne' (pow_ne_zero 4 hq₀_pr.ne_zero), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_t, zero_add, hq₀_pr.factorization_pow,
        Finsupp.single_eq_same]
    have hfac_split : (σ 1 (m' ^ 2)).factorization q₀ =
        (σ 1 (M_rest ^ 2)).factorization q₀ + β₂ := by
      rw [hσ_split, Nat.factorization_mul hσMrest_pos.ne' hσM₂_pos.ne', add_apply]
    omega
  -- Show `q₀ ^ β₂ < 2 * M₂ ^ 2`.
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 := by
    have hMrest_le : M_rest ^ 2 ≤ σ 1 (M_rest ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self _ (pow_ne_zero 2 hMrest_pos.ne'))
    have hmul : M_rest ^ 2 * σ 1 (M₂ ^ 2) < M_rest ^ 2 * (2 * M₂ ^ 2) := by
      calc M_rest ^ 2 * σ 1 (M₂ ^ 2) ≤ σ 1 (M_rest ^ 2) * σ 1 (M₂ ^ 2) :=
            Nat.mul_le_mul_right _ hMrest_le
        _ = σ 1 (m' ^ 2) := hσ_split.symm
        _ < 2 * m' ^ 2 := hσm'_lt
        _ = M_rest ^ 2 * (2 * M₂ ^ 2) := by rw [hm'_split]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hqβ₂_lt : q₀ ^ β₂ < 2 * M₂ ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd hσM₂_pos (Nat.ordProj_dvd _ _)) hσM₂_lt
  -- Show `(radical M₂) ^ 2 ≤ M₂` and `(radical m') ^ 4 ≤ m' ^ 2 * M_rest ^ 2`.
  have hradM₂_sq : (radical M₂) ^ 2 ≤ M₂ := by
    have hpf_sub : M₂.primeFactors ⊆ S₂ := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ q ∈ S₂, q ^ m'.factorization q := Nat.dvd_of_mem_primeFactors hr
      have hex : ∀ T : Finset ℕ, r ∣ ∏ q ∈ T, q ^ m'.factorization q →
          ∃ q ∈ T, r ∣ q ^ m'.factorization q := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro h1; rw [Finset.prod_empty] at h1; exact absurd h1 hr_pr.not_dvd_one
        | @insert a T ha ih =>
          intro h1; rw [Finset.prod_insert ha] at h1
          rcases hr_pr.dvd_mul.mp h1 with hda | hdT
          · exact ⟨a, Finset.mem_insert_self a T, hda⟩
          · obtain ⟨q, hqT, hdq⟩ := ih hdT
            exact ⟨q, Finset.mem_insert_of_mem hqT, hdq⟩
      obtain ⟨q, hqS₂, hqr⟩ := hex S₂ hr_dvd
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
    have hrad_le_self : radical M_rest ≤ M_rest :=
      Nat.le_of_dvd hMrest_pos (radical_dvd_self hMrest_pos.ne').1
    have hrad2 : (radical m') ^ 2 ≤ m' * M_rest := by
      have hmul : radical m' ≤ radical M_rest * radical M₂ := by
        rw [hm'_split]; exact radical_mul_le hMrest_pos.ne' hM₂_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_rest * radical M₂) ^ 2 := Nat.pow_le_pow_left hmul 2
        _ = (radical M_rest) ^ 2 * (radical M₂) ^ 2 := by ring
        _ ≤ M_rest ^ 2 * M₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hrad_le_self 2) hradM₂_sq
        _ = (M_rest * M₂) * M_rest := by ring
        _ = m' * M_rest := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2 2
    simpa only [mul_pow, ← pow_mul] using h
  -- Combine with `2 * g * P.p ^ 2 * m' ^ 2 < 3 * n`.
  have h2gp_lt : 2 * g * P.p < 3 * q₀ ^ 4 := by
    rw [mul_assoc, hgp]
    have h1 : 2 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) < q₀ ^ 4 := by
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
      have hid : (3 + y) ^ 4 = 2 * ((3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1) +
          (y ^ 4 + 10 * y ^ 3 + 34 * y ^ 2 + 40 * y + 1) := by ring
      omega
    omega
  have hn_eq : n = P.p * q₀ ^ 4 * m' ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = _
    rw [hα1, pow_one, hm_eq]; ring
  have h2gpm2 : 2 * g * P.p ^ 2 * m' ^ 2 < 3 * n := by
    calc 2 * g * P.p ^ 2 * m' ^ 2 = (2 * g * P.p) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ 4) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2gp_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p * q₀ ^ 4 * m' ^ 2) := by ring
      _ = 3 * n := by conv_rhs => rw [hn_eq]
  have h4g2p4 : 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 < 9 * n ^ 2 := by
    have h := Nat.pow_lt_pow_left h2gpm2 (by decide : 2 ≠ 0)
    have hlhs : (2 * g * P.p ^ 2 * m' ^ 2) ^ 2 = 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 := by ring
    have hrhs : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
    rwa [hlhs, hrhs] at h
  have hrad_pos : 0 < radical m' := (radical_dvd_self hm'_pos.ne').2
  have hqβ₂_rad4 : q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4 := by
    calc q₀ ^ β₂ * (radical m') ^ 4 < (2 * M₂ ^ 2) * (radical m') ^ 4 :=
          Nat.mul_lt_mul_of_pos_right hqβ₂_lt (pow_pos hrad_pos 4)
      _ ≤ (2 * M₂ ^ 2) * (m' ^ 2 * M_rest ^ 2) := Nat.mul_le_mul_left _ hrad_m'4
      _ = 2 * m' ^ 2 * (M_rest * M₂) ^ 2 := by ring
      _ = 2 * m' ^ 4 := by rw [← hm'_split]; ring
  refine ⟨β₂, hβ₂_ge1, hβ₂_le4, ?_⟩
  calc 2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4
        = (2 * g ^ 2 * P.p ^ 4) * (q₀ ^ β₂ * (radical m') ^ 4) := by ring
    _ < (2 * g ^ 2 * P.p ^ 4) * (2 * m' ^ 4) :=
        Nat.mul_lt_mul_of_pos_left hqβ₂_rad4
          (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hg1 2)) (pow_pos P.hp_prime.pos 4))
    _ = 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 := by ring
    _ < 9 * n ^ 2 := h4g2p4

/-- **Block 4 Core (`TP-ABC1`)**: 0-`Poly` `EffectiveABC` radical-drop engine for `e₀ = 2, f = 0,
¬ (q₀ ∣ t), β₂ ≥ 1`: for EVERY `0 < ε ≤ 1 / 19`,
`(P.p : ℝ) ≤ max 1 (3 * 2^ε * (9/2)^((1+ε)/4) * K ε) * (n : ℝ) ^ ((8 + 8 * ε) / (25 + 5 * ε))`. -/
private theorem e0_two_beta2_ge_one_rad_drop_zpe
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (ε : ℝ) (hε : 0 < ε) (hε19 : ε ≤ 1 / 19)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : P.m.factorization q₀ = 2) (hp_dvd : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hf0 : ((P.p + 1) / 2).factorization q₀ = 0)
    (hq_ndvd_t : ¬ (q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4))
    (hβ2_ex : ∃ r ∈ (P.m / q₀ ^ 2).primeFactors,
      q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) ∧
      2 ≤ (P.m / q₀ ^ 2).factorization r) :
    (P.p : ℝ) ≤ max 1 (3 * (2 : ℝ) ^ ε * (9 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε) *
      (n : ℝ) ^ ((8 + 8 * ε) / (25 + 5 * ε)) := by
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hσq4.symm ▸ hp_dvd
  set m' := P.m / q₀ ^ 2
  set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
  obtain ⟨_, _, _, _, _, hm'_pos_raw, _, hσq_raw, hk1_raw, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h := hσq_raw; rw [hσq4] at h; exact h.symm
  have hg1 : 1 ≤ g := by simpa only [hσq4] using hk1_raw
  have hmaster_raw := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hmaster : (P.p : ℝ) < 3 * (2 : ℝ) ^ ε * K ε * (g : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hmaster_raw
  obtain ⟨β₂, hβ₂_ge1, hβ₂_le4, hnat_bd⟩ :=
    e0_two_beta2_rad_drop_nat_zpe hodd hperf P hα1 hq₀_m he2 hp_dvd hf0 hq_ndvd_t hβ2_ex
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  set βR : ℝ := (β₂ : ℝ)
  have hβR_ge1 : (1 : ℝ) ≤ βR := by dsimp only [βR]; exact_mod_cast hβ₂_ge1
  have hβR_le4 : βR ≤ 4 := by dsimp only [βR]; exact_mod_cast hβ₂_le4
  -- Step 1: `(rad m')^(1+ε) * (g^2 * p^4 * q₀^β₂)^((1+ε)/4) < (9/2)^((1+ε)/4) * n^((1+ε)/2)`.
  have hbd_r : (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4 <
      (9 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have hc : ((2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4 : ℕ) : ℝ) <
        ((9 * n ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_bd
    push_cast at hc; linarith
  have hfac_pos : 0 < (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ := by positivity
  have hrad_mul : (radical m' : ℝ) ^ (1 + ε) *
      ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) <
      (9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
    have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
      rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have h2 : ((9 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
        (9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    rw [h1, ← Real.mul_rpow (by positivity) hfac_pos.le, ← h2]
    have hcomm : (radical m' : ℝ) ^ 4 * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) =
        (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4 := by ring
    rw [hcomm]
    exact Real.rpow_lt_rpow (by positivity) hbd_r (by linarith)
  -- Step 2: Simplify LHS product `p * (g^2 * p^4 * q₀^β₂)^((1+ε)/4)`.
  have hlhs_eq : (P.p : ℝ) * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) =
      (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (g : ℝ) 2, ← Real.rpow_mul hg_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 4, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (q₀ : ℝ) β₂, ← Real.rpow_mul hq₀_pos.le]
    have hg_e : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
    have hp_e : (4 : ℕ) * ((1 + ε) / 4) = 1 + ε := by push_cast; ring
    have hq_e : (β₂ : ℝ) * ((1 + ε) / 4) = βR * (1 + ε) / 4 := by dsimp only [βR]; ring
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
      have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    rw [hg_e, hp_e, hq_e]
    calc (P.p : ℝ) * ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4))
          = (g : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by ring
      _ = (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by rw [hp_add]
  -- Step 3: Net `q₀` exponent `Eq > 0` and `q₀ ^ Eq < (g * p) ^ (Eq / 4)`.
  set Eq : ℝ := (8 - βR + (12 - βR) * ε) / 4
  have hEq_pos : 0 < Eq := by
    have h1 : 0 < (12 - βR) * ε := mul_pos (by linarith) hε
    dsimp only [Eq]; linarith
  have hq_split : (q₀ : ℝ) ^ (2 + 3 * ε) = (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (q₀ : ℝ) ^ Eq := by
    rw [← Real.rpow_add hq₀_pos]; congr 1; dsimp only [Eq]; ring
  have hq_lt_gp : (q₀ : ℝ) ^ Eq < (g : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ (Eq / 4) := by
    have hq4_lt : q₀ ^ 4 < g * P.p := by rw [hgp]; omega
    have hq4_r : (q₀ : ℝ) ^ (4 : ℝ) < (g : ℝ) * (P.p : ℝ) := by
      have hc : ((q₀ ^ 4 : ℕ) : ℝ) < ((g * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq4_lt
      simpa only [Nat.cast_pow, Nat.cast_mul, Real.rpow_ofNat] using hc
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq4_r (by positivity : 0 < Eq / 4)
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hg_pos.le hp_pos.le] at h
    have hexp : (4 : ℝ) * (Eq / 4) = Eq := by ring
    rwa [hexp] at h
  -- Step 4: Cancel `q₀ ^ (βR * (1 + ε) / 4)`, `g ^ ((1 + ε) / 2)`, and `P.p ^ (Eq / 4)`.
  set B : ℝ := 3 * (2 : ℝ) ^ ε * (9 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε
  have hB_pos : 0 < B := by positivity
  set D : ℝ := (24 + βR + (4 + βR) * ε) / 16
  have hD_gt1 : (1 : ℝ) < D := by
    have h1 : 0 < (4 + βR) * ε := mul_pos (by linarith) hε
    dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hg_exp_le : ε + Eq / 4 ≤ (1 + ε) / 2 := by
    dsimp only [Eq]
    have h1 : (20 - βR) * ε ≤ 19 * (1 / 19 : ℝ) := by
      calc (20 - βR) * ε ≤ 19 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ ≤ 19 * (1 / 19 : ℝ) := mul_le_mul_of_nonneg_left hε19 (by norm_num)
    linarith
  have hg_pow_le : (g : ℝ) ^ (ε + Eq / 4) ≤ (g : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hg_ge1 hg_exp_le
  have hp_D_lt : (P.p : ℝ) ^ D < B * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hp_split : (P.p : ℝ) ^ (2 + ε) = (P.p : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [Eq, D]; ring
    have hcancel_pos : 0 < (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
        (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by positivity
    have hstep : ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
          (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (P.p : ℝ) ^ D <
        ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
          (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (P.p : ℝ) ^ D
            = (P.p : ℝ) * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) := by
              rw [hlhs_eq, hp_split]; ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) *
              ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hfac_pos _)
        _ = (3 * (2 : ℝ) ^ ε * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) *
                ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) :=
            mul_lt_mul_of_pos_left hrad_mul (by positivity)
        _ = B * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (q₀ : ℝ) ^ Eq *
              (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [hq_split]; dsimp only [B]; ring
        _ < B * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) *
              ((g : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ (Eq / 4)) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = B * ((g : ℝ) ^ ε * (g : ℝ) ^ (Eq / 4)) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by ring
        _ = B * (g : ℝ) ^ (ε + Eq / 4) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [← Real.rpow_add hg_pos]
        _ ≤ B * (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep hcancel_pos.le
  -- Step 5: Take `1 / D`-th root and bound exponent using `βR ≥ 1`.
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_D_lt (one_div_pos.mpr hD_pos)
  rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one,
    Real.mul_rpow hB_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
  have hB_le : B ^ (1 / D) ≤ max 1 B := by
    calc B ^ (1 / D) ≤ (max 1 B) ^ (1 / D) :=
          Real.rpow_le_rpow hB_pos.le (le_max_right 1 B) (one_div_pos.mpr hD_pos).le
      _ ≤ (max 1 B) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B)
            (by rw [div_le_one hD_pos]; exact hD_gt1.le)
      _ = max 1 B := Real.rpow_one _
  have hexp_le : (1 + ε) / 2 * (1 / D) ≤ (8 + 8 * ε) / (25 + 5 * ε) := by
    have hD_ge : (25 + 5 * ε) / 16 ≤ D := by
      have h1 : 5 * ε ≤ (4 + βR) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      dsimp only [D]; linarith
    have hrew : (1 + ε) / 2 * (1 / D) = (1 + ε) / (2 * D) := by rw [div_mul_div_comm, mul_one]
    rw [hrew, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact le_trans hroot.le (mul_le_mul hB_le
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)
    (Real.rpow_nonneg hn_pos.le _) (by positivity))

/-- Master global 0-`Poly` `EffectiveABC` sub-cubic bound parameterized by `0 < ε ≤ 1 / 19`:
every odd perfect number satisfies `(P₁(n) : ℝ) ≤ C * (n : ℝ) ^ ((8 + 8 * ε) / (25 + 5 * ε))`. -/
private theorem largest_prime_eight_twentyfifths_of_eps_zpe
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (ε : ℝ) (hε : 0 < ε) (hε19 : ε ≤ 1 / 19) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((8 + 8 * ε) / (25 + 5 * ε)) := by
  obtain ⟨C_e3, hCe3_pos, h_e3⟩ :=
    (abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC).1
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set C_β2 : ℝ := max 1 (3 * (2 : ℝ) ^ ε * (9 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε)
  set C_u : ℝ := ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ)
  set C : ℝ := max (max C_e3 C_β2) C_u
  have hC_ge1 : (1 : ℝ) ≤ C := by
    have hCu1 : (1 : ℝ) ≤ C_u := by dsimp only [C_u]; norm_num
    exact le_trans hCu1 (le_max_right _ _)
  have hC_pos : 0 < C := by linarith
  set γ : ℝ := (8 + 8 * ε) / (25 + 5 * ε)
  have hγ_gt : (8 : ℝ) / 25 < γ := by
    dsimp only [γ]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hn_pf_ne : n.primeFactors.Nonempty := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact ⟨P.p, Finset.mem_insert_self _ _⟩
  set P₁ := nthLargestPrimeFactor n 1
  have hP₁_mem : P₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
  by_cases hP₁_p : P₁ = P.p
  · rw [hP₁_p]
    by_cases hα5 : 5 ≤ P.α
    · have hp5_lt : P.p ^ 5 < 2 * n ^ 1 := by
        have hp5_le : P.p ^ 5 ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
            (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_zpe P) 2))
        have hn_pos_nat : 0 < n := hperf.2
        rw [pow_one]; omega
      have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 2) (by decide : 0 < 5) hp5_lt
      calc (P.p : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by simpa using h1
        _ ≤ C * (n : ℝ) ^ γ :=
            mul_le_mul (le_trans (by dsimp only [C_u]; norm_num) (le_max_right _ _))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      obtain ⟨q₀, e, _, k, _, hq₀_m, hq₀_pr, _, _, he1, he_eq, _, _, _, hσq_eq, _, _, _, _,
        _, _, _, _⟩ := alpha_one_euler_gen_decomp hodd hperf P hα1
      have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        ⟨k, by rw [← he_eq, hσq_eq]; ring⟩
      rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨
          3 ≤ P.m.factorization q₀) with he_eq1 | he_eq2 | he_ge3
      · -- `e₀ = 1`: unconditional `4/13 < 8/25` from Block 1.
        have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
          rw [he_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hq₀_pr
        have hp13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
          hodd hperf P hα1 hq₀_m he_eq1 (hσq2 ▸ hp_dvd)).1
        have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 6561) (by decide : 0 < 13) hp13
        calc (P.p : ℝ) ≤ (6561 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 13) := by simpa using h1
          _ ≤ C * (n : ℝ) ^ γ :=
              mul_le_mul (le_trans (by dsimp only [C_u]; norm_num) (le_max_right _ _))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le
      · -- `e₀ = 2`: Block 3 (`f = 1`, `q₀ ∣ t`, `β₂ = 0`) + Block 4 (`β₂ ≥ 1`).
        have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
          rw [he_eq2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
        have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hσq4 ▸ hp_dvd
        obtain ⟨hf_le1, hf1_imp, hf0_imp⟩ :=
          alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he_eq2 hp_dvd4
        rcases (by omega : ((P.p + 1) / 2).factorization q₀ = 1 ∨
            ((P.p + 1) / 2).factorization q₀ = 0) with hf1 | hf0
        · have hp10 : P.p ^ 10 < 8 * n ^ 3 := by
            have h := hf1_imp hf1
            have hrhs : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
            rwa [hrhs] at h
          have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 8) (by decide : 0 < 10) hp10
          calc (P.p : ℝ) ≤ (8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by simpa using h1
            _ ≤ C * (n : ℝ) ^ γ :=
                mul_le_mul (le_trans (by dsimp only [C_u]; norm_num) (le_max_right _ _))
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                  (Real.rpow_nonneg hn_pos.le _) hC_pos.le
        · obtain ⟨_, hqt_imp, hβ2_zero_imp⟩ := hf0_imp hf0
          by_cases hqt : q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4
          · have hp13 : P.p ^ 13 < 243 * n ^ 4 := by
              have h := hqt_imp hqt; omega
            have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 243) (by decide : 0 < 13) hp13
            calc (P.p : ℝ) ≤ (243 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 13) := by simpa using h1
              _ ≤ C * (n : ℝ) ^ γ :=
                  mul_le_mul (le_trans (by dsimp only [C_u]; norm_num) (le_max_right _ _))
                    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                    (Real.rpow_nonneg hn_pos.le _) hC_pos.le
          · by_cases hβ2_ex : ∃ r ∈ (P.m / q₀ ^ 2).primeFactors,
                q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) ∧
                2 ≤ (P.m / q₀ ^ 2).factorization r
            · have hbd := e0_two_beta2_ge_one_rad_drop_zpe K hABC ε hε hε19
                hodd hperf P hα1 hq₀_m he_eq2 hp_dvd4 hf0 hqt hβ2_ex
              exact le_trans hbd (mul_le_mul_of_nonneg_right
                (le_trans (le_max_right C_e3 C_β2) (le_max_left _ _))
                (Real.rpow_nonneg hn_pos.le _))
            · have hβ2_0 : ∀ r ∈ (P.m / q₀ ^ 2).primeFactors,
                  q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) →
                  (P.m / q₀ ^ 2).factorization r = 1 := by
                intro r hr hdiv
                have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
                have hm'_ne : P.m / q₀ ^ 2 ≠ 0 := (Nat.mem_primeFactors.mp hr).2.2
                have hge1 : 1 ≤ (P.m / q₀ ^ 2).factorization r :=
                  (hr_pr.dvd_iff_one_le_factorization hm'_ne).mp (Nat.dvd_of_mem_primeFactors hr)
                by_contra hne1
                exact hβ2_ex ⟨r, hr, hdiv, by omega⟩
              have hp25 : P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8 := by
                have h := hβ2_zero_imp hqt hβ2_0; omega
              have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 3 ^ 9 * 726 ^ 4)
                (by decide : 0 < 25) hp25
              have h1' : (P.p : ℝ) ≤ C_u * (n : ℝ) ^ ((8 : ℝ) / 25) := by
                dsimp only [C_u]
                simpa only [Nat.cast_ofNat] using h1
              calc (P.p : ℝ) ≤ C_u * (n : ℝ) ^ ((8 : ℝ) / 25) := h1'
                _ ≤ C * (n : ℝ) ^ γ :=
                    mul_le_mul (le_max_right _ _)
                      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ_gt.le)
                      (Real.rpow_nonneg hn_pos.le _) hC_pos.le
      · -- `e₀ ≥ 3`: `9/29 < 8/25` from `abc_uniform_global_rupture_e_ge_three_and_mod3_eq2`.
        have hbd := h_e3 n q₀ hodd hperf P hα1 hq₀_m hp_dvd he_ge3
        rw [← hP₁_p]
        calc (P₁ : ℝ) ≤ C_e3 * (n : ℝ) ^ ((9 : ℝ) / 29) := hbd
          _ ≤ C * (n : ℝ) ^ γ :=
              mul_le_mul (le_trans (le_max_left C_e3 C_β2) (le_max_left _ _))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le
  · -- Non-Euler prime `P₁ ≠ P.p`: unconditionally `P₁ ^ 4 < n`.
    have hP₁_4 : P₁ ^ 4 < 1 * n ^ 1 := by
      simpa only [one_mul, pow_one] using
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p
    have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 le_rfl (by decide : 0 < 4) hP₁_4
    calc (P₁ : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa using h1
      _ ≤ C * (n : ℝ) ^ γ :=
          mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (Real.rpow_nonneg hn_pos.le _) hC_pos.le

/-- **Block 4 Headline (`TP-ABC1`)**: Global 0-`Poly` shattering of Acquaah–Konyagin's `1/3` cubic
barrier (ZERO residual pocket, ZERO `Poly`, ZERO `JRB`!): under `EffectiveABCConjectureStmt K`
alone, for EVERY `δ > 0`, there exists `C > 0` such that EVERY odd perfect number `n` satisfies
`(nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 25 + δ)`. -/
theorem odd_perfect_largest_prime_sub_cubic_global_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 25 + δ) := by
  set ε : ℝ := min δ (1 / 19)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε19 : ε ≤ 1 / 19 := min_le_right _ _
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  obtain ⟨C, hC_pos, hbd⟩ := largest_prime_eight_twentyfifths_of_eps_zpe K hABC ε hε hε19
  have hexp : (8 + 8 * ε) / (25 + 5 * ε) ≤ (8 : ℝ) / 25 + δ := by
    have h1 : (8 + 8 * ε) / (25 + 5 * ε) ≤ (8 : ℝ) / 25 + ε := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : 0 ≤ ε * ε := mul_nonneg hε.le hε.le
      linarith
    linarith
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  exact le_trans (hbd n hodd hperf)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) hC_pos.le)

/-- **Block 4 Headline (`TP-ABC2`)**: Concrete rational global 0-`Poly` shattering of `1/3`
under `EffectiveABCConjectureStmt K` alone:
`(nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((33 : ℝ) / 103)` (`33/103 ≈ 0.32039 < 1/3`). -/
theorem odd_perfect_largest_prime_33_103_global_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((33 : ℝ) / 103) := by
  obtain ⟨C, hC_pos, hbd⟩ :=
    largest_prime_eight_twentyfifths_of_eps_zpe K hABC (1 / 700) (by norm_num) (by norm_num)
  have hexp : (8 + 8 * (1 / 700 : ℝ)) / (25 + 5 * (1 / 700 : ℝ)) ≤ (33 : ℝ) / 103 := by norm_num
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  exact le_trans (hbd n hodd hperf)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) hC_pos.le)

/-! ### Block 5 (`TP-ABC3`): Fixed-`g` Universal Belyi–Granville (`Φ₅(q) + g`) & Sharp `4/13 + δ` / `9/29` Isolation -/

private theorem critIn_mono_zpe {Φ : Polynomial ℚ} {S T : Finset ℚ} (hST : S ⊆ T)
    (h : CritIn Φ S) : CritIn Φ T := by
  rcases h with ⟨m, hm⟩
  refine ⟨m, dvd_trans hm (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset S T _ hST) m)⟩

private theorem critIn_comp_affine_zpe {Φ : Polynomial ℚ} {S : Finset ℚ} {a b : ℚ}
    (ha : a ≠ 0) (h : CritIn Φ S) :
    let L : Polynomial ℚ := Polynomial.C a * Polynomial.X + Polynomial.C b
    CritIn (L.comp Φ) (S.image (fun s ↦ a * s + b)) ∧
    (L.comp Φ).natDegree = Φ.natDegree ∧
    ∀ s : ℚ, L.comp Φ - Polynomial.C (a * s + b) = Polynomial.C a * (Φ - Polynomial.C s) := by
  intro L
  have hL_comp : L.comp Φ = Polynomial.C a * Φ + Polynomial.C b := by
    dsimp only [L]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hL_sub : ∀ s : ℚ, L.comp Φ - Polynomial.C (a * s + b) =
      Polynomial.C a * (Φ - Polynomial.C s) := by
    intro s; rw [hL_comp, map_add, map_mul]; ring
  have hL_deriv : Polynomial.derivative (L.comp Φ) = Polynomial.C a * Polynomial.derivative Φ := by
    rw [hL_comp, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_C, add_zero]
  have hL_deg : (L.comp Φ).natDegree = Φ.natDegree := by
    rw [hL_comp]
    by_cases hΦ0 : Φ.natDegree = 0
    · have hΦc : Φ = Polynomial.C (Φ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hΦ0
      rw [hΦ0, hΦc, ← map_mul, ← map_add, Polynomial.natDegree_C]
    · have hΦne : Φ ≠ 0 := fun h0 ↦ hΦ0 (by rw [h0, Polynomial.natDegree_zero])
      have hmul_deg : (Polynomial.C a * Φ).natDegree = Φ.natDegree :=
        Polynomial.natDegree_C_mul ha
      have hmul_ne : Polynomial.C a * Φ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hΦne
      have hlt : (Polynomial.C b).degree < (Polynomial.C a * Φ).degree := by
        rw [Polynomial.degree_eq_natDegree hmul_ne, hmul_deg]
        exact lt_of_le_of_lt Polynomial.degree_C_le
          (WithBot.coe_lt_coe.mpr (show 0 < Φ.natDegree by omega))
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hmul_deg]
  have hinj : Function.Injective (fun s : ℚ ↦ a * s + b) := fun x y hxy ↦
    mul_left_cancel₀ ha (by linarith)
  have hprod : ∏ t ∈ S.image (fun s ↦ a * s + b), (L.comp Φ - Polynomial.C t) =
      Polynomial.C (a ^ S.card) * ∏ s ∈ S, (Φ - Polynomial.C s) := by
    rw [Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]
    calc ∏ s ∈ S, (L.comp Φ - Polynomial.C (a * s + b))
        = ∏ s ∈ S, (Polynomial.C a * (Φ - Polynomial.C s)) :=
          Finset.prod_congr rfl fun s _ ↦ hL_sub s
      _ = (∏ _s ∈ S, Polynomial.C a) * ∏ s ∈ S, (Φ - Polynomial.C s) := Finset.prod_mul_distrib
      _ = Polynomial.C (a ^ S.card) * ∏ s ∈ S, (Φ - Polynomial.C s) := by
          rw [Finset.prod_const, map_pow]
  have hcrit : CritIn (L.comp Φ) (S.image (fun s ↦ a * s + b)) := by
    rcases h with ⟨m, q, hq⟩
    refine ⟨m, Polynomial.C (a ^ (S.card * m) * a⁻¹) * q, ?_⟩
    rw [hprod, mul_pow, ← map_pow, ← pow_mul, hq, hL_deriv]
    have hinv : Polynomial.C a * Polynomial.C (a ^ (S.card * m) * a⁻¹) =
        Polynomial.C (a ^ (S.card * m)) := by
      rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
      congr 1; field_simp [ha]
    calc Polynomial.C (a ^ (S.card * m)) * (Polynomial.derivative Φ * q)
        = (Polynomial.C a * Polynomial.C (a ^ (S.card * m) * a⁻¹)) * (Polynomial.derivative Φ * q) := by
          rw [hinv]
      _ = Polynomial.C a * Polynomial.derivative Φ * (Polynomial.C (a ^ (S.card * m) * a⁻¹) * q) := by
          ring
  exact ⟨hcrit, hL_deg, hL_sub⟩

private theorem poly_sub_eval_dvd_comp_zpe (B Ψ : Polynomial ℚ) (s : ℚ) :
    Ψ - Polynomial.C s ∣ B.comp Ψ - Polynomial.C (B.eval s) := by
  have hdvd : Polynomial.X - Polynomial.C s ∣ B - Polynomial.C (B.eval s) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q.comp Ψ, ?_⟩
  have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp Ψ) hQ
  simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp]
    using hcomp

private theorem critIn_belyi_step_zpe {Ψ : Polynomial ℚ} {S : Finset ℚ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h0 : (0 : ℚ) ∈ S) (h1 : (1 : ℚ) ∈ S)
    (hr : ((a : ℚ) / ((a + b : ℚ))) ∈ S) (hΨ : CritIn Ψ S) :
    let c : ℚ := ((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)
    let B : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ a * (1 - Polynomial.X) ^ b
    CritIn (B.comp Ψ) (S.image B.eval) ∧
    (S.image B.eval).card ≤ S.card - 1 ∧
    (B.comp Ψ).natDegree = (a + b) * Ψ.natDegree ∧
    ∀ s : ℚ, Ψ - Polynomial.C s ∣ B.comp Ψ - Polynomial.C (B.eval s) := by
  intro c B
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hab_pos : (0 : ℚ) < (a + b : ℚ) := by positivity
  have hc_pos : 0 < c := by positivity
  set r : ℚ := (a : ℚ) / (a + b : ℚ)
  have hB_eval0 : B.eval 0 = 0 := by
    dsimp only [B]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, zero_pow (by omega : a ≠ 0), mul_zero, zero_mul]
  have hB_eval1 : B.eval 1 = 0 := by
    dsimp only [B]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, sub_self, zero_pow (by omega : b ≠ 0), mul_zero]
  have hB_evalr : B.eval r = 1 := by
    dsimp only [B, c, r]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    have h1mr : 1 - (a : ℚ) / (a + b : ℚ) = (b : ℚ) / (a + b : ℚ) := by
      field_simp [hab_pos.ne']; ring
    rw [h1mr, div_pow, div_pow, pow_add]
    field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
  have hB_deg : B.natDegree = a + b := by
    have h1mX_deg : (1 - Polynomial.X : Polynomial ℚ).natDegree = 1 := by
      have h1 : (1 - Polynomial.X : Polynomial ℚ) = -(Polynomial.X - Polynomial.C 1) := by
        rw [Polynomial.C_1]; ring
      rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    have h1mX_ne : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    dsimp only [B]
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_pos.ne')
          (pow_ne_zero a Polynomial.X_ne_zero)) (pow_ne_zero b h1mX_ne),
      Polynomial.natDegree_C_mul hc_pos.ne', Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, h1mX_deg, mul_one]
  have hcomp_deg : (B.comp Ψ).natDegree = (a + b) * Ψ.natDegree := by
    rw [Polynomial.natDegree_comp, hB_deg]
  have hcard : (S.image B.eval).card ≤ S.card - 1 := by
    have hsub : S.image B.eval ⊆ (S.erase 1).image B.eval := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      by_cases hs1 : s = 1
      · subst hs1
        exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by norm_num, h0⟩, by rw [hB_eval0, hB_eval1]⟩
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs1, hs⟩, rfl⟩
    calc (S.image B.eval).card ≤ ((S.erase 1).image B.eval).card := Finset.card_le_card hsub
      _ ≤ (S.erase 1).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem h1
  have hB'_eq : Polynomial.derivative B =
      Polynomial.C c * Polynomial.X ^ (a - 1) * (1 - Polynomial.X) ^ (b - 1) *
        (Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Polynomial.X) := by
    dsimp only [B]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    have hXa : (Polynomial.X : Polynomial ℚ) ^ a = Polynomial.X ^ (a - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have h1Xb : (1 - Polynomial.X : Polynomial ℚ) ^ b =
        (1 - Polynomial.X) ^ (b - 1) * (1 - Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    have hCab : Polynomial.C (a + b : ℚ) = Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) := map_add _ _ _
    rw [hCab]
    conv_lhs => rw [h1Xb, hXa]
    ring
  set T : Finset ℚ := S.image B.eval
  set P_T : Polynomial ℚ := ∏ t ∈ T, (B.comp Ψ - Polynomial.C t)
  have h0_mem_T : (0 : ℚ) ∈ T := Finset.mem_image.mpr ⟨0, h0, hB_eval0⟩
  have h1_mem_T : (1 : ℚ) ∈ T := Finset.mem_image.mpr ⟨r, hr, hB_evalr⟩
  have hBΨ_dvd_PT : B.comp Ψ ∣ P_T := by
    have h := Finset.dvd_prod_of_mem (fun t ↦ B.comp Ψ - Polynomial.C t) h0_mem_T
    simpa only [Polynomial.C_0, sub_zero] using h
  have hBΨ1_dvd_PT : B.comp Ψ - 1 ∣ P_T := by
    have h := Finset.dvd_prod_of_mem (fun t ↦ B.comp Ψ - Polynomial.C t) h1_mem_T
    simpa only [Polynomial.C_1] using h
  have hBΨ_eq : B.comp Ψ = Polynomial.C c * Ψ ^ a * (1 - Ψ) ^ b := by
    dsimp only [B]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]
  have hΨ_dvd_BΨ : Ψ ∣ B.comp Ψ := by
    rw [hBΨ_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self Ψ (by omega)) _) _
  have h1Ψ_dvd_BΨ : 1 - Ψ ∣ B.comp Ψ := by
    rw [hBΨ_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self (1 - Ψ) (by omega)) _
  have hlin_dvd_BΨ1 : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ ∣ B.comp Ψ - 1 := by
    have hd := poly_sub_eval_dvd_comp_zpe B Ψ r
    rw [hB_evalr, Polynomial.C_1] at hd
    have hlin_eq : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ =
        -Polynomial.C (a + b : ℚ) * (Ψ - Polynomial.C r) := by
      have har : (a + b : ℚ) * r = (a : ℚ) := mul_div_cancel₀ (a : ℚ) hab_pos.ne'
      have hC : Polynomial.C (a + b : ℚ) * Polynomial.C r = Polynomial.C (a : ℚ) := by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), har]
      rw [mul_sub]; linear_combination -hC
    rw [hlin_eq]
    have hunit : IsUnit (-Polynomial.C (a + b : ℚ)) := by
      refine isUnit_iff_exists_inv.mpr ⟨-Polynomial.C (a + b : ℚ)⁻¹, ?_⟩
      rw [neg_mul_neg, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ),
        mul_inv_cancel₀ hab_pos.ne', Polynomial.C_1]
    exact hunit.mul_left_dvd.mpr hd
  have hB'comp_dvd : (Polynomial.derivative B).comp Ψ ∣ P_T ^ (a + b) := by
    rw [hB'_eq]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]
    have h1 : Ψ ^ (a - 1) ∣ P_T ^ (a - 1) := pow_dvd_pow_of_dvd (dvd_trans hΨ_dvd_BΨ hBΨ_dvd_PT) _
    have h2 : (1 - Ψ) ^ (b - 1) ∣ P_T ^ (b - 1) :=
      pow_dvd_pow_of_dvd (dvd_trans h1Ψ_dvd_BΨ hBΨ_dvd_PT) _
    have h3 : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ ∣ P_T :=
      dvd_trans hlin_dvd_BΨ1 hBΨ1_dvd_PT
    have hunit : IsUnit (Polynomial.C c) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hc_pos.ne', Polynomial.C_1]⟩
    have hprod_dvd : Ψ ^ (a - 1) * (1 - Ψ) ^ (b - 1) *
        (Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ) ∣ P_T ^ (a - 1 + (b - 1) + 1) := by
      rw [pow_add, pow_add, pow_one]; exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hcomb := dvd_trans hprod_dvd (pow_dvd_pow P_T (by omega : a - 1 + (b - 1) + 1 ≤ a + b))
    rw [mul_assoc (Polynomial.C c), mul_assoc (Polynomial.C c)]
    exact hunit.mul_left_dvd.mpr hcomb
  have hΨ'_dvd : ∃ k : ℕ, Polynomial.derivative Ψ ∣ P_T ^ k := by
    rcases hΨ with ⟨m, hm⟩
    have hprod_S : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ P_T ^ S.card := by
      have h1 : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ ∏ _s ∈ S, P_T := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
        exact dvd_trans (poly_sub_eval_dvd_comp_zpe B Ψ s)
          (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem B.eval hs))
      rwa [Finset.prod_const] at h1
    exact ⟨S.card * m, dvd_trans hm (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hprod_S m)⟩
  have hcrit : CritIn (B.comp Ψ) T := by
    rcases hΨ'_dvd with ⟨k, hk⟩
    refine ⟨a + b + k, ?_⟩
    rw [Polynomial.derivative_comp, pow_add, mul_comm]
    exact mul_dvd_mul hB'comp_dvd hk
  exact ⟨hcrit, hcard, hcomp_deg, poly_sub_eval_dvd_comp_zpe B Ψ⟩

private theorem critIn_reduce_by_one_zpe {Ψ F : Polynomial ℚ} {S : Finset ℚ} {s₀ : ℚ}
    (hS3 : 3 ≤ S.card) (hs₀ : s₀ ∈ S) (hF : F ∣ Ψ - Polynomial.C s₀) (hΨ : CritIn Ψ S) :
    ∃ (Ψ₁ : Polynomial ℚ) (S₁ : Finset ℚ) (s₁ : ℚ),
      CritIn Ψ₁ S₁ ∧ S₁.card ≤ S.card - 1 ∧ Ψ.natDegree ≤ Ψ₁.natDegree ∧
      s₁ ∈ S₁ ∧ F ∣ Ψ₁ - Polynomial.C s₁ := by
  have h3 : ∃ x y z : ℚ, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x < y ∧ y < z := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega)
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    rcases lt_or_gt_of_ne hvu with h1 | h1 <;>
      rcases lt_or_gt_of_ne hwu with h2 | h2 <;>
      rcases lt_or_gt_of_ne hwv with h3 | h3
    · exact ⟨w, v, u, hwS, hvS, hu, h3, h1⟩
    · exact ⟨v, w, u, hvS, hwS, hu, h3, h2⟩
    · exact ⟨v, u, w, hvS, hu, hwS, h1, h2⟩
    · exact ⟨v, u, w, hvS, hu, hwS, h1, h2⟩
    · exact ⟨w, u, v, hwS, hu, hvS, h2, h1⟩
    · exact ⟨w, u, v, hwS, hu, hvS, h2, h1⟩
    · exact ⟨u, w, v, hu, hwS, hvS, h2, h3⟩
    · exact ⟨u, v, w, hu, hvS, hwS, h1, h3⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := h3
  set d : ℚ := (z - x)⁻¹
  have hzx_pos : 0 < z - x := by linarith
  have hd_ne : d ≠ 0 := inv_ne_zero hzx_pos.ne'
  set b_aff : ℚ := -x * d
  obtain ⟨hcritL, hdegL, hsubL⟩ := critIn_comp_affine_zpe (a := d) (b := b_aff) hd_ne hΨ
  set L : Polynomial ℚ := Polynomial.C d * Polynomial.X + Polynomial.C b_aff
  set ΨL : Polynomial ℚ := L.comp Ψ
  set SL : Finset ℚ := S.image (fun s ↦ d * s + b_aff)
  have hSL_card : SL.card = S.card :=
    Finset.card_image_of_injective S fun u v huv ↦ mul_left_cancel₀ hd_ne (by linarith)
  have h0_SL : (0 : ℚ) ∈ SL := Finset.mem_image.mpr ⟨x, hx, by dsimp only [b_aff]; ring⟩
  have h1_SL : (1 : ℚ) ∈ SL := Finset.mem_image.mpr ⟨z, hz, by
    dsimp only [d, b_aff]; field_simp [hzx_pos.ne']; ring⟩
  set r : ℚ := d * y + b_aff
  have hr_SL : r ∈ SL := Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hr_pos : 0 < r := by
    have h1 : r = (y - x) / (z - x) := by dsimp only [r, d, b_aff]; field_simp [hzx_pos.ne']; ring
    rw [h1]; exact div_pos (by linarith) hzx_pos
  have hr_lt1 : r < 1 := by
    have h1 : r = (y - x) / (z - x) := by dsimp only [r, d, b_aff]; field_simp [hzx_pos.ne']; ring
    rw [h1, div_lt_one hzx_pos]; linarith
  set aN : ℕ := r.num.natAbs
  set bN : ℕ := r.den - r.num.natAbs
  have haN_pos : 1 ≤ aN := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr_pos).ne'
  have hr_num_lt_den : r.num < (r.den : ℤ) := by
    have h1 := hr_lt1
    rw [← Rat.num_div_den r, div_lt_one (Nat.cast_pos.mpr r.den_pos)] at h1
    exact_mod_cast h1
  have hr_num_nn : 0 ≤ r.num := (Rat.num_pos.mpr hr_pos).le
  have hbN_pos : 1 ≤ bN := by omega
  have hr_eq_ab : r = (aN : ℚ) / ((aN + bN : ℚ)) := by
    conv_lhs => rw [← Rat.num_div_den r]
    have hnum : (aN : ℚ) = (r.num : ℚ) := by
      dsimp only [aN]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr_num_nn]
    have hden : (aN : ℚ) + (bN : ℚ) = (r.den : ℚ) := by
      have : aN + bN = r.den := by omega
      exact_mod_cast this
    rw [← hden, hnum]
  rw [hr_eq_ab] at hr_SL
  obtain ⟨hcritB, hcardB, hdegB, hdvdB⟩ :=
    critIn_belyi_step_zpe haN_pos hbN_pos h0_SL h1_SL hr_SL hcritL
  set c : ℚ := ((aN + bN : ℚ) ^ (aN + bN)) / ((aN : ℚ) ^ aN * (bN : ℚ) ^ bN)
  set B : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ aN * (1 - Polynomial.X) ^ bN
  refine ⟨B.comp ΨL, SL.image B.eval, B.eval (d * s₀ + b_aff), hcritB, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hdegB, hdegL]; exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Finset.mem_image_of_mem B.eval (Finset.mem_image_of_mem _ hs₀)
  · exact dvd_trans (by rw [hsubL s₀]; exact dvd_mul_of_dvd_right hF _) (hdvdB (d * s₀ + b_aff))

private theorem poly_derivative_ne_zero_of_pos_deg_zpe {p : Polynomial ℚ}
    (hd : 1 ≤ p.natDegree) : Polynomial.derivative p ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun q : Polynomial ℚ ↦ q.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hd] at hcoeff
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, Polynomial.natDegree_zero] at hd; omega
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hdeg_ne : (((p.natDegree - 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero hlc hdeg_ne hcoeff

private theorem poly_isUnit_of_natDegree_zero_zpe {p : Polynomial ℚ} (hp : p ≠ 0)
    (hd : p.natDegree = 0) : IsUnit p := by
  set c0 : ℚ := p.coeff 0
  have heq : p = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc : c0 ≠ 0 := fun h0 ↦ hp (by rw [heq, h0, Polynomial.C_0])
  refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c0⁻¹, ?_⟩
  rw [heq, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hc, Polynomial.C_1]

private theorem poly_gcd_isCoprime_quotients_zpe {a b : Polynomial ℚ} (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    ∃ r s : Polynomial ℚ, g ≠ 0 ∧ a = g * r ∧ b = g * s ∧ IsCoprime r s := by
  intro g
  have hg_ne : g ≠ 0 := fun h0 ↦ ha ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_right a b
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  have hcop : IsCoprime r s := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA a b * r + EuclideanDomain.gcdB a b * s) = g * 1 := by
      calc g * (EuclideanDomain.gcdA a b * r + EuclideanDomain.gcdB a b * s)
          = (g * r) * EuclideanDomain.gcdA a b + (g * s) * EuclideanDomain.gcdB a b := by ring
        _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← hr, ← hs]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  exact ⟨r, s, hg_ne, hr, hs, hcop⟩

private theorem poly_dvd_pow_of_dvd_deriv_mul_zpe :
    ∀ (n : ℕ) (g R : Polynomial ℚ), g ≠ 0 → g.natDegree ≤ n →
      g ∣ Polynomial.derivative g * R → g ∣ R ^ n := by
  intro n
  induction n with
  | zero =>
    intro g R hg hdeg _
    exact (poly_isUnit_of_natDegree_zero_zpe hg (by omega)).dvd
  | succ n ih =>
    intro g R hg hdeg hdvd
    by_cases hg0 : g.natDegree = 0
    · exact (poly_isUnit_of_natDegree_zero_zpe hg hg0).dvd
    · have hg'_ne : Polynomial.derivative g ≠ 0 :=
        poly_derivative_ne_zero_of_pos_deg_zpe (by omega)
      obtain ⟨r, s, hd_ne, hgr, hg's, hcop_rs⟩ :=
        poly_gcd_isCoprime_quotients_zpe (b := Polynomial.derivative g) hg
      set d := EuclideanDomain.gcd g (Polynomial.derivative g)
      have hr_dvd_R : r ∣ R := by
        have h1 : d * r ∣ d * (s * R) := by rw [← mul_assoc, ← hg's, ← hgr]; exact hdvd
        rcases h1 with ⟨w, hw⟩
        exact hcop_rs.dvd_of_dvd_mul_left ⟨w, mul_left_cancel₀ hd_ne (by linear_combination hw)⟩
      have hd_dvd_d'R : d ∣ Polynomial.derivative d * R := by
        have hd_g' : d ∣ Polynomial.derivative g := ⟨s, hg's⟩
        rw [hgr, Polynomial.derivative_mul] at hd_g'
        exact dvd_trans ((dvd_add_left (dvd_mul_right d _)).mp hd_g') (mul_dvd_mul_left _ hr_dvd_R)
      have hd_deg : d.natDegree ≤ n := by
        have h1 := Polynomial.natDegree_le_of_dvd ⟨s, hg's⟩ hg'_ne
        have h2 := Polynomial.natDegree_derivative_le g
        omega
      rw [hgr, pow_succ]
      exact mul_dvd_mul (ih d R hd_ne hd_deg hd_dvd_d'R) hr_dvd_R

private theorem poly_squarefree_dvd_of_dvd_pow_zpe {F Q : Polynomial ℚ} {k : ℕ}
    (hsq : Squarefree F) (hF : F ≠ 0) (hdvd : F ∣ Q ^ k) : F ∣ Q := by
  obtain ⟨F₁, Q₁, _, hFg, hQg, hcop_FQ⟩ := poly_gcd_isCoprime_quotients_zpe (b := Q) hF
  set g := EuclideanDomain.gcd F Q
  have hF1_dvd_gpow : F₁ ∣ g ^ k := by
    have h1 : F₁ ∣ Q ^ k := dvd_trans ⟨g, by rw [hFg, mul_comm]⟩ hdvd
    rw [hQg, mul_pow] at h1
    exact (hcop_FQ.pow_right (n := k)).dvd_of_dvd_mul_right h1
  have hF1_ne : F₁ ≠ 0 := fun h0 ↦ hF (by rw [hFg, h0, mul_zero])
  have hcop_F1g : IsCoprime F₁ g := by
    obtain ⟨u, v, _, hF1d, hgd, _⟩ := poly_gcd_isCoprime_quotients_zpe (b := g) hF1_ne
    set d := EuclideanDomain.gcd F₁ g
    have hdu : IsUnit d := hsq d (by rw [hFg, hF1d, hgd]; exact ⟨v * u, by ring⟩)
    rcases hdu.exists_left_inv with ⟨inv, hinv⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab F₁ g
    refine ⟨inv * EuclideanDomain.gcdA F₁ g, inv * EuclideanDomain.gcdB F₁ g, ?_⟩
    calc inv * EuclideanDomain.gcdA F₁ g * F₁ + inv * EuclideanDomain.gcdB F₁ g * g
        = inv * (F₁ * EuclideanDomain.gcdA F₁ g + g * EuclideanDomain.gcdB F₁ g) := by ring
      _ = inv * d := by rw [← hbez]
      _ = 1 := hinv
  have hF1_unit : IsUnit F₁ :=
    isUnit_of_dvd_one
      ((hcop_F1g.pow_right (n := k)).dvd_of_dvd_mul_left (by simpa only [mul_one] using hF1_dvd_gpow))
  rcases hF1_unit.exists_right_inv with ⟨inv, hinv⟩
  refine ⟨inv * Q₁, ?_⟩
  calc Q = g * Q₁ := hQg
    _ = g * (F₁ * inv) * Q₁ := by rw [hinv, mul_one]
    _ = (g * F₁) * (inv * Q₁) := by ring
    _ = F * (inv * Q₁) := by rw [← hFg]

private theorem squarefree_of_isCoprime_derivative_zpe {F : Polynomial ℚ}
    (hcop : IsCoprime F (Polynomial.derivative F)) : Squarefree F := by
  intro d hd
  rcases hd with ⟨q, hq⟩
  rcases hcop with ⟨u, v, huv⟩
  have hd_F : d ∣ F := ⟨d * q, by rw [hq]; ring⟩
  have hd_F' : d ∣ Polynomial.derivative F := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
    exact ⟨Polynomial.derivative d * q + Polynomial.derivative d * q + d * Polynomial.derivative q,
      by ring⟩
  have hd_1 : d ∣ 1 := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hd_F u) (dvd_mul_of_dvd_right hd_F' v)
  exact isUnit_of_dvd_one hd_1

private theorem poly_rad_deg_bound_of_critIn_zero_one_deg5_zpe
    {Φ F : Polynomial ℚ} (hdegΦ : 5 ≤ Φ.natDegree) (hcrit : CritIn Φ {0, 1})
    (hF_deg : F.natDegree = 5) (hF_sq : Squarefree F) (hF_dvd : F ∣ Φ * (1 - Φ)) :
    let M := Φ.natDegree
    ∃ R₀ R₁ H : Polynomial ℚ,
      R₀ ≠ 0 ∧ R₁ ≠ 0 ∧ H ≠ 0 ∧
      Φ ∣ R₀ ^ (M + 1) ∧ (1 - Φ) ∣ R₁ ^ (M + 1) ∧
      R₀ * R₁ = F * H ∧ H.natDegree ≤ M - 4 := by
  intro M
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegΦ; omega
  have h1Φ_deg : (1 - Φ).natDegree = M := by
    have hlt : (1 : Polynomial ℚ).degree < (-Φ).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hΦ_ne]
      exact lt_of_le_of_lt Polynomial.degree_one_le
        (WithBot.coe_lt_coe.mpr (show 0 < M by omega))
    have h1 : (1 - Φ : Polynomial ℚ) = -Φ + 1 := by ring
    rw [h1, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_neg]
  have h1Φ_ne : (1 - Φ : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at h1Φ_deg; omega
  have hΦ'_ne : Polynomial.derivative Φ ≠ 0 := poly_derivative_ne_zero_of_pos_deg_zpe (by omega)
  have hΦ'_deg : (Polynomial.derivative Φ).natDegree = M - 1 := by
    have hle := Polynomial.natDegree_derivative_le Φ
    have hge : M - 1 ≤ (Polynomial.derivative Φ).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ M)]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hΦ_ne) (by positivity)
    omega
  obtain ⟨R₀, S₀, hg0_ne, hΦ_eq, hΦ'0_eq, hcop_R0S0⟩ :=
    poly_gcd_isCoprime_quotients_zpe (b := Polynomial.derivative Φ) hΦ_ne
  set g₀ := EuclideanDomain.gcd Φ (Polynomial.derivative Φ)
  have h1Φ'_eq : Polynomial.derivative (1 - Φ) = -Polynomial.derivative Φ := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub]
  obtain ⟨R₁, S₁, hg1_ne, h1Φ_eq, h1Φ'_eq', hcop_R1S1⟩ :=
    poly_gcd_isCoprime_quotients_zpe (b := Polynomial.derivative (1 - Φ)) h1Φ_ne
  set g₁ := EuclideanDomain.gcd (1 - Φ) (Polynomial.derivative (1 - Φ))
  have hR0_ne : R₀ ≠ 0 := fun h0 ↦ hΦ_ne (by rw [hΦ_eq, h0, mul_zero])
  have hR1_ne : R₁ ≠ 0 := fun h0 ↦ h1Φ_ne (by rw [h1Φ_eq, h0, mul_zero])
  have hg0_pow : g₀ ∣ R₀ ^ g₀.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_zpe g₀.natDegree g₀ R₀ hg0_ne le_rfl ?_
    have hd : g₀ ∣ Polynomial.derivative Φ := ⟨S₀, hΦ'0_eq⟩
    rw [hΦ_eq, Polynomial.derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right g₀ _)).mp hd
  have hg1_pow : g₁ ∣ R₁ ^ g₁.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_zpe g₁.natDegree g₁ R₁ hg1_ne le_rfl ?_
    have hd : g₁ ∣ Polynomial.derivative (1 - Φ) := ⟨S₁, h1Φ'_eq'⟩
    rw [h1Φ_eq, Polynomial.derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right g₁ _)).mp hd
  have hg0_deg_le : g₀.natDegree ≤ M := Polynomial.natDegree_le_of_dvd ⟨R₀, hΦ_eq⟩ hΦ_ne
  have hg1_deg_le : g₁.natDegree ≤ M :=
    h1Φ_deg ▸ Polynomial.natDegree_le_of_dvd ⟨R₁, h1Φ_eq⟩ h1Φ_ne
  have hΦ_dvd_R0pow : Φ ∣ R₀ ^ (M + 1) := by
    rw [hΦ_eq]
    exact dvd_trans (mul_dvd_mul hg0_pow dvd_rfl)
      (by rw [← pow_succ]; exact pow_dvd_pow R₀ (by omega))
  have h1Φ_dvd_R1pow : 1 - Φ ∣ R₁ ^ (M + 1) := by
    rw [h1Φ_eq]
    exact dvd_trans (mul_dvd_mul hg1_pow dvd_rfl)
      (by rw [← pow_succ]; exact pow_dvd_pow R₁ (by omega))
  have hΦ'_dvd_g0g1 : Polynomial.derivative Φ ∣ g₀ * g₁ := by
    rcases hcrit with ⟨m, hm⟩
    have hprod01 : (∏ s ∈ ({0, 1} : Finset ℚ), (Φ - Polynomial.C s)) = -(Φ * (1 - Φ)) := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Polynomial.C_0, Polynomial.C_1,
        sub_zero]; ring
    rw [hprod01, neg_pow, mul_pow] at hm
    have hΦ'_dvd_mul : Polynomial.derivative Φ ∣ Φ ^ m * (1 - Φ) ^ m := by
      rcases hm with ⟨w, hw⟩
      exact ⟨(-1) ^ m * w, by
        have h1 : (-1 : Polynomial ℚ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
        calc Φ ^ m * (1 - Φ) ^ m = ((-1) ^ m * (-1) ^ m) * (Φ ^ m * (1 - Φ) ^ m) := by
              rw [h1, one_mul]
          _ = (-1) ^ m * ((-1) ^ m * (Φ ^ m * (1 - Φ) ^ m)) := by ring
          _ = (-1) ^ m * (Polynomial.derivative Φ * w) := by rw [hw]
          _ = Polynomial.derivative Φ * ((-1) ^ m * w) := by ring⟩
    obtain ⟨d₁, a₁, hd0_ne, hΦ'd0, hΦmd0, hcop_d1a1⟩ :=
      poly_gcd_isCoprime_quotients_zpe (b := Φ ^ m) hΦ'_ne
    set d₀ := EuclideanDomain.gcd (Polynomial.derivative Φ) (Φ ^ m)
    have hd1_dvd_1Φm : d₁ ∣ (1 - Φ) ^ m := by
      have h1 : d₀ * d₁ ∣ d₀ * (a₁ * (1 - Φ) ^ m) := by
        rw [← mul_assoc, ← hΦmd0, ← hΦ'd0]; exact hΦ'_dvd_mul
      rcases h1 with ⟨w, hw⟩
      exact hcop_d1a1.dvd_of_dvd_mul_left ⟨w, mul_left_cancel₀ hd0_ne (by linear_combination hw)⟩
    have hd0_dvd_g0 : d₀ ∣ g₀ := by
      have hd0_Φ' : d₀ ∣ g₀ * S₀ := hΦ'0_eq ▸ ⟨d₁, hΦ'd0⟩
      have hd0_R0 : d₀ ∣ R₀ ^ ((M + 1) * m) := by
        rw [pow_mul]; exact dvd_trans ⟨a₁, hΦmd0⟩ (pow_dvd_pow_of_dvd hΦ_dvd_R0pow m)
      have hcop_d0S0 : IsCoprime d₀ S₀ := by
        rcases hcop_R0S0.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd0_R0 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d0S0.dvd_of_dvd_mul_right hd0_Φ'
    have hd1_dvd_g1 : d₁ ∣ g₁ := by
      have hd1_1Φ' : d₁ ∣ g₁ * S₁ := by
        rw [← h1Φ'_eq', h1Φ'_eq]; exact ⟨-d₀, by rw [hΦ'd0]; ring⟩
      have hd1_R1 : d₁ ∣ R₁ ^ ((M + 1) * m) := by
        rw [pow_mul]; exact dvd_trans hd1_dvd_1Φm (pow_dvd_pow_of_dvd h1Φ_dvd_R1pow m)
      have hcop_d1S1 : IsCoprime d₁ S₁ := by
        rcases hcop_R1S1.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd1_R1 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d1S1.dvd_of_dvd_mul_right hd1_1Φ'
    rw [hΦ'd0]; exact mul_dvd_mul hd0_dvd_g0 hd1_dvd_g1
  have hg_deg_sum : M - 1 ≤ g₀.natDegree + g₁.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hΦ'_dvd_g0g1 (mul_ne_zero hg0_ne hg1_ne)
    rwa [hΦ'_deg, Polynomial.natDegree_mul hg0_ne hg1_ne] at h1
  have hR01_deg : (R₀ * R₁).natDegree ≤ M + 1 := by
    have h0 : g₀.natDegree + R₀.natDegree = M := by
      rw [← Polynomial.natDegree_mul hg0_ne hR0_ne, ← hΦ_eq]
    have h1 : g₁.natDegree + R₁.natDegree = M := by
      rw [← Polynomial.natDegree_mul hg1_ne hR1_ne, ← h1Φ_eq, h1Φ_deg]
    rw [Polynomial.natDegree_mul hR0_ne hR1_ne]; omega
  have hF_ne : F ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_dvd_R01 : F ∣ R₀ * R₁ := by
    refine poly_squarefree_dvd_of_dvd_pow_zpe hF_sq hF_ne (k := M + 1) ?_
    rw [mul_pow]; exact dvd_trans hF_dvd (mul_dvd_mul hΦ_dvd_R0pow h1Φ_dvd_R1pow)
  rcases hF_dvd_R01 with ⟨H, hH⟩
  have hH_ne : H ≠ 0 := fun h0 ↦ mul_ne_zero hR0_ne hR1_ne (by rw [hH, h0, mul_zero])
  have hH_deg : H.natDegree ≤ M - 4 := by
    have h1 : F.natDegree + H.natDegree = (R₀ * R₁).natDegree := by
      rw [← Polynomial.natDegree_mul hF_ne hH_ne, ← hH]
    omega
  exact ⟨R₀, R₁, H, hR0_ne, hR1_ne, hH_ne, hΦ_dvd_R0pow, h1Φ_dvd_R1pow, hH, hH_deg⟩

private theorem poly_clear_denoms_zpe (P : Polynomial ℚ) :
    ∃ (D : ℕ) (PZ : Polynomial ℤ), 0 < D ∧
      PZ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  classical
  set D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (P.coeff i).den_pos
  set PZ : Polynomial ℤ :=
    ∑ i ∈ P.support, Polynomial.monomial i (((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num)
  refine ⟨D, PZ, hD_pos, ?_⟩
  dsimp only [PZ]
  rw [Polynomial.map_sum]
  conv_rhs => rw [P.as_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (P.coeff j).den) hi
  have hmul : (D / (P.coeff i).den) * (P.coeff i).den = D := Nat.div_mul_cancel hdvd
  have hden_pos : (0 : ℚ) < ((P.coeff i).den : ℚ) := Nat.cast_pos.mpr (P.coeff i).den_pos
  conv_rhs => rw [← Rat.num_div_den (P.coeff i)]
  have hD_cast : (D : ℚ) = ((D / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ) := by
    exact_mod_cast hmul.symm
  rw [hD_cast]; field_simp [hden_pos.ne']

private theorem int_natAbs_finset_sum_le_zpe {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem poly_int_eval_upper_bound_zpe (P : Polynomial ℤ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (P.eval (q : ℤ)).natAbs ≤ C * q ^ P.natDegree := by
  set C : ℕ := (∑ i ∈ P.support, (P.coeff i).natAbs) + 1
  refine ⟨C, by omega, fun q hq ↦ ?_⟩
  have hev : P.eval (q : ℤ) = ∑ i ∈ P.support, P.coeff i * (q : ℤ) ^ i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hev]
  calc (∑ i ∈ P.support, P.coeff i * (q : ℤ) ^ i).natAbs
      ≤ ∑ i ∈ P.support, (P.coeff i * (q : ℤ) ^ i).natAbs := int_natAbs_finset_sum_le_zpe _ _
    _ = ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    _ ≤ ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_right hq (Polynomial.le_natDegree_of_mem_supp i hi)
    _ = (∑ i ∈ P.support, (P.coeff i).natAbs) * q ^ P.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ C * q ^ P.natDegree := Nat.mul_le_mul_right _ (by omega)

private theorem poly_int_eval_lower_bound_zpe (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (B : ℕ) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      q ^ P.natDegree ≤ 2 * (P.eval (q : ℤ)).natAbs ∧ B < (P.eval (q : ℤ)).natAbs := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hlc_pos : 1 ≤ P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  obtain ⟨Ce, _, hCe⟩ := poly_int_eval_upper_bound_zpe P.eraseLead
  have herase_deg : P.eraseLead.natDegree ≤ P.natDegree - 1 := by
    by_cases he0 : P.eraseLead = 0
    · rw [he0, Polynomial.natDegree_zero]; omega
    · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
      · omega
      · exact absurd h he0
  set Q : ℕ := max (2 * Ce + 1) (2 * B + 3)
  refine ⟨Q, by omega, fun q hq ↦ ?_⟩
  have hsplit : P.eval (q : ℤ) = P.leadingCoeff * (q : ℤ) ^ P.natDegree + P.eraseLead.eval (q : ℤ) := by
    conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, add_comm]
  have hlead_ge : q ^ P.natDegree ≤ (P.leadingCoeff * (q : ℤ) ^ P.natDegree).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hlc_pos
  have herase_le : (P.eraseLead.eval (q : ℤ)).natAbs ≤ Ce * q ^ (P.natDegree - 1) :=
    le_trans (hCe q (by omega)) (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_right (by omega) herase_deg))
  have h2erase_le : 2 * (P.eraseLead.eval (q : ℤ)).natAbs ≤ q ^ P.natDegree := by
    calc 2 * (P.eraseLead.eval (q : ℤ)).natAbs
        ≤ 2 * (Ce * q ^ (P.natDegree - 1)) := Nat.mul_le_mul_left 2 herase_le
      _ = (2 * Ce) * q ^ (P.natDegree - 1) := by ring
      _ ≤ q * q ^ (P.natDegree - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = q ^ P.natDegree := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have htri : (P.leadingCoeff * (q : ℤ) ^ P.natDegree).natAbs ≤
      (P.eval (q : ℤ)).natAbs + (P.eraseLead.eval (q : ℤ)).natAbs := by
    have hsub : P.leadingCoeff * (q : ℤ) ^ P.natDegree = P.eval (q : ℤ) + (-P.eraseLead.eval (q : ℤ)) := by
      linarith
    rw [hsub]
    simpa only [Int.natAbs_neg] using Int.natAbs_add_le (P.eval (q : ℤ)) (-P.eraseLead.eval (q : ℤ))
  have hq_le_pow : q ≤ q ^ P.natDegree := Nat.le_self_pow (by omega) q
  exact ⟨by omega, by omega⟩

private theorem poly_int_eval_ne_zero_large_zpe (P : Polynomial ℤ) (hP : P ≠ 0) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → P.eval (q : ℤ) ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · refine ⟨3, le_rfl, fun q _ ↦ ?_⟩
    have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, Polynomial.C_0])
    rw [hPc, Polynomial.eval_C]; exact hc
  · obtain ⟨Q, hQ3, hQ⟩ := poly_int_eval_lower_bound_zpe P (by omega) 0
    exact ⟨Q, hQ3, fun q hq h0 ↦ by have := (hQ q hq).2; rw [h0] at this; simp at this⟩

private theorem radical_le_of_prime_dvd_zpe {A B : ℕ} (hB : 0 < B)
    (h : ∀ r : ℕ, r.Prime → r ∣ A → r ∣ B) : radical A ≤ B := by
  have hdvd : radical A ∣ B := by
    unfold radical
    exact Finset.prod_primes_dvd B (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).prime)
      (fun r hr ↦ h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
  exact Nat.le_of_dvd hB hdvd

/-- One-step Belyi tower for `F_{5,g}(X) = X^5 + g X - (g + 1) = (X - 1) * (Φ₅(X) + g)` via the
1-line universal polynomial `G_{5,g}(X) = (X^5 + g X)^4` (critical set `{v_crit, 0, (g+1)^4}`). -/
private theorem belyi_tower_phi5_add_const_zpe (g : ℕ) (hg : 1 ≤ g) :
    let gQ : ℚ := (g : ℚ)
    let F : Polynomial ℚ := Polynomial.X ^ 5 + Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1)
    F.natDegree = 5 ∧ Squarefree F ∧
    ∃ Φ : Polynomial ℚ, 20 ≤ Φ.natDegree ∧ CritIn Φ {0, 1} ∧ F ∣ Φ * (1 - Φ) := by
  intro gQ F
  have hgQ_pos : (0 : ℚ) < gQ := Nat.cast_pos.mpr hg
  have hF_deg : F.natDegree = 5 := by
    have hlin_deg : (Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1) : Polynomial ℚ).degree <
        ((Polynomial.X : Polynomial ℚ) ^ 5).degree := by
      have h1 : (Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1) : Polynomial ℚ).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C_mul hgQ_pos.ne', Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C]; omega
      by_cases h0 : (Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1) : Polynomial ℚ) = 0
      · rw [h0, Polynomial.degree_zero, Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe 5
      · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt h1 (by decide))
    have hrew : F = Polynomial.X ^ 5 + (Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1)) := by
      dsimp only [F]; ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_degree_lt hlin_deg, Polynomial.natDegree_X_pow]
  have hF_sq : Squarefree F := by
    refine squarefree_of_isCoprime_derivative_zpe ?_
    have hF'_eq : Polynomial.derivative F = Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ := by
      dsimp only [F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, Polynomial.derivative_C, sub_zero]
      simp only [Nat.cast_ofNat]
    set d : ℚ := 4 * gQ
    set c : ℚ := 5 * (gQ + 1)
    set Q : Polynomial ℚ := (Polynomial.C d * Polynomial.X) ^ 3 +
      Polynomial.C c * (Polynomial.C d * Polynomial.X) ^ 2 +
      Polynomial.C (c ^ 2) * (Polynomial.C d * Polynomial.X) + Polynomial.C (c ^ 3)
    set Δ : ℚ := 5 * c ^ 4 + d ^ 4 * gQ
    have hΔ_pos : 0 < Δ := by dsimp only [Δ, c, d]; positivity
    refine ⟨Polynomial.C Δ⁻¹ * (-Polynomial.C 25 * Q),
      Polynomial.C Δ⁻¹ * (Polynomial.C (d ^ 4) + Polynomial.C 5 * Polynomial.X * Q), ?_⟩
    have hid : (-Polynomial.C 25 * Q) * F +
        (Polynomial.C (d ^ 4) + Polynomial.C 5 * Polynomial.X * Q) * Polynomial.derivative F =
        Polynomial.C Δ := by
      rw [hF'_eq]
      dsimp only [F, Q, Δ, d, c]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    calc Polynomial.C Δ⁻¹ * (-Polynomial.C 25 * Q) * F +
          Polynomial.C Δ⁻¹ * (Polynomial.C (d ^ 4) + Polynomial.C 5 * Polynomial.X * Q) *
            Polynomial.derivative F
        = Polynomial.C Δ⁻¹ * ((-Polynomial.C 25 * Q) * F +
            (Polynomial.C (d ^ 4) + Polynomial.C 5 * Polynomial.X * Q) *
              Polynomial.derivative F) := by ring
      _ = Polynomial.C Δ⁻¹ * Polynomial.C Δ := by rw [hid]
      _ = 1 := by rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), inv_mul_cancel₀ hΔ_pos.ne', Polynomial.C_1]
  -- Universal polynomial `G = (X^5 + gQ * X)^4` with critical values `{v_crit, 0, (gQ+1)^4}`.
  set A : Polynomial ℚ := Polynomial.X ^ 5 + Polynomial.C gQ * Polynomial.X
  set G : Polynomial ℚ := A ^ 4
  have hA_deg : A.natDegree = 5 := by
    have hlt : (Polynomial.C gQ * Polynomial.X : Polynomial ℚ).degree <
        ((Polynomial.X : Polynomial ℚ) ^ 5).degree := by
      have hne : Polynomial.C gQ * Polynomial.X ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hgQ_pos.ne') Polynomial.X_ne_zero
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_C_mul hgQ_pos.ne',
        Polynomial.natDegree_X, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hG_deg : G.natDegree = 20 := by
    dsimp only [G]; rw [Polynomial.natDegree_pow, hA_deg]
  set v_crit : ℚ := -(256 : ℚ) * gQ ^ 5 / 3125
  set s₀ : ℚ := (gQ + 1) ^ 4
  set S₀ : Finset ℚ := {v_crit, 0, s₀}
  have hv_lt0 : v_crit < 0 := by
    dsimp only [v_crit]
    have hpos : (0 : ℚ) < 256 * gQ ^ 5 / 3125 := by positivity
    linarith
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hS₀_card : S₀.card = 3 := by
    dsimp only [S₀]
    rw [Finset.card_insert_of_notMem (by simp; constructor <;> linarith),
      Finset.card_insert_of_notMem (by simp; linarith), Finset.card_singleton]
  have hG'_eq : Polynomial.derivative G =
      Polynomial.C 4 * A ^ 3 * (Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) := by
    dsimp only [G, A]
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
    simp only [Nat.cast_ofNat]
  have h5X4_dvd : Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ ∣ G - Polynomial.C v_crit := by
    set R_fac : Polynomial ℚ := Polynomial.C 125 * Polynomial.X ^ 12 +
      Polynomial.C (450 * gQ) * Polynomial.X ^ 8 +
      Polynomial.C (565 * gQ ^ 2) * Polynomial.X ^ 4 + Polynomial.C (256 * gQ ^ 3)
    refine ⟨Polynomial.C (3125 : ℚ)⁻¹ * ((Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) * R_fac), ?_⟩
    have hid : Polynomial.C (3125 : ℚ) * (G - Polynomial.C v_crit) =
        (Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) ^ 2 * R_fac := by
      have hCv : Polynomial.C (3125 : ℚ) * Polynomial.C v_crit = Polynomial.C (-256 * gQ ^ 5) := by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
        congr 1; dsimp only [v_crit]; ring
      rw [mul_sub, hCv]
      dsimp only [G, A, R_fac]
      simp only [map_neg, map_mul, map_pow, map_ofNat]
      ring
    have hinv : Polynomial.C (3125 : ℚ)⁻¹ * Polynomial.C (3125 : ℚ) = 1 := by
      rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]; norm_num
    calc G - Polynomial.C v_crit
        = Polynomial.C (3125 : ℚ)⁻¹ * (Polynomial.C (3125 : ℚ) * (G - Polynomial.C v_crit)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = Polynomial.C (3125 : ℚ)⁻¹ * ((Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) ^ 2 * R_fac) := by
          rw [hid]
      _ = (Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) *
            (Polynomial.C (3125 : ℚ)⁻¹ * ((Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) * R_fac)) := by
          ring
  have hcritG : CritIn G S₀ := by
    refine ⟨1, ?_⟩
    rw [pow_one, hG'_eq]
    have hprod_S₀ : ∏ s ∈ S₀, (G - Polynomial.C s) =
        (G - Polynomial.C v_crit) * G * (G - Polynomial.C s₀) := by
      dsimp only [S₀]
      rw [Finset.prod_insert (by simp; constructor <;> linarith),
        Finset.prod_insert (by simp; linarith), Finset.prod_singleton, Polynomial.C_0, sub_zero]
      ring
    rw [hprod_S₀]
    have hunit4 : IsUnit (Polynomial.C (4 : ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C (4 : ℚ)⁻¹, by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]; norm_num⟩
    have hA3_dvd_G : A ^ 3 ∣ G := ⟨A, by dsimp only [G]; ring⟩
    rw [mul_assoc (Polynomial.C 4)]
    refine hunit4.mul_left_dvd.mpr ?_
    have h1 : A ^ 3 * (Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C gQ) ∣
        G * (G - Polynomial.C v_crit) := mul_dvd_mul hA3_dvd_G h5X4_dvd
    rw [mul_comm G (G - Polynomial.C v_crit)] at h1
    exact dvd_mul_of_dvd_left h1 _
  have hF_dvd_G : F ∣ G - Polynomial.C s₀ := by
    refine ⟨A ^ 3 + Polynomial.C (gQ + 1) * A ^ 2 + Polynomial.C ((gQ + 1) ^ 2) * A +
        Polynomial.C ((gQ + 1) ^ 3), ?_⟩
    dsimp only [G, F, A, s₀]
    simp only [map_pow]; ring
  have hs₀_mem : s₀ ∈ S₀ := by dsimp only [S₀]; simp
  obtain ⟨Ψ₁, S₁, s₁, hcrit1, hcard1, hdeg1, hs₁_mem, hF_dvd1⟩ :=
    critIn_reduce_by_one_zpe (by omega : 3 ≤ S₀.card) hs₀_mem hF_dvd_G hcritG
  have hdeg1_20 : 20 ≤ Ψ₁.natDegree := by omega
  have hcard1_le2 : S₁.card ≤ 2 := by omega
  -- Affinely map `S₁` into `{0, 1}` with `s₁ ↦ 0`.
  by_cases hother : ∃ s₂ ∈ S₁, s₂ ≠ s₁
  · obtain ⟨s₂, hs₂_mem, hs₂_ne⟩ := hother
    set a_aff : ℚ := (s₂ - s₁)⁻¹
    have ha_ne : a_aff ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs₂_ne)
    set b_aff : ℚ := -s₁ * a_aff
    obtain ⟨hcritΦ, hdegΦ, hsubΦ⟩ := critIn_comp_affine_zpe (a := a_aff) (b := b_aff) ha_ne hcrit1
    set L : Polynomial ℚ := Polynomial.C a_aff * Polynomial.X + Polynomial.C b_aff
    set Φ : Polynomial ℚ := L.comp Ψ₁
    have hS₁_sub_pair : S₁ ⊆ {s₁, s₂} := by
      intro x hx
      by_contra hnot
      have h3 : ({x, s₁, s₂} : Finset ℚ) ⊆ S₁ := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hcard3 : ({x, s₁, s₂} : Finset ℚ).card = 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]),
          Finset.card_insert_of_notMem (by simp [hs₂_ne.symm]), Finset.card_singleton]
      have := Finset.card_le_card h3; omega
    have himg_sub : S₁.image (fun s ↦ a_aff * s + b_aff) ⊆ {0, 1} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have hmem := hS₁_sub_pair hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl
      · left; dsimp only [b_aff]; ring
      · right; dsimp only [a_aff, b_aff]; field_simp [sub_ne_zero.mpr hs₂_ne]; ring
    have hF_dvd_Φ : F ∣ Φ := by
      have h0 := hsubΦ s₁
      have hval : a_aff * s₁ + b_aff = 0 := by dsimp only [b_aff]; ring
      rw [hval, Polynomial.C_0, sub_zero] at h0
      rw [h0]; exact dvd_mul_of_dvd_right hF_dvd1 _
    exact ⟨hF_deg, hF_sq, Φ, by omega, critIn_mono_zpe himg_sub hcritΦ, dvd_mul_of_dvd_left hF_dvd_Φ _⟩
  · push Not at hother
    obtain ⟨hcritΦ, hdegΦ, hsubΦ⟩ := critIn_comp_affine_zpe (a := 1) (b := -s₁) one_ne_zero hcrit1
    set L : Polynomial ℚ := Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (-s₁)
    set Φ : Polynomial ℚ := L.comp Ψ₁
    have himg_sub : S₁.image (fun s ↦ (1 : ℚ) * s + -s₁) ⊆ {0, 1} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      rw [hother s hs]; simp
    have hF_dvd_Φ : F ∣ Φ := by
      have h0 := hsubΦ s₁
      have hval : (1 : ℚ) * s₁ + -s₁ = 0 := by ring
      rw [hval, Polynomial.C_0, sub_zero] at h0
      rw [h0]; exact dvd_mul_of_dvd_right hF_dvd1 _
    exact ⟨hF_deg, hF_sq, Φ, by omega, critIn_mono_zpe himg_sub hcritΦ, dvd_mul_of_dvd_left hF_dvd_Φ _⟩

/-- **Block 5 Headline (`TP-ABC3` Part 1)**: 0-`Poly` Belyi–Granville radical lower bound on
`Φ₅(q) + g = q^4 + q^3 + q^2 + q + 1 + g` for EVERY fixed integer `g ≥ 1` under
`EffectiveABCConjectureStmt K` alone. -/
theorem granville_rad_phi5_add_const_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (g : ℕ) (hg : 1 ≤ g) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q →
      (q : ℝ) ^ (3 - δ) < C * (radical (q ^ 4 + q ^ 3 + q ^ 2 + q + 1 + g) : ℝ) := by
  set gQ : ℚ := (g : ℚ)
  set F : Polynomial ℚ := Polynomial.X ^ 5 + Polynomial.C gQ * Polynomial.X - Polynomial.C (gQ + 1)
  obtain ⟨hF_deg, hF_sq, Φ, hdegΦ20, hcritΦ, hF_dvd_Φ⟩ := belyi_tower_phi5_add_const_zpe g hg
  set M : ℕ := Φ.natDegree
  obtain ⟨R₀, R₁, H, hR0_ne, hR1_ne, hH_ne, hΦ_R0, h1Φ_R1, hR01_eq, hH_deg⟩ :=
    poly_rad_deg_bound_of_critIn_zero_one_deg5_zpe (by omega : 5 ≤ Φ.natDegree) hcritΦ hF_deg hF_sq hF_dvd_Φ
  rcases hΦ_R0 with ⟨Q₀, hQ₀⟩
  rcases h1Φ_R1 with ⟨Q₁, hQ₁⟩
  obtain ⟨D_Φ, A, hDΦ_pos, hA_map⟩ := poly_clear_denoms_zpe Φ
  set B : Polynomial ℤ := Polynomial.C (D_Φ : ℤ) - A
  obtain ⟨D_R0, R₀Z, hDR0_pos, hR0_map⟩ := poly_clear_denoms_zpe R₀
  obtain ⟨D_R1, R₁Z, hDR1_pos, hR1_map⟩ := poly_clear_denoms_zpe R₁
  obtain ⟨D_H, HZ, hDH_pos, hH_map⟩ := poly_clear_denoms_zpe H
  obtain ⟨D_Q0, Q₀Z, hDQ0_pos, hQ0_map⟩ := poly_clear_denoms_zpe Q₀
  obtain ⟨D_Q1, Q₁Z, hDQ1_pos, hQ1_map⟩ := poly_clear_denoms_zpe Q₁
  set FZ : Polynomial ℤ :=
    Polynomial.X ^ 5 + Polynomial.C (g : ℤ) * Polynomial.X - Polynomial.C ((g + 1 : ℕ) : ℤ)
  have hFZ_map : FZ.map (Int.castRingHom ℚ) = F := by
    dsimp only [FZ, F, gQ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    push_cast; rfl
  have hB_map : B.map (Int.castRingHom ℚ) = Polynomial.C (D_Φ : ℚ) * (1 - Φ) := by
    dsimp only [B]
    rw [Polynomial.map_sub, Polynomial.map_C, hA_map]
    simp only [Int.coe_castRingHom, Int.cast_natCast]; ring
  have hmap_inj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hid_R01 : Polynomial.C (D_H : ℤ) * R₀Z * R₁Z =
      Polynomial.C ((D_R0 * D_R1 : ℕ) : ℤ) * FZ * HZ := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      hR0_map, hR1_map, hFZ_map, hH_map]
    rw [Nat.cast_mul, map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
    calc Polynomial.C (D_H : ℚ) * (Polynomial.C (D_R0 : ℚ) * R₀) * (Polynomial.C (D_R1 : ℚ) * R₁)
        = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * Polynomial.C (D_H : ℚ) * (R₀ * R₁) := by ring
      _ = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * Polynomial.C (D_H : ℚ) * (F * H) := by
          rw [hR01_eq]
      _ = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * F * (Polynomial.C (D_H : ℚ) * H) := by ring
  have hid_A : Polynomial.C ((D_R0 ^ (M + 1) : ℕ) : ℤ) * A * Q₀Z =
      Polynomial.C ((D_Φ * D_Q0 : ℕ) : ℤ) * R₀Z ^ (M + 1) := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hA_map, hQ0_map, hR0_map]
    rw [Nat.cast_pow, Nat.cast_mul, map_pow (Polynomial.C : ℚ →+* Polynomial ℚ),
      map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_pow]
    calc Polynomial.C (D_R0 : ℚ) ^ (M + 1) * (Polynomial.C (D_Φ : ℚ) * Φ) * (Polynomial.C (D_Q0 : ℚ) * Q₀)
        = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * Polynomial.C (D_R0 : ℚ) ^ (M + 1) * (Φ * Q₀) := by ring
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * Polynomial.C (D_R0 : ℚ) ^ (M + 1) * R₀ ^ (M + 1) := by
          rw [← hQ₀]
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * (Polynomial.C (D_R0 : ℚ) ^ (M + 1) * R₀ ^ (M + 1)) := by ring
  have hid_B : Polynomial.C ((D_R1 ^ (M + 1) : ℕ) : ℤ) * B * Q₁Z =
      Polynomial.C ((D_Φ * D_Q1 : ℕ) : ℤ) * R₁Z ^ (M + 1) := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hB_map, hQ1_map, hR1_map]
    rw [Nat.cast_pow, Nat.cast_mul, map_pow (Polynomial.C : ℚ →+* Polynomial ℚ),
      map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_pow]
    calc Polynomial.C (D_R1 : ℚ) ^ (M + 1) * (Polynomial.C (D_Φ : ℚ) * (1 - Φ)) * (Polynomial.C (D_Q1 : ℚ) * Q₁)
        = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * Polynomial.C (D_R1 : ℚ) ^ (M + 1) * ((1 - Φ) * Q₁) := by ring
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1) := by
          rw [← hQ₁]
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * (Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1)) := by ring
  have hA_deg : A.natDegree = M := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective A,
      hA_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDΦ_pos.ne')]
  have hHZ_ne : HZ ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (D_H : ℚ) * H = 0 := by rw [← hH_map, h0, Polynomial.map_zero]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDH_pos.ne')) hH_ne h1
  have hHZ_deg : HZ.natDegree ≤ M - 4 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective HZ,
      hH_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDH_pos.ne')]
    exact hH_deg
  obtain ⟨CH, hCH1, hCH⟩ := poly_int_eval_upper_bound_zpe HZ
  obtain ⟨Q_A, _, hQA⟩ := poly_int_eval_lower_bound_zpe A (by omega : 1 ≤ A.natDegree) (2 * D_Φ)
  obtain ⟨Q_H, _, hQH⟩ := poly_int_eval_ne_zero_large_zpe HZ hHZ_ne
  set Q_max : ℕ := max Q_A Q_H
  set K_const : ℕ := D_Φ * D_Q0 * D_Q1 * D_R0 * D_R1
  have hKconst_pos : 0 < K_const :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDΦ_pos hDQ0_pos) hDQ1_pos) hDR0_pos) hDR1_pos
  set ε : ℝ := δ / (M : ℝ)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := div_pos hδ hM_rpos
  have hKε_pos : 0 < K ε := (hABC ε hε_pos).1
  set C₁ : ℝ := ((K_const * CH : ℕ) : ℝ)
  have hC1_pos : 0 < C₁ := Nat.cast_pos.mpr (Nat.mul_pos hKconst_pos hCH1)
  set C₂ : ℝ := (2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) ^ ((1 : ℝ) / (1 + ε))
  have hC2_pos : 0 < C₂ := by positivity
  set C : ℝ := max C₂ ((Q_max : ℝ) ^ 3 + 1)
  refine ⟨C, lt_of_lt_of_le hC2_pos (le_max_left _ _), fun q hq3 ↦ ?_⟩
  set Pq : ℕ := q ^ 4 + q ^ 3 + q ^ 2 + q + 1 + g
  set Fq : ℕ := (q - 1) * Pq
  have hPq_pos : 0 < Pq := by positivity
  have hFq_pos : 0 < Fq := Nat.mul_pos (by omega) hPq_pos
  have hrad_Pq_pos : 0 < radical Pq := (radical_dvd_self hPq_pos.ne').2
  have hrad_Fq_pos : 0 < radical Fq := (radical_dvd_self hFq_pos.ne').2
  by_cases hq_large : Q_max ≤ q
  · have hq_QA : Q_A ≤ q := le_trans (le_max_left _ _) hq_large
    have hq_QH : Q_H ≤ q := le_trans (le_max_right _ _) hq_large
    set aZ : ℤ := A.eval (q : ℤ)
    set bZ : ℤ := B.eval (q : ℤ)
    have habZ : aZ + bZ = (D_Φ : ℤ) := by
      dsimp only [aZ, bZ, B]; rw [Polynomial.eval_sub, Polynomial.eval_C]; ring
    have ha_bounds := hQA q hq_QA
    rw [hA_deg] at ha_bounds
    have hHZ_q_ne : HZ.eval (q : ℤ) ≠ 0 := hQH q hq_QH
    set aN : ℕ := aZ.natAbs
    set bN : ℕ := bZ.natAbs
    set gcd_ab : ℕ := Nat.gcd aN bN
    have haN_gt_D : D_Φ < aN := by omega
    have hbN_pos : 0 < bN := by
      by_contra h0
      have hb0 : bZ = 0 := Int.natAbs_eq_zero.mp (by omega)
      rw [hb0, add_zero] at habZ
      have : aN = D_Φ := by dsimp only [aN]; rw [habZ]; exact Int.natAbs_natCast D_Φ
      omega
    have hgcd_pos : 0 < gcd_ab := Nat.gcd_pos_of_pos_left bN (by omega)
    have hgcd_dvd_D : gcd_ab ∣ D_Φ := by
      have hga : (gcd_ab : ℤ) ∣ aZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left aN bN)
      have hgb : (gcd_ab : ℤ) ∣ bZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right aN bN)
      exact Int.natCast_dvd_natCast.mp (by rw [← habZ]; exact dvd_add hga hgb)
    have hgcd_le_D : gcd_ab ≤ D_Φ := Nat.le_of_dvd hDΦ_pos hgcd_dvd_D
    have hrad_bound : radical (aN * bN * D_Φ) ≤ K_const * CH * radical Fq * q ^ (M - 4) := by
      have hHZ_pos : 0 < (HZ.eval (q : ℤ)).natAbs := Int.natAbs_pos.mpr hHZ_q_ne
      have hR_target_pos : 0 < K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs :=
        Nat.mul_pos (Nat.mul_pos hKconst_pos hrad_Fq_pos) hHZ_pos
      have hrad_step : radical (aN * bN * D_Φ) ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := by
        refine radical_le_of_prime_dvd_zpe hR_target_pos fun r hr hpd ↦ ?_
        have hFZ_eval : (FZ.eval (q : ℤ)).natAbs = Fq := by
          have heq : FZ.eval (q : ℤ) = (Fq : ℤ) := by
            dsimp only [FZ, Fq, Pq]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
            push_cast [hq1]; ring
          rw [heq]; exact Int.natAbs_natCast Fq
        have hR01_eval := congrArg (Polynomial.eval (q : ℤ)) hid_R01
        simp only [Polynomial.eval_mul, Polynomial.eval_C] at hR01_eval
        have hA_eval := congrArg (Polynomial.eval (q : ℤ)) hid_A
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hA_eval
        have hB_eval := congrArg (Polynomial.eval (q : ℤ)) hid_B
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hB_eval
        have hr_of_R01 : r ∣ (R₀Z.eval (q : ℤ)).natAbs ∨ r ∣ (R₁Z.eval (q : ℤ)).natAbs →
            r ∣ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := by
          intro hR01_r
          have hr_lhs : (r : ℤ) ∣ (D_H : ℤ) * R₀Z.eval (q : ℤ) * R₁Z.eval (q : ℤ) := by
            rcases hR01_r with h0 | h1
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h0) _) _
            · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h1) _
          rw [hR01_eval] at hr_lhs
          have hr_rhs : r ∣ D_R0 * D_R1 * Fq * (HZ.eval (q : ℤ)).natAbs := by
            have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
            rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
              hFZ_eval] at h1
            exact h1
          rcases hr.dvd_mul.mp hr_rhs with h1 | hH_r
          · rcases hr.dvd_mul.mp h1 with hDR | hFq_r
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDR ⟨D_Φ * D_Q0 * D_Q1, by dsimp only [K_const]; ring⟩) _) _
            · have hr_rad : r ∣ radical Fq := by
                unfold radical
                exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hFq_r, hFq_pos.ne'⟩)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
          · exact dvd_mul_of_dvd_right hH_r _
        rcases hr.dvd_mul.mp hpd with hab | hD
        · rcases hr.dvd_mul.mp hab with ha_r | hb_r
          · have hr_lhs : (r : ℤ) ∣ ((D_R0 ^ (M + 1) : ℕ) : ℤ) * aZ * Q₀Z.eval (q : ℤ) :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr ha_r) _) _
            rw [hA_eval] at hr_lhs
            have hr_rhs : r ∣ D_Φ * D_Q0 * (R₀Z.eval (q : ℤ)).natAbs ^ (M + 1) := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
              rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
              exact h1
            rcases hr.dvd_mul.mp hr_rhs with hDQ | hR0p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDQ ⟨D_Q1 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
            · exact hr_of_R01 (Or.inl (hr.dvd_of_dvd_pow hR0p))
          · have hr_lhs : (r : ℤ) ∣ ((D_R1 ^ (M + 1) : ℕ) : ℤ) * bZ * Q₁Z.eval (q : ℤ) :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hb_r) _) _
            rw [hB_eval] at hr_lhs
            have hr_rhs : r ∣ D_Φ * D_Q1 * (R₁Z.eval (q : ℤ)).natAbs ^ (M + 1) := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
              rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
              exact h1
            rcases hr.dvd_mul.mp hr_rhs with hDQ | hR1p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDQ ⟨D_Q0 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
            · exact hr_of_R01 (Or.inr (hr.dvd_of_dvd_pow hR1p))
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hD ⟨D_Q0 * D_Q1 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
      have hHZ_ub : (HZ.eval (q : ℤ)).natAbs ≤ CH * q ^ (M - 4) :=
        le_trans (hCH q (by omega)) (Nat.mul_le_mul_left CH (Nat.pow_le_pow_right (by omega) hHZ_deg))
      calc radical (aN * bN * D_Φ)
          ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := hrad_step
        _ ≤ K_const * radical Fq * (CH * q ^ (M - 4)) := Nat.mul_le_mul_left _ hHZ_ub
        _ = K_const * CH * radical Fq * q ^ (M - 4) := by ring
    have habc_ineq : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) <
        K ε * (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 4)) ^ (1 + ε) := by
      have hrad_sub : ∀ x y z : ℕ, x * y * z ∣ aN * bN * D_Φ →
          radical (x * y * z) ≤ K_const * CH * radical Fq * q ^ (M - 4) := fun x y z hd ↦
        le_trans (radical_le_of_prime_dvd_zpe
          (radical_dvd_self (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) hDΦ_pos.ne')).2
          fun r hr hpr ↦ by
            unfold radical
            exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
              ⟨hr, dvd_trans hpr hd, Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) hDΦ_pos.ne'⟩))
          hrad_bound
      have hrad_cast : ∀ R : ℕ, R ≤ K_const * CH * radical Fq * q ^ (M - 4) →
          (R : ℝ) ^ (1 + ε) ≤ (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 4)) ^ (1 + ε) := fun R hR ↦ by
        refine Real.rpow_le_rpow (Nat.cast_nonneg R) ?_ (by positivity)
        have hR' : (R : ℝ) ≤ ((K_const * CH * radical Fq * q ^ (M - 4) : ℕ) : ℝ) := by exact_mod_cast hR
        simpa only [C₁, Nat.cast_mul, Nat.cast_pow] using hR'
      have haN_div_ge : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) ≤ ((aN / gcd_ab : ℕ) : ℝ) := by
        have hmul : aN / gcd_ab * gcd_ab = aN := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
        have h1 : q ^ M ≤ 2 * (aN / gcd_ab * D_Φ) := by
          calc q ^ M ≤ 2 * aN := ha_bounds.1
            _ = 2 * (aN / gcd_ab * gcd_ab) := by rw [hmul]
            _ ≤ 2 * (aN / gcd_ab * D_Φ) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hgcd_le_D)
        have h2 : (q : ℝ) ^ M ≤ ((aN / gcd_ab : ℕ) : ℝ) * (2 * (D_Φ : ℝ)) := by
          have h1r : ((q ^ M : ℕ) : ℝ) ≤ ((2 * (aN / gcd_ab * D_Φ) : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h1r; linarith
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))).mpr h2
      rcases le_or_gt 0 aZ with ha_nn | ha_neg
      · have haN_eq : (aN : ℤ) = aZ := Int.natAbs_of_nonneg ha_nn
        have hb_neg : bZ < 0 := by omega
        have hbN_eq : (bN : ℤ) = -bZ := by dsimp only [bN]; omega
        have hsum_nat : D_Φ + bN = aN := by omega
        have hsum_div : D_Φ / gcd_ab + bN / gcd_ab = aN / gcd_ab := by
          apply Nat.eq_of_mul_eq_mul_right hgcd_pos
          rw [add_mul, Nat.div_mul_cancel hgcd_dvd_D, Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN),
            Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)]
          exact hsum_nat
        have hgcd_Db : Nat.gcd D_Φ bN = gcd_ab := by
          dsimp only [gcd_ab]; rw [← hsum_nat, Nat.gcd_add_self_left]
        have hcop_div : Nat.Coprime (D_Φ / gcd_ab) (bN / gcd_ab) := by
          rw [← hgcd_Db]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_Db]; exact hgcd_pos)
        have habc_r := (hABC ε hε_pos).2 (D_Φ / gcd_ab) (bN / gcd_ab) (aN / gcd_ab)
          (Nat.div_pos hgcd_le_D hgcd_pos)
          (Nat.div_pos (Nat.le_of_dvd hbN_pos (Nat.gcd_dvd_right aN bN)) hgcd_pos)
          hsum_div hcop_div
        have hdvd_prod : (D_Φ / gcd_ab) * (bN / gcd_ab) * (aN / gcd_ab) ∣ aN * bN * D_Φ := by
          refine ⟨gcd_ab ^ 3, ?_⟩
          have h1 := Nat.div_mul_cancel hgcd_dvd_D
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
          calc aN * bN * D_Φ = (aN / gcd_ab * gcd_ab) * (bN / gcd_ab * gcd_ab) * (D_Φ / gcd_ab * gcd_ab) := by
                rw [h1, h2, h3]
            _ = (D_Φ / gcd_ab) * (bN / gcd_ab) * (aN / gcd_ab) * gcd_ab ^ 3 := by ring
        exact lt_of_le_of_lt haN_div_ge
          (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
      · have haN_eq : (aN : ℤ) = -aZ := by dsimp only [aN]; omega
        have hb_pos : 0 < bZ := by omega
        have hbN_eq : (bN : ℤ) = bZ := Int.natAbs_of_nonneg hb_pos.le
        have hsum_nat : aN + D_Φ = bN := by omega
        have hsum_div : aN / gcd_ab + D_Φ / gcd_ab = bN / gcd_ab := by
          apply Nat.eq_of_mul_eq_mul_right hgcd_pos
          rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN), Nat.div_mul_cancel hgcd_dvd_D,
            Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)]
          exact hsum_nat
        have hgcd_aD : Nat.gcd aN D_Φ = gcd_ab := by
          dsimp only [gcd_ab]; rw [← hsum_nat, Nat.gcd_self_add_right]
        have hcop_div : Nat.Coprime (aN / gcd_ab) (D_Φ / gcd_ab) := by
          rw [← hgcd_aD]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_aD]; exact hgcd_pos)
        have habc_r := (hABC ε hε_pos).2 (aN / gcd_ab) (D_Φ / gcd_ab) (bN / gcd_ab)
          (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left aN bN)) hgcd_pos)
          (Nat.div_pos hgcd_le_D hgcd_pos) hsum_div hcop_div
        have hdvd_prod : (aN / gcd_ab) * (D_Φ / gcd_ab) * (bN / gcd_ab) ∣ aN * bN * D_Φ := by
          refine ⟨gcd_ab ^ 3, ?_⟩
          have h1 := Nat.div_mul_cancel hgcd_dvd_D
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
          calc aN * bN * D_Φ = (aN / gcd_ab * gcd_ab) * (bN / gcd_ab * gcd_ab) * (D_Φ / gcd_ab * gcd_ab) := by
                rw [h1, h2, h3]
            _ = (aN / gcd_ab) * (D_Φ / gcd_ab) * (bN / gcd_ab) * gcd_ab ^ 3 := by ring
        have haN_le_bN : ((aN / gcd_ab : ℕ) : ℝ) ≤ ((bN / gcd_ab : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_le_div_right (by omega : aN ≤ bN)
        exact lt_of_le_of_lt (le_trans haN_div_ge haN_le_bN)
          (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hstep1 : (q : ℝ) ^ ((4 : ℝ) - ((M - 4 : ℕ) : ℝ) * ε) <
        (2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε) := by
      have hmul := mul_lt_mul_of_pos_right habc_ineq (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))
      rw [div_mul_cancel₀ _ (by positivity : (2 * (D_Φ : ℝ)) ≠ 0)] at hmul
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (q : ℝ) (M - 4), ← Real.rpow_mul hq_rpos.le] at hmul
      have hq_split : (q : ℝ) ^ M =
          (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε)) * (q : ℝ) ^ ((4 : ℝ) - ((M - 4 : ℕ) : ℝ) * ε) := by
        rw [← Real.rpow_add hq_rpos, ← Real.rpow_natCast (q : ℝ) M]
        congr 1
        have hM4 : ((M - 4 : ℕ) : ℝ) = (M : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega : 4 ≤ M)]; push_cast; rfl
        rw [hM4]; ring
      have hcancel : (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε)) *
          (q : ℝ) ^ ((4 : ℝ) - ((M - 4 : ℕ) : ℝ) * ε) <
          (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε)) *
            ((2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε)) := by
        calc (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε)) * (q : ℝ) ^ ((4 : ℝ) - ((M - 4 : ℕ) : ℝ) * ε)
            = (q : ℝ) ^ M := hq_split.symm
          _ < K ε * (C₁ ^ (1 + ε) * (radical Fq : ℝ) ^ (1 + ε) *
                (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε))) * (2 * (D_Φ : ℝ)) := hmul
          _ = (q : ℝ) ^ (((M - 4 : ℕ) : ℝ) * (1 + ε)) *
                ((2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε)) := by ring
      exact lt_of_mul_lt_mul_left hcancel (Real.rpow_nonneg hq_rpos.le _)
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hq_rpos.le _) hstep1
      (by positivity : (0 : ℝ) < 1 / (1 + ε))
    rw [← Real.rpow_mul hq_rpos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by linarith : (1 + ε) ≠ 0),
      Real.rpow_one] at hroot
    have hexp_ge : 4 - δ ≤ ((4 : ℝ) - ((M - 4 : ℕ) : ℝ) * ε) * (1 / (1 + ε)) := by
      have hM4 : ((M - 4 : ℕ) : ℝ) = (M : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ M)]; push_cast; rfl
      rw [hM4, mul_one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
      have hMε : (M : ℝ) * ε = δ := mul_div_cancel₀ δ hM_rpos.ne'
      have hδε : 0 < δ * ε := mul_pos hδ hε_pos
      nlinarith
    have hFq_4 : (q : ℝ) ^ (4 - δ) < C₂ * (radical Fq : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_ge) hroot
    have hrad_Fq_le : (radical Fq : ℝ) ≤ (q : ℝ) * (radical Pq : ℝ) := by
      have hnat : radical Fq ≤ q * radical Pq := by
        calc radical Fq ≤ radical (q - 1) * radical Pq := radical_mul_le (by omega) hPq_pos.ne'
          _ ≤ (q - 1) * radical Pq :=
              Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1)
          _ ≤ q * radical Pq := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hnat
    have hq_split3 : (q : ℝ) ^ (4 - δ) = (q : ℝ) * (q : ℝ) ^ (3 - δ) := by
      have h1 : (q : ℝ) ^ (1 + (3 - δ)) = (q : ℝ) * (q : ℝ) ^ (3 - δ) := by
        rw [Real.rpow_add hq_rpos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    have hmul_q : (q : ℝ) * (q : ℝ) ^ (3 - δ) < (q : ℝ) * (C * (radical Pq : ℝ)) := by
      calc (q : ℝ) * (q : ℝ) ^ (3 - δ) = (q : ℝ) ^ (4 - δ) := hq_split3.symm
        _ < C₂ * (radical Fq : ℝ) := hFq_4
        _ ≤ C₂ * ((q : ℝ) * (radical Pq : ℝ)) := mul_le_mul_of_nonneg_left hrad_Fq_le hC2_pos.le
        _ ≤ C * ((q : ℝ) * (radical Pq : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = (q : ℝ) * (C * (radical Pq : ℝ)) := by ring
    exact lt_of_mul_lt_mul_left hmul_q hq_rpos.le
  · have hq_lt : q < Q_max := by omega
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hrad_ge1 : (1 : ℝ) ≤ (radical Pq : ℝ) := by exact_mod_cast hrad_Pq_pos
    calc (q : ℝ) ^ (3 - δ) < (q : ℝ) ^ (3 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (by linarith)
      _ = (q : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (q : ℝ) 3
      _ ≤ (Q_max : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast hq_lt.le) 3
      _ < (Q_max : ℝ) ^ 3 + 1 := by linarith
      _ ≤ C := le_max_right _ _
      _ ≤ C * (radical Pq : ℝ) := le_mul_of_one_le_right (lt_of_lt_of_le hC2_pos (le_max_left _ _)).le hrad_ge1

/-- Uniform `EffectiveABC` `303/1003 < 4/13` bound for ALL `e₀ ≥ 3` (`ε = 1/100`). -/
private theorem abc_e_ge_three_four_thirteenths_zpe
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ →
      (P.p : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13) := by
  set ε : ℝ := 1 / 100
  have hε : 0 < ε := by norm_num
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set B : ℝ := 3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K ε
  set C : ℝ := max 1 B
  refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd he3 ↦ ?_⟩
  set e := P.m.factorization q₀
  set k := σ 1 (q₀ ^ (2 * e)) / P.p
  set m' := P.m / q₀ ^ e
  obtain ⟨hq₀_pr, _, hq₀3, _, hm_eq, hm'_pos, _, hσq_eq, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hmaster := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  set eR : ℝ := (e : ℝ)
  have heR_ge3 : (3 : ℝ) ≤ eR := by dsimp only [eR, e]; exact_mod_cast he3
  have heR_pos : (0 : ℝ) < eR := by linarith
  -- Pure-`ℕ` inequalities `q₀ ^ (2 * e) < k * P.p` and `2 * k * P.p ^ 2 * m' ^ 2 < 3 * n`.
  have hq2e_lt : q₀ ^ (2 * e) < k * P.p := by
    rw [← hσq_eq]
    exact prime_pow_lt_sigma_zpe hq₀_pr (by omega)
  have h2kp_lt : 2 * k * P.p < 3 * q₀ ^ (2 * e) := by
    rw [mul_assoc, ← hσq_eq]
    have hmul : (q₀ - 1) * σ 1 (q₀ ^ (2 * e)) = q₀ ^ (2 * e + 1) - 1 := by
      have h := sigma_one_prime_pow_geom_eq hq₀_pr (2 * e)
      omega
    have hmul2 : (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * e))) < (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by
      calc (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * e))) = 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * e))) := by ring
        _ = 2 * (q₀ ^ (2 * e + 1) - 1) := by rw [hmul]
        _ < 2 * q₀ ^ (2 * e + 1) := by
            have : 1 ≤ q₀ ^ (2 * e + 1) := Nat.one_le_pow _ _ hq₀_pr.pos; omega
        _ = (2 * q₀) * q₀ ^ (2 * e) := by rw [pow_succ]; ring
        _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hn_eq : n = P.p * q₀ ^ (2 * e) * m' ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = _
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2]; ring
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n := by
    calc 2 * k * P.p ^ 2 * m' ^ 2 = (2 * k * P.p) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ (2 * e)) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2kp_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p * q₀ ^ (2 * e) * m' ^ 2) := by ring
      _ = 3 * n := by conv_rhs => rw [hn_eq]
  have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hm'_pos (radical_dvd_self hm'_pos.ne').1
  have hm'2_lt : (k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) := by
    have hc : ((2 * k * P.p ^ 2 * m' ^ 2 : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2kp2m'2
    push_cast at hc; linarith
  have hkp2_pos : 0 < (k : ℝ) * (P.p : ℝ) ^ 2 := by positivity
  have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
      ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
    have h1 : (radical m' : ℝ) ^ (1 + ε) ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
      have heq : ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) = (m' : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast (m' : ℝ) 2, ← Real.rpow_mul hm'_pos_r.le]; congr 1; push_cast; ring
      rw [heq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
    calc (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
        ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
      _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
          rw [← Real.mul_rpow (sq_nonneg _) hkp2_pos.le]; congr 1; ring
      _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
          Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
  have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
      (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by
    have hq2e_r : (q₀ : ℝ) ^ (2 * eR) < (k : ℝ) * (P.p : ℝ) := by
      have hc : ((q₀ ^ (2 * e) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq2e_lt
      simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq2e_r (by positivity : 0 < (2 + 3 * ε) / (2 * eR))
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at h
    have hexp : 2 * eR * ((2 + 3 * ε) / (2 * eR)) = 2 + 3 * ε := by field_simp [heR_pos.ne']
    rwa [hexp] at h
  have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
      (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
    rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le]
    have h2 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
      have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    rw [h2]
    calc (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε))
        = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) := by ring
      _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by rw [hp_add]
  have hk_exp_le : ε + (2 + 3 * ε) / (2 * eR) ≤ (1 + ε) / 2 := by
    rw [← sub_nonneg]
    have hrew : (1 + ε) / 2 - (ε + (2 + 3 * ε) / (2 * eR)) =
        (eR - 2 - ε * (eR + 3)) / (2 * eR) := by field_simp [heR_pos.ne']; ring
    rw [hrew]; apply div_nonneg _ (by linarith)
    dsimp only [ε]; linarith
  have hk_pow_le : (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp_le
  set D : ℝ := 2 - 1 / eR + ε * (1 - 3 / (2 * eR))
  have hD_ge : (1003 / 600 : ℝ) ≤ D := by
    have h1 : 1 / eR ≤ 1 / 3 := by rw [div_le_div_iff₀ heR_pos (by norm_num)]; linarith
    have h2 : 3 / (2 * eR) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp only [D, ε]; linarith
  have hD_gt1 : (1 : ℝ) < D := by linarith
  have hD_pos : 0 < D := by linarith
  have hp_D_lt : (P.p : ℝ) ^ D < B * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hp_split : (P.p : ℝ) ^ (2 + ε) = (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [D]; field_simp [heR_pos.ne']; ring
    have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by positivity
    have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D <
        ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D
            = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := by rw [hlhs_eq, hp_split]; ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
        _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := mul_lt_mul_of_pos_left hrad_mul (by positivity)
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
              ((k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)))) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by gcongr
        _ = B * ((k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; dsimp only [B]; ring
        _ = B * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [← Real.rpow_add hk_pos]
        _ ≤ B * (k : ℝ) ^ ((1 + ε) / 2) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) *
              (B * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep hfac_pos.le
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_D_lt (one_div_pos.mpr hD_pos)
  rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
  have hB_le : B ^ (1 / D) ≤ C := by
    calc B ^ (1 / D) ≤ C ^ (1 / D) :=
          Real.rpow_le_rpow (by positivity) (le_max_right 1 B) (one_div_pos.mpr hD_pos).le
      _ ≤ C ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B) (by rw [div_le_one hD_pos]; exact hD_gt1.le)
      _ = C := Real.rpow_one C
  have hexp_le : (1 + ε) / 2 * (1 / D) ≤ (4 : ℝ) / 13 := by
    have hrew : (1 + ε) / 2 * (1 / D) = (1 + ε) / (2 * D) := by rw [div_mul_div_comm, mul_one]
    rw [hrew, div_le_div_iff₀ (by linarith) (by norm_num)]
    dsimp only [ε]; linarith
  exact le_trans hroot.le (mul_le_mul hB_le
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (Real.rpow_nonneg hn_pos.le _) (by positivity))

/-- Fixed-`g ≤ G₀` 0-`Poly` `EffectiveABC` bound on `e₀ = 2, f = 0`:
`(P.p : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 27)` (`8/27 = 0.2963 < 4/13 = 0.3077`). -/
private theorem e0_two_fixed_g_eight_twentysevenths_zpe
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
      P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 →
      ((P.p + 1) / 2).factorization q₀ = 0 →
      (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ≤ G₀ →
      (P.p : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 27) := by
  -- Build uniform Granville constant `C_G > 0` across all `1 ≤ g ≤ G₀` at `δ₀ = 1 / 4`.
  have hCG : ∃ C_G : ℝ, 1 ≤ C_G ∧ ∀ g : ℕ, 1 ≤ g → g ≤ G₀ → ∀ q : ℕ, 3 ≤ q →
      (q : ℝ) ^ ((11 : ℝ) / 4) < C_G * (radical (q ^ 4 + q ^ 3 + q ^ 2 + q + 1 + g) : ℝ) := by
    induction G₀ with
    | zero => omega
    | succ k ih =>
      obtain ⟨Ck, hCk_pos, hCk⟩ :=
        granville_rad_phi5_add_const_of_effective_abc K hABC (k + 1) (by omega) (1 / 4) (by norm_num)
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨max 1 Ck, le_max_left _ _, fun g hg1 hgle q hq3 ↦ ?_⟩
        have hg_eq : g = 1 := by omega
        subst hg_eq
        have h1 := hCk q hq3
        norm_num at h1
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (le_max_right 1 Ck) (Nat.cast_nonneg _))
      · obtain ⟨C_prev, hCp1, hCp⟩ := ih (by omega)
        refine ⟨max C_prev Ck, le_trans hCp1 (le_max_left _ _), fun g hg1 hgle q hq3 ↦ ?_⟩
        by_cases hgk : g ≤ k
        · exact lt_of_lt_of_le (hCp g hg1 hgk q hq3)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
        · have hg_eq : g = k + 1 := by omega
          subst hg_eq
          have h1 := hCk q hq3
          norm_num at h1
          exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  obtain ⟨C_G, hCG1, hCG_bd⟩ := hCG
  set A : ℝ := 2 * C_G ^ 2 * ((G₀ + 2 : ℕ) : ℝ)
  have hA_pos : 0 < A := by positivity
  set C : ℝ := (2 * A * (3 / 2 : ℝ) ^ ((11 : ℝ) / 8)) ^ ((8 : ℝ) / 27)
  refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd hf0 hg_le ↦ ?_⟩
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hσq4.symm ▸ hp_dvd
  set m' := P.m / q₀ ^ 2
  set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
  set t := σ 1 (m' ^ 2) / q₀ ^ 4
  obtain ⟨_, _, hq₀3, _, hm_eq_raw, hm'_pos_raw, _, hσq_raw, hk1_raw, _, hcop_qk_raw,
    h2h, _, hd_eq_raw, hm2_hd, h2n_raw⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h := hσq_raw; rw [hσq4] at h; exact h.symm
  have hg1 : 1 ≤ g := by simpa only [hσq4] using hk1_raw
  have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
  have hd_eq : P.index = g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hd_eq_raw
  have h2n_eq : 2 * n = P.p * (P.p + 1) * g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using h2n_raw
  set h := (P.p + 1) / 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hq_ndvd_h : ¬ (q₀ ∣ h) := fun hd ↦ by
    have hle : 1 ≤ h.factorization q₀ := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
    omega
  have hq4_dvd_σm' : q₀ ^ 4 ∣ σ 1 (m' ^ 2) := by
    have h1 : q₀ ^ 4 ∣ h * (g * σ 1 (m' ^ 2)) := by
      rw [← hd_eq, ← hm2_hd, hm_eq]; exact ⟨m' ^ 2, by ring⟩
    have hcop : Nat.Coprime (q₀ ^ 4) (h * g) :=
      ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
    exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
  have hσm'_eq : σ 1 (m' ^ 2) = t * q₀ ^ 4 := (Nat.div_mul_cancel hq4_dvd_σm').symm
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, zero_mul] at hσm'_eq
      have hpos : 0 < σ 1 (m' ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
      omega
    · exact hp
  set Ng : ℕ := q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 + g
  have hNg_pos : 0 < Ng := by positivity
  have h2m'2_Ng : 2 * m' ^ 2 = t * Ng := by
    have hmul : q₀ ^ 4 * (2 * m' ^ 2) = q₀ ^ 4 * (t * Ng) := by
      calc q₀ ^ 4 * (2 * m' ^ 2) = 2 * P.m ^ 2 := by rw [hm_eq]; ring
        _ = (2 * h) * (g * σ 1 (m' ^ 2)) := by rw [hm2_hd, hd_eq]; ring
        _ = (P.p + 1) * (g * (t * q₀ ^ 4)) := by rw [h2h, hσm'_eq]
        _ = q₀ ^ 4 * (t * (g * P.p + g)) := by ring
        _ = q₀ ^ 4 * (t * Ng) := by rw [hgp]
    exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos 4) hmul
  -- Squarefree odd-exponent core `S₀ ∣ 2 * t` gives `(radical Ng) ^ 2 ≤ 2 * t * Ng`.
  set S₀ : ℕ := ∏ r ∈ Ng.primeFactors.filter (fun r ↦ Odd (Ng.factorization r)), r
  have hS₀_dvd_2t : S₀ ∣ 2 * t := by
    refine Finset.prod_primes_dvd (2 * t)
      (fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).prime)
      (fun r hr ↦ ?_)
    have hr_mem : r ∈ Ng.primeFactors := (Finset.mem_filter.mp hr).1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_odd : Odd (Ng.factorization r) := (Finset.mem_filter.mp hr).2
    by_cases hr2 : r = 2
    · subst hr2; exact dvd_mul_right 2 t
    · have hfac_eq : (2 * m' ^ 2).factorization r = t.factorization r + Ng.factorization r := by
        rw [h2m'2_Ng, Nat.factorization_mul (by omega : t ≠ 0) hNg_pos.ne', add_apply]
      have hlhs_even : Even ((2 * m' ^ 2).factorization r) := by
        have h2fac : (2 : ℕ).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp hd)
        rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hm'_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul, h2fac, zero_add]
        exact ⟨m'.factorization r, by ring⟩
      have ht_fac_pos : 1 ≤ t.factorization r := by
        rcases hlhs_even with ⟨a, ha⟩
        rcases hr_odd with ⟨b, hb⟩
        omega
      exact dvd_mul_of_dvd_right ((hr_pr.dvd_iff_one_le_factorization (by omega : t ≠ 0)).mpr ht_fac_pos) 2
  have hS₀_le_2t : S₀ ≤ 2 * t := Nat.le_of_dvd (by omega) hS₀_dvd_2t
  have hrad_sq_le : (radical Ng) ^ 2 ≤ 2 * t * Ng := by
    have hprod_le : (radical Ng) ^ 2 ≤ S₀ * Ng := by
      have hself : ∏ r ∈ Ng.primeFactors, r ^ Ng.factorization r = Ng := by
        rw [← Nat.support_factorization Ng]
        exact Nat.prod_factorization_pow_eq_self hNg_pos.ne'
      have hS₀_eq : S₀ = ∏ r ∈ Ng.primeFactors, (if Odd (Ng.factorization r) then r else 1) := by
        dsimp only [S₀]; rw [Finset.prod_filter]
      calc (radical Ng) ^ 2 = ∏ r ∈ Ng.primeFactors, r ^ 2 := by
            unfold radical; rw [← Finset.prod_pow]
        _ ≤ ∏ r ∈ Ng.primeFactors, ((if Odd (Ng.factorization r) then r else 1) * r ^ Ng.factorization r) := by
            refine Finset.prod_le_prod fun r hr ↦ ?_
            have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
            have hge1 : 1 ≤ Ng.factorization r :=
              (hr_pr.dvd_iff_one_le_factorization hNg_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
            split_ifs with hodd_r
            · rw [sq]; exact Nat.mul_le_mul_left r (Nat.le_self_pow (by omega) r)
            · rw [one_mul]
              have hge2 : 2 ≤ Ng.factorization r := by
                have hev : Even (Ng.factorization r) := Nat.not_odd_iff_even.mp hodd_r
                rcases hev with ⟨k, hk⟩; omega
              exact Nat.pow_le_pow_right hr_pr.pos hge2
        _ = (∏ r ∈ Ng.primeFactors, (if Odd (Ng.factorization r) then r else 1)) *
              (∏ r ∈ Ng.primeFactors, r ^ Ng.factorization r) := Finset.prod_mul_distrib
        _ = S₀ * Ng := by rw [← hS₀_eq, hself]
    exact le_trans hprod_le (Nat.mul_le_mul_right Ng hS₀_le_2t)
  -- Plug into Granville `q₀ ^ (11/4) < C_G * rad Ng`, giving `q₀ ^ (3/2) < A * t`.
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hgran := hCG_bd g hg1 hg_le q₀ hq₀3
  have hNg_le : Ng ≤ (G₀ + 2) * q₀ ^ 4 := by
    have hq_tail : q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≤ q₀ ^ 4 := by
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
      have hid : (3 + y) ^ 4 = (3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1 +
          (y ^ 4 + 11 * y ^ 3 + 44 * y ^ 2 + 74 * y + 41) := by ring
      omega
    have hg_le_q4 : g ≤ G₀ * q₀ ^ 4 := le_trans hg_le (Nat.le_mul_of_pos_right G₀ (pow_pos hq₀_pr.pos 4))
    have h1 : Ng ≤ 2 * q₀ ^ 4 + G₀ * q₀ ^ 4 := by dsimp only [Ng]; omega
    calc Ng ≤ 2 * q₀ ^ 4 + G₀ * q₀ ^ 4 := h1
      _ = (G₀ + 2) * q₀ ^ 4 := by ring
  have hq32_lt : (q₀ : ℝ) ^ ((3 : ℝ) / 2) < A * (t : ℝ) := by
    have hsq := pow_lt_pow_left₀ hgran (Real.rpow_nonneg hq₀_pos.le _) (by decide : 2 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ ((11 : ℝ) / 4)) 2,
      ← Real.rpow_mul hq₀_pos.le] at hsq
    have hrad2_r : ((radical Ng : ℝ)) ^ 2 ≤ 2 * (t : ℝ) * (((G₀ + 2 : ℕ) : ℝ) * (q₀ : ℝ) ^ 4) := by
      have hnat : (radical Ng) ^ 2 ≤ 2 * t * ((G₀ + 2) * q₀ ^ 4) :=
        le_trans hrad_sq_le (Nat.mul_le_mul_left (2 * t) hNg_le)
      have hc : (((radical Ng) ^ 2 : ℕ) : ℝ) ≤ ((2 * t * ((G₀ + 2) * q₀ ^ 4) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hc
    have hq_split : (q₀ : ℝ) ^ ((11 : ℝ) / 4 * (2 : ℕ)) = (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_pos]
      congr 1; push_cast; ring
    have hmul : (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) < (q₀ : ℝ) ^ 4 * (A * (t : ℝ)) := by
      calc (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) = (q₀ : ℝ) ^ ((11 : ℝ) / 4 * (2 : ℕ)) := hq_split.symm
        _ < C_G ^ 2 * (radical Ng : ℝ) ^ 2 := hsq
        _ ≤ C_G ^ 2 * (2 * (t : ℝ) * (((G₀ + 2 : ℕ) : ℝ) * (q₀ : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left hrad2_r (by positivity)
        _ = (q₀ : ℝ) ^ 4 * (A * (t : ℝ)) := by dsimp only [A]; ring
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  -- Combine `q₀ ^ (3/2) < A * t`, `t * P.p ^ 2 * q₀ ^ 4 < 2 * n`, and `2 * P.p < 3 * q₀ ^ 4`.
  have h2n_core : t * P.p ^ 2 * q₀ ^ 4 < 2 * n := by
    have h1 : t * g * P.p ^ 2 * q₀ ^ 4 < 2 * n := by
      rw [h2n_eq, hσm'_eq]
      calc t * g * P.p ^ 2 * q₀ ^ 4 = (P.p * g * t * q₀ ^ 4) * P.p := by ring
        _ < (P.p * g * t * q₀ ^ 4) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p)
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hg1) ht1) (pow_pos hq₀_pr.pos 4))
        _ = P.p * (P.p + 1) * g * (t * q₀ ^ 4) := by ring
    exact lt_of_le_of_lt (by
      calc t * P.p ^ 2 * q₀ ^ 4 = t * 1 * P.p ^ 2 * q₀ ^ 4 := by ring
        _ ≤ t * g * P.p ^ 2 * q₀ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t hg1))) h1
  have h2p_lt_3q4 : 2 * P.p < 3 * q₀ ^ 4 := by
    have h2gp_lt : 2 * g * P.p < 3 * q₀ ^ 4 := by
      rw [mul_assoc, hgp]
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
      have hid : (3 + y) ^ 4 = 2 * ((3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1) +
          (y ^ 4 + 10 * y ^ 3 + 34 * y ^ 2 + 40 * y + 1) := by ring
      omega
    exact lt_of_le_of_lt (by
      calc 2 * P.p = 2 * 1 * P.p := by ring
        _ ≤ 2 * g * P.p := Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 hg1)) h2gp_lt
  have hp118_lt : (P.p : ℝ) ^ ((11 : ℝ) / 8) < (3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * (q₀ : ℝ) ^ ((11 : ℝ) / 2) := by
    have hp_r : (P.p : ℝ) < (3 / 2 : ℝ) * (q₀ : ℝ) ^ 4 := by
      have hc : ((2 * P.p : ℕ) : ℝ) < ((3 * q₀ ^ 4 : ℕ) : ℝ) := Nat.cast_lt.mpr h2p_lt_3q4
      push_cast at hc; linarith
    have h := Real.rpow_lt_rpow hp_pos.le hp_r (by norm_num : (0 : ℝ) < 11 / 8)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (q₀ : ℝ) 4,
      ← Real.rpow_mul hq₀_pos.le] at h
    have hexp : ((4 : ℕ) : ℝ) * ((11 : ℝ) / 8) = (11 : ℝ) / 2 := by push_cast; ring
    rwa [hexp] at h
  have hp278_lt : (P.p : ℝ) ^ ((27 : ℝ) / 8) < (2 * A * (3 / 2 : ℝ) ^ ((11 : ℝ) / 8)) * (n : ℝ) := by
    have h2n_r : (t : ℝ) * (P.p : ℝ) ^ 2 * (q₀ : ℝ) ^ 4 < 2 * (n : ℝ) := by
      have hc : ((t * P.p ^ 2 * q₀ ^ 4 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2n_core
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hp_split : (P.p : ℝ) ^ ((27 : ℝ) / 8) = (P.p : ℝ) ^ 2 * (P.p : ℝ) ^ ((11 : ℝ) / 8) := by
      rw [← Real.rpow_natCast (P.p : ℝ) 2, ← Real.rpow_add hp_pos]; congr 1; push_cast; ring
    have hq_split : (q₀ : ℝ) ^ ((11 : ℝ) / 2) = (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_pos]; congr 1; push_cast; ring
    calc (P.p : ℝ) ^ ((27 : ℝ) / 8) = (P.p : ℝ) ^ 2 * (P.p : ℝ) ^ ((11 : ℝ) / 8) := hp_split
      _ < (P.p : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * (q₀ : ℝ) ^ ((11 : ℝ) / 2)) :=
          mul_lt_mul_of_pos_left hp118_lt (by positivity)
      _ = (3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * ((P.p : ℝ) ^ 2 * (q₀ : ℝ) ^ 4) * (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [hq_split]; ring
      _ < (3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * ((P.p : ℝ) ^ 2 * (q₀ : ℝ) ^ 4) * (A * (t : ℝ)) :=
          mul_lt_mul_of_pos_left hq32_lt (by positivity)
      _ = A * (3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * ((t : ℝ) * (P.p : ℝ) ^ 2 * (q₀ : ℝ) ^ 4) := by ring
      _ < A * (3 / 2 : ℝ) ^ ((11 : ℝ) / 8) * (2 * (n : ℝ)) :=
          mul_lt_mul_of_pos_left h2n_r (by positivity)
      _ = (2 * A * (3 / 2 : ℝ) ^ ((11 : ℝ) / 8)) * (n : ℝ) := by ring
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp278_lt (by norm_num : (0 : ℝ) < 8 / 27)
  rw [← Real.rpow_mul hp_pos.le, Real.mul_rpow (by positivity) hn_pos.le] at hroot
  have hexp : (27 : ℝ) / 8 * ((8 : ℝ) / 27) = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hroot
  exact hroot.le

/-- **Block 5 Headline (`TP-ABC3` Part 2)**: Sharp 0-`Poly` `4/13 + δ` residual pocket isolation
under `EffectiveABCConjectureStmt K` alone. Completely eliminates `e₀ = 1` (unconditional Block 1),
`e₀ ≥ 3` (`303/1003 < 4/13`), `q₀ % 3 = 2` (`47/157 < 4/13`), `q₀ ≤ 7` (`5/18 < 4/13`), Fermat `q₀`
(`1/4 < 4/13`), `f = 1` (`3/10 < 4/13`), `g ≤ G₀` (`8/27 < 4/13` via fixed-`g` Belyi–Granville),
and `g ^ 8 ≥ P.p` (`4/13` directly from `g ^ 2 * P.p ^ 3 < 3 * n`). -/
theorem top_prime_four_thirteenths_zero_poly_residual_isolation
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (G₀ : ℕ) (hG₀ : 1 ≤ G₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) ∨
      (∃ P : OddPerfectParams n,
        nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧
        ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ = 2 ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
          (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
          ((P.p + 1) / 2).factorization q₀ = 0 ∧
          G₀ < (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ∧
          ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 8 < P.p) := by
  obtain ⟨C_e3, hCe3_pos, h_e3⟩ := abc_e_ge_three_four_thirteenths_zpe K hABC
  obtain ⟨C_m2, hCm2_pos, h_m2⟩ := (abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC).2.1
  obtain ⟨C_q7, hCq7_pos, h_q7⟩ :=
    (abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime K hABC 7 (1 / 4) (by norm_num) (by norm_num)).1
  obtain ⟨C_fm, hCfm_pos, h_fm⟩ := opn_fermat_q0_euler_prime_subpoly_unconditional (1 / 4) (by norm_num)
  obtain ⟨C_fg, hCfg_pos, h_fg⟩ := e0_two_fixed_g_eight_twentysevenths_zpe K hABC G₀ hG₀
  set C : ℝ := max (max (max C_e3 C_m2) (max C_q7 C_fm)) (max C_fg 6561)
  have hC_pos : 0 < C := by positivity
  have hC_ge1 : (1 : ℝ) ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 6561) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hn_pf_ne : n.primeFactors.Nonempty := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact ⟨P.p, Finset.mem_insert_self _ _⟩
  set P₁ := nthLargestPrimeFactor n 1
  have hP₁_mem : P₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
  by_cases hP₁_p : P₁ = P.p
  · by_cases hα5 : 5 ≤ P.α
    · left
      rw [hP₁_p]
      have hp5_lt : P.p ^ 5 < 2 * n ^ 1 := by
        have hp5_le : P.p ^ 5 ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
            (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_zpe P) 2))
        have hn_pos_nat : 0 < n := hperf.2
        rw [pow_one]; omega
      have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 2) (by decide : 0 < 5) hp5_lt
      calc (P.p : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by simpa using h1
        _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
            mul_le_mul (le_trans (by norm_num : (2 : ℝ) ≤ 6561) (le_trans (le_max_right _ _) (le_max_right _ _)))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      by_cases hres : ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ = 2 ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
          (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
          ((P.p + 1) / 2).factorization q₀ = 0 ∧
          G₀ < (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ∧
          ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 8 < P.p
      · exact Or.inr ⟨P, hP₁_p, hα1, hres⟩
      · left
        push Not at hres
        obtain ⟨q₀, hq₀_m, hp_dvd, hfail⟩ := hres
        have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
        have he1 : 1 ≤ P.m.factorization q₀ :=
          (hq₀_pr.dvd_iff_one_le_factorization (m_pos_zpe P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
        by_cases he2 : P.m.factorization q₀ = 2
        · have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
            rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
          have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hσq4 ▸ hp_dvd
          by_cases hmod1 : q₀ % 3 = 1
          · by_cases hq7 : q₀ = 7
            · have hbd := (h_q7 n q₀ hodd hperf P hα1 hq₀_m hp_dvd (by omega : q₀ ≤ 7)).2
              have hexp : (1 + (1 / 4 : ℝ)) / (4 + 2 * (1 / 4 : ℝ)) ≤ (4 : ℝ) / 13 + δ := by linarith
              exact le_trans hbd.le (mul_le_mul
                (le_trans (le_max_left C_q7 C_fm) (le_trans (le_max_right _ _) (le_max_left _ _)))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp)
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
            · by_cases hferm : ∃ s : ℕ, q₀ - 1 = 2 ^ s
              · obtain ⟨s, hs⟩ := hferm
                rw [hP₁_p]
                have hbd := h_fm n hodd hperf P hα1 q₀ hq₀_m hp_dvd s hs
                exact le_trans hbd (mul_le_mul
                  (le_trans (le_max_right C_q7 C_fm) (le_trans (le_max_right _ _) (le_max_left _ _)))
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                  (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
              · push Not at hferm
                obtain ⟨hf_le1, hf1_imp, hf0_imp⟩ :=
                  alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he2 hp_dvd4
                by_cases hf0 : ((P.p + 1) / 2).factorization q₀ = 0
                · by_cases hg_le : (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ≤ G₀
                  · rw [hP₁_p]
                    have hbd := h_fg n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd4 hf0 hg_le
                    exact le_trans hbd (mul_le_mul
                      (le_trans (le_max_left C_fg 6561) (le_max_right _ _))
                      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                      (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
                  · have hg8_ge : P.p ≤ ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 8 :=
                      hfail he2 hmod1 hq7 hferm hf0 (by omega)
                    set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
                    set t := σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4
                    have h3a : g ^ 2 * t * P.p ^ 3 < 3 * n := (hf0_imp hf0).1
                    have ht1 : 1 ≤ t := by
                      rcases Nat.eq_zero_or_pos t with h0 | hp
                      · -- `t = 0` is impossible because `g^2 * t * P.p^3 < 3*n` does not prevent `t=0`;
                        -- show directly `q₀^4 ≤ σ 1 (m'^2)`.
                        exfalso
                        have hm'_pos : 0 < P.m / q₀ ^ 2 := by
                          have h := (alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.1
                          simpa only [he2] using h
                        have hq4_dvd : q₀ ^ 4 ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
                          obtain ⟨_, _, _, _, hm_eq_raw, _, _, _, _, _, hcop_qk_raw, _, _, hd_eq_raw, hm2_hd, _⟩ :=
                            alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
                          have hm_eq : P.m = q₀ ^ 2 * (P.m / q₀ ^ 2) := by simpa only [he2] using hm_eq_raw
                          have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
                          have hd_eq : P.index = g * σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
                            dsimp only [g]; rw [← hσq4]; simpa only [he2] using hd_eq_raw
                          have hh_pos : 0 < (P.p + 1) / 2 := by have := P.hp_prime.two_le; omega
                          have hq_ndvd_h : ¬ (q₀ ∣ (P.p + 1) / 2) := fun hd ↦ by
                            have := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd; omega
                          have h1 : q₀ ^ 4 ∣ ((P.p + 1) / 2) * (g * σ 1 ((P.m / q₀ ^ 2) ^ 2)) := by
                            rw [← hd_eq, ← hm2_hd, hm_eq]; exact ⟨(P.m / q₀ ^ 2) ^ 2, by ring⟩
                          have hcop : Nat.Coprime (q₀ ^ 4) (((P.p + 1) / 2) * g) :=
                            ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
                          exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
                        have hσm'_pos : 0 < σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
                          rw [sigma_one_apply]
                          exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
                            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
                        have hmul := Nat.div_mul_cancel hq4_dvd
                        change t * q₀ ^ 4 = σ 1 ((P.m / q₀ ^ 2) ^ 2) at hmul
                        rw [h0, zero_mul] at hmul; omega
                      · exact hp
                    have hg2p3 : g ^ 2 * P.p ^ 3 < 3 * n := by
                      calc g ^ 2 * P.p ^ 3 = g ^ 2 * 1 * P.p ^ 3 := by ring
                        _ ≤ g ^ 2 * t * P.p ^ 3 :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht1)
                        _ < 3 * n := h3a
                    have hp13 : P.p ^ 13 < 81 * n ^ 4 := by
                      have h4 := Nat.pow_lt_pow_left hg2p3 (by decide : 4 ≠ 0)
                      have hlhs : (g ^ 2 * P.p ^ 3) ^ 4 = g ^ 8 * P.p ^ 12 := by ring
                      have hrhs : (3 * n) ^ 4 = 81 * n ^ 4 := by ring
                      rw [hlhs, hrhs] at h4
                      calc P.p ^ 13 = P.p * P.p ^ 12 := by ring
                        _ ≤ g ^ 8 * P.p ^ 12 := Nat.mul_le_mul_right _ hg8_ge
                        _ < 81 * n ^ 4 := h4
                    rw [hP₁_p]
                    have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 81) (by decide : 0 < 13) hp13
                    calc (P.p : ℝ) ≤ (81 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 13) := by simpa using h1
                      _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
                          mul_le_mul (le_trans (by norm_num : (81 : ℝ) ≤ 6561)
                            (le_trans (le_max_right _ _) (le_max_right _ _)))
                            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                            (Real.rpow_nonneg hn_pos.le _) hC_pos.le
                · have hf1 : ((P.p + 1) / 2).factorization q₀ = 1 := by omega
                  have hp10 : P.p ^ 10 < 8 * n ^ 3 := by
                    have h := hf1_imp hf1
                    have hrhs : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
                    rwa [hrhs] at h
                  rw [hP₁_p]
                  have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 8) (by decide : 0 < 10) hp10
                  calc (P.p : ℝ) ≤ (8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by simpa using h1
                    _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
                        mul_le_mul (le_trans (by norm_num : (8 : ℝ) ≤ 6561)
                          (le_trans (le_max_right _ _) (le_max_right _ _)))
                          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                          (Real.rpow_nonneg hn_pos.le _) hC_pos.le
          · rcases (by omega : q₀ % 3 = 0 ∨ q₀ % 3 = 2) with hmod0 | hmod2
            · have hq3 : q₀ = 3 :=
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp (Nat.dvd_of_mod_eq_zero hmod0)).symm
              have hbd := (h_q7 n q₀ hodd hperf P hα1 hq₀_m hp_dvd (by omega : q₀ ≤ 7)).2
              have hexp : (1 + (1 / 4 : ℝ)) / (4 + 2 * (1 / 4 : ℝ)) ≤ (4 : ℝ) / 13 + δ := by linarith
              exact le_trans hbd.le (mul_le_mul
                (le_trans (le_max_left C_q7 C_fm) (le_trans (le_max_right _ _) (le_max_left _ _)))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp)
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
            · have hbd := h_m2 n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he2
              exact le_trans hbd (mul_le_mul
                (le_trans (le_max_right C_e3 C_m2) (le_trans (le_max_left _ _) (le_max_left _ _)))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
        · rcases (by omega : P.m.factorization q₀ = 1 ∨ 3 ≤ P.m.factorization q₀) with he_eq1 | he_ge3
          · have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
              rw [he_eq1, mul_one]; exact sigma_prime_pow_two_eq_zpe hq₀_pr
            have hp13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
              hodd hperf P hα1 hq₀_m he_eq1 (hσq2 ▸ hp_dvd)).2.1
            have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 6561) (by decide : 0 < 13) hp13
            calc (P₁ : ℝ) ≤ (6561 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 13) := by simpa using h1
              _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
                  mul_le_mul (le_trans (le_max_right C_fg 6561) (le_max_right _ _))
                    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                    (Real.rpow_nonneg hn_pos.le _) hC_pos.le
          · rw [hP₁_p]
            have hbd := h_e3 n q₀ hodd hperf P hα1 hq₀_m hp_dvd he_ge3
            exact le_trans hbd (mul_le_mul
              (le_trans (le_max_left C_e3 C_m2) (le_trans (le_max_left _ _) (le_max_left _ _)))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
  · left
    have hP₁_4 : P₁ ^ 4 < 1 * n ^ 1 := by
      simpa only [one_mul, pow_one] using
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p
    have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 le_rfl (by decide : 0 < 4) hP₁_4
    calc (P₁ : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa using h1
      _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
          mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (Real.rpow_nonneg hn_pos.le _) hC_pos.le

/-- **Block 5 Companion (`TP-ABC3` Part 2b)**: Sharp 0-`Poly` `9/29` residual pocket isolation
with the exact `g ^ 9 < P.p` bound (completely eliminating `e₀ = 1` unconditionally and `g ≤ G₀`
via fixed-`g` Belyi–Granville). -/
theorem top_prime_nine_twentyninths_zero_poly_residual_isolation
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 29) ∨
      (∃ P : OddPerfectParams n,
        nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧
        ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ = 2 ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
          (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
          ((P.p + 1) / 2).factorization q₀ = 0 ∧
          G₀ < (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ∧
          ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 9 < P.p) := by
  obtain ⟨C₁, hC₁_pos, h₁⟩ :=
    top_prime_four_thirteenths_zero_poly_residual_isolation K hABC G₀ hG₀ (1 / 500) (by norm_num)
  set C : ℝ := max C₁ (3 ^ 9)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  rcases h₁ n hodd hperf with hle | ⟨P, hP₁_p, hα1, hres⟩
  · left
    exact le_trans hle (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
  · by_cases h9 : ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 9 < P.p
    · exact Or.inr ⟨P, hP₁_p, hα1, fun q₀ hq₀ hp_dvd ↦
        let ⟨a, b, c, d, e, f, _⟩ := hres q₀ hq₀ hp_dvd
        ⟨a, b, c, d, e, f, h9 q₀ hq₀ hp_dvd⟩⟩
    · left
      push Not at h9
      obtain ⟨q₀, hq₀_m, hp_dvd, hg9_ge⟩ := h9
      obtain ⟨he2, _, _, _, hf0, _, _⟩ := hres q₀ hq₀_m hp_dvd
      have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
      have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
        rw [he2]; exact sigma_prime_pow_four_eq_zpe hq₀_pr
      have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hσq4 ▸ hp_dvd
      set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
      set t := σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4
      have h3a : g ^ 2 * t * P.p ^ 3 < 3 * n :=
        ((alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he2 hp_dvd4).2.2 hf0).1
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | hp
        · exfalso
          have hm'_pos : 0 < P.m / q₀ ^ 2 := by
            have h := (alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.1
            simpa only [he2] using h
          have hq4_dvd : q₀ ^ 4 ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
            obtain ⟨_, _, _, _, hm_eq_raw, _, _, _, _, _, hcop_qk_raw, _, _, hd_eq_raw, hm2_hd, _⟩ :=
              alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
            have hm_eq : P.m = q₀ ^ 2 * (P.m / q₀ ^ 2) := by simpa only [he2] using hm_eq_raw
            have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
            have hd_eq : P.index = g * σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
              dsimp only [g]; rw [← hσq4]; simpa only [he2] using hd_eq_raw
            have hh_pos : 0 < (P.p + 1) / 2 := by have := P.hp_prime.two_le; omega
            have hq_ndvd_h : ¬ (q₀ ∣ (P.p + 1) / 2) := fun hd ↦ by
              have := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd; omega
            have h1 : q₀ ^ 4 ∣ ((P.p + 1) / 2) * (g * σ 1 ((P.m / q₀ ^ 2) ^ 2)) := by
              rw [← hd_eq, ← hm2_hd, hm_eq]; exact ⟨(P.m / q₀ ^ 2) ^ 2, by ring⟩
            have hcop : Nat.Coprime (q₀ ^ 4) (((P.p + 1) / 2) * g) :=
              ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
            exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
          have hσm'_pos : 0 < σ 1 ((P.m / q₀ ^ 2) ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
          have hmul := Nat.div_mul_cancel hq4_dvd
          change t * q₀ ^ 4 = σ 1 ((P.m / q₀ ^ 2) ^ 2) at hmul
          rw [h0, zero_mul] at hmul; omega
        · exact hp
      have hg2p3 : g ^ 2 * P.p ^ 3 < 3 * n := by
        calc g ^ 2 * P.p ^ 3 = g ^ 2 * 1 * P.p ^ 3 := by ring
          _ ≤ g ^ 2 * t * P.p ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht1)
          _ < 3 * n := h3a
      have hp29 : P.p ^ 29 < 3 ^ 9 * n ^ 9 := by
        have h9' := Nat.pow_lt_pow_left hg2p3 (by decide : 9 ≠ 0)
        have hlhs : (g ^ 2 * P.p ^ 3) ^ 9 = (g ^ 9) ^ 2 * P.p ^ 27 := by ring
        have hrhs : (3 * n) ^ 9 = 3 ^ 9 * n ^ 9 := by ring
        rw [hlhs, hrhs] at h9'
        calc P.p ^ 29 = P.p ^ 2 * P.p ^ 27 := by ring
          _ ≤ (g ^ 9) ^ 2 * P.p ^ 27 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg9_ge 2)
          _ < 3 ^ 9 * n ^ 9 := h9'
      rw [hP₁_p]
      have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 3 ^ 9) (by decide : 0 < 29) hp29
      have h1' : (P.p : ℝ) ≤ ((3 : ℝ) ^ 9) * (n : ℝ) ^ ((9 : ℝ) / 29) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
      exact le_trans h1' (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))

/-! ### Block 6 (`TP-ABC4` & Anti-Spoof): Global 0-`Poly` `P₁(n) * P₂(n) ≤ C * n^(8/17)` & Descartes Filter -/

/-- Pure-`ℕ` abundance inequality in Regime III-2a (`P₂^2 ∣ (P₁ + 1) / 2`, `e₀ = 2`):
`2 * g * min q₀ P₂ < 9 * c` where `c = g * σ 1 (b' ^ 2)`. -/
private theorem regime_iii2a_e0_two_abundance_zpe
    {P₁ P₂ q₀ b' g c : ℕ}
    (hP₂_17 : 17 ≤ P₂) (hq₀_3 : 3 ≤ q₀) (hP₁_gt : P₂ ^ 2 < P₁) (hb'_pos : 0 < b')
    (hg1 : 1 ≤ g) (hc_eq : c = g * σ 1 (b' ^ 2))
    (hbal : (P₁ + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) =
      2 * (P₁ * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2) :
    2 * g * min q₀ P₂ < 9 * c := by
  set A_num : ℕ := (P₁ + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
  set A_den : ℕ := P₁ * P₂ ^ 2 * q₀ ^ 4
  have hP₂_pos : 0 < P₂ := by omega
  have hP₁_pos : 0 < P₁ := lt_trans (pow_pos hP₂_pos 2) hP₁_gt
  have hq₀_pos : 0 < q₀ := by omega
  have hAden_pos : 0 < A_den := Nat.mul_pos (Nat.mul_pos hP₁_pos (pow_pos hP₂_pos 2)) (pow_pos hq₀_pos 4)
  have hA_gt : A_den < A_num := by
    have h1 : P₁ < P₁ + 1 := Nat.lt_succ_self P₁
    have h2 : P₂ ^ 2 < P₂ ^ 2 + P₂ + 1 := by omega
    have h3 : q₀ ^ 4 < q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
  have hσ_pos : 0 < σ 1 (b' ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb'_pos.ne')⟩
  -- `σ 1 (b' ^ 2) < 2 * b' ^ 2`, hence `A_den ≤ (A_num - A_den) * σ 1 (b' ^ 2)`.
  have hσ_lt : σ 1 (b' ^ 2) < 2 * b' ^ 2 := by
    have hmul : A_den * σ 1 (b' ^ 2) < A_den * (2 * b' ^ 2) := by
      calc A_den * σ 1 (b' ^ 2) < A_num * σ 1 (b' ^ 2) := Nat.mul_lt_mul_of_pos_right hA_gt hσ_pos
        _ = 2 * A_den * b' ^ 2 := hbal
        _ = A_den * (2 * b' ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hAden_le : A_den ≤ (A_num - A_den) * σ 1 (b' ^ 2) := by
    have h1 : A_den * (2 * b' ^ 2 - σ 1 (b' ^ 2)) = (A_num - A_den) * σ 1 (b' ^ 2) := by
      zify [hσ_lt.le, hA_gt.le]
      have hbal_Z : (A_num : ℤ) * (σ 1 (b' ^ 2) : ℤ) = 2 * (A_den : ℤ) * (b' : ℤ) ^ 2 := by
        exact_mod_cast hbal
      linarith
    calc A_den = A_den * 1 := (mul_one A_den).symm
      _ ≤ A_den * (2 * b' ^ 2 - σ 1 (b' ^ 2)) := Nat.mul_le_mul_left A_den (by omega)
      _ = (A_num - A_den) * σ 1 (b' ^ 2) := h1
  -- Pure-`ℕ` inequality `2 * min q₀ P₂ * (A_num - A_den) < 9 * A_den`.
  set M : ℕ := min q₀ P₂
  have hM_le_q : M ≤ q₀ := min_le_left q₀ P₂
  have hM_le_P2 : M ≤ P₂ := min_le_right q₀ P₂
  have hgeom_P2 : (P₂ - 1) * (P₂ ^ 2 + P₂ + 1) < P₂ ^ 3 := by
    zify [show 1 ≤ P₂ by omega]; ring_nf; linarith
  have hgeom_q : (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) < q₀ ^ 5 := by
    zify [show 1 ≤ q₀ by omega]; ring_nf; linarith
  have hcore_mul : (P₂ - 1) * (q₀ - 1) * (A_num - A_den) <
      P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) := by
    have hprod_lt : (P₂ - 1) * (q₀ - 1) * A_num < (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 := by
      calc (P₂ - 1) * (q₀ - 1) * A_num
            = (P₁ + 1) * ((P₂ - 1) * (P₂ ^ 2 + P₂ + 1)) *
                ((q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)) := by dsimp only [A_num]; ring
        _ < (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left hgeom_P2 (Nat.succ_pos P₁)) hgeom_q
    have hdiff_eq : (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 - (P₂ - 1) * (q₀ - 1) * A_den =
        P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) := by
      have h1 : (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 := by
        have hle1 : (P₂ - 1) * (q₀ - 1) ≤ P₂ * q₀ := Nat.mul_le_mul (by omega) (by omega)
        calc (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ * q₀) * (P₁ * P₂ ^ 2 * q₀ ^ 4) :=
              Nat.mul_le_mul_right A_den hle1
          _ = P₁ * P₂ ^ 3 * q₀ ^ 5 := by ring
          _ ≤ (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ P₁))
      zify [h1, show 1 ≤ P₂ by omega, show 1 ≤ q₀ by omega, show 1 ≤ P₂ + q₀ by omega]
      dsimp only [A_den]; push_cast; ring
    have hsub_le : (P₂ - 1) * (q₀ - 1) * (A_num - A_den) =
        (P₂ - 1) * (q₀ - 1) * A_num - (P₂ - 1) * (q₀ - 1) * A_den := by
      zify [hA_gt.le, show (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ - 1) * (q₀ - 1) * A_num from
        Nat.mul_le_mul_left _ hA_gt.le]
      ring
    rw [hsub_le, ← hdiff_eq]
    have hle_den : (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ - 1) * (q₀ - 1) * A_num :=
      Nat.mul_le_mul_left _ hA_gt.le
    omega
  have h17_ineq : 2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) < 9 * (P₂ - 1) * (q₀ - 1) * P₁ := by
    have hM_sum : M * (P₂ + q₀ - 1) < 2 * P₂ * q₀ := by
      have h1 : M * P₂ ≤ P₂ * q₀ := by rw [mul_comm P₂ q₀]; exact Nat.mul_le_mul_right P₂ hM_le_q
      have h2 : M * q₀ ≤ P₂ * q₀ := Nat.mul_le_mul_right q₀ hM_le_P2
      have hM_pos : 0 < M := lt_min hq₀_pos hP₂_pos
      have h3 : M * (P₂ + q₀ - 1) + M = M * P₂ + M * q₀ := by
        zify [show 1 ≤ P₂ + q₀ by omega]; ring
      have h4 : 2 * P₂ * q₀ = P₂ * q₀ + P₂ * q₀ := by ring
      omega
    have h17M : 17 * M < P₁ := by
      calc 17 * M ≤ P₂ * P₂ := Nat.mul_le_mul hP₂_17 hM_le_P2
        _ = P₂ ^ 2 := (sq P₂).symm
        _ < P₁ := hP₁_gt
    have h17_lhs : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) < 70 * P₁ * P₂ * q₀ := by
      have ht1 : 34 * P₁ * (M * (P₂ + q₀ - 1)) < 34 * P₁ * (2 * P₂ * q₀) :=
        Nat.mul_lt_mul_of_pos_left hM_sum (by positivity)
      have ht2 : 2 * (17 * M) * (P₂ * q₀) < 2 * P₁ * (P₂ * q₀) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h17M (by decide))
          (Nat.mul_pos hP₂_pos hq₀_pos)
      have hrew : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) =
          34 * P₁ * (M * (P₂ + q₀ - 1)) + 2 * (17 * M) * (P₂ * q₀) := by ring
      rw [hrew]; linarith
    have h17_rhs : 96 * P₁ * P₂ * q₀ ≤ 17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by
      have h1 : 16 * P₂ ≤ 17 * (P₂ - 1) := by omega
      have h2 : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
      have h3 : (16 * P₂) * (2 * q₀) ≤ (17 * (P₂ - 1)) * (3 * (q₀ - 1)) := Nat.mul_le_mul h1 h2
      have h4 := Nat.mul_le_mul_left (3 * P₁) h3
      calc 96 * P₁ * P₂ * q₀ = (3 * P₁) * ((16 * P₂) * (2 * q₀)) := by ring
        _ ≤ (3 * P₁) * ((17 * (P₂ - 1)) * (3 * (q₀ - 1))) := h4
        _ = 17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by ring
    have hP₁P₂q_pos : 0 < P₁ * P₂ * q₀ := Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hq₀_pos
    have h17_lt : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) <
        17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h17_lt
  have h2M_diff : 2 * M * (A_num - A_den) < 9 * A_den := by
    have hmul : ((P₂ - 1) * (q₀ - 1)) * (2 * M * (A_num - A_den)) <
        ((P₂ - 1) * (q₀ - 1)) * (9 * A_den) := by
      calc ((P₂ - 1) * (q₀ - 1)) * (2 * M * (A_num - A_den))
            = (2 * M) * ((P₂ - 1) * (q₀ - 1) * (A_num - A_den)) := by ring
        _ < (2 * M) * (P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) :=
            Nat.mul_lt_mul_of_pos_left hcore_mul (Nat.mul_pos (by decide) (lt_min hq₀_pos hP₂_pos))
        _ = (P₂ ^ 2 * q₀ ^ 4) * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) := by ring
        _ < (P₂ ^ 2 * q₀ ^ 4) * (9 * (P₂ - 1) * (q₀ - 1) * P₁) :=
            Nat.mul_lt_mul_of_pos_left h17_ineq (Nat.mul_pos (pow_pos hP₂_pos 2) (pow_pos hq₀_pos 4))
        _ = ((P₂ - 1) * (q₀ - 1)) * (9 * A_den) := by dsimp only [A_den]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2M_σ : 2 * M < 9 * σ 1 (b' ^ 2) := by
    have hmul : A_den * (2 * M) < A_den * (9 * σ 1 (b' ^ 2)) := by
      calc A_den * (2 * M) = 2 * M * A_den := by ring
        _ ≤ 2 * M * ((A_num - A_den) * σ 1 (b' ^ 2)) := Nat.mul_le_mul_left _ hAden_le
        _ = (2 * M * (A_num - A_den)) * σ 1 (b' ^ 2) := by ring
        _ < (9 * A_den) * σ 1 (b' ^ 2) := Nat.mul_lt_mul_of_pos_right h2M_diff hσ_pos
        _ = A_den * (9 * σ 1 (b' ^ 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [hc_eq]
  calc 2 * g * M = g * (2 * M) := by ring
    _ < g * (9 * σ 1 (b' ^ 2)) := Nat.mul_lt_mul_of_pos_left h2M_σ hg1
    _ = 9 * (g * σ 1 (b' ^ 2)) := by ring

/-- Regime III-2a dispatch for `P₁ * P₂ ≤ C * n ^ (8 / 17)`: handles `e₀ = 1` (`6/13`),
`e₀ = 2` (`4/9` or `6/13` via `regime_iii2a_e0_two_abundance_zpe`), and `e₀ ≥ 3` (`27/58`). -/
private theorem regime_iii2a_eight_seventeenths_zpe
    {C_e3 : ℝ} (hCe3_pos : 0 < C_e3)
    (h_e3 : ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C_e3 * (n : ℝ) ^ (9 / 29 : ℝ))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hP₁_p : nthLargestPrimeFactor n 1 = P.p)
    (hP₂_m : nthLargestPrimeFactor n 2 ∈ P.m.primeFactors)
    (hP₂_17 : 17 ≤ nthLargestPrimeFactor n 2)
    (he2_1 : P.m.factorization (nthLargestPrimeFactor n 2) = 1)
    (hP₁_cube : P.p ^ 3 < 3 * n)
    (hP₁_ndvd_P₂ : ¬ (P.p ∣ (nthLargestPrimeFactor n 2) ^ 2 + nthLargestPrimeFactor n 2 + 1))
    (hP₂2_dvd_h : (nthLargestPrimeFactor n 2) ^ 2 ∣ (P.p + 1) / 2) :
    ((nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 : ℕ) : ℝ) ≤
      max (max (C_e3 ^ ((3 : ℝ) / 2)) (6561 ^ 3)) (19683 ^ 3) * (n : ℝ) ^ ((8 : ℝ) / 17) := by
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set C := max (max (C_e3 ^ ((3 : ℝ) / 2)) (6561 ^ 3)) (19683 ^ 3)
  have hC_pos : 0 < C := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_m
  have hm_pos : 0 < P.m := m_pos_zpe P
  set b := P.m / P₂
  have hm_eq : P.m = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_pr.pos
  have hcop_P2b : Nat.Coprime P₂ b := by
    refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h2 : P₂ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₂ hd
    have hle := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
    omega
  set h := (P.p + 1) / 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have h2h : 2 * h = P.p + 1 := by
    have hodd_p : Odd P.p := by have := P.hp4; rw [Nat.odd_iff]; omega
    rcases hodd_p with ⟨u, hu⟩; dsimp only [h]; omega
  have hP₁_gt_P₂2 : P₂ ^ 2 < P.p := by
    have hle := Nat.le_of_dvd hh_pos hP₂2_dvd_h
    have hsq : 289 ≤ P₂ ^ 2 := le_trans (by decide : 289 ≤ 17 ^ 2) (Nat.pow_le_pow_left hP₂_17 2)
    omega
  have hσm_split : σ 1 (P.m ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by
    rw [hm_eq, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_P2b.pow 2 2),
      sigma_prime_pow_two_eq_zpe hP₂_pr]
  have hP₁_dvd_σm : P.p ∣ σ 1 (P.m ^ 2) := by
    have h := P.hsigma_m; rw [hα1, pow_one] at h; exact ⟨P.s * P.u ^ 2, by rw [h]; ring⟩
  have hP₁_dvd_σb : P.p ∣ σ 1 (b ^ 2) := by
    rw [hσm_split] at hP₁_dvd_σm
    exact (P.hp_prime.dvd_mul.mp hP₁_dvd_σm).resolve_left hP₁_ndvd_P₂
  -- Extract `q₀ ∈ b.primeFactors` with `P.p ∣ σ 1 (q₀ ^ (2 * b.factorization q₀))`.
  have hσb_prod : σ 1 (b ^ 2) = ∏ q ∈ b.primeFactors, σ 1 (q ^ (2 * b.factorization q)) := by
    have hb2_eq : b ^ 2 = ∏ q ∈ b.primeFactors, q ^ (2 * b.factorization q) := by
      have hself := Nat.prod_factorization_pow_eq_self hb_pos.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hself
      calc b ^ 2 = (∏ q ∈ b.primeFactors, q ^ b.factorization q) ^ 2 := by rw [hself]
        _ = ∏ q ∈ b.primeFactors, (q ^ b.factorization q) ^ 2 := (Finset.prod_pow _ 2 _).symm
        _ = ∏ q ∈ b.primeFactors, q ^ (2 * b.factorization q) := by
            refine Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
    rw [hb2_eq]
    have hrec : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
        σ 1 (∏ q ∈ T, q ^ (2 * b.factorization q)) = ∏ q ∈ T, σ 1 (q ^ (2 * b.factorization q)) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp [sigma_one_apply]
      | @insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_pr : a.Prime := hT a (Finset.mem_insert_self a T)
        have hcop_a : Nat.Coprime (a ^ (2 * b.factorization a)) (∏ q ∈ T, q ^ (2 * b.factorization q)) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          have hq_pr : q.Prime := hT q (Finset.mem_insert_of_mem hq)
          have hne : a ≠ q := fun heq ↦ ha (heq ▸ hq)
          exact ((Nat.coprime_primes ha_pr hq_pr).mpr hne).pow _ _
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a,
          ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))]
    exact hrec b.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hex_q₀ : ∃ q₀ ∈ b.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * b.factorization q₀)) := by
    rw [hσb_prod] at hP₁_dvd_σb
    have hrec : ∀ T : Finset ℕ, P.p ∣ ∏ q ∈ T, σ 1 (q ^ (2 * b.factorization q)) →
        ∃ q ∈ T, P.p ∣ σ 1 (q ^ (2 * b.factorization q)) := by
      intro T
      induction T using Finset.induction with
      | empty => intro h1; rw [Finset.prod_empty] at h1; exact absurd h1 P.hp_prime.not_dvd_one
      | @insert a T ha ih =>
        intro h1; rw [Finset.prod_insert ha] at h1
        rcases P.hp_prime.dvd_mul.mp h1 with hda | hdT
        · exact ⟨a, Finset.mem_insert_self a T, hda⟩
        · obtain ⟨q, hqT, hdq⟩ := ih hdT; exact ⟨q, Finset.mem_insert_of_mem hqT, hdq⟩
    exact hrec b.primeFactors hP₁_dvd_σb
  obtain ⟨q₀, hq₀_b, hp_dvd_q₀b⟩ := hex_q₀
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_b
  have hq₀_ne_P2 : q₀ ≠ P₂ := fun heq ↦
    (hP₂_pr.coprime_iff_not_dvd.mp hcop_P2b) (heq ▸ Nat.dvd_of_mem_primeFactors hq₀_b)
  have hq₀_m : q₀ ∈ P.m.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq₀_pr, ?_, hm_pos.ne'⟩
    rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq₀_b) P₂
  have hfac_eq : P.m.factorization q₀ = b.factorization q₀ := by
    have hP2_fac0 : P₂.factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hq₀_ne_P2 ((Nat.prime_dvd_prime_iff_eq hq₀_pr hP₂_pr).mp hd)
    rw [hm_eq, Nat.factorization_mul hP₂_pr.ne_zero hb_pos.ne', add_apply, hP2_fac0, zero_add]
  have hp_dvd_q₀ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hfac_eq.symm ▸ hp_dvd_q₀b
  have he₀_ge1 : 1 ≤ P.m.factorization q₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
  rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨
      3 ≤ P.m.factorization q₀) with he₀_1 | he₀_2 | he₀_3
  · -- Subcase `e₀ = 1`: `P₁ ^ 13 < 6561 * n ^ 4` + `P₂ ^ 2 < P₁` ⇒ `(P₁ * P₂) ^ 26 < 6561 ^ 3 * n ^ 12`.
    have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
      rw [he₀_1, mul_one]; exact sigma_prime_pow_two_eq_zpe hq₀_pr
    have hp13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
      hodd hperf P hα1 hq₀_m he₀_1 (hσq2 ▸ hp_dvd_q₀)).1
    have hpow26 : (P₁ * P₂) ^ 26 < 6561 ^ 3 * n ^ 12 := by
      rw [hP₁_p]
      have h39 : P.p ^ 39 < 6561 ^ 3 * n ^ 12 := by
        have h := Nat.pow_lt_pow_left hp13 (by decide : 3 ≠ 0)
        have hlhs : (P.p ^ 13) ^ 3 = P.p ^ 39 := by ring
        have hrhs : (6561 * n ^ 4) ^ 3 = 6561 ^ 3 * n ^ 12 := by ring
        rwa [hlhs, hrhs] at h
      have hP₂_26 : P₂ ^ 26 < P.p ^ 13 := by
        have h := Nat.pow_lt_pow_left hP₁_gt_P₂2 (by decide : 13 ≠ 0)
        have hlhs : (P₂ ^ 2) ^ 13 = P₂ ^ 26 := by ring
        rwa [hlhs] at h
      calc (P.p * P₂) ^ 26 = P.p ^ 26 * P₂ ^ 26 := by ring
        _ < P.p ^ 26 * P.p ^ 13 := Nat.mul_lt_mul_of_pos_left hP₂_26 (pow_pos P.hp_prime.pos 26)
        _ = P.p ^ 39 := by ring
        _ < 6561 ^ 3 * n ^ 12 := h39
    have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 6561 ^ 3) (by decide : 0 < 26) hpow26
    have h1' : ((P₁ * P₂ : ℕ) : ℝ) ≤ (6561 : ℝ) ^ 3 * (n : ℝ) ^ ((12 : ℝ) / 26) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
    exact le_trans h1' (mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
  · -- Subcase `e₀ = 2`: pure-`ℕ` abundance `2 * g * min q₀ P₂ < 9 * c` gives `4/9` or `6/13`!
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_zpe hodd (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
    have hq₀_3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
    have hb_fac_q : b.factorization q₀ = 2 := by omega
    have hq2_dvd_b : q₀ ^ 2 ∣ b := (hq₀_pr.pow_dvd_iff_le_factorization hb_pos.ne').mpr (by omega)
    set b' := b / q₀ ^ 2
    have hb_eq : b = q₀ ^ 2 * b' := (Nat.mul_div_cancel' hq2_dvd_b).symm
    have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hq2_dvd_b) (pow_pos hq₀_pr.pos 2)
    have hcop_qb' : Nat.Coprime q₀ b' := by
      refine hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h3 : q₀ ^ 3 ∣ b := by rw [hb_eq, show q₀ ^ 3 = q₀ ^ 2 * q₀ by ring]; exact mul_dvd_mul_left _ hd
      have hle := (hq₀_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h3
      omega
    have hσq4 : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := sigma_prime_pow_four_eq_zpe hq₀_pr
    have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
      rw [he₀_2] at hp_dvd_q₀; simpa only [hσq4] using hp_dvd_q₀
    set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
    have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := Nat.div_mul_cancel hp_dvd4
    have hg1 : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with h0 | hp
      · rw [h0, zero_mul] at hgp; omega
      · exact hp
    have h2gp_lt : 2 * g * P.p < 3 * q₀ ^ 4 := by
      rw [mul_assoc, hgp]
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀_3
      have hid : (3 + y) ^ 4 = 2 * ((3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1) +
          (y ^ 4 + 10 * y ^ 3 + 34 * y ^ 2 + 40 * y + 1) := by ring
      omega
    have hσb_split : σ 1 (b ^ 2) = (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) := by
      rw [hb_eq, mul_pow, show (q₀ ^ 2) ^ 2 = q₀ ^ 4 by ring,
        isMultiplicative_sigma.map_mul_of_coprime ((hcop_qb'.pow_left 4).pow_right 2), hσq4]
    set c := σ 1 (b ^ 2) / P.p
    have hc_eq : c = g * σ 1 (b' ^ 2) := by
      have hmul : c * P.p = (g * σ 1 (b' ^ 2)) * P.p := by
        calc c * P.p = σ 1 (b ^ 2) := Nat.div_mul_cancel hP₁_dvd_σb
          _ = (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) := hσb_split
          _ = (g * P.p) * σ 1 (b' ^ 2) := by rw [hgp]
          _ = (g * σ 1 (b' ^ 2)) * P.p := by ring
      exact Nat.mul_right_cancel P.hp_prime.pos hmul
    have hσn : σ 1 n = 2 * n := by
      have hdiv := hperf.1
      have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have hbal : (P.p + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) =
        2 * (P.p * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2 := by
      have h1 : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
        conv_lhs => rw [P.hn_eq]
        change σ 1 (P.p ^ P.α * P.m ^ 2) = _
        rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_prime_pow_one_eq_zpe P.hp_prime]
      have h2 : 2 * n = 2 * (P.p * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2 := by
        conv_lhs => rw [P.hn_eq]
        change 2 * (P.p ^ P.α * P.m ^ 2) = _
        rw [hα1, pow_one, hm_eq, hb_eq]; ring
      rw [← h2, ← hσn, h1, hσm_split, hσb_split]; ring
    have habund : 2 * g * min q₀ P₂ < 9 * c :=
      regime_iii2a_e0_two_abundance_zpe hP₂_17 hq₀_3 hP₁_gt_P₂2 hb'_pos hg1 hc_eq hbal
    have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
      have hmul : (P.p * P₂ ^ 2) * σ 1 (b ^ 2) < (P.p * P₂ ^ 2) * (2 * b ^ 2) := by
        have hlt1 : P.p * P₂ ^ 2 < (P.p + 1) * (P₂ ^ 2 + P₂ + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self P.p) (by omega)
        have hσb_pos : 0 < σ 1 (b ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
        calc (P.p * P₂ ^ 2) * σ 1 (b ^ 2) < ((P.p + 1) * (P₂ ^ 2 + P₂ + 1)) * σ 1 (b ^ 2) :=
              Nat.mul_lt_mul_of_pos_right hlt1 hσb_pos
          _ = (P.p + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) := by
              rw [hσb_split]; ring
          _ = 2 * (P.p * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2 := hbal
          _ = (P.p * P₂ ^ 2) * (2 * b ^ 2) := by rw [hb_eq]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcp2 : c * P.p ^ 2 * P₂ ^ 2 < 2 * n := by
      have h2n_eq : 2 * n = P.p * P₂ ^ 2 * (2 * b ^ 2) := by
        conv_lhs => rw [P.hn_eq]
        change 2 * (P.p ^ P.α * P.m ^ 2) = _
        rw [hα1, pow_one, hm_eq]; ring
      calc c * P.p ^ 2 * P₂ ^ 2 = P.p * P₂ ^ 2 * (c * P.p) := by ring
        _ = P.p * P₂ ^ 2 * σ 1 (b ^ 2) := by rw [Nat.div_mul_cancel hP₁_dvd_σb]
        _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2))
        _ = 2 * n := h2n_eq.symm
    rcases le_or_gt P₂ q₀ with hP₂_le_q | hq_lt_P₂
    · -- `P₂ ≤ q₀`: `P₁^2 * P₂^3 < 9 * n` + `P₁^3 < 3 * n` ⇒ `(P₁ * P₂)^9 < 2187 * n^4` (`4/9 < 8/17`).
      have hmin : min q₀ P₂ = P₂ := min_eq_right hP₂_le_q
      rw [hmin] at habund
      have h2P₂ : 2 * P₂ < 9 * c :=
        lt_of_le_of_lt (by
          calc 2 * P₂ = 2 * 1 * P₂ := by ring
            _ ≤ 2 * g * P₂ := Nat.mul_le_mul_right P₂ (Nat.mul_le_mul_left 2 hg1)) habund
      have hbase : P.p ^ 2 * P₂ ^ 3 < 9 * n := by
        have hmul : 2 * (P.p ^ 2 * P₂ ^ 3) < 2 * (9 * n) := by
          calc 2 * (P.p ^ 2 * P₂ ^ 3) = (2 * P₂) * (P.p ^ 2 * P₂ ^ 2) := by ring
            _ < (9 * c) * (P.p ^ 2 * P₂ ^ 2) :=
                Nat.mul_lt_mul_of_pos_right h2P₂ (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 2))
            _ = 9 * (c * P.p ^ 2 * P₂ ^ 2) := by ring
            _ < 9 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcp2 (by decide)
            _ = 2 * (9 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hpow9 : (P₁ * P₂) ^ 9 < 2187 * n ^ 4 := by
        rw [hP₁_p]
        have h3 := Nat.pow_lt_pow_left hbase (by decide : 3 ≠ 0)
        calc (P.p * P₂) ^ 9 = (P.p ^ 2 * P₂ ^ 3) ^ 3 * P.p ^ 3 := by ring
          _ < (9 * n) ^ 3 * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3 hP₁_cube
          _ = 2187 * n ^ 4 := by ring
      have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 2187) (by decide : 0 < 9) hpow9
      calc ((P₁ * P₂ : ℕ) : ℝ) ≤ (2187 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 9) := by simpa using h1
        _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
            mul_le_mul (le_trans (by norm_num : (2187 : ℝ) ≤ 19683 ^ 3) (le_max_right _ _))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le
    · -- `q₀ < P₂`: `g * q₀ * P₁^2 * P₂^2 < 9 * n` + `2 * g * P₁ < 3 * q₀^4` ⇒ `(P₁ * P₂)^26 < 19683^3 * n^12` (`6/13`).
      have hmin : min q₀ P₂ = q₀ := min_eq_left hq_lt_P₂.le
      rw [hmin] at habund
      have hbase : g * q₀ * P.p ^ 2 * P₂ ^ 2 < 9 * n := by
        have hmul : 2 * (g * q₀ * P.p ^ 2 * P₂ ^ 2) < 2 * (9 * n) := by
          calc 2 * (g * q₀ * P.p ^ 2 * P₂ ^ 2) = (2 * g * q₀) * (P.p ^ 2 * P₂ ^ 2) := by ring
            _ < (9 * c) * (P.p ^ 2 * P₂ ^ 2) :=
                Nat.mul_lt_mul_of_pos_right habund (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 2))
            _ = 9 * (c * P.p ^ 2 * P₂ ^ 2) := by ring
            _ < 9 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcp2 (by decide)
            _ = 2 * (9 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hbase4 : g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8 < 6561 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left hbase (by decide : 4 ≠ 0)
        have hlhs : (g * q₀ * P.p ^ 2 * P₂ ^ 2) ^ 4 = g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8 := by ring
        have hrhs : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have h2p9 : 2 * P.p ^ 9 * P₂ ^ 8 < 19683 * n ^ 4 := by
        calc 2 * P.p ^ 9 * P₂ ^ 8 = 2 * 1 * P.p ^ 9 * P₂ ^ 8 := by ring
          _ ≤ 2 * g ^ 5 * P.p ^ 9 * P₂ ^ 8 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.one_le_pow 5 g hg1)))
          _ = (2 * g * P.p) * (g ^ 4 * P.p ^ 8 * P₂ ^ 8) := by ring
          _ < (3 * q₀ ^ 4) * (g ^ 4 * P.p ^ 8 * P₂ ^ 8) :=
              Nat.mul_lt_mul_of_pos_right h2gp_lt
                (Nat.mul_pos (Nat.mul_pos (pow_pos hg1 4) (pow_pos P.hp_prime.pos 8)) (pow_pos hP₂_pr.pos 8))
          _ = 3 * (g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8) := by ring
          _ < 3 * (6561 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hbase4 (by decide)
          _ = 19683 * n ^ 4 := by ring
      have hpow26 : (P₁ * P₂) ^ 26 < 19683 ^ 3 * n ^ 12 := by
        rw [hP₁_p]
        have h3 := Nat.pow_lt_pow_left h2p9 (by decide : 3 ≠ 0)
        have h1 : 8 * (P.p * P₂) ^ 26 < 19683 ^ 3 * n ^ 12 := by
          calc 8 * (P.p * P₂) ^ 26 = (8 * P.p ^ 26 * P₂ ^ 24) * P₂ ^ 2 := by ring
            _ < (8 * P.p ^ 26 * P₂ ^ 24) * P.p :=
                Nat.mul_lt_mul_of_pos_left hP₁_gt_P₂2
                  (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 26)) (pow_pos hP₂_pr.pos 24))
            _ = (2 * P.p ^ 9 * P₂ ^ 8) ^ 3 := by ring
            _ < (19683 * n ^ 4) ^ 3 := h3
            _ = 19683 ^ 3 * n ^ 12 := by ring
        omega
      have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 19683 ^ 3) (by decide : 0 < 26) hpow26
      have h1' : ((P₁ * P₂ : ℕ) : ℝ) ≤ (19683 : ℝ) ^ 3 * (n : ℝ) ^ ((12 : ℝ) / 26) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
      exact le_trans h1' (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
  · -- Subcase `e₀ ≥ 3`: `P₁ ≤ C_e3 * n ^ (9 / 29)` + `P₂ ^ 2 < P₁` ⇒ `P₁ * P₂ ≤ C_e3 ^ (3/2) * n ^ (27/58)`.
    have hbd1 := h_e3 n q₀ hodd hperf P hα1 hq₀_m hp_dvd_q₀ he₀_3
    have hP₂_lt_r : (P₂ : ℝ) < (P₁ : ℝ) ^ ((1 : ℝ) / 2) := by
      have hc : ((P₂ ^ 2 : ℕ) : ℝ) < (P₁ : ℝ) := by rw [hP₁_p]; exact_mod_cast hP₁_gt_P₂2
      rw [Nat.cast_pow] at hc
      have h := Real.rpow_lt_rpow (sq_nonneg _) hc (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_natCast (P₂ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg P₂)] at h
      norm_num at h; exact h
    have hP₁_pos_r : (0 : ℝ) < (P₁ : ℝ) := by rw [hP₁_p]; exact_mod_cast P.hp_prime.pos
    have hprod_lt : ((P₁ * P₂ : ℕ) : ℝ) < (P₁ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Nat.cast_mul]
      have hsplit : (P₁ : ℝ) ^ ((3 : ℝ) / 2) = (P₁ : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (P₁ : ℝ) ^ (1 + (1 : ℝ) / 2) = (P₁ : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_add hP₁_pos_r, Real.rpow_one]
        rw [← h1]; congr 1; norm_num
      rw [hsplit]; exact mul_lt_mul_of_pos_left hP₂_lt_r hP₁_pos_r
    have hpow32 : (P₁ : ℝ) ^ ((3 : ℝ) / 2) ≤ C_e3 ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((27 : ℝ) / 58) := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg P₁) hbd1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow hCe3_pos.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at h
      have hexp : (9 / 29 : ℝ) * ((3 : ℝ) / 2) = (27 : ℝ) / 58 := by norm_num
      rwa [hexp] at h
    exact le_trans (le_trans hprod_lt.le hpow32) (mul_le_mul
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      (Real.rpow_nonneg hn_pos.le _) hC_pos.le)

/-- **Block 6 Headline (`TP-ABC4`)**: Global 0-`Poly` shattering of the top-two prime product
`P₁(n) * P₂(n)` to `8/17 < 12/25 < 1/2` under `EffectiveABCConjectureStmt K` alone.
Unconditional everywhere outside Regime III-2a `e₀ ≥ 3` (closed to `27/58 < 8/17` via `EffectiveABC`). -/
theorem odd_perfect_top_two_primes_prod_eight_seventeenths_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ((nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ ((8 : ℝ) / 17) := by
  obtain ⟨C_e3, hCe3_pos, h_e3⟩ :=
    (abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC).1
  set C_iii2a : ℝ := max (max (C_e3 ^ ((3 : ℝ) / 2)) (6561 ^ 3)) (19683 ^ 3)
  set C : ℝ := max (max C_e3 C_iii2a) 38095
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  obtain ⟨hω6, _, _, _, hP₂_17, _⟩ := top_primes_lower_bounds_zpe n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_pr, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, _, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₁_cube : P₁ ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
  have hP₂_11 : P₂ ^ 11 < 1000 * n ^ 2 := odd_perfect_second_prime_pow_eleven_lt n hodd hperf
  have hP₂_r : (P₂ : ℝ) ≤ (1000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 11) := by
    have h := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 1000) (by decide : 0 < 11) hP₂_11
    simpa only [Nat.cast_ofNat] using h
  by_cases hP₁_p : P₁ = P.p
  · by_cases hα5 : 5 ≤ P.α
    · -- Case 2: `P₁ = P.p, 5 ≤ P.α`: `1/5 + 2/11 = 21/55 < 8/17`.
      have hP₁_5 : P₁ ^ 5 < 2 * n ^ 1 := by
        rw [hP₁_p, pow_one]
        have hp5_le : P.p ^ 5 ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
            (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_zpe P) 2))
        have hn_pos_nat : 0 < n := hperf.2; omega
      have hP₁_r : (P₁ : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
        simpa only [Nat.cast_ofNat, Nat.cast_one] using
          nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 2) (by decide : 0 < 5) hP₁_5
      rw [Nat.cast_mul]
      calc (P₁ : ℝ) * (P₂ : ℝ)
            ≤ ((2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)) * ((1000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 11)) :=
              mul_le_mul hP₁_r hP₂_r (Nat.cast_nonneg P₂) (by positivity)
        _ = (2000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 11)) := by ring
        _ = (2000 : ℝ) * (n : ℝ) ^ ((21 : ℝ) / 55) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
              mul_le_mul (le_trans (by norm_num : (2000 : ℝ) ≤ 38095) (le_max_right _ _))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le
    · -- Case 3: `P₁ = P.p, P.α = 1`.
      have hα1 : P.α = 1 := by have := P.hα4; omega
      have hm_pos : 0 < P.m := m_pos_zpe P
      have hP₂_m : P₂ ∈ P.m.primeFactors := by
        have hpf := (omega_and_radical_eq_of_params n P).1
        rw [hpf, Finset.mem_insert] at hP₂_mem
        exact hP₂_mem.resolve_left (by omega)
      have he2_ge1 : 1 ≤ P.m.factorization P₂ :=
        (hP₂_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₂_m)
      have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm_pos.ne')⟩
      have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
        have hσn : σ 1 n = 2 * n := by
          have hdiv := hperf.1
          have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
            rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          change σ 1 (P.p ^ P.α * P.m ^ 2) = _
          rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
            sigma_prime_pow_one_eq_zpe P.hp_prime]
        have h2n : 2 * n = P.p * (2 * P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          change 2 * (P.p ^ P.α * P.m ^ 2) = _
          rw [hα1, pow_one]; ring
        have hmul : P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) := by
          calc P.p * σ 1 (P.m ^ 2) < (P.p + 1) * σ 1 (P.m ^ 2) :=
                Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self P.p) hσm_pos
            _ = σ 1 n := hmul_σ.symm
            _ = 2 * n := hσn
            _ = P.p * (2 * P.m ^ 2) := h2n
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hP₁_dvd_σm : P.p ∣ σ 1 (P.m ^ 2) := by
        have h := P.hsigma_m; rw [hα1, pow_one] at h; exact ⟨P.s * P.u ^ 2, by rw [h]; ring⟩
      have h12_of_sq4 : P₁ ^ 2 * P₂ ^ 4 < 2 * n →
          ((P₁ * P₂ : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) := fun hsq4 ↦ by
        have hpow12 : (P₁ * P₂) ^ 12 < 72 * n ^ 5 := by
          have h3 := Nat.pow_lt_pow_left hsq4 (by decide : 3 ≠ 0)
          have h2 := Nat.pow_lt_pow_left hP₁_cube (by decide : 2 ≠ 0)
          calc (P₁ * P₂) ^ 12 = (P₁ ^ 2 * P₂ ^ 4) ^ 3 * (P₁ ^ 3) ^ 2 := by ring
            _ < (2 * n) ^ 3 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h3 h2
            _ = 72 * n ^ 5 := by ring
        have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 72) (by decide : 0 < 12) hpow12
        calc ((P₁ * P₂ : ℕ) : ℝ) ≤ (72 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12) := by simpa using h1
          _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
              mul_le_mul (le_trans (by norm_num : (72 : ℝ) ≤ 38095) (le_max_right _ _))
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                (Real.rpow_nonneg hn_pos.le _) hC_pos.le
      rcases (by omega : 2 ≤ P.m.factorization P₂ ∨ P.m.factorization P₂ = 1) with he2_ge2 | he2_eq1
      · -- Subcase 3A: `2 ≤ P.m.factorization P₂`.
        set e₂ := P.m.factorization P₂
        set b := P.m / P₂ ^ e₂
        have hP₂e_dvd : P₂ ^ e₂ ∣ P.m := Nat.ordProj_dvd P.m P₂
        have hm_eq : P.m = P₂ ^ e₂ * b := (Nat.mul_div_cancel' hP₂e_dvd).symm
        have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos hP₂e_dvd) (pow_pos hP₂_pr.pos e₂)
        have hcop_P2b : Nat.Coprime P₂ b := by
          refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
          have h1 : P₂ ^ (e₂ + 1) ∣ P.m := by rw [hm_eq, pow_succ]; exact mul_dvd_mul_left _ hd
          have hle : e₂ + 1 ≤ e₂ := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h1
          omega
        have hσ_split : σ 1 (P.m ^ 2) = σ 1 (P₂ ^ (2 * e₂)) * σ 1 (b ^ 2) := by
          rw [hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2,
            isMultiplicative_sigma.map_mul_of_coprime ((hcop_P2b.pow_left (2 * e₂)).pow_right 2)]
        have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
          have hσb_pos : 0 < σ 1 (b ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
          have hmul : P₂ ^ (2 * e₂) * σ 1 (b ^ 2) < P₂ ^ (2 * e₂) * (2 * b ^ 2) := by
            calc P₂ ^ (2 * e₂) * σ 1 (b ^ 2) < σ 1 (P₂ ^ (2 * e₂)) * σ 1 (b ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right (prime_pow_lt_sigma_zpe hP₂_pr (by omega)) hσb_pos
              _ = σ 1 (P.m ^ 2) := hσ_split.symm
              _ < 2 * P.m ^ 2 := hσm_lt
              _ = P₂ ^ (2 * e₂) * (2 * b ^ 2) := by rw [hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        by_cases hp_dvd_P2 : P.p ∣ σ 1 (P₂ ^ (2 * e₂))
        · rcases (by omega : e₂ = 2 ∨ 3 ≤ e₂) with he2_2 | he2_3
          · -- Subcase 3A-iii: `e₂ = 2` and `P.p ∣ Φ₅(P₂)`.
            have he2_2' : P.m.factorization P₂ = 2 := he2_2
            have hσ4 : σ 1 (P₂ ^ (2 * P.m.factorization P₂)) = P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := by
              rw [he2_2']; exact sigma_prime_pow_four_eq_zpe hP₂_pr
            have hp_dvd4 : P.p ∣ P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := hσ4 ▸ hp_dvd_P2
            obtain ⟨hf_le1, hf1_imp, hf0_imp⟩ :=
              alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hP₂_m he2_2' hp_dvd4
            rcases (by omega : ((P.p + 1) / 2).factorization P₂ = 1 ∨
                ((P.p + 1) / 2).factorization P₂ = 0) with hf1 | hf0
            · -- `f = 1`: `P₁ ^ 10 < 8 * n ^ 3` (`3/10`) and `P₂ ^ 8 < 2 * n` (`1/8`) ⇒ `17/40 < 8/17`.
              have hp10 : P₁ ^ 10 < 8 * n ^ 3 := by
                rw [hP₁_p]
                have h := hf1_imp hf1
                have hrhs : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
                rwa [hrhs] at h
              have hP₂_8 : P₂ ^ 8 < 2 * n ^ 1 := by
                obtain ⟨_, _, _, _, _, _, _, hσq_raw, hk1_raw, _, hcop_qk_raw,
                  _, _, hd_eq_raw, hm2_hd, h2n_raw⟩ :=
                  alpha_one_euler_gen_of_prime hodd hperf P hα1 hP₂_m hp_dvd_P2
                set h := (P.p + 1) / 2
                have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
                have hP2_dvd_h : P₂ ∣ h :=
                  (hP₂_pr.dvd_iff_one_le_factorization hh_pos.ne').mpr (by change 1 ≤ h.factorization P₂; omega)
                have hP22_ndvd_h : ¬ (P₂ ^ 2 ∣ h) := fun hd ↦ by
                  have hle : 2 ≤ h.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hd
                  omega
                set g := (P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1) / P.p
                have hgp : g * P.p = P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := by
                  have h1 := hσq_raw; rw [hσ4] at h1; exact h1.symm
                have hg1 : 1 ≤ g := by dsimp only [g]; rw [← hσ4]; exact hk1_raw
                have hcop_P2g : Nat.Coprime P₂ g := by dsimp only [g]; rw [← hσ4]; exact hcop_qk_raw
                have hd_eq : P.index = g * σ 1 (b ^ 2) := by
                  dsimp only [g, b]; rw [← hσ4]; exact hd_eq_raw
                have h2n_d : 2 * n = P.p * (P.p + 1) * P.index := by
                  rw [hd_eq]; dsimp only [g, b]; rw [← hσ4, ← mul_assoc]; exact h2n_raw
                have hP23_dvd_d : P₂ ^ 3 ∣ P.index := by
                  obtain ⟨h', hh'⟩ := hP2_dvd_h
                  have hnd : ¬ (P₂ ∣ h') := fun hd ↦ hP22_ndvd_h (by rw [hh', sq]; exact mul_dvd_mul_left P₂ hd)
                  have h4 : P₂ ^ 4 ∣ h * P.index := by
                    rw [← hm2_hd, hm_eq, he2_2]; exact ⟨b ^ 2, by ring⟩
                  have h1 : P₂ * P₂ ^ 3 ∣ P₂ * (h' * P.index) := by
                    rw [show P₂ * P₂ ^ 3 = P₂ ^ 4 by ring, ← mul_assoc, ← hh']; exact h4
                  exact ((hP₂_pr.coprime_iff_not_dvd.mpr hnd).pow_left 3).dvd_of_dvd_mul_left
                    ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1)
                have hP23g_le : P₂ ^ 3 * g ≤ P.index :=
                  Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
                    ((hcop_P2g.pow_left 3).mul_dvd_of_dvd_of_dvd hP23_dvd_d ⟨_, hd_eq⟩)
                rw [pow_one, h2n_d]
                calc P₂ ^ 8 = P₂ * P₂ ^ 4 * P₂ ^ 3 := by ring
                  _ < P.p * (g * P.p) * P₂ ^ 3 :=
                      Nat.mul_lt_mul_of_pos_right
                        (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by rw [hgp]; omega))
                        (pow_pos hP₂_pr.pos 3)
                  _ = P.p * P.p * (P₂ ^ 3 * g) := by ring
                  _ < P.p * (P.p + 1) * (P₂ ^ 3 * g) :=
                      Nat.mul_lt_mul_of_pos_right
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos)
                        (Nat.mul_pos (pow_pos hP₂_pr.pos 3) hg1)
                  _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hP23g_le
              have hP₁_r : (P₁ : ℝ) ≤ (8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by
                simpa only [Nat.cast_ofNat] using
                  nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 8) (by decide : 0 < 10) hp10
              have hP₂_r8 : (P₂ : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
                simpa only [Nat.cast_ofNat, Nat.cast_one] using
                  nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 2) (by decide : 0 < 8) hP₂_8
              rw [Nat.cast_mul]
              calc (P₁ : ℝ) * (P₂ : ℝ)
                    ≤ ((8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10)) * ((2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 8)) :=
                      mul_le_mul hP₁_r hP₂_r8 (Nat.cast_nonneg P₂) (by positivity)
                _ = (16 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
                _ = (16 : ℝ) * (n : ℝ) ^ ((17 : ℝ) / 40) := by
                      rw [← Real.rpow_add hn_pos]; congr 2; norm_num
                _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
                      mul_le_mul (le_trans (by norm_num : (16 : ℝ) ≤ 38095) (le_max_right _ _))
                        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                        (Real.rpow_nonneg hn_pos.le _) hC_pos.le
            · -- `f = 0`: `P₂ ^ 4 ∣ σ 1 (b ^ 2)` ⇒ `P₁ ^ 2 * P₂ ^ 4 < 2 * n` (`5/12 < 8/17`).
              obtain ⟨_, _, _, _, _, _, _, _, hk1_raw, _, hcop_qk_raw, _, _, hd_eq_raw, hm2_hd, h2n_raw⟩ :=
                alpha_one_euler_gen_of_prime hodd hperf P hα1 hP₂_m hp_dvd_P2
              set h := (P.p + 1) / 2
              have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
              have hP2_ndvd_h : ¬ (P₂ ∣ h) := fun hd ↦ by
                have hle : 1 ≤ h.factorization P₂ := (hP₂_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
                omega
              set g := (P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1) / P.p
              have hg1 : 1 ≤ g := by dsimp only [g]; rw [← hσ4]; exact hk1_raw
              have hcop_P2g : Nat.Coprime P₂ g := by dsimp only [g]; rw [← hσ4]; exact hcop_qk_raw
              have hd_eq : P.index = g * σ 1 (b ^ 2) := by
                dsimp only [g, b]; rw [← hσ4]; exact hd_eq_raw
              have hP24_dvd_σb : P₂ ^ 4 ∣ σ 1 (b ^ 2) := by
                have h1 : P₂ ^ 4 ∣ h * (g * σ 1 (b ^ 2)) := by
                  rw [← hd_eq, ← hm2_hd, hm_eq, he2_2]; exact ⟨b ^ 2, by ring⟩
                have hcop : Nat.Coprime (P₂ ^ 4) (h * g) :=
                  ((hP₂_pr.coprime_iff_not_dvd.mpr hP2_ndvd_h).mul_right hcop_P2g).pow_left 4
                exact hcop.dvd_of_dvd_mul_left (by convert h1 using 1; ring)
              have hσb_pos : 0 < σ 1 (b ^ 2) := by
                rw [sigma_one_apply]
                exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
                  ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
              have hσb_ge : P₂ ^ 4 ≤ σ 1 (b ^ 2) := Nat.le_of_dvd hσb_pos hP24_dvd_σb
              have h2n_eq : 2 * n = P.p * (P.p + 1) * g * σ 1 (b ^ 2) := by
                dsimp only [g, b]; rw [← hσ4]; exact h2n_raw
              have hsq4 : P₁ ^ 2 * P₂ ^ 4 < 2 * n := by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 4 = P.p * P.p * 1 * P₂ ^ 4 := by ring
                  _ < P.p * (P.p + 1) * g * σ 1 (b ^ 2) :=
                      Nat.mul_lt_mul_of_lt_of_le
                        (Nat.mul_lt_mul_of_lt_of_le
                          (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos)
                          hg1 hg1)
                        hσb_ge hσb_pos
              exact h12_of_sq4 hsq4
          · -- Subcase 3A-ii: `3 ≤ e₂` and `P.p ∣ σ 1 (P₂ ^ (2 * e₂))`: `9/29 + 1/7 = 92/203 < 8/17`.
            have hP₁_r := h_e3 n P₂ hodd hperf P hα1 hP₂_m hp_dvd_P2 he2_3
            have hP₂_7 : P₂ ^ 7 < 1 * n ^ 1 := by
              rw [one_mul, pow_one]
              have h2e : 6 ≤ 2 * e₂ := by omega
              calc P₂ ^ 7 = P₂ * P₂ ^ 6 * 1 := by ring
                _ < P.p * P₂ ^ (2 * e₂) * b ^ 2 :=
                    Nat.mul_lt_mul_of_lt_of_le
                      (Nat.mul_lt_mul_of_lt_of_le (by omega)
                        (Nat.pow_le_pow_right hP₂_pr.pos h2e) (pow_pos hP₂_pr.pos (2 * e₂)))
                      (pow_pos hb_pos 2) (pow_pos hb_pos 2)
                _ = P.p ^ P.α * P.m ^ 2 := by rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
                _ = n := P.hn_eq.symm
            have hP₂_r7 : (P₂ : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 7) := by
              simpa only [Nat.cast_one, Nat.cast_ofNat] using
                nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 le_rfl (by decide : 0 < 7) hP₂_7
            rw [Nat.cast_mul]
            calc (P₁ : ℝ) * (P₂ : ℝ)
                  ≤ (C_e3 * (n : ℝ) ^ ((9 : ℝ) / 29)) * ((1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 7)) :=
                    mul_le_mul hP₁_r hP₂_r7 (Nat.cast_nonneg P₂) (by positivity)
              _ = C_e3 * ((n : ℝ) ^ ((9 : ℝ) / 29) * (n : ℝ) ^ ((1 : ℝ) / 7)) := by ring
              _ = C_e3 * (n : ℝ) ^ ((92 : ℝ) / 203) := by
                    rw [← Real.rpow_add hn_pos]; congr 2; norm_num
              _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
                    mul_le_mul (le_trans (le_max_left C_e3 C_iii2a) (le_max_left _ _))
                      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                      (Real.rpow_nonneg hn_pos.le _) hC_pos.le
        · -- Subcase 3A-i: `¬ (P.p ∣ σ 1 (P₂ ^ (2 * e₂)))` ⇒ `P₁ ^ 2 * P₂ ^ 4 < 2 * n` (`5/12 < 8/17`).
          have hp_dvd_σb : P.p ∣ σ 1 (b ^ 2) := by
            rw [hσ_split] at hP₁_dvd_σm
            exact (P.hp_prime.dvd_mul.mp hP₁_dvd_σm).resolve_left hp_dvd_P2
          have hp_lt_2b2 : P.p < 2 * b ^ 2 := by
            have hσb_pos : 0 < σ 1 (b ^ 2) := by
              rw [sigma_one_apply]
              exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
                ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
            exact lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hp_dvd_σb) hσb_lt
          have hsq4 : P₁ ^ 2 * P₂ ^ 4 < 2 * n := by
            rw [hP₁_p]
            have h2e : 4 ≤ 2 * e₂ := by omega
            calc P.p ^ 2 * P₂ ^ 4 = P.p * P₂ ^ 4 * P.p := by ring
              _ < P.p * P₂ ^ (2 * e₂) * (2 * b ^ 2) :=
                  Nat.mul_lt_mul_of_le_of_lt
                    (Nat.mul_le_mul_left P.p (Nat.pow_le_pow_right hP₂_pr.pos h2e))
                    hp_lt_2b2 (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos (2 * e₂)))
              _ = 2 * (P.p ^ P.α * P.m ^ 2) := by rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
              _ = 2 * n := by conv_rhs => rw [P.hn_eq]
          exact h12_of_sq4 hsq4
      · -- Subcase 3B: `P.m.factorization P₂ = 1`.
        by_cases hIII1 : P.p ∣ P₂ ^ 2 + P₂ + 1
        · -- Regime III-1: Block 1 (`TP-U2`) gives `(P₁ * P₂) ^ 13 < 38095 * n ^ 6` (`6/13 < 8/17`).
          have h13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
            hodd hperf P hα1 hP₂_m he2_eq1 hIII1).2.2.2.1
          rw [← hP₁_p] at h13
          have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 38095) (by decide : 0 < 13) h13
          calc ((P₁ * P₂ : ℕ) : ℝ) ≤ (38095 : ℝ) * (n : ℝ) ^ ((6 : ℝ) / 13) := by simpa using h1
            _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
                mul_le_mul (le_max_right _ _)
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                  (Real.rpow_nonneg hn_pos.le _) hC_pos.le
        · -- Regime III-2: `¬ (P.p ∣ P₂ ^ 2 + P₂ + 1)`.
          set h := (P.p + 1) / 2
          by_cases hP₂2_h : P₂ ^ 2 ∣ h
          · -- Regime III-2a: `P₂ ^ 2 ∣ h`.
            have hbd := regime_iii2a_eight_seventeenths_zpe hCe3_pos h_e3 hodd hperf P hα1 hP₁_p
              hP₂_m hP₂_17 he2_eq1 (hP₁_p ▸ hP₁_cube) hIII1 hP₂2_h
            exact le_trans hbd (mul_le_mul_of_nonneg_right
              (le_trans (le_max_right C_e3 C_iii2a) (le_max_left _ _))
              (Real.rpow_nonneg hn_pos.le _))
          · -- Regimes III-2b & III-2c.
            set b := P.m / P₂
            have hm_eq : P.m = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
            have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_pr.pos
            have hcop_P2b : Nat.Coprime P₂ b := by
              refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
              have h2 : P₂ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₂ hd
              have hle : 2 ≤ P.m.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
            have hσ_split : σ 1 (P.m ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by
              rw [hm_eq, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_P2b.pow 2 2),
                sigma_prime_pow_two_eq_zpe hP₂_pr]
            have hP₁_dvd_σb : P.p ∣ σ 1 (b ^ 2) := by
              rw [hσ_split] at hP₁_dvd_σm
              exact (P.hp_prime.dvd_mul.mp hP₁_dvd_σm).resolve_left hIII1
            have hσb_pos : 0 < σ 1 (b ^ 2) := by
              rw [sigma_one_apply]
              exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
                ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
            have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
              have hmul : P₂ ^ 2 * σ 1 (b ^ 2) < P₂ ^ 2 * (2 * b ^ 2) := by
                calc P₂ ^ 2 * σ 1 (b ^ 2) < (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_right (by omega) hσb_pos
                  _ = σ 1 (P.m ^ 2) := hσ_split.symm
                  _ < 2 * P.m ^ 2 := hσm_lt
                  _ = P₂ ^ 2 * (2 * b ^ 2) := by rw [hm_eq]; ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have h2h : 2 * h = P.p + 1 := by
              have hodd_p : Odd P.p := by have := P.hp4; rw [Nat.odd_iff]; omega
              rcases hodd_p with ⟨u, hu⟩; dsimp only [h]; omega
            have hbal : h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P.p * P₂ ^ 2 * b ^ 2 := by
              have hσn : σ 1 n = 2 * n := by
                have hdiv := hperf.1
                have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
                  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
                omega
              have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
                conv_lhs => rw [P.hn_eq]
                change σ 1 (P.p ^ P.α * P.m ^ 2) = _
                rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
                  sigma_prime_pow_one_eq_zpe P.hp_prime]
              have h2n : 2 * n = 2 * (P.p * P₂ ^ 2 * b ^ 2) := by
                conv_lhs => rw [P.hn_eq]
                change 2 * (P.p ^ P.α * P.m ^ 2) = _
                rw [hα1, pow_one, hm_eq]; ring
              have hmul2 : 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = 2 * (P.p * P₂ ^ 2 * b ^ 2) := by
                calc 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                      = (2 * h) * ((P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) := by ring
                  _ = (P.p + 1) * σ 1 (P.m ^ 2) := by rw [h2h, hσ_split]
                  _ = σ 1 n := hmul_σ.symm
                  _ = 2 * n := hσn
                  _ = 2 * (P.p * P₂ ^ 2 * b ^ 2) := h2n
              exact Nat.mul_left_cancel (by decide) hmul2
            have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
              refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
              have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
              exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
            have hcop_P1P2 : Nat.Coprime P.p P₂ :=
              (Nat.coprime_primes P.hp_prime hP₂_pr).mpr (by omega)
            have h2n_eq : 2 * n = P.p * P₂ ^ 2 * (2 * b ^ 2) := by
              conv_lhs => rw [P.hn_eq]
              change 2 * (P.p ^ P.α * P.m ^ 2) = _
              rw [hα1, pow_one, hm_eq]; ring
            by_cases hP₂_h : P₂ ∣ h
            · -- Regime III-2b: `P₂ ∥ h` ⇒ `P₁ ^ 2 * P₂ ^ 3 < 2 * n` ⇒ `(P₁ * P₂) ^ 9 < 24 * n ^ 4`.
              obtain ⟨w, hw⟩ := hP₂_h
              have hP₂_ndvd_w : ¬ (P₂ ∣ w) := fun hd ↦ hP₂2_h (by rw [hw, sq]; exact mul_dvd_mul_left P₂ hd)
              have hbal' : w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P.p * P₂ * b ^ 2 := by
                have hmul : P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = P₂ * (P.p * P₂ * b ^ 2) := by
                  calc P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                        = (P₂ * w) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
                    _ = P.p * P₂ ^ 2 * b ^ 2 := by rw [← hw, hbal]
                    _ = P₂ * (P.p * P₂ * b ^ 2) := by ring
                exact Nat.mul_left_cancel hP₂_pr.pos hmul
              have hP₂_dvd_σb : P₂ ∣ σ 1 (b ^ 2) :=
                ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_w).mul_right hcop_P2_sum).dvd_of_dvd_mul_left
                  ⟨P.p * b ^ 2, by linarith⟩
              have hP₁P₂_lt : P.p * P₂ < 2 * b ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd hσb_pos
                  (hcop_P1P2.mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂_dvd_σb)) hσb_lt
              have hbase : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 3 = P.p * P₂ ^ 2 * (P.p * P₂) := by ring
                  _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hP₁P₂_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2))
              have hpow9 : (P₁ * P₂) ^ 9 < 24 * n ^ 4 := by
                have h3 := Nat.pow_lt_pow_left hbase (by decide : 3 ≠ 0)
                calc (P₁ * P₂) ^ 9 = (P₁ ^ 2 * P₂ ^ 3) ^ 3 * P₁ ^ 3 := by ring
                  _ < (2 * n) ^ 3 * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3 hP₁_cube
                  _ = 24 * n ^ 4 := by ring
              have h1 := nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 (by decide : 1 ≤ 24) (by decide : 0 < 9) hpow9
              calc ((P₁ * P₂ : ℕ) : ℝ) ≤ (24 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 9) := by simpa using h1
                _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
                    mul_le_mul (le_trans (by norm_num : (24 : ℝ) ≤ 38095) (le_max_right _ _))
                      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                      (Real.rpow_nonneg hn_pos.le _) hC_pos.le
            · -- Regime III-2c: `¬ (P₂ ∣ h)` ⇒ `P₁ ^ 2 * P₂ ^ 4 < 2 * n` (`5/12 < 8/17`).
              have hP₂2_dvd_σb : P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
                (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_h).mul_right hcop_P2_sum).pow_left 2).dvd_of_dvd_mul_left
                  ⟨P.p * b ^ 2, by linarith⟩
              have hP₁P₂2_lt : P.p * P₂ ^ 2 < 2 * b ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd hσb_pos
                  ((hcop_P1P2.pow_right 2).mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂2_dvd_σb)) hσb_lt
              have hsq4 : P₁ ^ 2 * P₂ ^ 4 < 2 * n := by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 4 = P.p * P₂ ^ 2 * (P.p * P₂ ^ 2) := by ring
                  _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hP₁P₂2_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2))
              exact h12_of_sq4 hsq4
  · -- Case 1: `P₁ ≠ P.p`: `1/4 + 2/11 = 19/44 < 8/17`.
    have hP₁_4 : P₁ ^ 4 < 1 * n ^ 1 := by
      simpa only [one_mul, pow_one] using
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p
    have hP₁_r : (P₁ : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using
        nat_pow_lt_mul_pow_imp_rpow_zpe hperf.2 le_rfl (by decide : 0 < 4) hP₁_4
    rw [Nat.cast_mul]
    calc (P₁ : ℝ) * (P₂ : ℝ)
          ≤ ((1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) * ((1000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 11)) :=
            mul_le_mul hP₁_r hP₂_r (Nat.cast_nonneg P₂) (by positivity)
      _ = (1000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 11)) := by ring
      _ = (1000 : ℝ) * (n : ℝ) ^ ((19 : ℝ) / 44) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ C * (n : ℝ) ^ ((8 : ℝ) / 17) :=
            mul_le_mul (le_trans (by norm_num : (1000 : ℝ) ≤ 38095) (le_max_right _ _))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le

/-- **Anti-spoof filter on Descartes' spoof (`N = 198585576189 = 3²·7²·11²·13²·19²·61`)**:
verifies `¬ Nat.Perfect N`, `22021 = 19 ^ 2 * 61`, `P₁(N) ^ 13 < 6561 * N ^ 4`, and
`P₂(N) ^ 11 < 1000 * N ^ 2`. -/
theorem descartesSpoof_top_prime_e0_two_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧
    (nthLargestPrimeFactor N 1) ^ 13 < 6561 * N ^ 4 ∧
    (nthLargestPrimeFactor N 2) ^ 11 < 1000 * N ^ 2 := by
  intro N
  have hfilter := descartesSpoof_second_prime_and_top_k_filter
  have hval : (spoofValue descartesSpoof).natAbs = N := hfilter.1
  have hnp : ¬ Nat.Perfect N := hval ▸ descartesSpoof_true_radical_eq_and_not_perfect.2
  have hP1 : nthLargestPrimeFactor N 1 = 61 := hval ▸ hfilter.2.1
  have hP2 : nthLargestPrimeFactor N 2 = 19 := hval ▸ hfilter.2.2.1
  refine ⟨hnp, by norm_num, ?_, ?_⟩
  · rw [hP1]; norm_num [N]
  · rw [hP2]; norm_num [N]

end Strategy.Proofs
