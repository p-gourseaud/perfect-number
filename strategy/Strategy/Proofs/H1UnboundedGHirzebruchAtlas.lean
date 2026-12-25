module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.FourTermMinimalExceptionTopPrime
import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Unbounded-`g` `H1` Hirzebruch & Minimal-4-Term Atlas (`e₀ ≥ 2`, All `f ≥ 0`)

- **Block 1 (`hirzebruch_h1_m_lower_bound_all_f`)**: `m`-lower bounds for all `e₀ ≥ 2`, all `g ≥ 1`, all `f ≥ 0`.
- **Block 2 (`hirzebruch_h1_unbounded_g_radical_atlas_all_f`, `hirzebruch_h1_named_radical_exponents`)**:
  zero-`Poly`, all-`f ≥ 0` radical atlas `rad(n) ≤ C * n ^ (2e₀/(4e₀ - 1) + ε)` (`4/7, 6/11, 8/15, 10/19`).
- **Block 3 (`hirzebruch_h1_unbounded_g_euler_prime_atlas`, `four_term_minimal_exception_h1_unbounded_g_atlas`)**:
  zero-`Poly` Euler-prime atlas `p ≤ C * n ^ (e₀/(4e₀ - 1) + ε)` and joint single-curve `M4` atlas.
- **Block 4 (`h1_unbounded_g_atlas_convergence_and_descartes_filter`)**: convergence gap & anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Arithmetic, Radical & Unified `rpow` Helpers (`_h1`) -/

private theorem m_pos_h1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem p_add_one_eq_h1 {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h1 := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1

private theorem q0_ge_three_h1 {n q₀ : ℕ} (P : OddPerfectParams n) (hα : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) : 3 ≤ q₀ := by
  have hodd_dvd : ∀ {a b : ℕ}, Odd b → a ∣ b → Odd a := fun hb hab ↦
    (Nat.even_or_odd _).resolve_left fun ha ↦
      (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  have hσ_odd : Odd (σ 1 (P.m ^ 2)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 (m_pos_h1 P).ne'), Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun r hr ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hrp := Nat.prime_of_mem_primeFactors hr
    rcases hrp.eq_two_or_odd with rfl | hodd
    · have := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two (2 * P.m.factorization 2)
      have : 2 ∣ 2 ^ (2 * P.m.factorization 2 + 1) := dvd_pow_self 2 (by omega)
      exact Nat.odd_iff.mpr (by omega)
    · rw [sigma_one_prime_pow hrp, Nat.odd_iff, Finset.sum_nat_mod,
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.pow_mod, hodd, one_pow],
        Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  have hsu : Odd (P.s * P.u ^ 2) := hodd_dvd hσ_odd (by rw [P.hsigma_m]; exact ⟨P.p ^ P.α, by ring⟩)
  have hv : Odd P.v := by
    have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by rw [p_add_one_eq_h1 P hα]; ring
    have := P.hp4
    exact hodd_dvd (Nat.odd_iff.mpr (by omega : (P.s * P.v ^ 2) % 2 = 1))
      (dvd_mul_of_dvd_right (dvd_pow_self P.v (by decide)) P.s)
  have hodd := hodd_dvd (((hodd_dvd hsu (dvd_mul_right P.s _)).mul
    (hodd_dvd hsu (dvd_mul_of_dvd_right (dvd_pow_self P.u (by decide)) P.s))).mul hv)
    (Nat.dvd_of_mem_primeFactors hq₀)
  have := (Nat.prime_of_mem_primeFactors hq₀).two_le; have := Nat.odd_iff.mp hodd; omega

private theorem radical_dvd_self_h1 {m : ℕ} (hm : m ≠ 0) : radical m ∣ m := by
  unfold radical
  calc ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ 1 := by simp only [pow_one]
    _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
        pow_dvd_pow p (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
    _ = m := Nat.prod_factorization_pow_eq_self hm

private theorem radical_le_of_prime_dvd_h1 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩)
    (radical_dvd_self_h1 hM.ne'))

private theorem dvd_m_div_q0_pow_h1 {m q₀ e₀ k r : ℕ} (hq : q₀.Prime) (hr : r.Prime)
    (hk : k ≤ e₀) (hqe : q₀ ^ e₀ ∣ m) (hrm : r ∣ m) (hlt : r = q₀ → k < e₀) : r ∣ m / q₀ ^ k := by
  have hk_dvd : q₀ ^ k ∣ m := dvd_trans (pow_dvd_pow q₀ hk) hqe
  by_cases hrq : r = q₀
  · rw [hrq]; have := hlt hrq
    exact (mul_dvd_mul_iff_left (pow_ne_zero k hq.ne_zero)).mp
      (by rw [← pow_succ, Nat.mul_div_cancel' hk_dvd]; exact dvd_trans (pow_dvd_pow q₀ (by omega)) hqe)
  · rw [← Nat.mul_div_cancel' hk_dvd] at hrm
    exact (((Nat.coprime_primes hr hq).mpr hrq).pow_right k).dvd_of_dvd_mul_left hrm

private theorem opn_pivot_data_h1 {n q₀ e₀ : ℕ} (P : OddPerfectParams n) (hα : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (he₀ : P.m.factorization q₀ = e₀) (h2 : 2 ≤ e₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * e₀))) :
    let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
    q₀.Prime ∧ 0 < g ∧ g * P.p ≤ 2 * q₀ ^ (2 * e₀) ∧ n = P.p * P.m ^ 2 ∧ 0 < n ∧
      q₀ ^ (2 * e₀) ≤ n ∧ q₀ ^ (e₀ - 1) * radical n ≤ P.p * P.m := by
  intro g
  have hqp := Nat.prime_of_mem_primeFactors hq₀
  have hgp : g * P.p = σ 1 (q₀ ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := sigma_one_prime_pow hqp (2 * e₀) ▸
    Finset.sum_pos (fun i _ ↦ pow_pos hqp.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hgp; exact hσ_pos.ne' hgp.symm
  have hσ_lt : σ 1 (q₀ ^ (2 * e₀)) < 2 * q₀ ^ (2 * e₀) := by
    have := one_add_pred_mul_sigma_one_prime_pow hqp (2 * e₀); have := hqp.two_le
    exact Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) (calc (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) < q₀ ^ (2 * e₀ + 1) := by omega
      _ = q₀ * q₀ ^ (2 * e₀) := pow_succ' q₀ _
      _ ≤ ((q₀ - 1) * 2) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ (by omega)
      _ = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by ring)
  have hn_eq : n = P.p * P.m ^ 2 := by conv_lhs => rw [P.hn_eq]; rw [hα, pow_one]
  have hqe : q₀ ^ e₀ ∣ P.m := he₀ ▸ Nat.ordProj_dvd P.m q₀
  have hqem1 : q₀ ^ (e₀ - 1) ∣ P.m := dvd_trans (pow_dvd_pow q₀ (by omega)) hqe
  have hrad_le : radical n ≤ P.p * (P.m / q₀ ^ (e₀ - 1)) := radical_le_of_prime_dvd_h1
    (Nat.mul_pos P.hp_prime.pos (Nat.div_pos (Nat.le_of_dvd (m_pos_h1 P) hqem1) (pow_pos hqp.pos _)))
    fun r hr hrn ↦ (hr.dvd_mul.mp (hn_eq ▸ hrn)).elim (fun h ↦ dvd_mul_of_dvd_left h _)
      fun h ↦ dvd_mul_of_dvd_right (dvd_m_div_q0_pow_h1 hqp hr (by omega) hqe (hr.dvd_of_dvd_pow h) (fun _ ↦ by omega)) _
  exact ⟨hqp, hg_pos, hgp ▸ hσ_lt.le, hn_eq, hn_eq ▸ Nat.mul_pos P.hp_prime.pos (pow_pos (m_pos_h1 P) 2),
    by rw [hn_eq, show q₀ ^ (2 * e₀) = (q₀ ^ e₀) ^ 2 by rw [← pow_mul, mul_comm]]
       exact (Nat.pow_le_pow_left (Nat.le_of_dvd (m_pos_h1 P) hqe) 2).trans (Nat.le_mul_of_pos_left _ P.hp_prime.pos),
    by calc q₀ ^ (e₀ - 1) * radical n ≤ q₀ ^ (e₀ - 1) * (P.p * (P.m / q₀ ^ (e₀ - 1))) := Nat.mul_le_mul_left _ hrad_le
        _ = P.p * (q₀ ^ (e₀ - 1) * (P.m / q₀ ^ (e₀ - 1))) := by ring
        _ = P.p * P.m := by rw [Nat.mul_div_cancel' hqem1]⟩

private theorem rpow_root_le_h1 {x K n a b : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (ha : 0 < a) (h : x ^ a ≤ K * n ^ b) : x ≤ K ^ (1 / a) * n ^ (b * (1 / a)) := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hx a) h (one_div_nonneg.mpr ha.le)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel ha.ne', Real.rpow_one,
    Real.mul_rpow hK (Real.rpow_nonneg hn b), ← Real.rpow_mul hn] at hr

private theorem mul_one_div_le_div_add_h1 {x y a b δ : ℝ} (hy : 0 < y) (hb : 0 < b)
    (h : x * b ≤ (a + δ * b) * y) : x * (1 / y) ≤ a / b + δ := by
  rw [mul_one_div, div_le_iff₀ hy]
  calc x = x * b / b := (mul_div_cancel_right₀ x hb.ne').symm
    _ ≤ (a + δ * b) * y / b := div_le_div_of_nonneg_right h hb.le
    _ = (a / b + δ) * y := by rw [mul_div_right_comm, add_div, mul_div_cancel_right₀ δ hb.ne']

/-- Unified `rpow` engine for the radical atlas (both Hirzebruch `δ = 0, η > 0` and `M4` `δ > 0, η = 0`). -/
private theorem rpow_radical_master_h1 {e₀ : ℕ} (he₀ : 2 ≤ e₀) (q₀ g p m n rad_n : ℝ) {K s δ η : ℝ}
    (hK : 0 < K) (hδ0 : 0 ≤ δ) (hη : 0 ≤ η) (hq₀ : 0 < q₀) (hg1 : 1 ≤ g) (hp : 0 < p) (hm : 0 < m)
    (hn1 : 1 ≤ n) (hrad_nn : 0 ≤ rad_n) (hn_eq : n = p * m ^ 2) (hrad_le : q₀ ^ (e₀ - 1) * rad_n ≤ p * m)
    (hgp_le : g * p ≤ 2 * q₀ ^ (2 * e₀)) (hq_le_n : q₀ ^ (2 * e₀) ≤ n)
    (h2s : 2 * s ≤ (1 + δ) * ((e₀ : ℝ) - 1) + 3 * (e₀ : ℝ) - 1)
    (hq_bd : q₀ ^ (3 * (e₀ : ℝ) - 1 - η) ≤ K * g ^ s * m ^ (1 + δ)) :
    rad_n ≤ (K ^ 2 * (2 : ℝ) ^ ((1 + δ) * ((e₀ : ℝ) - 1) + 3 * (e₀ : ℝ) - 1)) ^
        (1 / (2 * (1 + δ) * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2)) *
      n ^ ((2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + δ +
        η / ((e₀ : ℝ) * (2 * (1 + δ) * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2))) := by
  set c : ℝ := 1 + δ; set B : ℝ := c * ((e₀ : ℝ) - 1) + 3 * (e₀ : ℝ) - 1
  set A : ℝ := 2 * c * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2; set E : ℝ := A - B
  have he2r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have h4e_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 1 := by linarith
  have hA_pos : 0 < A := by dsimp only [A, c]; nlinarith
  have hB_pos : 0 < B := by dsimp only [B, c]; nlinarith
  have hg : 0 < g := lt_of_lt_of_le zero_lt_one hg1; have hn : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have h1 : rad_n ^ A * q₀ ^ (A * ((e₀ : ℝ) - 1)) ≤ p ^ A * m ^ A := by
    have h := Real.rpow_le_rpow (by positivity) hrad_le hA_pos.le
    rwa [Real.mul_rpow (by positivity) hrad_nn, ← Real.rpow_natCast q₀ (e₀ - 1), ← Real.rpow_mul hq₀.le,
      Nat.cast_sub (by omega), Nat.cast_one, mul_comm ((e₀ : ℝ) - 1) A, Real.mul_rpow hp.le hm.le, mul_comm (q₀ ^ _)] at h
  have h2 : q₀ ^ (2 * (3 * (e₀ : ℝ) - 1 - η)) ≤ K ^ 2 * g ^ (2 * s) * m ^ (2 * c) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hq₀.le _) hq_bd 2
    rw [← Real.rpow_natCast (q₀ ^ _) 2, ← Real.rpow_mul hq₀.le, mul_pow, mul_pow, ← Real.rpow_natCast (g ^ _) 2,
      ← Real.rpow_mul hg.le, ← Real.rpow_natCast (m ^ _) 2, ← Real.rpow_mul hm.le] at h
    simpa only [Nat.cast_ofNat, mul_comm _ (2 : ℝ)] using h
  have h3 : q₀ ^ (2 * η) ≤ n ^ (η / (e₀ : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hq_le_n (by positivity : 0 ≤ η / (e₀ : ℝ))
    rw [← Real.rpow_natCast q₀ (2 * e₀), ← Real.rpow_mul hq₀.le] at h
    rwa [show ((2 * e₀ : ℕ) : ℝ) * (η / (e₀ : ℝ)) = 2 * η by
      push_cast; rw [mul_assoc, mul_div_cancel₀ _ (by linarith : (e₀ : ℝ) ≠ 0)]] at h
  have h4 : (g * p) ^ B ≤ (2 : ℝ) ^ B * q₀ ^ (2 * (e₀ : ℝ) * B) :=
    calc (g * p) ^ B ≤ (2 * q₀ ^ (2 * e₀)) ^ B := Real.rpow_le_rpow (by positivity) hgp_le hB_pos.le
      _ = (2 : ℝ) ^ B * q₀ ^ (2 * (e₀ : ℝ) * B) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast q₀ (2 * e₀), ← Real.rpow_mul hq₀.le]; push_cast; rfl
  have hradA_mul : rad_n ^ A * q₀ ^ (2 * (e₀ : ℝ) * B) ≤
      ((K ^ 2 * (2 : ℝ) ^ B) * n ^ (E + η / (e₀ : ℝ))) * q₀ ^ (2 * (e₀ : ℝ) * B) :=
    calc rad_n ^ A * q₀ ^ (2 * (e₀ : ℝ) * B)
        = (rad_n ^ A * q₀ ^ (A * ((e₀ : ℝ) - 1))) * q₀ ^ (2 * (3 * (e₀ : ℝ) - 1 - η)) * q₀ ^ (2 * η) * 1 := by
            rw [mul_one, mul_assoc (rad_n ^ A), mul_assoc (rad_n ^ A), ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
            congr 2; dsimp only [A, B]; ring
      _ ≤ (p ^ A * m ^ A) * (K ^ 2 * g ^ (2 * s) * m ^ (2 * c)) * n ^ (η / (e₀ : ℝ)) * g ^ (B - 2 * s) :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity))
              (Real.one_le_rpow hg1 (by linarith)) zero_le_one (by positivity)
      _ = K ^ 2 * (g * p) ^ B * n ^ (E + η / (e₀ : ℝ)) := by
            have hgB : g ^ (2 * s) * g ^ (B - 2 * s) = g ^ B := by rw [← Real.rpow_add hg]; congr 1; ring
            have hpA : p ^ B * p ^ E = p ^ A := by rw [← Real.rpow_add hp]; congr 1; dsimp only [E]; ring
            have hm2E : m ^ A * m ^ (2 * c) = m ^ (2 * E) := by rw [← Real.rpow_add hm]; congr 1; dsimp only [E, A, B]; ring
            have hnE : p ^ E * m ^ (2 * E) = n ^ E := by
              rw [hn_eq, Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le, Nat.cast_ofNat]
            rw [Real.rpow_add hn, Real.mul_rpow hg.le hp.le, ← hnE, ← hgB, ← hpA, ← hm2E]; ring
      _ ≤ ((K ^ 2 * (2 : ℝ) ^ B) * n ^ (E + η / (e₀ : ℝ))) * q₀ ^ (2 * (e₀ : ℝ) * B) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ K ^ 2))
              (Real.rpow_nonneg hn.le (E + η / (e₀ : ℝ))); linarith
  have hstep : E * (4 * (e₀ : ℝ) - 1) ≤ (2 * (e₀ : ℝ) + δ * (4 * (e₀ : ℝ) - 1)) * A := by
    have : (2 * (e₀ : ℝ) + δ * (4 * (e₀ : ℝ) - 1)) * A - E * (4 * (e₀ : ℝ) - 1) =
        δ * (32 * ((e₀ : ℝ) - 2) ^ 2 + 109 * ((e₀ : ℝ) - 2) + 93 + 2 * (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) * δ) := by
      dsimp only [E, A, B, c]; ring
    have : (0 : ℝ) ≤ (e₀ : ℝ) - 2 := by linarith
    linarith [show 0 ≤ δ * (32 * ((e₀ : ℝ) - 2) ^ 2 + 109 * ((e₀ : ℝ) - 2) + 93 + 2 * (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) * δ) by positivity]
  have hexp : (E + η / (e₀ : ℝ)) * (1 / A) ≤ (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + δ + η / ((e₀ : ℝ) * A) := by
    rw [add_mul, show η / (e₀ : ℝ) * (1 / A) = η / ((e₀ : ℝ) * A) by rw [div_mul_div_comm, mul_one]]
    linarith [mul_one_div_le_div_add_h1 hA_pos h4e_pos hstep]
  exact (rpow_root_le_h1 hrad_nn (by positivity) hn.le hA_pos (le_of_mul_le_mul_right hradA_mul
    (Real.rpow_pos_of_pos hq₀ _))).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity))

/-- Unified `rpow` engine for the Euler-prime atlas (both Hirzebruch `δ = 0, η > 0` and `M4` `δ > 0, η = 0`). -/
private theorem rpow_euler_prime_master_h1 {e₀ : ℕ} (he₀ : 2 ≤ e₀) (q₀ g p m n : ℝ) {K δ η : ℝ}
    (hK : 0 < K) (hδ0 : 0 ≤ δ) (hδq : δ ≤ 1 / 4) (hη : 0 ≤ η) (hq₀ : 0 < q₀) (hg1 : 1 ≤ g)
    (hp : 0 < p) (hm : 0 < m) (hn1 : 1 ≤ n) (hn_eq : n = p * m ^ 2)
    (hgp_le : g * p ≤ 2 * q₀ ^ (2 * e₀)) (hq_le_n : q₀ ^ (2 * e₀) ≤ n)
    (hq_bd : q₀ ^ (3 * (e₀ : ℝ) - 1 - η) ≤ K * g ^ (1 + δ) * m ^ (1 + δ)) :
    p ≤ ((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) ^ (1 / (3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * (1 + δ))) *
      n ^ ((e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + δ + η / (3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * (1 + δ))) := by
  set c : ℝ := 1 + δ; set D : ℝ := 3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * c
  have he2r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have h4e_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 1 := by linarith
  have hD_pos : 0 < D := by dsimp only [D, c]; nlinarith
  have hg : 0 < g := lt_of_lt_of_le zero_lt_one hg1; have hn : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hq_pow : q₀ ^ (2 * e₀ * (3 * e₀ - 1)) ≤ K ^ (2 * e₀) * g ^ (2 * (e₀ : ℝ) * c) * m ^ (2 * (e₀ : ℝ) * c) * n ^ η := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hq₀.le _) hq_bd (2 * e₀)
    rw [← Real.rpow_natCast (q₀ ^ _) (2 * e₀), ← Real.rpow_mul hq₀.le, mul_pow, mul_pow, ← Real.rpow_natCast (g ^ _) (2 * e₀),
      ← Real.rpow_mul hg.le, ← Real.rpow_natCast (m ^ _) (2 * e₀), ← Real.rpow_mul hm.le,
      show (1 + δ) * ((2 * e₀ : ℕ) : ℝ) = 2 * (e₀ : ℝ) * c by dsimp only [c]; push_cast; ring] at h1
    have h2 : q₀ ^ (2 * (e₀ : ℝ) * η) ≤ n ^ η := by
      have h := Real.rpow_le_rpow (by positivity) hq_le_n hη
      rw [← Real.rpow_natCast q₀ (2 * e₀), ← Real.rpow_mul hq₀.le] at h
      rwa [show ((2 * e₀ : ℕ) : ℝ) * η = 2 * (e₀ : ℝ) * η by push_cast; ring] at h
    calc q₀ ^ (2 * e₀ * (3 * e₀ - 1)) = q₀ ^ ((3 * (e₀ : ℝ) - 1 - η) * ((2 * e₀ : ℕ) : ℝ)) * q₀ ^ (2 * (e₀ : ℝ) * η) := by
            rw [← Real.rpow_add hq₀, ← Real.rpow_natCast q₀ _]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * e₀)]; ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hg_cmp : g ^ (2 * (e₀ : ℝ) * c) ≤ g ^ (3 * e₀ - 1) := by
    rw [← Real.rpow_natCast g (3 * e₀ - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hg1 (by push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * e₀)]; dsimp only [c]; nlinarith)
  have hp_base : p ^ (3 * e₀ - 1) ≤ ((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * m ^ (2 * (e₀ : ℝ) * c) * n ^ η :=
    le_of_mul_le_mul_left (calc g ^ (3 * e₀ - 1) * p ^ (3 * e₀ - 1) = (g * p) ^ (3 * e₀ - 1) := (mul_pow g p _).symm
      _ ≤ (2 * q₀ ^ (2 * e₀)) ^ (3 * e₀ - 1) := pow_le_pow_left₀ (by positivity) hgp_le _
      _ = (2 : ℝ) ^ (3 * e₀ - 1) * q₀ ^ (2 * e₀ * (3 * e₀ - 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ g ^ (2 * (e₀ : ℝ) * c) * (((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * m ^ (2 * (e₀ : ℝ) * c) * n ^ η) := by
            have := mul_le_mul_of_nonneg_left hq_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * e₀ - 1)); linarith
      _ ≤ g ^ (3 * e₀ - 1) * (((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * m ^ (2 * (e₀ : ℝ) * c) * n ^ η) :=
            mul_le_mul_of_nonneg_right hg_cmp (by positivity)) (pow_pos hg _)
  have hpD : p ^ D ≤ ((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * n ^ ((e₀ : ℝ) * c + η) := by
    have hnec : p ^ ((e₀ : ℝ) * c) * m ^ (2 * (e₀ : ℝ) * c) = n ^ ((e₀ : ℝ) * c) := by
      rw [hn_eq, Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le, Nat.cast_ofNat, mul_assoc]
    calc p ^ D = p ^ (3 * e₀ - 1) * p ^ ((e₀ : ℝ) * c) := by
          rw [Real.rpow_add hp, ← Real.rpow_natCast p (3 * e₀ - 1)]; congr 2; push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * e₀)]; ring
      _ ≤ (((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * m ^ (2 * (e₀ : ℝ) * c) * n ^ η) * p ^ ((e₀ : ℝ) * c) :=
          mul_le_mul_of_nonneg_right hp_base (by positivity)
      _ = ((2 : ℝ) ^ (3 * e₀ - 1) * K ^ (2 * e₀)) * n ^ ((e₀ : ℝ) * c + η) := by rw [Real.rpow_add hn, ← hnec]; ring
  have hstep : (e₀ : ℝ) * c * (4 * (e₀ : ℝ) - 1) ≤ ((e₀ : ℝ) + δ * (4 * (e₀ : ℝ) - 1)) * D := by
    have : ((e₀ : ℝ) + δ * (4 * (e₀ : ℝ) - 1)) * D - (e₀ : ℝ) * c * (4 * (e₀ : ℝ) - 1) =
        δ * (13 * ((e₀ : ℝ) - 2) ^ 2 + 45 * ((e₀ : ℝ) - 2) + 39 + (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) * δ) := by
      dsimp only [D, c]; ring
    have : (0 : ℝ) ≤ (e₀ : ℝ) - 2 := by linarith
    linarith [show 0 ≤ δ * (13 * ((e₀ : ℝ) - 2) ^ 2 + 45 * ((e₀ : ℝ) - 2) + 39 + (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) * δ) by positivity]
  have hexp : ((e₀ : ℝ) * c + η) * (1 / D) ≤ (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + δ + η / D := by
    rw [add_mul, mul_one_div η D]; linarith [mul_one_div_le_div_add_h1 hD_pos h4e_pos hstep]
  exact (rpow_root_le_h1 hp.le (by positivity) hn.le hD_pos hpD).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity))

/-! ### Block 1 — Exact `m`-Lower Bound for ALL `e₀ ≥ 2` and ALL `f ≥ 0` -/

/-- **Exact `m`-Lower Bound for ALL `e₀ ≥ 2` and ALL `f ≥ 0` (Unbounded `g ≥ 1`)**:
under `TruncatedVojtaSigmaSurfaceStmt`, yields for every OPN with `P.α = 1`, `P.m.factorization q₀ = e₀ ≥ 2`,
`P.p ∣ σ 1 (q₀^(2e₀))`, `g = σ 1 (q₀^(2e₀)) / P.p`:
- `f = 0`: `q₀^(3e₀ - 1 - ε) ≤ (2 C) * g * P.m`;
- `f ≥ 1`: `q₀^(3e₀ - 2 - ε) ≤ (2 C) * g * P.m ∧ q₀ ∣ g + 1 ∧ 2 q₀ ≤ 3 g`. -/
theorem hirzebruch_h1_m_lower_bound_all_f (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e₀ : ℕ) (he₀ : 2 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
        let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
        (¬ q₀ ∣ P.p + 1 → (q₀ : ℝ) ^ ((3 * e₀ : ℝ) - 1 - ε) ≤ (2 * C) * (g : ℝ) * (P.m : ℝ)) ∧
        (q₀ ∣ P.p + 1 → (q₀ : ℝ) ^ ((3 * e₀ : ℝ) - 2 - ε) ≤ (2 * C) * (g : ℝ) * (P.m : ℝ) ∧
          q₀ ∣ g + 1 ∧ 2 * q₀ ≤ 3 * g) := by
  obtain ⟨C, hC, hmaster⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hε
  refine ⟨C, hC, fun n P q₀ hα hq₀ he₀_eq hp_dvd ↦ ?_⟩
  intro g
  obtain ⟨hqp, hg_pos, _, _, _, _, _⟩ := opn_pivot_data_h1 P hα hq₀ he₀_eq he₀ hp_dvd
  have h1 := (hmaster n P q₀ hα hq₀ he₀_eq hp_dvd).1
  have hqe : q₀ ^ e₀ ∣ P.m := he₀_eq ▸ Nat.ordProj_dvd P.m q₀
  have hrad_g : (radical g : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos (radical_dvd_self_h1 hg_pos.ne')
  have hrm_p1 : ∀ r, r.Prime → r ∣ P.p + 1 → r = 2 ∨ r ∣ P.m := fun r hr hrp1 ↦ by
    rw [p_add_one_eq_h1 P hα] at hrp1
    rcases hr.dvd_mul.mp hrp1 with h2s | hv2
    · exact (hr.dvd_mul.mp h2s).imp (fun h ↦ (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
        fun hrs ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v
    · exact Or.inr (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (P.s * P.u))
  have hlift : ∀ k ≤ e₀, (∀ r, r.Prime → r ∣ P.p + 1 → r ∣ 2 * (P.m / q₀ ^ k)) →
      (q₀ : ℝ) ^ ((k : ℝ) + (2 * e₀ : ℝ) - 1 - ε) ≤ (2 * C) * (g : ℝ) * (P.m : ℝ) := fun k hk hrp ↦ by
    have hkd : q₀ ^ k ∣ P.m := dvd_trans (pow_dvd_pow q₀ hk) hqe
    have hrad_p1 : radical (P.p + 1) ≤ 2 * (P.m / q₀ ^ k) := radical_le_of_prime_dvd_h1
      (Nat.mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd (m_pos_h1 P) hkd) (pow_pos hqp.pos k))) hrp
    calc (q₀ : ℝ) ^ ((k : ℝ) + (2 * e₀ : ℝ) - 1 - ε) = (q₀ : ℝ) ^ k * (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) := by
            rw [← Real.rpow_natCast (q₀ : ℝ) k, ← Real.rpow_add (by exact_mod_cast hqp.pos)]; congr 1; ring
      _ ≤ (q₀ : ℝ) ^ k * (C * (g : ℝ) * (2 * ((P.m / q₀ ^ k : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrad_g hC.le)
              (by exact_mod_cast hrad_p1) (Nat.cast_nonneg _) (by positivity))) (by positivity)
      _ = (2 * C) * (g : ℝ) * (P.m : ℝ) := by
            rw [show (q₀ : ℝ) ^ k * (C * (g : ℝ) * (2 * ((P.m / q₀ ^ k : ℕ) : ℝ))) =
              (2 * C) * (g : ℝ) * ((q₀ : ℝ) ^ k * ((P.m / q₀ ^ k : ℕ) : ℝ)) by ring,
              show (q₀ : ℝ) ^ k * ((P.m / q₀ ^ k : ℕ) : ℝ) = (P.m : ℝ) by exact_mod_cast Nat.mul_div_cancel' hkd]
  refine ⟨fun hndvd ↦ ?_, fun hq_p1 ↦ ?_⟩
  · have h := hlift e₀ le_rfl fun r hr hrp1 ↦ (hrm_p1 r hr hrp1).elim (fun h2 ↦ h2.symm ▸ dvd_mul_right 2 _)
      fun hrm ↦ dvd_mul_of_dvd_right (dvd_m_div_q0_pow_h1 hqp hr le_rfl hqe hrm fun heq ↦ absurd (heq ▸ hrp1) hndvd) 2
    rwa [show (e₀ : ℝ) + (2 * e₀ : ℝ) - 1 - ε = (3 * e₀ : ℝ) - 1 - ε by ring] at h
  · have hbd := hlift (e₀ - 1) (by omega) fun r hr hrp1 ↦ (hrm_p1 r hr hrp1).elim
      (fun h2 ↦ h2.symm ▸ dvd_mul_right 2 _)
      fun hrm ↦ dvd_mul_of_dvd_right (dvd_m_div_q0_pow_h1 hqp hr (by omega) hqe hrm fun _ ↦ by omega) 2
    rw [Nat.cast_sub (by omega), Nat.cast_one, show ((e₀ : ℝ) - 1) + (2 * e₀ : ℝ) - 1 - ε = (3 * e₀ : ℝ) - 2 - ε by ring] at hbd
    have hM : σ 1 (q₀ ^ (2 * e₀)) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + 1 := by
      rw [sigma_one_prime_pow hqp (2 * e₀), Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    have hgp1 : g * (P.p + 1) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
      calc g * (P.p + 1) = g * P.p + g := by ring
        _ = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by rw [Nat.div_mul_cancel hp_dvd, hM]; ring
    have hq_g1 : q₀ ∣ g + 1 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp (hgp1 ▸ dvd_mul_of_dvd_right hq_p1 g)
    have hle : q₀ - 1 ≤ g := Nat.sub_le_iff_le_add.mpr (Nat.le_of_dvd (Nat.succ_pos g) hq_g1)
    have := q0_ge_three_h1 P hα hq₀
    exact ⟨hbd, hq_g1, (by omega : 2 * q₀ ≤ 3 * (q₀ - 1)).trans (Nat.mul_le_mul_left 3 hle)⟩

/-! ### Block 2 — Infinite Unbounded-`g` `H1` Radical Atlas for ALL `f ≥ 0` (ZERO `Poly = 0`!) -/

/-- **Infinite Unbounded-`g` `H1` Radical Atlas for ALL `f ≥ 0` (ZERO `Poly = 0`!)**:
under `TruncatedVojtaSigmaSurfaceStmt` alone, for every `e₀ ≥ 2` and `ε > 0`, there exists `C > 0`
such that every OPN with `P.α = 1`, `P.m.factorization q₀ = e₀`, `P.p ∣ σ 1 (q₀^(2e₀))`
satisfies `(radical n : ℝ) ≤ C * (n : ℝ) ^ (2 e₀ / (4 e₀ - 1) + ε)`. -/
theorem hirzebruch_h1_unbounded_g_radical_atlas_all_f
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (e₀ : ℕ) (he₀ : 2 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + ε) := by
  have he2r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have h4e_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 1 := by linarith
  set η : ℝ := 2 * (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) * ε
  obtain ⟨C₀, hC₀, hmbd⟩ := hirzebruch_h1_m_lower_bound_all_f hTV e₀ he₀ (by positivity : 0 < η)
  refine ⟨((3 * C₀) ^ 2 * (2 : ℝ) ^ ((1 + (0 : ℝ)) * ((e₀ : ℝ) - 1) + 3 * (e₀ : ℝ) - 1)) ^
      (1 / (2 * (1 + (0 : ℝ)) * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2)),
    Real.rpow_pos_of_pos (by positivity) _, fun n P q₀ hα hq₀ he₀_eq hp_dvd ↦ ?_⟩
  obtain ⟨hqp, hg_pos, hgp_le, hn_eq, hn_pos, hq2e_n, hrad_le⟩ := opn_pivot_data_h1 P hα hq₀ he₀_eq he₀ hp_dvd
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hboth := hmbd n P q₀ hα hq₀ he₀_eq hp_dvd
  have hq_bd : (q₀ : ℝ) ^ (3 * (e₀ : ℝ) - 1 - η) ≤ (3 * C₀) * (g : ℝ) ^ (2 : ℝ) * (P.m : ℝ) ^ (1 + (0 : ℝ)) := by
    rw [add_zero, Real.rpow_one, show (g : ℝ) ^ (2 : ℝ) = (g : ℝ) * (g : ℝ) by rw [Real.rpow_two, sq]]
    by_cases hf : q₀ ∣ P.p + 1
    · obtain ⟨h1, _, h2q3g⟩ := hboth.2 hf
      have : 2 * (q₀ : ℝ) ≤ 3 * (g : ℝ) := by exact_mod_cast h2q3g
      calc (q₀ : ℝ) ^ (3 * (e₀ : ℝ) - 1 - η) = (q₀ : ℝ) ^ (3 * (e₀ : ℝ) - 2 - η) * (q₀ : ℝ) := by
            rw [show 3 * (e₀ : ℝ) - 1 - η = (3 * (e₀ : ℝ) - 2 - η) + 1 by ring, Real.rpow_add (by exact_mod_cast hqp.pos), Real.rpow_one]
        _ ≤ ((2 * C₀) * (g : ℝ) * (P.m : ℝ)) * ((3 / 2 : ℝ) * (g : ℝ)) := mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = (3 * C₀) * ((g : ℝ) * (g : ℝ)) * (P.m : ℝ) := by ring
    · exact (hboth.1 hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 2 * C₀ ≤ 3 * C₀)
        (le_mul_of_one_le_right (Nat.cast_nonneg g) (by exact_mod_cast hg_pos)) (Nat.cast_nonneg g) (by positivity)) (Nat.cast_nonneg _))
  have hres := rpow_radical_master_h1 he₀ (q₀ : ℝ) (g : ℝ) (P.p : ℝ) (P.m : ℝ) (n : ℝ) (radical n : ℝ)
    (by positivity : 0 < 3 * C₀) le_rfl (by positivity : 0 ≤ η) (by exact_mod_cast hqp.pos) (by exact_mod_cast hg_pos)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast m_pos_h1 P) (by exact_mod_cast hn_pos) (Nat.cast_nonneg _)
    (by exact_mod_cast hn_eq) (by exact_mod_cast hrad_le) (by exact_mod_cast hgp_le) (by exact_mod_cast hq2e_n) (by linarith) hq_bd
  rwa [show (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + 0 + η / ((e₀ : ℝ) * (2 * (1 + (0 : ℝ)) * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2)) =
    (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + ε by
      rw [add_zero]; congr 1
      rw [show (e₀ : ℝ) * (2 * (1 + (0 : ℝ)) * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2) = 2 * (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1) by ring,
        show η = (2 * (e₀ : ℝ) * (4 * (e₀ : ℝ) - 1)) * ε by rfl, mul_div_cancel_left₀ ε (by positivity)]] at hres

/-- **Named Asymptotic Specializations (`e₀ = 2, 3, 4, 5`)**:
uniform `C > 0` yielding `rad(n) ≤ C * n ^ (4/7 + ε)`, `n ^ (6/11 + ε)`, `n ^ (8/15 + ε)`, and
`n ^ (10/19 + ε)` for ALL unbounded `g ≥ 1`, ALL `f ≥ 0`, ZERO `Poly`. -/
theorem hirzebruch_h1_named_radical_exponents
    (hTV : TruncatedVojtaSigmaSurfaceStmt) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) → (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + ε)) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → (radical n : ℝ) ≤ C * (n : ℝ) ^ ((6 : ℝ) / 11 + ε)) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 4 → P.p ∣ σ 1 (q₀ ^ 8) → (radical n : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 15 + ε)) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 5 → P.p ∣ σ 1 (q₀ ^ 10) → (radical n : ℝ) ≤ C * (n : ℝ) ^ ((10 : ℝ) / 19 + ε)) := by
  obtain ⟨C₂, hC₂, h₂⟩ := hirzebruch_h1_unbounded_g_radical_atlas_all_f hTV 2 (by decide) hε
  obtain ⟨C₃, _, h₃⟩ := hirzebruch_h1_unbounded_g_radical_atlas_all_f hTV 3 (by decide) hε
  obtain ⟨C₄, _, h₄⟩ := hirzebruch_h1_unbounded_g_radical_atlas_all_f hTV 4 (by decide) hε
  obtain ⟨C₅, _, h₅⟩ := hirzebruch_h1_unbounded_g_radical_atlas_all_f hTV 5 (by decide) hε
  let C := max (max C₂ C₃) (max C₄ C₅)
  have step : ∀ {n : ℕ} {C₀ r₁ r₂ : ℝ}, C₀ ≤ C → r₁ = r₂ →
      (radical n : ℝ) ≤ C₀ * (n : ℝ) ^ (r₁ + ε) → (radical n : ℝ) ≤ C * (n : ℝ) ^ (r₂ + ε) :=
    fun hle hr h ↦ (hr ▸ h).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  exact ⟨C, lt_of_lt_of_le hC₂ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n P q₀ hα hq₀ he hd ↦ step (le_trans (le_max_left C₂ C₃) (le_max_left _ _)) (by norm_num) (h₂ n P q₀ hα hq₀ he hd),
    fun n P q₀ hα hq₀ he hd ↦ step (le_trans (le_max_right C₂ C₃) (le_max_left _ _)) (by norm_num) (h₃ n P q₀ hα hq₀ he hd),
    fun n P q₀ hα hq₀ he hd ↦ step (le_trans (le_max_left C₄ C₅) (le_max_right _ _)) (by norm_num) (h₄ n P q₀ hα hq₀ he hd),
    fun n P q₀ hα hq₀ he hd ↦ step (le_trans (le_max_right C₄ C₅) (le_max_right _ _)) (by norm_num) (h₅ n P q₀ hα hq₀ he hd)⟩

/-! ### Block 3 — Infinite Unbounded-`g` `H1` Euler-Prime & Minimal-4-Term Atlas -/

/-- **Infinite Unbounded-`g` `H1` Euler-Prime Atlas (`ZERO Poly = 0`!)**:
under `TruncatedVojtaSigmaSurfaceStmt` alone, for every `e₀ ≥ 2` and `ε > 0`, there exists `C > 0`
such that every OPN with `P.α = 1`, `P.m.factorization q₀ = e₀`, `P.p ∣ σ 1 (q₀^(2e₀))`,
`¬ q₀ ∣ P.p + 1` satisfies `(P.p : ℝ) ≤ C * (n : ℝ) ^ (e₀ / (4 e₀ - 1) + ε)`. -/
theorem hirzebruch_h1_unbounded_g_euler_prime_atlas
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (e₀ : ℕ) (he₀ : 2 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → ¬ q₀ ∣ P.p + 1 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + ε) := by
  have he2r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have h4e_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 1 := by linarith
  set η : ℝ := (4 * (e₀ : ℝ) - 1) * ε
  obtain ⟨C₀, hC₀, hmbd⟩ := hirzebruch_h1_m_lower_bound_all_f hTV e₀ he₀ (by positivity : 0 < η)
  refine ⟨((2 : ℝ) ^ (3 * e₀ - 1) * (2 * C₀) ^ (2 * e₀)) ^ (1 / (3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * (1 + (0 : ℝ)))),
    Real.rpow_pos_of_pos (by positivity) _, fun n P q₀ hα hq₀ he₀_eq hp_dvd hndvd ↦ ?_⟩
  obtain ⟨hqp, hg_pos, hgp_le, hn_eq, hn_pos, hq2e_n, _⟩ := opn_pivot_data_h1 P hα hq₀ he₀_eq he₀ hp_dvd
  have hres := rpow_euler_prime_master_h1 he₀ (q₀ : ℝ) ((σ 1 (q₀ ^ (2 * e₀)) / P.p : ℕ) : ℝ)
    (P.p : ℝ) (P.m : ℝ) (n : ℝ) (by positivity : 0 < 2 * C₀) le_rfl (by norm_num) (by positivity : 0 ≤ η)
    (by exact_mod_cast hqp.pos) (by exact_mod_cast hg_pos) (by exact_mod_cast P.hp_prime.pos)
    (by exact_mod_cast m_pos_h1 P) (by exact_mod_cast hn_pos) (by exact_mod_cast hn_eq)
    (by exact_mod_cast hgp_le) (by exact_mod_cast hq2e_n)
    (by rw [add_zero, Real.rpow_one, Real.rpow_one]; exact (hmbd n P q₀ hα hq₀ he₀_eq hp_dvd).1 hndvd)
  rwa [show (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + 0 + η / (3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * (1 + (0 : ℝ))) =
    (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + ε by
      rw [add_zero]; congr 1
      rw [show 3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * (1 + (0 : ℝ)) = 4 * (e₀ : ℝ) - 1 by ring,
        show η = (4 * (e₀ : ℝ) - 1) * ε by rfl, mul_div_cancel_left₀ ε h4e_pos.ne']] at hres

/-- **Single-Curve Infinite Unbounded-`g` `H1` Atlas under `MinimalFourTermExceptionStmt`**:
for every `e₀ ≥ 2` and `ε > 0`, there exist `P_exc ≠ 0` and `C > 0` such that every OPN with
`P.α = 1`, `P.m.factorization q₀ = e₀`, `P.p ∣ σ 1 (q₀^(2e₀))`, `¬ q₀ ∣ P.p + 1` off
`P_exc(g / q₀^(2e₀), -(g+1) / q₀^(2e₀+1)) = 0` satisfies both radical and Euler-prime bounds. -/
theorem four_term_minimal_exception_h1_unbounded_g_atlas
    (hM4 : MinimalFourTermExceptionStmt) (e₀ : ℕ) (he₀ : 2 ≤ e₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → ¬ q₀ ∣ P.p + 1 →
        let g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
        MvPolynomial.aeval (fun i : Fin 2 ↦
          if i = 0 then (g : ℚ) / (q₀ : ℚ) ^ (2 * e₀)
          else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) P_exc ≠ 0 →
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + ε) ∧
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + ε) := by
  set δ : ℝ := min (1 / 4 : ℝ) ε; have hδ_pos : 0 < δ := lt_min (by norm_num) hε; set c : ℝ := 1 + δ
  obtain ⟨P_exc, C₀, hP_ne0, hC₀_pos, hM4_bd⟩ := hM4 c (by linarith)
  set C₁ : ℝ := C₀ * (2 : ℝ) ^ c
  let K_rad : ℝ := (C₁ ^ 2 * (2 : ℝ) ^ (c * ((e₀ : ℝ) - 1) + 3 * (e₀ : ℝ) - 1)) ^ (1 / (2 * c * (e₀ : ℝ) + 6 * (e₀ : ℝ) - 2))
  let K_p : ℝ := ((2 : ℝ) ^ (3 * e₀ - 1) * C₁ ^ (2 * e₀)) ^ (1 / (3 * (e₀ : ℝ) - 1 + (e₀ : ℝ) * c))
  refine ⟨P_exc, max K_rad K_p, hP_ne0, lt_of_lt_of_le (by positivity) (le_max_left K_rad K_p),
    fun n P q₀ hα hq₀ he₀_eq hp_dvd hndvd hP_nz ↦ ?_⟩
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  obtain ⟨hqp, hg_pos, hgp_le, hn_eq, hn_pos, hq2e_n, hrad_le⟩ := opn_pivot_data_h1 P hα hq₀ he₀_eq he₀ hp_dvd
  set x₀ : ℤ := ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ); set x₁ : ℤ := ((g * q₀ : ℕ) : ℤ)
  set x₂ : ℤ := -((g + 1 : ℕ) : ℤ); set x₃ : ℤ := -((g * (q₀ - 1) * (P.p + 1) : ℕ) : ℤ)
  have h4t := four_term_sigma_pivot_identity_and_coprime hqp (q0_ge_three_h1 P hα hq₀)
    (by omega : 1 ≤ e₀) hg_pos P.hp_prime (Nat.div_mul_cancel hp_dvd) hndvd
  have haeval_eq : (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) =
      (fun i : Fin 2 ↦ if i = 0 then (g : ℚ) / (q₀ : ℚ) ^ (2 * e₀) else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) := by
    funext i; have hq_ne : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
    split_ifs
    · dsimp only [x₀, x₁]; push_cast; rw [pow_succ, mul_div_mul_right _ _ hq_ne]
    · dsimp only [x₀, x₂]; push_cast; ring
  have hbd := hM4_bd x₀ x₁ x₂ x₃ h4t.1 h4t.2.1 h4t.2.2.1 h4t.2.2.2.1 h4t.2.2.2.2.2.1 h4t.2.2.2.2.1
    h4t.2.2.2.2.2.2.1 h4t.2.2.2.2.2.2.2.1 h4t.2.2.2.2.2.2.2.2 (haeval_eq ▸ hP_nz)
  have hcancel_nat : q₀ ^ (e₀ - 2) * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤ 2 * g * P.m := by
    have hraw := (four_term_sigma_pivot_radical_cancellation P hα hq₀ (by rwa [he₀_eq]) hndvd).1
    simp only [he₀_eq] at hraw
    have hlt : q₀ ^ (e₀ - 2) * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) < (g + 1) * P.m :=
      Nat.lt_of_mul_lt_mul_left (a := q₀ ^ 2) (by
        rw [← mul_assoc, ← pow_add, show 2 + (e₀ - 2) = e₀ by omega, ← mul_assoc (q₀ ^ 2)]; exact hraw)
    exact hlt.le.trans (Nat.mul_le_mul_right P.m (by omega : g + 1 ≤ 2 * g))
  have he2r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have hq3_le : (q₀ : ℝ) ^ (3 * (e₀ : ℝ) - 1 - 0) ≤ C₁ * (g : ℝ) ^ c * (P.m : ℝ) ^ c := by
    rw [sub_zero]
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hqp.pos
    have hx0_le : (q₀ : ℝ) ^ (2 * e₀ + 1) ≤ C₀ * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c :=
      le_trans (by exact_mod_cast (show q₀ ^ (2 * e₀ + 1) ≤ max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) by
        rw [show q₀ ^ (2 * e₀ + 1) = x₀.natAbs by dsimp only [x₀]; exact (Int.natAbs_natCast _).symm]
        exact le_trans (le_max_left _ _) (le_max_left _ _))) hbd
    have hcancel_r : (q₀ : ℝ) ^ (e₀ - 2) * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
        2 * (g : ℝ) * (P.m : ℝ) := by exact_mod_cast hcancel_nat
    calc (q₀ : ℝ) ^ (3 * (e₀ : ℝ) - 1) ≤ (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 1) + ((e₀ : ℝ) - 2) * c) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hqp.one_le) (by dsimp only [c]; nlinarith)
      _ = (q₀ : ℝ) ^ (2 * e₀ + 1) * ((q₀ : ℝ) ^ (e₀ - 2)) ^ c := by
            rw [Real.rpow_add hq_pos, ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 1),
              ← Real.rpow_natCast (q₀ : ℝ) (e₀ - 2), ← Real.rpow_mul hq_pos.le, Nat.cast_sub he₀]; push_cast; rfl
      _ ≤ C₀ * ((q₀ : ℝ) ^ (e₀ - 2) * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ)) ^ c := by
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right hx0_le (by positivity)).trans (by linarith)
      _ ≤ C₀ * (2 * (g : ℝ) * (P.m : ℝ)) ^ c :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcancel_r (by linarith)) hC₀_pos.le
      _ = C₁ * (g : ℝ) ^ c * (P.m : ℝ) ^ c := by
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; dsimp only [C₁]; ring
  have hδq : δ ≤ 1 / 4 := min_le_left _ _; have hδε : δ ≤ ε := min_le_right _ _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hrad := rpow_radical_master_h1 he₀ (q₀ : ℝ) (g : ℝ) (P.p : ℝ) (P.m : ℝ) (n : ℝ) (radical n : ℝ)
    (by positivity) hδ_pos.le le_rfl (by exact_mod_cast hqp.pos) (by exact_mod_cast hg_pos)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast m_pos_h1 P) hn1 (Nat.cast_nonneg _)
    (by exact_mod_cast hn_eq) (by exact_mod_cast hrad_le) (by exact_mod_cast hgp_le)
    (by exact_mod_cast hq2e_n) (by dsimp only [c]; nlinarith) hq3_le
  have hp_bd := rpow_euler_prime_master_h1 he₀ (q₀ : ℝ) (g : ℝ) (P.p : ℝ) (P.m : ℝ) (n : ℝ)
    (by positivity) hδ_pos.le hδq le_rfl (by exact_mod_cast hqp.pos) (by exact_mod_cast hg_pos)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast m_pos_h1 P) hn1 (by exact_mod_cast hn_eq)
    (by exact_mod_cast hgp_le) (by exact_mod_cast hq2e_n) hq3_le
  rw [zero_div, add_zero] at hrad hp_bd
  exact ⟨hrad.trans (mul_le_mul (le_max_left K_rad K_p) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity) (by positivity)),
    hp_bd.trans (mul_le_mul (le_max_right K_rad K_p) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity) (by positivity))⟩

/-! ### Block 4 — Convergence Gap Identities & Anti-Spoof Filter -/

/-- **Monotone Convergence & Anti-Spoof Certificate for the `H1` Unbounded-`g` Atlas**:
exact gap identities `2e₀/(4e₀-1) - 1/2 = 1/(2(4e₀-1))` and `e₀/(4e₀-1) - 1/4 = 1/(4(4e₀-1))`,
strict monotone descent in `e₀ ≥ 2`, Descartes (`e₀ ≤ 1`), and Voight (`-127 + 1 < 0`). -/
theorem h1_unbounded_g_atlas_convergence_and_descartes_filter :
    (∀ e₀ : ℕ, 2 ≤ e₀ →
      (1 : ℝ) / 2 < (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) ∧
      (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) - 1 / 2 = 1 / (2 * (4 * (e₀ : ℝ) - 1)) ∧
      (1 : ℝ) / 4 < (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) ∧
      (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) - 1 / 4 = 1 / (4 * (4 * (e₀ : ℝ) - 1))) ∧
    (∀ e₁ e₂ : ℕ, 2 ≤ e₁ → e₁ < e₂ →
      (2 * (e₂ : ℝ)) / (4 * (e₂ : ℝ) - 1) < (2 * (e₁ : ℝ)) / (4 * (e₁ : ℝ) - 1) ∧
      (e₂ : ℝ) / (4 * (e₂ : ℝ) - 1) < (e₁ : ℝ) / (4 * (e₁ : ℝ) - 1)) ∧
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
      (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1)) ∧
    (((-127 : ℤ) + 1 < 0) ∧
      (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2) := by
  refine ⟨fun e₀ he₀ ↦ ?_, fun e₁ e₂ he₁ hlt ↦ ?_,
    ⟨descartes_and_voight_hirzebruch_filter.1, descartes_and_voight_hirzebruch_filter.2.1,
      descartes_and_voight_hirzebruch_filter.2.2.1, descartes_and_voight_hirzebruch_filter.2.2.2.1⟩,
    ⟨descartes_and_voight_hirzebruch_filter.2.2.2.2.1, descartes_and_voight_hirzebruch_filter.2.2.2.2.2.1⟩⟩
  · have : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
    have h4e : (0 : ℝ) < 4 * (e₀ : ℝ) - 1 := by linarith
    have hgap2 : (2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) - 1 / 2 = 1 / (2 * (4 * (e₀ : ℝ) - 1)) := by
      rw [div_sub_div _ _ h4e.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm (4 * (e₀ : ℝ) - 1) 2]; congr 1; ring
    have hgap4 : (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) - 1 / 4 = 1 / (4 * (4 * (e₀ : ℝ) - 1)) := by
      rw [div_sub_div _ _ h4e.ne' (by norm_num : (4 : ℝ) ≠ 0), mul_comm (4 * (e₀ : ℝ) - 1) 4]; congr 1; ring
    exact ⟨by linarith [show (0 : ℝ) < 1 / (2 * (4 * (e₀ : ℝ) - 1)) by positivity], hgap2,
      by linarith [show (0 : ℝ) < 1 / (4 * (4 * (e₀ : ℝ) - 1)) by positivity], hgap4⟩
  · have h1r : (2 : ℝ) ≤ (e₁ : ℝ) := Nat.ofNat_le_cast.mpr he₁; have h12 : (e₁ : ℝ) < (e₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hd1 : (0 : ℝ) < 4 * (e₁ : ℝ) - 1 := by linarith
    have hd2 : (0 : ℝ) < 4 * (e₂ : ℝ) - 1 := by linarith
    have : (2 * (e₁ : ℝ)) * (4 * (e₂ : ℝ) - 1) - (2 * (e₂ : ℝ)) * (4 * (e₁ : ℝ) - 1) = 2 * ((e₂ : ℝ) - (e₁ : ℝ)) := by ring
    have : (e₁ : ℝ) * (4 * (e₂ : ℝ) - 1) - (e₂ : ℝ) * (4 * (e₁ : ℝ) - 1) = (e₂ : ℝ) - (e₁ : ℝ) := by ring
    exact ⟨by rw [div_lt_div_iff₀ hd2 hd1]; linarith, by rw [div_lt_div_iff₀ hd2 hd1]; linarith⟩

end Strategy.Proofs
