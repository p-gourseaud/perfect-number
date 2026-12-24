module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.RadicalRegimeCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch-Local Classical *abc* Bound on `H1 (e_q ≥ 3)` (Zero `Poly = 0` Hypersurface)

Formalizes Blueprint #8 (zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance`, standard axioms only):

For every odd perfect number `n = p * m ^ 2` in branch `H1` with Euler generator `q ∈ m.primeFactors`,
`m.factorization q = e ≥ 3`, and `p ∣ σ 1 (q ^ (2 * e))`, assuming **only**
`Assumptions.ABCConjectureStmt` (no `Poly = 0` exceptional hypersurface), for every `ε > 0` there
exists `C > 0` (depending only on `e, ε`) such that
```
(Assumptions.radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε)
```
yielding `11/20 + ε` at `e = 3`, `15/28 + ε` at `e = 4`, and `19/36 + ε` at `e = 5`.

## Structure of the Proof (Handling All `a = v_q(h) ∈ {0, ..., 2e}` Cleanly)
Let `h = P.s * P.v ^ 2 = (p + 1) / 2`, `k = σ 1 (q ^ (2 * e)) / p`, and `a = h.factorization q`:
1. **`a ≥ 2`** (unconditional, pure `ℕ`): `q ^ 2 ∣ (q - 1) * k - 1` implies `q ^ 2 ∣ k + q + 1`,
   forcing `2 * k ≥ q ^ 2` and `p < 3 * q ^ (2 * e - 2)`, hence `(radical n) ^ 2 < 3 * n`
   (exponent `1 / 2`, constant `< 2`).
2. **`a = 1`** (unconditional, pure `ℕ`): `q ∥ h` forces `k ≥ 2 * q - 1`, `p < q ^ (2 * e - 1)`,
   and `q ^ (2 * e - 1) * p ^ 2 < 2 * n`, yielding `(radical n) ^ (12 * e - 6) < 2 * n ^ (6 * e - 2)`
   (exponent `1 / 2 + 1 / (12 * e - 6) < 1 / 2 + 1 / (8 * e - 4)`).
3. **`a = 0` (`¬ (q ∣ h)`)**: applying `Assumptions.ABCConjectureStmt` to the primitive triple
   `q ^ (2 * e + 1) + ((q - 1) * k - 1) = 2 * (q - 1) * k * P.s * P.v ^ 2` forces
   `P.v < K₁ * n ^ (6 * δ) * q ^ 2 * k`, which combines with `p ^ 3 * q ^ (2 * e) < 4 * P.v ^ 2 * n`
   and `q ^ (2 * e - 2) * (radical n) ^ 2 ≤ p * n` to cancel `q` identically at exponent `8 * e - 4`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Canonical Parameter Matching and Pure-`ℕ` Helpers -/

private theorem exists_params_of_alpha_one_h1abc {n p m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn_eq : n = p * m ^ 2) :
    ∃ P : OddPerfectParams n, P.p = p ∧ P.α = 1 ∧ P.m = m := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hPm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hfact_n : ∀ r : ℕ, n.factorization r = p.factorization r + 2 * m.factorization r := by
    intro r
    rw [hn_eq, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hm0), Nat.factorization_pow]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hfact_Pp : n.factorization P.p = P.α := by
    have hPα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hPm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hPm_pos.ne'
    have h1 : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
      congrArg Nat.factorization P.hn_eq
    rw [h1, Nat.factorization_mul hPα0 hPm20, Nat.factorization_pow, Nat.factorization_pow]
    simp only [add_apply, smul_apply, smul_eq_mul, P.hp_prime.factorization_self, mul_one]
    have hndvd : ¬ (P.p ∣ P.m) := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero]
  have hPp_eq : P.p = p := by
    by_contra hne
    have hpf0 : p.factorization P.p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hne ((Nat.prime_dvd_prime_iff_eq P.hp_prime hp).mp h)
    have h1 := hfact_n P.p
    rw [hfact_Pp, hpf0, zero_add] at h1
    have := P.hα4
    omega
  have hPα_eq : P.α = 1 := by
    have h1 := hfact_n p
    rw [← hPp_eq, hfact_Pp, hPp_eq, hp.factorization_self] at h1
    have hndvd : ¬ (p ∣ m) := hp.coprime_iff_not_dvd.mp hcop
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero] at h1
    exact h1
  have hPm_eq : P.m = m := by
    have hmul : p * P.m ^ 2 = p * m ^ 2 := by
      calc
        p * P.m ^ 2 = P.p ^ P.α * P.m ^ 2 := by rw [hPp_eq, hPα_eq, pow_one]
        _ = n := P.hn_eq.symm
        _ = p * m ^ 2 := hn_eq
    have hsq : P.m ^ 2 = m ^ 2 := Nat.mul_left_cancel hp.pos hmul
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨P, hPp_eq, hPα_eq, hPm_eq⟩

private theorem odd_of_dvd_odd_h1abc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_prime_pow_pos_h1abc {q : ℕ} (hq : q.Prime) (t : ℕ) :
    0 < σ 1 (q ^ t) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩

private theorem two_mul_sigma_lt_three_mul_h1abc {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (t : ℕ) :
    2 * σ 1 (q ^ t) < 3 * q ^ t := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq t
  have hpred : (q - 1) * σ 1 (q ^ t) < q * q ^ t := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : (q - 1) * (2 * σ 1 (q ^ t)) < (q - 1) * (3 * q ^ t) := by
    calc
      (q - 1) * (2 * σ 1 (q ^ t)) = 2 * ((q - 1) * σ 1 (q ^ t)) := by ring
      _ < 2 * (q * q ^ t) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * q) * q ^ t := by ring
      _ ≤ (3 * (q - 1)) * q ^ t := Nat.mul_le_mul_right _ hle
      _ = (q - 1) * (3 * q ^ t) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_pred_mul_radical_le_h1abc {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) * radical m ≤ m := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge1 : 1 ≤ m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : q ^ (m.factorization q - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun r ↦ r) hq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase m.primeFactors (fun r ↦ r ^ m.factorization r) hq, ← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
      have hne : m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem q_pow_pred_sq_mul_rad_sq_le_h1abc {n q e : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (heq : P.m.factorization q = e) :
    q ^ (2 * e - 2) * (radical n) ^ 2 ≤ P.p * n := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he1 : 1 ≤ e := by
    rw [← heq]
    exact (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have h1 : q ^ (e - 1) * radical P.m ≤ P.m := by
    simpa only [heq] using pow_pred_mul_radical_le_h1abc hm_pos.ne' hq_mem
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    change n = P.p ^ P.α * P.m ^ 2 at h
    rwa [hα1, pow_one] at h
  have h2 : q ^ (e - 1) * radical n ≤ P.p * P.m := by
    calc
      q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hsq : (q ^ (e - 1) * radical n) ^ 2 ≤ (P.p * P.m) ^ 2 := Nat.pow_le_pow_left h2 2
  have hexp : 2 * (e - 1) = 2 * e - 2 := by omega
  have hmul : P.p * (q ^ (2 * e - 2) * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
    calc
      P.p * (q ^ (2 * e - 2) * (radical n) ^ 2)
        = P.p * ((q ^ (e - 1)) ^ 2 * (radical n) ^ 2) := by rw [← pow_mul, mul_comm (e - 1) 2, hexp]
      _ = P.p * (q ^ (e - 1) * radical n) ^ 2 := by ring
      _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos

private theorem factorization_le_one_of_squarefree_h1abc {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

/-! ### Block 2 — Unconditional `a ≥ 2` and `a = 1` Regimes (Pure `ℕ`) -/

/-- **Unconditional `a ≥ 2` regime (`q ^ 2 ∣ h`)**:
For every `e ≥ 2`, `q ^ 2 ∣ P.s * P.v ^ 2` forces `q ^ 2 ∣ k + q + 1`, hence `q ^ 2 ≤ 2 * k`,
`p < 3 * q ^ (2 * e - 2)`, and `(radical n) ^ 2 < 3 * n` (exact `1 / 2` exponent). -/
theorem odd_perfect_branch_H1_radical_sq_lt_three_mul_of_sq_dvd_h
    {n q e : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (heq : P.m.factorization q = e) (he2 : 2 ≤ e)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * e))) (hq2_h : q ^ 2 ∣ P.s * P.v ^ 2) :
    (radical n) ^ 2 < 3 * n := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_h1abc hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  have hk_eq : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvd
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_h1abc hq_prime (2 * e)
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hk_eq; omega
    · exact hp
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [hk_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hqk_ge2 : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos
  have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ (2 * e + 1) + ((q - 1) * k - 1)
        = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq2_sub : q ^ 2 ∣ (q - 1) * k - 1 := by
    have hq2_pow : q ^ 2 ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
    have hq2_rhs : q ^ 2 ∣ 2 * (q - 1) * k * (P.s * P.v ^ 2) := dvd_mul_of_dvd_right hq2_h _
    exact (Nat.dvd_add_right hq2_pow).mp (hadd.symm ▸ hq2_rhs)
  have hq2_id : ((q - 1) * k - 1) + q ^ 2 = (q - 1) * (k + q + 1) := by
    zify [show 1 ≤ (q - 1) * k by omega, hq_prime.one_le]; ring
  have hq2_dvd_mul : q ^ 2 ∣ (q - 1) * (k + q + 1) := by
    rw [← hq2_id]; exact dvd_add hq2_sub dvd_rfl
  have hcop_q_pred : Nat.Coprime (q ^ 2) (q - 1) := by
    have h1 : Nat.Coprime q (q - 1) := by
      have : (q - 1) + 1 = q := by omega
      rw [← this]
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q - 1))).symm
    exact h1.pow_left 2
  have hq2_dvd_sum : q ^ 2 ∣ k + q + 1 := hcop_q_pred.dvd_of_dvd_mul_left hq2_dvd_mul
  have hq2_le_sum : q ^ 2 ≤ k + q + 1 := Nat.le_of_dvd (by omega) hq2_dvd_sum
  have hq2_le_2k : q ^ 2 ≤ 2 * k := by nlinarith only [hq2_le_sum, hq3]
  have h2σ_lt : 2 * (k * P.p) < 3 * q ^ (2 * e) := by
    rw [hk_eq]; exact two_mul_sigma_lt_three_mul_h1abc hq_prime hq3 (2 * e)
  have hp_lt : P.p < 3 * q ^ (2 * e - 2) := by
    have hq2_split : q ^ (2 * e) = q ^ 2 * q ^ (2 * e - 2) := by
      rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
    have hmul : q ^ 2 * P.p < q ^ 2 * (3 * q ^ (2 * e - 2)) := by
      calc
        q ^ 2 * P.p ≤ (2 * k) * P.p := Nat.mul_le_mul_right P.p hq2_le_2k
        _ = 2 * (k * P.p) := by ring
        _ < 3 * q ^ (2 * e) := h2σ_lt
        _ = q ^ 2 * (3 * q ^ (2 * e - 2)) := by rw [hq2_split]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrad_le := q_pow_pred_sq_mul_rad_sq_le_h1abc P hα1 hq_mem heq
  have hn_pos : 0 < n := by
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have : 0 < P.p ^ P.α * P.m ^ 2 := Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)
    have hn_eq' : n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    omega
  have hmul : q ^ (2 * e - 2) * (radical n) ^ 2 < q ^ (2 * e - 2) * (3 * n) := by
    calc
      q ^ (2 * e - 2) * (radical n) ^ 2 ≤ P.p * n := hrad_le
      _ < (3 * q ^ (2 * e - 2)) * n := Nat.mul_lt_mul_of_pos_right hp_lt hn_pos
      _ = q ^ (2 * e - 2) * (3 * n) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Unconditional `a = 1` regime (`q ∥ h`)**:
For every `e ≥ 2`, `h.factorization q = 1` forces `k ≥ 2 * q - 1`, `p < q ^ (2 * e - 1)`, and
`p ^ 2 * q ^ (2 * e - 1) < 2 * n`, giving `(radical n) ^ (12 * e - 6) < 2 * n ^ (6 * e - 2)`
(exponent `1 / 2 + 1 / (12 * e - 6)`). -/
theorem odd_perfect_branch_H1_radical_of_exact_dvd_h
    {n q e : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (heq : P.m.factorization q = e) (he2 : 2 ≤ e)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * e))) (hval1 : (P.s * P.v ^ 2).factorization q = 1) :
    (radical n) ^ (12 * e - 6) < 2 * n ^ (6 * e - 2) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_h1abc hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_dvd_h : q ∣ P.s * P.v ^ 2 :=
    (hq_prime.dvd_iff_one_le_factorization hh_pos.ne').mpr (by omega)
  have hs_v_fact : P.s.factorization q + 2 * P.v.factorization q = 1 := by
    have h1 : (P.s * P.v ^ 2).factorization q =
        P.s.factorization q + 2 * P.v.factorization q := by
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), Nat.factorization_pow]
      simp only [add_apply, smul_apply, smul_eq_mul]
    omega
  have hq_s1 : P.s.factorization q = 1 := by
    have := factorization_le_one_of_squarefree_h1abc P.hs_squarefree hq_prime; omega
  have hq_v0 : P.v.factorization q = 0 := by omega
  have hq_dvd_s : q ∣ P.s := (hq_prime.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hq_le_s : q ≤ P.s := Nat.le_of_dvd P.hs_pos hq_dvd_s
  have hu_fact : P.u.factorization q = e - 1 := by
    have hm_fact : P.m.factorization q =
        P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      change (P.s * P.u * P.v).factorization q = _
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne']
      simp only [add_apply]
    omega
  have hqu_dvd : q ^ (e - 1) ∣ P.u :=
    (hq_prime.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr (by omega)
  have hqu_le : q ^ (e - 1) ≤ P.u := Nat.le_of_dvd P.hu_pos hqu_dvd
  have h2n_gt : P.p ^ 2 * q ^ (2 * e - 1) < 2 * n := by
    have hq_pow : (q ^ (e - 1)) ^ 2 * q = q ^ (2 * e - 1) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    have hm_ge : q ^ (e - 1) * (P.s * P.v) ≤ P.m := by
      calc
        q ^ (e - 1) * (P.s * P.v) = P.s * q ^ (e - 1) * P.v := by ring
        _ ≤ P.s * P.u * P.v :=
            Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left P.s hqu_le)
    have h2m2 : q ^ (2 * e - 1) * P.p < 2 * P.m ^ 2 := by
      calc
        q ^ (2 * e - 1) * P.p = (q ^ (e - 1)) ^ 2 * q * P.p := by rw [hq_pow]
        _ < (q ^ (e - 1)) ^ 2 * q * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = (q ^ (e - 1)) ^ 2 * q * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
        _ ≤ (q ^ (e - 1)) ^ 2 * P.s * (2 * (P.s * P.v ^ 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_le_s)
        _ = 2 * (q ^ (e - 1) * (P.s * P.v)) ^ 2 := by ring
        _ ≤ 2 * P.m ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_ge 2)
    calc
      P.p ^ 2 * q ^ (2 * e - 1) = P.p * (q ^ (2 * e - 1) * P.p) := by ring
      _ < P.p * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h2m2 P.hp_prime.pos
      _ = 2 * (P.p * P.m ^ 2) := by ring
      _ = 2 * n := by rw [← hn1]
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  have hk_eq : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvd
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_h1abc hq_prime (2 * e)
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hk_eq; omega
    · exact hp
  have hσ_odd : Odd (σ 1 (q ^ (2 * e))) := by
    rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
    exact Nat.not_odd_iff_even.mpr (even_two_mul e)
  have hk_odd : Odd k := odd_of_dvd_odd_h1abc hσ_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [hk_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hqk_ge2 : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos
  have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ (2 * e + 1) + ((q - 1) * k - 1)
        = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_sub : q ∣ (q - 1) * k - 1 := by
    have hq_pow : q ∣ q ^ (2 * e + 1) := dvd_pow_self q (by omega)
    have hq_rhs : q ∣ 2 * (q - 1) * k * (P.s * P.v ^ 2) := dvd_mul_of_dvd_right hq_dvd_h _
    exact (Nat.dvd_add_right hq_pow).mp (hadd.symm ▸ hq_rhs)
  have hq_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      zify [show 1 ≤ (q - 1) * k by omega, hq_prime.one_le]; ring
    exact (Nat.dvd_add_right hq_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_k1 hq_k1)
  have hp_lt_q : P.p < q ^ (2 * e - 1) := by
    have h2σ_lt : 2 * (k * P.p) < 3 * q ^ (2 * e) := by
      rw [hk_eq]; exact two_mul_sigma_lt_three_mul_h1abc hq_prime hq3 (2 * e)
    have h5q : 5 * q ≤ 3 * (2 * q - 1) := by omega
    have hq_split : q ^ (2 * e) = q * q ^ (2 * e - 1) := by
      rw [← pow_succ', show 2 * e - 1 + 1 = 2 * e by omega]
    have hmul : (10 * q) * P.p < (10 * q) * q ^ (2 * e - 1) := by
      calc
        (10 * q) * P.p = 2 * (5 * q) * P.p := by ring
        _ ≤ 2 * (3 * (2 * q - 1)) * P.p :=
            Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 h5q)
        _ ≤ 2 * (3 * k) * P.p :=
            Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 (by omega)))
        _ = 3 * (2 * (k * P.p)) := by ring
        _ < 3 * (3 * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2σ_lt (by decide)
        _ = (9 * q) * q ^ (2 * e - 1) := by rw [hq_split]; ring
        _ < (10 * q) * q ^ (2 * e - 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq_prime.pos _)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp_pow : P.p ^ (6 * e - 3) < 2 * n * q ^ ((6 * e - 3) * (2 * e - 2)) := by
    have hpow_p : P.p ^ (6 * e - 5) < (q ^ (2 * e - 1)) ^ (6 * e - 5) :=
      Nat.pow_lt_pow_left hp_lt_q (by omega)
    have hexp_q : (2 * e - 1) * (6 * e - 5) = (2 * e - 1) + (6 * e - 3) * (2 * e - 2) := by
      zify [show 1 ≤ 2 * e by omega, show 2 ≤ 2 * e by omega, show 5 ≤ 6 * e by omega,
        show 3 ≤ 6 * e by omega]
      ring
    have hmul : q ^ (2 * e - 1) * P.p ^ (6 * e - 3) <
        q ^ (2 * e - 1) * (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) := by
      calc
        q ^ (2 * e - 1) * P.p ^ (6 * e - 3)
          = (P.p ^ 2 * q ^ (2 * e - 1)) * P.p ^ (6 * e - 5) := by
              rw [show P.p ^ (6 * e - 3) = P.p ^ 2 * P.p ^ (6 * e - 5) by
                rw [← pow_add, show 2 + (6 * e - 5) = 6 * e - 3 by omega]]
              ring
        _ < (2 * n) * (q ^ (2 * e - 1)) ^ (6 * e - 5) :=
            Nat.mul_lt_mul_of_lt_of_lt h2n_gt hpow_p
        _ = 2 * n * q ^ ((2 * e - 1) * (6 * e - 5)) := by rw [← pow_mul]
        _ = 2 * n * (q ^ (2 * e - 1) * q ^ ((6 * e - 3) * (2 * e - 2))) := by
            rw [hexp_q, pow_add]
        _ = q ^ (2 * e - 1) * (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrad_le := q_pow_pred_sq_mul_rad_sq_le_h1abc P hα1 hq_mem heq
  have hn_pos : 0 < n := by
    have : 0 < P.p * P.m ^ 2 := Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2)
    omega
  have hrad_pow := Nat.pow_le_pow_left hrad_le (6 * e - 3)
  have hmul : q ^ ((6 * e - 3) * (2 * e - 2)) * (radical n) ^ (12 * e - 6) <
      q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * n ^ (6 * e - 2)) := by
    calc
      q ^ ((6 * e - 3) * (2 * e - 2)) * (radical n) ^ (12 * e - 6)
        = (q ^ (2 * e - 2) * (radical n) ^ 2) ^ (6 * e - 3) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * e - 2) (6 * e - 3),
              show 2 * (6 * e - 3) = 12 * e - 6 by omega]
      _ ≤ (P.p * n) ^ (6 * e - 3) := hrad_pow
      _ = P.p ^ (6 * e - 3) * n ^ (6 * e - 3) := mul_pow _ _ _
      _ < (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) * n ^ (6 * e - 3) :=
          Nat.mul_lt_mul_of_pos_right hp_pow (pow_pos hn_pos _)
      _ = q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * (n * n ^ (6 * e - 3))) := by ring
      _ = q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * n ^ (6 * e - 2)) := by
          rw [← pow_succ', show 6 * e - 3 + 1 = 6 * e - 2 by omega]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Block 3 — Classical *abc* Bound on `a = 0` (`¬ (q ∣ h)`) and Headline Theorem -/

private theorem abc_triple_not_dvd_h_h1abc
    {n q e : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (heq : P.m.factorization q = e)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * e))) (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) :
    let k : ℕ := σ 1 (q ^ (2 * e)) / P.p
    let A : ℕ := q ^ (2 * e + 1)
    let B : ℕ := (q - 1) * k - 1
    let C : ℕ := 2 * (q - 1) * k * (P.s * P.v ^ 2)
    1 ≤ k ∧ 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
    radical (A * B * C) ≤ 2 * q * (q - 1) ^ 2 * k ^ 2 * P.s * P.v ∧
    radical (A * B * C) < 8 * n ^ 6 ∧
    P.p ^ 3 * q ^ (2 * e) < 4 * P.v ^ 2 * n := by
  intro k A B C
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_h1abc hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hk_eq : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvd
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_h1abc hq_prime (2 * e)
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hk_eq; omega
    · exact hp
  have hA_pos : 0 < A := pow_pos hq_prime.pos _
  have hqk_ge2 : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hgeom : 1 + (q - 1) * (k * P.p) = A := by
    dsimp only [A]; rw [hk_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hABC_eq : A + B = C := by
    have h1 : 1 + B = (q - 1) * k := by dsimp only [B]; omega
    calc
      A + B = (1 + (q - 1) * (k * P.p)) + B := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + B) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = C := by dsimp only [C]; ring
  have hcop_AB : Nat.Coprime A B := by
    refine (hq_prime.coprime_iff_not_dvd.mpr fun hqB ↦ ?_).pow_left (2 * e + 1)
    have hqA : q ∣ A := dvd_pow_self q (by omega)
    have hqC : q ∣ C := hABC_eq ▸ dvd_add hqA hqB
    have hq_ndvd_2 : ¬ (q ∣ 2) := fun h ↦ by
      have := Nat.le_of_dvd (by decide) h; omega
    have hq_ndvd_pred : ¬ (q ∣ q - 1) := fun h ↦ by
      have := Nat.le_of_dvd (by omega) h; omega
    have hq_ndvd_k : ¬ (q ∣ k) := fun h ↦ by
      have hqσ : q ∣ σ 1 (q ^ (2 * e)) := hk_eq ▸ dvd_mul_of_dvd_left h P.p
      have hcop := coprime_prime_sigma_one_prime_pow hq_prime (2 * e)
      exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hqσ)
    have h1 : q ∣ 2 * (q - 1) * k ∨ q ∣ P.s * P.v ^ 2 := hq_prime.dvd_mul.mp hqC
    rcases h1 with h2 | hhh
    · rcases hq_prime.dvd_mul.mp h2 with h3 | hk'
      · rcases hq_prime.dvd_mul.mp h3 with h2' | hp'
        · exact hq_ndvd_2 h2'
        · exact hq_ndvd_pred hp'
      · exact hq_ndvd_k hk'
    · exact hq_ndvd_h hhh
  have hrad_self_le : ∀ x : ℕ, 0 < x → radical x ≤ x := fun x hx ↦
    Nat.le_of_dvd hx (radical_dvd_self hx.ne').1
  have hrad_le : radical (A * B * C) ≤ 2 * q * (q - 1) ^ 2 * k ^ 2 * P.s * P.v := by
    have hC_pos : 0 < C := by omega
    have h1 := radical_mul_le (Nat.mul_pos hA_pos hB_pos).ne' hC_pos.ne'
    have h2 := radical_mul_le hA_pos.ne' hB_pos.ne'
    have hq_sub_pos : 0 < q - 1 := by omega
    have hk_pos' : 0 < k := by omega
    have h3 := radical_mul_le (by positivity : 2 * (q - 1) * k ≠ 0)
      (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
    have h4 := radical_mul_le P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')
    have hradA : radical A ≤ q :=
      le_trans (radical_pow_le (2 * e + 1)) (hrad_self_le q hq_prime.pos)
    have hradB : radical B ≤ (q - 1) * k :=
      le_trans (hrad_self_le B hB_pos) (Nat.sub_le _ 1)
    have hrad2qk : radical (2 * (q - 1) * k) ≤ 2 * (q - 1) * k :=
      hrad_self_le _ (by positivity)
    have hrad_sv2 : radical (P.s * P.v ^ 2) ≤ P.s * P.v := by
      calc
        radical (P.s * P.v ^ 2) ≤ radical P.s * radical (P.v ^ 2) := h4
        _ ≤ P.s * radical P.v := Nat.mul_le_mul (hrad_self_le P.s P.hs_pos) (radical_pow_le 2)
        _ ≤ P.s * P.v := Nat.mul_le_mul_left P.s (hrad_self_le P.v P.hv_pos)
    calc
      radical (A * B * C) ≤ radical (A * B) * radical C := h1
      _ ≤ (radical A * radical B) * (radical (2 * (q - 1) * k) * radical (P.s * P.v ^ 2)) :=
          Nat.mul_le_mul h2 h3
      _ ≤ (q * ((q - 1) * k)) * ((2 * (q - 1) * k) * (P.s * P.v)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hradA hradB) (Nat.mul_le_mul hrad2qk hrad_sv2)
      _ = 2 * q * (q - 1) ^ 2 * k ^ 2 * P.s * P.v := by ring
  have hqe_dvd_m : q ^ e ∣ P.m := by
    rw [← heq]; exact Nat.ordProj_dvd P.m q
  have hqe_le_m : q ^ e ≤ P.m := Nat.le_of_dvd hm_pos hqe_dvd_m
  have hq_le_m : q ≤ P.m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq_mem)
  have hrad_lt_n6 : radical (A * B * C) < 8 * n ^ 6 := by
    have hC_pos : 0 < C := by omega
    have hC_lt_2A : C < 2 * A := by
      have hp1_lt : P.p + 1 < 2 * P.p := by have := P.hp_prime.two_le; omega
      have hC_eq : C = (q - 1) * k * (P.p + 1) := by dsimp only [C]; rw [hp1]; ring
      calc
        C = (q - 1) * k * (P.p + 1) := hC_eq
        _ < (q - 1) * k * (2 * P.p) := Nat.mul_lt_mul_of_pos_left hp1_lt (by omega)
        _ = 2 * ((q - 1) * (k * P.p)) := by ring
        _ < 2 * A := by omega
    have hA_lt_n2 : A < n ^ 2 := by
      have hm2_lt_n : P.m ^ 2 < n := by
        have := P.hp_prime.two_le
        have hm2_pos : 0 < P.m ^ 2 := pow_pos hm_pos 2
        nlinarith [hn1]
      have hm_lt_n : P.m < n := by
        have hm_le_sq : P.m ≤ P.m ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left P.m hm_pos
        omega
      calc
        A = q ^ (2 * e) * q := by dsimp only [A]; rw [pow_succ]
        _ = (q ^ e) ^ 2 * q := by rw [← pow_mul, mul_comm e 2]
        _ ≤ P.m ^ 2 * P.m := Nat.mul_le_mul (Nat.pow_le_pow_left hqe_le_m 2) hq_le_m
        _ < n * n := Nat.mul_lt_mul_of_lt_of_lt hm2_lt_n hm_lt_n
        _ = n ^ 2 := by ring
    have hC_lt : C < 2 * n ^ 2 := lt_trans hC_lt_2A (Nat.mul_lt_mul_of_pos_left hA_lt_n2 (by decide))
    have hABC_lt_C3 : A * B * C < C ^ 3 := by
      have hA_lt : A < C := by omega
      have hB_lt : B < C := by omega
      calc
        A * B * C < C * C * C :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hA_lt hB_lt) hC_pos
        _ = C ^ 3 := by ring
    have hC3_lt : C ^ 3 < (2 * n ^ 2) ^ 3 := Nat.pow_lt_pow_left hC_lt (by decide)
    calc
      radical (A * B * C) ≤ A * B * C := hrad_self_le _ (by positivity)
      _ < C ^ 3 := hABC_lt_C3
      _ < (2 * n ^ 2) ^ 3 := hC3_lt
      _ = 8 * n ^ 6 := by ring
  have hp3q2e_lt : P.p ^ 3 * q ^ (2 * e) < 4 * P.v ^ 2 * n := by
    have hcop_q_sv : Nat.Coprime (q ^ e) (P.s * P.v) := by
      refine (hq_prime.coprime_iff_not_dvd.mpr fun h ↦ hq_ndvd_h ?_).pow_left e
      exact dvd_trans h ⟨P.v, by ring⟩
    have hsv_dvd_m : P.s * P.v ∣ P.m := ⟨P.u, by change P.s * P.u * P.v = P.s * P.v * P.u; ring⟩
    have hmul_dvd : q ^ e * (P.s * P.v) ∣ P.m := hcop_q_sv.mul_dvd_of_dvd_of_dvd hqe_dvd_m hsv_dvd_m
    have hmul_le : q ^ e * (P.s * P.v) ≤ P.m := Nat.le_of_dvd hm_pos hmul_dvd
    have hp_lt_p1 : P.p ^ 2 < (P.p + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self P.p) (by decide)
    calc
      P.p ^ 3 * q ^ (2 * e) = P.p * (q ^ e) ^ 2 * P.p ^ 2 := by
          rw [← pow_mul, mul_comm e 2]; ring
      _ < P.p * (q ^ e) ^ 2 * (P.p + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hp_lt_p1
            (Nat.mul_pos P.hp_prime.pos (pow_pos (pow_pos hq_prime.pos e) 2))
      _ = P.p * (q ^ e) ^ 2 * (2 * (P.s * P.v ^ 2)) ^ 2 := by rw [hp1]
      _ = 4 * P.v ^ 2 * (P.p * (q ^ e * (P.s * P.v)) ^ 2) := by ring
      _ ≤ 4 * P.v ^ 2 * (P.p * P.m ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left P.p (Nat.pow_le_pow_left hmul_le 2))
      _ = 4 * P.v ^ 2 * n := by rw [← hn1]
  exact ⟨hk_pos, hA_pos, hB_pos, hABC_eq, hcop_AB, hrad_le, hrad_lt_n6, hp3q2e_lt⟩

/-- **[Blueprint #8 — Classical *abc* Uniform Bound on `H1 (e_q ≥ 3)` (Zero `Poly = 0`)]**:
Assuming ONLY `Assumptions.ABCConjectureStmt` (with zero exceptional hypersurface `Poly = 0`),
for every `e ≥ 3` and `ε > 0`, there exists `C > 0` such that every odd perfect number
`n = p * m ^ 2` with Euler generator `q ∈ m.primeFactors`, `m.factorization q = e`, and
`p ∣ σ 1 (q ^ (2 * e))` satisfies
```
(Assumptions.radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε).
```
Specializes to `11/20 + ε` at `e = 3`, `15/28 + ε` at `e = 4`, and `19/36 + ε` at `e = 5`. -/
theorem odd_perfect_branch_H1_e_ge_three_of_abc
    (hABC : Assumptions.ABCConjectureStmt)
    (e : ℕ) (he : 3 ≤ e) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ p m q : ℕ, p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
          q ∈ m.primeFactors → m.factorization q = e →
          p ∣ σ 1 (q ^ (2 * e)) →
          (Assumptions.radical n : ℝ) ≤
            C * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) := by
  have he_real : (3 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have h8e4_pos : (0 : ℝ) < 8 * (e : ℝ) - 4 := by linarith
  set δ : ℝ := ε * (8 * (e : ℝ) - 4) / 12
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK_pos, hK_abc⟩ := hABC δ hδ_pos
  set K₁ : ℝ := K * (8 : ℝ) ^ δ
  have hK1_pos : 0 < K₁ := by positivity
  set C : ℝ := max 2 ((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * K₁ ^ 2)
  have hC_ge2 : (2 : ℝ) ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hC_ge1 : (1 : ℝ) ≤ C := by linarith
  have hC_ge_rhs : (3 / 2 : ℝ) ^ (4 * e - 7) * 9 * K₁ ^ 2 ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_⟩
  intro n hodd hperf p m q hp hcop hn_eq hq_mem heq hp_dvd
  obtain ⟨P, hPp, hPα, hPm⟩ := exists_params_of_alpha_one_h1abc hodd hperf hp hcop hn_eq
  have hqP : q ∈ P.m.primeFactors := hPm.symm ▸ hq_mem
  have heqP : P.m.factorization q = e := by rw [hPm]; exact heq
  have hp_dvdP : P.p ∣ σ 1 (q ^ (2 * e)) := hPp.symm ▸ hp_dvd
  have hn_pos_nat : 0 < n := hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set a : ℕ := (P.s * P.v ^ 2).factorization q
  by_cases ha2 : 2 ≤ a
  · -- Regime 1: `a ≥ 2` (`q ^ 2 ∣ h`), unconditional exact `1 / 2` bound
    have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hq2_h : q ^ 2 ∣ P.s * P.v ^ 2 :=
      (hq_prime.pow_dvd_iff_le_factorization hh_pos.ne').mpr ha2
    have hrad2 : (radical n) ^ 2 < 3 * n :=
      odd_perfect_branch_H1_radical_sq_lt_three_mul_of_sq_dvd_h hodd P hPα hqP heqP
        (by omega) hp_dvdP hq2_h
    have hrad2_r : (radical n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
      have hnat : (radical n) ^ 2 ≤ 4 * n := by omega
      exact_mod_cast hnat
    have hrad_le_2half : (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le]
      have hhalf : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by norm_num
      rw [hhalf, Real.rpow_one]
      linarith
    have hexp_le : (1 : ℝ) / 2 ≤ (1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε := by
      have : (0 : ℝ) < 1 / (8 * (e : ℝ) - 4) := by positivity
      linarith
    have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    calc
      (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := hrad_le_2half
      _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) :=
          mul_le_mul hC_ge2 hrpow_le (by positivity) hC_pos.le
  · by_cases ha1 : a = 1
    · -- Regime 2: `a = 1` (`q ∥ h`), unconditional `1 / 2 + 1 / (12 * e - 6)` bound
      have hrad_nat : (radical n) ^ (12 * e - 6) < 2 * n ^ (6 * e - 2) :=
        odd_perfect_branch_H1_radical_of_exact_dvd_h hodd P hPα hqP heqP (by omega) hp_dvdP ha1
      have hrad_r : (radical n : ℝ) ^ (12 * e - 6) ≤ 2 * (n : ℝ) ^ (6 * e - 2) := by
        exact_mod_cast hrad_nat.le
      refine le_of_pow_le_pow_left₀ (by omega : 12 * e - 6 ≠ 0) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (12 * e - 6), ← Real.rpow_mul hn_pos.le]
      have h2_le_Cpow : (2 : ℝ) ≤ C ^ (12 * e - 6) :=
        le_trans hC_ge2 (le_self_pow₀ hC_ge1 (by omega))
      have hexp_le : ((6 * e - 2 : ℕ) : ℝ) ≤
          ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * ((12 * e - 6 : ℕ) : ℝ) := by
        have h6e2 : ((6 * e - 2 : ℕ) : ℝ) = 6 * (e : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h12e6 : ((12 * e - 6 : ℕ) : ℝ) = 12 * (e : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h6e2, h12e6]
        have hfrac : (1 : ℝ) / (8 * (e : ℝ) - 4) * (12 * (e : ℝ) - 6) = 3 / 2 := by
          field_simp [h8e4_pos.ne']; ring
        have hε_term : (0 : ℝ) < ε * (12 * (e : ℝ) - 6) := by
          have : (0 : ℝ) < 12 * (e : ℝ) - 6 := by linarith
          positivity
        have hmul_expand :
            ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * (12 * (e : ℝ) - 6) =
              6 * (e : ℝ) - 3 + 1 / (8 * (e : ℝ) - 4) * (12 * (e : ℝ) - 6) +
                ε * (12 * (e : ℝ) - 6) := by ring
        rw [hmul_expand, hfrac]
        linarith
      have hnpow_le : (n : ℝ) ^ (6 * e - 2) ≤
          (n : ℝ) ^ (((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * ((12 * e - 6 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) (6 * e - 2)]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      exact le_trans hrad_r (mul_le_mul h2_le_Cpow hnpow_le (by positivity) (by positivity))
    · -- Regime 3: `a = 0` (`¬ (q ∣ h)`), classical `abc` triple
      have ha0 : a = 0 := by omega
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqP
      have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ by
        have h1 := (hq_prime.dvd_iff_one_le_factorization hh_pos.ne').mp h
        omega
      obtain ⟨hk_pos, hA_pos, hB_pos, hABC_eq, hcop_AB, hrad_le, hrad_lt_n6, hp3q2e_lt⟩ :=
        abc_triple_not_dvd_h_h1abc hodd P hPα hqP heqP hp_dvdP hq_ndvd_h
      set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
      set A : ℕ := q ^ (2 * e + 1)
      set B : ℕ := (q - 1) * k - 1
      set C_abc : ℕ := 2 * (q - 1) * k * (P.s * P.v ^ 2)
      set R : ℕ := radical (A * B * C_abc)
      have habc_raw : (C_abc : ℝ) < K * (R : ℝ) ^ (1 + δ) :=
        hK_abc A B C_abc hA_pos hB_pos hABC_eq hcop_AB
      have hR_pos : (0 : ℝ) < (R : ℝ) := by
        have hABC_pos : 0 < A * B * C_abc := by
          have hC_pos : 0 < C_abc := by omega
          positivity
        exact_mod_cast (radical_dvd_self hABC_pos.ne').2
      have hR_pow_split : (R : ℝ) ^ (1 + δ) = (R : ℝ) ^ δ * (R : ℝ) := by
        rw [Real.rpow_add hR_pos, Real.rpow_one, mul_comm]
      have hR_lt_n6_r : (R : ℝ) ≤ 8 * (n : ℝ) ^ 6 := by
        exact_mod_cast hrad_lt_n6.le
      have hRδ_le : (R : ℝ) ^ δ ≤ (8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ) := by
        calc
          (R : ℝ) ^ δ ≤ (8 * (n : ℝ) ^ 6) ^ δ :=
              Real.rpow_le_rpow hR_pos.le hR_lt_n6_r hδ_pos.le
          _ = (8 : ℝ) ^ δ * ((n : ℝ) ^ (6 : ℕ)) ^ δ :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ) := by
              rw [← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul hn_pos.le]
              norm_num
      have hR_lin_r : (R : ℝ) ≤
          2 * (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) := by
        exact_mod_cast hrad_le
      set M : ℝ := K₁ * (n : ℝ) ^ (6 * δ)
      have hM_pos : 0 < M := by positivity
      have hv_lt : (P.v : ℝ) < M * (q : ℝ) ^ 2 * (k : ℝ) := by
        have hq_pred_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
          have := hq_prime.two_le; exact_mod_cast (show 0 < q - 1 by omega)
        have hq_pred_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        have hfac_pos : (0 : ℝ) < 2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ) := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          have : (0 : ℝ) < (P.s : ℝ) := by exact_mod_cast P.hs_pos
          have : (0 : ℝ) < (P.v : ℝ) := by exact_mod_cast P.hv_pos
          positivity
        have hC_cast : (C_abc : ℝ) =
            (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) := by
          dsimp only [C_abc]; push_cast; ring
        have hstep : (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) <
            (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) *
              (M * (q : ℝ) ^ 2 * (k : ℝ)) := by
          calc
            (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ)
              = (C_abc : ℝ) := hC_cast.symm
            _ < K * ((R : ℝ) ^ δ * (R : ℝ)) := by rwa [hR_pow_split] at habc_raw
            _ ≤ K * (((8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ)) *
                  (2 * (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hRδ_le hR_lin_r hR_pos.le (by positivity)) hK_pos.le
            _ = (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) *
                  (M * (q : ℝ) * ((q - 1 : ℕ) : ℝ) * (k : ℝ)) := by dsimp only [M, K₁]; ring
            _ ≤ (2 * ((q - 1 : ℕ) : ℝ) * (k : ℝ) * (P.s : ℝ) * (P.v : ℝ)) *
                  (M * (q : ℝ) ^ 2 * (k : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
                have h1 : (q : ℝ) * ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
                  rw [sq]; exact mul_le_mul_of_nonneg_left hq_pred_le (Nat.cast_nonneg q)
                have h2 : M * ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) * (k : ℝ) ≤
                    M * (q : ℝ) ^ 2 * (k : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1 hM_pos.le) (Nat.cast_nonneg k)
                linarith
        exact lt_of_mul_lt_mul_left hstep hfac_pos.le
      -- Combine `P.p ^ 3 * q ^ (2 * e) < 4 * P.v ^ 2 * n`, `hv_lt`, and `2 * k * P.p < 3 * q ^ (2 * e)`
      have hq_odd : Odd q := by
        have hqdvd : q ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqP) (by decide)) _
        exact odd_of_dvd_odd_h1abc hodd hqdvd
      have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
      have h2kp_lt : 2 * (k * P.p) < 3 * q ^ (2 * e) := by
        have hk_eq : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvdP
        rw [hk_eq]
        exact two_mul_sigma_lt_three_mul_h1abc hq_prime hq3 (2 * e)
      have hkp_r : (k : ℝ) * (P.p : ℝ) < (3 / 2 : ℝ) * (q : ℝ) ^ (2 * e) := by
        have h : (2 : ℝ) * ((k : ℝ) * (P.p : ℝ)) < 3 * (q : ℝ) ^ (2 * e) := by exact_mod_cast h2kp_lt
        linarith
      have hp_lt_q2e : (P.p : ℝ) < (3 / 2 : ℝ) * (q : ℝ) ^ (2 * e) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hp_le_kp : (P.p : ℝ) ≤ (k : ℝ) * (P.p : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg P.p) hk1
        exact lt_of_le_of_lt hp_le_kp hkp_r
      have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hp5_lt : (P.p : ℝ) ^ 5 < 9 * M ^ 2 * (q : ℝ) ^ (2 * e + 4) * (n : ℝ) := by
        have hp3_r : (P.p : ℝ) ^ 3 * (q : ℝ) ^ (2 * e) < 4 * (P.v : ℝ) ^ 2 * (n : ℝ) := by
          exact_mod_cast hp3q2e_lt
        have hv2_lt : (P.v : ℝ) ^ 2 < (M * (q : ℝ) ^ 2 * (k : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg P.v) (by decide)
        have hkp2_lt : ((k : ℝ) * (P.p : ℝ)) ^ 2 < ((3 / 2 : ℝ) * (q : ℝ) ^ (2 * e)) ^ 2 :=
          pow_lt_pow_left₀ hkp_r (by positivity) (by decide)
        have hmul : (q : ℝ) ^ (2 * e) * (P.p : ℝ) ^ 5 <
            (q : ℝ) ^ (2 * e) * (9 * M ^ 2 * (q : ℝ) ^ (2 * e + 4) * (n : ℝ)) := by
          calc
            (q : ℝ) ^ (2 * e) * (P.p : ℝ) ^ 5
              = ((P.p : ℝ) ^ 3 * (q : ℝ) ^ (2 * e)) * (P.p : ℝ) ^ 2 := by ring
            _ < (4 * (P.v : ℝ) ^ 2 * (n : ℝ)) * (P.p : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_right hp3_r (by positivity)
            _ < (4 * (M * (q : ℝ) ^ 2 * (k : ℝ)) ^ 2 * (n : ℝ)) * (P.p : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv2_lt (by norm_num)) hn_pos)
                  (by positivity)
            _ = 4 * M ^ 2 * (q : ℝ) ^ 4 * ((k : ℝ) * (P.p : ℝ)) ^ 2 * (n : ℝ) := by ring
            _ < 4 * M ^ 2 * (q : ℝ) ^ 4 * ((3 / 2 : ℝ) * (q : ℝ) ^ (2 * e)) ^ 2 * (n : ℝ) :=
                mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_left hkp2_lt (by positivity)) hn_pos
            _ = (q : ℝ) ^ (2 * e) * (9 * M ^ 2 * ((q : ℝ) ^ (2 * e) * (q : ℝ) ^ 4) * (n : ℝ)) := by
                ring
            _ = (q : ℝ) ^ (2 * e) * (9 * M ^ 2 * (q : ℝ) ^ (2 * e + 4) * (n : ℝ)) := by
                rw [← pow_add]
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      -- Combine with `q ^ (2 * e - 2) * rad^2 ≤ P.p * n` at exponent `4 * e - 2` (`8 * e - 4` for `rad`)
      have hrad_q : (q : ℝ) ^ (2 * e - 2) * (radical n : ℝ) ^ 2 ≤ (P.p : ℝ) * (n : ℝ) := by
        exact_mod_cast q_pow_pred_sq_mul_rad_sq_le_h1abc P hPα hqP heqP
      have hrad_q2 : (radical n : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) := by
        have hq_split : (q : ℝ) ^ (2 * e) = (q : ℝ) ^ (2 * e - 2) * (q : ℝ) ^ 2 := by
          rw [← pow_add, show 2 * e - 2 + 2 = 2 * e by omega]
        have hmul : (q : ℝ) ^ (2 * e - 2) * (radical n : ℝ) ^ 2 ≤
            (q : ℝ) ^ (2 * e - 2) * ((3 / 2 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) := by
          calc
            (q : ℝ) ^ (2 * e - 2) * (radical n : ℝ) ^ 2 ≤ (P.p : ℝ) * (n : ℝ) := hrad_q
            _ ≤ ((3 / 2 : ℝ) * (q : ℝ) ^ (2 * e)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hp_lt_q2e.le hn_pos.le
            _ = (q : ℝ) ^ (2 * e - 2) * ((3 / 2 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) := by
                rw [hq_split]; ring
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hrad_pow_final : (radical n : ℝ) ^ (8 * e - 4) ≤
          ((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * M ^ 2) * (n : ℝ) ^ (4 * e - 1) := by
        have hpow5 : ((q : ℝ) ^ (2 * e - 2) * (radical n : ℝ) ^ 2) ^ 5 ≤
            ((P.p : ℝ) * (n : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hrad_q 5
        have hpowA : ((radical n : ℝ) ^ 2) ^ (4 * e - 7) ≤
            ((3 / 2 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) ^ (4 * e - 7) :=
          pow_le_pow_left₀ (by positivity) hrad_q2 (4 * e - 7)
        have hrad_exp : 10 + 2 * (4 * e - 7) = 8 * e - 4 := by omega
        have hn_exp : 1 + 5 + (4 * e - 7) = 4 * e - 1 := by omega
        have hq_exp : (2 * e + 4) + 2 * (4 * e - 7) = 5 * (2 * e - 2) := by omega
        have hmul : (q : ℝ) ^ (5 * (2 * e - 2)) * (radical n : ℝ) ^ (8 * e - 4) ≤
            (q : ℝ) ^ (5 * (2 * e - 2)) *
              (((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * M ^ 2) * (n : ℝ) ^ (4 * e - 1)) := by
          calc
            (q : ℝ) ^ (5 * (2 * e - 2)) * (radical n : ℝ) ^ (8 * e - 4)
              = ((q : ℝ) ^ (2 * e - 2) * (radical n : ℝ) ^ 2) ^ 5 *
                  ((radical n : ℝ) ^ 2) ^ (4 * e - 7) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * e - 2) 5,
                    mul_assoc, ← pow_add, hrad_exp]
            _ ≤ ((P.p : ℝ) * (n : ℝ)) ^ 5 *
                  ((3 / 2 : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) ^ (4 * e - 7) :=
                mul_le_mul hpow5 hpowA (by positivity) (by positivity)
            _ = (P.p : ℝ) ^ 5 * ((3 / 2 : ℝ) ^ (4 * e - 7) *
                  (q : ℝ) ^ (2 * (4 * e - 7)) * (n : ℝ) ^ (5 + (4 * e - 7))) := by
                rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ (9 * M ^ 2 * (q : ℝ) ^ (2 * e + 4) * (n : ℝ)) *
                  ((3 / 2 : ℝ) ^ (4 * e - 7) * (q : ℝ) ^ (2 * (4 * e - 7)) *
                    (n : ℝ) ^ (5 + (4 * e - 7))) :=
                mul_le_mul_of_nonneg_right hp5_lt.le (by positivity)
            _ = ((q : ℝ) ^ (2 * e + 4) * (q : ℝ) ^ (2 * (4 * e - 7))) *
                  (((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * M ^ 2) *
                    ((n : ℝ) ^ 1 * (n : ℝ) ^ (5 + (4 * e - 7)))) := by ring
            _ = (q : ℝ) ^ (5 * (2 * e - 2)) *
                  (((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * M ^ 2) * (n : ℝ) ^ (4 * e - 1)) := by
                rw [← pow_add, hq_exp, ← pow_add, ← add_assoc, hn_exp]
        exact le_of_mul_le_mul_left hmul (by positivity)
      -- Deduce the headline bound by raising the target to `8 * e - 4`
      refine le_of_pow_le_pow_left₀ (by omega : 8 * e - 4 ≠ 0) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (8 * e - 4), ← Real.rpow_mul hn_pos.le]
      have hM2_eq : M ^ 2 = K₁ ^ 2 * (n : ℝ) ^ (12 * δ) := by
        dsimp only [M]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (6 * δ)) 2, ← Real.rpow_mul hn_pos.le]
        have h62 : 6 * δ * ((2 : ℕ) : ℝ) = 12 * δ := by push_cast; ring
        rw [h62]
      have hexp_eq :
          ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * ((8 * e - 4 : ℕ) : ℝ) =
            ((4 * e - 1 : ℕ) : ℝ) + 12 * δ := by
        have h8 : ((8 * e - 4 : ℕ) : ℝ) = 8 * (e : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h4 : ((4 * e - 1 : ℕ) : ℝ) = 4 * (e : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h8, h4]
        dsimp only [δ]
        field_simp [h8e4_pos.ne']
        ring
      have hC_pow : (3 / 2 : ℝ) ^ (4 * e - 7) * 9 * K₁ ^ 2 ≤ C ^ (8 * e - 4) :=
        le_trans hC_ge_rhs (le_self_pow₀ hC_ge1 (by omega))
      calc
        (radical n : ℝ) ^ (8 * e - 4)
          ≤ ((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * M ^ 2) * (n : ℝ) ^ (4 * e - 1) := hrad_pow_final
        _ = ((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * K₁ ^ 2) *
              ((n : ℝ) ^ (((4 * e - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (12 * δ)) := by
            rw [hM2_eq, Real.rpow_natCast]; ring
        _ = ((3 / 2 : ℝ) ^ (4 * e - 7) * 9 * K₁ ^ 2) *
              (n : ℝ) ^ (((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * ((8 * e - 4 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hn_pos, hexp_eq]
        _ ≤ C ^ (8 * e - 4) *
              (n : ℝ) ^ (((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε) * ((8 * e - 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_pow (by positivity)

/-! ### Block 4 — Concrete Specializations (`e = 3 → 11/20 + ε`, `e = 4 → 15/28 + ε`, `e = 5 → 19/36 + ε`) -/

/-- **Specialization `e = 3` (`11/20 + ε`, zero `Poly = 0`)**:
under `Assumptions.ABCConjectureStmt`, every odd perfect number in `H1` with `m.factorization q = 3`
satisfies `(radical n : ℝ) ≤ C * (n : ℝ) ^ (11 / 20 + ε)`. -/
theorem odd_perfect_branch_H1_e_eq_three_of_abc
    (hABC : Assumptions.ABCConjectureStmt) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ p m q : ℕ, p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
          q ∈ m.primeFactors → m.factorization q = 3 →
          p ∣ σ 1 (q ^ 6) →
          (Assumptions.radical n : ℝ) ≤ C * (n : ℝ) ^ ((11 : ℝ) / 20 + ε) := by
  obtain ⟨C, hC, hbound⟩ := odd_perfect_branch_H1_e_ge_three_of_abc hABC 3 (by decide) ε hε
  refine ⟨C, hC, fun n hodd hperf p m q hp hcop hn hq heq hpd ↦ ?_⟩
  have h1 := hbound n hodd hperf p m q hp hcop hn hq heq hpd
  have hexp : (1 : ℝ) / 2 + 1 / (8 * ((3 : ℕ) : ℝ) - 4) + ε = (11 : ℝ) / 20 + ε := by norm_num
  rwa [hexp] at h1

/-- **Specialization `e = 4` (`15/28 + ε`, zero `Poly = 0`)**:
under `Assumptions.ABCConjectureStmt`, every odd perfect number in `H1` with `m.factorization q = 4`
satisfies `(radical n : ℝ) ≤ C * (n : ℝ) ^ (15 / 28 + ε)`. -/
theorem odd_perfect_branch_H1_e_eq_four_of_abc
    (hABC : Assumptions.ABCConjectureStmt) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ p m q : ℕ, p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
          q ∈ m.primeFactors → m.factorization q = 4 →
          p ∣ σ 1 (q ^ 8) →
          (Assumptions.radical n : ℝ) ≤ C * (n : ℝ) ^ ((15 : ℝ) / 28 + ε) := by
  obtain ⟨C, hC, hbound⟩ := odd_perfect_branch_H1_e_ge_three_of_abc hABC 4 (by decide) ε hε
  refine ⟨C, hC, fun n hodd hperf p m q hp hcop hn hq heq hpd ↦ ?_⟩
  have h1 := hbound n hodd hperf p m q hp hcop hn hq heq hpd
  have hexp : (1 : ℝ) / 2 + 1 / (8 * ((4 : ℕ) : ℝ) - 4) + ε = (15 : ℝ) / 28 + ε := by norm_num
  rwa [hexp] at h1

/-- **Specialization `e = 5` (`19/36 + ε`, zero `Poly = 0`)**:
under `Assumptions.ABCConjectureStmt`, every odd perfect number in `H1` with `m.factorization q = 5`
satisfies `(radical n : ℝ) ≤ C * (n : ℝ) ^ (19 / 36 + ε)`. -/
theorem odd_perfect_branch_H1_e_eq_five_of_abc
    (hABC : Assumptions.ABCConjectureStmt) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ p m q : ℕ, p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
          q ∈ m.primeFactors → m.factorization q = 5 →
          p ∣ σ 1 (q ^ 10) →
          (Assumptions.radical n : ℝ) ≤ C * (n : ℝ) ^ ((19 : ℝ) / 36 + ε) := by
  obtain ⟨C, hC, hbound⟩ := odd_perfect_branch_H1_e_ge_three_of_abc hABC 5 (by decide) ε hε
  refine ⟨C, hC, fun n hodd hperf p m q hp hcop hn hq heq hpd ↦ ?_⟩
  have h1 := hbound n hodd hperf p m q hp hcop hn hq heq hpd
  have hexp : (1 : ℝ) / 2 + 1 / (8 * ((5 : ℕ) : ℝ) - 4) + ε = (19 : ℝ) / 36 + ε := by norm_num
  rwa [hexp] at h1

end Strategy.Proofs
