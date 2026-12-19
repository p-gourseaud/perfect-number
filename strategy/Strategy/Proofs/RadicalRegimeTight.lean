module

public import Strategy.Proofs.RadicalRegimeCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Track 4 — Tight Radical Regime V4 (`2621440 / 2^21`, `327 * K^4`, 3-adic breakthrough & 31/50 dichotomy)

Major improvement in pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero `instance`) over `RadicalRegimeTightV3`:
- **Block 0**: `_v4` foundation, Euler-prime bounds (`3481/3541`, `49/19`, `361/127`, `q % 3 = 2`);
- **Block 1**: unconditional destruction of Primal Wall #1 `H2a` and `5 ≤ α ∨ Branch H → rad^50 < n^31` (ZERO `10^17`);
- **Block 2**: closure of `6/7` `C2` sub-branches under `31/50`, `C2(2d-iii)` upgrade (`130321*p^4 < 258064*n < 2*n`, `1.29B`), and `K^4` / `p ≤ 61` bridges (ZERO `10^17`);
- **Block 3**: complete `C1` descent (`327 * K^4`), Master Dichotomy, and Single Lever (`n ≤ K^100 → rad^50 < n^31`, ZERO `10^17`);
- **Block 4**: 3-adic breakthrough (`3 * r^(f-1) * rad ≤ p * m`), Pocklington `< 2^20`, complete closure of `H2a`, `H2b`, `H1`, `5 ≤ α` → `odd_perfect_radical_pow_eight_tight_v4` (`2621440` & `2^21`);
- **Block 5**: even perfect numbers & dual optimality (`33550336`, `8589869056`), `ℚ` LP certificates, `> 146×` anti-*spoof* filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0a — `_v4` foundation, Euler-prime & `q % 3 = 2` (ZERO `10^17`) -/

private theorem m_pos_v4 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_v4 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_v4 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_v4 hodd hqdvd

private theorem alpha_one_basic_eqs_v4 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_v4 {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_four_v4 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_eight_fac_v4 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem two_mul_sigma_prime_pow_lt_three_mul_v4 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem linear_sigma_prime_pow_lt_v4 {r c : ℕ} (hr : r.Prime) (hrc : c ≤ r) (hc2 : 2 ≤ c)
    (e : ℕ) : (c - 1) * σ 1 (r ^ e) < c * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hcr : (c - 1) * r ≤ c * (r - 1) := by
    have h1 : (c - 1) * r + r = c * r := by
      calc (c - 1) * r + r = (c - 1 + 1) * r := by ring
        _ = c * r := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : c * (r - 1) + c = c * r := by
      calc c * (r - 1) + c = c * (r - 1 + 1) := by ring
        _ = c * r := by rw [Nat.sub_add_cancel hr.pos]
    omega
  have hmul : (r - 1) * ((c - 1) * σ 1 (r ^ e)) < (r - 1) * (c * r ^ e) := by
    calc (r - 1) * ((c - 1) * σ 1 (r ^ e)) = (c - 1) * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < (c - 1) * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by omega)
      _ = ((c - 1) * r) * r ^ e := by ring
      _ ≤ (c * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hcr
      _ = (r - 1) * (c * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_m_prod_v4 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_v4 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem radical_sq_le_225_v4 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc 225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem pow_pred_mul_radical_le_v4 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) * radical m ≤ m := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge1 : 1 ≤ m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : q ^ (m.factorization q - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hq, ← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
      have hne : m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem mul_pow_pred_mul_radical_le_v4 {m r t : ℕ} (hm0 : m ≠ 0)
    (hr : r ∈ m.primeFactors) (ht : t ∈ m.primeFactors) (hne : r ≠ t) :
    r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ≤ m := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht
  have hr_ge1 : 1 ≤ m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hr)
  have ht_ge1 : 1 ≤ m.factorization t :=
    (ht_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors ht)
  have ht_er : t ∈ m.primeFactors.erase r := Finset.mem_erase.mpr ⟨Ne.symm hne, ht⟩
  have hdvd : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p) ht_er]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p ^ m.factorization p) ht_er]
    have hL : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) *
        (r * (t * ∏ x ∈ (m.primeFactors.erase r).erase t, x)) =
        (r ^ (m.factorization r - 1) * r) * ((t ^ (m.factorization t - 1) * t) *
          ∏ x ∈ (m.primeFactors.erase r).erase t, x) := by ring
    rw [hL, ← pow_succ, Nat.sub_add_cancel hr_ge1, ← pow_succ, Nat.sub_add_cancel ht_ge1]
    refine mul_dvd_mul_left _ (mul_dvd_mul_left _ ?_)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
    have hs_in : s ∈ m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hne' : m.factorization s ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
    exact dvd_pow_self s hne'
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem rad_pow50_lt_n_pow31_of_pow_bound_v4 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (hab : 50 * b ≤ 31 * a) :
    (radical n) ^ 50 < n ^ 31 := by
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 50 ≠ 0)
  have hle : n ^ (50 * b) ≤ n ^ (31 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 50) ^ a < (n ^ 31) ^ a := by
    calc ((radical n) ^ 50) ^ a = ((radical n) ^ a) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 50 := hpow
      _ = n ^ (50 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (31 * a) := hle
      _ = (n ^ 31) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

private theorem rad_pow32_lt_n_pow19_of_pow_v4 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (hab : 32 * b ≤ 19 * a) :
    (radical n) ^ 32 < n ^ 19 := by
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 32 ≠ 0)
  have hle : n ^ (32 * b) ≤ n ^ (19 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 32) ^ a < (n ^ 19) ^ a := by
    calc ((radical n) ^ 32) ^ a = ((radical n) ^ a) ^ 32 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 32 := hpow
      _ = n ^ (32 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (19 * a) := hle
      _ = (n ^ 19) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

/-- **[Block 0 — Thm 1]**: For every odd prime `q > 3` and prime `p ≡ 1 [4]`
with `p ∣ q ^ 2 + q + 1`, we uniformly have `3481 * p ≤ 3541 * q ^ 2` (equality at `q = 59, p = 3541`). -/
theorem euler_prime_le_3541_div_3481_mul_sq_of_gt_three
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_odd : Odd q)
    (hq3 : 3 < q) (hdvd : p ∣ q ^ 2 + q + 1) : 3481 * p ≤ 3541 * q ^ 2 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨a, rfl⟩ := hq_odd; exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hquad_odd) (hk ▸ Even.mul_left hev p)
    · exact hod
  by_cases hk1 : k = 1
  · have hp_eq : p = q ^ 2 + q + 1 := by rw [hk1, mul_one] at hk; exact hk.symm
    have hq_m3 : q % 3 = 2 := by
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hne1 : q % 3 ≠ 1 := by
        intro h1
        have h3p : 3 ∣ p := by
          rw [hp_eq]
          have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
            rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, h1]
          exact Nat.dvd_of_mod_eq_zero hmod
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p
        omega
      omega
    have hq_m4 : q % 4 = 3 := by
      have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
      interval_cases h4 : q % 4
      · omega
      · exfalso
        have hmod : (q ^ 2 + q + 1) % 4 = 3 := by
          rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, h4]
        omega
      · omega
      · rfl
    have hq59 : 59 ≤ q := by
      by_contra hlt59
      have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
      · rw [show 23 ^ 2 + 23 + 1 = 7 * 79 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
      · exact absurd hq (by norm_num)
      · rw [show 47 ^ 2 + 47 + 1 = 37 * 61 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
    have hid : 3481 * (q ^ 2 + q + 1) + (q - 59) * (60 * q + 59) = 3541 * q ^ 2 := by
      zify [hq59]; ring
    rw [hp_eq]; omega
  · have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
    have h3p : 3 * p ≤ q ^ 2 + q + 1 := by
      calc 3 * p = p * 3 := by ring
        _ ≤ p * k := Nat.mul_le_mul_left p hk3
        _ = q ^ 2 + q + 1 := hk.symm
    have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp hq_odd; omega
    have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    have hquad_lt : q ^ 2 + q + 1 < 2 * q ^ 2 := by omega
    have h3p_lt : 3 * p < 2 * q ^ 2 := lt_of_le_of_lt h3p hquad_lt
    linarith

/-- **[Block 0 — Thm 2 (`q % 3 = 1`)]**: For every prime `q ≡ 1 [3]` and prime `p ≡ 1 [4]`
with `p ∣ q ^ 2 + q + 1`:
  (1) `3 * p ≤ q ^ 2 + q + 1 ∧ 49 * p ≤ 19 * q ^ 2`;
  (2) `(q = 13 ∧ p = 61) ∨ (19 ≤ q ∧ 361 * p ≤ 127 * q ^ 2)`. -/
theorem euler_prime_mod_three_eq_one_bounds
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_m3 : q % 3 = 1)
    (hdvd : p ∣ q ^ 2 + q + 1) :
    (3 * p ≤ q ^ 2 + q + 1 ∧ 49 * p ≤ 19 * q ^ 2) ∧
    ((q = 13 ∧ p = 61) ∨ (19 ≤ q ∧ 361 * p ≤ 127 * q ^ 2)) := by
  have h3_dvd : 3 ∣ q ^ 2 + q + 1 := by
    have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, hq_m3]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hp_ne3 : p ≠ 3 := by omega
  have h3p_dvd : 3 * p ∣ q ^ 2 + q + 1 :=
    ((Nat.coprime_primes (by norm_num) hp).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd h3_dvd hdvd
  have h3p_le : 3 * p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) h3p_dvd
  have hq7 : 7 ≤ q := by
    have := hq.two_le
    by_contra hlt
    have h4 : q = 4 := by omega
    rw [h4] at hq; exact absurd hq (by norm_num)
  have h49 : 49 * p ≤ 19 * q ^ 2 := by
    have hid : 49 * (q ^ 2 + q + 1) + (q - 7) * (8 * q + 7) = 3 * (19 * q ^ 2) := by
      zify [hq7]; ring
    have hmul : 3 * (49 * p) ≤ 3 * (19 * q ^ 2) := by
      calc 3 * (49 * p) = 49 * (3 * p) := by ring
        _ ≤ 49 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 49 h3p_le
        _ ≤ 3 * (19 * q ^ 2) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  refine ⟨⟨h3p_le, h49⟩, ?_⟩
  by_cases hq19 : 19 ≤ q
  · right
    have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 3 * (127 * q ^ 2) := by
      zify [hq19]; ring
    have hmul : 3 * (361 * p) ≤ 3 * (127 * q ^ 2) := by
      calc 3 * (361 * p) = 361 * (3 * p) := by ring
        _ ≤ 361 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 361 h3p_le
        _ ≤ 3 * (127 * q ^ 2) := by omega
    exact ⟨hq19, Nat.le_of_mul_le_mul_left hmul (by decide)⟩
  · left
    have hq_cases : q = 7 ∨ q = 10 ∨ q = 13 ∨ q = 16 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl
    · exfalso
      rcases hp.dvd_mul.mp (by simpa only [show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] using hdvd) with h3 | h19
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19; omega
    · exact False.elim (absurd hq (by norm_num))
    · rcases hp.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hdvd) with h3 | h61
      · exfalso; have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3; omega
      · exact ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h61⟩
    · exact False.elim (absurd hq (by norm_num))

/-- **[Block 0 — Thm 3]**: If `q` is prime and `q % 3 = 2`, then `¬ (q ∣ t ^ 2 + t + 1)` for all `t`. -/
theorem not_dvd_phi3_of_prime_mod_three_eq_two_v4
    {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) (t : ℕ) : ¬ (q ∣ t ^ 2 + t + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) = 0 := by
    have h1 : ((t ^ 2 + t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h1; exact h1
  have ht_ne0 : (t : ZMod q) ≠ 0 := by
    intro h0; rw [h0] at hzero; norm_num at hzero
  have ht_ne1 : (t : ZMod q) ≠ 1 := by
    intro h1; rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) ^ 2 + 1 + 1 = ((3 : ℕ) : ZMod q) := by norm_num
      rw [← this]; exact hzero
    have h3q : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3q
    omega
  set u : (ZMod q)ˣ := Units.mk0 (t : ZMod q) ht_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    have hfac : (t : ZMod q) ^ 3 - 1 = ((t : ZMod q) - 1) * ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) := by ring
    rw [hzero, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
    exact ht_ne1 (congrArg Units.val hu1)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime (by norm_num)).mp hord_dvd3 with h1 | h3
    · exact absurd h1 hord_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    exact h1
  omega

/-! ### Block 0b + Block 1a — Brauer/σ helpers & `H2a` core (`e_t = 1`, 6 cases, ZERO `10^17`) -/

private theorem prime_dvd_finset_prod_v4 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem prime_sq_dvd_finset_prod_v4 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
    (∃ i ∈ s, q ^ 2 ∣ f i) ∨ (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ q ∣ f i ∧ q ∣ f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self q (by decide)) hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hqa : q ∣ f a
    · obtain ⟨t, ht⟩ := hqa
      have hq_rest : q ∣ t * ∏ i ∈ s, f i := by
        rw [sq, ht, mul_assoc] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      rcases hq.dvd_mul.mp hq_rest with hqt | hqs
      · left
        refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        rw [sq, ht]; exact mul_dvd_mul_left q hqt
      · right
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod_v4 s f hq hqs
        exact ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      rcases ih (hcop.dvd_of_dvd_mul_left hdvd) with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

private theorem factorization_prod_apply_v4 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Nat.factorization_one, zero_apply]
  | insert a t ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 ht0, add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem brauer_three_mul_r_rad_le_v4 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) :
    3 * q * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r; unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization r =
        ∑ p ∈ P.m.primeFactors, if r = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = k.factorization r + 1 := by
    intro r hr
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply, hrad_fact r]
    simp only [hr, ↓reduceIte]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_dvd_k : q ∣ k := by
    have : q ^ 1 ∣ k := (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by have := hfact q hq_mem; omega)
    simpa only [pow_one] using this
  obtain ⟨t, ht⟩ := hq_dvd_k
  have ht_odd : Odd t := odd_of_dvd_odd_v4 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hk_eq_q : k = q := by rw [ht, h1, mul_one]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := fun r hr hrq ↦ by
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkr : k.factorization r = 0 := by
        rw [hk_eq_q, Nat.factorization_eq_zero_iff]
        right; left; intro hdvd; exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp hdvd)
      rw [hfact r hr, hkr, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hq_mem he2 hrest
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q_le : 3 * q ≤ k := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht3
  calc 3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q_le)
    _ = P.p * P.m := by rw [hm_eq]

private theorem q_dvd_h_contra_v4 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_v4 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hq_dvd_p1 : q ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hqh 2
  have hk1_dvd : q ∣ k + 1 := by
    have h1 : q ∣ k * (P.p + 1) := dvd_mul_of_dvd_right hq_dvd_p1 k
    have hid : k * (P.p + 1) = q * (q + 1) + (k + 1) := by rw [mul_add, mul_comm k P.p, ← hk]; ring
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp (hid ▸ h1)
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨a, rfl⟩ := hq_odd; exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hquad_odd) (hk ▸ Even.mul_left hev P.p)
    · exact hod
  have h2q_le : 2 * q ≤ k + 1 := by
    obtain ⟨t, ht⟩ := hk1_dvd
    have ht_even : Even t := by
      rcases Nat.even_or_odd t with hev | hod
      · exact hev
      · exfalso
        have hqt_odd : Odd (q * t) := hq_odd.mul hod
        have hk1_even : Even (k + 1) := by obtain ⟨b, rfl⟩ := hk_odd; exact ⟨b + 1, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hqt_odd) (ht ▸ hk1_even)
    obtain ⟨u, hu⟩ := ht_even
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hu; rw [hu] at ht; omega
    rw [hu] at ht
    calc 2 * q = q * 2 := by ring
      _ ≤ q * (u + u) := Nat.mul_le_mul_left q (by omega)
      _ = k + 1 := ht.symm
  have hq_le_p1 : q ≤ P.p + 1 := Nat.le_of_dvd (by omega) hq_dvd_p1
  have hqp : (q - 1) * (2 * q - 1) ≤ q ^ 2 + q + 1 := by
    calc (q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul (by omega) (by omega)
      _ = q ^ 2 + q + 1 := hk.symm
  have hq_sq : q ^ 2 ≤ 4 * q := by zify [hq3] at hqp; nlinarith
  have hq3_eq : q = 3 := by
    have : q ≤ 4 := by
      by_contra h5; push Not at h5
      have : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q h5
      omega
    have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_13 : P.p ∣ 13 := by
    have : q ^ 2 + q + 1 = 13 := by rw [hq3_eq]; decide
    rw [← this]; exact ⟨k, hk⟩
  have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_13
  rw [hq3_eq, hp13] at hq_dvd_p1
  norm_num at hq_dvd_p1

private theorem sigma_coprime_dvd_m_sq_lt_two_mul_v4 {n M : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hM_dvd : M ∣ P.m)
    (hcop : Nat.Coprime M (P.m / M)) : σ 1 (M ^ 2) < 2 * M ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd hm_pos
  set Q : ℕ := P.m / M
  have hm_eq : P.m = M * Q := (Nat.mul_div_cancel' hM_dvd).symm
  have hQ_pos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | hp
    · rw [h0, mul_zero] at hm_eq; omega
    · exact hp
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M ^ 2) * σ 1 (Q ^ 2) := by
    rw [hm_eq, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right 2)
  have hQ2_le : Q ^ 2 ≤ σ 1 (Q ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hQ_pos 2).ne'⟩)
  obtain ⟨_, hp1, hm2, hσm⟩ := alpha_one_basic_eqs_v4 P hα1
  have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm, hm2]; ring
    have hpos : 0 < σ 1 (P.m ^ 2) := by
      rw [hσm]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
    exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
  have hmul : Q ^ 2 * σ 1 (M ^ 2) < Q ^ 2 * (2 * M ^ 2) := by
    calc Q ^ 2 * σ 1 (M ^ 2) ≤ σ 1 (Q ^ 2) * σ 1 (M ^ 2) := Nat.mul_le_mul_right _ hQ2_le
      _ = σ 1 (P.m ^ 2) := by rw [hσ_mul, mul_comm]
      _ < 2 * P.m ^ 2 := hσm_lt
      _ = Q ^ 2 * (2 * M ^ 2) := by rw [hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C * B ≤ A * 225 ^ 4) (h : A * p ^ 4 < B * n) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · omega
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h4 := Nat.pow_le_pow_left h225 4
    have hmul : (A * 225 ^ 4) * (C * (radical n) ^ 8) < (A * 225 ^ 4) * n ^ 5 := by
      calc (A * 225 ^ 4) * (C * (radical n) ^ 8) = C * (A * (225 * (radical n) ^ 2) ^ 4) := by ring
        _ ≤ C * (A * (p * n) ^ 4) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left A h4)
        _ = C * ((A * p ^ 4) * n ^ 4) := by ring
        _ < C * ((B * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 4)) hC
        _ = (C * B) * n ^ 5 := by ring
        _ ≤ (A * 225 ^ 4) * n ^ 5 := Nat.mul_le_mul_right _ hCAB
    exact Nat.lt_of_mul_lt_mul_left hmul

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_v4 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C ^ 2 * B ≤ A * 225 ^ 8) (h : A * p ^ 8 < B * n ^ 2) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C ^ 2 * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · exact absurd hC0 (pow_ne_zero 2 hC.ne')
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h8 := Nat.pow_le_pow_left h225 8
    have hmul : (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 < (A * 225 ^ 8) * (n ^ 5) ^ 2 := by
      calc (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 = C ^ 2 * (A * (225 * (radical n) ^ 2) ^ 8) := by ring
        _ ≤ C ^ 2 * (A * (p * n) ^ 8) := Nat.mul_le_mul_left (C ^ 2) (Nat.mul_le_mul_left A h8)
        _ = C ^ 2 * ((A * p ^ 8) * n ^ 8) := by ring
        _ < C ^ 2 * ((B * n ^ 2) * n ^ 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 8)) (pow_pos hC 2)
        _ = (C ^ 2 * B) * (n ^ 5) ^ 2 := by ring
        _ ≤ (A * 225 ^ 8) * (n ^ 5) ^ 2 := Nat.mul_le_mul_right _ hCAB
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

private theorem h2a_et_eq_one_thirtyone_fiftieths_v4
    {n q r t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (ht_mem : t ∈ P.m.primeFactors) (ht_neq : t ≠ q) (ht_ner : t ≠ r) (het1 : P.m.factorization t = 1)
    (hq_dvd_t : q ∣ σ 1 (t ^ (2 * P.m.factorization t)))
    (hp81 : 81 ≤ P.p)
    (hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n)
    (h2p_q2 : 2 * P.p < 3 * q ^ 2) (h2q_r4 : 2 * q < 3 * r ^ 4) :
    (radical n) ^ 50 < n ^ 31 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
  have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
    rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
  have hσr_eq : σ 1 (r ^ (2 * P.m.factorization r)) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
    rw [hf2]; exact sigma_one_prime_four_v4 hr_prime
  have hσt_eq : σ 1 (t ^ (2 * P.m.factorization t)) = t ^ 2 + t + 1 := by
    rw [het1, mul_one]; exact sigma_one_prime_sq_v4 ht_prime
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := hσq_eq ▸ hp_dvd_σq
  have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := hσt_eq ▸ hq_dvd_t
  have hq_dvd_r4 : q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := hσr_eq ▸ hq_dvd_r
  have hr5 : 5 ≤ r := by
    have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hlt5
    have hr_eq3 : r = 3 := by have := Nat.odd_iff.mp hr_odd; omega
    rw [hr_eq3] at hq_dvd_r4
    have hq11 : q = 11 := by
      have h11 : q ∣ 11 ^ 2 := by simpa only [show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by decide] using hq_dvd_r4
      exact (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp (hq_prime.dvd_of_dvd_pow h11)
    rw [hq11] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp (by simpa only [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] using hp_dvd_quad) with h7 | h19
    · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
    · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
  have ht7 : 7 ≤ t := by
    have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
    by_contra hlt7
    have ht_cases : t = 3 ∨ t = 5 := by have := Nat.odd_iff.mp ht_odd; omega
    rcases ht_cases with rfl | rfl
    · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq_dvd_t2
      rw [hq13] at hp_dvd_quad
      rcases P.hp_prime.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hp_dvd_quad) with h3 | h61
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61; omega
    · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq_dvd_t2
      rw [hq31] at hp_dvd_quad
      rcases P.hp_prime.dvd_mul.mp (by simpa only [show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] using hp_dvd_quad) with h3 | h331
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h331; have := P.hp4; omega
  have hq5 : 5 ≤ q := by
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
    by_contra hlt5
    have hq_eq3 : q = 3 := by have := Nat.odd_iff.mp hq_odd; omega
    rw [hq_eq3] at hp_dvd_quad
    have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad; omega
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
  have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr ht_neq.symm
  have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_prime ht_prime).mpr ht_ner.symm
  have hqrt_dvd : q * r ^ 2 * t ∣ P.m := by
    have hr2_dvd : r ^ 2 ∣ P.m := by rw [← hf2]; exact Nat.ordProj_dvd P.m r
    have h1 : q * r ^ 2 ∣ P.m := (hcop_qr.pow_right 2).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq_mem) hr2_dvd
    exact (hcop_qt.mul_left (hcop_rt.pow_left 2)).mul_dvd_of_dvd_of_dvd h1
      (Nat.dvd_of_mem_primeFactors ht_mem)
  set M_T : ℕ := P.m / (q * r ^ 2 * t)
  have hm_fac : P.m = q * r ^ 2 * t * M_T := (Nat.mul_div_cancel' hqrt_dvd).symm
  have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_MT_qrt : Nat.Coprime (q * r ^ 2 * t) M_T := by
    have hnq : ¬ (q ∣ M_T) := fun ⟨c, hc⟩ ↦ by
      have hq2 : q ^ 2 ∣ P.m := ⟨r ^ 2 * t * c, by rw [hm_fac, hc]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2; omega
    have hnr : ¬ (r ∣ M_T) := fun ⟨c, hc⟩ ↦ by
      have hr3 : r ^ 3 ∣ P.m := ⟨q * t * c, by rw [hm_fac, hc]; ring⟩
      have := (hr_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hr3; omega
    have hnt : ¬ (t ∣ M_T) := fun ⟨c, hc⟩ ↦ by
      have ht2 : t ^ 2 ∣ P.m := ⟨q * r ^ 2 * c, by rw [hm_fac, hc]; ring⟩
      have := (ht_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp ht2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left
      ((hr_prime.coprime_iff_not_dvd.mpr hnr).pow_left 2)).mul_left
      (ht_prime.coprime_iff_not_dvd.mpr hnt)
  obtain ⟨k, hk⟩ := hp_dvd_quad
  obtain ⟨A, hA⟩ := hq_dvd_r
  obtain ⟨B, hB⟩ := hq_dvd_t2
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r ^ 4) * σ 1 (t ^ 2) * σ 1 (M_T ^ 2) := by
    have h1 : P.m ^ 2 = (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := by rw [hm_fac]; ring
    rw [h1, isMultiplicative_sigma.map_mul_of_coprime ((hcop_MT_qrt.pow_left 2).pow_right 2)]
    have h2 : (q * r ^ 2 * t) ^ 2 = (q ^ 2 * r ^ 4) * t ^ 2 := by ring
    rw [h2, isMultiplicative_sigma.map_mul_of_coprime
      (((hcop_qt.pow_left 2).mul_left (hcop_rt.pow_left 4)).pow_right 2)]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr.pow_left 2).pow_right 4)]
  have hσq_k : σ 1 (q ^ 2) = P.p * k := by rw [sigma_one_prime_sq_v4 hq_prime, hk]
  have hσr_A : σ 1 (r ^ 4) = q * A := by rw [← hA, hf2]
  have hσt_B : σ 1 (t ^ 2) = q * B := by rw [sigma_one_prime_sq_v4 ht_prime, hB]
  have hidx_eq : P.index = q ^ 2 * (k * A * B * σ 1 (M_T ^ 2)) := by
    have hmul : P.p * P.index = P.p * (q ^ 2 * (k * A * B * σ 1 (M_T ^ 2))) := by
      rw [← hσm_eq, hσm_fac, hσq_k, hσr_A, hσt_B]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hmaster : (P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)) = r ^ 4 * t ^ 2 * M_T ^ 2 := by
    have hmul : q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2))) =
        q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by
      calc q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)))
          = (P.s * P.v ^ 2) * P.index := by rw [hidx_eq]; ring
        _ = P.m ^ 2 := hm2_eq.symm
        _ = q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by rw [hm_fac]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos 2) hmul
  have hh_lt : P.s * P.v ^ 2 < r ^ 4 * t ^ 2 := by
    have h1 : 625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) ≤ 781 * r ^ 4 := by
      have hid : 625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) +
          (r - 5) * (156 * r ^ 3 + 155 * r ^ 2 + 150 * r + 125) = 781 * r ^ 4 := by
        zify [hr5]; ring
      omega
    have h2 : 49 * (t ^ 2 + t + 1) ≤ 57 * t ^ 2 := by
      have hid : 49 * (t ^ 2 + t + 1) + (t - 7) * (8 * t + 7) = 57 * t ^ 2 := by
        zify [ht7]; ring
      omega
    have hA_pos : 1 ≤ A := by
      rcases Nat.eq_zero_or_pos A with h0 | hp
      · rw [h0, mul_zero, sigma_one_prime_four_v4 hr_prime] at hσr_A; omega
      · exact hp
    have hB_pos : 1 ≤ B := by
      rcases Nat.eq_zero_or_pos B with h0 | hp
      · rw [h0, mul_zero, sigma_one_prime_sq_v4 ht_prime] at hσt_B; omega
      · exact hp
    have hq2_le : 30625 * q ^ 2 ≤ 44517 * (r ^ 4 * t ^ 2) := by
      have hqA : q ≤ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
        rw [← sigma_one_prime_four_v4 hr_prime, hσr_A]; exact Nat.le_mul_of_pos_right q hA_pos
      have hqB : q ≤ t ^ 2 + t + 1 := by
        rw [← sigma_one_prime_sq_v4 ht_prime, hσt_B]; exact Nat.le_mul_of_pos_right q hB_pos
      calc 30625 * q ^ 2 = (625 * q) * (49 * q) := by ring
        _ ≤ (625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1)) * (49 * (t ^ 2 + t + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 625 hqA) (Nat.mul_le_mul_left 49 hqB)
        _ ≤ (781 * r ^ 4) * (57 * t ^ 2) := Nat.mul_le_mul h1 h2
        _ = 44517 * (r ^ 4 * t ^ 2) := by ring
    have h2h_le : 2 * (P.s * P.v ^ 2) ≤ q ^ 2 + q + 2 := by
      have hp_le : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
      have hp1 := (alpha_one_basic_eqs_v4 P hα1).2.1
      omega
    have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    have hq2_strict : 44517 * (q ^ 2 + q + 2) < 61250 * q ^ 2 := by
      have : 25 ≤ q ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hq5 2)
      omega
    have hmul : 89034 * (P.s * P.v ^ 2) < 89034 * (r ^ 4 * t ^ 2) := by
      calc 89034 * (P.s * P.v ^ 2) = 44517 * (2 * (P.s * P.v ^ 2)) := by ring
        _ ≤ 44517 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 44517 h2h_le
        _ < 61250 * q ^ 2 := hq2_strict
        _ = 2 * (30625 * q ^ 2) := by ring
        _ ≤ 2 * (44517 * (r ^ 4 * t ^ 2)) := Nat.mul_le_mul_left 2 hq2_le
        _ = 89034 * (r ^ 4 * t ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrt_dvd_fac : r ∣ k * A * B * σ 1 (M_T ^ 2) ∨ t ∣ k * A * B * σ 1 (M_T ^ 2) := by
    by_contra hnot
    push Not at hnot
    have hcop_fac : Nat.Coprime (r ^ 4 * t ^ 2) (k * A * B * σ 1 (M_T ^ 2)) :=
      ((hr_prime.coprime_iff_not_dvd.mpr hnot.1).pow_left 4).mul_left
        ((ht_prime.coprime_iff_not_dvd.mpr hnot.2).pow_left 2)
    have hdvd_h : r ^ 4 * t ^ 2 ∣ P.s * P.v ^ 2 :=
      hcop_fac.dvd_of_dvd_mul_right (hmaster.symm ▸ dvd_mul_right (r ^ 4 * t ^ 2) (M_T ^ 2))
    have hle := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hdvd_h
    omega
  have hM0 : P.p * q ^ 2 * r ^ 4 * t ^ 2 ≤ n := by
    calc P.p * q ^ 2 * r ^ 4 * t ^ 2 = P.p * (q * r ^ 2 * t) ^ 2 * 1 := by ring
      _ ≤ P.p * (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 M_T hMT_pos)
      _ = P.p * (q * r ^ 2 * t * M_T) ^ 2 := by ring
      _ = n := by rw [← hm_fac, ← hn1]
  have h2q_t2 : 2 * q < 3 * t ^ 2 := by
    have h1 : q ≤ σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_v4 ht_prime]; exact Nat.le_of_dvd (by omega) ⟨B, hB⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 ht_prime ht_odd 2)
  have hσMT_lt : σ 1 (M_T ^ 2) < 2 * M_T ^ 2 := by
    have hMT_dvd : M_T ∣ P.m := ⟨q * r ^ 2 * t, by rw [hm_fac, mul_comm]⟩
    have hdiv_eq : P.m / M_T = q * r ^ 2 * t := by rw [hm_fac, Nat.mul_div_cancel _ hMT_pos]
    exact sigma_coprime_dvd_m_sq_lt_two_mul_v4 P hα1 hMT_dvd (by rw [hdiv_eq]; exact hcop_MT_qrt.symm)
  have hr_nA : ¬ (r ∣ A) := fun hdiv ↦
    (hr_prime.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hr_prime 4))
      (by rw [hσr_A]; exact dvd_mul_of_dvd_right hdiv q)
  have ht_nB : ¬ (t ∣ B) := fun hdiv ↦
    (ht_prime.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow ht_prime 2))
      (by rw [hσt_B]; exact dvd_mul_of_dvd_right hdiv q)
  have hPpos := P.hp_prime.pos
  have hQpos := hq_prime.pos
  have hRpos := hr_prime.pos
  have hTpos := ht_prime.pos
  have hNpos := hperf.2
  rcases hrt_dvd_fac with hr_fac | ht_fac
  · rcases hr_prime.dvd_mul.mp hr_fac with hr_kAB | hr_σMT
    · rcases hr_prime.dvd_mul.mp hr_kAB with hr_kA | hr_B
      · rcases hr_prime.dvd_mul.mp hr_kA with hr_k | hr_A
        · -- Case 1a: r | k => 28/46
          have hr_le_k : r ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr_k
          have hEX : 2 * (P.p * r) < 3 * q ^ 2 := by
            have h1 : P.p * r ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p hr_le_k
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
          have h46 : (radical n) ^ 46 < n ^ 28 := by
            have hM5 := Nat.pow_le_pow_left hM0 5
            have hW23 := Nat.pow_le_pow_left hW2 23
            have hW4_21 := Nat.pow_lt_pow_left h2q_r4 (by decide : 21 ≠ 0)
            have hWt_5 := Nat.pow_lt_pow_left h2q_t2 (by decide : 5 ≠ 0)
            have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
            have hcut : (9 ^ 23 * 2 ^ 44) * (radical n) ^ 46 < (3 ^ 44) * n ^ 28 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) ?_
              calc (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * ((9 ^ 23 * 2 ^ 44) * (radical n) ^ 46)
                  = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 23) *
                      ((2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18) := by ring
                _ ≤ (n ^ 5 * (P.p * n) ^ 23) * ((2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul hM5 hW23)
                _ < (n ^ 5 * (P.p * n) ^ 23) * ((3 * r ^ 4) ^ 21 * (3 * t ^ 2) ^ 5 * (3 * q ^ 2) ^ 18) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt hW4_21 hWt_5) hE18) (by positivity)
                _ = (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * ((3 ^ 44) * n ^ 28) := by ring
            have hc : 3 ^ 44 ≤ 9 ^ 23 * 2 ^ 44 := by norm_num
            exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
          exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hNpos h46 (by decide)
        · exact False.elim (hr_nA hr_A)
      · -- Case 1b: r | B => 31/50
        have hr_le_B : r ≤ B := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hB; omega) hr_B
        have hEX : 2 * (q * r) < 3 * t ^ 2 := by
          have h1 : q * r ≤ σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_v4 ht_prime, hB]; exact Nat.mul_le_mul_left q hr_le_B
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 ht_prime ht_odd 2)
        have hM6 := Nat.pow_le_pow_left hM0 6
        have hW25 := Nat.pow_le_pow_left hW2 25
        have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
        have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
        have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
        have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45) * n ^ 31 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) ?_
          calc (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((9 ^ 25 * 2 ^ 45) * (radical n) ^ 50)
              = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 6 * (9 * r ^ 2 * (radical n) ^ 2) ^ 25) *
                  ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6) := by ring
            _ ≤ (n ^ 6 * (P.p * n) ^ 25) * ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hM6 hW25)
            _ < (n ^ 6 * (P.p * n) ^ 25) * ((3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 * (3 * t ^ 2) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt hW3_19 hW4_20) hE6) (by positivity)
            _ = (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((3 ^ 45) * n ^ 31) := by ring
        have hc : 3 ^ 45 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
    · -- Case 1c: r | σ(M_T^2) => 31/50
      have hr_lt_2MT : r < 2 * M_T ^ 2 := by
        have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
        exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr_σMT) hσMT_lt
      have hEX : P.p * q ^ 2 * r ^ 5 * t ^ 2 < 2 * n := by
        calc P.p * q ^ 2 * r ^ 5 * t ^ 2 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * r := by ring
          _ < (P.p * q ^ 2 * r ^ 4 * t ^ 2) * (2 * M_T ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hr_lt_2MT (by positivity)
          _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have hW25 := Nat.pow_le_pow_left hW2 25
      have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
      have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
      have hWt_6 := Nat.pow_lt_pow_left h2q_t2 (by decide : 6 ≠ 0)
      have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
      have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45 * 2 ^ 6) * n ^ 31 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) ?_
        calc (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((9 ^ 25 * 2 ^ 45) * (radical n) ^ 50)
            = (9 * r ^ 2 * (radical n) ^ 2) ^ 25 *
                ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6) := by ring
          _ ≤ (P.p * n) ^ 25 *
                ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6) :=
                Nat.mul_le_mul_right _ hW25
          _ < (P.p * n) ^ 25 *
                ((3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 * (3 * t ^ 2) ^ 6 * (2 * n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hW3_19 hW4_20) hWt_6) hE6) (by positivity)
          _ = (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((3 ^ 45 * 2 ^ 6) * n ^ 31) := by ring
      have hc : 3 ^ 45 * 2 ^ 6 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
  · rcases ht_prime.dvd_mul.mp ht_fac with ht_kAB | ht_σMT
    · rcases ht_prime.dvd_mul.mp ht_kAB with ht_kA | ht_B
      · rcases ht_prime.dvd_mul.mp ht_kA with ht_k | ht_A
        · -- Case 2a: t | k => 26/44
          have ht_le_k : t ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) ht_k
          have hEX : 2 * (P.p * t) < 3 * q ^ 2 := by
            have h1 : P.p * t ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p ht_le_k
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
          have h44 : (radical n) ^ 44 < n ^ 26 := by
            have hM4 := Nat.pow_le_pow_left hM0 4
            have hW22 := Nat.pow_le_pow_left hW2 22
            have hW4_15 := Nat.pow_lt_pow_left h2q_r4 (by decide : 15 ≠ 0)
            have hWt_13 := Nat.pow_lt_pow_left h2q_t2 (by decide : 13 ≠ 0)
            have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
            have hcut : (9 ^ 22 * 2 ^ 46) * (radical n) ^ 44 < (3 ^ 46) * n ^ 26 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) ?_
              calc (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * ((9 ^ 22 * 2 ^ 46) * (radical n) ^ 44)
                  = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 4 * (9 * r ^ 2 * (radical n) ^ 2) ^ 22) *
                      ((2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18) := by ring
                _ ≤ (n ^ 4 * (P.p * n) ^ 22) * ((2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul hM4 hW22)
                _ < (n ^ 4 * (P.p * n) ^ 22) * ((3 * r ^ 4) ^ 15 * (3 * t ^ 2) ^ 13 * (3 * q ^ 2) ^ 18) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt hW4_15 hWt_13) hE18) (by positivity)
                _ = (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * ((3 ^ 46) * n ^ 26) := by ring
            have hc : 3 ^ 46 ≤ 9 ^ 22 * 2 ^ 46 := by norm_num
            exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
          exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hNpos h44 (by decide)
        · -- Case 2b: t | A => 31/52
          have ht_le_A : t ≤ A := Nat.le_of_dvd (by
            rcases Nat.eq_zero_or_pos A with h0 | hp
            · rw [h0, mul_zero, sigma_one_prime_four_v4 hr_prime] at hσr_A; omega
            · exact hp) ht_A
          have hEX : 2 * (q * t) < 3 * r ^ 4 := by
            have h1 : q * t ≤ σ 1 (r ^ 4) := by rw [hσr_A]; exact Nat.mul_le_mul_left q ht_le_A
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_prime hr_odd 4)
          have h52 : (radical n) ^ 52 < n ^ 31 := by
            have hM5 := Nat.pow_le_pow_left hM0 5
            have hW26 := Nat.pow_le_pow_left hW2 26
            have hW3_21 := Nat.pow_lt_pow_left h2p_q2 (by decide : 21 ≠ 0)
            have hWt_14 := Nat.pow_lt_pow_left h2q_t2 (by decide : 14 ≠ 0)
            have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
            have hcut : (9 ^ 26 * 2 ^ 53) * (radical n) ^ 52 < (3 ^ 53) * n ^ 31 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) ?_
              calc (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * ((9 ^ 26 * 2 ^ 53) * (radical n) ^ 52)
                  = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 26) *
                      ((2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18) := by ring
                _ ≤ (n ^ 5 * (P.p * n) ^ 26) * ((2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul hM5 hW26)
                _ < (n ^ 5 * (P.p * n) ^ 26) * ((3 * q ^ 2) ^ 21 * (3 * t ^ 2) ^ 14 * (3 * r ^ 4) ^ 18) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt hW3_21 hWt_14) hE18) (by positivity)
                _ = (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * ((3 ^ 53) * n ^ 31) := by ring
            have hc : 3 ^ 53 ≤ 9 ^ 26 * 2 ^ 53 := by norm_num
            exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
          exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hNpos h52 (by decide)
      · exact False.elim (ht_nB ht_B)
    · -- Case 2c: t | σ(M_T^2) => 32/52
      have ht_lt_2MT : t < 2 * M_T ^ 2 := by
        have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
        exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos ht_σMT) hσMT_lt
      have hEX : P.p * q ^ 2 * r ^ 4 * t ^ 3 < 2 * n := by
        calc P.p * q ^ 2 * r ^ 4 * t ^ 3 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * t := by ring
          _ < (P.p * q ^ 2 * r ^ 4 * t ^ 2) * (2 * M_T ^ 2) :=
              Nat.mul_lt_mul_of_pos_left ht_lt_2MT (by positivity)
          _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have h52 : (radical n) ^ 52 < n ^ 32 := by
        have hW26 := Nat.pow_le_pow_left hW2 26
        have hW3_20 := Nat.pow_lt_pow_left h2p_q2 (by decide : 20 ≠ 0)
        have hW4_19 := Nat.pow_lt_pow_left h2q_r4 (by decide : 19 ≠ 0)
        have hWt_9 := Nat.pow_lt_pow_left h2q_t2 (by decide : 9 ≠ 0)
        have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
        have hcut : (9 ^ 26 * 2 ^ 48) * (radical n) ^ 52 < (3 ^ 48 * 2 ^ 6) * n ^ 32 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) ?_
          calc (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * ((9 ^ 26 * 2 ^ 48) * (radical n) ^ 52)
              = (9 * r ^ 2 * (radical n) ^ 2) ^ 26 *
                  ((2 * P.p) ^ 20 * (2 * q) ^ 19 * (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6) := by ring
            _ ≤ (P.p * n) ^ 26 *
                  ((2 * P.p) ^ 20 * (2 * q) ^ 19 * (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6) :=
                  Nat.mul_le_mul_right _ hW26
            _ < (P.p * n) ^ 26 *
                  ((3 * q ^ 2) ^ 20 * (3 * r ^ 4) ^ 19 * (3 * t ^ 2) ^ 9 * (2 * n) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hW3_20 hW4_19) hWt_9) hE6) (by positivity)
            _ = (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * ((3 ^ 48 * 2 ^ 6) * n ^ 32) := by ring
        have hc : 3 ^ 48 * 2 ^ 6 ≤ 9 ^ 26 * 2 ^ 48 := by norm_num
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
      exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hNpos h52 (by decide)

/-! ### Block 1b — Destruction of `H2a` & `5 ≤ α ∨ Branch H → rad^50 < n^31` (`ZERO 10^17`) -/

private theorem euler_prime_cube_lt_three_mul_v4 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem h1_rad_pow12_lt_n_pow7_no17_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (he2 : 2 ≤ P.m.factorization q) :
    (radical n) ^ 12 < n ^ 7 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_v4 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have h3q := brauer_three_mul_r_rad_le_v4 hodd hperf P hq_mem he_eq2
    have h2p_q4 : 2 * P.p < 3 * q ^ 4 := by simpa only [he_eq2] using h2p_lt
    have h54 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hmul : (3 * P.p) * (54 * (radical n) ^ 4) < (3 * P.p) * (P.p * n ^ 2) := by
        calc (3 * P.p) * (54 * (radical n) ^ 4) = (2 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (3 * q ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h2p_q4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 3 * (3 * q * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3q 4)
          _ = (3 * P.p) * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = (3 * P.p) * (P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
    have hmul : 54 ^ 3 * (radical n) ^ 12 < 3 * n ^ 7 := by
      calc 54 ^ 3 * (radical n) ^ 12 = (54 * (radical n) ^ 4) ^ 3 := by ring
        _ < (P.p * n ^ 2) ^ 3 := hcube
        _ = P.p ^ 3 * n ^ 6 := by ring
        _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
        _ = 3 * n ^ 7 := by ring
    have hc : 3 ≤ 54 ^ 3 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
  · by_cases he_eq3 : e = 3
    · have h3q2 : 3 * q ^ 2 * radical n ≤ P.p * P.m :=
        (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hq_mem he_eq3).2
      have h2p_q6 : 2 * P.p < 3 * q ^ 6 := by simpa only [he_eq3] using h2p_lt
      have h4p2 : 4 * P.p ^ 2 < 9 * (q ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h2p_q6 (by decide : 2 ≠ 0)
        calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
          _ < (3 * q ^ 6) ^ 2 := hsq
          _ = 9 * (q ^ 2) ^ 6 := by ring
      have h324 : 324 * (radical n) ^ 6 < P.p * n ^ 3 := by
        have hmul : (9 * P.p ^ 2) * (324 * (radical n) ^ 6) < (9 * P.p ^ 2) * (P.p * n ^ 3) := by
          calc (9 * P.p ^ 2) * (324 * (radical n) ^ 6) = (4 * P.p ^ 2) * (3 ^ 6 * (radical n) ^ 6) := by ring
            _ < (9 * (q ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_right h4p2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
            _ = 9 * (3 * q ^ 2 * radical n) ^ 6 := by ring
            _ ≤ 9 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3q2 6)
            _ = (9 * P.p ^ 2) * (P.p * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = (9 * P.p ^ 2) * (P.p * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 11337408 * (radical n) ^ 18 < n ^ 10 := by
        have hcube := Nat.pow_lt_pow_left h324 (by decide : 3 ≠ 0)
        have hmul : 3 * (11337408 * (radical n) ^ 18) < 3 * n ^ 10 := by
          calc 3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p * n ^ 3) ^ 3 := hcube
            _ = P.p ^ 3 * n ^ 9 := by ring
            _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
            _ = 3 * n ^ 10 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hsq := Nat.pow_lt_pow_left h18 (by decide : 2 ≠ 0)
      have hc : 1 ≤ 11337408 ^ 2 * n := Nat.mul_pos (by positivity) hperf.2
      have hcube : (radical n) ^ 36 < (n ^ 7) ^ 3 := by
        have hmul : 11337408 ^ 2 * (radical n) ^ 36 < 11337408 ^ 2 * (n ^ 7) ^ 3 := by
          calc 11337408 ^ 2 * (radical n) ^ 36 = (11337408 * (radical n) ^ 18) ^ 2 := by ring
            _ < (n ^ 10) ^ 2 := hsq
            _ = 1 * n ^ 20 := by ring
            _ ≤ (11337408 ^ 2 * n) * n ^ 20 := Nat.mul_le_mul_right _ hc
            _ = 11337408 ^ 2 * (n ^ 7) ^ 3 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by simpa only [show ((radical n) ^ 12) ^ 3 = (radical n) ^ 36 by ring] using hcube)
    · have he4 : 4 ≤ e := by omega
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_v4 hm_pos.ne' hq_mem
        calc q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p3 : 8 * P.p ^ 3 < 27 * (q ^ (e - 1)) ^ 8 := by
        have hcube := Nat.pow_lt_pow_left h2p_lt (by decide : 3 ≠ 0)
        have hle : q ^ (6 * e) ≤ q ^ (8 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
        calc 8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ < (3 * q ^ (2 * e)) ^ 3 := hcube
          _ = 27 * q ^ (6 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 3 = 6 * e by ring]; ring
          _ ≤ 27 * q ^ (8 * (e - 1)) := Nat.mul_le_mul_left 27 hle
          _ = 27 * (q ^ (e - 1)) ^ 8 := by rw [mul_comm 8 (e - 1), pow_mul]
      have hrad8 : 8 * (radical n) ^ 8 < 27 * P.p * n ^ 4 := by
        have hmul : P.p ^ 3 * (8 * (radical n) ^ 8) < P.p ^ 3 * (27 * P.p * n ^ 4) := by
          calc P.p ^ 3 * (8 * (radical n) ^ 8) = (8 * P.p ^ 3) * (radical n) ^ 8 := by ring
            _ < (27 * (q ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
                Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos hrad_pos 8)
            _ = 27 * (q ^ (e - 1) * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_rad 8)
            _ = P.p ^ 3 * (27 * P.p * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p ^ 3 * (27 * P.p * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h24 : 512 * (radical n) ^ 24 < 59049 * n ^ 13 := by
        have hcube := Nat.pow_lt_pow_left hrad8 (by decide : 3 ≠ 0)
        calc 512 * (radical n) ^ 24 = (8 * (radical n) ^ 8) ^ 3 := by ring
          _ < (27 * P.p * n ^ 4) ^ 3 := hcube
          _ = 19683 * P.p ^ 3 * n ^ 12 := by ring
          _ < 19683 * (3 * n) * n ^ 12 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 12)
          _ = 59049 * n ^ 13 := by ring
      have hn_ge : 6435 ^ 2 ≤ n := by
        have hm := m_ge_6435 n hodd hperf P
        calc 6435 ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm 2
          _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
          _ = n := hn1.symm
      have hc : 59049 ≤ 512 * n := le_trans (by norm_num : 59049 ≤ 512 * 6435 ^ 2) (Nat.mul_le_mul_left 512 hn_ge)
      have hsq : ((radical n) ^ 12) ^ 2 < (n ^ 7) ^ 2 := by
        have hmul : 512 * ((radical n) ^ 12) ^ 2 < 512 * (n ^ 7) ^ 2 := by
          calc 512 * ((radical n) ^ 12) ^ 2 = 512 * (radical n) ^ 24 := by ring
            _ < 59049 * n ^ 13 := h24
            _ ≤ (512 * n) * n ^ 13 := Nat.mul_le_mul_right _ hc
            _ = 512 * (n ^ 7) ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-- **[Block 1 — Thm 4 (Unconditional destruction of Primal Wall #1 H2a, ZERO `10^17`)]**:
Throughout Branch H2a (`α = 1`, `v_q(m) = 1`, `∃ r ≠ q, v_r(m) = 2 ∧ q ∣ σ(r^4)`),
we have `(radical n) ^ 50 < n ^ 31` (`31/50 = 0.620 < 5/8`) without `10^17`. -/
theorem odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    (radical n) ^ 50 < n ^ 31 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have hqh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_v4 hodd P hα1 hq_mem he1 hp_dvd_σq h
  have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
    rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
  have hσr_eq : σ 1 (r ^ (2 * P.m.factorization r)) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
    rw [hf2]; exact sigma_one_prime_four_v4 hr_prime
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := hσq_eq ▸ hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  have h2q_r4 : 2 * q < 3 * r ^ 4 := by
    have h1 : q ≤ σ 1 (r ^ 4) := by rw [sigma_one_prime_four_v4 hr_prime]; exact Nat.le_of_dvd (by omega) (hσr_eq ▸ hq_dvd_r)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_prime hr_odd 4)
  have h3r_rad : 3 * r * radical n ≤ P.p * P.m := brauer_three_mul_r_rad_le_v4 hodd hperf P hr_mem hf2
  have hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
    have hsq := Nat.pow_le_pow_left h3r_rad 2
    have hmul : P.p * (9 * r ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
      calc P.p * (9 * r ^ 2 * (radical n) ^ 2) = P.p * (3 * r * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
  have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
    have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
    have hq2_dvd_d : q ^ 2 ∣ P.index :=
      ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
  have hq2_rest : q ^ 2 ∣ ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) :=
    ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left (hσm_split ▸ hq2_dvd_σm)
  by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))
  · have h2q2_r4 : 2 * q ^ 2 < 3 * r ^ 4 := by
      have h1 : q ^ 2 ≤ σ 1 (r ^ 4) := by rw [sigma_one_prime_four_v4 hr_prime]; exact Nat.le_of_dvd (by omega) (hσr_eq ▸ hq2_r)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_prime hr_odd 4)
    have h4p_r4 : 4 * P.p < 9 * r ^ 4 := by
      calc 4 * P.p = 2 * (2 * P.p) := by ring
        _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (2 * q ^ 2) := by ring
        _ < 3 * (3 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h2q2_r4 (by decide)
        _ = 9 * r ^ 4 := by ring
    have h36 : 36 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hsq := Nat.pow_le_pow_left hW2 2
      have hmul : (9 * P.p) * (36 * (radical n) ^ 4) < (9 * P.p) * (P.p * n ^ 2) := by
        calc (9 * P.p) * (36 * (radical n) ^ 4) = (4 * P.p) * (81 * (radical n) ^ 4) := by ring
          _ < (9 * r ^ 4) * (81 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h4p_r4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 9 * (9 * r ^ 2 * (radical n) ^ 2) ^ 2 := by ring
          _ ≤ 9 * (P.p * n) ^ 2 := Nat.mul_le_mul_left 9 hsq
          _ = (9 * P.p) * (P.p * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
    have hp3 : P.p ^ 3 < 3 * n := by omega
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
      have hmul : 36 ^ 3 * (radical n) ^ 12 < 3 * n ^ 7 := by
        calc 36 ^ 3 * (radical n) ^ 12 = (36 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      have hc : 3 ≤ 36 ^ 3 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h12 (by decide)
  · have hr_er : r ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr_neq, hr_mem⟩
    have hrest_split :
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) =
          σ 1 (r ^ (2 * P.m.factorization r)) *
            ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
      rw [← Finset.mul_prod_erase (P.m.primeFactors.erase q)
        (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hr_er]
    have hq_dvd_r_save : q ∣ σ 1 (r ^ (2 * P.m.factorization r)) := hq_dvd_r
    obtain ⟨A, hA⟩ := hq_dvd_r
    have hq_nA : ¬ (q ∣ A) := fun h ↦ hq2_r (by rw [sq, hA]; exact mul_dvd_mul_left q h)
    have hq_dvd_other :
        q ∣ ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
      have h1 : q * q ∣ q * (A * ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s))) := by
        rw [← sq, ← mul_assoc, ← hA, ← hrest_split]; exact hq2_rest
      have h2 := (Nat.mul_dvd_mul_iff_left hq_prime.pos).mp h1
      exact (hq_prime.coprime_iff_not_dvd.mpr hq_nA).dvd_of_dvd_mul_left h2
    obtain ⟨t, ht_er, hq_dvd_t⟩ := prime_dvd_finset_prod_v4 _ _ hq_prime hq_dvd_other
    have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_erq : t ∈ P.m.primeFactors.erase q := (Finset.mem_erase.mp ht_er).2
    have ht_neq : t ≠ q := (Finset.mem_erase.mp ht_erq).1
    have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_erq).2
    have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
    have het_ge1 : 1 ≤ P.m.factorization t :=
      (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
    by_cases het3 : 3 ≤ P.m.factorization t
    · have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
        hq_mem he1 hp_dvd_σq ht_mem het3 hq_dvd_t).1
      have h18' : (radical n) ^ 18 < n ^ 11 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h18
      exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h18' (by decide)
    · by_cases het2 : P.m.factorization t = 2
      · have h2q_t4 : 2 * q < 3 * t ^ 4 := by
          have hσt : σ 1 (t ^ (2 * P.m.factorization t)) = σ 1 (t ^ 4) := by rw [het2]
          have h1 : q ≤ σ 1 (t ^ 4) := Nat.le_of_dvd (by rw [sigma_one_prime_four_v4 ht_prime]; omega) (hσt ▸ hq_dvd_t)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 ht_prime ht_odd 4)
        have hrt_rad : r * t * radical n ≤ P.p * P.m := by
          have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
          have hdvd_rt : r * t * radical P.m ∣ P.m := by
            unfold radical
            have ht_in_er : t ∈ P.m.primeFactors.erase r := Finset.mem_erase.mpr ⟨ht_ner, ht_mem⟩
            rw [← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p) hr_mem,
                ← Finset.mul_prod_erase (P.m.primeFactors.erase r) (fun p ↦ p) ht_in_er]
            conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
            rw [Finsupp.prod, Nat.support_factorization,
                ← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p ^ P.m.factorization p) hr_mem,
                ← Finset.mul_prod_erase (P.m.primeFactors.erase r) (fun p ↦ p ^ P.m.factorization p) ht_in_er]
            have hL : r * t * (r * (t * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x)) =
                (r ^ 2 * t ^ 2) * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x := by ring
            have hR : r ^ P.m.factorization r * (t ^ P.m.factorization t *
                ∏ x ∈ (P.m.primeFactors.erase r).erase t, x ^ P.m.factorization x) =
                (r ^ 2 * t ^ 2) * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x ^ P.m.factorization x := by
              rw [hf2, het2]; ring
            rw [hL, hR]
            refine mul_dvd_mul_left (r ^ 2 * t ^ 2) (Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_)
            have hs_in : s ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
            have hne : P.m.factorization s ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
            exact dvd_pow_self s hne
          calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd_rt)
        have h8p : 8 * P.p < 27 * (r * t) ^ 4 := by
          calc 8 * P.p = 4 * (2 * P.p) := by ring
            _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
            _ = 3 * ((2 * q) * (2 * q)) := by ring
            _ < 3 * ((3 * r ^ 4) * (3 * t ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_r4 h2q_t4) (by decide)
            _ = 27 * (r * t) ^ 4 := by ring
        have h8rad4 : 8 * (radical n) ^ 4 < 27 * P.p * n ^ 2 := by
          have hmul : P.p * (8 * (radical n) ^ 4) < P.p * (27 * P.p * n ^ 2) := by
            calc P.p * (8 * (radical n) ^ 4) = (8 * P.p) * (radical n) ^ 4 := by ring
              _ < (27 * (r * t) ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h8p (pow_pos hrad_pos 4)
              _ = 27 * (r * t * radical n) ^ 4 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hrt_rad 4)
              _ = P.p * (27 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = P.p * (27 * P.p * n ^ 2) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
        have h12 : (radical n) ^ 12 < n ^ 7 := by
          have hcube := Nat.pow_lt_pow_left h8rad4 (by decide : 3 ≠ 0)
          have hmul : 1402843 * 512 * (radical n) ^ 12 < 19683 * 7082 * n ^ 7 := by
            calc 1402843 * 512 * (radical n) ^ 12 = 1402843 * (8 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (27 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by norm_num)
              _ = 19683 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < 19683 * (7082 * n) * n ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by norm_num)) (pow_pos hperf.2 6)
              _ = 19683 * 7082 * n ^ 7 := by ring
          have hc : 19683 * 7082 ≤ 1402843 * 512 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
        exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h12 (by decide)
      · have het1 : P.m.factorization t = 1 := by omega
        by_cases hp2_le : P.p ^ 2 ≤ P.m
        · have h5 := odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp2_le
          have h5' : (radical n) ^ 5 < n ^ 3 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h5
          exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h5' (by decide)
        · have hm_lt_p2 : P.m < P.p ^ 2 := Nat.lt_of_not_ge hp2_le
          have hm6435 : 6435 ≤ P.m := m_ge_6435 n hodd hperf P
          have hp81 : 81 ≤ P.p := by
            by_contra hlt; push Not at hlt
            have : P.p ^ 2 ≤ 80 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
          exact h2a_et_eq_one_thirtyone_fiftieths_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
            hr_mem hr_neq hf2 hq_dvd_r_save ht_mem ht_neq ht_ner het1 hq_dvd_t hp81 hW2 h2p_q2 h2q_r4

/-- **[Block 1 — Thm 5 (100% of `5 ≤ α ∨ Branch H` → `rad^50 < n^31`, ZERO `10^17`)]** -/
theorem odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcase : 5 ≤ P.α ∨
      (P.α = 1 ∧ ∃ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
        (2 ≤ P.m.factorization q ∨
          (P.m.factorization q = 1 ∧ ∃ r ∈ P.m.primeFactors, r ≠ q ∧
            2 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))))) :
    (radical n) ^ 50 < n ^ 31 := by
  rcases hcase with hα5 | ⟨hα1, q, hq_mem, hp_dvd_σq, hH⟩
  · have h968 := ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hrad2 : (radical n) ^ 2 < n ^ 1 := by
      rw [pow_one]
      have : 0 < (radical n) ^ 2 := pow_pos (radical_dvd_self hperf.2.ne').2 2
      omega
    exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 hrad2 (by decide)
  · rcases hH with he2 | ⟨he1, r, hr_mem, hr_neq, hf2, hq_dvd_r⟩
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
      have h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := by
        have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [sigma_one_prime_pow hq_prime]
          exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hp_dvd_σq))
          (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd (2 * P.m.factorization q))
      have h12 := h1_rad_pow12_lt_n_pow7_no17_v4 n hodd hperf P hα1 hq_mem h2p_lt he2
      exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h12 (by decide)
    · by_cases hf_eq2 : P.m.factorization r = 2
      · exact odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a n hodd hperf P hα1
          hq_mem he1 hp_dvd_σq hr_mem hr_neq hf_eq2 hq_dvd_r
      · have hf3 : 3 ≤ P.m.factorization r := by omega
        have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
          hq_mem he1 hp_dvd_σq hr_mem hf3 hq_dvd_r).1
        have h18' : (radical n) ^ 18 < n ^ 11 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h18
        exact rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h18' (by decide)

/-! ### Block 2a — `C2(2d-iii)` upgrade (`130321*p^4 < 258064*n < 2*n`, `1.29B`, `e_t ≥ 2 → rad^32 < n^19`, ZERO `10^17`) -/

/-- **[Block 2 — Thm 6 (`C2(2d-iii)`: `130321*p^4 < 258064*n < 2*n`, `1.29B`, `e_t ≥ 2 → rad^32 < n^19`, ZERO `10^17`)]** -/
theorem odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul
    {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (_he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner₁ : t ≠ r₁) (ht_ner₂ : t ≠ r₂)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h49 : 49 * P.p ≤ 19 * q ^ 2) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t)))
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m) :
    (130321 * P.p ^ 4 < 258064 * n ∧ P.p ^ 4 < 2 * n ∧ 1294246656 * (radical n) ^ 8 < n ^ 5) ∧
    (2 ≤ P.m.factorization t → (radical n) ^ 32 < n ^ 19 ∧ (radical n) ^ 50 < n ^ 31) := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos
  have hQpos := hq_prime.pos
  have hR1pos := hr₁_prime.pos
  have hR2pos := hr₂_prime.pos
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
  obtain ⟨k, hk⟩ := hp_dvd_σq
  have hprod_dvd_idx : (∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s))) ∣ P.index := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_⟩
    rw [← hσm_eq, hσm_split, hk]; ring
  have hsub : ({r₁, r₂, t} : Finset ℕ) ⊆ P.m.primeFactors.erase q := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hr₁_neq, hr₁_mem⟩
    · exact Finset.mem_erase.mpr ⟨hr₂_neq, hr₂_mem⟩
    · exact Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩
  have h3_dvd : σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ (2 * P.m.factorization t)) ∣ P.index := by
    have hd := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) hprod_dvd_idx
    have hne1 : r₁ ∉ ({r₂, t} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hne2 : r₂ ∉ ({t} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact ht_ner₂.symm
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton,
      hf₁1, hf₂1, mul_one, ← mul_assoc] at hd
    exact hd
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_le_σ1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_v4 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
  have hr2_lt_σ2 : r₂ ^ 2 < σ 1 (r₂ ^ 2) := by rw [sigma_one_prime_sq_v4 hr₂_prime]; omega
  have hr2_le_σt : r₂ ≤ σ 1 (t ^ (2 * P.m.factorization t)) := by
    exact Nat.le_of_dvd (sigma_prime_pow_pos_v4 ht_prime) hr₂_dvd_σt
  have hqr23_lt : q * r₂ ^ 3 < P.index := by
    calc q * r₂ ^ 3 = (q * r₂ ^ 2) * r₂ := by ring
      _ < (σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2)) * σ 1 (t ^ (2 * P.m.factorization t)) := by
          have h12 : q * r₂ ^ 2 < σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ hq_le_σ1)
              (Nat.mul_lt_mul_of_pos_left hr2_lt_σ2 (lt_of_lt_of_le hq_prime.pos hq_le_σ1))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 hr₂_prime.pos) (Nat.mul_le_mul_left _ hr2_le_σt)
      _ ≤ P.index := Nat.le_of_dvd hidx_pos h3_dvd
  have hq4p : q ^ 4 * P.p < 16 * P.m ^ 2 := by
    have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
      have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
      calc q ^ 3 < (2 * r₂) ^ 3 := h
        _ = 8 * r₂ ^ 3 := by ring
    calc q ^ 4 * P.p = (q * P.p) * q ^ 3 := by ring
      _ < (q * P.p) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hq3 (Nat.mul_pos hq_prime.pos P.hp_prime.pos)
      _ = 8 * ((q * r₂ ^ 3) * P.p) := by ring
      _ < 8 * (P.index * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hqr23_lt (Nat.lt_succ_self P.p)) (by decide)
      _ = 16 * ((P.s * P.v ^ 2) * P.index) := by rw [hp1]; ring
      _ = 16 * P.m ^ 2 := by rw [← hm2_eq]
  have hp4_tight : 130321 * P.p ^ 4 < 258064 * n := by
    have hsq : 130321 * P.p ^ 2 ≤ 16129 * q ^ 4 := by
      calc 130321 * P.p ^ 2 = (361 * P.p) ^ 2 := by ring
        _ ≤ (127 * q ^ 2) ^ 2 := Nat.pow_le_pow_left h361 2
        _ = 16129 * q ^ 4 := by ring
    calc 130321 * P.p ^ 4 = (130321 * P.p ^ 2) * P.p ^ 2 := by ring
      _ ≤ (16129 * q ^ 4) * P.p ^ 2 := Nat.mul_le_mul_right _ hsq
      _ = 16129 * P.p * (q ^ 4 * P.p) := by ring
      _ < 16129 * P.p * (16 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (Nat.mul_pos (by decide) P.hp_prime.pos)
      _ = 258064 * (P.p * P.m ^ 2) := by ring
      _ = 258064 * n := by rw [← hn1]
  have hp4_2n : P.p ^ 4 < 2 * n := by
    have hc : 258064 ≤ 2 * 130321 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (a := 130321) (lt_of_lt_of_le hp4_tight (by
      calc 258064 * n ≤ (2 * 130321) * n := Nat.mul_le_mul_right n hc
        _ = 130321 * (2 * n) := by ring))
  have hp4_3 : P.p ^ 4 < 3 * n := lt_of_lt_of_le hp4_2n (Nat.mul_le_mul_right n (by decide))
  have h129B : 1294246656 * (radical n) ^ 8 < n ^ 5 :=
    c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 1294246656 hperf.2 h225 (by norm_num) hp4_tight
  refine ⟨⟨hp4_tight, hp4_2n, h129B⟩, fun _he_t2 ↦ ?_⟩
  have h32 : (radical n) ^ 32 < n ^ 19 := by
    set e_t : ℕ := P.m.factorization t
    set T : ℕ := t ^ (e_t - 1)
    have hq_lt_3t : q < 3 * t ^ (2 * e_t) := by
      have h2r2 : 2 * r₂ < 3 * t ^ (2 * e_t) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 hr2_le_σt) (two_mul_sigma_prime_pow_lt_three_mul_v4 ht_prime ht_odd (2 * e_t))
      exact lt_trans hq_lt_2r₂ h2r2
    have h2p_3q2 : 2 * P.p < 3 * q ^ 2 := by
      have : 49 * (2 * P.p) ≤ 38 * q ^ 2 := by omega
      omega
    have hT_rad : T * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_v4 hm_pos.ne' ht_mem
      calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have hn_ge_6435 : 6435 ^ 2 ≤ n := by
      have hm := m_ge_6435 n hodd hperf P
      calc 6435 ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
        _ = n := hn1.symm
    by_cases het_eq2 : e_t = 2
    · have h3t := hbrauer het_eq2
      have h2p_27 : 2 * P.p < 27 * t ^ 8 := by
        have hq4 : q < 3 * t ^ 4 := by simpa only [het_eq2] using hq_lt_3t
        have hsq := Nat.pow_lt_pow_left hq4 (by decide : 2 ≠ 0)
        calc 2 * P.p < 3 * q ^ 2 := h2p_3q2
          _ < 3 * (3 * t ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 27 * t ^ 8 := by ring
      have h486 : 486 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
        have hmul : (27 * P.p) * (486 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
          calc (27 * P.p) * (486 * (radical n) ^ 8) = (2 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (27 * t ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right h2p_27 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
            _ = 27 * (3 * t * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t 8)
            _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h486 (by decide : 4 ≠ 0)
      have hp12 := Nat.pow_lt_pow_left hp4_3 (by decide : 3 ≠ 0)
      have hmul : 486 ^ 4 * (radical n) ^ 32 < 3 ^ 3 * n ^ 19 := by
        calc 486 ^ 4 * (radical n) ^ 32 = (486 * (radical n) ^ 8) ^ 4 := by ring
          _ < (P.p ^ 3 * n ^ 4) ^ 4 := h4
          _ = (P.p ^ 4) ^ 3 * n ^ 16 := by ring
          _ < (3 * n) ^ 3 * n ^ 16 := Nat.mul_lt_mul_of_pos_right hp12 (pow_pos hperf.2 16)
          _ = 3 ^ 3 * n ^ 19 := by ring
      have hc : 3 ^ 3 ≤ 486 ^ 4 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    · by_cases het_eq3 : e_t = 3
      · have h3t2 : 3 * t ^ 2 * radical n ≤ P.p * P.m :=
          (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem het_eq3).2
        have h2p_27 : 2 * P.p < 27 * (t ^ 2) ^ 6 := by
          have hq6 : q < 3 * t ^ 6 := by simpa only [het_eq3] using hq_lt_3t
          have hsq := Nat.pow_lt_pow_left hq6 (by decide : 2 ≠ 0)
          calc 2 * P.p < 3 * q ^ 2 := h2p_3q2
            _ < 3 * (3 * t ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 27 * (t ^ 2) ^ 6 := by ring
        have h54 : 54 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
          have hmul : (27 * P.p) * (54 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
            calc (27 * P.p) * (54 * (radical n) ^ 6) = (2 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
              _ < (27 * (t ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_right h2p_27 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
              _ = 27 * (3 * t ^ 2 * radical n) ^ 6 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t2 6)
              _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
              _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h12 : (radical n) ^ 12 < n ^ 7 := by
          have hsq := Nat.pow_lt_pow_left h54 (by decide : 2 ≠ 0)
          have hmul : 54 ^ 2 * (radical n) ^ 12 < 3 * n ^ 7 := by
            calc 54 ^ 2 * (radical n) ^ 12 = (54 * (radical n) ^ 6) ^ 2 := by ring
              _ < (P.p ^ 2 * n ^ 3) ^ 2 := hsq
              _ = P.p ^ 4 * n ^ 6 := by ring
              _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp4_3 (pow_pos hperf.2 6)
              _ = 3 * n ^ 7 := by ring
          have hc : 3 ≤ 54 ^ 2 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
        exact rad_pow32_lt_n_pow19_of_pow_v4 hperf.2 h12 (by decide)
      · by_cases het_eq4 : e_t = 4
        · have hr2_dvd8 : r₂ ∣ (t ^ 2 + t + 1) * (t ^ 6 + t ^ 3 + 1) := by
            have h1 : σ 1 (t ^ (2 * e_t)) = (t ^ 2 + t + 1) * (t ^ 6 + t ^ 3 + 1) := by
              rw [het_eq4]; exact sigma_one_prime_eight_fac_v4 ht_prime
            rwa [h1] at hr₂_dvd_σt
          have hr2_le : r₂ ≤ t ^ 6 + t ^ 3 + 1 := by
            rcases hr₂_prime.dvd_mul.mp hr2_dvd8 with h1 | h2
            · have := Nat.le_of_dvd (by positivity) h1
              have : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right ht_prime.pos (by decide)
              have : t ≤ t ^ 3 := le_self_pow₀ ht_prime.pos (by decide)
              omega
            · exact Nat.le_of_dvd (by positivity) h2
          have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
          have hq_3T2 : q < 3 * T ^ 2 := by
            have hT2 : T ^ 2 = t ^ 6 := by dsimp only [T]; rw [het_eq4]; ring
            have ht3_le : 3 * t ^ 3 ≤ t ^ 6 := by
              have h1 : 3 ≤ t ^ 3 := le_trans ht3 (le_self_pow₀ ht_prime.pos (by decide))
              calc 3 * t ^ 3 ≤ t ^ 3 * t ^ 3 := Nat.mul_le_mul_right _ h1
                _ = t ^ 6 := by ring
            have ht3_27 : 27 ≤ t ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left ht3 3)
            rw [hT2]; omega
          have h49p : 49 * P.p < 171 * T ^ 4 := by
            have hsq := Nat.pow_lt_pow_left hq_3T2 (by decide : 2 ≠ 0)
            calc 49 * P.p ≤ 19 * q ^ 2 := h49
              _ < 19 * (3 * T ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 171 * T ^ 4 := by ring
          have hrad4 : 49 * (radical n) ^ 4 < 171 * P.p * n ^ 2 := by
            have hmul : P.p * (49 * (radical n) ^ 4) < P.p * (171 * P.p * n ^ 2) := by
              calc P.p * (49 * (radical n) ^ 4) = (49 * P.p) * (radical n) ^ 4 := by ring
                _ < (171 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h49p (pow_pos hrad_pos 4)
                _ = 171 * (T * radical n) ^ 4 := by ring
                _ ≤ 171 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 171 (Nat.pow_le_pow_left hT_rad 4)
                _ = P.p * (171 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
                _ = P.p * (171 * P.p * n ^ 2) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h16 : 49 ^ 4 * (radical n) ^ 16 < 171 ^ 4 * 3 * n ^ 9 := by
            have h4 := Nat.pow_lt_pow_left hrad4 (by decide : 4 ≠ 0)
            calc 49 ^ 4 * (radical n) ^ 16 = (49 * (radical n) ^ 4) ^ 4 := by ring
              _ < (171 * P.p * n ^ 2) ^ 4 := h4
              _ = 171 ^ 4 * P.p ^ 4 * n ^ 8 := by ring
              _ < 171 ^ 4 * (3 * n) * n ^ 8 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp4_3 (by positivity)) (pow_pos hperf.2 8)
              _ = 171 ^ 4 * 3 * n ^ 9 := by ring
          have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
          have hc : (171 ^ 4 * 3) ^ 2 ≤ (49 ^ 4) ^ 2 * n :=
            le_trans (by norm_num : (171 ^ 4 * 3) ^ 2 ≤ (49 ^ 4) ^ 2 * 6435 ^ 2) (Nat.mul_le_mul_left _ hn_ge_6435)
          have hmul : (49 ^ 4) ^ 2 * (radical n) ^ 32 < (49 ^ 4) ^ 2 * n ^ 19 := by
            calc (49 ^ 4) ^ 2 * (radical n) ^ 32 = (49 ^ 4 * (radical n) ^ 16) ^ 2 := by ring
              _ < (171 ^ 4 * 3 * n ^ 9) ^ 2 := hsq
              _ = (171 ^ 4 * 3) ^ 2 * n ^ 18 := by ring
              _ ≤ ((49 ^ 4) ^ 2 * n) * n ^ 18 := Nat.mul_le_mul_right _ hc
              _ = (49 ^ 4) ^ 2 * n ^ 19 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        · have het5 : 5 ≤ e_t := by omega
          have h361p : 361 * P.p < 1143 * T ^ 5 := by
            have hsq := Nat.pow_lt_pow_left hq_lt_3t (by decide : 2 ≠ 0)
            have hle : t ^ (4 * e_t) ≤ T ^ 5 := by
              dsimp only [T]; rw [← pow_mul]
              exact Nat.pow_le_pow_right ht_prime.pos (by omega)
            calc 361 * P.p ≤ 127 * q ^ 2 := h361
              _ < 127 * (3 * t ^ (2 * e_t)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
              _ = 1143 * t ^ (4 * e_t) := by rw [mul_pow, ← pow_mul, show 2 * e_t * 2 = 4 * e_t by ring]; ring
              _ ≤ 1143 * T ^ 5 := Nat.mul_le_mul_left 1143 hle
          have hrad10 : 361 ^ 2 * (radical n) ^ 10 < 1143 ^ 2 * P.p ^ 3 * n ^ 5 := by
            have hsq := Nat.pow_lt_pow_left h361p (by decide : 2 ≠ 0)
            have hmul : P.p ^ 2 * (361 ^ 2 * (radical n) ^ 10) < P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * n ^ 5) := by
              calc P.p ^ 2 * (361 ^ 2 * (radical n) ^ 10) = (361 * P.p) ^ 2 * (radical n) ^ 10 := by ring
                _ < (1143 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 10)
                _ = 1143 ^ 2 * (T * radical n) ^ 10 := by ring
                _ ≤ 1143 ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                _ = P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h40 : 361 ^ 8 * (radical n) ^ 40 < 1143 ^ 8 * 3 ^ 3 * n ^ 23 := by
            have h4 := Nat.pow_lt_pow_left hrad10 (by decide : 4 ≠ 0)
            have hp12 := Nat.pow_lt_pow_left hp4_3 (by decide : 3 ≠ 0)
            calc 361 ^ 8 * (radical n) ^ 40 = (361 ^ 2 * (radical n) ^ 10) ^ 4 := by ring
              _ < (1143 ^ 2 * P.p ^ 3 * n ^ 5) ^ 4 := h4
              _ = 1143 ^ 8 * (P.p ^ 4) ^ 3 * n ^ 20 := by ring
              _ < 1143 ^ 8 * (3 * n) ^ 3 * n ^ 20 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp12 (by positivity)) (pow_pos hperf.2 20)
              _ = 1143 ^ 8 * 3 ^ 3 * n ^ 23 := by ring
          have h4 := Nat.pow_lt_pow_left h40 (by decide : 4 ≠ 0)
          have hn3 : (6435 ^ 2) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn_ge_6435 3
          have hc : (1143 ^ 8 * 3 ^ 3) ^ 4 ≤ (361 ^ 8) ^ 4 * n ^ 3 :=
            le_trans (by norm_num : (1143 ^ 8 * 3 ^ 3) ^ 4 ≤ (361 ^ 8) ^ 4 * (6435 ^ 2) ^ 3)
              (Nat.mul_le_mul_left _ hn3)
          have h5 : (361 ^ 8) ^ 4 * ((radical n) ^ 32) ^ 5 < (361 ^ 8) ^ 4 * (n ^ 19) ^ 5 := by
            calc (361 ^ 8) ^ 4 * ((radical n) ^ 32) ^ 5 = (361 ^ 8 * (radical n) ^ 40) ^ 4 := by ring
              _ < (1143 ^ 8 * 3 ^ 3 * n ^ 23) ^ 4 := h4
              _ = (1143 ^ 8 * 3 ^ 3) ^ 4 * n ^ 92 := by ring
              _ ≤ ((361 ^ 8) ^ 4 * n ^ 3) * n ^ 92 := Nat.mul_le_mul_right _ hc
              _ = (361 ^ 8) ^ 4 * (n ^ 19) ^ 5 := by ring
          exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)
  exact ⟨h32, rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h32 (by decide)⟩

/-! ### Block 2b — `K^4` / `p ≤ 61` bridges & `C2` sub-branches (`ZERO 10^17`) -/

/-- **[Block 2 — Thm 7 (Bridges `C_p4 * p^4 < D_p4 * n → 327 * K^4 * rad^8 < n^5` & `p ≤ 61 → rad^50 < n^31`, ZERO `10^17`)]** -/
theorem c1_c2_leaf_k4_and_small_p_bridge
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (∀ C_p4 D_p4 : ℕ, 0 < C_p4 → 327 * D_p4 ≤ 15 ^ 4 * C_p4 → C_p4 * P.p ^ 4 < D_p4 * n →
      327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    (P.p ≤ 61 → (radical n) ^ 50 < n ^ 31 ∧ 16566357 * (radical n) ^ 8 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have hK8 : K ^ 8 * (radical n) ^ 8 = P.p ^ 4 * n ^ 4 := by
    have hK_rad : K * radical n = P.p * P.m := by
      calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
        _ = P.p * P.m := by rw [hK_eq]
    refine Nat.eq_of_mul_eq_mul_left (pow_pos P.hp_prime.pos 4) ?_
    calc P.p ^ 4 * (K ^ 8 * (radical n) ^ 8) = P.p ^ 4 * (K * radical n) ^ 8 := by ring
      _ = P.p ^ 4 * (P.p * P.m) ^ 8 := by rw [hK_rad]
      _ = P.p ^ 4 * (P.p ^ 4 * (P.p * P.m ^ 2) ^ 4) := by ring
      _ = P.p ^ 4 * (P.p ^ 4 * n ^ 4) := by rw [← hn1]
  refine ⟨fun C_p4 D_p4 hCpos hCD hp4 ↦ ?_, fun hp61 ↦ ?_⟩
  · have hK4_ge : 15 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h15_K 4
    have hmul : (D_p4 * C_p4) * (327 * K ^ 4 * (radical n) ^ 8) < (D_p4 * C_p4) * n ^ 5 := by
      calc (D_p4 * C_p4) * (327 * K ^ 4 * (radical n) ^ 8)
          = C_p4 * (327 * D_p4) * K ^ 4 * (radical n) ^ 8 := by ring
        _ ≤ C_p4 * (15 ^ 4 * C_p4) * K ^ 4 * (radical n) ^ 8 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCD))
        _ ≤ C_p4 * (K ^ 4 * C_p4) * K ^ 4 * (radical n) ^ 8 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK4_ge)))
        _ = C_p4 * (C_p4 * (K ^ 8 * (radical n) ^ 8)) := by ring
        _ = C_p4 * ((C_p4 * P.p ^ 4) * n ^ 4) := by rw [hK8]; ring
        _ < C_p4 * ((D_p4 * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hp4 (pow_pos hperf.2 4)) hCpos
        _ = (D_p4 * C_p4) * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hn_ge : 6435 ^ 2 ≤ n := by
      have hm := m_ge_6435 n hodd hperf P
      calc 6435 ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
        _ = n := hn1.symm
    have h225 := radical_sq_le_225_v4 hodd hperf P
    have hrad2 : (radical n) ^ 2 < n := by
      have hc : 61 < 225 := by norm_num
      have hmul : 225 * (radical n) ^ 2 < 225 * n := by
        calc 225 * (radical n) ^ 2 ≤ P.p * n := h225
          _ ≤ 61 * n := Nat.mul_le_mul_right n hp61
          _ < 225 * n := Nat.mul_lt_mul_of_pos_right hc hperf.2
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h50 : (radical n) ^ 50 < n ^ 31 := by
      have h25 := Nat.pow_lt_pow_left hrad2 (by decide : 25 ≠ 0)
      calc (radical n) ^ 50 = ((radical n) ^ 2) ^ 25 := by ring
        _ < n ^ 25 := h25
        _ ≤ n ^ 31 := Nat.pow_le_pow_right hperf.2 (by decide)
    have h16M : 16566357 * (radical n) ^ 8 < n ^ 5 := by
      have h4 := Nat.pow_le_pow_left h225 4
      have hp4 : P.p ^ 4 ≤ 61 ^ 4 := Nat.pow_le_pow_left hp61 4
      have hc : 16566357 * 61 ^ 4 < 225 ^ 4 * 6435 ^ 2 := by norm_num
      refine Nat.lt_of_mul_lt_mul_left (a := 225 ^ 4) ?_
      calc 225 ^ 4 * (16566357 * (radical n) ^ 8) = 16566357 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 16566357 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (16566357 * P.p ^ 4) * n ^ 4 := by ring
        _ ≤ (16566357 * 61 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
        _ < (225 ^ 4 * 6435 ^ 2) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
        _ ≤ (225 ^ 4 * n) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_ge)
        _ = 225 ^ 4 * n ^ 5 := by ring
    exact ⟨h50, h16M⟩

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_v4 {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    have hcop' : Nat.Coprime h' r := (hr.coprime_iff_not_dvd.mpr hnot').symm
    rw [hh']
    exact mul_dvd_mul_left r (hcop'.dvd_of_dvd_mul_left hdvd')
  · have hcop : Nat.Coprime h (r ^ 2) := (hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) r

private theorem prime_dvd_quad_pair_bounds_v4 {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q ≤ r₁ + r₂ + 1 ∧ q < 2 * r₂ := by
  set δ : ℕ := r₂ - r₁
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hlt.le).symm
  have hδ_pos : 0 < δ := by omega
  have hδ_ge2 : 2 ≤ δ := by have := Nat.odd_iff.mp h1; have := Nat.odd_iff.mp h2; omega
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by rw [hr₂_eq]; ring
  have hq_mul : q ∣ δ * (r₁ + r₂ + 1) := (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  have hq_le : q ≤ r₁ + r₂ + 1 := by
    rcases hq.dvd_mul.mp hq_mul with hqδ | hqsum
    · have : q ≤ δ := Nat.le_of_dvd hδ_pos hqδ
      omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

private theorem exists_prime_dvd_sigma_of_dvd_index_v4 {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd hr_dvd_m 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by
      rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]
      exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_split :
      σ 1 (P.m ^ 2) =
        σ 1 (r ^ (2 * P.m.factorization r)) *
          ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hcop : Nat.Coprime r (σ 1 (r ^ (2 * P.m.factorization r))) :=
    coprime_prime_sigma_one_prime_pow hr_prime _
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    hcop.dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_v4 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem c2_r2_sq_dvd_h_rad18_v4
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (_hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hq_lt_2r₂ : q < 2 * r₂) (hq_lt_6r₁ : q < 6 * r₁) (h4r₂_lt : 4 * r₂ < 3 * q)
    (_hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hq4p_72 : q ^ 4 * P.p < 72 * P.m ^ 2) :
    (radical n) ^ 18 < n ^ 11 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_v4 hodd P hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_prime.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_prime.coprime_iff_not_dvd.mpr hnr2)
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hq_pos := hq_prime.pos; have hr1_pos := hr₁_prime.pos; have hr2_pos := hr₂_prime.pos
    have hσ_mul : σ 1 (P.m ^ 2) = σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := by
      rw [hm_fac, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)
    have h1_le : (q * r₁ * r₂) ^ 2 ≤ σ 1 ((q * r₁ * r₂) ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by positivity) 2).ne'⟩)
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
      have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm_eq, hm2_eq]; ring
      have hpos : 0 < σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
      exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
    have hmul : (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) < (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by
      calc (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) ≤ σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := Nat.mul_le_mul_right _ h1_le
        _ = σ 1 (P.m ^ 2) := hσ_mul.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by rw [hm_fac]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp_dvd_quad_save : P.p ∣ q ^ 2 + q + 1 := hp_dvd_quad
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hcop_qr₂.mul_left hcop_r₁r₂).pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₁.pow_left 2).pow_right 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_v4 hq_prime, hk]; ring
  have hr1sq_dvd_idx : r₁ ^ 2 ∣ P.index := by
    have hr1sq_m2 : r₁ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₁_mem) 2
    exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_nh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hr1sq_m2)
  have hr1sq_dvd : r₁ ^ 2 ∣ k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hcop : Nat.Coprime (r₁ ^ 2) (σ 1 (r₁ ^ 2)) := (coprime_prime_sigma_one_prime_pow hr₁_prime 2).pow_left 2
    have h1 : r₁ ^ 2 ∣ σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr1sq_dvd_idx
    exact hcop.dvd_of_dvd_mul_left h1
  by_cases hr1_k : r₁ ∣ k
  · have hr1_le_k : r₁ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr1_k
    have hp_9q : P.p < 9 * q := by
      have h2pr1 : 2 * (P.p * r₁) < 3 * q ^ 2 := by
        have h1 : P.p * r₁ ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p hr1_le_k
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
      have hmul : q * P.p < q * (9 * q) := by
        calc q * P.p = P.p * q := by ring
          _ < P.p * (6 * r₁) := Nat.mul_lt_mul_of_pos_left hq_lt_6r₁ P.hp_prime.pos
          _ = 3 * (2 * (P.p * r₁)) := by ring
          _ < 3 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2pr1 (by decide)
          _ = q * (9 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp6 : P.p ^ 6 < 472392 * n := by
      have h4 := Nat.pow_lt_pow_left hp_9q (by decide : 4 ≠ 0)
      calc P.p ^ 6 = P.p ^ 4 * P.p ^ 2 := by ring
        _ < (9 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
        _ = 6561 * (q ^ 4 * P.p) * P.p := by ring
        _ < 6561 * (72 * P.m ^ 2) * P.p :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p_72 (by norm_num)) P.hp_prime.pos
        _ = 472392 * (P.p * P.m ^ 2) := by ring
        _ = 472392 * n := by rw [← hn1]
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have h6 := Nat.pow_le_pow_left h225 6
      have hmul : 225 ^ 6 * (radical n) ^ 12 < 472392 * n ^ 7 := by
        calc 225 ^ 6 * (radical n) ^ 12 = (225 * (radical n) ^ 2) ^ 6 := by ring
          _ ≤ (P.p * n) ^ 6 := h6
          _ = P.p ^ 6 * n ^ 6 := by ring
          _ < (472392 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 6)
          _ = 472392 * n ^ 7 := by ring
      have hc : 472392 ≤ 225 ^ 6 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    have hpow := Nat.pow_lt_pow_left h12 (by decide : 3 ≠ 0)
    have h2 : ((radical n) ^ 18) ^ 2 < (n ^ 11) ^ 2 := by
      calc ((radical n) ^ 18) ^ 2 = ((radical n) ^ 12) ^ 3 := by ring
        _ < (n ^ 7) ^ 3 := hpow
        _ = n ^ 21 := by ring
        _ ≤ n ^ 22 := Nat.pow_le_pow_right hperf.2 (by decide)
        _ = (n ^ 11) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  · have hr1sq_sc : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
      have hcop : Nat.Coprime (r₁ ^ 2) k := (hr₁_prime.coprime_iff_not_dvd.mpr hr1_k).pow_left 2
      have h1 : r₁ ^ 2 ∣ k * (σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by rwa [mul_assoc] at hr1sq_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    have hr1sq_nr2 : ¬ (r₁ ^ 2 ∣ σ 1 (r₂ ^ 2)) := by
      intro hsq
      have hqr12 : q * r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1 :=
        (hcop_qr₁.pow_right 2).mul_dvd_of_dvd_of_dvd hd2 (sigma_one_prime_sq_v4 hr₂_prime ▸ hsq)
      have hle := Nat.le_of_dvd (by omega) hqr12
      have hr2_gt : r₂ ^ 2 + r₂ + 1 < 2 * r₂ ^ 2 := by
        have hr2_3 : 3 ≤ r₂ := by have := hr₁_prime.two_le; omega
        have : 3 * r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₂ hr2_3
        omega
      have h16r2 : 16 * r₂ ^ 2 < 9 * q ^ 2 := by
        have h := Nat.pow_lt_pow_left h4r₂_lt (by decide : 2 ≠ 0)
        calc 16 * r₂ ^ 2 = (4 * r₂) ^ 2 := by ring
          _ < (3 * q) ^ 2 := h
          _ = 9 * q ^ 2 := by ring
      have h8r12 : 8 * r₁ ^ 2 < 9 * q := by
        have hmul : q * (8 * r₁ ^ 2) < q * (9 * q) := by
          calc q * (8 * r₁ ^ 2) = 8 * (q * r₁ ^ 2) := by ring
            _ ≤ 8 * (r₂ ^ 2 + r₂ + 1) := Nat.mul_le_mul_left 8 hle
            _ < 8 * (2 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_gt (by decide)
            _ = 16 * r₂ ^ 2 := by ring
            _ < 9 * q ^ 2 := h16r2
            _ = q * (9 * q) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hr1_le6 : r₁ ≤ 6 := by
        have h1 : 8 * r₁ ^ 2 < 54 * r₁ := by omega
        by_contra hgt; push Not at hgt
        have h2 : 7 * r₁ ≤ r₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₁ (by omega)
        omega
      have hr1_cases : r₁ = 3 ∨ r₁ = 5 := by have := hr₁_prime.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
      rcases hr1_cases with rfl | rfl
      · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hd1; omega
      · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hd1
        rw [hq31] at hp_dvd_quad_save
        rcases P.hp_prime.dvd_mul.mp (by simpa only [show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] using hp_dvd_quad_save) with h3 | h331
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h331; have := P.hp4; omega
    have hr1_c0 : r₁ ∣ σ 1 (c₀ ^ 2) := by
      by_cases hr1_r2 : r₁ ∣ σ 1 (r₂ ^ 2)
      · obtain ⟨w, hw⟩ := hr1_r2
        have hnw : ¬ (r₁ ∣ w) := fun h ↦ hr1sq_nr2 (by rw [sq, hw]; exact mul_dvd_mul_left r₁ h)
        have h1 : r₁ * r₁ ∣ r₁ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr1sq_sc
        exact (hr₁_prime.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₁_prime.pos).mp h1)
      · exact dvd_trans (dvd_pow_self r₁ (by decide))
          (((hr₁_prime.coprime_iff_not_dvd.mpr hr1_r2).pow_left 2).dvd_of_dvd_mul_left hr1sq_sc)
    have hr1_lt_2c0 : r₁ < 2 * c₀ ^ 2 := by
      have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr1_c0) hσc0_lt
    have hq7 : q ^ 7 < 1728 * P.m ^ 2 := by
      have hq_pos := hq_prime.pos; have hr1_pos := hr₁_prime.pos; have hr2_pos := hr₂_prime.pos
      have hq3 := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide : 3 ≠ 0)
      have hq2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
      have h1 : q ^ 3 < 216 * r₁ ^ 3 := by calc q ^ 3 < (6 * r₁) ^ 3 := hq3
                                              _ = 216 * r₁ ^ 3 := by ring
      have h2 : q ^ 2 < 4 * r₂ ^ 2 := by calc q ^ 2 < (2 * r₂) ^ 2 := hq2
                                            _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 7 = q ^ 2 * q ^ 3 * q ^ 2 := by ring
        _ < q ^ 2 * (216 * r₁ ^ 3) * (4 * r₂ ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq_prime.pos 2)) h2
        _ = 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₁ := by ring
        _ < 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr1_lt_2c0 (by positivity)
        _ = 1728 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 1728 * P.m ^ 2 := by rw [← hm_fac]
    have hp9 : P.p ^ 9 < 51018336 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7 (by decide : 2 ≠ 0)
      have hmul : 128 * P.p ^ 9 < 128 * (51018336 * n ^ 2) := by
        calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
          _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
          _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
          _ < 2187 * (1728 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 128 * (51018336 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 128 * (51018336 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 225 ^ 9 * (radical n) ^ 18 < 51018336 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := h9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (51018336 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 51018336 * n ^ 11 := by ring
    have hc : 51018336 ≤ 225 ^ 9 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)

private theorem c2_r2_ndvd_h_rad18_v4
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (_hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 18 < n ^ 11 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_v4 hodd P hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_prime.pos; have hR1pos := hr₁_prime.pos; have hR2pos := hr₂_prime.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 := by
    have h1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_v4 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hr₁_prime hr₁_odd 2)
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_prime.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_prime.coprime_iff_not_dvd.mpr hnr2)
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hσ_mul : σ 1 (P.m ^ 2) = σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := by
      rw [hm_fac, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)
    have h1_le : (q * r₁ * r₂) ^ 2 ≤ σ 1 ((q * r₁ * r₂) ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by positivity) 2).ne'⟩)
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
      have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm_eq, hm2_eq]; ring
      have hpos : 0 < σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
      exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
    have hmul : (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) < (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by
      calc (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) ≤ σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := Nat.mul_le_mul_right _ h1_le
        _ = σ 1 (P.m ^ 2) := hσ_mul.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by rw [hm_fac]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hcop_qr₂.mul_left hcop_r₁r₂).pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₁.pow_left 2).pow_right 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_v4 hq_prime, hk]; ring
  have hr2sq_dvd_idx : r₂ ^ 2 ∣ P.index := by
    have hr2sq_m2 : r₂ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2
    exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hr2sq_m2)
  have hr2sq_dvd : r₂ ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hcop_r2σ : Nat.Coprime (r₂ ^ 2) (σ 1 (r₂ ^ 2)) := (coprime_prime_sigma_one_prime_pow hr₂_prime 2).pow_left 2
    have h1 : r₂ ^ 2 ∣ σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr2sq_dvd_idx
    exact hcop_r2σ.dvd_of_dvd_mul_left h1
  by_cases hr2_k : r₂ ∣ k
  · have hr2_le_k : r₂ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr2_k
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      have hmul : q * (2 * P.p) < q * (5 * q) := by
        calc q * (2 * P.p) = (2 * P.p) * q := by ring
          _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
          _ = 4 * (P.p * r₂) := by ring
          _ ≤ 4 * (P.p * k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left P.p hr2_le_k)
          _ = 4 * (q ^ 2 + q + 1) := by rw [← hk]
          _ < 5 * q ^ 2 := by omega
          _ = q * (5 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
      have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have h2 := ((hq_prime.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
      exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
    have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        calc q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
        _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4 (by positivity)
        _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
        _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 8 * P.m ^ 2 := by ring
    have h2p6 : 2 * P.p ^ 6 < 625 * n := by
      have h4 := Nat.pow_lt_pow_left h2p_5q (by decide : 4 ≠ 0)
      have hmul : 8 * (2 * P.p ^ 6) < 8 * (625 * n) := by
        calc 8 * (2 * P.p ^ 6) = (2 * P.p) ^ 4 * P.p ^ 2 := by ring
          _ < (5 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
          _ = 625 * (q ^ 4 * P.p) * P.p := by ring
          _ < 625 * (8 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p (by decide)) P.hp_prime.pos
          _ = 8 * (625 * (P.p * P.m ^ 2)) := by ring
          _ = 8 * (625 * n) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have h6 := Nat.pow_le_pow_left h225 6
      have hmul : 2 * 225 ^ 6 * (radical n) ^ 12 < 625 * n ^ 7 := by
        calc 2 * 225 ^ 6 * (radical n) ^ 12 = 2 * (225 * (radical n) ^ 2) ^ 6 := by ring
          _ ≤ 2 * (P.p * n) ^ 6 := Nat.mul_le_mul_left 2 h6
          _ = (2 * P.p ^ 6) * n ^ 6 := by ring
          _ < (625 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right h2p6 (pow_pos hperf.2 6)
          _ = 625 * n ^ 7 := by ring
      have hc : 625 ≤ 2 * 225 ^ 6 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    have hpow := Nat.pow_lt_pow_left h12 (by decide : 3 ≠ 0)
    have h2 : ((radical n) ^ 18) ^ 2 < (n ^ 11) ^ 2 := by
      calc ((radical n) ^ 18) ^ 2 = ((radical n) ^ 12) ^ 3 := by ring
        _ < (n ^ 7) ^ 3 := hpow
        _ = n ^ 21 := by ring
        _ ≤ n ^ 22 := Nat.pow_le_pow_right hperf.2 (by decide)
        _ = (n ^ 11) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  · have hr2sq_sc : r₂ ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
      have hcop : Nat.Coprime (r₂ ^ 2) k := (hr₂_prime.coprime_iff_not_dvd.mpr hr2_k).pow_left 2
      have h1 : r₂ ^ 2 ∣ k * (σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by rwa [mul_assoc] at hr2sq_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    have hq7_lt : q ^ 7 < 48 * P.m ^ 2 := by
      by_cases hr2_r1 : r₂ ∣ σ 1 (r₁ ^ 2)
      · have hqr2_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
          Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_v4 hr₁_prime ▸ hr2_r1))
        have hq_lt_r1 : q < r₁ := by
          have h1 : q * r₂ < (r₁ + 1) * r₂ := by
            have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
              calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
                _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
            calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr2_le
              _ = r₁ * r₁ + r₁ + 1 := by ring
              _ < r₁ * r₂ + r₂ := by omega
              _ = (r₁ + 1) * r₂ := by ring
          have := Nat.lt_of_mul_lt_mul_right h1; omega
        have hr2_sq_ndvd : ¬ (r₂ ^ 2 ∣ σ 1 (r₁ ^ 2)) := by
          intro hsq
          have hle := Nat.le_of_dvd (by omega) ((hcop_qr₂.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_v4 hr₁_prime ▸ hsq))
          have hr1_lt : r₁ ^ 2 + r₁ + 1 < 2 * r₂ ^ 2 := by
            have : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
            have : r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left r₂ hr₂_prime.pos
            omega
          have : 2 * r₂ ^ 2 ≤ q * r₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hr2_c0 : r₂ ∣ σ 1 (c₀ ^ 2) := by
          obtain ⟨w, hw⟩ := hr2_r1
          have hnw : ¬ (r₂ ∣ w) := fun h ↦ hr2_sq_ndvd (by rw [sq, hw]; exact mul_dvd_mul_left r₂ h)
          have h1 : r₂ * r₂ ∣ r₂ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr2sq_sc
          exact (hr₂_prime.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₂_prime.pos).mp h1)
        have hr2_lt_2c0 : r₂ < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2_c0) hσc0_lt
        have hq_lt_r2 : q < r₂ := lt_trans hq_lt_r1 hlt
        calc q ^ 7 = q ^ 2 * q ^ 2 * q ^ 3 := by ring
          _ < q ^ 2 * r₁ ^ 2 * r₂ ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq_lt_r1 (by decide : 2 ≠ 0)) (pow_pos hq_prime.pos 2))
                (Nat.pow_lt_pow_left hq_lt_r2 (by decide : 3 ≠ 0))
          _ = (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ := by ring
          _ < (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_lt_2c0 (by positivity)
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
          _ ≤ 48 * P.m ^ 2 := Nat.mul_le_mul_right _ (by decide)
      · have hr2sq_c0 : r₂ ^ 2 ∣ σ 1 (c₀ ^ 2) :=
          ((hr₂_prime.coprime_iff_not_dvd.mpr hr2_r1).pow_left 2).dvd_of_dvd_mul_left hr2sq_sc
        have hr2sq_lt : r₂ ^ 2 < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2sq_c0) hσc0_lt
        have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
          calc q ^ 4 < (2 * r₂) ^ 4 := h
            _ = 16 * r₂ ^ 4 := by ring
        have hmul : 2 * q ^ 7 < 2 * (48 * P.m ^ 2) := by
          calc 2 * q ^ 7 = q ^ 2 * (2 * q) * q ^ 4 := by ring
            _ < q ^ 2 * (3 * r₁ ^ 2) * (16 * r₂ ^ 4) :=
                Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2q_3r1 (pow_pos hq_prime.pos 2)) hq4
            _ = 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ ^ 2 := by ring
            _ < 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2sq_lt (by positivity)
            _ = 2 * (48 * P.m ^ 2) := by rw [hm_fac]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    have hp9 : P.p ^ 9 < 39366 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7_lt (by decide : 2 ≠ 0)
      have hmul : 128 * P.p ^ 9 < 128 * (39366 * n ^ 2) := by
        calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
          _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
          _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
          _ < 2187 * (48 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 128 * (39366 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 128 * (39366 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 225 ^ 9 * (radical n) ^ 18 < 39366 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := h9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (39366 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 39366 * n ^ 11 := by ring
    have hc : 39366 ≤ 225 ^ 9 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)

private theorem c2_t_eq_q_or_r1_rad_v4
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (_hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hq3p : q ^ 3 * P.p < 4 * P.m ^ 2) :
    (r₂ ∣ q ^ 2 + q + 1 → (radical n) ^ 5 < n ^ 3 ∧ 10 * P.p ^ 4 < 125 * n) ∧
    (r₂ ∣ r₁ ^ 2 + r₁ + 1 → (radical n) ^ 18 < n ^ 11 ∧ 8 * P.p ^ 8 < 243 * n ^ 2) := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos
  have hQpos := hq_prime.pos
  have hR1pos := hr₁_prime.pos
  have hR2pos := hr₂_prime.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  refine ⟨fun hr₂_q ↦ ?_, fun hr₂_r₁ ↦ ?_⟩
  · have hr₂_nep : r₂ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr₂_mem)
    have hpr₂_le : P.p * r₂ ≤ q ^ 2 + q + 1 :=
      Nat.le_of_dvd (by omega) (((Nat.coprime_primes P.hp_prime hr₂_prime).mpr hr₂_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd_quad hr₂_q)
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      have hmul : q * (2 * P.p) < q * (5 * q) := by
        calc q * (2 * P.p) = (2 * P.p) * q := by ring
          _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
          _ = 4 * (P.p * r₂) := by ring
          _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr₂_le
          _ < 5 * q ^ 2 := by omega
          _ = q * (5 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2p5 : 2 * P.p ^ 5 < 125 * n := by
      have h3 := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
      have hmul : 4 * (2 * P.p ^ 5) < 4 * (125 * n) := by
        calc 4 * (2 * P.p ^ 5) = (2 * P.p) ^ 3 * P.p ^ 2 := by ring
          _ < (5 * q) ^ 3 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos P.hp_prime.pos 2)
          _ = 125 * (q ^ 3 * P.p) * P.p := by ring
          _ < 125 * (4 * P.m ^ 2) * P.p :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq3p (by decide)) P.hp_prime.pos
          _ = 4 * (125 * (P.p * P.m ^ 2)) := by ring
          _ = 4 * (125 * n) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have h10p4 : 10 * P.p ^ 4 < 125 * n := by
      calc 10 * P.p ^ 4 = (2 * P.p ^ 4) * 5 := by ring
        _ ≤ (2 * P.p ^ 4) * P.p := Nat.mul_le_mul_left _ hp5
        _ = 2 * P.p ^ 5 := by ring
        _ < 125 * n := h2p5
    have h5 := Nat.pow_le_pow_left h225 5
    have hmul : 2 * 225 ^ 5 * (radical n) ^ 10 < 125 * n ^ 6 := by
      calc 2 * 225 ^ 5 * (radical n) ^ 10 = 2 * (225 * (radical n) ^ 2) ^ 5 := by ring
        _ ≤ 2 * (P.p * n) ^ 5 := Nat.mul_le_mul_left 2 h5
        _ = (2 * P.p ^ 5) * n ^ 5 := by ring
        _ < (125 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right h2p5 (pow_pos hperf.2 5)
        _ = 125 * n ^ 6 := by ring
    have hc : 125 ≤ 2 * 225 ^ 5 := by norm_num
    have h10 : ((radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
      simpa only [show ((radical n) ^ 5) ^ 2 = (radical n) ^ 10 by ring, show (n ^ 3) ^ 2 = n ^ 6 by ring] using
        Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h10, h10p4⟩
  · have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
    have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
    have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
    have hqr₂_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
      Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_r₁)
    have hq_lt_r₁ : q < r₁ := by
      have h1 : q * r₂ < (r₁ + 1) * r₂ := by
        have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
          calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
            _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
        calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr₂_le
          _ = r₁ * r₁ + r₁ + 1 := by ring
          _ < r₁ * r₂ + r₂ := by omega
          _ = (r₁ + 1) * r₂ := by ring
      have := Nat.lt_of_mul_lt_mul_right h1; omega
    have hq_lt_r₂ : q < r₂ := lt_trans hq_lt_r₁ hlt
    have hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2) := by
      intro hr₁_h
      have hr₁r₂_h : r₁ * r₂ ∣ P.s * P.v ^ 2 := hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
      have hle : 2 * (r₁ * r₂) ≤ q ^ 2 + q + 2 := by
        have h1 := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hr₁r₂_h
        have hp_le : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
        omega
      have hq2_lt : q ^ 2 < r₁ * r₂ := by
        rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hq_lt_r₁ hq_lt_r₂
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      omega
    have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
      (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
        (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
        (Nat.dvd_of_mem_primeFactors hr₂_mem)
    set c₀ : ℕ := P.m / (q * r₁ * r₂)
    have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
    have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
    have hh_dvd : P.s * P.v ^ 2 ∣ r₂ * c₀ ^ 2 := by
      have hm2_fac : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have hnoq := ((hq_prime.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left hm2_fac
      have hnor1 := ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_nh).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
      obtain ⟨u, hu⟩ := hr₂_h
      have hnr2_u : ¬ (r₂ ∣ u) := fun h ↦ hr₂_sq_nh (by rw [sq, hu]; exact mul_dvd_mul_left r₂ h)
      have h1 : r₂ * u ∣ r₂ * (r₂ * c₀ ^ 2) := by rw [← mul_assoc, ← sq, ← hu]; exact hnor1
      have h2 : u ∣ r₂ * c₀ ^ 2 := (Nat.mul_dvd_mul_iff_left hr₂_prime.pos).mp h1
      have h3 : u ∣ c₀ ^ 2 := (hr₂_prime.coprime_iff_not_dvd.mpr hnr2_u).symm.dvd_of_dvd_mul_left h2
      rw [hu]; exact mul_dvd_mul_left r₂ h3
    have hh_le : P.s * P.v ^ 2 ≤ r₂ * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
    have hq5p : q ^ 5 * P.p < 2 * P.m ^ 2 := by
      have hq3_lt : q ^ 3 < r₁ ^ 2 * r₂ := by
        calc q ^ 3 = q ^ 2 * q := by ring
          _ < r₁ ^ 2 * r₂ := Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hq_lt_r₁ (by decide : 2 ≠ 0)) hq_lt_r₂
      calc q ^ 5 * P.p = (q ^ 2 * P.p) * q ^ 3 := by ring
        _ < (q ^ 2 * P.p) * (r₁ ^ 2 * r₂) := Nat.mul_lt_mul_of_pos_left hq3_lt (by positivity)
        _ = (q ^ 2 * r₁ ^ 2 * r₂) * P.p := by ring
        _ < (q ^ 2 * r₁ ^ 2 * r₂) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = 2 * q ^ 2 * r₁ ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * q ^ 2 * r₁ ^ 2 * r₂ * (r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 2 * P.m ^ 2 := by rw [← hm_fac]
    have h8p9 : 8 * P.p ^ 9 < 243 * n ^ 2 := by
      have h5 := Nat.pow_lt_pow_left h2p_q2 (by decide : 5 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq5p (by decide : 2 ≠ 0)
      have hmul : 4 * (8 * P.p ^ 9) < 4 * (243 * n ^ 2) := by
        calc 4 * (8 * P.p ^ 9) = (2 * P.p) ^ 5 * P.p ^ 4 := by ring
          _ < (3 * q ^ 2) ^ 5 * P.p ^ 4 := Nat.mul_lt_mul_of_pos_right h5 (pow_pos P.hp_prime.pos 4)
          _ = 243 * (q ^ 5 * P.p) ^ 2 * P.p ^ 2 := by ring
          _ < 243 * (2 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 4 * (243 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 4 * (243 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h8p8 : 8 * P.p ^ 8 < 243 * n ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 8 (le_mul_of_one_le_right' P.hp_prime.pos)) h8p9
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 8 * 225 ^ 9 * (radical n) ^ 18 < 243 * n ^ 11 := by
      calc 8 * 225 ^ 9 * (radical n) ^ 18 = 8 * (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ 8 * (P.p * n) ^ 9 := Nat.mul_le_mul_left 8 h9
        _ = (8 * P.p ^ 9) * n ^ 9 := by ring
        _ < (243 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right h8p9 (pow_pos hperf.2 9)
        _ = 243 * n ^ 11 := by ring
    have hc : 243 ≤ 8 * 225 ^ 9 := by norm_num
    exact ⟨Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul), h8p8⟩

/-- **[Block 2 — Thm 8 (Complete Case C2: dichotomy `rad^50 < n^31 ∨ 327*K^4*rad^8 < n^5` AND `15820312*rad^8 < n^5`, ZERO `10^17`)]** -/
theorem odd_perfect_case_C2_dichotomy_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r₁ r₂ : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    15820312 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_v4 hodd P hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_v4 hodd P hr₂_mem
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by
      rw [he1, mul_one] at hp_dvd_σq
      rw [sigma_one_prime_sq_v4 hq_prime]
      exact Nat.le_of_dvd (by omega) (sigma_one_prime_sq_v4 hq_prime ▸ hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  by_cases hq17 : q < 17
  · have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
      by_contra hnot
      have h915 : q = 9 ∨ q = 15 := by omega
      rcases h915 with rfl | rfl <;> exact absurd hq_prime (by norm_num)
    have hp61 : P.p ≤ 61 := by
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad; have := P.hp4; omega
      · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] using hp_dvd_quad) with h3 | h19
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
      · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] using hp_dvd_quad) with h7 | h19
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
      · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hp_dvd_quad) with h3 | h61
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61; omega
    obtain ⟨h50, h16M⟩ := (c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).2 hp61
    exact ⟨Or.inl h50, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 15820312 ≤ 16566357)) h16M⟩
  have hq_ge17 : 17 ≤ q := by omega
  have hq_m3 : q % 3 = 1 := by
    have hne0 : q % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq_prime).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_prime h2 r₁ hd1
    omega
  obtain ⟨⟨_, h49⟩, hq_m3_disj⟩ := euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_prime hq_m3 hp_dvd_quad
  have h361 : 361 * P.p ≤ 127 * q ^ 2 := by
    rcases hq_m3_disj with ⟨rfl, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  obtain ⟨_, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds_v4 hq_prime hr₁_odd hr₂_odd hlt hd1 hd2
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := hsq
      _ = 9 * q ^ 4 := by ring
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr₁r₂_dvd : q * r₁ * r₂ ∣ P.m := by
    have h1 : q * r₁ ∣ P.m := hcop_qr₁.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem)
    exact (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr₁r₂_dvd).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_r12c : P.s * P.v ^ 2 ∣ r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
  by_cases hr₂_sq_h : r₂ ^ 2 ∣ P.s * P.v ^ 2
  · have hr₂_le_h : r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr₂_sq_h
    have h4r₂_lt : 4 * r₂ < 3 * q := by
      have h16 : (4 * r₂) ^ 2 < (3 * q) ^ 2 := by
        have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
        have h2r2 : 2 * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by omega
        calc (4 * r₂) ^ 2 = 8 * (2 * r₂ ^ 2) := by ring
          _ ≤ 8 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 8 h2r2
          _ < 9 * q ^ 2 := by omega
          _ = (3 * q) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h16
    have hq_lt_6r₁ : q < 6 * r₁ := by omega
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · exfalso
      have hr1r2_h : r₁ * r₂ ^ 2 ∣ P.s * P.v ^ 2 :=
        (hcop_r₁r₂.pow_right 2).mul_dvd_of_dvd_of_dvd hr₁_h hr₂_sq_h
      have hle : 2 * r₁ * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by
        have := Nat.le_of_dvd hh_pos hr1r2_h; linarith
      have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq3_lt : q ^ 3 < 12 * (q ^ 2 + q + 2) := by
        calc q ^ 3 = q * q ^ 2 := by ring
          _ < (6 * r₁) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq_lt_6r₁ hq2_4r2
          _ = 12 * (2 * r₁ * r₂ ^ 2) := by ring
          _ ≤ 12 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 12 hle
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
      have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
        calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq_ge17
          _ = q ^ 3 := by ring
      omega
    · have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := by
          simpa only [mul_assoc] using hh_dvd_r12c
        exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₂ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₂_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor1
      have hlin : q ^ 2 * r₁ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₁ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₁_prime.pos 2)
        calc q ^ 2 * r₁ ^ 2 * P.p < q ^ 2 * r₁ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₁ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_36 : q ^ 2 < 36 * r₁ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide : 2 ≠ 0)
        calc q ^ 2 < (6 * r₁) ^ 2 := h
          _ = 36 * r₁ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 72 * P.m ^ 2 := by
        calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (36 * r₁ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_36 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 36 * (q ^ 2 * r₁ ^ 2 * P.p) := by ring
          _ < 36 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 72 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 162 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (162 * P.m ^ 2) := by
          calc 4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (72 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (162 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 162 * n := by
        calc 1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (162 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 162 * (P.p * P.m ^ 2) := by ring
          _ = 162 * n := by rw [← hn1]
      have h18 := c2_r2_sq_dvd_h_rad18_v4 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
        hr₁_neq hr₂_neq hlt hq_ge17 hp_dvd_σq hd1 hd2 hq_lt_2r₂ hq_lt_6r₁ h4r₂_lt hq_ndvd_h hr₁_h hq4p
      exact ⟨Or.inl (rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h18 (by decide)),
        c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 15820312 hperf.2 h225 (by norm_num) hp4⟩
  · by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
    · have hh_dvd_r2 : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * c₀ ^ 2) := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact dvd_prime_mul_of_dvd_prime_sq_mul_v4 hr₂_prime h1 hr₂_sq_h
      have hh_le_r2 : P.s * P.v ^ 2 ≤ r₂ * (r₁ ^ 2 * c₀ ^ 2) :=
        Nat.le_of_dvd (Nat.mul_pos hr₂_prime.pos (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2))) hh_dvd_r2
      have hlin_r2 : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ := Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos
        calc q ^ 2 * r₂ * P.p < q ^ 2 * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ * (r₂ * (r₁ ^ 2 * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le_r2
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
        calc q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
          _ < (q ^ 2 * P.p) * (2 * r₂) :=
              Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin_r2 (by decide)
          _ = 4 * P.m ^ 2 := by ring
      obtain ⟨t, ht_mem, ht_ner₂, hr₂_dvd_σt⟩ :=
        exists_prime_dvd_sigma_of_dvd_index_v4 P hα1 hr₂_mem hr₂_h hr₂_sq_h
      by_cases ht_eq_q : t = q
      · rw [ht_eq_q] at hr₂_dvd_σt
        have hr₂_dvd_quad : r₂ ∣ q ^ 2 + q + 1 := by
          rwa [he1, mul_one, sigma_one_prime_sq_v4 hq_prime] at hr₂_dvd_σt
        obtain ⟨h5, h10p4⟩ := (c2_t_eq_q_or_r1_rad_v4 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
          hr₁_neq hr₂_neq hlt hq_ge17 hp_dvd_σq hd1 hq_lt_2r₂ hq_ndvd_h hr₂_h hr₂_sq_h hq3p).1 hr₂_dvd_quad
        exact ⟨Or.inl (rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h5 (by decide)),
          c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 15820312 hperf.2 h225 (by norm_num) h10p4⟩
      · by_cases ht_eq_r₁ : t = r₁
        · rw [ht_eq_r₁] at hr₂_dvd_σt
          have hr₂_dvd_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1 := by
            rwa [hf₁1, mul_one, sigma_one_prime_sq_v4 hr₁_prime] at hr₂_dvd_σt
          obtain ⟨h18, h8p8⟩ := (c2_t_eq_q_or_r1_rad_v4 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
            hr₁_neq hr₂_neq hlt hq_ge17 hp_dvd_σq hd1 hq_lt_2r₂ hq_ndvd_h hr₂_h hr₂_sq_h hq3p).2 hr₂_dvd_r1
          exact ⟨Or.inl (rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h18 (by decide)),
            c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_v4 15820312 hperf.2 h225 (by norm_num) h8p8⟩
        · have hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m := fun ht2 ↦
            brauer_three_mul_r_rad_le_v4 hodd hperf P ht_mem ht2
          obtain ⟨⟨_, hp4_2n, h129B⟩, h_ge2⟩ := odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul hodd hperf P hα1
            hq_mem hr₁_mem hr₂_mem ht_mem he1 hf₁1 hf₂1 hr₁_neq hr₂_neq hlt ht_eq_q ht_eq_r₁ ht_ner₂
            hp_dvd_σq h49 h361 hd1 hq_lt_2r₂ hr₂_dvd_σt hbrauer
          have h15M : 15820312 * (radical n) ^ 8 < n ^ 5 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 15820312 ≤ 1294246656)) h129B
          have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
          have het_ge1 : 1 ≤ P.m.factorization t :=
            (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          by_cases het2 : 2 ≤ P.m.factorization t
          · exact ⟨Or.inl (h_ge2 het2).2, h15M⟩
          · have hp4_2n' : 1 * P.p ^ 4 < 2 * n := by simpa only [one_mul] using hp4_2n
            exact ⟨Or.inr ((c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).1 1 2 (by decide) (by decide) hp4_2n'), h15M⟩
    · have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₂_prime.pos 2)
        calc q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
        calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_4 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
          _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 8 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 18 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (18 * P.m ^ 2) := by
          calc 4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (8 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (18 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 18 * n := by
        calc 1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (18 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 18 * (P.p * P.m ^ 2) := by ring
          _ = 18 * n := by rw [← hn1]
      have h18 := c2_r2_ndvd_h_rad18_v4 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
        hr₁_neq hr₂_neq hlt hq_ge17 hp_dvd_σq hd1 hq_lt_2r₂ hq_ndvd_h hr₂_h
      exact ⟨Or.inl (rad_pow50_lt_n_pow31_of_pow_bound_v4 hperf.2 h18 (by decide)),
        c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 15820312 hperf.2 h225 (by norm_num) hp4⟩

/-! ### Block 3a — `C1` Branch (a) `327 * K^4` & private foundation `ChainPred_v4` (`ZERO 10^17`) -/

/-- **[Block 3 — Thm 9 (`C1` Branch a: `327 * K^4 * rad^8 < n^5` & `16566357 * rad^8 < n^5`, ZERO `10^17`)]** -/
theorem c1_branch_a_327_k_pow4
    {n t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ht_mem : t ∈ P.m.primeFactors) (he2 : 2 ≤ P.m.factorization t)
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m)
    (hcubic : P.m.factorization t = 3 → 3 * t ^ 2 * radical n ≤ P.p * P.m)
    (hcore : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ (2 * P.m.factorization t)) :
    327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5 ∧
    16566357 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  set T : ℕ := t ^ (e - 1)
  have h1055 : 10556001 * P.p ^ 2 * (radical n) ^ 4 < 32258 * n ^ 3 := by
    by_cases he_eq2 : e = 2
    · have h3t : 3 * T * radical n ≤ P.p * P.m := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hbrauer he_eq2
      have hcore2 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * T ^ 4 := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hcore
      have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
        calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = (130321 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (32258 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hcore2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 32258 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
          _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t 4)
          _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
          _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases he_eq3 : e = 3
      · have h3t2 : 3 * T * radical n ≤ P.p * P.m := by
          simpa only [T, he_eq3, Nat.reduceSub] using hcubic he_eq3
        have hcore3 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * T ^ 4 := by
          have hle : t ^ 6 ≤ (t ^ 2) ^ 4 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht_prime.pos (by decide)
          have hc3 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ 6 := by simpa only [he_eq3] using hcore
          calc 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ 6 := hc3
            _ ≤ 32258 * P.m ^ 2 * (t ^ 2) ^ 4 := Nat.mul_le_mul_left _ hle
            _ = 32258 * P.m ^ 2 * T ^ 4 := by simp only [T, he_eq3, Nat.reduceSub]
        have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
          calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = (130321 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
            _ < (32258 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hcore3 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
            _ = 32258 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t2 4)
            _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have he4 : 4 ≤ e := by omega
        have hT_rad : T * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_v4 hm_pos.ne' ht_mem
          calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h81_le : 81 * t ^ (2 * e) ≤ T ^ 4 := by
          have h1 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
          have h2 : t ^ (4 + 2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h1
            _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
            _ ≤ t ^ (4 * (e - 1)) := h2
            _ = T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (e - 1), pow_mul]
        have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
          calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = 81 * (130321 * P.p ^ 3) * (radical n) ^ 4 := by ring
            _ < 81 * (32258 * P.m ^ 2 * t ^ (2 * e)) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hcore (by decide)) (pow_pos hrad_pos 4)
            _ = 32258 * P.m ^ 2 * (81 * t ^ (2 * e)) * (radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * T ^ 4 * (radical n) ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h81_le)
            _ = 32258 * P.m ^ 2 * (T * radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have hK_rad : K * radical n = P.p * P.m := by
    calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
      _ = P.p * P.m := by rw [hK_eq]
  have hK2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    calc P.p * (K ^ 2 * (radical n) ^ 2) = P.p * (K * radical n) ^ 2 := by ring
      _ = P.p * (P.p * P.m) ^ 2 := by rw [hK_rad]
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  have hK4 : K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 := by
    calc K ^ 4 * (radical n) ^ 4 = (K ^ 2 * (radical n) ^ 2) ^ 2 := by ring
      _ = (P.p * n) ^ 2 := by rw [hK2]
      _ = P.p ^ 2 * n ^ 2 := by ring
  have h1055_K4 : 10556001 * K ^ 4 * (radical n) ^ 8 < 32258 * n ^ 5 := by
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
    calc P.p ^ 2 * (10556001 * K ^ 4 * (radical n) ^ 8)
        = (10556001 * P.p ^ 2 * (radical n) ^ 4) * (K ^ 4 * (radical n) ^ 4) := by ring
      _ = (10556001 * P.p ^ 2 * (radical n) ^ 4) * (P.p ^ 2 * n ^ 2) := by rw [hK4]
      _ < (32258 * n ^ 3) * (P.p ^ 2 * n ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h1055 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hperf.2 2))
      _ = P.p ^ 2 * (32258 * n ^ 5) := by ring
  have h327 : 327 * K ^ 4 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 32258 * 327 ≤ 10556001 := by norm_num
    refine Nat.lt_of_mul_lt_mul_left (a := 32258) ?_
    calc 32258 * (327 * K ^ 4 * (radical n) ^ 8) = (32258 * 327) * (K ^ 4 * (radical n) ^ 8) := by ring
      _ ≤ 10556001 * (K ^ 4 * (radical n) ^ 8) := Nat.mul_le_mul_right _ hc
      _ = 10556001 * K ^ 4 * (radical n) ^ 8 := by ring
      _ < 32258 * n ^ 5 := h1055_K4
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have h16M : 16566357 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 32258 * 16566357 ≤ 10556001 * 15 ^ 4 := by norm_num
    have hK4_ge : 15 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h15_K 4
    refine Nat.lt_of_mul_lt_mul_left (a := 32258) ?_
    calc 32258 * (16566357 * (radical n) ^ 8) = (32258 * 16566357) * (radical n) ^ 8 := by ring
      _ ≤ (10556001 * 15 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
      _ ≤ (10556001 * K ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK4_ge)
      _ < 32258 * n ^ 5 := h1055_K4
  exact ⟨h327, h16M⟩

private theorem dvd_list_prod_mul_of_sq_dvd_v4 {h A : ℕ} (K : List ℕ) (hnd : K.Nodup)
    (hp : ∀ x ∈ K, x.Prime ∧ ¬ (x ^ 2 ∣ h)) (hdvd : h ∣ K.prod ^ 2 * A) :
    h ∣ K.prod * A := by
  induction K generalizing A with
  | nil => simpa only [List.prod_nil, one_pow, one_mul] using hdvd
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hp x List.mem_cons_self
    have hdvd1 : h ∣ x ^ 2 * (xs.prod ^ 2 * A) := by
      rwa [List.prod_cons, mul_pow, mul_assoc] at hdvd
    have hdvd2 : h ∣ xs.prod ^ 2 * (x * A) := by
      have h1 := dvd_prime_mul_of_dvd_prime_sq_mul_v4 hx.1 hdvd1 hx.2
      rwa [show x * (xs.prod ^ 2 * A) = xs.prod ^ 2 * (x * A) by ring] at h1
    have hxs := ih hnd.2 (fun y hy ↦ hp y (List.mem_cons_of_mem x hy)) hdvd2
    rw [List.prod_cons]
    rwa [show xs.prod * (x * A) = x * xs.prod * A by ring] at hxs

private theorem dvd_list_prod_of_forall_dvd_v4 {h : ℕ} (K : List ℕ) (hnd : K.Nodup)
    (hp : ∀ x ∈ K, x.Prime ∧ x ∣ h) : K.prod ∣ h := by
  induction K with
  | nil => simp only [List.prod_nil, one_dvd]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hp x List.mem_cons_self
    have hxs : xs.prod ∣ h := ih hnd.2 (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))
    have hcop : Nat.Coprime x xs.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun y hy ↦ ?_
      have hy_p := (hp y (List.mem_cons_of_mem x hy)).1
      exact (Nat.coprime_primes hx.1 hy_p).mpr (fun heq ↦ hnd.1 (heq ▸ hy))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hx.2 hxs

private theorem sigma_one_m_sq_lt_two_mul_v4 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hcop : Nat.Coprime (P.p ^ P.α) (P.m ^ 2) := P.hcop.pow P.α 2
  have hmul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = P.p ^ P.α * (2 * P.m ^ 2) := by
    calc σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = σ 1 (P.p ^ P.α * P.m ^ 2) :=
          (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = σ 1 n := by rw [← P.hn_eq]
      _ = 2 * n := hσn
      _ = 2 * (P.p ^ P.α * P.m ^ 2) := congrArg (2 * ·) P.hn_eq
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by ring
  have hp_lt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
    rw [sigma_one_prime_pow P.hp_prime]
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have h0_mem : 0 ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (by omega)
    have hα_mem : P.α ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (Nat.lt_succ_self P.α)
    have hsub : ({0, P.α} : Finset ℕ) ⊆ Finset.range (P.α + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : 1 + P.p ^ P.α ≤ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := by
      calc 1 + P.p ^ P.α = P.p ^ 0 + P.p ^ P.α := by rw [pow_zero]
        _ = ∑ i ∈ ({0, P.α} : Finset ℕ), P.p ^ i := by rw [Finset.sum_pair (by omega)]
        _ ≤ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := Finset.sum_le_sum_of_subset hsub
    omega
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero 2 hm_pos.ne'⟩⟩
  have hlt : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right hp_lt hσm_pos
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem list_prod_primeFactors_decomp_v4 {m : ℕ} (hm0 : m ≠ 0) (L : List ℕ)
    (hnd : L.Nodup) (hL : ∀ x ∈ L, x ∈ m.primeFactors ∧ m.factorization x = 1) :
    L.prod ∣ m ∧ Nat.Coprime L.prod (m / L.prod) ∧
    (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (L.prod ^ 2) := by
  induction L with
  | nil =>
    simp only [List.prod_nil, one_dvd, Nat.div_one, Nat.coprime_one_left_eq_true, List.map_nil,
      one_pow, isMultiplicative_sigma.map_one, and_self]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hL x List.mem_cons_self
    have hx_prime : x.Prime := Nat.prime_of_mem_primeFactors hx.1
    have hx_dvd : x ∣ m := Nat.dvd_of_mem_primeFactors hx.1
    obtain ⟨hxs_dvd, hxs_cop, hxs_σ⟩ := ih hnd.2 (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
    have hcop_x_xs : Nat.Coprime x xs.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun y hy ↦ ?_
      have hy_prime : y.Prime := Nat.prime_of_mem_primeFactors (hL y (List.mem_cons_of_mem x hy)).1
      exact (Nat.coprime_primes hx_prime hy_prime).mpr (fun heq ↦ hnd.1 (heq ▸ hy))
    have hdvd : (x :: xs).prod ∣ m := by
      rw [List.prod_cons]; exact hcop_x_xs.mul_dvd_of_dvd_of_dvd hx_dvd hxs_dvd
    set c : ℕ := m / (x :: xs).prod
    have hm_eq : m = x * xs.prod * c := by rw [← List.prod_cons]; exact (Nat.mul_div_cancel' hdvd).symm
    have hxs_pos : 0 < xs.prod := List.prod_pos fun y hy ↦
      (Nat.prime_of_mem_primeFactors (hL y (List.mem_cons_of_mem x hy)).1).pos
    have hx_ndvd_c : ¬ (x ∣ c) := by
      intro hxc
      have hx2_dvd : x ^ 2 ∣ m := by obtain ⟨k, hk⟩ := hxc; rw [hm_eq, hk]; exact ⟨xs.prod * k, by ring⟩
      have hle : 2 ≤ m.factorization x := (hx_prime.pow_dvd_iff_le_factorization hm0).mp hx2_dvd
      omega
    have hcop_x_c : Nat.Coprime x c := hx_prime.coprime_iff_not_dvd.mpr hx_ndvd_c
    have hdiv_xs : m / xs.prod = x * c := by
      have h1 : m = xs.prod * (x * c) := by rw [hm_eq]; ring
      rw [h1, Nat.mul_div_cancel_left _ hxs_pos]
    have hcop_xs_c : Nat.Coprime xs.prod c := by
      rw [hdiv_xs] at hxs_cop; exact hxs_cop.coprime_dvd_right (dvd_mul_left c x)
    have hcop_all : Nat.Coprime (x :: xs).prod c := by
      rw [List.prod_cons]; exact hcop_x_c.mul_left hcop_xs_c
    have hσ_eq : ((x :: xs).map (fun y ↦ σ 1 (y ^ 2))).prod = σ 1 ((x :: xs).prod ^ 2) := by
      rw [List.map_cons, List.prod_cons, List.prod_cons, mul_pow, hxs_σ,
        ← isMultiplicative_sigma.map_mul_of_coprime (hcop_x_xs.pow 2 2)]
    exact ⟨hdvd, hcop_all, hσ_eq⟩

private theorem sigma_list_prod_sq_lt_two_mul_v4 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ x ∈ L, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1) :
    (L.map (fun x ↦ σ 1 (x ^ 2))).prod < 2 * L.prod ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hdvd, hcop, hσ_eq⟩ := list_prod_primeFactors_decomp_v4 hm_pos.ne' L hnd hL
  set c : ℕ := P.m / L.prod
  have hm_eq : P.m = L.prod * c := (Nat.mul_div_cancel' hdvd).symm
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, mul_zero] at hm_eq; omega
    · exact hp
  have hσ_mul : σ 1 (L.prod ^ 2) * σ 1 (c ^ 2) = σ 1 (P.m ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2), ← mul_pow, ← hm_eq]
  have hc2_le : c ^ 2 ≤ σ 1 (c ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero 2 hc_pos.ne'⟩)
  have hm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_one_m_sq_lt_two_mul_v4 hperf P
  have hmul : (L.map (fun x ↦ σ 1 (x ^ 2))).prod * c ^ 2 < (2 * L.prod ^ 2) * c ^ 2 := by
    calc (L.map (fun x ↦ σ 1 (x ^ 2))).prod * c ^ 2 = σ 1 (L.prod ^ 2) * c ^ 2 := by rw [hσ_eq]
      _ ≤ σ 1 (L.prod ^ 2) * σ 1 (c ^ 2) := Nat.mul_le_mul_left _ hc2_le
      _ = σ 1 (P.m ^ 2) := hσ_mul
      _ < 2 * P.m ^ 2 := hm2_lt
      _ = (2 * L.prod ^ 2) * c ^ 2 := by rw [hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem three_mul_sq_le_quad_of_sq_dvd_v4 {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
    (hdvd : q ^ 2 ∣ r ^ 2 + r + 1) :
    3 * q ^ 2 ≤ r ^ 2 + r + 1 ∧ 3 * q ^ 2 < 2 * r ^ 2 := by
  obtain ⟨j, hj⟩ := hdvd
  have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hj; omega
  have hj_ne1 : j ≠ 1 := fun h1 ↦ by
    rw [h1, mul_one] at hj
    have hr_lt_q : r < q := by
      by_contra hle; have hsq : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2; omega
    have hsq : (r + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hr_lt_q 2
    have hexp : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hj_ne2 : j ≠ 2 := fun h2 ↦ by
    rw [h2] at hj; obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  have hj3 : 3 ≤ j := by omega
  have h1 : 3 * q ^ 2 ≤ r ^ 2 + r + 1 := by rw [hj, mul_comm 3 (q ^ 2)]; exact Nat.mul_le_mul_left (q ^ 2) hj3
  have h2 : r ^ 2 + r + 1 < 2 * r ^ 2 := by
    have hr_sq : 3 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr3
    omega
  exact ⟨h1, lt_of_le_of_lt h1 h2⟩

private theorem not_nine_dvd_quad_v4 (r : ℕ) : ¬ (9 ∣ r ^ 2 + r + 1) := by
  intro h9
  have hm : (r ^ 2 + r + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  have hlt : r % 9 < 9 := Nat.mod_lt r (by decide)
  have hmod : (r ^ 2 + r + 1) % 9 = ((r % 9) ^ 2 + r % 9 + 1) % 9 := by
    have hsq : r ^ 2 % 9 = (r % 9) ^ 2 % 9 := Nat.pow_mod r 2 9
    calc (r ^ 2 + r + 1) % 9 = ((r ^ 2 + r) % 9 + 1 % 9) % 9 := Nat.add_mod _ _ _
      _ = ((r ^ 2 % 9 + r % 9) % 9 + 1 % 9) % 9 := by rw [Nat.add_mod (r ^ 2)]
      _ = (((r % 9) ^ 2 % 9 + (r % 9) % 9) % 9 + 1 % 9) % 9 := by rw [hsq, Nat.mod_eq_of_lt hlt]
      _ = (((r % 9) ^ 2 + r % 9) % 9 + 1 % 9) % 9 := by rw [← Nat.add_mod ((r % 9) ^ 2)]
      _ = ((r % 9) ^ 2 + r % 9 + 1) % 9 := (Nat.add_mod _ _ _).symm
  rw [hmod] at hm
  interval_cases h : r % 9 <;> omega

private def ChainPred_v4 (q : ℕ) : List ℕ → Prop
  | [] => False
  | [r] => q ^ 2 ∣ σ 1 (r ^ 2)
  | curr :: r :: rest => r ∣ σ 1 (curr ^ 2) ∧ ChainPred_v4 q (r :: rest)

private theorem chainPred_lower_v4 {q : ℕ} (L : List ℕ) (hne : L ≠ [])
    (hL : ∀ x ∈ L, x.Prime ∧ Odd x) (hc : ChainPred_v4 q L) :
    3 * q ^ 2 * L.tail.prod ≤ (L.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  match L with
  | [] => exact absurd rfl hne
  | [r] =>
    simp only [List.tail_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.prod_cons]
    have hr := hL r List.mem_cons_self
    have hr3 : 3 ≤ r := by have := hr.1.two_le; have := Nat.odd_iff.mp hr.2; omega
    have hq2 : q ^ 2 ∣ r ^ 2 + r + 1 := by
      dsimp only [ChainPred_v4] at hc; rwa [sigma_one_prime_sq_v4 hr.1] at hc
    have h1 := (three_mul_sq_le_quad_of_sq_dvd_v4 hr.2 hr3 hq2).1
    rwa [sigma_one_prime_sq_v4 hr.1]
  | curr :: r :: rest =>
    dsimp only [ChainPred_v4] at hc
    have ih := chainPred_lower_v4 (r :: rest) (List.cons_ne_nil r rest)
      (fun x hx ↦ hL x (List.mem_cons_of_mem curr hx)) hc.2
    have hcurr := hL curr List.mem_cons_self
    have hσ_pos : 0 < σ 1 (curr ^ 2) := by rw [sigma_one_prime_sq_v4 hcurr.1]; omega
    have hr_le : r ≤ σ 1 (curr ^ 2) := Nat.le_of_dvd hσ_pos hc.1
    simp only [List.tail_cons, List.prod_cons, List.map_cons] at ih ⊢
    calc 3 * q ^ 2 * (r * rest.prod) = r * (3 * q ^ 2 * rest.prod) := by ring
      _ ≤ σ 1 (curr ^ 2) * (σ 1 (r ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
          Nat.mul_le_mul hr_le ih

private theorem chainPred_telescoping_v4 {n q curr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (prev : List ℕ) (hnd : (curr :: prev).Nodup)
    (hL : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hc : ChainPred_v4 q (curr :: prev)) :
    3 * q ^ 2 < 2 * (curr :: prev).prod * curr := by
  have hL' : ∀ x ∈ curr :: prev, x.Prime ∧ Odd x := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hL x hx).1, odd_of_mem_m_primeFactors_v4 hodd P (hL x hx).1⟩
  have hlow := chainPred_lower_v4 (curr :: prev) (List.cons_ne_nil curr prev) hL' hc
  have hup := sigma_list_prod_sq_lt_two_mul_v4 hperf P (curr :: prev) hnd hL
  have hprev_pos : 0 < prev.prod :=
    List.prod_pos fun x hx ↦ (hL' x (List.mem_cons_of_mem curr hx)).1.pos
  have hlt : 3 * q ^ 2 * prev.prod < (2 * (curr :: prev).prod * curr) * prev.prod := by
    calc 3 * q ^ 2 * prev.prod = 3 * q ^ 2 * (curr :: prev).tail.prod := rfl
      _ ≤ ((curr :: prev).map (fun x ↦ σ 1 (x ^ 2))).prod := hlow
      _ < 2 * (curr :: prev).prod ^ 2 := hup
      _ = 2 * (curr :: prev).prod * (curr * prev.prod) := by rw [List.prod_cons]; ring
      _ = (2 * (curr :: prev).prod * curr) * prev.prod := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem chainPred_cycle_lower_v4 {q c : ℕ} (hq : q.Prime) (K : List ℕ) (hne : K ≠ [])
    (hnd : K.Nodup) (hK : ∀ x ∈ K, x.Prime ∧ Odd x ∧ x ≠ q)
    (hc_prime : c.Prime) (hc_nmem : c ∉ K) (hc_neq : c ≠ q)
    (hchain : ChainPred_v4 q K) (hex : ∃ t ∈ K, c ∣ σ 1 (t ^ 2)) :
    q ^ 2 * c * K.tail.prod ≤ (K.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  match K with
  | [] => exact absurd rfl hne
  | [r] =>
    obtain ⟨t, ht, hct⟩ := hex
    simp only [List.mem_singleton] at ht; subst ht
    have hr := hK t List.mem_cons_self
    have hcop : Nat.Coprime (q ^ 2) c :=
      ((Nat.coprime_primes hq hc_prime).mpr hc_neq.symm).pow_left 2
    have hq2c_dvd : q ^ 2 * c ∣ σ 1 (t ^ 2) := by
      dsimp only [ChainPred_v4] at hchain; exact hcop.mul_dvd_of_dvd_of_dvd hchain hct
    have hσ_pos : 0 < σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_v4 hr.1]; omega
    simp only [List.tail_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.prod_cons]
    exact Nat.le_of_dvd hσ_pos hq2c_dvd
  | u :: v :: rest =>
    rw [List.nodup_cons] at hnd
    have hK' : ∀ x ∈ v :: rest, x.Prime ∧ Odd x ∧ x ≠ q :=
      fun x hx ↦ hK x (List.mem_cons_of_mem u hx)
    have hK_low : ∀ x ∈ v :: rest, x.Prime ∧ Odd x :=
      fun x hx ↦ ⟨(hK' x hx).1, (hK' x hx).2.1⟩
    have hv := hK v (List.mem_cons_of_mem u List.mem_cons_self)
    have hu := hK u List.mem_cons_self
    have hσu_pos : 0 < σ 1 (u ^ 2) := by rw [sigma_one_prime_sq_v4 hu.1]; omega
    dsimp only [ChainPred_v4] at hchain
    obtain ⟨t, ht, hct⟩ := hex
    rcases List.mem_cons.mp ht with htu | ht_rest
    · have hc_nev : c ≠ v := fun h ↦ hc_nmem (List.mem_cons_of_mem u (by rw [h]; exact List.mem_cons_self))
      have hcop : Nat.Coprime v c := (Nat.coprime_primes hv.1 hc_prime).mpr hc_nev.symm
      have hvc_le : v * c ≤ σ 1 (u ^ 2) :=
        Nat.le_of_dvd hσu_pos (hcop.mul_dvd_of_dvd_of_dvd hchain.1 (htu ▸ hct))
      have hlow := chainPred_lower_v4 (v :: rest) (List.cons_ne_nil v rest) hK_low hchain.2
      have hq2_le : q ^ 2 * rest.prod ≤ ((v :: rest).map (fun x ↦ σ 1 (x ^ 2))).prod := by
        have h1 : q ^ 2 * rest.prod ≤ 3 * q ^ 2 * rest.prod := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
        exact le_trans h1 hlow
      simp only [List.tail_cons, List.prod_cons, List.map_cons]
      calc q ^ 2 * c * (v * rest.prod) = (v * c) * (q ^ 2 * rest.prod) := by ring
        _ ≤ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
            simp only [List.map_cons, List.prod_cons] at hq2_le
            exact Nat.mul_le_mul hvc_le hq2_le
    · have hv_le : v ≤ σ 1 (u ^ 2) := Nat.le_of_dvd hσu_pos hchain.1
      have ih := chainPred_cycle_lower_v4 hq (v :: rest) (List.cons_ne_nil v rest)
        hnd.2 hK' hc_prime (fun h ↦ hc_nmem (List.mem_cons_of_mem u h)) hc_neq hchain.2
        ⟨t, ht_rest, hct⟩
      simp only [List.tail_cons, List.prod_cons, List.map_cons] at ih ⊢
      calc q ^ 2 * c * (v * rest.prod) = v * (q ^ 2 * c * rest.prod) := by ring
        _ ≤ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
            Nat.mul_le_mul hv_le ih

private theorem chainPred_cycle_bound_v4 {n q curr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (prev : List ℕ) (hprev_ne : prev ≠ [])
    (hnd : (curr :: prev).Nodup)
    (hL : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hneq : ∀ x ∈ curr :: prev, x ≠ q) (hchain : ChainPred_v4 q (curr :: prev))
    (t : ℕ) (ht : t ∈ prev) (hcurr_dvd : curr ∣ σ 1 (t ^ 2)) :
    q ^ 2 < 2 * (curr :: prev).prod := by
  rw [List.nodup_cons] at hnd
  have hcurr_mem := List.mem_cons_self (a := curr) (l := prev)
  have hcurr_prime : curr.Prime := Nat.prime_of_mem_primeFactors (hL curr hcurr_mem).1
  have hcurr_neq : curr ≠ q := hneq curr hcurr_mem
  have hprev_L : ∀ x ∈ prev, x.Prime ∧ Odd x ∧ x ≠ q := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hL x (List.mem_cons_of_mem curr hx)).1,
     odd_of_mem_m_primeFactors_v4 hodd P (hL x (List.mem_cons_of_mem curr hx)).1,
     hneq x (List.mem_cons_of_mem curr hx)⟩
  have hchain_prev : ChainPred_v4 q prev := by
    match prev, hprev_ne with
    | _ :: _, _ => exact hchain.2
  have hcyc := chainPred_cycle_lower_v4 hq_prime prev hprev_ne hnd.2 hprev_L
    hcurr_prime hnd.1 hcurr_neq hchain_prev ⟨t, ht, hcurr_dvd⟩
  have hhead_dvd : prev.head hprev_ne ∣ σ 1 (curr ^ 2) := by
    match prev, hprev_ne with
    | _ :: _, _ => exact hchain.1
  have hσcurr_pos : 0 < σ 1 (curr ^ 2) := by rw [sigma_one_prime_sq_v4 hcurr_prime]; omega
  have hhead_le : prev.head hprev_ne ≤ σ 1 (curr ^ 2) := Nat.le_of_dvd hσcurr_pos hhead_dvd
  have hprev_eq : prev.head hprev_ne * prev.tail.prod = prev.prod := by
    match prev, hprev_ne with
    | _ :: _, _ => exact rfl
  have hup := sigma_list_prod_sq_lt_two_mul_v4 hperf P (curr :: prev)
    (List.nodup_cons.mpr hnd) hL
  have hlt : q ^ 2 * (curr :: prev).prod < (2 * (curr :: prev).prod) * (curr :: prev).prod := by
    calc q ^ 2 * (curr :: prev).prod = q ^ 2 * curr * (prev.head hprev_ne * prev.tail.prod) := by
          rw [List.prod_cons, hprev_eq]; ring
      _ = prev.head hprev_ne * (q ^ 2 * curr * prev.tail.prod) := by ring
      _ ≤ σ 1 (curr ^ 2) * (prev.map (fun x ↦ σ 1 (x ^ 2))).prod := Nat.mul_le_mul hhead_le hcyc
      _ = ((curr :: prev).map (fun x ↦ σ 1 (x ^ 2))).prod := rfl
      _ < 2 * (curr :: prev).prod ^ 2 := hup
      _ = (2 * (curr :: prev).prod) * (curr :: prev).prod := by rw [sq, ← mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! ### Block 3b — `C1` V4 descent, Master Dichotomy `327 * K^4` & Single Lever (`ZERO 10^17`) -/

private theorem c1_chain_descent_v4 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_mod1 : (q = 13 ∧ P.p = 61) ∨ (19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hq5 : 5 ≤ q)
    (curr : ℕ) (prev : List ℕ)
    (hL_nd : (curr :: prev).Nodup)
    (hL_mem : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors)
    (hL_exp : ∀ x ∈ curr :: prev, P.m.factorization x = 1)
    (hL_neq : ∀ x ∈ curr :: prev, x ≠ q)
    (hL_h : ∀ x ∈ curr :: prev, x ∣ P.s * P.v ^ 2)
    (hL_nh2 : ∀ x ∈ curr :: prev, ¬ (x ^ 2 ∣ P.s * P.v ^ 2))
    (hL_chain : ChainPred_v4 q (curr :: prev)) :
    ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    16566357 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := h
      _ = 9 * q ^ 4 := by ring
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  set L : List ℕ := curr :: prev
  have hL_pair : ∀ x ∈ L, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 :=
    fun x hx ↦ ⟨hL_mem x hx, hL_exp x hx⟩
  have hL_prime : ∀ x ∈ L, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hL_mem x hx)
  have hL_pos : 0 < L.prod := List.prod_pos fun x hx ↦ (hL_prime x hx).pos
  have hL_dvd_h : L.prod ∣ P.s * P.v ^ 2 :=
    dvd_list_prod_of_forall_dvd_v4 L hL_nd fun x hx ↦ ⟨hL_prime x hx, hL_h x hx⟩
  have h2L_le : 2 * L.prod ≤ P.p + 1 := by
    have hle : L.prod ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hL_dvd_h
    omega
  have hcop_qL : Nat.Coprime q L.prod := by
    refine Nat.coprime_list_prod_right_iff.mpr fun x hx ↦ ?_
    exact (Nat.coprime_primes hq_prime (hL_prime x hx)).mpr (hL_neq x hx).symm
  have hL_dvd_m : L.prod ∣ P.m :=
    (list_prod_primeFactors_decomp_v4 hm_pos.ne' L hL_nd hL_pair).1
  have hqL_dvd : q * L.prod ∣ P.m :=
    hcop_qL.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hL_dvd_m
  set c : ℕ := P.m / (q * L.prod)
  have hm_fac : P.m = q * L.prod * c := (Nat.mul_div_cancel' hqL_dvd).symm
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_Lc : P.s * P.v ^ 2 ∣ L.prod * c ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (L.prod ^ 2 * c ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (L.prod ^ 2 * c ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    have hnoq : P.s * P.v ^ 2 ∣ L.prod ^ 2 * c ^ 2 :=
      ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
    exact dvd_list_prod_mul_of_sq_dvd_v4 L hL_nd (fun x hx ↦ ⟨hL_prime x hx, hL_nh2 x hx⟩) hnoq
  have hh_le_Lc : P.s * P.v ^ 2 ≤ L.prod * c ^ 2 :=
    Nat.le_of_dvd (Nat.mul_pos hL_pos (pow_pos hc_pos 2)) hh_dvd_Lc
  have h_lin : q ^ 2 * L.prod * P.p < 2 * P.m ^ 2 := by
    have hpos : 0 < q ^ 2 * L.prod := Nat.mul_pos (pow_pos hq_prime.pos 2) hL_pos
    calc q ^ 2 * L.prod * P.p < q ^ 2 * L.prod * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
      _ = 2 * q ^ 2 * L.prod * (P.s * P.v ^ 2) := by rw [hp1]; ring
      _ ≤ 2 * q ^ 2 * L.prod * (L.prod * c ^ 2) := Nat.mul_le_mul_left _ hh_le_Lc
      _ = 2 * (q * L.prod * c) ^ 2 := by ring
      _ = 2 * P.m ^ 2 := by rw [← hm_fac]
  have h_tel : 3 * q ^ 2 < 2 * L.prod * curr :=
    chainPred_telescoping_v4 hodd hperf P prev hL_nd hL_pair hL_chain
  have hcurr_mem : curr ∈ P.m.primeFactors := hL_mem curr List.mem_cons_self
  have hcurr_h : curr ∣ P.s * P.v ^ 2 := hL_h curr List.mem_cons_self
  have hcurr_nh2 : ¬ (curr ^ 2 ∣ P.s * P.v ^ 2) := hL_nh2 curr List.mem_cons_self
  obtain ⟨t, ht_mem, ht_ne_curr, hcurr_dvd_σt⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_v4 P hα1 hcurr_mem hcurr_h hcurr_nh2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
  set e_t : ℕ := P.m.factorization t
  have he_ge1 : 1 ≤ e_t :=
    (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
  have h2curr_lt : 2 * curr < 3 * t ^ (2 * e_t) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * e_t)) := sigma_prime_pow_pos_v4 ht_prime
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hcurr_dvd_σt))
      (two_mul_sigma_prime_pow_lt_three_mul_v4 ht_prime ht_odd (2 * e_t))
  by_cases he2 : 2 ≤ e_t
  · rcases hq_mod1 with ⟨_, hp61⟩ | ⟨_, h361⟩
    · obtain ⟨h50, h16M⟩ := (c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).2 (by omega)
      exact ⟨Or.inl h50, h16M⟩
    · have hq2_Lt : q ^ 2 < L.prod * t ^ (2 * e_t) := by
        have hmul : 3 * q ^ 2 < 3 * (L.prod * t ^ (2 * e_t)) := by
          calc 3 * q ^ 2 < L.prod * (2 * curr) := by
                rw [show L.prod * (2 * curr) = 2 * L.prod * curr by ring]; exact h_tel
            _ < L.prod * (3 * t ^ (2 * e_t)) := Nat.mul_lt_mul_of_pos_left h2curr_lt hL_pos
            _ = 3 * (L.prod * t ^ (2 * e_t)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hq4p : q ^ 4 * P.p < 2 * P.m ^ 2 * t ^ (2 * e_t) := by
        calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (L.prod * t ^ (2 * e_t)) :=
              Nat.mul_lt_mul_of_pos_left hq2_Lt (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = t ^ (2 * e_t) * (q ^ 2 * L.prod * P.p) := by ring
          _ < t ^ (2 * e_t) * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h_lin (pow_pos ht_prime.pos _)
          _ = 2 * P.m ^ 2 * t ^ (2 * e_t) := by ring
      have hcore : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ (2 * e_t) := by
        have hsq : 130321 * P.p ^ 2 ≤ 16129 * q ^ 4 := by
          calc 130321 * P.p ^ 2 = (361 * P.p) ^ 2 := by ring
            _ ≤ (127 * q ^ 2) ^ 2 := Nat.pow_le_pow_left h361 2
            _ = 16129 * q ^ 4 := by ring
        calc 130321 * P.p ^ 3 = (130321 * P.p ^ 2) * P.p := by ring
          _ ≤ (16129 * q ^ 4) * P.p := Nat.mul_le_mul_right P.p hsq
          _ = 16129 * (q ^ 4 * P.p) := by ring
          _ < 16129 * (2 * P.m ^ 2 * t ^ (2 * e_t)) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
          _ = 32258 * P.m ^ 2 * t ^ (2 * e_t) := by ring
      have hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m := fun ht2 ↦
        brauer_three_mul_r_rad_le_v4 hodd hperf P ht_mem ht2
      have hcubic : P.m.factorization t = 3 → 3 * t ^ 2 * radical n ≤ P.p * P.m := fun ht3 ↦
        (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem ht3).2
      obtain ⟨h327, h16M⟩ := c1_branch_a_327_k_pow4 hodd hperf P hα1 ht_mem he2 hbrauer hcubic hcore
      exact ⟨Or.inr h327, h16M⟩
  · have he1_t : e_t = 1 := by omega
    have h2curr_t2 : 2 * curr < 3 * t ^ 2 := by simpa only [he1_t, mul_one] using h2curr_lt
    by_cases ht_eq_q : t = q
    · exfalso
      have hcurr_dvd_quad : curr ∣ q ^ 2 + q + 1 := by
        rwa [ht_eq_q, he1_t, mul_one, sigma_one_prime_sq_v4 hq_prime] at hcurr_dvd_σt
      have hcurr_prime : curr.Prime := hL_prime curr List.mem_cons_self
      have hcurr_nep : curr ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hcurr_mem)
      have hp_curr_dvd : P.p * curr ∣ q ^ 2 + q + 1 :=
        ((Nat.coprime_primes P.hp_prime hcurr_prime).mpr hcurr_nep.symm).mul_dvd_of_dvd_of_dvd
          hp_dvd_quad hcurr_dvd_quad
      have hp_curr_le : P.p * curr ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_curr_dvd
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      have h15q2 : 15 * q ^ 2 < 6 * (q ^ 2 + q + 1) := by
        have h5_6 : 5 * (P.p + 1) ≤ 6 * P.p := by omega
        calc 15 * q ^ 2 = 5 * (3 * q ^ 2) := by ring
          _ < 5 * (2 * L.prod * curr) := Nat.mul_lt_mul_of_pos_left h_tel (by decide)
          _ = (5 * (2 * L.prod)) * curr := by ring
          _ ≤ (5 * (P.p + 1)) * curr := Nat.mul_le_mul_right curr (Nat.mul_le_mul_left 5 h2L_le)
          _ ≤ (6 * P.p) * curr := Nat.mul_le_mul_right curr h5_6
          _ = 6 * (P.p * curr) := by ring
          _ ≤ 6 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 6 hp_curr_le
      have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
      omega
    · by_cases ht_mem_L : t ∈ L
      · have ht_prev : t ∈ prev := by
          rcases List.mem_cons.mp ht_mem_L with rfl | ht_p
          · exact absurd rfl ht_ne_curr
          · exact ht_p
        have hprev_ne : prev ≠ [] := List.ne_nil_of_mem ht_prev
        have hcurr_dvd_t : curr ∣ σ 1 (t ^ 2) := by simpa only [he1_t, mul_one] using hcurr_dvd_σt
        have hq2_lt_2L : q ^ 2 < 2 * L.prod :=
          chainPred_cycle_bound_v4 hodd hperf P hq_prime prev hprev_ne hL_nd hL_pair
            hL_neq hL_chain t ht_prev hcurr_dvd_t
        have hq4p : q ^ 4 * P.p < 4 * P.m ^ 2 := by
          calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
            _ < (q ^ 2 * P.p) * (2 * L.prod) :=
                Nat.mul_lt_mul_of_pos_left hq2_lt_2L (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
            _ = 2 * (q ^ 2 * L.prod * P.p) := by ring
            _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h_lin (by decide)
            _ = 4 * P.m ^ 2 := by ring
        have hp3 : P.p ^ 3 < 9 * P.m ^ 2 := by
          have hmul : 4 * P.p ^ 3 < 4 * (9 * P.m ^ 2) := by
            calc 4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 9 * (q ^ 4 * P.p) := by ring
              _ < 9 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
              _ = 4 * (9 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp4 : 1 * P.p ^ 4 < 9 * n := by
          calc 1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
            _ < (9 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
            _ = 9 * (P.p * P.m ^ 2) := by ring
            _ = 9 * n := by rw [← hn1]
        exact ⟨Or.inr ((c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).1 1 9 (by decide) (by decide) hp4),
          c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 16566357 hperf.2 h225 (by norm_num) hp4⟩
      · have hq2_Lt2 : q ^ 2 < L.prod * t ^ 2 := by
          have hmul : 3 * q ^ 2 < 3 * (L.prod * t ^ 2) := by
            calc 3 * q ^ 2 < L.prod * (2 * curr) := by
                  rw [show L.prod * (2 * curr) = 2 * L.prod * curr by ring]; exact h_tel
              _ < L.prod * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2curr_t2 hL_pos
              _ = 3 * (L.prod * t ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        by_cases ht2_h : t ^ 2 ∣ P.s * P.v ^ 2
        · exfalso
          have hcop_Lt : Nat.Coprime L.prod (t ^ 2) := by
            refine (Nat.coprime_list_prod_left_iff.mpr fun x hx ↦ ?_).pow_right 2
            exact (Nat.coprime_primes (hL_prime x hx) ht_prime).mpr (fun heq ↦ ht_mem_L (heq ▸ hx))
          have hLt2_h : L.prod * t ^ 2 ∣ P.s * P.v ^ 2 := hcop_Lt.mul_dvd_of_dvd_of_dvd hL_dvd_h ht2_h
          have hle : 2 * (L.prod * t ^ 2) ≤ q ^ 2 + q + 2 := by have := Nat.le_of_dvd hh_pos hLt2_h; omega
          have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
          omega
        · by_cases ht_h : t ∣ P.s * P.v ^ 2
          · have hnew_nd : (t :: L).Nodup := List.nodup_cons.mpr ⟨ht_mem_L, hL_nd⟩
            have hnew_mem : ∀ x ∈ t :: L, x ∈ P.m.primeFactors := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL; exacts [ht_mem, hL_mem x hxL]
            have hnew_exp : ∀ x ∈ t :: L, P.m.factorization x = 1 := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL; exacts [he1_t, hL_exp x hxL]
            have hnew_neq : ∀ x ∈ t :: L, x ≠ q := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL; exacts [ht_eq_q, hL_neq x hxL]
            have hnew_h : ∀ x ∈ t :: L, x ∣ P.s * P.v ^ 2 := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL; exacts [ht_h, hL_h x hxL]
            have hnew_nh2 : ∀ x ∈ t :: L, ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL; exacts [ht2_h, hL_nh2 x hxL]
            have hnew_chain : ChainPred_v4 q (t :: L) := by
              have hcurr_dvd_t : curr ∣ σ 1 (t ^ 2) := by simpa only [he1_t, mul_one] using hcurr_dvd_σt
              exact ⟨hcurr_dvd_t, hL_chain⟩
            exact c1_chain_descent_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq h2p_lt hq_mod1
              hq_ndvd_h hq5 t L hnew_nd hnew_mem hnew_exp hnew_neq hnew_h hnew_nh2 hnew_chain
          · have hcop_Lt : Nat.Coprime (q * L.prod) t := by
              refine Nat.Coprime.mul_left ((Nat.coprime_primes hq_prime ht_prime).mpr (Ne.symm ht_eq_q)) ?_
              exact Nat.coprime_list_prod_left_iff.mpr fun x hx ↦
                (Nat.coprime_primes (hL_prime x hx) ht_prime).mpr (fun heq ↦ ht_mem_L (heq ▸ hx))
            have hqLt_dvd : q * L.prod * t ∣ P.m :=
              hcop_Lt.mul_dvd_of_dvd_of_dvd hqL_dvd (Nat.dvd_of_mem_primeFactors ht_mem)
            set c₁ : ℕ := P.m / (q * L.prod * t)
            have hm_fac1 : P.m = q * L.prod * t * c₁ := (Nat.mul_div_cancel' hqLt_dvd).symm
            have hc₁_pos : 0 < c₁ := by
              rcases Nat.eq_zero_or_pos c₁ with h0 | hp
              · rw [h0, mul_zero] at hm_fac1; omega
              · exact hp
            have hh_not : P.s * P.v ^ 2 ∣ L.prod * c₁ ^ 2 := by
              have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (L.prod ^ 2 * c₁ ^ 2)) := by
                have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (L.prod ^ 2 * c₁ ^ 2)) := by rw [hm_fac1]; ring
                rw [← this, hm2_eq]; exact dvd_mul_right _ _
              have hnoq :=
                ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
              have hnot :=
                ((ht_prime.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
              exact dvd_list_prod_mul_of_sq_dvd_v4 L hL_nd (fun x hx ↦ ⟨hL_prime x hx, hL_nh2 x hx⟩) hnot
            have hh_le : P.s * P.v ^ 2 ≤ L.prod * c₁ ^ 2 :=
              Nat.le_of_dvd (Nat.mul_pos hL_pos (pow_pos hc₁_pos 2)) hh_not
            have hlin1 : q ^ 2 * L.prod * t ^ 2 * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * L.prod * t ^ 2 :=
                Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hL_pos) (pow_pos ht_prime.pos 2)
              calc q ^ 2 * L.prod * t ^ 2 * P.p < q ^ 2 * L.prod * t ^ 2 * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * L.prod * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * L.prod * t ^ 2 * (L.prod * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * L.prod * t * c₁) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac1]
            have hq4p : q ^ 4 * P.p < 2 * P.m ^ 2 := by
              calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
                _ < (q ^ 2 * P.p) * (L.prod * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq2_Lt2 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
                _ = q ^ 2 * L.prod * t ^ 2 * P.p := by ring
                _ < 2 * P.m ^ 2 := hlin1
            have h2p3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 := by
              have hmul : 2 * (2 * P.p ^ 3) < 2 * (9 * P.m ^ 2) := by
                calc 2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
                  _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
                  _ = 9 * (q ^ 4 * P.p) := by ring
                  _ < 9 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
                  _ = 2 * (9 * P.m ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have h2p4 : 2 * P.p ^ 4 < 9 * n := by
              calc 2 * P.p ^ 4 = (2 * P.p ^ 3) * P.p := by ring
                _ < (9 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p3 P.hp_prime.pos
                _ = 9 * (P.p * P.m ^ 2) := by ring
                _ = 9 * n := by rw [← hn1]
            exact ⟨Or.inr ((c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).1 2 9 (by decide) (by decide) h2p4),
              c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 16566357 hperf.2 h225 (by norm_num) h2p4⟩
termination_by P.m.primeFactors.card - (prev.length + 1)
decreasing_by
  have hsub : (t :: curr :: prev).toFinset ⊆ P.m.primeFactors := fun x hx ↦
    hnew_mem x (List.mem_toFinset.mp hx)
  have hcard : (t :: curr :: prev).length ≤ P.m.primeFactors.card := by
    calc (t :: curr :: prev).length = (t :: curr :: prev).toFinset.card :=
          (List.toFinset_card_of_nodup hnew_nd).symm
      _ ≤ P.m.primeFactors.card := Finset.card_le_card hsub
  simp only [List.length_cons] at hcard ⊢
  omega

/-- **[Block 3 — Thm 10 (Complete Case C1: dichotomy `rad^50 < n^31 ∨ 327*K^4*rad^8 < n^5` AND `16566357*rad^8 < n^5`, ZERO `10^17`)]** -/
theorem odd_perfect_case_C1_dichotomy_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_dvd : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    16566357 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_v4 P hα1
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_v4 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  have h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := by
    rw [he1, mul_one]
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_v4 hq_prime]; exact hp_le_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_prime hq_odd 2)
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := h
      _ = 9 * q ^ 4 := by ring
  have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
    rwa [hf1, mul_one, sigma_one_prime_sq_v4 hr_prime] at hq2_dvd
  have hq_ne3 : q ≠ 3 := fun hq3 ↦
    not_nine_dvd_quad_v4 r (by simpa only [hq3, show 3 ^ 2 = 9 by decide] using hq2_quad)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hq_m3 : q % 3 = 1 := by
    have hne0 : q % 3 ≠ 0 := by
      intro h0; exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_prime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : q % 3 ≠ 2 := fun h2 ↦
      not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_prime h2 r (dvd_trans (dvd_pow_self q (by decide)) hq2_quad)
    omega
  have hq_mod1 := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_prime hq_m3 hp_dvd_quad).2
  have h3q2_lt : 3 * q ^ 2 < 2 * r ^ 2 :=
    (three_mul_sq_le_quad_of_sq_dvd_v4 hr_odd hr3 hq2_quad).2
  by_cases hr2_h : r ^ 2 ∣ P.s * P.v ^ 2
  · exfalso
    have hle : 2 * r ^ 2 ≤ q ^ 2 + q + 2 := by have := Nat.le_of_dvd hh_pos hr2_h; omega
    have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    omega
  · by_cases hr_h : r ∣ P.s * P.v ^ 2
    · exact c1_chain_descent_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq h2p_lt hq_mod1 hq_ndvd_h hq5
        r [] (List.nodup_singleton r)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_mem)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hf1)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_neq)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_h)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr2_h)
        (by simpa only [ChainPred_v4, hf1, mul_one] using hq2_dvd)
    · have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
      have hqr_dvd : q * r ∣ P.m := hcop_qr.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
      set c₀ : ℕ := P.m / (q * r)
      have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd).symm
      have hc₀_pos : 0 < c₀ := by
        rcases Nat.eq_zero_or_pos c₀ with h0 | hp
        · rw [h0, mul_zero] at hm_fac; omega
        · exact hp
      have hh_dvd_c : P.s * P.v ^ 2 ∣ c₀ ^ 2 := by
        have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        have hnoq := ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
        exact ((hr_prime.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
      have hh_le : P.s * P.v ^ 2 ≤ c₀ ^ 2 := Nat.le_of_dvd (pow_pos hc₀_pos 2) hh_dvd_c
      have hlin : q ^ 2 * r ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr_prime.pos 2)
        calc q ^ 2 * r ^ 2 * P.p < q ^ 2 * r ^ 2 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r ^ 2 * c₀ ^ 2 := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have h3q4p : 3 * q ^ 4 * P.p < 4 * P.m ^ 2 := by
        calc 3 * q ^ 4 * P.p = (q ^ 2 * P.p) * (3 * q ^ 2) := by ring
          _ < (q ^ 2 * P.p) * (2 * r ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h3q2_lt (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 2 * (q ^ 2 * r ^ 2 * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 4 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 3 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (3 * P.m ^ 2) := by
          calc 4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 3 * (3 * q ^ 4 * P.p) := by ring
            _ < 3 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3q4p (by decide)
            _ = 4 * (3 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 3 * n := by
        calc 1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (3 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 3 * (P.p * P.m ^ 2) := by ring
          _ = 3 * n := by rw [← hn1]
      exact ⟨Or.inr ((c1_c2_leaf_k4_and_small_p_bridge hodd hperf P hα1).1 1 3 (by decide) (by decide) hp4),
        c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_v4 16566357 hperf.2 h225 (by norm_num) hp4⟩

/-- **[Block 3 — Thm 11 (Master Dichotomy `327 * K^4`, ZERO `10^17`)]**:
For every odd perfect number `n` equipped with `P : OddPerfectParams n`,
`(radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_master_dichotomy_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5 := by
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_v4 P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, _, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · exact Or.inl (odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P
        (Or.inr ⟨hα1, q, hq_mem, hp_dvd_σq, Or.inl he2⟩))
    · have he1 : P.m.factorization q = 1 := by omega
      by_cases hqh : q ∣ P.s * P.v ^ 2
      · exact False.elim (q_dvd_h_contra_v4 hodd P hα1 hq_mem he1 hp_dvd_σq hqh)
      · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 :=
          pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
        have hq2_dvd_d : q ^ 2 ∣ P.index :=
          ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
        have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
        have hσm_split :
            σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
              ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase P.m.primeFactors
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
        have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) :=
          ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left
            (hσm_split ▸ hq2_dvd_σm)
        rcases prime_sq_dvd_finset_prod_v4 (P.m.primeFactors.erase q)
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_rest with
          ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
        · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
          have hf_ge1 : 1 ≤ P.m.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
          by_cases hf2 : 2 ≤ P.m.factorization r
          · exact Or.inl (odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P
              (Or.inr ⟨hα1, q, hq_mem, hp_dvd_σq, Or.inr ⟨he1, r, hr_mem, hr_neq, hf2,
                dvd_trans (dvd_pow_self q (by decide)) hq2_r⟩⟩))
          · exact (odd_perfect_case_C1_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
              hr_mem hr_neq (by omega) hq2_r).1
        · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
          have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
          have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
          have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
          have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
          have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
          have hf₁_ge1 : 1 ≤ P.m.factorization r₁ :=
            (hr₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₁_mem)
          have hf₂_ge1 : 1 ≤ P.m.factorization r₂ :=
            (hr₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₂_mem)
          by_cases hf₁2 : 2 ≤ P.m.factorization r₁
          · exact Or.inl (odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P
              (Or.inr ⟨hα1, q, hq_mem, hp_dvd_σq, Or.inr ⟨he1, r₁, hr₁_mem, hr₁_neq, hf₁2, hq_r₁⟩⟩))
          · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
            · exact Or.inl (odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P
                (Or.inr ⟨hα1, q, hq_mem, hp_dvd_σq, Or.inr ⟨he1, r₂, hr₂_mem, hr₂_neq, hf₂2, hq_r₂⟩⟩))
            · have hf₁1 : P.m.factorization r₁ = 1 := by omega
              have hf₂1 : P.m.factorization r₂ = 1 := by omega
              have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by rwa [hf₁1, mul_one, sigma_one_prime_sq_v4 hr₁_prime] at hq_r₁
              have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by rwa [hf₂1, mul_one, sigma_one_prime_sq_v4 hr₂_prime] at hq_r₂
              rcases lt_or_gt_of_ne hne12 with hlt | hgt
              · exact (odd_perfect_case_C2_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
                  hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2).1
              · exact (odd_perfect_case_C2_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
                  hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1).1
  · exact Or.inl (odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5))

/-- **[Block 3 — Thm 12 (Single Lever `327` + parametric form `n^B ≤ K^A`, ZERO `10^17`)]** -/
theorem odd_perfect_radical_single_lever_v4
    {n : ℕ} (P : OddPerfectParams n)
    (hdich : (radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) :
    (n ≤ (P.m / radical P.m) ^ 100 → (radical n) ^ 50 < n ^ 31) ∧
    (∀ A B : ℕ, 1 ≤ A → 4 * B < 5 * A → n ^ B ≤ (P.m / radical P.m) ^ A →
      (radical n) ^ 50 < n ^ 31 ∨ 327 ^ A * (radical n) ^ (8 * A) < n ^ (5 * A - 4 * B)) := by
  refine ⟨fun hK ↦ ?_, fun A B hA hAB hKB ↦ ?_⟩
  · rcases hdich with h50 | hK4
    · exact h50
    · have h25 := Nat.pow_lt_pow_left hK4 (by decide : 25 ≠ 0)
      have h4 : n * ((radical n) ^ 50) ^ 4 < n * (n ^ 31) ^ 4 := by
        calc n * ((radical n) ^ 50) ^ 4 ≤ (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ hK
          _ ≤ 327 ^ 25 * (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
          _ = (327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ 25 := by ring
          _ < (n ^ 5) ^ 25 := h25
          _ = n * (n ^ 31) ^ 4 := by ring
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h4)
  · rcases hdich with h50 | hK4
    · exact Or.inl h50
    · right
      have hA_ne : A ≠ 0 := by omega
      have hpow := Nat.pow_lt_pow_left hK4 hA_ne
      have h4B : n ^ (4 * B) ≤ ((P.m / radical P.m) ^ A) ^ 4 := by
        rw [pow_mul']; exact Nat.pow_le_pow_left hKB 4
      have hsplit : 4 * B + (5 * A - 4 * B) = 5 * A := by omega
      have hmul : n ^ (4 * B) * (327 ^ A * (radical n) ^ (8 * A)) < n ^ (4 * B) * n ^ (5 * A - 4 * B) := by
        calc n ^ (4 * B) * (327 ^ A * (radical n) ^ (8 * A))
            ≤ ((P.m / radical P.m) ^ A) ^ 4 * (327 ^ A * (radical n) ^ (8 * A)) := Nat.mul_le_mul_right _ h4B
          _ = (327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ A := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < (n ^ 5) ^ A := hpow
          _ = n ^ (5 * A) := by rw [← pow_mul]
          _ = n ^ (4 * B + (5 * A - 4 * B)) := by rw [hsplit]
          _ = n ^ (4 * B) * n ^ (5 * A - 4 * B) := pow_add n _ _
      exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Block 4a — Pocklington `< 2^20`, 3-adic breakthrough & `H2a` at `2621440` / `2^21` -/

private theorem n_ge_10_pow_17_v4 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) : 10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

private lemma coprime_list_prod_v4 {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r List.mem_cons_self).mul_right (coprime_list_prod_v4 fun x hx ↦ h x (List.mem_cons_of_mem r hx))

private lemma dvd_prod_of_nodup_primes_v4 {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q List.mem_cons_self
    have hq_dvd : q ∣ d := hdvd q List.mem_cons_self
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_v4 hnd.2 (fun r hr ↦ hpr r (List.mem_cons_of_mem q hr))
        (fun r hr ↦ hdvd r (List.mem_cons_of_mem q hr))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_v4 fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (List.mem_cons_of_mem q hr))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_v4 {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 20)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 20 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 20 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hN_ne1 : N ≠ 1 := by omega
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 20 a (N - 1) N hN_lt]; exact ha_pow
  have hF_dvd_p_sub_one : ∀ p : ℕ, p.Prime → p ∣ N → L.prod ∣ p - 1 := by
    intro p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp_mod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = 1 % p := congrArg (· % p) hpow_full
      rw [Nat.mod_mod_of_dvd _ hpN, Nat.mod_eq_of_lt hp.one_lt] at h1; exact h1
    have ha_ne0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : ((a : ZMod p) ^ (N - 1)) = 0 := by rw [h0, zero_pow (by omega : N - 1 ≠ 0)]
      have hpow1 : ((a : ZMod p) ^ (N - 1)) = 1 := by rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
      exact zero_ne_one (hpow0.symm.trans hpow1)
    set u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
    have hu_pow : u ^ (N - 1) = 1 := by
      ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
    have hord_dvd_N1 : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_p1 : orderOf u ∣ p - 1 := by
      have h1 := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    refine dvd_trans (dvd_prod_of_nodup_primes_v4 hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
    have hq_pr : q.Prime := hL_pr q hq
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hq) hF_dvd
    have hq_lt : (N - 1) / q < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    have hv_eq : powModFuelK6 20 a ((N - 1) / q) N = a ^ ((N - 1) / q) % N :=
      powModFuelK6_eq 20 a ((N - 1) / q) N hq_lt
    obtain ⟨hv_pos, hv_gcd⟩ := ha_wit q hq
    set v : ℕ := powModFuelK6 20 a ((N - 1) / q) N
    have hu_q_ne1 : u ^ ((N - 1) / q) ≠ 1 := by
      intro h1
      have hval : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := by
        have h := congrArg Units.val h1
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using h
      have hmod_p : a ^ ((N - 1) / q) % p = 1 := by
        have hcast : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa only [Nat.cast_pow, Nat.cast_one] using hval
        rw [ZMod.natCast_eq_natCast_iff'] at hcast; rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
      have hv_mod_p : v % p = 1 := by
        have : v % p = (a ^ ((N - 1) / q) % N) % p := congrArg (· % p) hv_eq
        rwa [Nat.mod_mod_of_dvd _ hpN, hmod_p] at this
      have hp_dvd_v1 : p ∣ v - 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : ((v - 1) + 1) % p = 1 := by rwa [Nat.sub_add_cancel hv_pos]
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at h1
        by_contra hne
        have hlt : (v - 1) % p < p := Nat.mod_lt _ hp.pos
        by_cases htop : (v - 1) % p + 1 = p
        · rw [htop, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega : (v - 1) % p + 1 < p)] at h1; omega
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hv_gcd] at hp_dvd_gcd; exact hp.not_dvd_one hp_dvd_gcd
    have hndvd : ¬ (orderOf u ∣ (N - 1) / q) := fun hd ↦ hu_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm
    exact hndvd (hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq_dvd_N1).symm ▸ hord_dvd_N1))
  have hmin_pr : N.minFac.Prime := Nat.minFac_prime hN_ne1
  have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hF_le : L.prod < N.minFac := by
    have hF_pos : 0 < L.prod := List.prod_pos fun q hq ↦ (hL_pr q hq).pos
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmin_pr.one_lt) (hF_dvd_p_sub_one N.minFac hmin_pr hmin_dvd)
    omega
  refine Nat.prime_def_lt'.mpr ⟨hN2, fun k hk2 hkN hk_dvd ↦ ?_⟩
  rcases hk_dvd with ⟨m, hm⟩
  have hk_ge : N.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> omega
  have hm_ge : N.minFac ≤ m := Nat.minFac_le_of_dvd hm_ge2 ⟨k, by rw [hm, mul_comm]⟩
  have h1 : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' hF_le hF_le
  have h2 : N.minFac * N.minFac ≤ k * m := Nat.mul_le_mul hk_ge hm_ge
  omega

private lemma prime_8191_v4 : Nat.Prime 8191 :=
  prime_of_pocklington_sqfree_v4 (a := 3) (L := [13, 7])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨90, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_13267_v4 : Nat.Prime 13267 :=
  prime_of_pocklington_sqfree_v4 (a := 2) (L := [67, 11])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨18, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_131071_v4 : Nat.Prime 131071 :=
  prime_of_pocklington_sqfree_v4 (a := 3) (L := [257, 17])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨30, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_187123_v4 : Nat.Prime 187123 :=
  prime_of_pocklington_sqfree_v4 (a := 2) (L := [2399])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨78, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)

private lemma prime_246247_v4 : Nat.Prime 246247 :=
  prime_of_pocklington_sqfree_v4 (a := 2) (L := [41, 13])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨462, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_264031_v4 : Nat.Prime 264031 :=
  prime_of_pocklington_sqfree_v4 (a := 2) (L := [677])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨390, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)

private theorem rad_2621440_of_p_le_97_v4 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp97 : P.p ≤ 97) :
    2621440 * (radical n) ^ 8 < n ^ 5 := by
  have h225 := radical_sq_le_225_v4 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_v4 hodd hperf
  have hp4 : P.p ^ 4 ≤ 97 ^ 4 := Nat.pow_le_pow_left hp97 4
  have hc : 2621440 * 97 ^ 4 < 225 ^ 4 * 10 ^ 17 := by norm_num
  have h4 := Nat.pow_le_pow_left h225 4
  have _ := hα1
  refine Nat.lt_of_mul_lt_mul_left (a := 225 ^ 4) ?_
  calc 225 ^ 4 * (2621440 * (radical n) ^ 8) = 2621440 * (225 * (radical n) ^ 2) ^ 4 := by ring
    _ ≤ 2621440 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
    _ = (2621440 * P.p ^ 4) * n ^ 4 := by ring
    _ ≤ (2621440 * 97 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
    _ < (225 ^ 4 * 10 ^ 17) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
    _ ≤ (225 ^ 4 * n) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
    _ = 225 ^ 4 * n ^ 5 := by ring

private theorem mem_m_primeFactors_of_dvd_sigma_v4 {n u : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hu_p : u.Prime) (hu_ne_p : u ≠ P.p) (hdvd : u ∣ σ 1 (P.m ^ 2)) :
    u ∈ P.m.primeFactors := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := (alpha_one_basic_eqs_v4 P hα1).2.2.2
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs_v4 P hα1).2.2.1
  rw [hσm] at hdvd
  rcases hu_p.dvd_mul.mp hdvd with h1 | h2
  · exact absurd ((P.hp_prime.eq_one_or_self_of_dvd u h1).resolve_left hu_p.ne_one) hu_ne_p
  · have hu_m2 : u ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h2 _
    exact Nat.mem_primeFactors.mpr ⟨hu_p, hu_p.dvd_of_dvd_pow hu_m2, hm_pos.ne'⟩

private theorem three_dvd_sigma_sq_of_mod_three_eq_one_v4 {u : ℕ} (hu : u.Prime) (hu1 : u % 3 = 1) :
    3 ∣ σ 1 (u ^ 2) := by
  rw [sigma_one_prime_sq_v4 hu]
  have hu_eq : u = 3 * (u / 3) + 1 := by omega
  exact ⟨3 * (u / 3) ^ 2 + 3 * (u / 3) + 1, by nlinarith⟩

private theorem not_27_dvd_sigma_of_v3_eq_one_v4 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv3 : P.m.factorization 3 = 1) : ¬ (27 ∣ σ 1 (P.m ^ 2)) := by
  intro h27
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := (alpha_one_basic_eqs_v4 P hα1).2.2.2
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs_v4 P hα1).2.2.1
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hcop : Nat.Coprime 27 P.p := by
    have h3 : Nat.Coprime 3 P.p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
    exact h3.pow_left 3
  rw [hσm] at h27
  have h27_ind : 27 ∣ P.index := hcop.dvd_of_dvd_mul_left h27
  have h27_m2 : 3 ^ 3 ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h27_ind _
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 3 ≠ 0) (pow_ne_zero 2 hm_pos.ne')).mpr h27_m2 3
  rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_three.factorization_self, hv3] at hle
  omega

private theorem contra_of_three_mod_three_eq_one_v4 {n u v w : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hv3 : P.m.factorization 3 = 1)
    (hu : u ∈ P.m.primeFactors) (hv : v ∈ P.m.primeFactors) (hw : w ∈ P.m.primeFactors)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfu : P.m.factorization u = 1) (hfv : P.m.factorization v = 1) (hfw : P.m.factorization w = 1)
    (hu1 : u % 3 = 1) (hv1 : v % 3 = 1) (hw1 : w % 3 = 1) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_v4 P hα1 hv3
  have hsub : ({u, v, w} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod_dvd : ∏ t ∈ ({u, v, w} : Finset ℕ), σ 1 (t ^ (2 * P.m.factorization t)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_prod_v4 P]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hu_not : u ∉ ({v, w} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, huw⟩
  have hv_not : v ∉ ({w} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hvw
  rw [Finset.prod_insert hu_not, Finset.prod_insert hv_not, Finset.prod_singleton,
    hfu, hfv, hfw, mul_one] at hprod_dvd
  have h3u : 3 ∣ σ 1 (u ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_v4 (Nat.prime_of_mem_primeFactors hu) hu1
  have h3v : 3 ∣ σ 1 (v ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_v4 (Nat.prime_of_mem_primeFactors hv) hv1
  have h3w : 3 ∣ σ 1 (w ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_v4 (Nat.prime_of_mem_primeFactors hw) hw1
  have h27 : 27 ∣ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * σ 1 (w ^ 2)) := by
    simpa only [show (27 : ℕ) = 3 * (3 * 3) by decide] using mul_dvd_mul h3u (mul_dvd_mul h3v h3w)
  exact hnot27 (dvd_trans h27 hprod_dvd)

/-- **[Block 4 — Thm 13 (3-adic breakthrough: generalized Brauer bound for all `f ≥ 2` and `q ≡ 1 [3]`)]** -/
theorem three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one
    {n q r : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1) (hq_mod3 : q % 3 = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hr_mem : r ∈ P.m.primeFactors)
    (hp_gt97 : 97 < P.p) (hr_ne3 : r ≠ 3) (hr_ne13 : r ≠ 13) (hr_ne61 : r ≠ 61) :
    3 * r ^ (P.m.factorization r - 1) * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) :=
    sigma_m_prod_v4 P
  by_cases hex : ∃ t ∈ P.m.primeFactors, t ≠ r ∧ 2 ≤ P.m.factorization t
  · rcases hex with ⟨t, ht_mem, ht_ne, _ht_e2⟩
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
    have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
    have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
      le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
    have hrt := mul_pow_pred_mul_radical_le_v4 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
    calc 3 * r ^ (P.m.factorization r - 1) * radical n
        = P.p * (r ^ (P.m.factorization r - 1) * 3 * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * (r ^ (P.m.factorization r - 1) * t ^ (P.m.factorization t - 1) * radical P.m) :=
          Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_le))
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
  · exfalso
    have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
      intro t ht_mem ht_ne
      have ht_pos : 1 ≤ P.m.factorization t :=
        ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors ht_mem)
      by_contra hne1
      exact hex ⟨t, ht_mem, ht_ne, by omega⟩
    have h3_dvd_σq : 3 ∣ σ 1 (q ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_v4 hq_p hq_mod3
    have hσq_dvd : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
      simpa only [he1, mul_one] using h
    have h3_mem : 3 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_v4 P hα1 Nat.prime_three (by omega) (dvd_trans h3_dvd_σq hσq_dvd)
    have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (Ne.symm hr_ne3)
    have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
      have h13_eq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
        rw [hv3, mul_one, sigma_one_prime_sq_v4 Nat.prime_three]; norm_num
      rwa [h13_eq] at h
    have h13_p : Nat.Prime 13 := by norm_num
    have h13_mem : 13 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h13_p (by omega) h13_dvd
    have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (Ne.symm hr_ne13)
    have h61_dvd : 61 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h13_mem
      have h183 : σ 1 (13 ^ (2 * P.m.factorization 13)) = 3 * 61 := by
        rw [hv13, mul_one, sigma_one_prime_sq_v4 h13_p]; norm_num
      rw [h183] at h
      exact dvd_trans (dvd_mul_left 61 3) h
    have h61_p : Nat.Prime 61 := by norm_num
    have h61_mem : 61 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h61_p (by omega) h61_dvd
    have hv61 : P.m.factorization 61 = 1 := hall1 61 h61_mem (Ne.symm hr_ne61)
    have hq_ne13 : q ≠ 13 := by
      intro h13; subst h13
      rw [sigma_one_prime_sq_v4 h13_p] at hp_dvd_σq
      have h361 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
      rw [h361] at hp_dvd_σq
      rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
      · have := Nat.le_of_dvd (by decide) h1; omega
      · have := Nat.le_of_dvd (by decide) h2; omega
    have hq_ne61 : q ≠ 61 := by
      intro h61; subst h61
      rw [sigma_one_prime_sq_v4 h61_p] at hp_dvd_σq
      have h3783 : 61 ^ 2 + 61 + 1 = 3 * 13 * 97 := by norm_num
      rw [h3783] at hp_dvd_σq
      rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h12 | h3
      · rcases P.hp_prime.dvd_mul.mp h12 with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    exact contra_of_three_mod_three_eq_one_v4 P hα1 hv3 hq_mem h13_mem h61_mem hq_ne13 hq_ne61
      (by norm_num) he1 hv13 hv61 hq_mod3 (by norm_num) (by norm_num)

/-- **[Block 4 — Thm 14 (`H2a` `e = 1, f = 2` raised to `2621440` & `2^21`)]** -/
theorem odd_perfect_branch_H2a_pow_eight_tight_v4
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2)
    (hq_dvd_σr : q ∣ σ 1 (r ^ 4))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have h3r_rad : 3 * r * radical n ≤ P.p * P.m := brauer_three_mul_r_rad_le_v4 hodd hperf P hr_mem hf2
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    by_cases hp97 : P.p ≤ 97
    · exact rad_2621440_of_p_le_97_v4 hodd hperf P hα1 hp97
    · push Not at hp97
      have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
        rw [he1, mul_one, sigma_one_prime_sq_v4 hq_p] at hp_dvd_σq; exact hp_dvd_σq
      have hq_ne3 : q ≠ 3 := by
        intro h3; subst h3
        have : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
      have hq_ne13 : q ≠ 13 := by
        intro h13; subst h13
        have h183 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
        rw [h183] at hp_dvd_quad
        rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      have hq_ne11 : q ≠ 11 := by
        intro h11; subst h11
        have h133 : 11 ^ 2 + 11 + 1 = 7 * 19 := by norm_num
        rw [h133] at hp_dvd_quad
        rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
      have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
        euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
      have hr_ne3 : r ≠ 3 := by
        intro h3; subst h3
        have h121 : σ 1 (3 ^ 4) = 11 ^ 2 := by rw [sigma_one_prime_four_v4 Nat.prime_three]; norm_num
        rw [h121] at hq_dvd_σr
        exact hq_ne11 ((Nat.Prime.eq_one_or_self_of_dvd (by norm_num : Nat.Prime 11) q (hq_p.dvd_of_dvd_pow hq_dvd_σr)).resolve_left hq_p.ne_one)
      have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
        (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
      have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_v4 hodd hperf
      have hq_mod3_ne0 : q % 3 ≠ 0 := by
        intro h0
        exact hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
      rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq1 | hq2
      · have hr_ne5 : r ≠ 5 := by
          intro h5; subst h5
          have h5p : Nat.Prime 5 := by norm_num
          have h781 : σ 1 (5 ^ 4) = 11 * 71 := by rw [sigma_one_prime_four_v4 h5p]; norm_num
          rw [h781] at hq_dvd_σr
          rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
          · have : q = 11 := ((by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
          · have : q = 71 := ((by norm_num : Nat.Prime 71).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
        have hr7 : 7 ≤ r := by have := Nat.odd_iff.mp hr_odd; omega
        have h6q : 6 * q < 7 * r ^ 4 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq_dvd_σr))
            (linear_sigma_prime_pow_lt_v4 hr_p hr7 (by decide) 4)
        have h361 : 361 * P.p ≤ 127 * q ^ 2 := by
          rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | ⟨_, h⟩
          · exact absurd h13 hq_ne13
          · exact h
        have hp_r8 : 36 * 361 * P.p < 49 * 127 * r ^ 8 := by
          have hsq : 36 * q ^ 2 < 49 * r ^ 8 := by
            calc 36 * q ^ 2 = (6 * q) ^ 2 := by ring
              _ < (7 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h6q (by decide)
              _ = 49 * r ^ 8 := by ring
          calc 36 * 361 * P.p = 36 * (361 * P.p) := by ring
            _ ≤ 36 * (127 * q ^ 2) := Nat.mul_le_mul_left 36 h361
            _ = 127 * (36 * q ^ 2) := by ring
            _ < 127 * (49 * r ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
            _ = 49 * 127 * r ^ 8 := by ring
        have hrad8 : 36 * 361 * 3 ^ 8 * (radical n) ^ 8 < 49 * 127 * P.p ^ 3 * n ^ 4 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
          calc P.p * (36 * 361 * 3 ^ 8 * (radical n) ^ 8) = (36 * 361 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (49 * 127 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right hp_r8 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 8))
            _ = 49 * 127 * (3 * r * radical n) ^ 8 := by ring
            _ ≤ 49 * 127 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3r_rad 8)
            _ = P.p * (49 * 127 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p * (49 * 127 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
        have hmul : 36 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8 < 49 * 127 * 7082 * n ^ 5 := by
          calc 36 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8
              = 1402843 * (36 * 361 * 3 ^ 8 * (radical n) ^ 8) := by ring
            _ < 1402843 * (49 * 127 * P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hrad8 (by positivity)
            _ = 49 * 127 * (1402843 * P.p ^ 3) * n ^ 4 := by ring
            _ < 49 * 127 * (7082 * n) * n ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 4)
            _ = 49 * 127 * 7082 * n ^ 5 := by ring
        have hc : 2621440 * (49 * 127 * 7082) ≤ 36 * 361 * 3 ^ 8 * 1402843 := by norm_num
        refine Nat.lt_of_mul_lt_mul_left (a := 49 * 127 * 7082) ?_
        calc 49 * 127 * 7082 * (2621440 * (radical n) ^ 8)
            = (2621440 * (49 * 127 * 7082)) * (radical n) ^ 8 := by ring
          _ ≤ (36 * 361 * 3 ^ 8 * 1402843) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
          _ < 49 * 127 * 7082 * n ^ 5 := hmul
      · by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ 4)
        · have h2q2 : 2 * q ^ 2 < 3 * r ^ 4 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq2_r))
              (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_p hr_odd 4)
          have h2p : 2 * P.p < 3 * q ^ 2 := by
            have h1 := two_mul_sigma_prime_pow_lt_three_mul_v4 hq_p hq_odd 2
            have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd (sigma_prime_pow_pos_v4 hq_p) (by simpa only [he1, mul_one] using hp_dvd_σq)
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) h1
          have h4p : 4 * P.p < 9 * r ^ 4 := by
            calc 4 * P.p = 2 * (2 * P.p) := by ring
              _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
              _ = 3 * (2 * q ^ 2) := by ring
              _ < 3 * (3 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
              _ = 9 * r ^ 4 := by ring
          have h36 : 36 * (radical n) ^ 4 < P.p * n ^ 2 := by
            refine Nat.lt_of_mul_lt_mul_left (a := 9 * P.p) ?_
            calc 9 * P.p * (36 * (radical n) ^ 4) = (4 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
              _ < (9 * r ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                  Nat.mul_lt_mul_of_pos_right h4p (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
              _ = 9 * (3 * r * radical n) ^ 4 := by ring
              _ ≤ 9 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3r_rad 4)
              _ = 9 * P.p * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = 9 * P.p * (P.p * n ^ 2) := by rw [← hn1]
          have h12 : 36 ^ 3 * 1402843 * (radical n) ^ 12 < 7082 * n ^ 7 := by
            have h3 := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
            calc 36 ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (36 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < (7082 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 6)
              _ = 7082 * n ^ 7 := by ring
          have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
          have hc : 2621440 ^ 3 * 7082 ^ 2 ≤ (36 ^ 3 * 1402843) ^ 2 * 10 ^ 17 := by norm_num
          have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
            refine Nat.lt_of_mul_lt_mul_left (a := 7082 ^ 2) ?_
            calc 7082 ^ 2 * (2621440 * (radical n) ^ 8) ^ 3
                = (2621440 ^ 3 * 7082 ^ 2) * (radical n) ^ 24 := by ring
              _ ≤ ((36 ^ 3 * 1402843) ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
              _ ≤ ((36 ^ 3 * 1402843) ^ 2 * n) * (radical n) ^ 24 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
              _ = n * (36 ^ 3 * 1402843 * (radical n) ^ 12) ^ 2 := by ring
              _ < n * (7082 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
              _ = 7082 ^ 2 * (n ^ 5) ^ 3 := by ring
          exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
        · have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
            have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ 4) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase _ _ hr_mem, hf2]
            rw [hsplit] at hq_sq_dvd
            rcases hq_dvd_σr with ⟨u, hu⟩
            have hq_ndvd_u : ¬ (q ∣ u) := by
              intro hqu; apply hq2_r; rw [hu]
              rcases hqu with ⟨v, hv⟩; exact ⟨v, by rw [hv]; ring⟩
            have hq_cop : Nat.Coprime q u := hq_p.coprime_iff_not_dvd.mpr hq_ndvd_u
            rw [hu, sq, mul_assoc] at hq_sq_dvd
            exact hq_cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
          rcases prime_dvd_finset_prod_v4 _ _ hq_p hq_dvd_rest with ⟨t, ht_er, hq_dvd_σt⟩
          have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
          have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
          have ht_e_pos : 1 ≤ P.m.factorization t :=
            (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          have ht_e2 : 2 ≤ P.m.factorization t := by
            by_contra hlt
            have h1 : P.m.factorization t = 1 := by omega
            rw [h1, mul_one, sigma_one_prime_sq_v4 ht_p] at hq_dvd_σt
            exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p hq2 t hq_dvd_σt
          have h5_le : 5 ≤ t ^ (P.m.factorization t - 1) := by
            by_cases ht3 : t = 3
            · subst ht3
              have hne2 : P.m.factorization 3 ≠ 2 := by
                intro h2
                have h121 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 11 ^ 2 := by
                  rw [h2, sigma_one_prime_four_v4 Nat.prime_three]; norm_num
                rw [h121] at hq_dvd_σt
                exact hq_ne11 (((by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q (hq_p.dvd_of_dvd_pow hq_dvd_σt)).resolve_left hq_p.ne_one)
              exact le_trans (by decide : 5 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            · have ht5 : 5 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              exact le_trans ht5 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
          have h5r_rad : 5 * r * radical n ≤ P.p * P.m := by
            have hrt := mul_pow_pred_mul_radical_le_v4 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
            rw [hf2, show 2 - 1 = 1 by decide, pow_one] at hrt
            calc 5 * r * radical n = P.p * (r * 5 * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * (r * t ^ (P.m.factorization t - 1) * radical P.m) :=
                  Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r h5_le))
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
          have h4q : 4 * q < 5 * r ^ 4 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq_dvd_σr))
              (linear_sigma_prime_pow_lt_v4 hr_p hr5 (by decide) 4)
          have hp_r8 : 16 * 3481 * P.p < 25 * 3541 * r ^ 8 := by
            have hsq : 16 * q ^ 2 < 25 * r ^ 8 := by
              calc 16 * q ^ 2 = (4 * q) ^ 2 := by ring
                _ < (5 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h4q (by decide)
                _ = 25 * r ^ 8 := by ring
            calc 16 * 3481 * P.p = 16 * (3481 * P.p) := by ring
              _ ≤ 16 * (3541 * q ^ 2) := Nat.mul_le_mul_left 16 h3481
              _ = 3541 * (16 * q ^ 2) := by ring
              _ < 3541 * (25 * r ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 25 * 3541 * r ^ 8 := by ring
          have hrad8 : 16 * 3481 * 5 ^ 8 * (radical n) ^ 8 < 25 * 3541 * P.p ^ 3 * n ^ 4 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
            calc P.p * (16 * 3481 * 5 ^ 8 * (radical n) ^ 8) = (16 * 3481 * P.p) * (5 ^ 8 * (radical n) ^ 8) := by ring
              _ < (25 * 3541 * r ^ 8) * (5 ^ 8 * (radical n) ^ 8) :=
                  Nat.mul_lt_mul_of_pos_right hp_r8 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 8))
              _ = 25 * 3541 * (5 * r * radical n) ^ 8 := by ring
              _ ≤ 25 * 3541 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5r_rad 8)
              _ = P.p * (25 * 3541 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
              _ = P.p * (25 * 3541 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
          have hmul : 16 * 3481 * 5 ^ 8 * 1402843 * (radical n) ^ 8 < 25 * 3541 * 7082 * n ^ 5 := by
            calc 16 * 3481 * 5 ^ 8 * 1402843 * (radical n) ^ 8
                = 1402843 * (16 * 3481 * 5 ^ 8 * (radical n) ^ 8) := by ring
              _ < 1402843 * (25 * 3541 * P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hrad8 (by positivity)
              _ = 25 * 3541 * (1402843 * P.p ^ 3) * n ^ 4 := by ring
              _ < 25 * 3541 * (7082 * n) * n ^ 4 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 4)
              _ = 25 * 3541 * 7082 * n ^ 5 := by ring
          have hc : 2621440 * (25 * 3541 * 7082) ≤ 16 * 3481 * 5 ^ 8 * 1402843 := by norm_num
          refine Nat.lt_of_mul_lt_mul_left (a := 25 * 3541 * 7082) ?_
          calc 25 * 3541 * 7082 * (2621440 * (radical n) ^ 8)
              = (2621440 * (25 * 3541 * 7082)) * (radical n) ^ 8 := by ring
            _ ≤ (16 * 3481 * 5 ^ 8 * 1402843) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
            _ < 25 * 3541 * 7082 * n ^ 5 := hmul
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

/-! ### Block 4b — `H2b` (`f = 3`, `f ≥ 4` with 3-adic breakthrough), `5 ≤ α`, `H1` & `odd_perfect_radical_pow_eight_tight_v4` -/

private theorem chain_19_127_5419_contra_v4 {n r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_ne19 : r ≠ 19) (hr_ne127 : r ≠ 127) (hr_ne5419 : r ≠ 5419)
    (hv3 : P.m.factorization 3 = 1)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1)
    (h19_dvd : 19 ∣ σ 1 (P.m ^ 2)) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_v4 P hα1 hv3
  have hσm_prod := sigma_m_prod_v4 P
  have h19p : Nat.Prime 19 := by norm_num
  have h127p : Nat.Prime 127 := by norm_num
  have h5419p : Nat.Prime 5419 := by norm_num
  have h19_ne_p : 19 ≠ P.p := by have := P.hp4; omega
  have h127_ne_p : 127 ≠ P.p := by have := P.hp4; omega
  have h5419_ne_p : 5419 ≠ P.p := by have := P.hp4; omega
  have h19_mem : 19 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h19p h19_ne_p h19_dvd
  have hv19 : P.m.factorization 19 = 1 := hall1 19 h19_mem (Ne.symm hr_ne19)
  have h127_dvd : 127 ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_prod]
    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h19_mem
    have heq : σ 1 (19 ^ (2 * P.m.factorization 19)) = 3 * 127 := by rw [hv19, mul_one, sigma_one_prime_sq_v4 h19p]; norm_num
    rw [heq] at h; exact dvd_trans (dvd_mul_left 127 3) h
  have h127_mem : 127 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h127p h127_ne_p h127_dvd
  have hv127 : P.m.factorization 127 = 1 := hall1 127 h127_mem (Ne.symm hr_ne127)
  have h5419_dvd : 5419 ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_prod]
    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h127_mem
    have heq : σ 1 (127 ^ (2 * P.m.factorization 127)) = 3 * 5419 := by rw [hv127, mul_one, sigma_one_prime_sq_v4 h127p]; norm_num
    rw [heq] at h; exact dvd_trans (dvd_mul_left 5419 3) h
  have h5419_mem : 5419 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h5419p h5419_ne_p h5419_dvd
  have hv5419 : P.m.factorization 5419 = 1 := hall1 5419 h5419_mem (Ne.symm hr_ne5419)
  have _ := hnot27
  exact contra_of_three_mod_three_eq_one_v4 P hα1 hv3 h19_mem h127_mem h5419_mem
    (by norm_num) (by norm_num) (by norm_num) hv19 hv127 hv5419 (by norm_num) (by norm_num) (by norm_num)

private theorem r_eq_three_f_ge_six_n_lower_v4 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hf6 : 6 ≤ P.m.factorization 3)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ 3 → P.m.factorization t = 1) :
    5 * 3 ^ 12 * 7 ^ 24 ≤ n := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  obtain ⟨hn1, hp1, hm2, hσm⟩ := alpha_one_basic_eqs_v4 P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_mod3_ne0 : P.p % 3 ≠ 0 := by
    intro h0; exact hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
  have hp_mod3 : P.p % 3 = 1 := by
    by_contra hne1
    have hp2 : P.p % 3 = 2 := by omega
    rw [sigma_one_prime_sq_v4 hq_p] at hp_dvd_σq
    exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 P.hp_prime hp2 q hp_dvd_σq
  have h3_ndvd_h : ¬ (3 ∣ P.s * P.v ^ 2) := by
    intro h3h
    have : (P.p + 1) % 3 = 0 := by omega
    omega
  have h3_cop_h : Nat.Coprime (3 ^ (2 * P.m.factorization 3)) (P.s * P.v ^ 2) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_h).pow_left _
  have h3_m2 : 3 ^ (2 * P.m.factorization 3) ∣ P.m ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m 3) 2
  rw [hm2] at h3_m2
  have h3_ind : 3 ^ (2 * P.m.factorization 3) ∣ P.index := h3_cop_h.dvd_of_dvd_mul_left h3_m2
  have h3_σm : 3 ^ (2 * P.m.factorization 3) ∣ σ 1 (P.m ^ 2) := by rw [hσm]; exact dvd_mul_of_dvd_right h3_ind _
  have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
    rw [hσm]; dsimp only [OddPerfectParams.index]
    exact Nat.mul_ne_zero P.hp_prime.ne_zero (Nat.mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'))
  have hfac_ge : 2 * P.m.factorization 3 ≤ (σ 1 (P.m ^ 2)).factorization 3 := by
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : 3 ≠ 0)) hσm_ne0).mpr h3_σm 3
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.prime_three.factorization_self, mul_one] at h
  have hsum : (σ 1 (P.m ^ 2)).factorization 3 =
      ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 := by
    rw [sigma_m_prod_v4 P]
    exact factorization_prod_apply_v4 _ _ 3 (fun t ht ↦ (sigma_prime_pow_pos_v4 (Nat.prime_of_mem_primeFactors ht)).ne')
  set S : Finset ℕ := (P.m.primeFactors.erase 3).filter (fun t ↦ t % 3 = 1)
  have hsum_le : ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ S.card := by
    have hterm : ∀ t ∈ P.m.primeFactors,
        (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ if t ∈ S then 1 else 0 := by
      intro t ht_mem
      have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
      by_cases ht3 : t = 3
      · subst ht3
        have hnotS : (3 : ℕ) ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_erase]; omega
        simp only [hnotS, ↓reduceIte]
        have hndvd : ¬ (3 ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) := by
          rw [sigma_one_prime_pow Nat.prime_three]
          intro hd
          have hsum_mod : (∑ i ∈ Finset.range (2 * P.m.factorization 3 + 1), 3 ^ i) % 3 = 1 := by
            rw [Finset.sum_range_succ', pow_zero]
            have h3_dvd_rest : 3 ∣ ∑ k ∈ Finset.range (2 * P.m.factorization 3), 3 ^ (k + 1) :=
              Finset.dvd_sum fun k _ ↦ by rw [pow_succ]; exact dvd_mul_left 3 _
            rcases h3_dvd_rest with ⟨c, hc⟩; rw [hc]; omega
          omega
        exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
      · have hvt : P.m.factorization t = 1 := hall1 t ht_mem ht3
        rw [hvt, mul_one, sigma_one_prime_sq_v4 ht_p]
        by_cases ht1 : t % 3 = 1
        · have hmemS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht3, ht_mem⟩, ht1⟩
          simp only [hmemS, ↓reduceIte]
          have hnot9 : ¬ (3 ^ 2 ∣ t ^ 2 + t + 1) := by
            intro h9
            have ht_eq : t = 3 * (t / 3) + 1 := by omega
            have hfac : t ^ 2 + t + 1 = 3 * (3 * (t / 3) ^ 2 + 3 * (t / 3) + 1) := by nlinarith
            rcases h9 with ⟨c, hc⟩
            have : 3 * (t / 3) ^ 2 + 3 * (t / 3) + 1 = 3 * c := by nlinarith
            omega
          by_contra hgt
          have h2 : 2 ≤ (t ^ 2 + t + 1).factorization 3 := by omega
          exact hnot9 (dvd_trans (Nat.pow_dvd_pow 3 h2) (Nat.ordProj_dvd _ 3))
        · have hnotS : t ∉ S := by simp only [S, Finset.mem_filter]; intro h; exact ht1 h.2
          simp only [hnotS, ↓reduceIte]
          have hndvd : ¬ (3 ∣ t ^ 2 + t + 1) := by
            intro h3t
            have ht0 : t % 3 ≠ 0 := fun h0 ↦ ht3 ((ht_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
            have ht_eq : t = 3 * (t / 3) + 2 := by omega
            rcases h3t with ⟨c, hc⟩
            have : 3 * (3 * (t / 3) ^ 2 + 5 * (t / 3) + 2) + 1 = 3 * c := by nlinarith
            omega
          exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
    calc ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3
        ≤ ∑ t ∈ P.m.primeFactors, (if t ∈ S then 1 else 0) := Finset.sum_le_sum hterm
      _ = (P.m.primeFactors.filter (fun t ↦ t ∈ S)).card := by rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ S.card := Finset.card_le_card (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h12_card : 12 ≤ S.card := by omega
  have h7_le : 7 ^ 12 ≤ ∏ t ∈ S, t := by
    calc 7 ^ 12 ≤ 7 ^ S.card := Nat.pow_le_pow_right (by decide) h12_card
      _ = ∏ _t ∈ S, (7 : ℕ) := (Finset.prod_const 7).symm
      _ ≤ ∏ t ∈ S, t := by
          refine Finset.prod_le_prod fun t ht ↦ ?_
          have hmem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
          have ht1 : t % 3 = 1 := (Finset.mem_filter.mp ht).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors hmem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P hmem
          have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  have hprodS_dvd : ∏ t ∈ S, t ∣ P.m := by
    have hsub : S ⊆ P.m.primeFactors := fun t ht ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (radical_dvd_self hm_pos.ne').1
  have h3_cop_S : Nat.Coprime (3 ^ 6) (∏ t ∈ S, t) := by
    refine Nat.Coprime.pow_left 6 (Nat.Coprime.prod_right fun t ht ↦ ?_)
    have ht_ne3 : t ≠ 3 := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      ht_ne3 ((ht_p.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  have h3_6_dvd : 3 ^ 6 ∣ P.m := dvd_trans (Nat.pow_dvd_pow 3 hf6) (Nat.ordProj_dvd P.m 3)
  have hm_ge : 3 ^ 6 * 7 ^ 12 ≤ P.m := by
    have hdvd : 3 ^ 6 * ∏ t ∈ S, t ∣ P.m := h3_cop_S.mul_dvd_of_dvd_of_dvd h3_6_dvd hprodS_dvd
    exact le_trans (Nat.mul_le_mul_left _ h7_le) (Nat.le_of_dvd hm_pos hdvd)
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  calc 5 * 3 ^ 12 * 7 ^ 24 = 5 * (3 ^ 6 * 7 ^ 12) ^ 2 := by ring
    _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
    _ = n := hn1.symm

private theorem h2b_f3_2pow21_v4
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : P.m.factorization r = 3)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have h3r2 : 3 * r ^ 2 * radical n ≤ P.p * P.m :=
    (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hr_mem hf3).2
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_v4 hodd hperf
  have h2p : 2 * P.p < 3 * q ^ 2 := by
    have hσ_pos : 0 < σ 1 (q ^ 2) := sigma_prime_pow_pos_v4 hq_p
    have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd hσ_pos (by simpa only [he1, mul_one] using hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_v4 hq_p hq_odd 2)
  have h2q : 2 * q < 3 * r ^ 6 := by
    have hσ_pos : 0 < σ 1 (r ^ 6) := sigma_prime_pow_pos_v4 hr_p
    have hq_le : q ≤ σ 1 (r ^ 6) := Nat.le_of_dvd hσ_pos (by simpa only [hf3] using hq_dvd_σr)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le) (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_p hr_odd 6)
  have h8p : 8 * P.p < 27 * (r ^ 2) ^ 6 := by
    have hsq : 4 * q ^ 2 < 9 * r ^ 12 := by
      calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
        _ < (3 * r ^ 6) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
        _ = 9 * r ^ 12 := by ring
    calc 8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
      _ = 3 * (4 * q ^ 2) := by ring
      _ < 3 * (9 * r ^ 12) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * (r ^ 2) ^ 6 := by ring
  have h216 : 216 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 27 * P.p) ?_
    calc 27 * P.p * (216 * (radical n) ^ 6) = (8 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
      _ < (27 * (r ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
          Nat.mul_lt_mul_of_pos_right h8p (Nat.mul_pos (by positivity) (pow_pos hrad_pos 6))
      _ = 27 * (3 * r ^ 2 * radical n) ^ 6 := by ring
      _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r2 6)
      _ = 27 * P.p * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
      _ = 27 * P.p * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
  have h18 : 216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18 < 7082 ^ 2 * n ^ 11 := by
    have h3 := Nat.pow_lt_pow_left h216 (by decide : 3 ≠ 0)
    have hAp2 := Nat.pow_lt_pow_left hAp (by decide : 2 ≠ 0)
    calc 216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18 = 1402843 ^ 2 * (216 * (radical n) ^ 6) ^ 3 := by ring
      _ < 1402843 ^ 2 * (P.p ^ 2 * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = (1402843 * P.p ^ 3) ^ 2 * n ^ 9 := by ring
      _ < (7082 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hAp2 (pow_pos hperf.2 9)
      _ = 7082 ^ 2 * n ^ 11 := by ring
  have h72 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
  have hc : 2621440 ^ 9 * (7082 ^ 2) ^ 4 ≤ (216 ^ 3 * 1402843 ^ 2) ^ 4 * 10 ^ 17 := by norm_num
  have h9 : (2621440 * (radical n) ^ 8) ^ 9 < (n ^ 5) ^ 9 := by
    refine Nat.lt_of_mul_lt_mul_left (a := (7082 ^ 2) ^ 4) ?_
    calc (7082 ^ 2) ^ 4 * (2621440 * (radical n) ^ 8) ^ 9
        = (2621440 ^ 9 * (7082 ^ 2) ^ 4) * (radical n) ^ 72 := by ring
      _ ≤ ((216 ^ 3 * 1402843 ^ 2) ^ 4 * 10 ^ 17) * (radical n) ^ 72 := Nat.mul_le_mul_right _ hc
      _ ≤ ((216 ^ 3 * 1402843 ^ 2) ^ 4 * n) * (radical n) ^ 72 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
      _ = n * (216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18) ^ 4 := by ring
      _ < n * (7082 ^ 2 * n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h72 hperf.2
      _ = (7082 ^ 2) ^ 4 * (n ^ 5) ^ 9 := by ring
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) h9
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

private theorem h1_and_alpha5_2pow21_v4
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcase : 5 ≤ P.α ∨
      (P.α = 1 ∧ ∃ q ∈ P.m.primeFactors,
        2 * P.p < 3 * q ^ (2 * P.m.factorization q) ∧ 2 ≤ P.m.factorization q)) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_v4 hodd hperf
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    rcases hcase with hα5 | ⟨hα1, q, hq_mem, h2p_lt, he2⟩
    · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
        ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
      have h4 := Nat.pow_le_pow_left h968 4
      calc 2621440 * (radical n) ^ 8 ≤ 968877 ^ 4 * (radical n) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (968877 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ n ^ 4 := h4
        _ < n ^ 5 := by
            have hn2 : 1 < n := by omega
            calc n ^ 4 = n ^ 4 * 1 := by ring
              _ < n ^ 4 * n := Nat.mul_lt_mul_of_pos_left hn2 (pow_pos hperf.2 4)
              _ = n ^ 5 := by ring
    · have h12 : 52488 * (radical n) ^ 12 < n ^ 7 :=
        (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two n hodd hperf P hα1 hq_mem h2p_lt he2).1
      have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have hc : 2621440 ^ 3 ≤ 52488 ^ 2 * 10 ^ 17 := by norm_num
      have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
        calc (2621440 * (radical n) ^ 8) ^ 3 = 2621440 ^ 3 * (radical n) ^ 24 := by ring
          _ ≤ (52488 ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
          _ ≤ (52488 ^ 2 * n) * (radical n) ^ 24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
          _ = n * (52488 * (radical n) ^ 12) ^ 2 := by ring
          _ < n * (n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
          _ = (n ^ 5) ^ 3 := by ring
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

private theorem h2b_f_ge_four_2pow21_v4
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf4 : 4 ≤ P.m.factorization r)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (h3481 : 3481 * P.p ≤ 3541 * q ^ 2)
    (h49_of_mod1 : q % 3 = 1 → 49 * P.p ≤ 19 * q ^ 2)
    (h361_of_mod1 : q % 3 = 1 → q ≠ 13 → 361 * P.p ≤ 127 * q ^ 2) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_v4 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_v4 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_v4 hodd P hr_mem
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_v4 hodd hperf
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_v4 hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    by_cases hp97 : P.p ≤ 97
    · exact rad_2621440_of_p_le_97_v4 hodd hperf P hα1 hp97
    · push Not at hp97
      have hq_ne3 : q ≠ 3 := by
        intro h3; subst h3
        rw [he1, mul_one, sigma_one_prime_sq_v4 Nat.prime_three] at hp_dvd_σq
        have : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd_σq; omega
      have hq_ne13 : q ≠ 13 := by
        intro h13; subst h13
        have h13p : Nat.Prime 13 := by norm_num
        rw [he1, mul_one, sigma_one_prime_sq_v4 h13p] at hp_dvd_σq
        have h183 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
        rw [h183] at hp_dvd_σq
        rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      by_cases hf_eq4 : f = 4
      · have hT_eq : T = r ^ 3 := by dsimp only [T]; rw [hf_eq4]
        have hq_le : 2 * q < 3 * T ^ 2 := by
          have hσ8 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
            rw [hf_eq4]; exact sigma_one_prime_eight_fac_v4 hr_p
          rw [hσ8] at hq_dvd_σr
          have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
          rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
          · have hq1 := Nat.le_of_dvd (by positivity) h1
            have : 2 * (r ^ 2 + r + 1) < 3 * r ^ 6 := by
              have hle2 : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_p.pos (by decide)
              have hle1 : r ≤ r ^ 6 := le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hr_p.pos (by decide : 1 ≤ 2)) hle2
              have h27 : 27 ≤ r ^ 6 := le_trans (by decide : 27 ≤ 3 ^ 6) (Nat.pow_le_pow_left hr3 6)
              nlinarith
            rw [hT_eq]; calc 2 * q ≤ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left 2 hq1
              _ < 3 * r ^ 6 := this
              _ = 3 * (r ^ 3) ^ 2 := by ring
          · have hq2 := Nat.le_of_dvd (by positivity) h2
            have : 2 * (r ^ 6 + r ^ 3 + 1) < 3 * r ^ 6 := by
              have hr3_ge : 27 ≤ r ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hr3 3)
              nlinarith
            rw [hT_eq]; calc 2 * q ≤ 2 * (r ^ 6 + r ^ 3 + 1) := Nat.mul_le_mul_left 2 hq2
              _ < 3 * r ^ 6 := this
              _ = 3 * (r ^ 3) ^ 2 := by ring
        have hp_T4 : 4 * 3481 * P.p < 9 * 3541 * T ^ 4 := by
          have hsq : 4 * q ^ 2 < 9 * T ^ 4 := by
            calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
              _ < (3 * T ^ 2) ^ 2 := Nat.pow_lt_pow_left hq_le (by decide)
              _ = 9 * T ^ 4 := by ring
          calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
            _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 h3481
            _ = 3541 * (4 * q ^ 2) := by ring
            _ < 3541 * (9 * T ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
            _ = 9 * 3541 * T ^ 4 := by ring
        have hrad4 : 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
          calc P.p * (4 * 3481 * (radical n) ^ 4) = (4 * 3481 * P.p) * (radical n) ^ 4 := by ring
            _ < (9 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right hp_T4 (pow_pos hrad_pos 4)
            _ = 9 * 3541 * (T * radical n) ^ 4 := by ring
            _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
            _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
        have h12 : (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (9 * 3541) ^ 3 * 7082 * n ^ 7 := by
          have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
          calc (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
            _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
            _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
            _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
            _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
        have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
        have hc : 2621440 ^ 3 * ((9 * 3541) ^ 3 * 7082) ^ 2 ≤ ((4 * 3481) ^ 3 * 1402843) ^ 2 * 10 ^ 17 := by norm_num
        have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
          refine Nat.lt_of_mul_lt_mul_left (a := ((9 * 3541) ^ 3 * 7082) ^ 2) ?_
          calc ((9 * 3541) ^ 3 * 7082) ^ 2 * (2621440 * (radical n) ^ 8) ^ 3
              = (2621440 ^ 3 * ((9 * 3541) ^ 3 * 7082) ^ 2) * (radical n) ^ 24 := by ring
            _ ≤ (((4 * 3481) ^ 3 * 1402843) ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
            _ ≤ (((4 * 3481) ^ 3 * 1402843) ^ 2 * n) * (radical n) ^ 24 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
            _ = n * ((4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12) ^ 2 := by ring
            _ < n * ((9 * 3541) ^ 3 * 7082 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
            _ = ((9 * 3541) ^ 3 * 7082) ^ 2 * (n ^ 5) ^ 3 := by ring
        exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
      · have hf5 : 5 ≤ f := by omega
        have hq_mod3_ne0 : q % 3 ≠ 0 := by
          intro h0
          exact hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
        rcases (show q % 3 = 2 ∨ q % 3 = 1 by omega) with hq2 | hq1
        · have h2p : 2 * P.p < 3 * q ^ 2 := by
            have h1 := two_mul_sigma_prime_pow_lt_three_mul_v4 hq_p hq_odd 2
            have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd (sigma_prime_pow_pos_v4 hq_p) (by simpa only [he1, mul_one] using hp_dvd_σq)
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) h1
          by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * f))
          · have h2q2 : 2 * q ^ 2 < 3 * r ^ (2 * f) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq2_r))
                (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_p hr_odd (2 * f))
            have h4p : 4 * P.p < 9 * r ^ (2 * f) := by
              calc 4 * P.p = 2 * (2 * P.p) := by ring
                _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
                _ = 3 * (2 * q ^ 2) := by ring
                _ < 3 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
                _ = 9 * r ^ (2 * f) := by ring
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have h16 : 16 * P.p ^ 2 < 81 * T ^ 5 := by
              calc 16 * P.p ^ 2 = (4 * P.p) ^ 2 := by ring
                _ < (9 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h4p (by decide)
                _ = 81 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
                _ ≤ 81 * T ^ 5 := Nat.mul_le_mul_left 81 hr_exp
            have hrad10 : 256 * (radical n) ^ 10 < 6561 * P.p * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 4) ?_
              calc P.p ^ 4 * (256 * (radical n) ^ 10) = (16 * P.p ^ 2) ^ 2 * (radical n) ^ 10 := by ring
                _ < (81 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h16 (by decide)) (pow_pos hrad_pos 10)
                _ = 6561 * (T * radical n) ^ 10 := by ring
                _ ≤ 6561 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                _ = P.p ^ 4 * (6561 * P.p * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 4 * (6561 * P.p * n ^ 5) := by rw [← hn1]
            have h30 : 256 ^ 3 * 1402843 * (radical n) ^ 30 < 6561 ^ 3 * 7082 * n ^ 16 := by
              have h3 := Nat.pow_lt_pow_left hrad10 (by decide : 3 ≠ 0)
              calc 256 ^ 3 * 1402843 * (radical n) ^ 30 = 1402843 * (256 * (radical n) ^ 10) ^ 3 := by ring
                _ < 1402843 * (6561 * P.p * n ^ 5) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                _ = 6561 ^ 3 * (1402843 * P.p ^ 3) * n ^ 15 := by ring
                _ < 6561 ^ 3 * (7082 * n) * n ^ 15 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 15)
                _ = 6561 ^ 3 * 7082 * n ^ 16 := by ring
            have h120 := Nat.pow_lt_pow_left h30 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 15 * (6561 ^ 3 * 7082) ^ 4 ≤ (256 ^ 3 * 1402843) ^ 4 * (10 ^ 17) ^ 11 := by norm_num
            have h15 : (2621440 * (radical n) ^ 8) ^ 15 < (n ^ 5) ^ 15 := by
              refine Nat.lt_of_mul_lt_mul_left (a := (6561 ^ 3 * 7082) ^ 4) ?_
              calc (6561 ^ 3 * 7082) ^ 4 * (2621440 * (radical n) ^ 8) ^ 15
                  = (2621440 ^ 15 * (6561 ^ 3 * 7082) ^ 4) * (radical n) ^ 120 := by ring
                _ ≤ ((256 ^ 3 * 1402843) ^ 4 * (10 ^ 17) ^ 11) * (radical n) ^ 120 := Nat.mul_le_mul_right _ hc
                _ ≤ ((256 ^ 3 * 1402843) ^ 4 * n ^ 11) * (radical n) ^ 120 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn17 11))
                _ = n ^ 11 * (256 ^ 3 * 1402843 * (radical n) ^ 30) ^ 4 := by ring
                _ < n ^ 11 * (6561 ^ 3 * 7082 * n ^ 16) ^ 4 := Nat.mul_lt_mul_of_pos_left h120 (pow_pos hperf.2 11)
                _ = (6561 ^ 3 * 7082) ^ 4 * (n ^ 5) ^ 15 := by ring
            exact lt_of_pow_lt_pow_left₀ 15 (Nat.zero_le _) h15
          · have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * f)) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
                rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase _ _ hr_mem]
              rw [hsplit] at hq_sq_dvd
              rcases hq_dvd_σr with ⟨u, hu⟩
              have hq_ndvd_u : ¬ (q ∣ u) := by
                intro hqu; apply hq2_r; rw [hu]
                rcases hqu with ⟨v, hv⟩; exact ⟨v, by rw [hv]; ring⟩
              have hq_cop : Nat.Coprime q u := hq_p.coprime_iff_not_dvd.mpr hq_ndvd_u
              rw [hu, sq, mul_assoc] at hq_sq_dvd
              exact hq_cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
            rcases prime_dvd_finset_prod_v4 _ _ hq_p hq_dvd_rest with ⟨t, ht_er, hq_dvd_σt⟩
            have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
            have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
            have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
            have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
            have ht_e_pos : 1 ≤ P.m.factorization t :=
              (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
            have ht_e2 : 2 ≤ P.m.factorization t := by
              by_contra hlt
              have h1 : P.m.factorization t = 1 := by omega
              rw [h1, mul_one, sigma_one_prime_sq_v4 ht_p] at hq_dvd_σt
              exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p hq2 t hq_dvd_σt
            have h3T_rad : 3 * T * radical n ≤ P.p * P.m := by
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_v4 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have h2q : 2 * q < 3 * r ^ (2 * f) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq_dvd_σr))
                (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_p hr_odd (2 * f))
            have h8p : 8 * P.p < 27 * r ^ (4 * f) := by
              have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
                calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 8 * P.p = 4 * (2 * P.p) := by ring
                _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
                _ = 3 * (4 * q ^ 2) := by ring
                _ < 3 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 27 * r ^ (4 * f) := by ring
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have h64 : 64 * P.p ^ 2 < 729 * T ^ 10 := by
              calc 64 * P.p ^ 2 = (8 * P.p) ^ 2 := by ring
                _ < (27 * r ^ (4 * f)) ^ 2 := Nat.pow_lt_pow_left h8p (by decide)
                _ = 729 * (r ^ (4 * f)) ^ 2 := by ring
                _ ≤ 729 * (T ^ 5) ^ 2 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left hr_exp 2)
                _ = 729 * T ^ 10 := by ring
            have h5184 : 5184 * (radical n) ^ 10 < P.p ^ 3 * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := 729 * P.p ^ 2) ?_
              calc 729 * P.p ^ 2 * (5184 * (radical n) ^ 10) = (64 * P.p ^ 2) * (3 ^ 10 * (radical n) ^ 10) := by ring
                _ < (729 * T ^ 10) * (3 ^ 10 * (radical n) ^ 10) :=
                    Nat.mul_lt_mul_of_pos_right h64 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
                _ = 729 * (3 * T * radical n) ^ 10 := by ring
                _ ≤ 729 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left h3T_rad 10)
                _ = 729 * P.p ^ 2 * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = 729 * P.p ^ 2 * (P.p ^ 3 * n ^ 5) := by rw [← hn1]
            have h10 : 5184 * 1402843 * (radical n) ^ 10 < 7082 * n ^ 6 := by
              calc 5184 * 1402843 * (radical n) ^ 10 = 1402843 * (5184 * (radical n) ^ 10) := by ring
                _ < 1402843 * (P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left h5184 (by positivity)
                _ = (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (7082 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 5)
                _ = 7082 * n ^ 6 := by ring
            have h40 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 5 * 7082 ^ 4 ≤ (5184 * 1402843) ^ 4 * 10 ^ 17 := by norm_num
            have h5 : (2621440 * (radical n) ^ 8) ^ 5 < (n ^ 5) ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := 7082 ^ 4) ?_
              calc 7082 ^ 4 * (2621440 * (radical n) ^ 8) ^ 5
                  = (2621440 ^ 5 * 7082 ^ 4) * (radical n) ^ 40 := by ring
                _ ≤ ((5184 * 1402843) ^ 4 * 10 ^ 17) * (radical n) ^ 40 := Nat.mul_le_mul_right _ hc
                _ ≤ ((5184 * 1402843) ^ 4 * n) * (radical n) ^ 40 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
                _ = n * (5184 * 1402843 * (radical n) ^ 10) ^ 4 := by ring
                _ < n * (7082 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h40 hperf.2
                _ = 7082 ^ 4 * (n ^ 5) ^ 5 := by ring
            exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5
        · have h49 : 49 * P.p ≤ 19 * q ^ 2 := h49_of_mod1 hq1
          have h361 : 361 * P.p ≤ 127 * q ^ 2 := h361_of_mod1 hq1 hq_ne13
          have h2q : 2 * q < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq_dvd_σr))
              (two_mul_sigma_prime_pow_lt_three_mul_v4 hr_p hr_odd (2 * f))
          have hdone_of_3T : 3 * T * radical n ≤ P.p * P.m → 2621440 * (radical n) ^ 8 < n ^ 5 := by
            intro h3T_rad
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have hp_T5 : 4 * 49 * P.p < 9 * 19 * T ^ 5 := by
              have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
                calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 4 * 49 * P.p = 4 * (49 * P.p) := by ring
                _ ≤ 4 * (19 * q ^ 2) := Nat.mul_le_mul_left 4 h49
                _ = 19 * (4 * q ^ 2) := by ring
                _ < 19 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ ≤ 19 * (9 * T ^ 5) := Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 9 hr_exp)
                _ = 9 * 19 * T ^ 5 := by ring
            have hrad10 : (4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10 < (9 * 19) ^ 2 * P.p ^ 3 * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
              calc P.p ^ 2 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10)
                  = (4 * 49 * P.p) ^ 2 * (3 ^ 10 * (radical n) ^ 10) := by ring
                _ < (9 * 19 * T ^ 5) ^ 2 * (3 ^ 10 * (radical n) ^ 10) :=
                    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_T5 (by decide)) (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
                _ = (9 * 19) ^ 2 * (3 * T * radical n) ^ 10 := by ring
                _ ≤ (9 * 19) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3T_rad 10)
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            have h10 : (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10 < (9 * 19) ^ 2 * 7082 * n ^ 6 := by
              calc (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10
                  = 1402843 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10) := by ring
                _ < 1402843 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by positivity)
                _ = (9 * 19) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (9 * 19) ^ 2 * (7082 * n) * n ^ 5 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 5)
                _ = (9 * 19) ^ 2 * 7082 * n ^ 6 := by ring
            have h40 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 5 * ((9 * 19) ^ 2 * 7082) ^ 4 ≤ ((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * 10 ^ 17 := by norm_num
            have h5 : (2621440 * (radical n) ^ 8) ^ 5 < (n ^ 5) ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := ((9 * 19) ^ 2 * 7082) ^ 4) ?_
              calc ((9 * 19) ^ 2 * 7082) ^ 4 * (2621440 * (radical n) ^ 8) ^ 5
                  = (2621440 ^ 5 * ((9 * 19) ^ 2 * 7082) ^ 4) * (radical n) ^ 40 := by ring
                _ ≤ (((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * 10 ^ 17) * (radical n) ^ 40 := Nat.mul_le_mul_right _ hc
                _ ≤ (((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * n) * (radical n) ^ 40 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
                _ = n * ((4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10) ^ 4 := by ring
                _ < n * ((9 * 19) ^ 2 * 7082 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h40 hperf.2
                _ = ((9 * 19) ^ 2 * 7082) ^ 4 * (n ^ 5) ^ 5 := by ring
            exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5
          by_cases h3T : 3 * T * radical n ≤ P.p * P.m
          · exact hdone_of_3T h3T
          · have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
              intro t ht_mem ht_ne
              have ht_pos : 1 ≤ P.m.factorization t :=
                ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors ht_mem)
              by_contra hne1
              have ht_e2 : 2 ≤ P.m.factorization t := by omega
              have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
              have ht_odd : Odd t := odd_of_mem_m_primeFactors_v4 hodd P ht_mem
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_v4 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
              apply h3T
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have hr_in : r = 3 ∨ r = 13 ∨ r = 61 := by
              by_contra hnot
              push Not at hnot
              exact h3T (three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one
                hodd P hα1 hq_mem he1 hq1 (by simpa only [he1, mul_one] using hp_dvd_σq)
                hr_mem hp97 hnot.1 hnot.2.1 hnot.2.2)
            have hdone_r13_f7 : 13 ≤ r → 7 ≤ f → 2621440 * (radical n) ^ 8 < n ^ 5 := by
              intro hr13 hf7
              have h12q : 12 * q < 13 * r ^ (2 * f) :=
                lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_v4 hr_p) hq_dvd_σr))
                  (linear_sigma_prime_pow_lt_v4 hr_p hr13 (by decide) (2 * f))
              have hr_exp : r ^ (12 * f) ≤ T ^ 14 := by
                have hle : 12 * f ≤ 14 * (f - 1) := by omega
                calc r ^ (12 * f) ≤ r ^ (14 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                  _ = T ^ 14 := by dsimp only [T]; rw [mul_comm 14 (f - 1), pow_mul]
              have hp3 : (144 * 361) ^ 3 * P.p ^ 3 < (169 * 127) ^ 3 * T ^ 14 := by
                have hq6 : 144 ^ 3 * q ^ 6 < 169 ^ 3 * r ^ (12 * f) := by
                  calc 144 ^ 3 * q ^ 6 = (12 * q) ^ 6 := by ring
                    _ < (13 * r ^ (2 * f)) ^ 6 := Nat.pow_lt_pow_left h12q (by decide)
                    _ = 169 ^ 3 * r ^ (12 * f) := by rw [mul_pow, ← pow_mul]; ring
                have h361_3 : 361 ^ 3 * P.p ^ 3 ≤ 127 ^ 3 * q ^ 6 := by
                  calc 361 ^ 3 * P.p ^ 3 = (361 * P.p) ^ 3 := by ring
                    _ ≤ (127 * q ^ 2) ^ 3 := Nat.pow_le_pow_left h361 3
                    _ = 127 ^ 3 * q ^ 6 := by ring
                calc (144 * 361) ^ 3 * P.p ^ 3 = 144 ^ 3 * (361 ^ 3 * P.p ^ 3) := by ring
                  _ ≤ 144 ^ 3 * (127 ^ 3 * q ^ 6) := Nat.mul_le_mul_left _ h361_3
                  _ = 127 ^ 3 * (144 ^ 3 * q ^ 6) := by ring
                  _ < 127 ^ 3 * (169 ^ 3 * r ^ (12 * f)) := Nat.mul_lt_mul_of_pos_left hq6 (by positivity)
                  _ ≤ 127 ^ 3 * (169 ^ 3 * T ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp)
                  _ = (169 * 127) ^ 3 * T ^ 14 := by ring
              have hrad14 : (144 * 361) ^ 3 * (radical n) ^ 14 < (169 * 127) ^ 3 * P.p ^ 4 * n ^ 7 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 3) ?_
                calc P.p ^ 3 * ((144 * 361) ^ 3 * (radical n) ^ 14)
                    = ((144 * 361) ^ 3 * P.p ^ 3) * (radical n) ^ 14 := by ring
                  _ < ((169 * 127) ^ 3 * T ^ 14) * (radical n) ^ 14 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hrad_pos 14)
                  _ = (169 * 127) ^ 3 * (T * radical n) ^ 14 := by ring
                  _ ≤ (169 * 127) ^ 3 * (P.p * P.m) ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 14)
                  _ = P.p ^ 3 * ((169 * 127) ^ 3 * P.p ^ 4 * (P.p * P.m ^ 2) ^ 7) := by ring
                  _ = P.p ^ 3 * ((169 * 127) ^ 3 * P.p ^ 4 * n ^ 7) := by rw [← hn1]
              have h42 : (144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42 < (169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by
                have h3 := Nat.pow_lt_pow_left hrad14 (by decide : 3 ≠ 0)
                have hAp4 := Nat.pow_lt_pow_left hAp (by decide : 4 ≠ 0)
                calc (144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42
                    = 1402843 ^ 4 * ((144 * 361) ^ 3 * (radical n) ^ 14) ^ 3 := by ring
                  _ < 1402843 ^ 4 * ((169 * 127) ^ 3 * P.p ^ 4 * n ^ 7) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                  _ = (169 * 127) ^ 9 * (1402843 * P.p ^ 3) ^ 4 * n ^ 21 := by ring
                  _ < (169 * 127) ^ 9 * (7082 * n) ^ 4 * n ^ 21 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp4 (by positivity)) (pow_pos hperf.2 21)
                  _ = (169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by ring
              have h168 := Nat.pow_lt_pow_left h42 (by decide : 4 ≠ 0)
              have hc : 2621440 ^ 21 * ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 ≤
                  ((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * (10 ^ 17) ^ 5 := by norm_num
              have h21 : (2621440 * (radical n) ^ 8) ^ 21 < (n ^ 5) ^ 21 := by
                refine Nat.lt_of_mul_lt_mul_left (a := ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4) ?_
                calc ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 * (2621440 * (radical n) ^ 8) ^ 21
                    = (2621440 ^ 21 * ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4) * (radical n) ^ 168 := by ring
                  _ ≤ (((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * (10 ^ 17) ^ 5) * (radical n) ^ 168 := Nat.mul_le_mul_right _ hc
                  _ ≤ (((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * n ^ 5) * (radical n) ^ 168 :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn17 5))
                  _ = n ^ 5 * ((144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42) ^ 4 := by ring
                  _ < n ^ 5 * ((169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25) ^ 4 := Nat.mul_lt_mul_of_pos_left h168 (pow_pos hperf.2 5)
                  _ = ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 * (n ^ 5) ^ 21 := by ring
              exact lt_of_pow_lt_pow_left₀ 21 (Nat.zero_le _) h21
            have h3_mem : 3 ∈ P.m.primeFactors := by
              have h3q : 3 ∣ σ 1 (q ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_v4 hq_p hq1
              have hσq : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
                rw [sigma_m_prod_v4 P]
                simpa only [he1, mul_one] using Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
              exact mem_m_primeFactors_of_dvd_sigma_v4 P hα1 Nat.prime_three (by omega) (dvd_trans h3q hσq)
            rcases hr_in with rfl | rfl | rfl
            · by_cases hf5_eq : f = 5
              · exfalso
                have h3_10 : σ 1 (3 ^ (2 * f)) = 23 * 3851 := by
                  rw [hf5_eq, show 2 * 5 = 10 by decide]
                  have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three 10
                  norm_num at h ⊢; omega
                rw [h3_10] at hq_dvd_σr
                rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
                · have : q = 23 := ((by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
                · have : q = 3851 := ((by norm_num : Nat.Prime 3851).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
              · have hf6 : 6 ≤ f := by omega
                have hn_big : 5 * 3 ^ 12 * 7 ^ 24 ≤ n :=
                  r_eq_three_f_ge_six_n_lower_v4 hodd P hα1 hq_mem
                    (by simpa only [he1, mul_one] using hp_dvd_σq) hf6 hall1
                have hr_exp : 3 ^ (20 * f) ≤ T ^ 24 := by
                  have hle : 20 * f ≤ 24 * (f - 1) := by omega
                  calc 3 ^ (20 * f) ≤ 3 ^ (24 * (f - 1)) := Nat.pow_le_pow_right (by decide) hle
                    _ = T ^ 24 := by dsimp only [T]; rw [mul_comm 24 (f - 1), pow_mul]
                have hp5 : (4 * 49) ^ 5 * P.p ^ 5 < (9 * 19) ^ 5 * T ^ 24 := by
                  have hq10 : 4 ^ 5 * q ^ 10 < 9 ^ 5 * 3 ^ (20 * f) := by
                    calc 4 ^ 5 * q ^ 10 = (2 * q) ^ 10 := by ring
                      _ < (3 * 3 ^ (2 * f)) ^ 10 := Nat.pow_lt_pow_left h2q (by decide)
                      _ = 9 ^ 5 * 3 ^ (20 * f) := by rw [mul_pow, ← pow_mul]; ring
                  have h49_5 : 49 ^ 5 * P.p ^ 5 ≤ 19 ^ 5 * q ^ 10 := by
                    calc 49 ^ 5 * P.p ^ 5 = (49 * P.p) ^ 5 := by ring
                      _ ≤ (19 * q ^ 2) ^ 5 := Nat.pow_le_pow_left h49 5
                      _ = 19 ^ 5 * q ^ 10 := by ring
                  calc (4 * 49) ^ 5 * P.p ^ 5 = 4 ^ 5 * (49 ^ 5 * P.p ^ 5) := by ring
                    _ ≤ 4 ^ 5 * (19 ^ 5 * q ^ 10) := Nat.mul_le_mul_left _ h49_5
                    _ = 19 ^ 5 * (4 ^ 5 * q ^ 10) := by ring
                    _ < 19 ^ 5 * (9 ^ 5 * 3 ^ (20 * f)) := Nat.mul_lt_mul_of_pos_left hq10 (by positivity)
                    _ ≤ 19 ^ 5 * (9 ^ 5 * T ^ 24) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp)
                    _ = (9 * 19) ^ 5 * T ^ 24 := by ring
                have hrad24 : (4 * 49) ^ 5 * (radical n) ^ 24 < (9 * 19) ^ 5 * P.p ^ 7 * n ^ 12 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 5) ?_
                  calc P.p ^ 5 * ((4 * 49) ^ 5 * (radical n) ^ 24) = ((4 * 49) ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
                    _ < ((9 * 19) ^ 5 * T ^ 24) * (radical n) ^ 24 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hrad_pos 24)
                    _ = (9 * 19) ^ 5 * (T * radical n) ^ 24 := by ring
                    _ ≤ (9 * 19) ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
                    _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
                    _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
                have h72 : (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72 < (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by
                  have h3 := Nat.pow_lt_pow_left hrad24 (by decide : 3 ≠ 0)
                  have hAp7 := Nat.pow_lt_pow_left hAp (by decide : 7 ≠ 0)
                  calc (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72
                      = 1402843 ^ 7 * ((4 * 49) ^ 5 * (radical n) ^ 24) ^ 3 := by ring
                    _ < 1402843 ^ 7 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                    _ = (9 * 19) ^ 15 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
                    _ < (9 * 19) ^ 15 * (7082 * n) ^ 7 * n ^ 36 :=
                        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp7 (by positivity)) (pow_pos hperf.2 36)
                    _ = (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by ring
                have hc : 2621440 ^ 9 * ((9 * 19) ^ 15 * 7082 ^ 7) ≤
                    ((4 * 49) ^ 15 * 1402843 ^ 7) * (5 * 3 ^ 12 * 7 ^ 24) ^ 2 := by norm_num
                have h9 : (2621440 * (radical n) ^ 8) ^ 9 < (n ^ 5) ^ 9 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := (9 * 19) ^ 15 * 7082 ^ 7) ?_
                  calc ((9 * 19) ^ 15 * 7082 ^ 7) * (2621440 * (radical n) ^ 8) ^ 9
                      = (2621440 ^ 9 * ((9 * 19) ^ 15 * 7082 ^ 7)) * (radical n) ^ 72 := by ring
                    _ ≤ (((4 * 49) ^ 15 * 1402843 ^ 7) * (5 * 3 ^ 12 * 7 ^ 24) ^ 2) * (radical n) ^ 72 := Nat.mul_le_mul_right _ hc
                    _ ≤ (((4 * 49) ^ 15 * 1402843 ^ 7) * n ^ 2) * (radical n) ^ 72 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_big 2))
                    _ = n ^ 2 * ((4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72) := by ring
                    _ < n ^ 2 * ((9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43) := Nat.mul_lt_mul_of_pos_left h72 (pow_pos hperf.2 2)
                    _ = ((9 * 19) ^ 15 * 7082 ^ 7) * (n ^ 5) ^ 9 := by ring
                exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) h9
            · have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_v4 P hα1 hv3
              by_cases hf5_eq : f = 5
              · have h859p : Nat.Prime 859 := by norm_num
                have h246p : Nat.Prime 246247 := prime_246247_v4
                have hσ13_10 : σ 1 (13 ^ (2 * f)) = 149346699503 := by
                  rw [hf5_eq, show 2 * 5 = 10 by decide]
                  have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                  norm_num at h ⊢; omega
                have h859_dvd_r : 859 ∣ σ 1 (13 ^ (2 * f)) := by rw [hσ13_10]; exact ⟨173861117, by norm_num⟩
                have h859_dvd : 859 ∣ σ 1 (P.m ^ 2) :=
                  dvd_trans h859_dvd_r (by rw [sigma_m_prod_v4 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                have h859_mem : 859 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h859p (by have := P.hp4; omega) h859_dvd
                have hv859 : P.m.factorization 859 = 1 := hall1 859 h859_mem (by norm_num)
                have h246_dvd : 246247 ∣ σ 1 (P.m ^ 2) := by
                  rw [sigma_m_prod_v4 P]
                  have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h859_mem
                  have heq : σ 1 (859 ^ (2 * P.m.factorization 859)) = 3 * 246247 := by
                    rw [hv859, mul_one, sigma_one_prime_sq_v4 h859p]; norm_num
                  rw [heq] at h; exact dvd_trans (dvd_mul_left 246247 3) h
                have h246_mem : 246247 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h246p (by have := P.hp4; omega) h246_dvd
                have hv246 : P.m.factorization 246247 = 1 := hall1 246247 h246_mem (by norm_num)
                have hq_ne859 : q ≠ 859 := by
                  intro h859; subst h859
                  rw [he1, mul_one, sigma_one_prime_sq_v4 h859p] at hp_dvd_σq
                  have heq : 859 ^ 2 + 859 + 1 = 3 * 246247 := by norm_num
                  rw [heq] at hp_dvd_σq
                  rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
                  · have := Nat.le_of_dvd (by decide) h1; omega
                  · have : P.p = 246247 := (h246p.eq_one_or_self_of_dvd P.p h2).resolve_left P.hp_prime.ne_one
                    have := P.hp4; omega
                have hq_ne246 : q ≠ 246247 := by
                  intro h246; subst h246
                  rw [hσ13_10] at hq_dvd_σr; rcases hq_dvd_σr with ⟨c, hc⟩; omega
                exfalso
                have _ := hnot27
                exact contra_of_three_mod_three_eq_one_v4 P hα1 hv3 hq_mem h859_mem h246_mem hq_ne859 hq_ne246 (by norm_num) he1 hv859 hv246 hq1 (by norm_num) (by norm_num)
              · by_cases hf6_eq : f = 6
                · exfalso
                  have h264p : Nat.Prime 264031 := prime_264031_v4
                  have h264_r : 264031 ∣ σ 1 (13 ^ (2 * f)) := by
                    have hval : σ 1 (13 ^ (2 * f)) = 25239592216021 := by
                      rw [hf6_eq, show 2 * 6 = 12 by decide]
                      have h := one_add_pred_mul_sigma_one_prime_pow hr_p 12
                      norm_num at h ⊢; omega
                    rw [hval]; exact ⟨95593291, by norm_num⟩
                  have h264_dvd : 264031 ∣ σ 1 (P.m ^ 2) :=
                    dvd_trans h264_r (by rw [sigma_m_prod_v4 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                  have h264_mem : 264031 ∈ P.m.primeFactors :=
                    mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h264p (by have := P.hp4; omega) h264_dvd
                  have hv264 : P.m.factorization 264031 = 1 := hall1 264031 h264_mem (by norm_num)
                  have h19_dvd : 19 ∣ σ 1 (P.m ^ 2) := by
                    rw [sigma_m_prod_v4 P]
                    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h264_mem
                    have h19_264 : 19 ∣ σ 1 (264031 ^ (2 * P.m.factorization 264031)) := by
                      rw [hv264, mul_one, sigma_one_prime_sq_v4 h264p]; exact ⟨3669085947, by norm_num⟩
                    exact dvd_trans h19_264 h
                  exact chain_19_127_5419_contra_v4 P hα1 (by norm_num) (by norm_num) (by norm_num) hv3 hall1 h19_dvd
                · exact hdone_r13_f7 (by decide) (by omega)
            · have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_v4 P hα1 hv3
              by_cases hf5_eq : f = 5
              · exfalso
                have h13p : Nat.Prime 13 := by norm_num
                have h199p : Nat.Prime 199 := by norm_num
                have h13267p : Nat.Prime 13267 := prime_13267_v4
                have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
                  rw [sigma_m_prod_v4 P]
                  have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
                  have heq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by rw [hv3, mul_one, sigma_one_prime_sq_v4 Nat.prime_three]; norm_num
                  rwa [heq] at h
                have h13_mem : 13 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h13p (by omega) h13_dvd
                have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (by decide)
                have h199_r : 199 ∣ σ 1 (61 ^ (2 * f)) := by
                  have hval : σ 1 (61 ^ (2 * f)) = 725231960190597311 := by
                    rw [hf5_eq, show 2 * 5 = 10 by decide]
                    have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                    norm_num at h ⊢; omega
                  rw [hval]; exact ⟨3644381709500489, by norm_num⟩
                have h199_dvd : 199 ∣ σ 1 (P.m ^ 2) :=
                  dvd_trans h199_r (by rw [sigma_m_prod_v4 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                have h199_mem : 199 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h199p (by have := P.hp4; omega) h199_dvd
                have hv199 : P.m.factorization 199 = 1 := hall1 199 h199_mem (by norm_num)
                have hq_ne199 : q ≠ 199 := by
                  intro h199; subst h199
                  rw [he1, mul_one, sigma_one_prime_sq_v4 h199p] at hp_dvd_σq
                  have heq : 199 ^ 2 + 199 + 1 = 3 * 13267 := by norm_num
                  rw [heq] at hp_dvd_σq
                  rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
                  · have := Nat.le_of_dvd (by decide) h1; omega
                  · have : P.p = 13267 := (h13267p.eq_one_or_self_of_dvd P.p h2).resolve_left P.hp_prime.ne_one
                    have := P.hp4; omega
                have _ := hnot27
                exact contra_of_three_mod_three_eq_one_v4 P hα1 hv3 hq_mem h13_mem h199_mem hq_ne13 hq_ne199 (by norm_num) he1 hv13 hv199 hq1 (by norm_num) (by norm_num)
              · by_cases hf6_eq : f = 6
                · exfalso
                  have h187p : Nat.Prime 187123 := prime_187123_v4
                  have h187_r : 187123 ∣ σ 1 (61 ^ (2 * f)) := by
                    have hval : σ 1 (61 ^ (2 * f)) = 2698588123869212594293 := by
                      rw [hf6_eq, show 2 * 6 = 12 by decide]
                      have h := one_add_pred_mul_sigma_one_prime_pow hr_p 12
                      norm_num at h ⊢; omega
                    rw [hval]; exact ⟨14421466756460791, by norm_num⟩
                  have h187_dvd : 187123 ∣ σ 1 (P.m ^ 2) :=
                    dvd_trans h187_r (by rw [sigma_m_prod_v4 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                  have h187_mem : 187123 ∈ P.m.primeFactors :=
                    mem_m_primeFactors_of_dvd_sigma_v4 P hα1 h187p (by have := P.hp4; omega) h187_dvd
                  have hv187 : P.m.factorization 187123 = 1 := hall1 187123 h187_mem (by norm_num)
                  have h19_dvd : 19 ∣ σ 1 (P.m ^ 2) := by
                    rw [sigma_m_prod_v4 P]
                    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h187_mem
                    have h19_187 : 19 ∣ σ 1 (187123 ^ (2 * P.m.factorization 187123)) := by
                      rw [hv187, mul_one, sigma_one_prime_sq_v4 h187p]; exact ⟨1842905487, by norm_num⟩
                    exact dvd_trans h19_187 h
                  exact chain_19_127_5419_contra_v4 P hα1 (by norm_num) (by norm_num) (by norm_num) hv3 hall1 h19_dvd
                · exact hdone_r13_f7 (by decide) (by omega)
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

/-- **[Block 4 — Thm 15 (`H2b` `e = 1, 3 ≤ f` raised to `2621440` & `2^21`)]** -/
theorem odd_perfect_branch_H2b_pow_eight_tight_v4
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  by_cases hf_eq3 : P.m.factorization r = 3
  · exact h2b_f3_2pow21_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq hr_mem hf_eq3 hq_dvd_σr
  · have hf4 : 4 ≤ P.m.factorization r := by omega
    by_cases hq_eq3 : q = 3
    · have hp13 : P.p = 13 := by
        rw [he1, mul_one, hq_eq3, sigma_one_prime_sq_v4 Nat.prime_three] at hp_dvd_σq
        exact (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_σq
      have h262 := rad_2621440_of_p_le_97_v4 hodd hperf P hα1 (by omega)
      exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩
    · have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_odd : Odd q := odd_of_mem_m_primeFactors_v4 hodd P hq_mem
      have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
      have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
        rw [he1, mul_one, sigma_one_prime_sq_v4 hq_p] at hp_dvd_σq; exact hp_dvd_σq
      have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
        euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
      have h49_of_mod1 : q % 3 = 1 → 49 * P.p ≤ 19 * q ^ 2 := fun hq1 ↦
        (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).1.2
      have h361_of_mod1 : q % 3 = 1 → q ≠ 13 → 361 * P.p ≤ 127 * q ^ 2 := fun hq1 hne13 ↦ by
        rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | ⟨_, h⟩
        · exact absurd h13 hne13
        · exact h
      exact h2b_f_ge_four_2pow21_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq hr_mem hf4
        hq_dvd_σr hq_sq_dvd h3481 h49_of_mod1 h361_of_mod1

/-- **[Block 4 — Thm 16 (Flagship V4 theorem on odd perfect numbers)]**:
Every odd perfect number `n` satisfies:
`2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5` (`2^21 = 2097152`). -/
theorem odd_perfect_radical_pow_eight_tight_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_v4 P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_v4 P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · exact h1_and_alpha5_2pow21_v4 hodd hperf P (Or.inr ⟨hα1, q, hq_mem, h2p_lt, he2⟩)
    · have he1 : P.m.factorization q = 1 := by omega
      by_cases hqh : q ∣ P.s * P.v ^ 2
      · exact False.elim (q_dvd_h_contra_v4 hodd P hα1 hq_mem he1 hp_dvd_σq hqh)
      · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 :=
          pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
        have hq2_dvd_d : q ^ 2 ∣ P.index :=
          ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
        have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
        have hσm_split :
            σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
              ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_m_prod_v4 P, ← Finset.mul_prod_erase P.m.primeFactors
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
        have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) :=
          ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left
            (hσm_split ▸ hq2_dvd_σm)
        rcases prime_sq_dvd_finset_prod_v4 (P.m.primeFactors.erase q)
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_rest with
          ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
        · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
          have hf_ge1 : 1 ≤ P.m.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
          by_cases hf2 : 2 ≤ P.m.factorization r
          · have hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
              dvd_trans (dvd_pow_self q (by decide)) hq2_r
            by_cases hf_eq2 : P.m.factorization r = 2
            · exact odd_perfect_branch_H2a_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr_mem hf_eq2 (by simpa only [hf_eq2] using hq_dvd_σr) hq2_dvd_σm
            · exact odd_perfect_branch_H2b_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr_mem (by omega) hq_dvd_σr hq2_dvd_σm
          · have h16M := (odd_perfect_case_C1_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
              hr_mem hr_neq (by omega) hq2_r).2
            have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2621440 ≤ 16566357)) h16M
            exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩
        · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
          have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
          have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
          have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
          have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
          have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
          have hf₁_ge1 : 1 ≤ P.m.factorization r₁ :=
            (hr₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₁_mem)
          have hf₂_ge1 : 1 ≤ P.m.factorization r₂ :=
            (hr₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₂_mem)
          by_cases hf₁2 : 2 ≤ P.m.factorization r₁
          · by_cases hf₁_eq2 : P.m.factorization r₁ = 2
            · exact odd_perfect_branch_H2a_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hf₁_eq2 (by simpa only [hf₁_eq2] using hq_r₁) hq2_dvd_σm
            · exact odd_perfect_branch_H2b_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem (by omega) hq_r₁ hq2_dvd_σm
          · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
            · by_cases hf₂_eq2 : P.m.factorization r₂ = 2
              · exact odd_perfect_branch_H2a_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                  hr₂_mem hf₂_eq2 (by simpa only [hf₂_eq2] using hq_r₂) hq2_dvd_σm
              · exact odd_perfect_branch_H2b_pow_eight_tight_v4 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                  hr₂_mem (by omega) hq_r₂ hq2_dvd_σm
            · have hf₁1 : P.m.factorization r₁ = 1 := by omega
              have hf₂1 : P.m.factorization r₂ = 1 := by omega
              have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by rwa [hf₁1, mul_one, sigma_one_prime_sq_v4 hr₁_prime] at hq_r₁
              have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by rwa [hf₂1, mul_one, sigma_one_prime_sq_v4 hr₂_prime] at hq_r₂
              have h15M : 15820312 * (radical n) ^ 8 < n ^ 5 := by
                rcases lt_or_gt_of_ne hne12 with hlt | hgt
                · exact (odd_perfect_case_C2_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
                    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2).2
                · exact (odd_perfect_case_C2_dichotomy_v4 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
                    hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1).2
              have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
                lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2621440 ≤ 15820312)) h15M
              exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩
  · exact h1_and_alpha5_2pow21_v4 hodd hperf P (Or.inl hα5)

/-! ### Block 5 — Even perfect numbers (`33550336 < n`), `2^21` optimality, LP certificates & anti-*spoof* filter -/

private theorem even_perfect_decomp_v4c (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧
      σ 1 M = M + 1 ∧ radical n ≤ 2 * M := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  set k : ℕ := n.factorization 2
  have hk_ge1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2_dvd_n
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m : ℕ := n / 2 ^ k
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hp
  have h2_ndvd_m : ¬ (2 ∣ m) := by
    intro hdiv
    have h2k1 : 2 ^ (k + 1) ∣ n := by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']; ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom; omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
  have hcop_M : Nat.Coprime M (2 ^ (k + 1)) := hM_odd.coprime_two_right.pow_right (k + 1)
  have hM_dvd_m : M ∣ m := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3; omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]; ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  have hrad_le : radical n ≤ 2 * M := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    have h4 : radical n ≤ 2 * m := by rw [hn_eq]; exact le_trans h1 (Nat.mul_le_mul h2 h3)
    rwa [hm_eq_M] at h4
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm, hrad_le⟩

private theorem sigma_gt_succ_of_proper_dvd_v4c {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
    M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]; ring
  omega

/-- **[Block 5 — Thm 1]**: Inequality `2^21 = 2097152 * (radical n)^8 < n^5` for every perfect number
`n > 33550336` (even and odd) and exact dual optimality (`33550336` and `8589869056`). -/
theorem perfect_radical_pow_eight_tight_v4_all_perfect :
    (∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
      2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 <
        (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (∀ n : ℕ, Even n → Nat.Perfect n → 33550336 < n →
      2097152 * (radical n) ^ 8 < n ^ 5) ∧
    (∀ n : ℕ, Nat.Perfect n → 33550336 < n →
      2097152 * (radical n) ^ 8 < n ^ 5) ∧
    (Nat.Perfect 33550336 ∧ radical 33550336 = 16382 ∧
      8195 * (radical 33550336) ^ 8 < 33550336 ^ 5 ∧
      33550336 ^ 5 < 8196 * (radical 33550336) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧ radical 8589869056 = 262142 ∧
      2097200 * (radical 8589869056) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (radical 8589869056) ^ 8 ∧
      2097152 < 2097200 ∧ 2097201 < 4194304) := by
  have hmers :
      ∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
        2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 <
          (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5 := by
    intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_pos : 0 < M := hM_prime.pos
    have hM_lt : M < 2 ^ k := Nat.sub_lt (pow_pos (by decide) k) (by decide)
    have hrad_le : radical (2 ^ (k - 1) * M) ≤ 2 * M := by
      have h1 := radical_mul_le (pow_ne_zero (k - 1) (by decide : 2 ≠ 0)) hM_pos.ne'
      have h2 : radical (2 ^ (k - 1)) ≤ 2 :=
        le_trans (radical_pow_le (k - 1)) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
      have h3 : radical M ≤ M := Nat.le_of_dvd hM_pos (radical_dvd_self hM_pos.ne').1
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hrad8 : (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 8 * M ^ 8 := by
      calc (radical (2 ^ (k - 1) * M)) ^ 8 ≤ (2 * M) ^ 8 := Nat.pow_le_pow_left hrad_le 8
        _ = 2 ^ 8 * M ^ 8 := by ring
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      calc M ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
        _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hexp : 2 ^ (29 + 3 * k) ≤ 2 ^ (5 * (k - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 21 * (2 ^ 8 * M ^ 8) :=
          Nat.mul_le_mul_left 2097152 hrad8
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 := Nat.mul_le_mul_right _ hexp
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm 5 (k - 1)]
  have heven_branch :
      ∀ n : ℕ, Even n → Nat.Perfect n → 33550336 < n →
        2097152 * (radical n) ^ 8 < n ^ 5 := by
    intro n hev hperf h33
    obtain ⟨k, M, _, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_v4c n hev hperf
    have hk_ge16 : 16 ≤ k := by
      by_contra hlt16
      by_cases hk12 : k ≤ 12
      · have h2k : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hk12
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 33550336 := by
          calc n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 12 * (2 ^ 13 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 33550336 := by norm_num
        omega
      · have hk_cases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have hM : M = 16383 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 16383) (d := 3)
            (by decide) (by norm_num) ⟨5461, by norm_num⟩
          omega
        · have hM : M = 32767 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 32767) (d := 7)
            (by decide) (by norm_num) ⟨4681, by norm_num⟩
          omega
        · have hM : M = 65535 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 65535) (d := 3)
            (by decide) (by norm_num) ⟨21845, by norm_num⟩
          omega
    have hM_pos : 0 < M := by
      have : 2 ^ 17 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hM_lt : M < 2 ^ (k + 1) := by omega
    have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm (k + 1) 3] at h
    have hexp_le : 29 + 3 * (k + 1) ≤ 5 * k := by omega
    have h221 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
    calc 2097152 * (radical n) ^ 8 = 2 ^ 21 * (radical n) ^ 8 := by rw [h221]
      _ ≤ 2 ^ 21 * (2 * M) ^ 8 := Nat.mul_le_mul_left (2 ^ 21) (Nat.pow_le_pow_left hrad_le 8)
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * k) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
      _ = n ^ 5 := by rw [← hn_eq]
  have hall_branch :
      ∀ n : ℕ, Nat.Perfect n → 33550336 < n →
        2097152 * (radical n) ^ 8 < n ^ 5 := by
    intro n hperf h33
    rcases Nat.even_or_odd n with hev | hod
    · exact heven_branch n hev hperf h33
    · exact (odd_perfect_radical_pow_eight_tight_v4 n hod hperf).2
  have hmers_perf :
      ∀ k : ℕ, Nat.Prime (2 ^ (k + 1) - 1) → Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
    intro k hM
    set M := 2 ^ (k + 1) - 1
    have hM_pos : 0 < M := hM.pos
    have hσ2 : σ 1 (2 ^ k) = M := by
      have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
      simp only [Nat.reduceSub, one_mul] at h
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      omega
    have hM_odd : Odd M := by
      refine ⟨2 ^ k - 1, ?_⟩
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega
    have hcop : Nat.Coprime (2 ^ k) M := hM_odd.coprime_two_right.symm.pow_left k
    have hσM : σ 1 M = M + 1 := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
        Nat.Prime.sum_properDivisors hM, add_comm]
    have hσn : σ 1 (2 ^ k * M) = 2 * (2 ^ k * M) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσ2, hσM]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [show M + 1 = 2 ^ (k + 1) by omega, hpow]; ring
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul
      (Nat.mul_pos (pow_pos (by decide) k) hM_pos)).mpr (by rwa [← sigma_one_apply])
  refine ⟨hmers, heven_branch, hall_branch, ?_, ?_⟩
  · have h8191 : Nat.Prime (2 ^ (12 + 1) - 1) := by norm_num
    have hperf33 : Nat.Perfect 33550336 := by
      have h := hmers_perf 12 h8191
      rwa [show 2 ^ 12 * (2 ^ (12 + 1) - 1) = 33550336 by norm_num] at h
    have h33_eq : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
    have h8191p : Nat.Prime 8191 := by norm_num
    have hrad33 : radical 33550336 = 16382 := by
      unfold radical
      have hpf : (33550336 : ℕ).primeFactors = {2, 8191} := by
        rw [h33_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h8191p.primeFactors]
        ext x; simp
      rw [hpf]; norm_num
    refine ⟨hperf33, hrad33, ?_, ?_⟩ <;> (rw [hrad33]; norm_num)
  · have h131071 : Nat.Prime (2 ^ (16 + 1) - 1) := by norm_num
    have hperf85 : Nat.Perfect 8589869056 := by
      have h := hmers_perf 16 h131071
      rwa [show 2 ^ 16 * (2 ^ (16 + 1) - 1) = 8589869056 by norm_num] at h
    have h85_eq : (8589869056 : ℕ) = 2 ^ 16 * 131071 := by norm_num
    have h131071p : Nat.Prime 131071 := by norm_num
    have hrad85 : radical 8589869056 = 262142 := by
      unfold radical
      have hpf : (8589869056 : ℕ).primeFactors = {2, 131071} := by
        rw [h85_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h131071p.primeFactors]
        ext x; simp
      rw [hpf]; norm_num
    refine ⟨hperf85, hrad85, ?_, ?_, by norm_num, by norm_num⟩ <;> (rw [hrad85]; norm_num)

/-- **[Block 5 — Thm 2]**: Exact primal & dual LP certificates in `ℚ` breaking the `H2a` wall at
`31/50` (`6` cases) and quantifying the simple `C1/C2` wall at `5/8` vs. the single lever (`123/200 < 31/50 < 5/8`). -/
theorem klurman_v4_lp_wall_and_h2a_broken_certificates :
    (∀ xp xq xr xt xrad : ℚ,
      let M0 := xp + 2 * xq + 4 * xr + 2 * xt
      let W2 := 2 * xrad + 2 * xr - xp
      let W3 := xp - 2 * xq
      let W4 := xq - 4 * xr
      let W4t := xq - 2 * xt
      (5 * M0 + 23 * W2 + 21 * W4 + 5 * W4t + 18 * (xp + xr - 2 * xq) = 46 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xr - 2 * xq ≤ 0 → xrad ≤ 28 / 46)) ∧
      (6 * M0 + 25 * W2 + 19 * W3 + 20 * W4 + 6 * (xq + xr - 2 * xt) = 50 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → xq + xr - 2 * xt ≤ 0 → xrad ≤ 31 / 50)) ∧
      (25 * W2 + 19 * W3 + 20 * W4 + 6 * W4t + 6 * (xp + 2 * xq + 5 * xr + 2 * xt) = 50 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 5 * xr + 2 * xt ≤ 1 → xrad ≤ 31 / 50)) ∧
      (4 * M0 + 22 * W2 + 15 * W4 + 13 * W4t + 18 * (xp + xt - 2 * xq) = 44 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xt - 2 * xq ≤ 0 → xrad ≤ 26 / 44)) ∧
      (5 * M0 + 26 * W2 + 21 * W3 + 14 * W4t + 18 * (xq + xt - 4 * xr) = 52 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4t ≤ 0 → xq + xt - 4 * xr ≤ 0 → xrad ≤ 31 / 52)) ∧
      (26 * W2 + 20 * W3 + 19 * W4 + 9 * W4t + 6 * (xp + 2 * xq + 4 * xr + 3 * xt) = 52 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 4 * xr + 3 * xt ≤ 1 → xrad ≤ 32 / 52))) ∧
    ((28 : ℚ) / 46 ≤ 31 / 50 ∧ (26 : ℚ) / 44 ≤ 31 / 50 ∧
      (31 : ℚ) / 52 ≤ 31 / 50 ∧ (32 : ℚ) / 52 ≤ 31 / 50) ∧
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ xr ∧ 2 * xq + 2 * xr + 2 * xp ≤ 1 ∧
        3 * xp ≤ 1 ∧ xq + xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧ xrad = 5 / 8) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 100 ≤ xk → xrad ≤ 31 / 50) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 50 ≤ xk → xrad ≤ 123 / 200) ∧
     (((4 : ℚ) * (49 / 50) + 1) / 8 = 123 / 200 ∧
      (123 : ℚ) / 200 < 31 / 50 ∧ (31 : ℚ) / 50 < 5 / 8)) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro xp xq xr xt xrad M0 W2 W3 W4 W4t
    refine ⟨⟨by dsimp only [M0, W2, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W3, W4]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W3, W4] at *; linarith⟩,
      ⟨by dsimp only [W2, W3, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [W2, W3, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W3, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W3, W4t] at *; linarith⟩,
      ⟨by dsimp only [W2, W3, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [W2, W3, W4, W4t] at *; linarith⟩⟩
  · intro xp xq xr xrad h1 h2 h3 h4; linarith
  · exact ⟨1 / 4, 3 / 8, 1 / 8, 1 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro xk xrad h1 h2; linarith
  · intro xk xrad h1 h2; linarith
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- **[Block 5 — Thm 3]**: Complete `O(1)` V4 anti-*spoof* filter on `descartesSpoof`
(`198585576189`, `rad = 3480477`, gap `> 146×` on `2^21` and `rad^50 < N^31 < F^50`). -/
theorem descartesSpoof_radical_regime_tight_v4_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (1048576 * N ^ 5 < F ^ 8 ∧ N ^ 5 < 2097152 * F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
    (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧
      146 * N ^ 5 < 2097152 * (radical N) ^ 8 ∧ N ^ 5 < 2621440 * (radical N) ^ 8) ∧
    ((radical N) ^ 50 < N ^ 31) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_true_radical_eq_and_not_perfect.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h104_F : 1048576 * N ^ 5 < F ^ 8 := by
    have hcore : 1048576 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc 1048576 * N ^ 5 = (a ^ 8 * b ^ 5) * (1048576 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have h209_F : N ^ 5 < 2097152 * F ^ 8 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 1048576))
      (lt_of_lt_of_le h104_F (Nat.le_mul_of_pos_left _ (by decide : 0 < 2097152)))
  have h50_F : N ^ 31 < F ^ 50 := by
    have hcore : a ^ 12 < b ^ 19 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 50 * b ^ 31 := by dsimp only [a, b]; positivity
    calc N ^ 31 = (a ^ 50 * b ^ 31) * a ^ 12 := by rw [hN]; ring
      _ < (a ^ 50 * b ^ 31) * b ^ 19 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 50 := by rw [hF]; ring
  have h16384_N_viol : N ^ 5 < 16384 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 5 < (199 * 10 ^ 9) ^ 5 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (199 * 10 ^ 9) ^ 5 < 16384 * (348 * 10 ^ 4) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 199 ^ 5 * 10 ^ 13 < 16384 * 348 ^ 8 := by norm_num
      calc 199 ^ 5 * 10 ^ (9 * 5) = (199 ^ 5 * 10 ^ 13) * 10 ^ 32 := by ring
        _ < (16384 * 348 ^ 8) * 10 ^ 32 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 16384 * (348 ^ 8 * 10 ^ (4 * 8)) := by ring
    have h3 : 16384 * (348 * 10 ^ 4) ^ 8 < 16384 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h146_N_viol : 146 * N ^ 5 < 2097152 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 146 * 198585576189 ^ 5 < 146 * (1986 * 10 ^ 8) ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by decide)
    have h2 : 146 * (1986 * 10 ^ 8) ^ 5 < 2097152 * (34804 * 10 ^ 2) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 146 * 1986 ^ 5 * 10 ^ 24 < 2097152 * 34804 ^ 8 := by norm_num
      calc 146 * (1986 ^ 5 * 10 ^ (8 * 5)) = (146 * 1986 ^ 5 * 10 ^ 24) * 10 ^ 16 := by ring
        _ < (2097152 * 34804 ^ 8) * 10 ^ 16 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 2097152 * (34804 ^ 8 * 10 ^ (2 * 8)) := by ring
    have h3 : 2097152 * (34804 * 10 ^ 2) ^ 8 < 2097152 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h262_N_viol : N ^ 5 < 2621440 * (radical N) ^ 8 :=
    lt_of_lt_of_le h16384_N_viol (Nat.mul_le_mul_right _ (by decide))
  have h50_N_pass : (radical N) ^ 50 < N ^ 31 := by
    rw [hradN, hN_val]
    have h1 : 3480477 ^ 50 < (35 * 10 ^ 5) ^ 50 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (35 * 10 ^ 5) ^ 50 < (198 * 10 ^ 9) ^ 31 := by
      rw [mul_pow, mul_pow]
      have hc : 35 ^ 50 < 198 ^ 31 * 10 ^ 29 := by norm_num
      have h10 : 10 ^ 29 * (10 ^ 5) ^ 50 = (10 ^ 9) ^ 31 := by rw [← pow_mul, ← pow_mul, ← pow_add]
      calc 35 ^ 50 * (10 ^ 5) ^ 50 < (198 ^ 31 * 10 ^ 29) * (10 ^ 5) ^ 50 :=
            Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 31 * (10 ^ 29 * (10 ^ 5) ^ 50) := by rw [mul_assoc]
        _ = 198 ^ 31 * (10 ^ 9) ^ 31 := by rw [h10]
    have h3 : (198 * 10 ^ 9) ^ 31 < 198585576189 ^ 31 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨h104_F, h209_F, h50_F⟩, ⟨hradN, h16384_N_viol, h146_N_viol, h262_N_viol⟩, h50_N_pass⟩

/-! ### Block 6 — Direct named classical corollaries: Luca–Pomerance (2010) & Klurman (2016) -/

/-- **Klurman's theorem (2016), odd case**: every odd perfect number satisfies
`rad(n) ^ 14 < n ^ 9` (immediate corollary of `odd_perfect_radical_pow_eight_tight_v4`). -/
theorem klurman_odd_perfect_radical_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 14 < n ^ 9 := by
  have h8 : (radical n) ^ 8 < n ^ 5 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2621440))
      (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
  have h56 : ((radical n) ^ 14) ^ 4 < (n ^ 9) ^ 4 := by
    calc ((radical n) ^ 14) ^ 4 = ((radical n) ^ 8) ^ 7 := by ring
      _ < (n ^ 5) ^ 7 := Nat.pow_lt_pow_left h8 (by decide : 7 ≠ 0)
      _ = n ^ 35 := by rw [← pow_mul]
      _ ≤ n ^ 36 := Nat.pow_le_pow_right hperf.2 (by decide)
      _ = (n ^ 9) ^ 4 := by ring
  exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h56

/-- **Klurman's theorem (2016), all perfect numbers**: every perfect number (even or odd)
satisfies `rad(n) ^ 14 < 2 ^ 14 * n ^ 9`. -/
theorem klurman_perfect_radical_bound (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 14 < 2 ^ 14 * n ^ 9 := by
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases h12 : 12 ≤ n
    · have h2 := even_perfect_radical_sq_lt_eight_mul n hev hperf
      have h128 : 2 ^ 7 ≤ n ^ 2 := by
        calc 2 ^ 7 = 128 := by norm_num
          _ ≤ 12 ^ 2 := by norm_num
          _ ≤ n ^ 2 := Nat.pow_le_pow_left h12 2
      calc (radical n) ^ 14 = ((radical n) ^ 2) ^ 7 := by ring
        _ < (8 * n) ^ 7 := Nat.pow_lt_pow_left h2 (by decide : 7 ≠ 0)
        _ = 2 ^ 14 * (2 ^ 7 * n ^ 7) := by ring
        _ ≤ 2 ^ 14 * (n ^ 2 * n ^ 7) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h128)
        _ = 2 ^ 14 * n ^ 9 := by ring
    · have hpos := hperf.2
      interval_cases n
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · have hle : radical 6 ≤ 6 := Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1
        calc (radical 6) ^ 14 ≤ 6 ^ 14 := Nat.pow_le_pow_left hle 14
          _ < 2 ^ 14 * 6 ^ 9 := by norm_num
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
  · exact lt_of_lt_of_le (klurman_odd_perfect_radical_bound n hodd hperf)
      (Nat.le_mul_of_pos_left _ (by positivity))

/-- **Luca–Pomerance theorem (2010), odd case**: every odd perfect number satisfies
`rad(n) ^ 26 < n ^ 17` (immediate corollary of `odd_perfect_radical_pow_eight_tight_v4`). -/
theorem luca_pomerance_odd_perfect_radical_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 26 < n ^ 17 := by
  have h8 : (radical n) ^ 8 < n ^ 5 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2621440))
      (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
  have h104 : ((radical n) ^ 26) ^ 4 < (n ^ 17) ^ 4 := by
    calc ((radical n) ^ 26) ^ 4 = ((radical n) ^ 8) ^ 13 := by ring
      _ < (n ^ 5) ^ 13 := Nat.pow_lt_pow_left h8 (by decide : 13 ≠ 0)
      _ = n ^ 65 := by rw [← pow_mul]
      _ ≤ n ^ 68 := Nat.pow_le_pow_right hperf.2 (by decide)
      _ = (n ^ 17) ^ 4 := by ring
  exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h104

/-- **Luca–Pomerance theorem (2010), all perfect numbers**: every perfect number (even or odd)
satisfies `rad(n) ^ 26 < 2 ^ 26 * n ^ 17` (i.e. `rad(n) < 2 * n ^ (17 / 26)`). -/
theorem luca_pomerance_perfect_radical_bound (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 26 < 2 ^ 26 * n ^ 17 := by
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases h12 : 12 ≤ n
    · have h2 := even_perfect_radical_sq_lt_eight_mul n hev hperf
      have h8192 : 2 ^ 13 ≤ n ^ 4 := by
        calc 2 ^ 13 = 8192 := by norm_num
          _ ≤ 12 ^ 4 := by norm_num
          _ ≤ n ^ 4 := Nat.pow_le_pow_left h12 4
      calc (radical n) ^ 26 = ((radical n) ^ 2) ^ 13 := by ring
        _ < (8 * n) ^ 13 := Nat.pow_lt_pow_left h2 (by decide : 13 ≠ 0)
        _ = 2 ^ 26 * (2 ^ 13 * n ^ 13) := by ring
        _ ≤ 2 ^ 26 * (n ^ 4 * n ^ 13) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h8192)
        _ = 2 ^ 26 * n ^ 17 := by ring
    · have hpos := hperf.2
      interval_cases n
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · have hle : radical 6 ≤ 6 := Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1
        calc (radical 6) ^ 26 ≤ 6 ^ 26 := Nat.pow_le_pow_left hle 26
          _ < 2 ^ 26 * 6 ^ 17 := by norm_num
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
      · exact absurd ((Nat.perfect_iff_sum_properDivisors (by decide)).mp hperf) (by decide)
      · exact absurd hev (by decide)
  · exact lt_of_lt_of_le (luca_pomerance_odd_perfect_radical_bound n hodd hperf)
      (Nat.le_mul_of_pos_left _ (by positivity))

end Strategy.Proofs

end
