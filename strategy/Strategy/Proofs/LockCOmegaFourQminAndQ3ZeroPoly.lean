module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockCAlphaOneStrata
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaFourZeroPolyHirzebruch
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C (`ω(d) = 4`, `q₀ = q₃` & `q₀ = q_min`) — Zero-`Poly` Deep Closures

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global instances [`IMP-06`], strictly anti-`IMP-12`, zero warnings):

1. `phi3_reciprocal_no_sq_dvd_pure_nat` (**100% unconditional**, pure `ℕ`):
   for all primes `q₃ < q₄`, `¬ (q₄ ∣ q₃ ^ 2 + q₃ + 1 ∧ q₃ ^ 2 ∣ q₄ ^ 2 + q₄ + 1)`.
2. `lock_c_omega_four_q3_e0_ge11_zero_poly_of_abc` (`EffectiveABC` alone, zero `hTV`, zero `Poly`):
   complete closure of `ω(d) = 4, q₀ = q₃, 11 ≤ e₀` (`94 * 998 - 291 ^ 2 = 9131 > 0`).
3. `lock_c_omega_four_q3_e0_ge6_zero_poly_of_hirzebruch_vojta` (`EffectiveABC + hTV`, zero `Poly`):
   complete closure of `ω(d) = 4, q₀ = q₃, 6 ≤ e₀` across all `g ≥ 1` (`11 ≤ e₀` via Thm 2;
   `e₀ ∈ {9, 10}` direct at `N = 48`; `e₀ ∈ {6, 7, 8}` at `N = 384` + Nielsen `∑ e_i ≤ 25`).
4. `lock_c_omega_four_qmin_e3_two_and_nonrecip_zero_poly_abc` (`EffectiveABC` alone, zero `Poly`):
   for `q₀ = q₁ < q₂ < q₃ < q₄`, closes `(e₃ = 2 ∧ 3 ≤ e₂)`, `(e₃ = 1 ∧ ¬ q₄ ∣ σ(q₃²) ∧ 3 ≤ e₂)`,
   and `(e₃ = 1 ∧ ¬ q₃ ∣ σ(q₄²) ∧ 2 ≤ e₂)`.
5. `lock_c_omega_four_qmin_recip_q1_3_or_ndvd_total_zero_poly_abc` (`EffectiveABC` alone, zero `Poly`):
   100% total closure of `q₀ = q₁ < q₂ < q₃ < q₄, e₃ = e₄ = 1, q₄ ∣ σ(q₃²), q₃ ∣ σ(q₄²)` whenever
   `q₁ = 3 ∨ (¬ (q₁ ∣ σ(q₃²)) ∧ ¬ (q₁ ∣ σ(q₄²)))` (in particular all `q₁ = 3` and all `q₁ % 3 = 2`),
   annihilating the `(0, 0, 1/2, 1/2)` surviving ray.
6. `descartes_and_voight_omega4_qmin_q3_filter`: anti-spoof & pure-`ℕ` margin certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Radical, ABC, Elimination & LTE Helpers (`_lc4q`) -/

private theorem m_pos_lc4q {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc4q {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_odd_lc4q {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact dvd_mul_of_dvd_right hd_m2 _
  rcases Nat.even_or_odd P.index with he | ho
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hd_n))
  · exact ho

private theorem radical_pos_lc4q (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc4q {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    exact Nat.prod_primeFactors_dvd M
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem prime_mem_m_of_mem_index_lc4q {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc4q P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc4q P).ne').mp hqm⟩

private theorem sigma_prime_pow_dvd_index_of_ne_lc4q
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q (prime_mem_m_of_mem_index_lc4q P hq_d).1 hne

private theorem omega_four_of_pf_lc4q {n q₁ q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄}) : omega P.index = 4 := by
  unfold omega
  rw [hpf,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
    Finset.card_singleton]

private theorem rad_div_eq_mul3_of_pf4_lc4q {n a b c d : ℕ} (P : OddPerfectParams n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpf : P.index.primeFactors = {a, b, c, d}) :
    radical P.index = a * b * c * d ∧ radical P.index / a = b * c * d := by
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hrad : radical P.index = a * (b * c * d) := by
    unfold radical
    rw [hpf,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hcd),
      Finset.prod_singleton, mul_assoc]
  exact ⟨by rw [hrad]; ring, by rw [hrad, Nat.mul_div_cancel_left _ ha_p.pos]⟩

private theorem real_le_pow_lc4q {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private theorem pow_mul_pow_eq_lc4q {x : ℝ} {a b c : ℕ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

private theorem pow_pow_eq_lc4q {x : ℝ} {a b c : ℕ} (h : a * b = c) :
    (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

private theorem mul3_lt_mul_sq_left_lc4q {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) : ((a * b * c : ℕ) : ℝ) < (b : ℝ) ^ 2 * (c : ℝ) := by
  have h : a * b * c < b ^ 2 * c := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hb) hc
  exact_mod_cast h

private theorem mul3_lt_left_sq_right_lc4q {a b c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hbc : b < c) : (a : ℝ) * (b : ℝ) * (c : ℝ) < (a : ℝ) * (c : ℝ) ^ 2 := by
  have h : a * b * c < a * c ^ 2 := by
    rw [sq, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbc ha) hc
  exact_mod_cast h

private theorem mul3_lt_sq_mid_right_lc4q {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) : (a : ℝ) * (b : ℝ) * (c : ℝ) < (b : ℝ) ^ 2 * (c : ℝ) := by
  have h : a * b * c < b ^ 2 * c := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hb) hc
  exact_mod_cast h

private theorem mul3_lt_replace_first_lc4q {a b c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hab : a < b) : ((a * c * d : ℕ) : ℝ) < (b : ℝ) * (c : ℝ) * (d : ℝ) := by
  have h : a * c * d < b * c * d :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hc) hd
  exact_mod_cast h

private def nielBound_lc4q (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_lc4q {a b : ℕ} (h : a ≤ b) :
    nielBound_lc4q a ≤ nielBound_lc4q b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem niel_bound_of_sum_le_lc4q
    {n q₀ E : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hsum : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ E) :
    n < nielBound_lc4q (2 * E + 2) := by
  obtain ⟨_, hΩ_le, hn_lt⟩ :=
    alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
  have hΩ_bd : bigOmega P.index + 2 ≤ 2 * E + 2 := by omega
  exact lt_of_lt_of_le hn_lt (nielBound_mono_lc4q hΩ_bd)

private theorem sum_pf4_lc4q {n q₁ q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄}) :
    ∑ q ∈ P.index.primeFactors, P.m.factorization q =
      P.m.factorization q₁ + P.m.factorization q₂ + P.m.factorization q₃ + P.m.factorization q₄ := by
  rw [hpf,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton]
  ring

private theorem abc_nat_pow_lc4q (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc4q (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem abc_sigma_prime_pow_rad_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lc4q (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc4q K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
    (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad_le (by omega)
  have hcomb : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) <
      (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by
    have hL : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) =
        ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := by
      rw [← pow_add, Nat.cast_pow, ← pow_mul]
      congr 1
      have hge2 : 2 ≤ (2 * e - 1) * N := le_trans (by omega : 2 ≤ 1 * N) (Nat.mul_le_mul_right N (by omega))
      have hmul : (2 * e - 1) * N + 2 * N = (2 * e + 1) * N := by
        zify [show 1 ≤ 2 * e by omega]; ring
      omega
    have hR : ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) = (M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2) := by
      push_cast; rw [mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring, mul_comm]
    calc (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2)
        = ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := hL
      _ < K (1 / (N : ℝ)) ^ N * ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) := habc
      _ = K (1 / (N : ℝ)) ^ N * ((M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2)) := by rw [hR]
      _ = (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem abc_nongen_erase_rad_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    (q : ℝ) ^ ((2 * P.m.factorization q - 1) * N - 2) <
      K (1 / (N : ℝ)) ^ N * ((radical P.index / q : ℕ) : ℝ) ^ (N + 1) := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_d
  have hq_dvd_rad : q ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq_d
  have hrad_eq : q * (radical P.index / q) = radical P.index := Nat.mul_div_cancel' hq_dvd_rad
  have hR_pos : 0 < radical P.index / q :=
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4q P.index) hq_dvd_rad) hq_p.pos
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4q hodd hperf P hα1 hq₀_m hp_dvd hq_d hne
  exact abc_sigma_prime_pow_rad_lc4q K hABC N hN q (P.m.factorization q) (radical P.index / q)
    hq_p (prime_mem_m_of_mem_index_lc4q P hq_d).2 hR_pos fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * P.m.factorization q)
      have hr_ne : r ≠ q := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lc4q P).ne'⟩
      have hr_rad : r ∣ q * (radical P.index / q) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrd
      exact ((Nat.coprime_primes hr hq_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad

private theorem elim_g_abc96_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : 3 ≤ P.m.factorization q₀) :
    (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) <
      K (1 / 96) ^ 288 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 291 := by
  set e₀ := P.m.factorization q₀
  set R' := radical P.index / q₀
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    (1 / 96) (by norm_num)
  dsimp only at hu
  have h96 := pow_lt_pow_left₀ hu (by positivity) (by omega : 96 ≠ 0)
  have hL : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ 96 =
      (q₀ : ℝ) ^ (188 * e₀ - 488) * (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg (fun k : ℕ ↦ (q₀ : ℝ) ^ k) (by omega)
  have hR_R' : ((R' : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96))) ^ 96 = (R' : ℝ) ^ 291 := by
    rw [← Real.rpow_natCast _ 96, ← Real.rpow_mul (Nat.cast_nonneg R')]
    have h1 : ((3 : ℝ) + 3 * (1 / 96)) * (96 : ℕ) = ((291 : ℕ) : ℝ) := by norm_num
    rw [h1, Real.rpow_natCast]
  have hR_q0 : ((q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) ^ 96 =
      (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [← Real.rpow_natCast _ 96, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
    have hexp : (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) * (96 : ℕ) =
        ((196 * e₀ + 680 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hR : (K (1 / 96) ^ 3 * (R' : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
      (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) ^ 96 =
      (K (1 / 96) ^ 288 * (R' : ℝ) ^ 291) * (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [mul_pow, mul_pow, ← pow_mul, show 3 * 96 = 288 by decide, hR_R', hR_q0]
  rw [hL, hR] at h96
  exact lt_of_mul_lt_mul_right h96 (by positivity)

private theorem elim_two_pow_lc4q {x y C₁ C₂ : ℝ} {a b c d m : ℕ}
    (hx : 1 ≤ x) (hy : 0 < y) (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (heq : m + b * d = a * c)
    (h1 : x ^ a < C₁ * y ^ b)
    (h2 : y ^ c < C₂ * x ^ d) :
    x < C₁ ^ c * C₂ ^ b := by
  have hx0 : 0 < x := by linarith
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hx0.le a) (by omega : c ≠ 0)
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hy.le c) (by omega : b ≠ 0)
  have hcomb : x ^ m * x ^ (b * d) < (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by
    calc x ^ m * x ^ (b * d) = (x ^ a) ^ c := by rw [← pow_add, heq, pow_mul]
      _ < (C₁ * y ^ b) ^ c := hp1
      _ = C₁ ^ c * (y ^ c) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b c]
      _ < C₁ ^ c * (C₂ * x ^ d) ^ b := mul_lt_mul_of_pos_left hp2 (pow_pos hC₁ c)
      _ = (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by rw [mul_pow, ← pow_mul, mul_comm d b, mul_assoc]
  exact lt_of_le_of_lt (real_le_pow_lc4q hx hm) (lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _))

private theorem subst_pow_lc4q {x y z C₁ C₂ : ℝ} {a b c d e f m : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (heq : m + c * e = a * d)
    (h1 : x ^ a < C₁ * y ^ b * z ^ c)
    (h2 : z ^ d < C₂ * x ^ e * y ^ f) :
    x ^ m < C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f) := by
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hx.le a) (by omega : d ≠ 0)
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hz.le d) (by omega : c ≠ 0)
  have hcomb : x ^ m * x ^ (c * e) < (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
    have hL : x ^ m * x ^ (c * e) = (x ^ a) ^ d := by rw [← pow_add, heq, pow_mul]
    have hM : (C₁ * y ^ b * z ^ c) ^ d = C₁ ^ d * y ^ (b * d) * (z ^ d) ^ c := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c d]
    have hR : C₁ ^ d * y ^ (b * d) * (C₂ * x ^ e * y ^ f) ^ c =
        (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc C₁ ^ d * y ^ (b * d) * (C₂ ^ c * x ^ (e * c) * y ^ (f * c))
          = (C₁ ^ d * C₂ ^ c * (y ^ (b * d) * y ^ (f * c))) * x ^ (e * c) := by ring
        _ = (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
            rw [← pow_add, mul_comm f c, mul_comm e c]
    calc x ^ m * x ^ (c * e) = (x ^ a) ^ d := hL
      _ < (C₁ * y ^ b * z ^ c) ^ d := hp1
      _ = C₁ ^ d * y ^ (b * d) * (z ^ d) ^ c := hM
      _ < C₁ ^ d * y ^ (b * d) * (C₂ * x ^ e * y ^ f) ^ c :=
          mul_lt_mul_of_pos_left hp2 (mul_pos (pow_pos hC₁ d) (pow_pos hy (b * d)))
      _ = (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := hR
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg hx.le _)

/-! ### Block 1 — Unconditional Reciprocal `Φ₃` Kill (`phi3_reciprocal_no_sq_dvd_pure_nat`) -/

private theorem phi3_small_check_lc4q :
    ∀ q₃ ∈ Finset.range 51, q₃.Prime →
      ∀ A ∈ Finset.Ico 1 q₃, ¬ (q₃ ^ 2 ∣ A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1) := by
  decide

/-- **Theorem 1 (100% Unconditional Reciprocal `Φ₃` Square-Divisibility Kill, Pure `ℕ`)**:
For EVERY pair of primes `q₃ < q₄`, it is impossible that simultaneously
`q₄ ∣ q₃ ^ 2 + q₃ + 1` and `q₃ ^ 2 ∣ q₄ ^ 2 + q₄ + 1`. -/
theorem phi3_reciprocal_no_sq_dvd_pure_nat (q₃ q₄ : ℕ) (hq₃ : q₃.Prime) (hq₄ : q₄.Prime)
    (hlt : q₃ < q₄) :
    ¬ (q₄ ∣ q₃ ^ 2 + q₃ + 1 ∧ q₃ ^ 2 ∣ q₄ ^ 2 + q₄ + 1) := by
  rintro ⟨hd4, hd3⟩
  have hodd4 : Odd (q₄ ^ 2 + q₄ + 1) := by
    rcases Nat.even_or_odd q₄ with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
  have hq3_ne2 : q₃ ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ q₄ ^ 2 + q₄ + 1 := dvd_trans (by decide : 2 ∣ 2 ^ 2) hd3
    exact (Nat.not_even_iff_odd.mpr hodd4) (even_iff_two_dvd.mpr h2dvd)
  have hq3_ge3 : 3 ≤ q₃ := by have := hq₃.two_le; omega
  have hq4_ge : q₃ + 2 ≤ q₄ := by
    have hodd3 : Odd q₃ := hq₃.odd_of_ne_two hq3_ne2
    have hodd4p : Odd q₄ := hq₄.odd_of_ne_two (by omega)
    rcases hodd3 with ⟨a, ha⟩; rcases hodd4p with ⟨b, hb⟩; omega
  obtain ⟨A, hA_eq⟩ := hd4
  have hAq4 : A * q₄ = q₃ ^ 2 + q₃ + 1 := by linarith
  have hA_pos : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp only [zero_mul] at hAq4; omega
    · exact hpos
  have hA_lt : A < q₃ := by
    have hmul : A * q₄ < q₃ * q₄ := by
      rw [hAq4]
      have h1 : q₃ * (q₃ + 2) ≤ q₃ * q₄ := Nat.mul_le_mul_left q₃ hq4_ge
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hid : A ^ 2 * (q₄ ^ 2 + q₄ + 1) =
      q₃ ^ 2 * (q₃ ^ 2 + 2 * q₃ + 3 + A) + (A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1) := by
    calc A ^ 2 * (q₄ ^ 2 + q₄ + 1)
        = (A * q₄) ^ 2 + A * (A * q₄) + A ^ 2 := by ring
      _ = (q₃ ^ 2 + q₃ + 1) ^ 2 + A * (q₃ ^ 2 + q₃ + 1) + A ^ 2 := by rw [hAq4]
      _ = q₃ ^ 2 * (q₃ ^ 2 + 2 * q₃ + 3 + A) + (A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1) := by ring
  have hdvd_rem : q₃ ^ 2 ∣ A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1 := by
    have hL : q₃ ^ 2 ∣ A ^ 2 * (q₄ ^ 2 + q₄ + 1) := dvd_mul_of_dvd_right hd3 _
    rw [hid] at hL
    exact (Nat.dvd_add_right ⟨q₃ ^ 2 + 2 * q₃ + 3 + A, rfl⟩).mp hL
  by_cases hsmall : q₃ < 51
  · exact phi3_small_check_lc4q q₃ (Finset.mem_range.mpr hsmall) hq₃ A
      (Finset.mem_Ico.mpr ⟨hA_pos, hA_lt⟩) hdvd_rem
  · have hq3_ge51 : 51 ≤ q₃ := by omega
    obtain ⟨B, hB_eq⟩ := hd3
    have hB_ge2 : 2 ≤ B := by
      have hgt : q₃ ^ 2 * 1 < q₃ ^ 2 * B := by
        rw [mul_one, ← hB_eq]
        have hsq : q₃ ^ 2 < q₄ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        omega
      have h1ltB : 1 < B := Nat.lt_of_mul_lt_mul_left hgt
      omega
    have hB_odd : Odd B := by
      rcases Nat.even_or_odd B with he | ho
      · exfalso
        have h2dvd : 2 ∣ q₄ ^ 2 + q₄ + 1 := by
          rw [hB_eq]; exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
        exact (Nat.not_even_iff_odd.mpr hodd4) (even_iff_two_dvd.mpr h2dvd)
      · exact ho
    have hB_ge3 : 3 ≤ B := by rcases hB_odd with ⟨k, hk⟩; omega
    have h3sq : 3 * q₃ ^ 2 ≤ q₄ ^ 2 + q₄ + 1 := by
      calc 3 * q₃ ^ 2 = q₃ ^ 2 * 3 := by ring
        _ ≤ q₃ ^ 2 * B := Nat.mul_le_mul_left (q₃ ^ 2) hB_ge3
        _ = q₄ ^ 2 + q₄ + 1 := hB_eq.symm
    have h12_lt : 12 * q₃ < 7 * q₄ := by
      have hsq : (12 * q₃) ^ 2 < (7 * q₄) ^ 2 := by
        have hq4_ge52 : 52 ≤ q₄ := by omega
        have hgap : 48 * (q₄ ^ 2 + q₄ + 1) < 49 * q₄ ^ 2 := by nlinarith
        calc (12 * q₃) ^ 2 = 48 * (3 * q₃ ^ 2) := by ring
          _ ≤ 48 * (q₄ ^ 2 + q₄ + 1) := Nat.mul_le_mul_left 48 h3sq
          _ < 49 * q₄ ^ 2 := hgap
          _ = (7 * q₄) ^ 2 := by ring
      nlinarith
    have h12A_le : 12 * A ≤ 7 * q₃ + 7 := by
      have hmul : (12 * A) * q₄ < (7 * q₃ + 7) * q₄ := by
        have h1 : 12 * q₃ + 1 ≤ 7 * q₄ := by omega
        have h2 : (q₃ + 1) * (12 * q₃ + 1) ≤ (q₃ + 1) * (7 * q₄) := Nat.mul_le_mul_left _ h1
        calc (12 * A) * q₄ = 12 * (A * q₄) := by ring
          _ = 12 * (q₃ ^ 2 + q₃ + 1) := by rw [hAq4]
          _ < (q₃ + 1) * (12 * q₃ + 1) := by nlinarith
          _ ≤ (q₃ + 1) * (7 * q₄) := h2
          _ = (7 * q₃ + 7) * q₄ := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
    have hrem_lt : A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1 < q₃ ^ 2 := by
      have h144 : 144 * (A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1) < 144 * q₃ ^ 2 := by
        have hsqA : (12 * A) ^ 2 ≤ (7 * q₃ + 7) ^ 2 := Nat.pow_le_pow_left h12A_le 2
        have hlinA : 12 * (q₃ + 1) * (12 * A) ≤ 12 * (q₃ + 1) * (7 * q₃ + 7) :=
          Nat.mul_le_mul_left _ h12A_le
        have hmargin : 133 * q₃ ^ 2 + 554 * q₃ + 277 < 144 * q₃ ^ 2 := by
          obtain ⟨t, rfl⟩ : ∃ t, q₃ = 51 + t := ⟨q₃ - 51, by omega⟩
          nlinarith
        calc 144 * (A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1)
            = (12 * A) ^ 2 + 12 * (q₃ + 1) * (12 * A) + 144 * (2 * q₃ + 1) := by ring
          _ ≤ (7 * q₃ + 7) ^ 2 + 12 * (q₃ + 1) * (7 * q₃ + 7) + 144 * (2 * q₃ + 1) := by omega
          _ = 133 * q₃ ^ 2 + 554 * q₃ + 277 := by ring
          _ < 144 * q₃ ^ 2 := hmargin
      omega
    have hrem_pos : 0 < A ^ 2 + (q₃ + 1) * A + 2 * q₃ + 1 := by omega
    exact absurd (Nat.le_of_dvd hrem_pos hdvd_rem) (by omega)

/-! ### Block 2 — `ω(d) = 4, q₀ = q₃`: `11 ≤ e₀` (`EffectiveABC` Alone) & `6 ≤ e₀` (`+ hTV`) -/

/-- **Theorem 2 (`ω(d) = 4, q₀ = q₃, 11 ≤ e₀` — `EffectiveABC` ALONE, Zero `hTV`, Zero `Poly`)**:
Eliminating `q₁ * q₂ < q₃ ^ 2` from `alpha_one_universal_two_eq_abc_elim_g` at `N = 96` yields
`q₃ ^ 998 < K(1/96)^288 * q₄ ^ 291`; combining with `q₄ ^ 94 < K(1/96)^96 * q₃ ^ 291` closes
all `11 ≤ e₃` with exact integer margin `94 * 998 - 291 ^ 2 = 9131 > 0`. -/
theorem lock_c_omega_four_q3_e0_ge11_zero_poly_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      11 ≤ P.m.factorization q₃ → n < B := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  let M₃ : ℝ := (K (1 / 96) ^ 288) ^ 94 * (K (1 / 96) ^ 96) ^ 291
  let M₄ : ℝ := K (1 / 96) ^ 96 * M₃ ^ 291
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M₄
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  refine ⟨max B_e4 B_rad, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd he3_11 ↦ ?_⟩
  have hω4 := omega_four_of_pf_lc4q P h12 h23 h34 hpf
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₃ q₄ hα1 hω4 hq₃_m hp_dvd hq₄_d hq4_max h34 he4_2)
      (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4q P hq₄_d).2; omega
  have hrad_4 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne' (lt_trans h23 h34).ne'
    (lt_trans h12 (lt_trans h23 h34)).ne' h23.ne' (lt_trans h12 h23).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_3 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne h23.ne' (lt_trans h12 h23).ne'
    (lt_trans h23 h34).ne' (lt_trans h12 (lt_trans h23 h34)).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hR3_lt : radical P.index / q₃ < q₃ ^ 2 * q₄ := by
    rw [hrad_3.2]
    have h12' : q₂ * q₁ < q₃ * q₃ := Nat.mul_lt_mul'' h23 (lt_trans h12 h23)
    calc q₄ * q₂ * q₁ = q₄ * (q₂ * q₁) := by ring
      _ < q₄ * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left h12' hq₄_p.pos
      _ = q₃ ^ 2 * q₄ := by ring
  have hR4_lt : radical P.index / q₄ < q₃ ^ 3 := by
    rw [hrad_4.2]
    have h12' : q₂ * q₁ < q₃ * q₃ := Nat.mul_lt_mul'' h23 (lt_trans h12 h23)
    calc q₃ * q₂ * q₁ = q₃ * (q₂ * q₁) := by ring
      _ < q₃ * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left h12' hq₃_p.pos
      _ = q₃ ^ 3 := by ring
  have hq3_998 : (q₃ : ℝ) ^ 998 < K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 291 := by
    have hraw := elim_g_abc96_lc4q K hABC hodd hperf P hα1 hq₃_m hp_dvd (by omega)
    have hR3_r : ((radical P.index / q₃ : ℕ) : ℝ) < (q₃ : ℝ) ^ 2 * (q₄ : ℝ) := by exact_mod_cast hR3_lt
    have hcomb : (q₃ : ℝ) ^ 998 * (q₃ : ℝ) ^ 582 < (K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 291) * (q₃ : ℝ) ^ 582 := by
      calc (q₃ : ℝ) ^ 998 * (q₃ : ℝ) ^ 582 = (q₃ : ℝ) ^ 1580 := by ring
        _ ≤ (q₃ : ℝ) ^ (188 * P.m.factorization q₃ - 488) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega)
        _ < K (1 / 96) ^ 288 * ((radical P.index / q₃ : ℕ) : ℝ) ^ 291 := hraw
        _ < K (1 / 96) ^ 288 * ((q₃ : ℝ) ^ 2 * (q₄ : ℝ)) ^ 291 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (Nat.cast_nonneg _) (by omega))
              (pow_pos hK96_pos 288)
        _ = (K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 291) * (q₃ : ℝ) ^ 582 := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq4_94 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by
    have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
    have hR4_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₃ : ℝ) ^ 3 := by exact_mod_cast hR4_lt
    calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 97 := hraw
      _ < K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 3) ^ 97 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR4_r (Nat.cast_nonneg _) (by omega))
            (pow_pos hK96_pos 96)
      _ = K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by rw [← pow_mul]
  have hq3_lt : (q₃ : ℝ) < M₃ := elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le)
    (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 288) (pow_pos hK96_pos 96)
    (by decide) (by decide) (by omega) (by norm_num : 9131 + 291 * 291 = 998 * 94) hq3_998 hq4_94
  have hq4_lt : (q₄ : ℝ) < M₄ :=
    lt_of_le_of_lt (real_le_pow_lc4q (k := 94) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
      (lt_trans hq4_94 (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK96_pos 96)))
  have hq4_nat : q₄ < Q_bd := Nat.cast_lt.mp (lt_trans hq4_lt hQ_bd)
  have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
    rw [hrad_4.1]
    calc q₄ * q₃ * q₂ * q₁ ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq4_nat.le (le_trans h34.le hq4_nat.le))
            (le_trans (lt_trans h23 h34).le hq4_nat.le))
            (le_trans (lt_trans h12 (lt_trans h23 h34)).le hq4_nat.le)
      _ = Q_bd ^ 4 := by ring
  exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_max_right _ _)

private theorem q3_e678_hv4_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (C678 : ℝ) (hC678_pos : 0 < C678)
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₃_m : q₃ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)))
    (he4_1 : P.m.factorization q₄ = 1)
    (hhv : (q₃ : ℝ) ^ ((1919 : ℝ) / 192) ≤ (12 * C678 ^ 2) * ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 3) :
    (q₃ : ℝ) ^ 255649 <
      ((12 * C678 ^ 2) ^ 192) ^ 191 * (K (1 / 384) ^ 384) ^ 288 *
        ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896 ∧
    (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385 := by
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hrad_4 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne' (lt_trans h23 h34).ne'
    (lt_trans h12 (lt_trans h23 h34)).ne' h23.ne' (lt_trans h12 h23).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hq4_382_raw : (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385 := by
    have hraw := abc_nongen_erase_rad_lc4q K hABC 384 (by omega) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
    rw [he4_1, show (2 * 1 - 1) * 384 - 2 = 382 by norm_num, show ((384 : ℕ) : ℝ) = 384 by norm_num,
      hrad_4.2] at hraw
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hraw
  refine ⟨?_, hq4_382_raw⟩
  set C192 : ℝ := (12 * C678 ^ 2) ^ 192
  have hC192_pos : 0 < C192 := by positivity
  have h192 : (q₃ : ℝ) ^ 1919 ≤ C192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 576 * (q₄ : ℝ) ^ 576 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₃) _) hhv 192
    have hL : ((q₃ : ℝ) ^ ((1919 : ℝ) / 192)) ^ 192 = (q₃ : ℝ) ^ 1919 := by
      rw [← Real.rpow_natCast _ 192, ← Real.rpow_mul (Nat.cast_nonneg q₃)]; norm_num
    rw [hL] at hp
    calc (q₃ : ℝ) ^ 1919 ≤ ((12 * C678 ^ 2) * ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 3) ^ 192 := hp
      _ = C192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 576 * (q₄ : ℝ) ^ 576 := by dsimp only [C192]; push_cast; ring
  have h191 := pow_le_pow_left₀ (by positivity) h192 191
  have h288 := pow_lt_pow_left₀ hq4_382_raw (by positivity) (by omega : 288 ≠ 0)
  have hcomb : (q₃ : ℝ) ^ 255649 * (q₃ : ℝ) ^ 110880 <
      (C192 ^ 191 * (K (1 / 384) ^ 384) ^ 288 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896) * (q₃ : ℝ) ^ 110880 := by
    have hL : (q₃ : ℝ) ^ 255649 * (q₃ : ℝ) ^ 110880 = ((q₃ : ℝ) ^ 1919) ^ 191 := by
      rw [pow_mul_pow_eq_lc4q (by norm_num : 255649 + 110880 = 366529),
        pow_pow_eq_lc4q (by norm_num : 1919 * 191 = 366529)]
    have hM : (C192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 576 * (q₄ : ℝ) ^ 576) ^ 191 =
        C192 ^ 191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 110016 * ((q₄ : ℝ) ^ 382) ^ 288 := by
      rw [mul_pow, mul_pow, pow_pow_eq_lc4q (by norm_num : 576 * 191 = 110016),
        pow_pow_eq_lc4q (by norm_num : 576 * 191 = 110016),
        pow_pow_eq_lc4q (by norm_num : 382 * 288 = 110016)]
    have hR : C192 ^ 191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 110016 *
        (K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385) ^ 288 =
        (C192 ^ 191 * (K (1 / 384) ^ 384) ^ 288 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896) * (q₃ : ℝ) ^ 110880 := by
      set u : ℝ := (q₁ : ℝ) * (q₂ : ℝ)
      have h12e : u ^ 110016 * u ^ 110880 = u ^ 220896 :=
        pow_mul_pow_eq_lc4q (by norm_num : 110016 + 110880 = 220896)
      have hre : ∀ a b c d e : ℝ, a * b * (c * (d * e)) = (a * c * (b * d)) * e := by
        intro a b c d e; ring
      rw [mul_pow (K (1 / 384) ^ 384),
        pow_pow_eq_lc4q (by norm_num : 385 * 288 = 110880),
        mul_pow u (q₃ : ℝ), hre, h12e]
    calc (q₃ : ℝ) ^ 255649 * (q₃ : ℝ) ^ 110880 = ((q₃ : ℝ) ^ 1919) ^ 191 := hL
      _ ≤ (C192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 576 * (q₄ : ℝ) ^ 576) ^ 191 := h191
      _ = C192 ^ 191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 110016 * ((q₄ : ℝ) ^ 382) ^ 288 := hM
      _ < C192 ^ 191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 110016 *
          (K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385) ^ 288 :=
          mul_lt_mul_of_pos_left h288 (mul_pos (pow_pos hC192_pos 191)
            (pow_pos (mul_pos (Nat.cast_pos.mpr hq₁_p.pos) (Nat.cast_pos.mpr hq₂_p.pos)) 110016))
      _ = (C192 ^ 191 * (K (1 / 384) ^ 384) ^ 288 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896) * (q₃ : ℝ) ^ 110880 := hR
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₃) _)

private theorem q3_e678_kill_e1_e2_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (C_hv4 C_384 : ℝ)
    (hC_hv4_pos : 0 < C_hv4)
    (hC_384 : C_384 = (K (1 / 384) ^ 384) ^ 382 * (K (1 / 384) ^ 384) ^ 385)
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₃_m : q₃ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)))
    (hq3_hv4 : (q₃ : ℝ) ^ 255649 < C_hv4 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896)
    (hq4_382_raw : (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385) :
    (14 ≤ P.m.factorization q₁ → (q₃ : ℝ) < C_hv4 ^ 3811587 * C_384 ^ 220896) ∧
    (4 ≤ P.m.factorization q₂ → (q₃ : ℝ) < C_hv4 ^ 582532 * C_384 ^ 441792) := by
  have hK384_pos : 0 < K (1 / 384) := (hABC (1 / 384) (by norm_num)).1
  have hC_384_pos : 0 < C_384 := hC_384 ▸ by positivity
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hrad_2 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne' h23.ne (lt_trans h23 h34).ne
    (lt_trans h12 h23).ne (lt_trans h12 (lt_trans h23 h34)).ne h34.ne
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_1 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne (lt_trans h12 h23).ne
    (lt_trans h12 (lt_trans h23 h34)).ne h23.ne (lt_trans h23 h34).ne h34.ne hpf
  refine ⟨fun he1_14 ↦ ?_, fun he2_4 ↦ ?_⟩
  · have hq3_q1 : (q₃ : ℝ) ^ 34753 < C_hv4 * (q₁ : ℝ) ^ 220896 := by
      have hq2_r : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
      have hcomb : (q₃ : ℝ) ^ 34753 * (q₃ : ℝ) ^ 220896 <
          (C_hv4 * (q₁ : ℝ) ^ 220896) * (q₃ : ℝ) ^ 220896 := by
        calc (q₃ : ℝ) ^ 34753 * (q₃ : ℝ) ^ 220896 = (q₃ : ℝ) ^ 255649 :=
              pow_mul_pow_eq_lc4q (by norm_num : 34753 + 220896 = 255649)
          _ < C_hv4 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896 := hq3_hv4
          _ = (C_hv4 * (q₁ : ℝ) ^ 220896) * (q₂ : ℝ) ^ 220896 := by rw [mul_pow, mul_assoc]
          _ < (C_hv4 * (q₁ : ℝ) ^ 220896) * (q₃ : ℝ) ^ 220896 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_r (Nat.cast_nonneg _) (by omega))
                (mul_pos hC_hv4_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 220896))
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₃) _)
    have hq1_up : (q₁ : ℝ) ^ 3811587 < C_384 * (q₃ : ℝ) ^ 590590 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 384 (by omega) hodd hperf P hα1 hq₃_m hp_dvd
        hq₁_d (lt_trans h12 h23).ne
      rw [show ((384 : ℕ) : ℝ) = 384 by norm_num, hrad_1.2] at hraw
      have h1 : (q₁ : ℝ) ^ 10366 < K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 770 * (q₄ : ℝ) ^ 385 := by
        have hlt23 := mul3_lt_mul_sq_left_lc4q hq₃_p.pos hq₄_p.pos h23
        calc (q₁ : ℝ) ^ 10366 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 384 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
          _ < K (1 / 384) ^ 384 * ((q₂ * q₃ * q₄ : ℕ) : ℝ) ^ 385 := hraw
          _ < K (1 / 384) ^ 384 * ((q₃ : ℝ) ^ 2 * (q₄ : ℝ)) ^ 385 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt23 (Nat.cast_nonneg _) (by omega))
                (pow_pos hK384_pos 384)
          _ = K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 770 * (q₄ : ℝ) ^ 385 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 385 = 770), mul_assoc]
      have h2 : (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * (q₁ : ℝ) ^ 385 * (q₃ : ℝ) ^ 770 := by
        have hlt123 := mul3_lt_left_sq_right_lc4q hq₁_p.pos hq₃_p.pos h23
        calc (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385 := hq4_382_raw
          _ < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₃ : ℝ) ^ 2) ^ 385 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt123 (by positivity) (by omega))
                (pow_pos hK384_pos 384)
          _ = K (1 / 384) ^ 384 * (q₁ : ℝ) ^ 385 * (q₃ : ℝ) ^ 770 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 385 = 770), mul_assoc]
      rw [hC_384]
      simpa only [show 770 * 382 + 385 * 770 = 590590 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₁_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK384_pos 384) (pow_pos hK384_pos 384)
          (by omega) (by omega) (by norm_num : 3811587 + 385 * 385 = 10366 * 382) h1 h2
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₁_p.pos)
      hC_hv4_pos hC_384_pos (by omega) (by omega) (by omega)
      (by norm_num : 2005114371 + 220896 * 590590 = 34753 * 3811587) hq3_q1 hq1_up
  · have hq3_q2 : (q₃ : ℝ) ^ 255649 < C_hv4 * (q₂ : ℝ) ^ 441792 := by
      have h12_r : (q₁ : ℝ) * (q₂ : ℝ) < (q₂ : ℝ) ^ 2 := by
        have h12' : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
        exact_mod_cast h12'
      calc (q₃ : ℝ) ^ 255649 < C_hv4 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896 := hq3_hv4
        _ < C_hv4 * ((q₂ : ℝ) ^ 2) ^ 220896 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_r (by positivity) (by omega)) hC_hv4_pos
        _ = C_hv4 * (q₂ : ℝ) ^ 441792 := by
            rw [pow_pow_eq_lc4q (by norm_num : 2 * 220896 = 441792)]
    have hq2_up : (q₂ : ℝ) ^ 582532 < C_384 * (q₃ : ℝ) ^ 295295 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 384 (by omega) hodd hperf P hα1 hq₃_m hp_dvd
        hq₂_d h23.ne
      rw [show ((384 : ℕ) : ℝ) = 384 by norm_num, hrad_2.2] at hraw
      have h1 : (q₂ : ℝ) ^ 2301 < K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 385 * (q₄ : ℝ) ^ 385 := by
        have hlt134 := mul3_lt_replace_first_lc4q hq₃_p.pos hq₄_p.pos h12
        have hcomb : (q₂ : ℝ) ^ 2301 * (q₂ : ℝ) ^ 385 <
            (K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 385 * (q₄ : ℝ) ^ 385) * (q₂ : ℝ) ^ 385 := by
          calc (q₂ : ℝ) ^ 2301 * (q₂ : ℝ) ^ 385 = (q₂ : ℝ) ^ 2686 :=
                pow_mul_pow_eq_lc4q (by norm_num : 2301 + 385 = 2686)
            _ ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 384 - 2) :=
                pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
            _ < K (1 / 384) ^ 384 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 385 := hraw
            _ < K (1 / 384) ^ 384 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 385 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt134 (Nat.cast_nonneg _) (by omega))
                  (pow_pos hK384_pos 384)
            _ = (K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 385 * (q₄ : ℝ) ^ 385) * (q₂ : ℝ) ^ 385 := by
                rw [mul_pow, mul_pow]; ac_rfl
        exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
      have h2 : (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * (q₂ : ℝ) ^ 770 * (q₃ : ℝ) ^ 385 := by
        have hlt123 := mul3_lt_sq_mid_right_lc4q hq₂_p.pos hq₃_p.pos h12
        calc (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385 := hq4_382_raw
          _ < K (1 / 384) ^ 384 * ((q₂ : ℝ) ^ 2 * (q₃ : ℝ)) ^ 385 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt123 (by positivity) (by omega))
                (pow_pos hK384_pos 384)
          _ = K (1 / 384) ^ 384 * (q₂ : ℝ) ^ 770 * (q₃ : ℝ) ^ 385 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 385 = 770), mul_assoc]
      rw [hC_384]
      simpa only [show 385 * 382 + 385 * 385 = 295295 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₂_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK384_pos 384) (pow_pos hK384_pos 384)
          (by omega) (by omega) (by norm_num : 582532 + 385 * 770 = 2301 * 382) h1 h2
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₂_p.pos)
      hC_hv4_pos hC_384_pos (by omega) (by omega) (by omega)
      (by norm_num : 18464754628 + 441792 * 295295 = 255649 * 582532) hq3_q2 hq2_up

/-- **Theorem 3 (`ω(d) = 4, q₀ = q₃, 6 ≤ e₀` — 100% Closed under `EffectiveABC + hTV`, Zero `Poly`)**:
Closes all `6 ≤ e₀` across all unbounded `g ≥ 1`:
- `11 ≤ e₀`: Theorem 2 (`EffectiveABC` alone);
- `e₀ ∈ {9, 10}`: direct kill from `HV(1/48)` + `abc(q₄, 1/48)` (`239 * 46 - 72 * 147 = 410 > 0`);
- `e₀ ∈ {6, 7, 8}`: `HV(1/384)` + `abc(1/384)` kills `14 ≤ e₁` and `4 ≤ e₂`, leaving
  `∑ e_i ≤ 13 + 3 + 8 + 1 = 25` → Nielsen (`n < nielBound 52`). -/
theorem lock_c_omega_four_q3_e0_ge6_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      6 ≤ P.m.factorization q₃ → n < B := by
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK384_pos : 0 < K (1 / 384) := (hABC (1 / 384) (by norm_num)).1
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_11, hB_11⟩ := lock_c_omega_four_q3_e0_ge11_zero_poly_of_abc K hABC
  obtain ⟨C9, hC9, hHV9⟩ := hv_elim_g_general_k hTV 9 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  obtain ⟨C10, hC10, hHV10⟩ := hv_elim_g_general_k hTV 10 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  obtain ⟨C6, hC6, hHV6⟩ := hv_elim_g_general_k hTV 6 (by decide) (by norm_num : (0 : ℝ) < 1 / 384)
  obtain ⟨C7, hC7, hHV7⟩ := hv_elim_g_general_k hTV 7 (by decide) (by norm_num : (0 : ℝ) < 1 / 384)
  obtain ⟨C8, hC8, hHV8⟩ := hv_elim_g_general_k hTV 8 (by decide) (by norm_num : (0 : ℝ) < 1 / 384)
  let C910 : ℝ := max C9 C10
  let C678 : ℝ := max C6 (max C7 C8)
  have hC910_pos : 0 < C910 := lt_of_lt_of_le hC9 (le_max_left _ _)
  have hC678_pos : 0 < C678 := lt_of_lt_of_le hC6 (le_max_left _ _)
  obtain ⟨C24, hC24⟩ : ∃ x : ℝ, x = (12 * C910 ^ 2) ^ 24 := ⟨_, rfl⟩
  obtain ⟨C_hv4, hC_hv4⟩ : ∃ x : ℝ, x = ((12 * C678 ^ 2) ^ 192) ^ 191 * (K (1 / 384) ^ 384) ^ 288 := ⟨_, rfl⟩
  obtain ⟨C_384, hC_384⟩ : ∃ x : ℝ, x = (K (1 / 384) ^ 384) ^ 382 * (K (1 / 384) ^ 384) ^ 385 := ⟨_, rfl⟩
  have hC24_pos : 0 < C24 := hC24 ▸ by positivity
  have hC_hv4_pos : 0 < C_hv4 := hC_hv4 ▸ by positivity
  obtain ⟨M3_all, hM3_910, hM3_e1, hM3_e2⟩ : ∃ M : ℝ,
      C24 ^ 46 * (K (1 / 48) ^ 48) ^ 72 ≤ M ∧
      C_hv4 ^ 3811587 * C_384 ^ 220896 ≤ M ∧
      C_hv4 ^ 582532 * C_384 ^ 441792 ≤ M :=
    ⟨max (C24 ^ 46 * (K (1 / 48) ^ 48) ^ 72)
      (max (C_hv4 ^ 3811587 * C_384 ^ 220896) (C_hv4 ^ 582532 * C_384 ^ 441792)),
      le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨M4_all, hM4_48, hM4_384⟩ : ∃ M : ℝ,
      K (1 / 48) ^ 48 * M3_all ^ 147 ≤ M ∧ K (1 / 384) ^ 384 * M3_all ^ 1155 ≤ M :=
    ⟨max (K (1 / 48) ^ 48 * M3_all ^ 147) (K (1 / 384) ^ 384 * M3_all ^ 1155),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M4_all
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  set B : ℕ := max (max B_e4 B_11) (max B_rad (nielBound_lc4q 52))
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd he3_6 ↦ ?_⟩
  have hω4 := omega_four_of_pf_lc4q P h12 h23 h34 hpf
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₃ q₄ hα1 hω4 hq₃_m hp_dvd hq₄_d hq4_max h34 he4_2)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  by_cases he3_11 : 11 ≤ P.m.factorization q₃
  · exact lt_of_lt_of_le (hB_11 n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd he3_11)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4q P hq₄_d).2; omega
  have hrad_4 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne' (lt_trans h23 h34).ne'
    (lt_trans h12 (lt_trans h23 h34)).ne' h23.ne' (lt_trans h12 h23).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_3 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne h23.ne' (lt_trans h12 h23).ne'
    (lt_trans h23 h34).ne' (lt_trans h12 (lt_trans h23 h34)).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hclose_q4 : (q₄ : ℝ) < M4_all → n < B := fun hlt ↦ by
    have hq4_nat : q₄ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad_4.1]
      calc q₄ * q₃ * q₂ * q₁ ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq4_nat.le (le_trans h34.le hq4_nat.le))
              (le_trans (lt_trans h23 h34).le hq4_nat.le))
              (le_trans (lt_trans h12 (lt_trans h23 h34)).le hq4_nat.le)
        _ = Q_bd ^ 4 := by ring
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hR4_lt3 : radical P.index / q₄ < q₃ ^ 3 := by
    rw [hrad_4.2]
    have h12' : q₂ * q₁ < q₃ * q₃ := Nat.mul_lt_mul'' h23 (lt_trans h12 h23)
    calc q₃ * q₂ * q₁ = q₃ * (q₂ * q₁) := by ring
      _ < q₃ * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left h12' hq₃_p.pos
      _ = q₃ ^ 3 := by ring
  -- Range B: `e₃ ∈ {9, 10}` — direct kill via `HV(1/48)` + `abc(q₄, 1/48)`.
  by_cases he3_9 : 9 ≤ P.m.factorization q₃
  · have hhv : (q₃ : ℝ) ^ ((383 : ℝ) / 24) ≤ (12 * C910 ^ 2) * ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 3 := by
      rcases (by omega : P.m.factorization q₃ = 9 ∨ P.m.factorization q₃ = 10) with h9 | h10
      · have h1 := hHV9 n hodd hperf P q₃ hα1 (by omega) hq₃_m h9 (h9 ▸ hp_dvd)
        rw [hrad_3.2, show ((2 * (9 : ℕ) : ℝ) - 2 - 2 * (1 / 48 : ℝ)) = 383 / 24 by push_cast; ring] at h1
        have hC_le : C9 ≤ C910 := le_max_left _ _
        exact le_trans h1 (by gcongr)
      · have h1 := hHV10 n hodd hperf P q₃ hα1 (by omega) hq₃_m h10 (h10 ▸ hp_dvd)
        rw [hrad_3.2] at h1
        have hC_le : C10 ≤ C910 := le_max_right _ _
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₃_p.one_le)
          (by push_cast; norm_num)) (le_trans h1 (by gcongr))
    have hq3_239 : (q₃ : ℝ) ^ 239 < C24 * (q₄ : ℝ) ^ 72 := by
      have h24 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₃) _) hhv 24
      have hL : ((q₃ : ℝ) ^ ((383 : ℝ) / 24)) ^ 24 = (q₃ : ℝ) ^ 239 * (q₃ : ℝ) ^ 144 := by
        rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (Nat.cast_nonneg q₃)]; norm_num; ring
      have h12_r : (q₂ : ℝ) * (q₁ : ℝ) < (q₃ : ℝ) ^ 2 := by
        have h12' : q₂ * q₁ < q₃ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' h23 (lt_trans h12 h23)
        exact_mod_cast h12'
      have hcomb : (q₃ : ℝ) ^ 239 * (q₃ : ℝ) ^ 144 < (C24 * (q₄ : ℝ) ^ 72) * (q₃ : ℝ) ^ 144 := by
        rw [← hL]
        calc ((q₃ : ℝ) ^ ((383 : ℝ) / 24)) ^ 24
            ≤ ((12 * C910 ^ 2) * ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 3) ^ 24 := h24
          _ = (C24 * (q₄ : ℝ) ^ 72) * ((q₂ : ℝ) * (q₁ : ℝ)) ^ 72 := by rw [hC24]; push_cast; ring
          _ < (C24 * (q₄ : ℝ) ^ 72) * ((q₃ : ℝ) ^ 2) ^ 72 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_r (by positivity) (by omega))
                (mul_pos hC24_pos (pow_pos (Nat.cast_pos.mpr hq₄_p.pos) 72))
          _ = (C24 * (q₄ : ℝ) ^ 72) * (q₃ : ℝ) ^ 144 := by ring
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₃) _)
    have hq4_46 : (q₄ : ℝ) ^ 46 < K (1 / 48) ^ 48 * (q₃ : ℝ) ^ 147 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
      rw [he4_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
      have hR4_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₃ : ℝ) ^ 3 := by exact_mod_cast hR4_lt3
      calc (q₄ : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 49 := hraw
        _ < K (1 / 48) ^ 48 * ((q₃ : ℝ) ^ 3) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR4_r (Nat.cast_nonneg _) (by omega))
              (pow_pos hK48_pos 48)
        _ = K (1 / 48) ^ 48 * (q₃ : ℝ) ^ 147 := by rw [← pow_mul]
    have hq3_lt : (q₃ : ℝ) < M3_all :=
      lt_of_lt_of_le (elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₄_p.pos)
        hC24_pos (pow_pos hK48_pos 48) (by decide) (by decide) (by omega)
        (by norm_num : 410 + 72 * 147 = 239 * 46) hq3_239 hq4_46) hM3_910
    have hq4_lt : (q₄ : ℝ) < M4_all :=
      lt_of_le_of_lt (real_le_pow_lc4q (k := 46) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
        (lt_of_lt_of_le (lt_trans hq4_46 (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK48_pos 48))) hM4_48)
    exact hclose_q4 hq4_lt
  -- Range C: `e₃ ∈ {6, 7, 8}` — `HV(1/384)` + `abc(1/384)` kills `14 ≤ e₁` and `4 ≤ e₂`, then Nielsen.
  have hhv : (q₃ : ℝ) ^ ((1919 : ℝ) / 192) ≤ (12 * C678 ^ 2) * ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 3 := by
    rcases (by omega : P.m.factorization q₃ = 6 ∨ P.m.factorization q₃ = 7 ∨ P.m.factorization q₃ = 8) with
      h6 | h7 | h8
    · have h1 := hHV6 n hodd hperf P q₃ hα1 (by omega) hq₃_m h6 (h6 ▸ hp_dvd)
      rw [hrad_3.2, show ((2 * (6 : ℕ) : ℝ) - 2 - 2 * (1 / 384 : ℝ)) = 1919 / 192 by push_cast; ring] at h1
      have hC_le : C6 ≤ C678 := le_max_left _ _
      exact le_trans h1 (by gcongr)
    · have h1 := hHV7 n hodd hperf P q₃ hα1 (by omega) hq₃_m h7 (h7 ▸ hp_dvd)
      rw [hrad_3.2] at h1
      have hC_le : C7 ≤ C678 := le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₃_p.one_le)
        (by push_cast; norm_num)) (le_trans h1 (by gcongr))
    · have h1 := hHV8 n hodd hperf P q₃ hα1 (by omega) hq₃_m h8 (h8 ▸ hp_dvd)
      rw [hrad_3.2] at h1
      have hC_le : C8 ≤ C678 := le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₃_p.one_le)
        (by push_cast; norm_num)) (le_trans h1 (by gcongr))
  obtain ⟨hq3_hv4_raw, hq4_382_raw⟩ := q3_e678_hv4_lc4q K hABC C678 hC678_pos hodd hperf P hα1
    h12 h23 h34 hpf hq₃_m hp_dvd he4_1 hhv
  have hq3_hv4 : (q₃ : ℝ) ^ 255649 < C_hv4 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 220896 := hC_hv4 ▸ hq3_hv4_raw
  have hq4_382_q3 : (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 1155 := by
    have hR4_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₃ : ℝ) ^ 3 := by exact_mod_cast hR4_lt3
    rw [hrad_4.2] at hR4_r
    have h123 : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) < (q₃ : ℝ) ^ 3 := by
      have : ((q₃ * q₂ * q₁ : ℕ) : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) := by push_cast; ring
      rwa [← this]
    calc (q₄ : ℝ) ^ 382 < K (1 / 384) ^ 384 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 385 := hq4_382_raw
      _ < K (1 / 384) ^ 384 * ((q₃ : ℝ) ^ 3) ^ 385 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h123 (by positivity) (by omega))
            (pow_pos hK384_pos 384)
      _ = K (1 / 384) ^ 384 * (q₃ : ℝ) ^ 1155 := by
          rw [pow_pow_eq_lc4q (by norm_num : 3 * 385 = 1155)]
  have hclose_q3_384 : (q₃ : ℝ) < M3_all → n < B := fun hq3_lt ↦ by
    have hq4_lt : (q₄ : ℝ) < M4_all :=
      lt_of_le_of_lt (real_le_pow_lc4q (k := 382) (Nat.one_le_cast.mpr hq₄_p.one_le) (by omega))
        (lt_of_lt_of_le (lt_trans hq4_382_q3 (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK384_pos 384))) hM4_384)
    exact hclose_q4 hq4_lt
  obtain ⟨hkill_e1, hkill_e2⟩ := q3_e678_kill_e1_e2_lc4q K hABC C_hv4 C_384 hC_hv4_pos hC_384
    hodd hperf P hα1 h12 h23 h34 hpf hq₃_m hp_dvd hq3_hv4 hq4_382_raw
  by_cases he1_14 : 14 ≤ P.m.factorization q₁
  · exact hclose_q3_384 (lt_of_lt_of_le (hkill_e1 he1_14) hM3_e1)
  by_cases he2_4 : 4 ≤ P.m.factorization q₂
  · exact hclose_q3_384 (lt_of_lt_of_le (hkill_e2 he2_4) hM3_e2)
  have hsum_le25 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 25 := by
    rw [sum_pf4_lc4q P h12 h23 h34 hpf]; omega
  have hn52 := niel_bound_of_sum_le_lc4q hodd hperf P hα1 hq₃_m hp_dvd hsum_le25
  rw [show 2 * 25 + 2 = 52 by decide] at hn52
  exact lt_of_lt_of_le hn52 (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Block 3 — `ω(d) = 4, q₀ = q_min`: `e₃ = 2` & Non-Reciprocal Closures (`EffectiveABC` Alone) -/

private theorem qmin_core_q3_le_q12_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (C96_191 C96_e1 C96_q31 : ℝ)
    (hC96_191 : C96_191 = (K (1 / 96) ^ 96) ^ 94 * (K (1 / 96) ^ 96) ^ 97)
    (hC96_e1 : C96_e1 = (K (1 / 96) ^ 288) ^ 94 * (K (1 / 96) ^ 96) ^ 291)
    (hC96_q31 : C96_q31 = C96_191 ^ 35523 * C96_191 ^ 18527)
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₁_m : q₁ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (he4_1 : P.m.factorization q₄ = 1) (he3_le2 : P.m.factorization q₃ ≤ 2)
    (he2_3 : 3 ≤ P.m.factorization q₂)
    (hq4_94_raw : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97)
    (hq4_94_q3 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291)
    (hq3_12 : (q₃ : ℝ) ^ 17475 < C96_191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 18527) :
    (q₃ : ℝ) < max (C96_191 ^ 53092 * C96_191 ^ 37054) (C96_q31 ^ 519632 * C96_e1 ^ 1001384350) ∨
      n < nielBound_lc4q 78 := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hC96_191_pos : 0 < C96_191 := hC96_191 ▸ by positivity
  have hC96_e1_pos : 0 < C96_e1 := hC96_e1 ▸ by positivity
  have hC96_q31_pos : 0 < C96_q31 := hC96_q31 ▸ by positivity
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have hrad_2 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne' h23.ne h24.ne h13.ne h14.ne h34.ne
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_1 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne h13.ne h14.ne h23.ne h24.ne h34.ne hpf
  by_cases he2_5 : 5 ≤ P.m.factorization q₂
  · refine Or.inl (lt_of_lt_of_le ?_ (le_max_left _ _))
    have hq3_q2 : (q₃ : ℝ) ^ 17475 < C96_191 * (q₂ : ℝ) ^ 37054 := by
      have h12_r : (q₁ : ℝ) * (q₂ : ℝ) < (q₂ : ℝ) ^ 2 := by
        have h1 : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
        exact_mod_cast h1
      calc (q₃ : ℝ) ^ 17475 < C96_191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 18527 := hq3_12
        _ < C96_191 * ((q₂ : ℝ) ^ 2) ^ 18527 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_r (by positivity) (by omega)) hC96_191_pos
        _ = C96_191 * (q₂ : ℝ) ^ 37054 := by
            rw [pow_pow_eq_lc4q (by norm_num : 2 * 18527 = 37054)]
    have hq2_up : (q₂ : ℝ) ^ 53092 < C96_191 * (q₃ : ℝ) ^ 18527 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₂_d h12.ne'
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_2.2] at hraw
      have h1 : (q₂ : ℝ) ^ 765 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 97 * (q₄ : ℝ) ^ 97 := by
        have hlt134 := mul3_lt_replace_first_lc4q hq₃_p.pos hq₄_p.pos h12
        have hcomb : (q₂ : ℝ) ^ 765 * (q₂ : ℝ) ^ 97 <
            (K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 97 * (q₄ : ℝ) ^ 97) * (q₂ : ℝ) ^ 97 := by
          calc (q₂ : ℝ) ^ 765 * (q₂ : ℝ) ^ 97 = (q₂ : ℝ) ^ 862 :=
                pow_mul_pow_eq_lc4q (by norm_num : 765 + 97 = 862)
            _ ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 96 - 2) :=
                pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
            _ < K (1 / 96) ^ 96 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 97 := hraw
            _ < K (1 / 96) ^ 96 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt134 (Nat.cast_nonneg _) (by omega))
                  (pow_pos hK96_pos 96)
            _ = (K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 97 * (q₄ : ℝ) ^ 97) * (q₂ : ℝ) ^ 97 := by
                rw [mul_pow, mul_pow]; ac_rfl
        exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
      have h2 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 194 * (q₃ : ℝ) ^ 97 := by
        have hlt123 := mul3_lt_sq_mid_right_lc4q hq₂_p.pos hq₃_p.pos h12
        calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := hq4_94_raw
          _ < K (1 / 96) ^ 96 * ((q₂ : ℝ) ^ 2 * (q₃ : ℝ)) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt123 (by positivity) (by omega))
                (pow_pos hK96_pos 96)
          _ = K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 194 * (q₃ : ℝ) ^ 97 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 97 = 194), mul_assoc]
      rw [hC96_191]
      simpa only [show 97 * 94 + 97 * 97 = 18527 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₂_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
          (by omega) (by omega) (by norm_num : 53092 + 97 * 194 = 765 * 94) h1 h2
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₂_p.pos)
      hC96_191_pos hC96_191_pos (by omega) (by omega) (by omega)
      (by norm_num : 241283242 + 37054 * 18527 = 17475 * 53092) hq3_q2 hq2_up
  by_cases he1_32 : 32 ≤ P.m.factorization q₁
  · refine Or.inl (lt_of_lt_of_le ?_ (le_max_right _ _))
    have hq2_35523 : (q₂ : ℝ) ^ 35523 < C96_191 * (q₃ : ℝ) ^ 18527 * (q₁ : ℝ) ^ 18527 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₂_d h12.ne'
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_2.2] at hraw
      have h1 : (q₂ : ℝ) ^ 478 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 97 * (q₄ : ℝ) ^ 97 := by
        have hrew : ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 97 = ((q₁ : ℝ) * (q₃ : ℝ)) ^ 97 * (q₄ : ℝ) ^ 97 := by
          push_cast; rw [mul_pow]
        rw [show 96 + 1 = 97 by norm_num, hrew, ← mul_assoc] at hraw
        exact lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)) hraw
      have h2 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 97 * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 97 := by
        have hrew : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 = (q₂ : ℝ) ^ 97 * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 97 := by
          rw [show (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) = (q₂ : ℝ) * ((q₁ : ℝ) * (q₃ : ℝ)) by ring, mul_pow]
        rw [hrew, ← mul_assoc] at hq4_94_raw
        exact hq4_94_raw
      rw [hC96_191]
      have hsub := subst_pow_lc4q (Nat.cast_pos.mpr hq₂_p.pos)
        (mul_pos (Nat.cast_pos.mpr hq₁_p.pos) (Nat.cast_pos.mpr hq₃_p.pos))
        (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
        (by omega) (by omega) (by norm_num : 35523 + 97 * 97 = 478 * 94) h1 h2
      rw [show 97 * 94 + 97 * 97 = 18527 by norm_num, mul_pow] at hsub
      simpa only [mul_assoc, mul_comm ((q₁ : ℝ) ^ 18527)] using hsub
    have hq3_q1 : (q₃ : ℝ) ^ 277514696 < C96_q31 * (q₁ : ℝ) ^ 1001384350 := by
      have hq3_12' : (q₃ : ℝ) ^ 17475 < C96_191 * (q₁ : ℝ) ^ 18527 * (q₂ : ℝ) ^ 18527 := by
        simpa only [mul_pow, mul_assoc] using hq3_12
      rw [hC96_q31]
      simpa only [show 18527 * 35523 + 18527 * 18527 = 1001384350 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₁_p.pos)
          (Nat.cast_pos.mpr hq₂_p.pos) hC96_191_pos hC96_191_pos (by omega) (by omega)
          (by norm_num : 277514696 + 18527 * 18527 = 17475 * 35523) hq3_12' hq2_35523
    have hq1_up : (q₁ : ℝ) ^ 519632 < C96_e1 * (q₃ : ℝ) ^ 139389 := by
      have hraw := elim_g_abc96_lc4q K hABC hodd hperf P hα1 hq₁_m hp_dvd (by omega)
      rw [hrad_1.2] at hraw
      have h1 : (q₁ : ℝ) ^ 5528 < K (1 / 96) ^ 288 * (q₃ : ℝ) ^ 582 * (q₄ : ℝ) ^ 291 := by
        have hlt := mul3_lt_mul_sq_left_lc4q hq₃_p.pos hq₄_p.pos h23
        calc (q₁ : ℝ) ^ 5528 ≤ (q₁ : ℝ) ^ (188 * P.m.factorization q₁ - 488) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
          _ < K (1 / 96) ^ 288 * ((q₂ * q₃ * q₄ : ℕ) : ℝ) ^ 291 := hraw
          _ < K (1 / 96) ^ 288 * ((q₃ : ℝ) ^ 2 * (q₄ : ℝ)) ^ 291 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by omega))
                (pow_pos hK96_pos 288)
          _ = K (1 / 96) ^ 288 * (q₃ : ℝ) ^ 582 * (q₄ : ℝ) ^ 291 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 291 = 582), mul_assoc]
      have h2 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 0 * (q₃ : ℝ) ^ 291 := by
        simpa only [pow_zero, mul_one] using hq4_94_q3
      rw [hC96_e1]
      simpa only [show 582 * 94 + 291 * 291 = 139389 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₁_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 288) (pow_pos hK96_pos 96)
          (by omega) (by omega) (by norm_num : 519632 + 291 * 0 = 5528 * 94) h1 h2
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₁_p.pos)
      hC96_q31_pos hC96_e1_pos (by omega) (by omega) (by omega)
      (by norm_num : 4623553349722 + 1001384350 * 139389 = 277514696 * 519632) hq3_q1 hq1_up
  have hsum_le38 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 38 := by
    rw [sum_pf4_lc4q P h12 h23 h34 hpf]; omega
  have hn78 := niel_bound_of_sum_le_lc4q hodd hperf P hα1 hq₁_m hp_dvd hsum_le38
  rw [show 2 * 38 + 2 = 78 by decide] at hn78
  exact Or.inr hn78

private theorem qmin_branch43_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (C96_q41 : ℝ)
    (hC96_q41 : C96_q41 = (K (1 / 96) ^ 96) ^ 286 * (K (1 / 96) ^ 96) ^ 97)
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₁_m : q₁ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (he4_1 : P.m.factorization q₄ = 1) (he3_1 : P.m.factorization q₃ = 1)
    (hndvd3 : ¬ (q₃ ∣ σ 1 (q₄ ^ 2))) (he2_2 : 2 ≤ P.m.factorization q₂) :
    (q₄ : ℝ) < max ((K (1 / 96) ^ 96) ^ 573 * (K (1 / 96) ^ 96) ^ 194)
        (C96_q41 ^ 4024 * (K (1 / 96) ^ 288) ^ 37151) ∨
      n < nielBound_lc4q 78 := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hC96_q41_pos : 0 < C96_q41 := hC96_q41 ▸ by positivity
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have hrad_2 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne' h23.ne h24.ne h13.ne h14.ne h34.ne
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_1 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne h13.ne h14.ne h23.ne h24.ne h34.ne hpf
  have hq4_12 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := by
    have hσ4_dvd := sigma_prime_pow_dvd_index_of_ne_lc4q hodd hperf P hα1 hq₁_m hp_dvd hq₄_d h14.ne'
    rw [he4_1, mul_one] at hσ4_dvd
    have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 96 (by omega) q₄ 1 (q₁ * q₂) hq₄_p (by decide)
      (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ4_dvd, (index_pos_lc4q P).ne'⟩
        rw [hpf] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with hr1 | hr2 | hr3 | hr4
        · rw [hr1]; exact dvd_mul_right q₁ q₂
        · rw [hr2]; exact dvd_mul_left q₂ q₁
        · rw [hr3] at hrσ; exact absurd hrσ hndvd3
        · rw [hr4] at hrσ
          have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
          exact absurd (Nat.dvd_gcd dvd_rfl hrσ) (by rw [hcop.gcd_eq_one]; exact hq₄_p.not_dvd_one)
    rw [show (2 * 1 - 1) * 96 - 2 = 94 by norm_num, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
    simpa only [Nat.cast_mul] using hraw
  by_cases he2_4 : 4 ≤ P.m.factorization q₂
  · refine Or.inl (lt_of_lt_of_le ?_ (le_max_left _ _))
    have hq4_q2 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 194 := by
      have h12_r : (q₁ : ℝ) * (q₂ : ℝ) < (q₂ : ℝ) ^ 2 := by
        have h1 : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
        exact_mod_cast h1
      calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := hq4_12
        _ < K (1 / 96) ^ 96 * ((q₂ : ℝ) ^ 2) ^ 97 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_r (by positivity) (by omega)) (pow_pos hK96_pos 96)
        _ = K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 194 := by
            rw [pow_pow_eq_lc4q (by norm_num : 2 * 97 = 194)]
    have hq2_573 : (q₂ : ℝ) ^ 573 < K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 194 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₂_d h12.ne'
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_2.2] at hraw
      have hlt134 : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < (q₂ : ℝ) * (q₄ : ℝ) ^ 2 := by
        have h1 : q₁ * q₃ * q₄ < q₂ * q₄ ^ 2 := by
          have h13' : q₁ * q₃ < q₂ * q₄ := Nat.mul_lt_mul'' h12 h34
          calc q₁ * q₃ * q₄ < (q₂ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h13' hq₄_p.pos
            _ = q₂ * q₄ ^ 2 := by ring
        exact_mod_cast h1
      have hcomb : (q₂ : ℝ) ^ 573 * (q₂ : ℝ) ^ 97 < (K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 194) * (q₂ : ℝ) ^ 97 := by
        calc (q₂ : ℝ) ^ 573 * (q₂ : ℝ) ^ 97 = (q₂ : ℝ) ^ 670 :=
              pow_mul_pow_eq_lc4q (by norm_num : 573 + 97 = 670)
          _ ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 96 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
          _ < K (1 / 96) ^ 96 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 97 := hraw
          _ < K (1 / 96) ^ 96 * ((q₂ : ℝ) * (q₄ : ℝ) ^ 2) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt134 (Nat.cast_nonneg _) (by omega))
                (pow_pos hK96_pos 96)
          _ = (K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 194) * (q₂ : ℝ) ^ 97 := by
              rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 97 = 194)]
              have hre : ∀ a b c : ℝ, a * (b * c) = (a * c) * b := fun a b c ↦ by ring
              exact hre _ _ _
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₄_p.one_le) (Nat.cast_pos.mpr hq₂_p.pos)
      (pow_pos hK96_pos 96) (pow_pos hK96_pos 96) (by omega) (by omega) (by omega)
      (by norm_num : 16226 + 194 * 194 = 94 * 573) hq4_q2 hq2_573
  by_cases he1_24 : 24 ≤ P.m.factorization q₁
  · refine Or.inl (lt_of_lt_of_le ?_ (le_max_right _ _))
    have hq2_286 : (q₂ : ℝ) ^ 286 < K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 194 * (q₁ : ℝ) ^ 97 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₂_d h12.ne'
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_2.2] at hraw
      have hlt134 : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < (q₄ : ℝ) ^ 2 * (q₁ : ℝ) := by
        have h1 : q₁ * q₃ * q₄ < q₄ ^ 2 * q₁ := by
          have h34' : q₃ * q₄ < q₄ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h34 hq₄_p.pos
          calc q₁ * q₃ * q₄ = (q₃ * q₄) * q₁ := by ring
            _ < q₄ ^ 2 * q₁ := Nat.mul_lt_mul_of_pos_right h34' hq₁_p.pos
        exact_mod_cast h1
      calc (q₂ : ℝ) ^ 286 ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 96 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
        _ < K (1 / 96) ^ 96 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 97 := hraw
        _ < K (1 / 96) ^ 96 * ((q₄ : ℝ) ^ 2 * (q₁ : ℝ)) ^ 97 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt134 (Nat.cast_nonneg _) (by omega))
              (pow_pos hK96_pos 96)
        _ = K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 194 * (q₁ : ℝ) ^ 97 := by
            rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 2 * 97 = 194), mul_assoc]
    have hq4_q1 : (q₄ : ℝ) ^ 8066 < C96_q41 * (q₁ : ℝ) ^ 37151 := by
      have hq4_12' : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 97 * (q₂ : ℝ) ^ 97 := by
        simpa only [mul_pow, mul_assoc] using hq4_12
      rw [hC96_q41]
      simpa only [show 97 * 286 + 97 * 97 = 37151 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₄_p.pos) (Nat.cast_pos.mpr hq₁_p.pos)
          (Nat.cast_pos.mpr hq₂_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
          (by omega) (by omega) (by norm_num : 8066 + 97 * 194 = 94 * 286) hq4_12' hq2_286
    have hq1_4024 : (q₁ : ℝ) ^ 4024 < K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 873 := by
      have hraw := elim_g_abc96_lc4q K hABC hodd hperf P hα1 hq₁_m hp_dvd (by omega)
      rw [hrad_1.2] at hraw
      have hlt : ((q₂ * q₃ * q₄ : ℕ) : ℝ) < (q₄ : ℝ) ^ 3 := by
        have h1 : q₂ * q₃ * q₄ < q₄ ^ 3 := by
          have h23' : q₂ * q₃ < q₄ * q₄ := Nat.mul_lt_mul'' h24 h34
          calc q₂ * q₃ * q₄ < (q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h23' hq₄_p.pos
            _ = q₄ ^ 3 := by ring
        exact_mod_cast h1
      calc (q₁ : ℝ) ^ 4024 ≤ (q₁ : ℝ) ^ (188 * P.m.factorization q₁ - 488) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        _ < K (1 / 96) ^ 288 * ((q₂ * q₃ * q₄ : ℕ) : ℝ) ^ 291 := hraw
        _ < K (1 / 96) ^ 288 * ((q₄ : ℝ) ^ 3) ^ 291 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by omega))
              (pow_pos hK96_pos 288)
        _ = K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 873 := by
            rw [pow_pow_eq_lc4q (by norm_num : 3 * 291 = 873)]
    exact elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₄_p.one_le) (Nat.cast_pos.mpr hq₁_p.pos)
      hC96_q41_pos (pow_pos hK96_pos 288) (by omega) (by omega) (by omega)
      (by norm_num : 24761 + 37151 * 873 = 8066 * 4024) hq4_q1 hq1_4024
  have hsum_le38 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 38 := by
    rw [sum_pf4_lc4q P h12 h23 h34 hpf]; omega
  have hn78 := niel_bound_of_sum_le_lc4q hodd hperf P hα1 hq₁_m hp_dvd hsum_le38
  rw [show 2 * 38 + 2 = 78 by decide] at hn78
  exact Or.inr hn78

/-- **Theorem 4 (`ω(d) = 4, q₀ = q_min`: `e₃ = 2` & Non-Reciprocal `Φ₃` Closures, `EffectiveABC` Alone)**:
For `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₃, q₄}` (`q₁ < q₂ < q₃ < q₄`), `q₀ = q₁`
(so `e₄ = 1` above `B_e4`), closes under `EffectiveABC` ALONE (ZERO `hTV`, ZERO `Poly`):
- `e₃ = 2 ∧ 3 ≤ e₂`;
- `e₃ = 1 ∧ ¬ (q₄ ∣ σ 1 (q₃ ^ 2)) ∧ 3 ≤ e₂`;
- `e₃ = 1 ∧ ¬ (q₃ ∣ σ 1 (q₄ ^ 2)) ∧ 2 ≤ e₂`. -/
theorem lock_c_omega_four_qmin_e3_two_and_nonrecip_zero_poly_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₁ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) →
      ((P.m.factorization q₃ = 2 ∧ 3 ≤ P.m.factorization q₂) ∨
       (P.m.factorization q₃ = 1 ∧ ¬ (q₄ ∣ σ 1 (q₃ ^ 2)) ∧ 3 ≤ P.m.factorization q₂) ∨
       (P.m.factorization q₃ = 1 ∧ ¬ (q₃ ∣ σ 1 (q₄ ^ 2)) ∧ 2 ≤ P.m.factorization q₂)) →
      n < B := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨C96_191, hC96_191⟩ : ∃ x : ℝ, x = (K (1 / 96) ^ 96) ^ 94 * (K (1 / 96) ^ 96) ^ 97 := ⟨_, rfl⟩
  obtain ⟨C96_e1, hC96_e1⟩ : ∃ x : ℝ, x = (K (1 / 96) ^ 288) ^ 94 * (K (1 / 96) ^ 96) ^ 291 := ⟨_, rfl⟩
  obtain ⟨C96_q31, hC96_q31⟩ : ∃ x : ℝ, x = C96_191 ^ 35523 * C96_191 ^ 18527 := ⟨_, rfl⟩
  obtain ⟨C96_q41, hC96_q41⟩ : ∃ x : ℝ, x = (K (1 / 96) ^ 96) ^ 286 * (K (1 / 96) ^ 96) ^ 97 := ⟨_, rfl⟩
  let M3_all : ℝ := max (C96_191 ^ 53092 * C96_191 ^ 37054) (C96_q31 ^ 519632 * C96_e1 ^ 1001384350)
  let M4_43 : ℝ := max ((K (1 / 96) ^ 96) ^ 573 * (K (1 / 96) ^ 96) ^ 194)
    (C96_q41 ^ 4024 * (K (1 / 96) ^ 288) ^ 37151)
  let M4_all : ℝ := max (K (1 / 96) ^ 96 * M3_all ^ 291) M4_43
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M4_all
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  set B : ℕ := max B_e4 (max B_rad (nielBound_lc4q 78))
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₁_m hp_dvd hcase ↦ ?_⟩
  have hω4 := omega_four_of_pf_lc4q P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  by_cases he4_2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₁ q₄ hα1 hω4 hq₁_m hp_dvd hq₄_d hq4_max h14 he4_2)
      (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4q P hq₄_d).2; omega
  have hrad_4 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne' h24.ne' h14.ne' h23.ne' h13.ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hrad_3 := rad_div_eq_mul3_of_pf4_lc4q P h34.ne h23.ne' h13.ne' h24.ne' h14.ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hclose_q4 : (q₄ : ℝ) < M4_all → n < B := fun hlt ↦ by
    have hq4_nat : q₄ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad_4.1]
      calc q₄ * q₃ * q₂ * q₁ ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq4_nat.le (le_trans h34.le hq4_nat.le))
              (le_trans h24.le hq4_nat.le)) (le_trans h14.le hq4_nat.le)
        _ = Q_bd ^ 4 := by ring
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq4_94_raw : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₄_d h14.ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by norm_num, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad_4.2] at hraw
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hraw
  have hq4_94_q3 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by
    have hlt123 : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) < (q₃ : ℝ) ^ 3 := by
      have h1 : q₁ * q₂ * q₃ < q₃ ^ 3 := by
        have h12' : q₁ * q₂ < q₃ * q₃ := Nat.mul_lt_mul'' h13 h23
        calc q₁ * q₂ * q₃ < (q₃ * q₃) * q₃ := Nat.mul_lt_mul_of_pos_right h12' hq₃_p.pos
          _ = q₃ ^ 3 := by ring
      exact_mod_cast h1
    calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := hq4_94_raw
      _ < K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 3) ^ 97 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt123 (by positivity) (by omega))
            (pow_pos hK96_pos 96)
      _ = K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by
          rw [pow_pow_eq_lc4q (by norm_num : 3 * 97 = 291)]
  have hclose_core : (q₃ : ℝ) < M3_all ∨ n < nielBound_lc4q 78 → n < B := fun h ↦ by
    rcases h with hq3_lt | hn78
    · have hq4_lt : (q₄ : ℝ) < M4_all :=
        lt_of_le_of_lt (real_le_pow_lc4q (k := 94) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
          (lt_of_lt_of_le (lt_trans hq4_94_q3 (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK96_pos 96)))
            (le_max_left _ _))
      exact hclose_q4 hq4_lt
    · exact lt_of_lt_of_le hn78 (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases hcase with ⟨he3_2, he2_3⟩ | ⟨he3_1, hndvd4, he2_3⟩ | ⟨he3_1, hndvd3, he2_2⟩
  · have hq3_12 : (q₃ : ℝ) ^ 17475 < C96_191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 18527 := by
      have hraw := abc_nongen_erase_rad_lc4q K hABC 96 (by omega) hodd hperf P hα1 hq₁_m hp_dvd hq₃_d h13.ne'
      rw [he3_2, show (2 * 2 - 1) * 96 - 2 = 286 by norm_num, show ((96 : ℕ) : ℝ) = 96 by norm_num,
        hrad_3.2] at hraw
      have h1 : (q₃ : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 * (q₄ : ℝ) ^ 97 := by
        have hrew : ((q₄ * q₂ * q₁ : ℕ) : ℝ) ^ 97 = ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 * (q₄ : ℝ) ^ 97 := by
          push_cast; rw [show (q₄ : ℝ) * (q₂ : ℝ) * (q₁ : ℝ) = ((q₁ : ℝ) * (q₂ : ℝ)) * (q₄ : ℝ) by ring, mul_pow]
        rw [show 96 + 1 = 97 by norm_num, hrew, ← mul_assoc] at hraw
        exact hraw
      have h2 : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 97 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := by
        have hrew : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 = (q₃ : ℝ) ^ 97 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := by
          rw [show (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) = (q₃ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) by ring, mul_pow]
        rw [hrew, ← mul_assoc] at hq4_94_raw
        exact hq4_94_raw
      rw [hC96_191]
      simpa only [show 97 * 94 + 97 * 97 = 18527 by norm_num] using
        subst_pow_lc4q (Nat.cast_pos.mpr hq₃_p.pos)
          (mul_pos (Nat.cast_pos.mpr hq₁_p.pos) (Nat.cast_pos.mpr hq₂_p.pos))
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
          (by omega) (by omega) (by norm_num : 17475 + 97 * 97 = 286 * 94) h1 h2
    exact hclose_core (qmin_core_q3_le_q12_lc4q K hABC C96_191 C96_e1 C96_q31 hC96_191 hC96_e1
      hC96_q31 hodd hperf P hα1 h12 h23 h34 hpf hq₁_m hp_dvd he4_1 (by omega) he2_3
      hq4_94_raw hq4_94_q3 hq3_12)
  · have hq3_94 : (q₃ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := by
      have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_lc4q hodd hperf P hα1 hq₁_m hp_dvd hq₃_d h13.ne'
      rw [he3_1, mul_one] at hσ3_dvd
      have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 96 (by omega) q₃ 1 (q₁ * q₂) hq₃_p (by decide)
        (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
          have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ3_dvd, (index_pos_lc4q P).ne'⟩
          rw [hpf] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
          rcases hr_d with hr1 | hr2 | hr3 | hr4
          · rw [hr1]; exact dvd_mul_right q₁ q₂
          · rw [hr2]; exact dvd_mul_left q₂ q₁
          · rw [hr3] at hrσ
            have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
            exact absurd (Nat.dvd_gcd dvd_rfl hrσ) (by rw [hcop.gcd_eq_one]; exact hq₃_p.not_dvd_one)
          · rw [hr4] at hrσ; exact absurd hrσ hndvd4
      rw [show (2 * 1 - 1) * 96 - 2 = 94 by norm_num, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
      simpa only [Nat.cast_mul] using hraw
    have hq3_12 : (q₃ : ℝ) ^ 17475 < C96_191 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 18527 := by
      have h191 := pow_lt_pow_left₀ hq3_94 (by positivity) (by omega : 191 ≠ 0)
      rw [pow_pow_eq_lc4q (by norm_num : 94 * 191 = 17954), mul_pow,
        pow_pow_eq_lc4q (by norm_num : 97 * 191 = 18527)] at h191
      have hC_eq : (K (1 / 96) ^ 96) ^ 191 = C96_191 := by
        rw [hC96_191, pow_mul_pow_eq_lc4q (by norm_num : 94 + 97 = 191)]
      rw [hC_eq] at h191
      exact lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega)) h191
    exact hclose_core (qmin_core_q3_le_q12_lc4q K hABC C96_191 C96_e1 C96_q31 hC96_191 hC96_e1
      hC96_q31 hodd hperf P hα1 h12 h23 h34 hpf hq₁_m hp_dvd he4_1 (by omega) he2_3
      hq4_94_raw hq4_94_q3 hq3_12)
  · rcases qmin_branch43_lc4q K hABC C96_q41 hC96_q41 hodd hperf P hα1 h12 h23 h34 hpf hq₁_m hp_dvd
        he4_1 he3_1 hndvd3 he2_2 with hq4_lt | hn78
    · exact hclose_q4 (lt_of_lt_of_le hq4_lt (le_max_right _ _))
    · exact lt_of_lt_of_le hn78 (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Block 4 — `ω(d) = 4, q₀ = q_min` Reciprocal `Φ₃`: Total Closure for `q₁ = 3` and `q₁ ∤ σ(q₃²)σ(q₄²)` -/

private theorem sigma_one_prime_sq_lc4q {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem prime_mod3_eq1_of_dvd_phi3_lc4q {q a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hdvd : q ∣ a ^ 2 + a + 1) : q % 3 = 1 := by
  have hmod0 : q % 3 ≠ 0 := fun h0 ↦ by
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq.eq_one_or_self_of_dvd 3 h3q with h1 | h3 <;> omega
  have hmod2 : q % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two hq h2 a hdvd
  omega

private theorem not_nine_dvd_phi3_lc4q (a : ℕ) : ¬ (9 ∣ a ^ 2 + a + 1) := by
  intro h
  have hmod : (a ^ 2 + a + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hrem : (a ^ 2 + a + 1) % 9 = ((a % 9) ^ 2 + (a % 9) + 1) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod a 9]
    have hexp : (9 * (a / 9) + a % 9) ^ 2 + (9 * (a / 9) + a % 9) + 1 =
        (a % 9) ^ 2 + a % 9 + 1 + 9 * (9 * (a / 9) ^ 2 + 2 * (a / 9) * (a % 9) + a / 9) := by ring
    rw [hexp, Nat.add_mul_mod_self_left]
  rw [hrem] at hmod
  have hlt : a % 9 < 9 := Nat.mod_lt a (by decide)
  interval_cases (a % 9) <;> norm_num at hmod

private theorem geom_sum_mul3_lc4q (a m : ℕ) :
    ∑ i ∈ Finset.range (3 * m), a ^ i = (1 + a + a ^ 2) * ∑ j ∈ Finset.range m, (a ^ 3) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, mul_add]
    have h1 : a ^ (3 * m) = (a ^ 3) ^ m := by rw [pow_mul]
    have h2 : a ^ (3 * m + 1) = a * (a ^ 3) ^ m := by rw [pow_succ, pow_mul, mul_comm]
    have h3 : a ^ (3 * m + 2) = a ^ 2 * (a ^ 3) ^ m := by rw [pow_add, pow_mul, mul_comm]
    rw [h1, h2, h3]; ring

private theorem geom_sum_factorization_three_lc4q :
    ∀ m a : ℕ, 0 < m → a % 3 = 1 →
      (∑ i ∈ Finset.range m, a ^ i).factorization 3 = m.factorization 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a hm ha
    have ha_pos : 0 < a := by omega
    have hsum_pos : 0 < ∑ i ∈ Finset.range m, a ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos ha_pos i) ⟨0, Finset.mem_range.mpr hm⟩
    by_cases h3m : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3m
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < 3 * m' := by omega
      rw [geom_sum_mul3_lc4q]
      have ha3 : a ^ 3 % 3 = 1 := by
        rw [Nat.pow_mod, ha]
      have hphi_pos : 0 < 1 + a + a ^ 2 := by positivity
      have hsum'_pos : 0 < ∑ j ∈ Finset.range m', (a ^ 3) ^ j :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos ha_pos 3) j) ⟨0, Finset.mem_range.mpr hm'_pos⟩
      have h3phi : 3 ∣ 1 + a + a ^ 2 := by
        have h1 : (1 + a + a ^ 2) % 3 = 0 := by
          rw [Nat.add_mod (1 + a), Nat.add_mod 1, Nat.pow_mod, ha]
        exact Nat.dvd_of_mod_eq_zero h1
      have h9phi : ¬ (9 ∣ 1 + a + a ^ 2) := by
        rw [show 1 + a + a ^ 2 = a ^ 2 + a + 1 by ring]
        exact not_nine_dvd_phi3_lc4q a
      have hv_phi : (1 + a + a ^ 2).factorization 3 = 1 := by
        have hge1 : 1 ≤ (1 + a + a ^ 2).factorization 3 :=
          (Nat.prime_three.dvd_iff_one_le_factorization hphi_pos.ne').mp h3phi
        have hlt2 : ¬ 2 ≤ (1 + a + a ^ 2).factorization 3 := fun h2 ↦
          h9phi ((Nat.prime_three.pow_dvd_iff_le_factorization hphi_pos.ne').mpr h2)
        omega
      rw [Nat.factorization_mul hphi_pos.ne' hsum'_pos.ne', add_apply, hv_phi,
        ih m' hm'_lt (a ^ 3) hm'_pos ha3,
        Nat.factorization_mul (by decide : 3 ≠ 0) hm'_pos.ne', add_apply,
        Nat.Prime.factorization_self Nat.prime_three]
    · have hmod_eq : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ i) % 3 = k % 3 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, Nat.add_mod, ihk, Nat.pow_mod, ha, one_pow]
          omega
      have hndvd : ¬ (3 ∣ ∑ i ∈ Finset.range m, a ^ i) := fun h ↦ by
        have h0 := Nat.mod_eq_zero_of_dvd h
        rw [hmod_eq m] at h0
        exact h3m (Nat.dvd_of_mod_eq_zero h0)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.factorization_eq_zero_of_not_dvd h3m]

private theorem lte_three_pow_dvd_sigma_prime_pow_lc4q {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (e : ℕ) : 3 ^ (σ 1 (q ^ (2 * e))).factorization 3 ∣ 2 * e + 1 := by
  have hmod0 : q % 3 ≠ 0 := fun h0 ↦ by
    rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h1 | h2
  · rw [sigma_one_prime_pow hq, geom_sum_factorization_three_lc4q (2 * e + 1) q (by omega) h1]
    exact Nat.ordProj_dvd (2 * e + 1) 3
  · have hmod_sum : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k + 1), q ^ i) % 3 = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Nat.add_mod (∑ x ∈ Finset.range (2 * k + 1), q ^ x + q ^ (2 * k + 1)),
          Nat.add_mod (∑ x ∈ Finset.range (2 * k + 1), q ^ x), ihk,
          Nat.pow_mod q (2 * k + 1), h2, Nat.pow_mod q (2 * k + 2), h2]
        have h2e : 2 ^ (2 * k) % 3 = 1 := by
          rw [pow_mul, Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide, one_pow]; rfl
        have h2o : 2 ^ (2 * k + 1) % 3 = 2 := by
          rw [pow_succ, Nat.mul_mod, h2e]
        have h2e2 : 2 ^ (2 * k + 2) % 3 = 1 := by
          rw [pow_succ, Nat.mul_mod, h2o]
        rw [h2o, h2e2]
    have hndvd : ¬ (3 ∣ σ 1 (q ^ (2 * e))) := fun h ↦ by
      have h0 := Nat.mod_eq_zero_of_dvd h
      rw [sigma_one_prime_pow hq, hmod_sum e] at h0; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    exact one_dvd _

private theorem sigma_prod_dvd_index_pf4_lc4q {n q₁ q₂ q₃ q₄ : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hp_dvd : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))) :
    σ 1 (q₂ ^ (2 * P.m.factorization q₂)) * σ 1 (q₃ ^ (2 * P.m.factorization q₃)) *
      σ 1 (q₄ ^ (2 * P.m.factorization q₄)) ∣ P.index := by
  have hm_pos := m_pos_lc4q P
  have hS_sub : ({q₁, q₂, q₃, q₄} : Finset ℕ) ⊆ P.m.primeFactors := fun q hq ↦
    (prime_mem_m_of_mem_index_lc4q P (by rwa [hpf])).1
  set S : Finset ℕ := {q₁, q₂, q₃, q₄}
  set R : Finset ℕ := P.m.primeFactors \ S
  have hdisj : Disjoint S R := disjoint_sdiff
  have hunion : S ∪ R = P.m.primeFactors := Finset.union_sdiff_of_subset hS_sub
  have hm2_eq : P.m ^ 2 = (∏ q ∈ S, q ^ (2 * P.m.factorization q)) *
      (∏ q ∈ R, q ^ (2 * P.m.factorization q)) := by
    have hfac : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) = P.m ^ 2 := by
      calc ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q)
          = ∏ q ∈ P.m.primeFactors, (q ^ P.m.factorization q) ^ 2 :=
            Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
        _ = (∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q) ^ 2 :=
            Finset.prod_pow P.m.primeFactors 2 (fun q ↦ q ^ P.m.factorization q)
        _ = P.m ^ 2 := congrArg (· ^ 2) (by
            rw [← Nat.support_factorization]
            exact Nat.prod_factorization_pow_eq_self hm_pos.ne')
    rw [← hfac, ← hunion, Finset.prod_union hdisj]
  have hcop_SR : Nat.Coprime (∏ q ∈ S, q ^ (2 * P.m.factorization q))
      (∏ q ∈ R, q ^ (2 * P.m.factorization q)) := by
    refine Nat.Coprime.prod_left fun a ha ↦ Nat.Coprime.prod_right fun b hb ↦ ?_
    have hap : a.Prime := Nat.prime_of_mem_primeFactors (hS_sub ha)
    have hbp : b.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hb)
    have hne : a ≠ b := fun h ↦ (Finset.disjoint_left.mp hdisj ha) (h ▸ hb)
    exact ((Nat.coprime_primes hap hbp).mpr hne).pow _ _
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (hS_sub (by simp [S]))
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (hS_sub (by simp [S]))
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (hS_sub (by simp [S]))
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors (hS_sub (by simp [S]))
  have hprod_S : ∏ q ∈ S, q ^ (2 * P.m.factorization q) =
      q₁ ^ (2 * P.m.factorization q₁) * (q₂ ^ (2 * P.m.factorization q₂) *
        (q₃ ^ (2 * P.m.factorization q₃) * q₄ ^ (2 * P.m.factorization q₄))) := by
    dsimp only [S]
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton]
  have hσ_S : σ 1 (∏ q ∈ S, q ^ (2 * P.m.factorization q)) =
      σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * (σ 1 (q₂ ^ (2 * P.m.factorization q₂)) *
        (σ 1 (q₃ ^ (2 * P.m.factorization q₃)) * σ 1 (q₄ ^ (2 * P.m.factorization q₄)))) := by
    rw [hprod_S]
    have hc34 : Nat.Coprime (q₃ ^ (2 * P.m.factorization q₃)) (q₄ ^ (2 * P.m.factorization q₄)) :=
      ((Nat.coprime_primes hq₃_p hq₄_p).mpr h34.ne).pow _ _
    have hc234 : Nat.Coprime (q₂ ^ (2 * P.m.factorization q₂))
        (q₃ ^ (2 * P.m.factorization q₃) * q₄ ^ (2 * P.m.factorization q₄)) :=
      (((Nat.coprime_primes hq₂_p hq₃_p).mpr h23.ne).pow _ _).mul_right
        (((Nat.coprime_primes hq₂_p hq₄_p).mpr (lt_trans h23 h34).ne).pow _ _)
    have hc1234 : Nat.Coprime (q₁ ^ (2 * P.m.factorization q₁))
        (q₂ ^ (2 * P.m.factorization q₂) *
          (q₃ ^ (2 * P.m.factorization q₃) * q₄ ^ (2 * P.m.factorization q₄))) :=
      (((Nat.coprime_primes hq₁_p hq₂_p).mpr h12.ne).pow _ _).mul_right
        ((((Nat.coprime_primes hq₁_p hq₃_p).mpr (lt_trans h12 h23).ne).pow _ _).mul_right
          (((Nat.coprime_primes hq₁_p hq₄_p).mpr (lt_trans h12 (lt_trans h23 h34)).ne).pow _ _))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc1234,
      isMultiplicative_sigma.map_mul_of_coprime hc234,
      isMultiplicative_sigma.map_mul_of_coprime hc34]
  have hdvd_pm : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) *
      (σ 1 (q₂ ^ (2 * P.m.factorization q₂)) * σ 1 (q₃ ^ (2 * P.m.factorization q₃)) *
        σ 1 (q₄ ^ (2 * P.m.factorization q₄))) ∣ P.p * P.index := by
    have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
      have h := P.hsigma_m
      rw [hα1, pow_one] at h
      dsimp only [OddPerfectParams.m, OddPerfectParams.index]; rw [h]; ring
    rw [← hσm, hm2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_SR, hσ_S]
    exact ⟨σ 1 (∏ q ∈ R, q ^ (2 * P.m.factorization q)), by ring⟩
  obtain ⟨g, hg⟩ := hp_dvd
  rw [hg, mul_assoc] at hdvd_pm
  have hgdvd := Nat.dvd_of_mul_dvd_mul_left P.hp_prime.pos hdvd_pm
  exact dvd_trans (dvd_mul_left _ g) hgdvd

private theorem factorization_eq_prod3_lc4q {x a b c : ℕ} (hx : 0 < x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : ∀ r, r.Prime → r ∣ x → r = a ∨ r = b ∨ r = c) :
    x = a ^ x.factorization a * b ^ x.factorization b * c ^ x.factorization c := by
  have hpf_sub : x.primeFactors ⊆ {a, b, c} := fun r hr ↦ by
    have := hsub r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hprod : ∏ r ∈ ({a, b, c} : Finset ℕ), r ^ x.factorization r = x := by
    rw [← Finset.prod_subset hpf_sub (fun r _ hr ↦ by
      have : x.factorization r = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, pow_zero])]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hbc),
    Finset.prod_singleton] at hprod
  linarith [hprod]

private theorem factorization_eq_prod2_lc4q {x a b : ℕ} (hx : 0 < x) (hab : a ≠ b)
    (hsub : ∀ r, r.Prime → r ∣ x → r = a ∨ r = b) :
    x = a ^ x.factorization a * b ^ x.factorization b := by
  have hpf_sub : x.primeFactors ⊆ {a, b} := fun r hr ↦ by
    have := hsub r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hprod : ∏ r ∈ ({a, b} : Finset ℕ), r ^ x.factorization r = x := by
    rw [← Finset.prod_subset hpf_sub (fun r _ hr ↦ by
      have : x.factorization r = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, pow_zero])]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hab),
    Finset.prod_singleton] at hprod
  exact hprod.symm

private theorem recip_phi3_delta_bound_lc4q {q₃ q₄ M : ℕ} (hq3 : 5 ≤ q₃) (h34 : q₃ < q₄)
    (hM : M * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1)) :
    q₃ * q₄ < M ∧ M - q₃ * q₄ < 3 * q₄ ∧ M < 2 * (q₃ * q₄) := by
  have hq3_pos : 0 < q₃ := by omega
  have hq4_pos : 0 < q₄ := by omega
  have hprod_pos : 0 < q₃ * q₄ := Nat.mul_pos hq3_pos hq4_pos
  have hgt : q₃ * q₄ * (q₃ * q₄) < M * (q₃ * q₄) := by
    calc q₃ * q₄ * (q₃ * q₄) < (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by nlinarith
      _ = M * q₃ * q₄ := hM.symm
      _ = M * (q₃ * q₄) := by ring
  have hltM : q₃ * q₄ < M := Nat.lt_of_mul_lt_mul_right hgt
  have hΔ_lt : M - q₃ * q₄ < 3 * q₄ := by
    have hmul : (M - q₃ * q₄) * (q₃ * q₄) < (3 * q₄) * (q₃ * q₄) := by
      have hL : (M - q₃ * q₄) * (q₃ * q₄) =
          q₃ ^ 2 * q₄ + q₃ * q₄ ^ 2 + q₃ ^ 2 + q₃ * q₄ + q₄ ^ 2 + q₃ + q₄ + 1 := by
        zify [hltM.le]
        have hMz : (M : ℤ) * (q₃ : ℤ) * (q₄ : ℤ) =
            ((q₃ : ℤ) ^ 2 + q₃ + 1) * ((q₄ : ℤ) ^ 2 + q₄ + 1) := by exact_mod_cast hM
        linarith
      rw [hL]
      have h1 : q₃ ^ 2 * q₄ < q₃ * q₄ ^ 2 := by nlinarith
      have h2 : q₃ ^ 2 + q₃ * q₄ + q₄ ^ 2 + q₃ + q₄ + 1 < q₃ * q₄ ^ 2 := by nlinarith
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hM_lt2 : M < 2 * (q₃ * q₄) := by
    have h3q4 : 3 * q₄ < q₃ * q₄ := by nlinarith
    omega
  exact ⟨hltM, hΔ_lt, hM_lt2⟩

private theorem pow7_gt_poly_lc4q :
    (∀ e, 1 ≤ e → 2 * e + 1 < 7 ^ (2 * e)) ∧
    (∀ e, 2 ≤ e → 9 * (2 * e + 1) ^ 2 < 7 ^ (2 * e)) ∧
    (∀ e, 3 ≤ e → 162 * (2 * e + 1) ^ 3 < 7 ^ (2 * e)) ∧
    (∀ e, 10 ≤ e → 4 * 10 ^ 7 * (2 * e + 1) ^ 7 < 7 ^ (2 * e)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 7 ^ 2 = 49 by decide]
      nlinarith
  · intro e he
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 7 ^ 2 = 49 by decide]
      have hlin : 2 * (k + 1) + 1 ≤ 7 * (2 * k + 1) := by omega
      have hstep : (2 * (k + 1) + 1) ^ 2 ≤ 49 * (2 * k + 1) ^ 2 := by
        calc (2 * (k + 1) + 1) ^ 2 ≤ (7 * (2 * k + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
          _ = 49 * (2 * k + 1) ^ 2 := by ring
      calc 9 * (2 * (k + 1) + 1) ^ 2 ≤ 9 * (49 * (2 * k + 1) ^ 2) := Nat.mul_le_mul_left 9 hstep
        _ = 49 * (9 * (2 * k + 1) ^ 2) := by ring
        _ < 49 * 7 ^ (2 * k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 7 ^ (2 * k) * 49 := by ring
  · intro e he
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 7 ^ 2 = 49 by decide]
      have hlin : 2 * (k + 1) + 1 ≤ 3 * (2 * k + 1) := by omega
      have hcube : (2 * (k + 1) + 1) ^ 3 ≤ 27 * (2 * k + 1) ^ 3 := by
        calc (2 * (k + 1) + 1) ^ 3 ≤ (3 * (2 * k + 1)) ^ 3 := Nat.pow_le_pow_left hlin 3
          _ = 27 * (2 * k + 1) ^ 3 := by ring
      calc 162 * (2 * (k + 1) + 1) ^ 3 ≤ 162 * (27 * (2 * k + 1) ^ 3) := Nat.mul_le_mul_left 162 hcube
        _ = 27 * (162 * (2 * k + 1) ^ 3) := by ring
        _ ≤ 49 * (162 * (2 * k + 1) ^ 3) := Nat.mul_le_mul_right _ (by decide)
        _ < 49 * 7 ^ (2 * k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 7 ^ (2 * k) * 49 := by ring
  · intro e he
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 7 ^ 2 = 49 by decide]
      have hlin : 21 * (2 * (k + 1) + 1) ≤ 23 * (2 * k + 1) := by omega
      have hpow7 : 21 ^ 7 * (2 * (k + 1) + 1) ^ 7 ≤ 23 ^ 7 * (2 * k + 1) ^ 7 := by
        calc 21 ^ 7 * (2 * (k + 1) + 1) ^ 7 = (21 * (2 * (k + 1) + 1)) ^ 7 := (mul_pow _ _ _).symm
          _ ≤ (23 * (2 * k + 1)) ^ 7 := Nat.pow_le_pow_left hlin 7
          _ = 23 ^ 7 * (2 * k + 1) ^ 7 := mul_pow _ _ _
      have hstep : (2 * (k + 1) + 1) ^ 7 ≤ 49 * (2 * k + 1) ^ 7 := by
        have hmul : 21 ^ 7 * (2 * (k + 1) + 1) ^ 7 ≤ 21 ^ 7 * (49 * (2 * k + 1) ^ 7) := by
          have h23 : 23 ^ 7 ≤ 21 ^ 7 * 49 := by norm_num
          calc 21 ^ 7 * (2 * (k + 1) + 1) ^ 7 ≤ 23 ^ 7 * (2 * k + 1) ^ 7 := hpow7
            _ ≤ (21 ^ 7 * 49) * (2 * k + 1) ^ 7 := Nat.mul_le_mul_right _ h23
            _ = 21 ^ 7 * (49 * (2 * k + 1) ^ 7) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc 4 * 10 ^ 7 * (2 * (k + 1) + 1) ^ 7
          ≤ 4 * 10 ^ 7 * (49 * (2 * k + 1) ^ 7) := Nat.mul_le_mul_left _ hstep
        _ = 49 * (4 * 10 ^ 7 * (2 * k + 1) ^ 7) := by ring
        _ < 49 * 7 ^ (2 * k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 7 ^ (2 * k) * 49 := by ring

private theorem qmin_recip_q1_three_case11_lc4q
    {q₂ q₃ q₄ e₂ r s c : ℕ} (hq2_ge7 : 7 ≤ q₂) (hq3_ge13 : 13 ≤ q₃) (hq4_pos : 0 < q₄)
    (he2_pos : 1 ≤ e₂) (hrs_le : r + s ≤ 2 * e₂) (h3c_le : 3 ^ c ≤ 2 * e₂ + 1)
    (hq4_le_phi3 : q₄ ≤ q₃ ^ 2 + q₃ + 1)
    (hdelta1 : q₃ * q₄ < 9 * q₂ ^ (r + s))
    (hdelta2 : 9 * q₂ ^ (r + s) - q₃ * q₄ < 3 * q₄)
    (hdelta3 : 9 * q₂ ^ (r + s) < 2 * (q₃ * q₄))
    (hσ2_lt : 3 ^ c * q₃ * q₄ < 2 * q₂ ^ (2 * e₂))
    (hgeom : 1 + (q₂ - 1) * (3 ^ c * q₃ * q₄) = q₂ ^ (2 * e₂ + 1)) :
    q₄ ≤ 2 * 171 ^ 18 := by
  have hq2_pos : 0 < q₂ := by omega
  have hq3_pos : 0 < q₃ := by omega
  set k : ℕ := 2 * e₂ - (r + s)
  have hk_eq : r + s + k = 2 * e₂ := Nat.add_sub_of_le hrs_le
  have hk_ge1 : 1 ≤ k := by
    by_contra h0
    have hrs_eq : r + s = 2 * e₂ := by omega
    have h1 : q₃ * q₄ < 2 * q₂ ^ (2 * e₂) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left (q₃ * q₄) (pow_pos (by decide : 0 < 3) c))
        (by simpa only [mul_assoc] using hσ2_lt)
    have h2 : 9 * q₂ ^ (2 * e₂) < 2 * (q₃ * q₄) := hrs_eq ▸ hdelta3
    omega
  set Δ : ℕ := 9 * q₂ ^ (r + s) - q₃ * q₄
  have hΔ_eq : 9 * q₂ ^ (r + s) = q₃ * q₄ + Δ := (Nat.add_sub_of_le hdelta1.le).symm
  have hΔ_pos : 1 ≤ Δ := by omega
  have hgeom_eq : 3 ^ c * (q₂ - 1) * (q₃ * q₄) = q₂ ^ (2 * e₂ + 1) - 1 := by
    have : 1 + 3 ^ c * (q₂ - 1) * (q₃ * q₄) = q₂ ^ (2 * e₂ + 1) := by linarith [hgeom]
    omega
  have hpow_split : q₂ ^ (2 * e₂ + 1) = q₂ ^ (r + s) * q₂ ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hmaster : 9 * 3 ^ c * (q₂ - 1) * q₂ ^ (r + s) + 1 =
      q₂ ^ (r + s) * q₂ ^ (k + 1) + 3 ^ c * (q₂ - 1) * Δ := by
    have hmul : 3 ^ c * (q₂ - 1) * (9 * q₂ ^ (r + s)) =
        3 ^ c * (q₂ - 1) * (q₃ * q₄) + 3 ^ c * (q₂ - 1) * Δ := by
      rw [hΔ_eq, mul_add]
    have hge1 : 1 ≤ q₂ ^ (r + s) * q₂ ^ (k + 1) :=
      Nat.mul_pos (pow_pos hq2_pos _) (pow_pos hq2_pos _)
    rw [hgeom_eq, hpow_split] at hmul
    have hL : 3 ^ c * (q₂ - 1) * (9 * q₂ ^ (r + s)) = 9 * 3 ^ c * (q₂ - 1) * q₂ ^ (r + s) := by ring
    omega
  have hgt_qk : q₂ ^ (k + 1) < 9 * 3 ^ c * (q₂ - 1) := by
    have hbig : 1 < 3 ^ c * (q₂ - 1) * Δ := by
      have h1 : 1 ≤ 3 ^ c := one_le_pow₀ (by decide)
      have h2 : 6 ≤ q₂ - 1 := by omega
      calc 1 < 1 * 6 * 1 := by decide
        _ ≤ 3 ^ c * (q₂ - 1) * Δ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hΔ_pos
    have hmul : q₂ ^ (r + s) * q₂ ^ (k + 1) < q₂ ^ (r + s) * (9 * 3 ^ c * (q₂ - 1)) := by
      have hR : q₂ ^ (r + s) * (9 * 3 ^ c * (q₂ - 1)) = 9 * 3 ^ c * (q₂ - 1) * q₂ ^ (r + s) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq2k_lt : q₂ ^ k < 9 * 3 ^ c := by
    have h1 : q₂ ^ k * q₂ < (9 * 3 ^ c) * q₂ := by
      calc q₂ ^ k * q₂ = q₂ ^ (k + 1) := (pow_succ q₂ k).symm
        _ < 9 * 3 ^ c * (q₂ - 1) := hgt_qk
        _ < (9 * 3 ^ c) * q₂ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hq2rs_lt : q₂ ^ (r + s) < 3 * 3 ^ c * (q₂ - 1) * q₄ := by
    set M := 9 * 3 ^ c * (q₂ - 1) - q₂ ^ (k + 1)
    have hM_ge1 : 1 ≤ M := by omega
    have hMeq : M * q₂ ^ (r + s) + 1 = 3 ^ c * (q₂ - 1) * Δ := by
      dsimp only [M]
      zify [hgt_qk.le]
      have hm' : (9 : ℤ) * (3 : ℤ) ^ c * ((q₂ - 1 : ℕ) : ℤ) * (q₂ : ℤ) ^ (r + s) + 1 =
          (q₂ : ℤ) ^ (r + s) * (q₂ : ℤ) ^ (k + 1) + (3 : ℤ) ^ c * ((q₂ - 1 : ℕ) : ℤ) * (Δ : ℤ) := by
        exact_mod_cast hmaster
      linarith
    calc q₂ ^ (r + s) ≤ M * q₂ ^ (r + s) := Nat.le_mul_of_pos_left _ hM_ge1
      _ < 3 ^ c * (q₂ - 1) * Δ := by omega
      _ < 3 ^ c * (q₂ - 1) * (3 * q₄) :=
          Nat.mul_lt_mul_of_pos_left hdelta2 (Nat.mul_pos (pow_pos (by decide) c) (by omega))
      _ = 3 * 3 ^ c * (q₂ - 1) * q₄ := by ring
  have hq2_2e_lt : q₂ ^ (2 * e₂) < 3 * 3 ^ c * (q₂ - 1) * q₂ ^ k * q₄ := by
    calc q₂ ^ (2 * e₂) = q₂ ^ (r + s) * q₂ ^ k := by rw [← pow_add, hk_eq]
      _ < (3 * 3 ^ c * (q₂ - 1) * q₄) * q₂ ^ k :=
          Nat.mul_lt_mul_of_pos_right hq2rs_lt (pow_pos hq2_pos k)
      _ = 3 * 3 ^ c * (q₂ - 1) * q₂ ^ k * q₄ := by ring
  have hq4_cube : 3 * q₄ ^ 3 < 4 * (q₃ * q₄) ^ 2 := by
    have h1 : 3 * q₄ < 4 * q₃ ^ 2 := by
      have hlt : 3 * (q₃ + 1) < q₃ ^ 2 := by
        rw [sq]
        calc 3 * (q₃ + 1) < 4 * q₃ := by omega
          _ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ (by omega)
      omega
    calc 3 * q₄ ^ 3 = (3 * q₄) * q₄ ^ 2 := by ring
      _ < (4 * q₃ ^ 2) * q₄ ^ 2 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hq4_pos 2)
      _ = 4 * (q₃ * q₄) ^ 2 := by ring
  have hgeom_sq : (q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2 < q₂ ^ 2 * q₂ ^ (4 * e₂) := by
    have hlt1 : 3 ^ c * (q₂ - 1) * (q₃ * q₄) < q₂ * q₂ ^ (2 * e₂) := by
      rw [hgeom_eq, pow_succ, mul_comm]
      exact Nat.sub_lt (Nat.mul_pos hq2_pos (pow_pos hq2_pos _)) Nat.zero_lt_one
    have hsq := Nat.pow_lt_pow_left hlt1 (by decide : 2 ≠ 0)
    have hL : (3 ^ c * (q₂ - 1) * (q₃ * q₄)) ^ 2 = (q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm c 2]; ring
    have hR : (q₂ * q₂ ^ (2 * e₂)) ^ 2 = q₂ ^ 2 * q₂ ^ (4 * e₂) := by
      rw [mul_pow, ← pow_mul]; congr 2; ring
    rwa [hL, hR] at hsq
  have hq2_36 : q₂ ^ (2 * e₂) < 36 * 3 ^ c * q₂ ^ 3 * (q₂ ^ k) ^ 3 := by
    have hmul : q₂ ^ (2 * e₂) * (3 ^ (2 * c) * q₂ ^ (4 * e₂)) <
        (36 * 3 ^ c * q₂ ^ 3 * (q₂ ^ k) ^ 3) * (3 ^ (2 * c) * q₂ ^ (4 * e₂)) := by
      have hcube := Nat.pow_lt_pow_left hq2_2e_lt (by decide : 3 ≠ 0)
      have hL : q₂ ^ (2 * e₂) * (3 ^ (2 * c) * q₂ ^ (4 * e₂)) =
          3 ^ (2 * c) * (q₂ ^ (2 * e₂)) ^ 3 := by
        rw [← pow_mul, show 2 * e₂ * 3 = 2 * e₂ + 4 * e₂ by ring, pow_add]; ring
      have hcube_rw : (3 * 3 ^ c * (q₂ - 1) * q₂ ^ k * q₄) ^ 3 =
          9 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 * ((q₂ - 1) ^ 2 * (3 * q₄ ^ 3)) := by ring
      rw [hcube_rw] at hcube
      have hqm1_pos : 0 < q₂ - 1 := by omega
      have hstep1 : 3 ^ (2 * c) * (q₂ ^ (2 * e₂)) ^ 3 <
          36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
            ((q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2) := by
        calc 3 ^ (2 * c) * (q₂ ^ (2 * e₂)) ^ 3
            < 3 ^ (2 * c) * (9 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
                ((q₂ - 1) ^ 2 * (3 * q₄ ^ 3))) :=
              Nat.mul_lt_mul_of_pos_left hcube (pow_pos (by decide) _)
          _ < 3 ^ (2 * c) * (9 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
                ((q₂ - 1) ^ 2 * (4 * (q₃ * q₄) ^ 2))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_pos_left hq4_cube (pow_pos hqm1_pos 2))
                  (by positivity)) (pow_pos (by decide) _)
          _ = 36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
                ((q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2) := by ring
      have hstep2 : 36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
            ((q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2) <
          (36 * 3 ^ c * q₂ ^ 3 * (q₂ ^ k) ^ 3) * (3 ^ (2 * c) * q₂ ^ (4 * e₂)) := by
        have h3c3 : (3 ^ c) ^ 3 = 3 ^ c * 3 ^ (2 * c) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        have hlt2 := Nat.mul_lt_mul_of_pos_left hgeom_sq
          (show 0 < 36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 by positivity)
        have hle3 : (q₂ - 1) * q₂ ^ 2 ≤ q₂ ^ 3 := by
          calc (q₂ - 1) * q₂ ^ 2 ≤ q₂ * q₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le q₂ 1)
            _ = q₂ ^ 3 := by ring
        calc 36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 *
              ((q₂ - 1) ^ 2 * 3 ^ (2 * c) * (q₃ * q₄) ^ 2)
            < 36 * (3 ^ c) ^ 3 * (q₂ - 1) * (q₂ ^ k) ^ 3 * (q₂ ^ 2 * q₂ ^ (4 * e₂)) := hlt2
          _ = 36 * (3 ^ c * 3 ^ (2 * c)) * ((q₂ - 1) * q₂ ^ 2) * (q₂ ^ k) ^ 3 * q₂ ^ (4 * e₂) := by
              rw [h3c3]; ring
          _ ≤ 36 * (3 ^ c * 3 ^ (2 * c)) * q₂ ^ 3 * (q₂ ^ k) ^ 3 * q₂ ^ (4 * e₂) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle3))
          _ = (36 * 3 ^ c * q₂ ^ 3 * (q₂ ^ k) ^ 3) * (3 ^ (2 * c) * q₂ ^ (4 * e₂)) := by ring
      rw [hL]; exact lt_trans hstep1 hstep2
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq2_7poly : q₂ ^ (2 * e₂) < 4 * 10 ^ 7 * (2 * e₂ + 1) ^ 7 := by
    have hq2_le_qk : q₂ ≤ q₂ ^ k := Nat.le_self_pow (by omega) q₂
    have h6 : q₂ ^ 3 * (q₂ ^ k) ^ 3 < (9 * 3 ^ c) ^ 6 := by
      calc q₂ ^ 3 * (q₂ ^ k) ^ 3 ≤ (q₂ ^ k) ^ 3 * (q₂ ^ k) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq2_le_qk 3)
        _ = (q₂ ^ k) ^ 6 := by ring
        _ < (9 * 3 ^ c) ^ 6 := Nat.pow_lt_pow_left hq2k_lt (by decide)
    calc q₂ ^ (2 * e₂) < 36 * 3 ^ c * (q₂ ^ 3 * (q₂ ^ k) ^ 3) := by linarith [hq2_36]
      _ < 36 * 3 ^ c * (9 * 3 ^ c) ^ 6 := Nat.mul_lt_mul_of_pos_left h6 (by positivity)
      _ = (36 * 9 ^ 6) * (3 ^ c) ^ 7 := by rw [mul_pow]; ring
      _ ≤ (4 * 10 ^ 7) * (2 * e₂ + 1) ^ 7 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h3c_le 7)
  have he2_le9 : e₂ ≤ 9 := by
    by_contra h10
    have hlt := lt_of_le_of_lt (Nat.pow_le_pow_left hq2_ge7 (2 * e₂)) hq2_7poly
    exact absurd hlt (not_lt_of_ge (pow7_gt_poly_lc4q.2.2.2 e₂ (by omega)).le)
  have hq2_le171 : q₂ ≤ 171 := by
    have h1 : q₂ ≤ q₂ ^ k := Nat.le_self_pow (by omega) q₂
    have h2 : q₂ ^ k < 9 * (2 * e₂ + 1) := lt_of_lt_of_le hq2k_lt (Nat.mul_le_mul_left 9 h3c_le)
    omega
  have h1 : q₄ ≤ 3 ^ c * q₃ * q₄ := by
    have hpos : 1 ≤ 3 ^ c * q₃ := Nat.mul_pos (pow_pos (by decide) c) hq3_pos
    calc q₄ = 1 * q₄ := (one_mul _).symm
      _ ≤ (3 ^ c * q₃) * q₄ := Nat.mul_le_mul_right q₄ hpos
      _ = 3 ^ c * q₃ * q₄ := by ring
  have h2 : q₂ ^ (2 * e₂) ≤ 171 ^ 18 :=
    le_trans (Nat.pow_le_pow_left hq2_le171 (2 * e₂)) (Nat.pow_le_pow_right (by decide) (by omega))
  exact le_trans h1 (le_trans hσ2_lt.le (Nat.mul_le_mul_left 2 h2))

private theorem qmin_recip_q1_eq_three_rad_bound_lc4q
    {n q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h12 : 3 < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {3, q₂, q₃, q₄})
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1)
    (hd4 : q₄ ∣ σ 1 (q₃ ^ 2)) (hd3 : q₃ ∣ σ 1 (q₄ ^ 2)) :
    radical P.index ≤ (2 * 171 ^ 18) ^ 4 := by
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  set e₂ : ℕ := P.m.factorization q₂
  have he2_pos : 1 ≤ e₂ := (prime_mem_m_of_mem_index_lc4q P hq₂_d).2
  have hσ3_eq : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := sigma_one_prime_sq_lc4q hq₃_p
  have hσ4_eq : σ 1 (q₄ ^ 2) = q₄ ^ 2 + q₄ + 1 := sigma_one_prime_sq_lc4q hq₄_p
  have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := by
    rw [sigma_one_prime_pow hq₂_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₂_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hσ3_pos : 0 < σ 1 (q₃ ^ 2) := by rw [hσ3_eq]; positivity
  have hσ4_pos : 0 < σ 1 (q₄ ^ 2) := by rw [hσ4_eq]; positivity
  have hprod_dvd : σ 1 (q₂ ^ (2 * e₂)) * σ 1 (q₃ ^ 2) * σ 1 (q₄ ^ 2) ∣ P.index := by
    have h := sigma_prod_dvd_index_pf4_lc4q P hα1 h12 h23 h34 hpf hp_dvd
    rwa [he3_1, he4_1, mul_one] at h
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hfac_d_le : ∀ q, P.index.factorization q ≤ 2 * P.m.factorization q := fun q ↦ by
    have h1 := (Nat.factorization_le_iff_dvd (index_pos_lc4q P).ne'
      (pow_ne_zero 2 (m_pos_lc4q P).ne')).mpr hd_m2 q
    simpa only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
  have hfac_sum : ∀ q, (σ 1 (q₂ ^ (2 * e₂))).factorization q +
      (σ 1 (q₃ ^ 2)).factorization q + (σ 1 (q₄ ^ 2)).factorization q ≤ 2 * P.m.factorization q := fun q ↦ by
    have h1 := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.mul_pos hσ2_pos hσ3_pos) hσ4_pos).ne' (index_pos_lc4q P).ne').mpr hprod_dvd q
    rw [Nat.factorization_mul (Nat.mul_pos hσ2_pos hσ3_pos).ne' hσ4_pos.ne',
      Nat.factorization_mul hσ2_pos.ne' hσ3_pos.ne', add_apply, add_apply] at h1
    exact le_trans h1 (hfac_d_le q)
  have hq3_mod : q₃ % 3 = 1 := prime_mod3_eq1_of_dvd_phi3_lc4q hq₃_p (lt_trans h12 h23) (hσ4_eq ▸ hd3)
  have hq4_mod : q₄ % 3 = 1 :=
    prime_mod3_eq1_of_dvd_phi3_lc4q hq₄_p (lt_trans h12 (lt_trans h23 h34)) (hσ3_eq ▸ hd4)
  have hv3_σ3 : (σ 1 (q₃ ^ 2)).factorization 3 = 1 := by
    rw [hσ3_eq]
    have h3 : 3 ∣ q₃ ^ 2 + q₃ + 1 := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod (q₃ ^ 2 + q₃), Nat.add_mod (q₃ ^ 2), Nat.pow_mod, hq3_mod])
    have hge1 := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
    have hlt2 : ¬ 2 ≤ (q₃ ^ 2 + q₃ + 1).factorization 3 := fun h2 ↦
      not_nine_dvd_phi3_lc4q q₃ ((Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
    omega
  have hv3_σ4 : (σ 1 (q₄ ^ 2)).factorization 3 = 1 := by
    rw [hσ4_eq]
    have h3 : 3 ∣ q₄ ^ 2 + q₄ + 1 := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod (q₄ ^ 2 + q₄), Nat.add_mod (q₄ ^ 2), Nat.pow_mod, hq4_mod])
    have hge1 := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
    have hlt2 : ¬ 2 ≤ (q₄ ^ 2 + q₄ + 1).factorization 3 := fun h2 ↦
      not_nine_dvd_phi3_lc4q q₄ ((Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
    omega
  have hv4_σ3 : (σ 1 (q₃ ^ 2)).factorization q₄ = 1 := by
    have hge1 := (hq₄_p.dvd_iff_one_le_factorization hσ3_pos.ne').mp hd4
    have hlt2 : ¬ 2 ≤ (σ 1 (q₃ ^ 2)).factorization q₄ := fun h2 ↦ by
      have hsq : q₄ ^ 2 ∣ q₃ ^ 2 + q₃ + 1 :=
        hσ3_eq ▸ (hq₄_p.pow_dvd_iff_le_factorization hσ3_pos.ne').mpr h2
      have hle := Nat.le_of_dvd (by positivity) hsq
      have hq4_ge : q₃ + 2 ≤ q₄ := by omega
      nlinarith
    omega
  have hv3_σ4_q3 : (σ 1 (q₄ ^ 2)).factorization q₃ = 1 := by
    have hge1 := (hq₃_p.dvd_iff_one_le_factorization hσ4_pos.ne').mp hd3
    have hle2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≤ 2 := by have := hfac_sum q₃; omega
    have hne2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≠ 2 := fun h2 ↦
      phi3_reciprocal_no_sq_dvd_pure_nat q₃ q₄ hq₃_p hq₄_p h34
        ⟨hσ3_eq ▸ hd4, hσ4_eq ▸ (hq₃_p.pow_dvd_iff_le_factorization hσ4_pos.ne').mpr (by omega)⟩
    omega
  set r := (σ 1 (q₃ ^ 2)).factorization q₂
  set s := (σ 1 (q₄ ^ 2)).factorization q₂
  set c := (σ 1 (q₂ ^ (2 * e₂))).factorization 3
  set α₃ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₃
  set α₄ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₄
  have hrs_le : r + s ≤ 2 * e₂ := by have := hfac_sum q₂; omega
  have hα3_le : α₃ ≤ 1 := by have := hfac_sum q₃; omega
  have hα4_le : α₄ ≤ 1 := by have := hfac_sum q₄; omega
  have h3c_le : 3 ^ c ≤ 2 * e₂ + 1 :=
    Nat.le_of_dvd (by omega) (lte_three_pow_dvd_sigma_prime_pow_lc4q hq₂_p h12 e₂)
  have hσ3_fac : q₃ ^ 2 + q₃ + 1 = 3 * q₂ ^ r * q₄ := by
    have hfac := factorization_eq_prod3_lc4q hσ3_pos (by omega : 3 ≠ q₂)
      (by omega : 3 ≠ q₄) (by omega : q₂ ≠ q₄) fun p hp hpσ ↦ by
        have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
            (index_pos_lc4q P).ne'⟩
        rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
        rcases hpd with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
          exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₃_p.not_dvd_one)
        · exact Or.inr (Or.inr rfl)
    rw [hv3_σ3, hv4_σ3, pow_one, pow_one] at hfac
    change σ 1 (q₃ ^ 2) = 3 * q₂ ^ r * q₄ at hfac
    rwa [hσ3_eq] at hfac
  have hσ4_fac : q₄ ^ 2 + q₄ + 1 = 3 * q₂ ^ s * q₃ := by
    have hfac := factorization_eq_prod3_lc4q hσ4_pos (by omega : 3 ≠ q₂)
      (by omega : 3 ≠ q₃) (by omega : q₂ ≠ q₃) fun p hp hpσ ↦ by
        have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4q P).ne'⟩
        rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
        rcases hpd with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
          exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₄_p.not_dvd_one)
    rw [hv3_σ4, hv3_σ4_q3, pow_one, pow_one] at hfac
    change σ 1 (q₄ ^ 2) = 3 * q₂ ^ s * q₃ at hfac
    rwa [hσ4_eq] at hfac
  have hσ2_fac : σ 1 (q₂ ^ (2 * e₂)) = 3 ^ c * q₃ ^ α₃ * q₄ ^ α₄ := by
    refine factorization_eq_prod3_lc4q hσ2_pos (by omega : 3 ≠ q₃)
      (by omega : 3 ≠ q₄) h34.ne fun p hp hpσ ↦ ?_
    have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
        (index_pos_lc4q P).ne'⟩
    rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
    rcases hpd with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have hcop := coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)
      exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₂_p.not_dvd_one)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hprod_phi3 : 9 * q₂ ^ (r + s) * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by
    rw [hσ3_fac, hσ4_fac, pow_add]; ring
  have hq3_ge7 : 7 ≤ q₃ := by omega
  have hdelta := recip_phi3_delta_bound_lc4q (by omega : 5 ≤ q₃) h34 hprod_phi3
  have hrs_ge1 : 1 ≤ r + s := by
    by_contra h0
    have hzero : r + s = 0 := by omega
    have hlt9 : q₃ * q₄ < 9 := by simpa only [hzero, pow_zero, mul_one] using hdelta.1
    nlinarith
  have hq2_mod : q₂ % 3 = 1 := by
    rcases (by omega : 1 ≤ r ∨ 1 ≤ s) with hr1 | hs1
    · exact prime_mod3_eq1_of_dvd_phi3_lc4q hq₂_p h12
        (by rw [hσ3_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) 3) q₄)
    · exact prime_mod3_eq1_of_dvd_phi3_lc4q hq₂_p h12
        (by rw [hσ4_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) 3) q₃)
  have hq2_odd : q₂ % 2 = 1 := Nat.odd_iff.mp (hq₂_p.odd_of_ne_two (by omega))
  have hq3_odd : q₃ % 2 = 1 := Nat.odd_iff.mp (hq₃_p.odd_of_ne_two (by omega))
  have hq2_ge7 : 7 ≤ q₂ := by omega
  have hq3_ge13 : 13 ≤ q₃ := by omega
  have hq2_pow_lt_σ : q₂ ^ (2 * e₂) < σ 1 (q₂ ^ (2 * e₂)) := by
    rw [sigma_one_prime_pow hq₂_p, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (2 * e₂), q₂ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₂_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hσ2_lt_2pow : σ 1 (q₂ ^ (2 * e₂)) < 2 * q₂ ^ (2 * e₂) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
    have hmul : (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂)) < (q₂ - 1) * (2 * q₂ ^ (2 * e₂)) := by
      have hL : (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂)) = q₂ ^ (2 * e₂ + 1) - 1 := by omega
      rw [hL, pow_succ]
      have hqle : q₂ ≤ 2 * (q₂ - 1) := by omega
      calc q₂ ^ (2 * e₂) * q₂ - 1 < q₂ ^ (2 * e₂) * q₂ :=
            Nat.sub_lt (Nat.mul_pos (pow_pos hq₂_p.pos _) hq₂_p.pos) Nat.zero_lt_one
        _ ≤ q₂ ^ (2 * e₂) * (2 * (q₂ - 1)) := Nat.mul_le_mul_left _ hqle
        _ = (q₂ - 1) * (2 * q₂ ^ (2 * e₂)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq3q4_lt_9 : q₃ * q₄ < 9 * q₂ ^ (2 * e₂) :=
    lt_of_lt_of_le hdelta.1 (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right hq₂_p.pos hrs_le))
  obtain ⟨B171, hB171⟩ : ∃ x : ℕ, x = 2 * 171 ^ 18 := ⟨_, rfl⟩
  have hrad_of_q4 : q₄ ≤ B171 → radical P.index ≤ (2 * 171 ^ 18) ^ 4 := fun hq4_le ↦ by
    have hrad := (rad_div_eq_mul3_of_pf4_lc4q P h12.ne (lt_trans h12 h23).ne
      (lt_trans h12 (lt_trans h23 h34)).ne h23.ne (lt_trans h23 h34).ne h34.ne hpf).1
    rw [hrad, ← hB171]
    have h3le : 3 ≤ B171 := le_trans (by omega) hq4_le
    have h2le : q₂ ≤ B171 := le_trans (lt_trans h23 h34).le hq4_le
    have hq3le : q₃ ≤ B171 := le_trans h34.le hq4_le
    calc 3 * q₂ * q₃ * q₄ ≤ B171 * B171 * B171 * B171 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3le h2le) hq3le) hq4_le
      _ = B171 ^ 4 := by ring
  have hq4_le_phi3 : q₄ ≤ q₃ ^ 2 + q₃ + 1 := by
    have h1 : 1 ≤ 3 * q₂ ^ r := Nat.mul_pos (by decide) (pow_pos hq₂_p.pos r)
    calc q₄ = 1 * q₄ := (one_mul _).symm
      _ ≤ (3 * q₂ ^ r) * q₄ := Nat.mul_le_mul_right q₄ h1
      _ = q₃ ^ 2 + q₃ + 1 := hσ3_fac.symm
  obtain ⟨hp7_1, hp7_2, hp7_3, hp7_7⟩ := pow7_gt_poly_lc4q
  -- Case split on `(α₃, α₄) ∈ {0, 1} × {0, 1}`.
  rcases (by omega : α₃ = 0 ∨ α₃ = 1) with hα3 | hα3 <;>
    rcases (by omega : α₄ = 0 ∨ α₄ = 1) with hα4 | hα4
  · -- `(0, 0)`: `q₂ ^ (2*e₂) < 3^c ≤ 2*e₂ + 1`, impossible.
    rw [hσ2_fac, hα3, hα4, pow_zero, pow_zero, mul_one, mul_one] at hq2_pow_lt_σ
    have hlt := lt_of_le_of_lt (Nat.pow_le_pow_left hq2_ge7 (2 * e₂)) (lt_of_lt_of_le hq2_pow_lt_σ h3c_le)
    exact absurd hlt (not_lt_of_ge (hp7_1 e₂ he2_pos).le)
  · -- `(0, 1)`: `q₂ ^ (2*e₂) < 162 * (2*e₂ + 1) ^ 3` ⇒ `e₂ ≤ 2, q₂ ≤ 142`.
    rw [hσ2_fac, hα3, hα4, pow_zero, pow_one, mul_one] at hq2_pow_lt_σ hσ2_lt_2pow
    have hq4_lt_2sq : q₄ < 2 * q₃ ^ 2 := by
      have hlt : q₃ + 1 < q₃ ^ 2 := by
        rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
      omega
    have hq4_cube : q₄ ^ 3 < 162 * q₂ ^ (4 * e₂) := by
      calc q₄ ^ 3 = q₄ * q₄ ^ 2 := by ring
        _ < (2 * q₃ ^ 2) * q₄ ^ 2 := Nat.mul_lt_mul_of_pos_right hq4_lt_2sq (pow_pos hq₄_p.pos 2)
        _ = 2 * (q₃ * q₄) ^ 2 := by ring
        _ < 2 * (9 * q₂ ^ (2 * e₂)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq3q4_lt_9 (by decide)) (by decide)
        _ = 162 * q₂ ^ (4 * e₂) := by rw [mul_pow, ← pow_mul]; ring
    have hq2_bd : q₂ ^ (2 * e₂) < 162 * (2 * e₂ + 1) ^ 3 := by
      have hmul : q₂ ^ (2 * e₂) * q₂ ^ (4 * e₂) < (162 * (2 * e₂ + 1) ^ 3) * q₂ ^ (4 * e₂) := by
        calc q₂ ^ (2 * e₂) * q₂ ^ (4 * e₂) = (q₂ ^ (2 * e₂)) ^ 3 := by
              rw [← pow_add, ← pow_mul]; congr 1; ring
          _ < (3 ^ c * q₄) ^ 3 := Nat.pow_lt_pow_left hq2_pow_lt_σ (by decide)
          _ = (3 ^ c) ^ 3 * q₄ ^ 3 := mul_pow _ _ _
          _ ≤ (2 * e₂ + 1) ^ 3 * q₄ ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3c_le 3)
          _ < (2 * e₂ + 1) ^ 3 * (162 * q₂ ^ (4 * e₂)) :=
              Nat.mul_lt_mul_of_pos_left hq4_cube (by positivity)
          _ = (162 * (2 * e₂ + 1) ^ 3) * q₂ ^ (4 * e₂) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have he2_le2 : e₂ ≤ 2 := by
      by_contra h3
      have hlt := lt_of_le_of_lt (Nat.pow_le_pow_left hq2_ge7 (2 * e₂)) hq2_bd
      exact absurd hlt (not_lt_of_ge (hp7_3 e₂ (by omega)).le)
    have hq2_le142 : q₂ ≤ 142 := by
      have hsq : q₂ ^ 2 ≤ q₂ ^ (2 * e₂) := Nat.pow_le_pow_right hq₂_p.pos (by omega)
      have hlt : q₂ ^ 2 < 162 * 5 ^ 3 := lt_of_le_of_lt hsq (lt_of_lt_of_le hq2_bd
        (Nat.mul_le_mul_left 162 (Nat.pow_le_pow_left (by omega) 3)))
      by_contra hgt
      have h143 : 143 ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hq4_le : q₄ ≤ B171 := by
      rw [hB171]
      have h1 : q₄ ≤ 3 ^ c * q₄ := Nat.le_mul_of_pos_left q₄ (pow_pos (by decide) c)
      have h2 : q₂ ^ (2 * e₂) ≤ 171 ^ 18 :=
        le_trans (Nat.pow_le_pow_left (by omega) (2 * e₂)) (Nat.pow_le_pow_right (by decide) (by omega))
      exact le_trans h1 (le_trans hσ2_lt_2pow.le (Nat.mul_le_mul_left 2 h2))
    exact hrad_of_q4 hq4_le
  · -- `(1, 0)`: `q₂ ^ (2*e₂) < 9 * (2*e₂ + 1) ^ 2` ⇒ `e₂ = 1, q₂ ≤ 8`.
    rw [hσ2_fac, hα3, hα4, pow_one, pow_zero, mul_one] at hq2_pow_lt_σ hσ2_lt_2pow
    have hq3_sq : q₃ ^ 2 < 9 * q₂ ^ (2 * e₂) :=
      lt_trans (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h34 hq₃_p.pos) hq3q4_lt_9
    have hq2_bd : q₂ ^ (2 * e₂) < 9 * (2 * e₂ + 1) ^ 2 := by
      have hmul : q₂ ^ (2 * e₂) * q₂ ^ (2 * e₂) < (9 * (2 * e₂ + 1) ^ 2) * q₂ ^ (2 * e₂) := by
        calc q₂ ^ (2 * e₂) * q₂ ^ (2 * e₂) = (q₂ ^ (2 * e₂)) ^ 2 := by ring
          _ < (3 ^ c * q₃) ^ 2 := Nat.pow_lt_pow_left hq2_pow_lt_σ (by decide)
          _ = (3 ^ c) ^ 2 * q₃ ^ 2 := mul_pow _ _ _
          _ ≤ (2 * e₂ + 1) ^ 2 * q₃ ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3c_le 2)
          _ < (2 * e₂ + 1) ^ 2 * (9 * q₂ ^ (2 * e₂)) :=
              Nat.mul_lt_mul_of_pos_left hq3_sq (by positivity)
          _ = (9 * (2 * e₂ + 1) ^ 2) * q₂ ^ (2 * e₂) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have he2_1 : e₂ = 1 := by
      by_contra hne
      have hlt := lt_of_le_of_lt (Nat.pow_le_pow_left hq2_ge7 (2 * e₂)) hq2_bd
      exact absurd hlt (not_lt_of_ge (hp7_2 e₂ (by omega)).le)
    have hq2_le8 : q₂ ≤ 8 := by
      rw [he2_1, mul_one] at hq2_bd
      by_contra hgt
      have h9 : 9 ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hq3_lt : q₃ < 2 * 8 ^ 2 := by
      have h1 : q₃ ≤ 3 ^ c * q₃ := Nat.le_mul_of_pos_left q₃ (pow_pos (by decide) c)
      rw [he2_1, mul_one] at hσ2_lt_2pow
      have h2 : q₂ ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left hq2_le8 2
      omega
    have hq4_le : q₄ ≤ B171 := by
      rw [hB171]
      have h4 : q₃ ^ 2 + q₃ + 1 ≤ 2 * 171 ^ 2 := by
        have hsq : q₃ ^ 2 ≤ 128 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have h5 : 2 * 171 ^ 2 ≤ 2 * 171 ^ 18 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by decide))
      exact le_trans hq4_le_phi3 (le_trans h4 h5)
    exact hrad_of_q4 hq4_le
  · -- `(1, 1)`: `σ(q₂^(2e₂)) = 3^c * q₃ * q₄`.
    rw [hσ2_fac, hα3, hα4, pow_one, pow_one] at hσ2_lt_2pow
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
    rw [hσ2_fac, hα3, hα4, pow_one, pow_one] at hgeom
    exact hrad_of_q4 (hB171 ▸ qmin_recip_q1_three_case11_lc4q hq2_ge7 hq3_ge13 hq₄_p.pos he2_pos
      hrs_le h3c_le hq4_le_phi3 hdelta.1 hdelta.2.1 hdelta.2.2 hσ2_lt_2pow hgeom)

private theorem qmin_recip_ndvd_not_both_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q₄ r s : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq1_ge5 : 5 ≤ q₁) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₁_m : q₁ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1)
    (hr_ge1 : 1 ≤ r) (hs_gt : r + 1 ≤ s) (hrs_le : r + s ≤ 2 * P.m.factorization q₂)
    (hσ3_fac : q₃ ^ 2 + q₃ + 1 = q₂ ^ r * q₄) (hσ4_fac : q₄ ^ 2 + q₄ + 1 = q₂ ^ s * q₃)
    (hq3q4_lt : q₃ * q₄ < q₂ ^ (r + s))
    (hndvd_both : ¬ (q₃ * q₄ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))))
    (hdiv4 : ∀ p, p.Prime → p ∣ σ 1 (q₄ ^ 2) → p ∣ q₂ * q₃)
    (hdiv2 : ∀ p, p.Prime → p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) → p ∣ q₁ * q₃ * q₄) :
    let K48 := K (1 / 48) ^ 48
    let C_q2 := K48 ^ 3 * (8 : ℝ) ^ 49
    let C_p2 := (8 : ℝ) ^ 83 * C_q2 ^ 15
    let M1_e2 := (K (1 / 96) ^ 288) ^ 249 * C_p2 ^ 291
    let R_e2 := M1_e2 * (C_p2 * M1_e2 ^ 2205)
    let C_q3 := K48 ^ 46 * K48 ^ 1
    let C_q4 := K48 ^ 2159 * C_q3 ^ 49
    let M2_ge3 := K48 ^ 99314 * C_q4 ^ 49
    let R_ge3 := (C_q4 * M2_ge3 ^ 331338) ^ 4
    (radical P.index : ℝ) < max R_e2 R_ge3 ∨ n < nielBound_lc4q 42 := by
  intro K48 C_q2 C_p2 M1_e2 R_e2 C_q3 C_q4 M2_ge3 R_ge3
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK96_p : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hC_q2_pos : 0 < C_q2 := by positivity
  have hC_p2_pos : 0 < C_p2 := by positivity
  have hC_q3_pos : 0 < C_q3 := by positivity
  have hC_q4_pos : 0 < C_q4 := by positivity
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have hrad_1 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne h13.ne h14.ne h23.ne h24.ne h34.ne hpf
  set e₂ : ℕ := P.m.factorization q₂
  have hrs_ge3 : 3 ≤ r + s := by
    by_contra hlt3
    have hle2 : q₂ ^ (r + s) ≤ q₂ ^ 2 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
    have hq2sq : q₂ ^ 2 < q₃ * q₄ := by rw [sq]; exact Nat.mul_lt_mul'' h23 h24
    omega
  have he2_ge2 : 2 ≤ e₂ := by omega
  -- `¬ (q₃ * q₄ ∣ σ(q₂^(2e₂)))` ⇒ `abc(q₂, 48)` with `M_rad ≤ q₁ * q₄`.
  have hq2_abc48 : (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2) < K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hor : ¬ (q₃ ∣ σ 1 (q₂ ^ (2 * e₂))) ∨ ¬ (q₄ ∣ σ 1 (q₂ ^ (2 * e₂))) := by
      by_contra hboth
      push Not at hboth
      exact hndvd_both (((Nat.coprime_primes hq₃_p hq₄_p).mpr h34.ne).mul_dvd_of_dvd_of_dvd hboth.1 hboth.2)
    rcases hor with hnd3 | hnd4
    · have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 48 (by omega) q₂ e₂ (q₁ * q₄) hq₂_p (by omega)
        (Nat.mul_pos hq₁_p.pos hq₄_p.pos) fun p hp hpσ ↦ by
          have h1 := hdiv2 p hp hpσ
          rcases hp.dvd_mul.mp h1 with h13d | hp4
          · rcases hp.dvd_mul.mp h13d with hp1 | hp3
            · exact dvd_mul_of_dvd_left hp1 q₄
            · have hp_eq : p = q₃ := (hq₃_p.eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one
              exact absurd (hp_eq ▸ hpσ) hnd3
          · exact dvd_mul_of_dvd_right hp4 q₁
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by norm_num] at hraw
      simpa only [Nat.cast_mul] using hraw
    · have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 48 (by omega) q₂ e₂ (q₁ * q₃) hq₂_p (by omega)
        (Nat.mul_pos hq₁_p.pos hq₃_p.pos) fun p hp hpσ ↦ by
          have h1 := hdiv2 p hp hpσ
          rcases hp.dvd_mul.mp h1 with h13d | hp4
          · exact h13d
          · have hp_eq : p = q₄ := (hq₄_p.eq_one_or_self_of_dvd p hp4).resolve_left hp.ne_one
            exact absurd (hp_eq ▸ hpσ) hnd4
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by norm_num] at hraw
      have hlt13 : ((q₁ * q₃ : ℕ) : ℝ) < (q₁ : ℝ) * (q₄ : ℝ) := by
        have : q₁ * q₃ < q₁ * q₄ := Nat.mul_lt_mul_of_pos_left h34 hq₁_p.pos
        exact_mod_cast this
      exact lt_trans hraw (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt13 (Nat.cast_nonneg _) (by omega)) hK48_pos)
  by_cases he2_2 : e₂ = 2
  · -- Subcase `e₂ = 2`: `r = 1, s ≤ 3` ⇒ `q₃^3 < q₂^5, q₄^3 < 8*q₂^7` ⇒ kills `17 ≤ e₁`, else Nielsen.
    have hr1 : r = 1 := by omega
    have hs3 : s ≤ 3 := by omega
    have hq3_cube : q₃ ^ 3 < q₂ ^ 5 := by
      have h1 : q₃ ^ 2 < q₂ * q₄ := by rw [hr1, pow_one] at hσ3_fac; omega
      have h2 : q₄ ^ 2 < q₂ ^ 3 * q₃ := by
        have hle : q₂ ^ s ≤ q₂ ^ 3 := Nat.pow_le_pow_right hq₂_p.pos hs3
        calc q₄ ^ 2 < q₄ ^ 2 + q₄ + 1 := by omega
          _ = q₂ ^ s * q₃ := hσ4_fac
          _ ≤ q₂ ^ 3 * q₃ := Nat.mul_le_mul_right q₃ hle
      have hmul : q₃ ^ 3 * q₃ < q₂ ^ 5 * q₃ := by
        calc q₃ ^ 3 * q₃ = (q₃ ^ 2) ^ 2 := by ring
          _ < (q₂ * q₄) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
          _ = q₂ ^ 2 * q₄ ^ 2 := mul_pow _ _ _
          _ < q₂ ^ 2 * (q₂ ^ 3 * q₃) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos hq₂_p.pos 2)
          _ = q₂ ^ 5 * q₃ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hq4_cube : q₄ ^ 3 < 8 * q₂ ^ 7 := by
      have h1 : q₂ * q₄ < 2 * q₃ ^ 2 := by
        rw [hr1, pow_one] at hσ3_fac
        have : q₃ + 1 < q₃ ^ 2 := by
          rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
        omega
      have hmul : q₂ ^ 3 * q₄ ^ 3 < q₂ ^ 3 * (8 * q₂ ^ 7) := by
        calc q₂ ^ 3 * q₄ ^ 3 = (q₂ * q₄) ^ 3 := (mul_pow _ _ _).symm
          _ < (2 * q₃ ^ 2) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 8 * (q₃ ^ 3) ^ 2 := by ring
          _ < 8 * (q₂ ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq3_cube (by decide)) (by decide)
          _ = q₂ ^ 3 * (8 * q₂ ^ 7) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_83 : (q₂ : ℝ) ^ 83 < C_q2 * (q₁ : ℝ) ^ 147 := by
      rw [he2_2, show (2 * 2 - 1) * 48 - 2 = 142 by norm_num] at hq2_abc48
      have hcube := pow_lt_pow_left₀ hq2_abc48 (by positivity) (by decide : 3 ≠ 0)
      have hq4_r : (q₄ : ℝ) ^ 3 < 8 * (q₂ : ℝ) ^ 7 := by exact_mod_cast hq4_cube
      have hcomb : (q₂ : ℝ) ^ 83 * (q₂ : ℝ) ^ 343 < (C_q2 * (q₁ : ℝ) ^ 147) * (q₂ : ℝ) ^ 343 := by
        calc (q₂ : ℝ) ^ 83 * (q₂ : ℝ) ^ 343 = ((q₂ : ℝ) ^ 142) ^ 3 := by
              rw [pow_mul_pow_eq_lc4q (by norm_num : 83 + 343 = 426),
                pow_pow_eq_lc4q (by norm_num : 142 * 3 = 426)]
          _ < (K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49) ^ 3 := hcube
          _ = K48 ^ 3 * (q₁ : ℝ) ^ 147 * ((q₄ : ℝ) ^ 3) ^ 49 := by
              rw [mul_pow, mul_pow, mul_pow, pow_pow_eq_lc4q (by norm_num : 49 * 3 = 147),
                pow_pow_eq_lc4q (by norm_num : 49 * 3 = 147),
                pow_pow_eq_lc4q (by norm_num : 3 * 49 = 147), mul_assoc]
          _ < K48 ^ 3 * (q₁ : ℝ) ^ 147 * (8 * (q₂ : ℝ) ^ 7) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq4_r (by positivity) (by omega))
                (mul_pos (pow_pos hK48_pos 3) (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 147))
          _ = (C_q2 * (q₁ : ℝ) ^ 147) * (q₂ : ℝ) ^ 343 := by
              dsimp only [C_q2]; rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 7 * 49 = 343)]
              have hre : ∀ a b c d : ℝ, a * b * (c * d) = (a * c * b) * d := fun a b c d ↦ by ring
              exact hre _ _ _ _
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    have hprod_249 : ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 249 < C_p2 * (q₁ : ℝ) ^ 2205 := by
      have hprod3 : (q₂ * q₃ * q₄) ^ 3 < 8 * q₂ ^ 15 := by
        calc (q₂ * q₃ * q₄) ^ 3 = q₂ ^ 3 * q₃ ^ 3 * q₄ ^ 3 := by ring
          _ < q₂ ^ 3 * q₂ ^ 5 * (8 * q₂ ^ 7) :=
              Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hq3_cube (pow_pos hq₂_p.pos 3)) hq4_cube
          _ = 8 * q₂ ^ 15 := by ring
      have hprod3_r : ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 3 < 8 * (q₂ : ℝ) ^ 15 := by exact_mod_cast hprod3
      have h83 := pow_lt_pow_left₀ hprod3_r (by positivity) (by omega : 83 ≠ 0)
      have h15 := pow_lt_pow_left₀ hq2_83 (by positivity) (by omega : 15 ≠ 0)
      calc ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 249 = (((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 3) ^ 83 :=
            (pow_pow_eq_lc4q (by norm_num : 3 * 83 = 249)).symm
        _ < (8 * (q₂ : ℝ) ^ 15) ^ 83 := h83
        _ = (8 : ℝ) ^ 83 * ((q₂ : ℝ) ^ 83) ^ 15 := by
            rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 15 * 83 = 1245),
              pow_pow_eq_lc4q (by norm_num : 83 * 15 = 1245)]
        _ < (8 : ℝ) ^ 83 * (C_q2 * (q₁ : ℝ) ^ 147) ^ 15 :=
            mul_lt_mul_of_pos_left h15 (by positivity)
        _ = C_p2 * (q₁ : ℝ) ^ 2205 := by
            dsimp only [C_p2]; rw [mul_pow, pow_pow_eq_lc4q (by norm_num : 147 * 15 = 2205), mul_assoc]
    by_cases he1_17 : 17 ≤ P.m.factorization q₁
    · refine Or.inl (lt_of_lt_of_le ?_ (le_max_left _ _))
      have hq1_2708 : (q₁ : ℝ) ^ 2708 < K (1 / 96) ^ 288 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
        have hraw := elim_g_abc96_lc4q K hABC hodd hperf P hα1 hq₁_m hp_dvd (by omega)
        rw [hrad_1.2] at hraw
        have hcast : ((q₂ * q₃ * q₄ : ℕ) : ℝ) = (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by push_cast; ring
        rw [hcast] at hraw
        exact lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)) hraw
      have hq1_lt : (q₁ : ℝ) < M1_e2 := elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₁_p.one_le)
        (mul_pos (mul_pos (Nat.cast_pos.mpr hq₂_p.pos) (Nat.cast_pos.mpr hq₃_p.pos))
          (Nat.cast_pos.mpr hq₄_p.pos))
        (pow_pos hK96_p 288) hC_p2_pos (by omega) (by omega) (by omega)
        (by norm_num : 32637 + 291 * 2205 = 2708 * 249) hq1_2708 hprod_249
      have h234_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
        have h1 : 1 ≤ q₂ * q₃ * q₄ := Nat.mul_pos (Nat.mul_pos hq₂_p.pos hq₃_p.pos) hq₄_p.pos
        exact_mod_cast h1
      have h234_lt : (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) < C_p2 * M1_e2 ^ 2205 :=
        lt_of_le_of_lt (real_le_pow_lc4q (k := 249) h234_ge1 (by omega))
          (lt_trans hprod_249 (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hq1_lt (Nat.cast_nonneg _) (by omega)) hC_p2_pos))
      have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) := by
        rw [hrad_1.1]; push_cast; ring
      rw [hrad_r]
      exact mul_lt_mul'' hq1_lt h234_lt (Nat.cast_nonneg _) (by positivity)
    · have hsum_le20 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 20 := by
        rw [sum_pf4_lc4q P h12 h23 h34 hpf]; omega
      have hn42 := niel_bound_of_sum_le_lc4q hodd hperf P hα1 hq₁_m hp_dvd hsum_le20
      rw [show 2 * 20 + 2 = 42 by decide] at hn42
      exact Or.inr hn42
  -- Subcase `3 ≤ e₂`: direct kill at `N = 48` (`189 * 99314 - 49 * 331338 = 2534784 > 0`).
  refine Or.inl (lt_of_lt_of_le ?_ (le_max_right _ _))
  have he2_ge3 : 3 ≤ e₂ := by omega
  have hq3_48 : (q₃ : ℝ) ^ 48 < K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1 := by
    have hq3q4_e2 : q₃ * q₄ < q₂ ^ (2 * e₂) :=
      lt_of_lt_of_le hq3q4_lt (Nat.pow_le_pow_right hq₂_p.pos hrs_le)
    have hq3q4_r : (q₃ : ℝ) * (q₄ : ℝ) < (q₂ : ℝ) ^ (2 * e₂) := by exact_mod_cast hq3q4_e2
    have hq1_r : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
    have hcomb : (q₃ : ℝ) ^ 48 * (q₄ : ℝ) ^ 48 < (K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1) * (q₄ : ℝ) ^ 48 := by
      have hexp : (2 * e₂ - 1) * 48 - 2 + 50 = 2 * e₂ * 48 := by omega
      calc (q₃ : ℝ) ^ 48 * (q₄ : ℝ) ^ 48 = ((q₃ : ℝ) * (q₄ : ℝ)) ^ 48 := (mul_pow _ _ _).symm
        _ < ((q₂ : ℝ) ^ (2 * e₂)) ^ 48 := pow_lt_pow_left₀ hq3q4_r (by positivity) (by omega)
        _ = (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2) * (q₂ : ℝ) ^ 50 := by rw [← pow_mul, ← pow_add, hexp]
        _ < (K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49) * (q₂ : ℝ) ^ 50 :=
            mul_lt_mul_of_pos_right hq2_abc48 (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 50)
        _ = (K48 * (q₂ : ℝ) ^ 50 * (q₄ : ℝ) ^ 49) * (q₁ : ℝ) ^ 49 := by rw [mul_pow]; ring
        _ < (K48 * (q₂ : ℝ) ^ 50 * (q₄ : ℝ) ^ 49) * (q₂ : ℝ) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_r (Nat.cast_nonneg _) (by omega))
              (mul_pos (mul_pos hK48_pos (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 50))
                (pow_pos (Nat.cast_pos.mpr hq₄_p.pos) 49))
        _ = (K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1) * (q₄ : ℝ) ^ 48 := by ring
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₄) _)
  have hq4_46 : (q₄ : ℝ) ^ 46 < K48 * (q₃ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 := by
    have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 48 (by omega) q₄ 1 (q₂ * q₃) hq₄_p (by decide)
      (Nat.mul_pos hq₂_p.pos hq₃_p.pos) fun p hp hpσ ↦ hdiv4 p hp (by simpa only [mul_one] using hpσ)
    rw [show (2 * 1 - 1) * 48 - 2 = 46 by norm_num, show ((48 : ℕ) : ℝ) = 48 by norm_num,
      show 48 + 1 = 49 by norm_num] at hraw
    have hrew : ((q₂ * q₃ : ℕ) : ℝ) ^ 49 = (q₃ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 := by
      push_cast; rw [mul_comm, mul_pow]
    rw [hrew, ← mul_assoc] at hraw
    exact hraw
  have hq3_2159 : (q₃ : ℝ) ^ 2159 < C_q3 * (q₂ : ℝ) ^ 4603 := by
    dsimp only [C_q3]
    simpa only [show 99 * 46 + 1 * 49 = 4603 by norm_num] using
      subst_pow_lc4q (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₂_p.pos)
        (Nat.cast_pos.mpr hq₄_p.pos) hK48_pos hK48_pos (by decide) (by omega)
        (by norm_num : 2159 + 1 * 49 = 48 * 46) hq3_48 hq4_46
  have hq4_up : (q₄ : ℝ) ^ 99314 < C_q4 * (q₂ : ℝ) ^ 331338 := by
    have hq4_46' : (q₄ : ℝ) ^ 46 < K48 * (q₂ : ℝ) ^ 49 * (q₃ : ℝ) ^ 49 := by
      have hre : ∀ a b c : ℝ, a * b * c = a * c * b := fun a b c ↦ by ring
      rwa [hre] at hq4_46
    have hq3_pad : (q₃ : ℝ) ^ 2159 < C_q3 * (q₄ : ℝ) ^ 0 * (q₂ : ℝ) ^ 4603 := by
      simpa only [pow_zero, mul_one] using hq3_2159
    dsimp only [C_q4]
    simpa only [show 49 * 2159 + 49 * 4603 = 331338 by norm_num] using
      subst_pow_lc4q (Nat.cast_pos.mpr hq₄_p.pos) (Nat.cast_pos.mpr hq₂_p.pos)
        (Nat.cast_pos.mpr hq₃_p.pos) hK48_pos hC_q3_pos (by omega) (by omega)
        (by norm_num : 99314 + 49 * 0 = 46 * 2159) hq4_46' hq3_pad
  have hq2_189 : (q₂ : ℝ) ^ 189 < K48 * (q₄ : ℝ) ^ 49 := by
    have hq1_r : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
    have hcomb : (q₂ : ℝ) ^ 189 * (q₂ : ℝ) ^ 49 < (K48 * (q₄ : ℝ) ^ 49) * (q₂ : ℝ) ^ 49 := by
      calc (q₂ : ℝ) ^ 189 * (q₂ : ℝ) ^ 49 = (q₂ : ℝ) ^ 238 :=
            pow_mul_pow_eq_lc4q (by norm_num : 189 + 49 = 238)
        _ ≤ (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
        _ < K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49 := hq2_abc48
        _ = (K48 * (q₄ : ℝ) ^ 49) * (q₁ : ℝ) ^ 49 := by rw [mul_pow]; ring
        _ < (K48 * (q₄ : ℝ) ^ 49) * (q₂ : ℝ) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_r (Nat.cast_nonneg _) (by omega))
              (mul_pos hK48_pos (pow_pos (Nat.cast_pos.mpr hq₄_p.pos) 49))
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
  have hq2_lt : (q₂ : ℝ) < M2_ge3 := elim_two_pow_lc4q (Nat.one_le_cast.mpr hq₂_p.one_le)
    (Nat.cast_pos.mpr hq₄_p.pos) hK48_pos hC_q4_pos (by omega) (by omega) (by omega)
    (by norm_num : 2534784 + 49 * 331338 = 189 * 99314) hq2_189 hq4_up
  have hq4_lt : (q₄ : ℝ) < C_q4 * M2_ge3 ^ 331338 :=
    lt_of_le_of_lt (real_le_pow_lc4q (k := 99314) (Nat.one_le_cast.mpr hq₄_p.one_le) (by omega))
      (lt_trans hq4_up (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by omega)) hC_q4_pos))
  have hrad_lt4 : radical P.index < q₄ ^ 4 := by
    rw [hrad_1.1]
    have h1 : q₁ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' h14 h24
    have h2 : q₁ * q₂ * q₃ < q₄ * q₄ * q₄ := Nat.mul_lt_mul'' h1 h34
    calc q₁ * q₂ * q₃ * q₄ < (q₄ * q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h2 hq₄_p.pos
      _ = q₄ ^ 4 := by ring
  exact lt_trans (by exact_mod_cast hrad_lt4) (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))

private theorem qmin_recip_ndvd_both_lc4q
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q₄ r s c : ℕ} (P : OddPerfectParams n)
    (hq1_ge5 : 5 ≤ q₁) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hr_ge1 : 1 ≤ r) (hs_gt : r + 1 ≤ s) (hrs_le : r + s ≤ 2 * P.m.factorization q₂)
    (hσ3_fac : q₃ ^ 2 + q₃ + 1 = q₂ ^ r * q₄) (hσ4_fac : q₄ ^ 2 + q₄ + 1 = q₂ ^ s * q₃)
    (hσ2_fac : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ c * q₃ * q₄) :
    let K48 := K (1 / 48) ^ 48
    let K500 := K (1 / 500) ^ 500
    let M_k2 := max (K48 ^ 3 * (2 : ℝ) ^ 49) K48
    let C_B := (4 : ℝ) ^ 501 * (3 : ℝ) ^ 1503 * K500 ^ 3
    (radical P.index : ℝ) <
      max (((2 * 1260 ^ 2 : ℕ) : ℝ) ^ 4) (max (M_k2 ^ 12) (max (K500 ^ 2) (C_B ^ 2))) := by
  intro K48 K500 M_k2 C_B
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK500_p : 0 < K (1 / 500) := (hABC (1 / 500) (by norm_num)).1
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hK500_pos : 0 < K500 := pow_pos hK500_p 500
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have hq2_ge7 : 7 ≤ q₂ := by
    have ho1 := Nat.odd_iff.mp (hq₁_p.odd_of_ne_two (by omega))
    have ho2 := Nat.odd_iff.mp (hq₂_p.odd_of_ne_two (by omega))
    omega
  have hq3_ge11 : 11 ≤ q₃ := by
    have ho3 := Nat.odd_iff.mp (hq₃_p.odd_of_ne_two (by omega))
    have hne9 : q₃ ≠ 9 := fun h ↦ by subst h; exact absurd hq₃_p (by decide)
    omega
  have hrad_1 := rad_div_eq_mul3_of_pf4_lc4q P h12.ne h13.ne h14.ne h23.ne h24.ne h34.ne hpf
  set e₂ : ℕ := P.m.factorization q₂
  have hprod_phi3 : q₂ ^ (r + s) * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by
    rw [hσ3_fac, hσ4_fac, pow_add]; ring
  have hdelta := recip_phi3_delta_bound_lc4q (by omega : 5 ≤ q₃) h34 hprod_phi3
  have hrs_ge3 : 3 ≤ r + s := by
    by_contra hlt3
    have hle2 : q₂ ^ (r + s) ≤ q₂ ^ 2 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
    have hq2sq : q₂ ^ 2 < q₃ * q₄ := by rw [sq]; exact Nat.mul_lt_mul'' h23 h24
    omega
  have he2_ge2 : 2 ≤ e₂ := by omega
  set k : ℕ := 2 * e₂ - (r + s)
  have hk_eq : r + s + k = 2 * e₂ := Nat.add_sub_of_le hrs_le
  set Δ : ℕ := q₂ ^ (r + s) - q₃ * q₄
  have hΔ_eq : q₂ ^ (r + s) = q₃ * q₄ + Δ := (Nat.add_sub_of_le hdelta.1.le).symm
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔ_lt : Δ < 3 * q₄ := hdelta.2.1
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
  rw [hσ2_fac] at hgeom
  have hgeom_eq : q₁ ^ c * (q₂ - 1) * (q₃ * q₄) = q₂ ^ (2 * e₂ + 1) - 1 := by
    have : 1 + q₁ ^ c * (q₂ - 1) * (q₃ * q₄) = q₂ ^ (2 * e₂ + 1) := by linarith [hgeom]
    omega
  have hpow_split : q₂ ^ (2 * e₂ + 1) = q₂ ^ (r + s) * q₂ ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hmaster : q₁ ^ c * (q₂ - 1) * q₂ ^ (r + s) + 1 =
      q₂ ^ (r + s) * q₂ ^ (k + 1) + q₁ ^ c * (q₂ - 1) * Δ := by
    have hmul : q₁ ^ c * (q₂ - 1) * q₂ ^ (r + s) =
        q₁ ^ c * (q₂ - 1) * (q₃ * q₄) + q₁ ^ c * (q₂ - 1) * Δ := by
      rw [hΔ_eq, mul_add]
    have hge1 : 1 ≤ q₂ ^ (r + s) * q₂ ^ (k + 1) :=
      Nat.mul_pos (pow_pos hq₂_p.pos _) (pow_pos hq₂_p.pos _)
    rw [hgeom_eq, hpow_split] at hmul
    omega
  have hgt_qk : q₂ ^ (k + 1) < q₁ ^ c * (q₂ - 1) := by
    have hbig : 1 < q₁ ^ c * (q₂ - 1) * Δ := by
      have h1 : 1 ≤ q₁ ^ c := one_le_pow₀ hq₁_p.one_le
      have h2 : 6 ≤ q₂ - 1 := by omega
      calc 1 < 1 * 6 * 1 := by decide
        _ ≤ q₁ ^ c * (q₂ - 1) * Δ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hΔ_pos
    have hmul : q₂ ^ (r + s) * q₂ ^ (k + 1) < q₂ ^ (r + s) * (q₁ ^ c * (q₂ - 1)) := by
      have hR : q₂ ^ (r + s) * (q₁ ^ c * (q₂ - 1)) = q₁ ^ c * (q₂ - 1) * q₂ ^ (r + s) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  set D : ℕ := q₁ ^ c * (q₂ - 1) - q₂ ^ (k + 1)
  have hD_pos : 1 ≤ D := by omega
  have hD_sum : q₂ ^ (k + 1) + D = q₁ ^ c * (q₂ - 1) := Nat.add_sub_of_le hgt_qk.le
  have hD_mul : D * q₂ ^ (r + s) + 1 = q₁ ^ c * (q₂ - 1) * Δ := by
    dsimp only [D]
    zify [hgt_qk.le]
    have hm' : (q₁ : ℤ) ^ c * ((q₂ - 1 : ℕ) : ℤ) * (q₂ : ℤ) ^ (r + s) + 1 =
        (q₂ : ℤ) ^ (r + s) * (q₂ : ℤ) ^ (k + 1) + (q₁ : ℤ) ^ c * ((q₂ - 1 : ℕ) : ℤ) * (Δ : ℤ) := by
      exact_mod_cast hmaster
    linarith
  have hDq3_lt : D * q₃ < 3 * q₂ ^ (k + 1) := by
    have hmul : (D * q₃) * (q₂ ^ (r + s) * q₄) < (3 * q₂ ^ (k + 1)) * (q₂ ^ (r + s) * q₄) := by
      have h1 : D * q₂ ^ (r + s) < q₁ ^ c * (q₂ - 1) * Δ := by omega
      have h2 : q₁ ^ c * (q₂ - 1) * (q₃ * q₄) < q₂ ^ (r + s) * q₂ ^ (k + 1) := by
        rw [hgeom_eq, hpow_split]
        exact Nat.sub_lt (Nat.mul_pos (pow_pos hq₂_p.pos _) (pow_pos hq₂_p.pos _)) Nat.zero_lt_one
      calc (D * q₃) * (q₂ ^ (r + s) * q₄) = (D * q₂ ^ (r + s)) * (q₃ * q₄) := by ring
        _ < (q₁ ^ c * (q₂ - 1) * Δ) * (q₃ * q₄) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq₃_p.pos hq₄_p.pos)
        _ = (q₁ ^ c * (q₂ - 1) * (q₃ * q₄)) * Δ := by ring
        _ < (q₂ ^ (r + s) * q₂ ^ (k + 1)) * (3 * q₄) := Nat.mul_lt_mul'' h2 hΔ_lt
        _ = (3 * q₂ ^ (k + 1)) * (q₂ ^ (r + s) * q₄) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Case 1: `k = 0` — impossible!
  by_cases hk0 : k = 0
  · exfalso
    rw [hk0, zero_add, pow_one] at hD_sum hDq3_lt
    have hD_le2 : D ≤ 2 := by
      have h1 : D * q₂ < 3 * q₂ := lt_trans (Nat.mul_lt_mul_of_pos_left h23 hD_pos) hDq3_lt
      have h2 : D < 3 := Nat.lt_of_mul_lt_mul_right h1
      omega
    have hdvd : q₂ - 1 ∣ D + 1 := by
      have h1 : q₂ - 1 ∣ (q₂ - 1) + (D + 1) := by
        rw [show q₂ - 1 + (D + 1) = q₂ + D by omega, hD_sum]; exact dvd_mul_left _ _
      exact (Nat.dvd_add_right dvd_rfl).mp h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Case 2: `k = 1` — unconditional bound `q₂ < 297, q₃ < 1260, q₄ < 2 * 1260 ^ 2`.
  by_cases hk1 : k = 1
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [hk1] at hD_sum hDq3_lt
    have hdvd : q₂ - 1 ∣ D + 1 := by
      have h1 : q₂ - 1 ∣ (q₂ - 1) * (q₂ + 1) + (D + 1) := by
        have hid : (q₂ - 1) * (q₂ + 1) + (D + 1) = q₂ ^ 2 + D := by
          zify [show 1 ≤ q₂ by omega]; ring
        rw [hid, hD_sum]; exact dvd_mul_left _ _
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
    have hD_ge : q₂ - 2 ≤ D := by have := Nat.le_of_dvd (by omega) hdvd; omega
    have h5q3 : 5 * q₃ < 21 * q₂ := by
      have hmul : (5 * q₃) * q₂ < (21 * q₂) * q₂ := by
        have h75 : 5 * q₂ ≤ 7 * (q₂ - 2) := by omega
        calc (5 * q₃) * q₂ = (5 * q₂) * q₃ := by ring
          _ ≤ (7 * (q₂ - 2)) * q₃ := Nat.mul_le_mul_right q₃ h75
          _ ≤ 7 * (D * q₃) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right q₃ hD_ge)
          _ < 7 * (3 * q₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hDq3_lt (by decide)
          _ = (21 * q₂) * q₂ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hq2q4 : q₂ * q₄ < 2 * q₃ ^ 2 := by
      have hle : q₂ * q₄ ≤ q₂ ^ r * q₄ := Nat.mul_le_mul_right q₄ (Nat.le_self_pow (by omega) q₂)
      have h1 : q₃ + 1 < q₃ ^ 2 := by
        rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
      omega
    have hpow_bd : 125 * q₂ ^ (2 * e₂ - 3) < 37044 := by
      have hmul : (125 * q₂ ^ (2 * e₂ - 3)) * q₂ ^ 3 < 37044 * q₂ ^ 3 := by
        have hL : (125 * q₂ ^ (2 * e₂ - 3)) * q₂ ^ 3 = 125 * q₂ * q₂ ^ (r + s) := by
          have hexp : 2 * e₂ - 3 + 3 = 1 + (r + s) := by omega
          rw [mul_assoc, ← pow_add, hexp, pow_add, pow_one]; ring
        rw [hL]
        calc 125 * q₂ * q₂ ^ (r + s) < 125 * q₂ * (2 * (q₃ * q₄)) :=
              Nat.mul_lt_mul_of_pos_left hdelta.2.2 (by positivity)
          _ = 250 * q₃ * (q₂ * q₄) := by ring
          _ < 250 * q₃ * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2q4 (by positivity)
          _ = 4 * (5 * q₃) ^ 3 := by ring
          _ < 4 * (21 * q₂) ^ 3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h5q3 (by decide)) (by decide)
          _ = 37044 * q₂ ^ 3 := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have he2_2 : e₂ = 2 := by
      by_contra hne
      have h3 : 7 ^ 3 ≤ q₂ ^ (2 * e₂ - 3) :=
        le_trans (Nat.pow_le_pow_left hq2_ge7 3) (Nat.pow_le_pow_right hq₂_p.pos (by omega))
      omega
    have hq2_lt297 : q₂ < 297 := by
      rw [he2_2, show 2 * 2 - 3 = 1 by decide, pow_one] at hpow_bd; omega
    have hq3_lt1260 : q₃ < 1260 := by omega
    have hq4_lt : q₄ < 2 * 1260 ^ 2 := by
      have h1 : q₄ ≤ q₂ * q₄ := Nat.le_mul_of_pos_left q₄ hq₂_p.pos
      have h2 : q₃ ^ 2 < 1260 ^ 2 := Nat.pow_lt_pow_left hq3_lt1260 (by decide)
      omega
    have hrad_lt4 : radical P.index < (2 * 1260 ^ 2) ^ 4 := by
      rw [hrad_1.1]
      have h1 : q₁ < 2 * 1260 ^ 2 := lt_trans h14 hq4_lt
      have h2 : q₂ < 2 * 1260 ^ 2 := lt_trans h24 hq4_lt
      have h3 : q₃ < 2 * 1260 ^ 2 := lt_trans h34 hq4_lt
      calc q₁ * q₂ * q₃ * q₄ < (2 * 1260 ^ 2) * (2 * 1260 ^ 2) * (2 * 1260 ^ 2) * (2 * 1260 ^ 2) :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3) hq4_lt
        _ = (2 * 1260 ^ 2) ^ 4 := by ring
    exact_mod_cast hrad_lt4
  -- Case 3: `2 ≤ k`.
  have hk_ge2 : 2 ≤ k := by omega
  have he2_ge3 : 3 ≤ e₂ := by omega
  have hdiv2_all : ∀ p, p.Prime → p ∣ σ 1 (q₂ ^ (2 * e₂)) → p ∣ q₁ * q₃ * q₄ := fun p hp hpσ ↦ by
    rw [hσ2_fac] at hpσ
    rcases hp.dvd_mul.mp hpσ with h13d | hp4
    · rcases hp.dvd_mul.mp h13d with hp1c | hp3
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hp1c) q₃) q₄
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp3 q₁) q₄
    · exact dvd_mul_of_dvd_right hp4 (q₁ * q₃)
  -- Subcase 3a: `e₂ ∈ {3, 4, 5}` — Prober Fix #3 (`c ≥ k + 1` ⇒ `q₁^3 < 2*q₂^2` at `k = 2`; `q₁ < q₂` at `k ≥ 3`).
  by_cases he2_le5 : e₂ ≤ 5
  · refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hq2_abc48 : (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2) < K48 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 49 := by
      have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 48 (by omega) q₂ e₂ (q₁ * q₃ * q₄) hq₂_p
        (by omega) (Nat.mul_pos (Nat.mul_pos hq₁_p.pos hq₃_p.pos) hq₄_p.pos) hdiv2_all
      rwa [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by norm_num] at hraw
    have hq2_lt_M : (q₂ : ℝ) < M_k2 := by
      by_cases hk2 : k = 2
      · refine lt_of_lt_of_le ?_ (le_max_left _ _)
        have hc_ge3 : 3 ≤ c := by
          by_contra hlt3
          have hle : q₁ ^ c ≤ q₂ ^ 2 :=
            le_trans (Nat.pow_le_pow_left h12.le c) (Nat.pow_le_pow_right hq₂_p.pos (by omega))
          have h1 : q₁ ^ c * (q₂ - 1) < q₂ ^ 3 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ hle)
              (by rw [show q₂ ^ 3 = q₂ ^ 2 * q₂ by ring]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hq₂_p.pos 2))
          rw [hk2, show 2 + 1 = 3 by decide] at hgt_qk; omega
        have hq1_cube : q₁ ^ 3 < 2 * q₂ ^ 2 := by
          rw [hk2, show 2 + 1 = 3 by decide] at hD_sum hDq3_lt
          have h11D : 11 * D < 3 * q₂ ^ 3 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right D hq3_ge11) (by rw [mul_comm]; exact hDq3_lt)
          have hmul : q₁ ^ 3 * (11 * (q₂ - 1)) < (2 * q₂ ^ 2) * (11 * (q₂ - 1)) := by
            have h1 : q₁ ^ 3 ≤ q₁ ^ c := Nat.pow_le_pow_right hq₁_p.pos hc_ge3
            have h2 : 11 * (q₁ ^ 3 * (q₂ - 1)) ≤ 11 * (q₁ ^ c * (q₂ - 1)) :=
              Nat.mul_le_mul_left 11 (Nat.mul_le_mul_right _ h1)
            have h3 : 14 * q₂ < 22 * (q₂ - 1) := by omega
            have h4 : 14 * q₂ ^ 3 < 22 * (q₂ - 1) * q₂ ^ 2 := by
              calc 14 * q₂ ^ 3 = (14 * q₂) * q₂ ^ 2 := by ring
                _ < (22 * (q₂ - 1)) * q₂ ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hq₂_p.pos 2)
            calc q₁ ^ 3 * (11 * (q₂ - 1)) = 11 * (q₁ ^ 3 * (q₂ - 1)) := by ring
              _ ≤ 11 * (q₂ ^ 3 + D) := by rw [hD_sum]; exact h2
              _ < 14 * q₂ ^ 3 := by omega
              _ < 22 * (q₂ - 1) * q₂ ^ 2 := h4
              _ = (2 * q₂ ^ 2) * (11 * (q₂ - 1)) := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hrad_cube : (q₁ * q₃ * q₄) ^ 3 < 2 * q₂ ^ (6 * e₂ - 4) := by
          have hrs_eq : r + s = 2 * e₂ - 2 := by omega
          have h34_lt : q₃ * q₄ < q₂ ^ (2 * e₂ - 2) := hrs_eq ▸ hdelta.1
          calc (q₁ * q₃ * q₄) ^ 3 = q₁ ^ 3 * (q₃ * q₄) ^ 3 := by ring
            _ < (2 * q₂ ^ 2) * (q₂ ^ (2 * e₂ - 2)) ^ 3 :=
                Nat.mul_lt_mul'' hq1_cube (Nat.pow_lt_pow_left h34_lt (by decide))
            _ = 2 * q₂ ^ (6 * e₂ - 4) := by
                rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
        have hrad_r : ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 3 < 2 * (q₂ : ℝ) ^ (6 * e₂ - 4) := by exact_mod_cast hrad_cube
        have h3 := pow_lt_pow_left₀ hq2_abc48 (by positivity) (by decide : 3 ≠ 0)
        have hcomb : (q₂ : ℝ) ^ (3 * ((2 * e₂ - 1) * 48 - 2) - 49 * (6 * e₂ - 4)) *
            (q₂ : ℝ) ^ (49 * (6 * e₂ - 4)) <
            (K48 ^ 3 * (2 : ℝ) ^ 49) * (q₂ : ℝ) ^ (49 * (6 * e₂ - 4)) := by
          have hexp : 3 * ((2 * e₂ - 1) * 48 - 2) - 49 * (6 * e₂ - 4) + 49 * (6 * e₂ - 4) =
              ((2 * e₂ - 1) * 48 - 2) * 3 := by omega
          calc (q₂ : ℝ) ^ (3 * ((2 * e₂ - 1) * 48 - 2) - 49 * (6 * e₂ - 4)) *
                (q₂ : ℝ) ^ (49 * (6 * e₂ - 4))
              = ((q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2)) ^ 3 := by rw [← pow_add, hexp, pow_mul]
            _ < (K48 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 49) ^ 3 := h3
            _ = K48 ^ 3 * (((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 3) ^ 49 := by
                rw [mul_pow, ← pow_mul ((q₁ * q₃ * q₄ : ℕ) : ℝ),
                  ← pow_mul ((q₁ * q₃ * q₄ : ℕ) : ℝ), mul_comm 49 3]
            _ < K48 ^ 3 * (2 * (q₂ : ℝ) ^ (6 * e₂ - 4)) ^ 49 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_r (by positivity) (by omega))
                  (pow_pos hK48_pos 3)
            _ = (K48 ^ 3 * (2 : ℝ) ^ 49) * (q₂ : ℝ) ^ (49 * (6 * e₂ - 4)) := by
                rw [mul_pow, ← pow_mul (q₂ : ℝ), mul_comm (6 * e₂ - 4) 49, ← mul_assoc]
        exact lt_of_le_of_lt (real_le_pow_lc4q (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega))
          (lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _))
      · refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have hk3 : 3 ≤ k := by omega
        have hrad_lt : q₁ * q₃ * q₄ < q₂ ^ (2 * e₂ - 2) := by
          have hrs_le' : r + s ≤ 2 * e₂ - 3 := by omega
          have h34_lt : q₃ * q₄ < q₂ ^ (2 * e₂ - 3) :=
            lt_of_lt_of_le hdelta.1 (Nat.pow_le_pow_right hq₂_p.pos hrs_le')
          calc q₁ * q₃ * q₄ = q₁ * (q₃ * q₄) := by ring
            _ < q₂ * q₂ ^ (2 * e₂ - 3) := Nat.mul_lt_mul'' h12 h34_lt
            _ = q₂ ^ (2 * e₂ - 2) := by rw [← pow_succ']; congr 1; omega
        have hrad_r : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < (q₂ : ℝ) ^ (2 * e₂ - 2) := by exact_mod_cast hrad_lt
        have hcomb : (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2 - 49 * (2 * e₂ - 2)) *
            (q₂ : ℝ) ^ (49 * (2 * e₂ - 2)) < K48 * (q₂ : ℝ) ^ (49 * (2 * e₂ - 2)) := by
          have hexp : (2 * e₂ - 1) * 48 - 2 - 49 * (2 * e₂ - 2) + 49 * (2 * e₂ - 2) =
              (2 * e₂ - 1) * 48 - 2 := by omega
          calc (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2 - 49 * (2 * e₂ - 2)) * (q₂ : ℝ) ^ (49 * (2 * e₂ - 2))
              = (q₂ : ℝ) ^ ((2 * e₂ - 1) * 48 - 2) := by rw [← pow_add, hexp]
            _ < K48 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 49 := hq2_abc48
            _ < K48 * ((q₂ : ℝ) ^ (2 * e₂ - 2)) ^ 49 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by omega)) hK48_pos
            _ = K48 * (q₂ : ℝ) ^ (49 * (2 * e₂ - 2)) := by rw [← pow_mul, mul_comm (2 * e₂ - 2) 49]
        exact lt_of_le_of_lt (real_le_pow_lc4q (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega))
          (lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _))
    have hrad_lt12 : radical P.index < q₂ ^ 12 := by
      rw [hrad_1.1]
      have h34_lt : q₃ * q₄ < q₂ ^ 10 :=
        lt_of_lt_of_le hdelta.1 (Nat.pow_le_pow_right hq₂_p.pos (by omega))
      calc q₁ * q₂ * q₃ * q₄ = (q₁ * q₂) * (q₃ * q₄) := by ring
        _ < (q₂ * q₂) * q₂ ^ 10 := Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos) h34_lt
        _ = q₂ ^ 12 := by ring
    exact lt_trans (by exact_mod_cast hrad_lt12) (pow_lt_pow_left₀ hq2_lt_M (Nat.cast_nonneg _) (by decide))
  -- Subcase 3b: `6 ≤ e₂` (unbounded `e₂`) — crossover at `N = 500` directly bounds `q₂ ^ (2 * e₂)`.
  have he2_ge6 : 6 ≤ e₂ := by omega
  have hrad_lt_q2sq : radical P.index < (q₂ ^ (2 * e₂)) ^ 2 := by
    rw [hrad_1.1]
    have h12_lt : q₁ * q₂ < q₂ ^ (2 * e₂) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos)
        (by rw [← sq]; exact Nat.pow_le_pow_right hq₂_p.pos (by omega))
    have h34_lt : q₃ * q₄ < q₂ ^ (2 * e₂) :=
      lt_of_lt_of_le hdelta.1 (Nat.pow_le_pow_right hq₂_p.pos hrs_le)
    calc q₁ * q₂ * q₃ * q₄ = (q₁ * q₂) * (q₃ * q₄) := by ring
      _ < q₂ ^ (2 * e₂) * q₂ ^ (2 * e₂) := Nat.mul_lt_mul'' h12_lt h34_lt
      _ = (q₂ ^ (2 * e₂)) ^ 2 := by ring
  rcases (by omega : 4 * e₂ + 1003 ≤ 501 * k ∨ 504 * k + 4011 ≤ 1000 * e₂) with hbrA | hbrB
  · refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hraw := abc_sigma_prime_pow_rad_lc4q K hABC 500 (by omega) q₂ e₂ (q₁ * q₃ * q₄) hq₂_p
      (by omega) (Nat.mul_pos (Nat.mul_pos hq₁_p.pos hq₃_p.pos) hq₄_p.pos) hdiv2_all
    rw [show ((500 : ℕ) : ℝ) = 500 by norm_num, show 500 + 1 = 501 by norm_num] at hraw
    have hraw' : (q₂ : ℝ) ^ ((2 * e₂ - 1) * 500 - 2) < K500 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 501 := hraw
    have hrad_lt : q₁ * q₃ * q₄ < q₂ ^ (2 * e₂ - k + 1) := by
      have hrs_eq : r + s = 2 * e₂ - k := by omega
      have h34_lt : q₃ * q₄ < q₂ ^ (2 * e₂ - k) := hrs_eq ▸ hdelta.1
      calc q₁ * q₃ * q₄ = q₁ * (q₃ * q₄) := by ring
        _ < q₂ * q₂ ^ (2 * e₂ - k) := Nat.mul_lt_mul'' h12 h34_lt
        _ = q₂ ^ (2 * e₂ - k + 1) := by rw [← pow_succ']
    have hrad_r : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < (q₂ : ℝ) ^ (2 * e₂ - k + 1) := by exact_mod_cast hrad_lt
    have hq2_2e : (q₂ : ℝ) ^ (2 * e₂) < K500 := by
      have hcomb : (q₂ : ℝ) ^ (2 * e₂) * (q₂ : ℝ) ^ (501 * (2 * e₂ - k + 1)) <
          K500 * (q₂ : ℝ) ^ (501 * (2 * e₂ - k + 1)) := by
        have hle_exp : 2 * e₂ + 501 * (2 * e₂ - k + 1) ≤ (2 * e₂ - 1) * 500 - 2 := by
          clear * - he2_ge6 hk_ge2 hk_eq hbrA
          have hk_le : k ≤ 2 * e₂ := by omega
          have hge1 : 1 ≤ 2 * e₂ := by omega
          have hge2 : 2 ≤ (2 * e₂ - 1) * 500 := by
            have : 11 ≤ 2 * e₂ - 1 := by omega
            calc 2 ≤ 11 * 500 := by decide
              _ ≤ (2 * e₂ - 1) * 500 := Nat.mul_le_mul_right 500 this
          zify [hk_le, hge1, hge2]
          have hbrAz : (4 : ℤ) * (e₂ : ℤ) + 1003 ≤ 501 * (k : ℤ) := by exact_mod_cast hbrA
          linarith
        calc (q₂ : ℝ) ^ (2 * e₂) * (q₂ : ℝ) ^ (501 * (2 * e₂ - k + 1))
            = (q₂ : ℝ) ^ (2 * e₂ + 501 * (2 * e₂ - k + 1)) := (pow_add _ _ _).symm
          _ ≤ (q₂ : ℝ) ^ ((2 * e₂ - 1) * 500 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) hle_exp
          _ < K500 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 501 := hraw'
          _ < K500 * ((q₂ : ℝ) ^ (2 * e₂ - k + 1)) ^ 501 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by omega)) hK500_pos
          _ = K500 * (q₂ : ℝ) ^ (501 * (2 * e₂ - k + 1)) := by
              rw [← pow_mul, mul_comm (2 * e₂ - k + 1) 501]
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    exact lt_trans (by exact_mod_cast hrad_lt_q2sq) (pow_lt_pow_left₀ hq2_2e (by positivity) (by decide))
  · refine lt_of_lt_of_le ?_ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hcop : Nat.Coprime (q₂ ^ (k + 1)) D := by
      refine Nat.coprime_of_dvd fun p hp hpq hpD ↦ ?_
      have hp_eq : p = q₂ := (hq₂_p.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpq)).resolve_left hp.ne_one
      rw [hp_eq] at hpq hpD
      have hdvd_rhs : q₂ ∣ q₁ ^ c * (q₂ - 1) := by rw [← hD_sum]; exact dvd_add hpq hpD
      rcases hq₂_p.dvd_mul.mp hdvd_rhs with hq21 | hq2m1
      · have := (hq₁_p.eq_one_or_self_of_dvd q₂ (hq₂_p.dvd_of_dvd_pow hq21)).resolve_left hq₂_p.ne_one
        omega
      · exact absurd (Nat.le_of_dvd (by omega) hq2m1) (by omega)
    have hR_pos : 0 < q₁ * q₂ * (q₂ - 1) * D :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁_p.pos hq₂_p.pos) (by omega)) hD_pos
    have hrad_le : radical (q₂ ^ (k + 1) * D * (q₁ ^ c * (q₂ - 1))) ≤ q₁ * q₂ * (q₂ - 1) * D := by
      refine radical_le_of_prime_dvd_lc4q hR_pos fun p hp hpd ↦ ?_
      rcases hp.dvd_mul.mp hpd with h12d | h3d
      · rcases hp.dvd_mul.mp h12d with hpq2 | hpD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpq2) q₁) _) _
        · exact dvd_mul_of_dvd_right hpD _
      · rcases hp.dvd_mul.mp h3d with hp1 | hpm1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hp1) q₂) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm1 _) _
    have habc_raw := abc_nat_pow_lc4q K hABC 500 (pow_pos hq₂_p.pos _) hD_pos hD_sum hcop hrad_le (by omega)
    rw [show ((500 : ℕ) : ℝ) = 500 by norm_num, show 500 + 1 = 501 by norm_num] at habc_raw
    have habc : ((q₁ ^ c * (q₂ - 1) : ℕ) : ℝ) ^ 500 < K500 * ((q₁ * q₂ * (q₂ - 1) * D : ℕ) : ℝ) ^ 501 := habc_raw
    have hRq3_lt : q₁ * q₂ * (q₂ - 1) * D * q₃ < 3 * q₂ ^ (k + 4) := by
      have h1 : q₁ * q₂ * (q₂ - 1) < q₂ ^ 3 := by
        have ha : q₁ * q₂ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
        calc q₁ * q₂ * (q₂ - 1) < (q₂ * q₂) * q₂ := Nat.mul_lt_mul'' ha (by omega)
          _ = q₂ ^ 3 := by ring
      calc q₁ * q₂ * (q₂ - 1) * D * q₃ = (q₁ * q₂ * (q₂ - 1)) * (D * q₃) := by ring
        _ < q₂ ^ 3 * (3 * q₂ ^ (k + 1)) := Nat.mul_lt_mul'' h1 hDq3_lt
        _ = 3 * q₂ ^ (k + 4) := by rw [← mul_assoc, mul_comm (q₂ ^ 3) 3, mul_assoc, ← pow_add]; congr 2; omega
    have hRq3_r : ((q₁ * q₂ * (q₂ - 1) * D : ℕ) : ℝ) * (q₃ : ℝ) < 3 * (q₂ : ℝ) ^ (k + 4) := by
      exact_mod_cast hRq3_lt
    have hq3_501 : (q₃ : ℝ) ^ 501 < K500 * (3 : ℝ) ^ 501 * (q₂ : ℝ) ^ (k + 1504) := by
      have hcomb : (q₃ : ℝ) ^ 501 * (q₂ : ℝ) ^ (500 * (k + 1)) <
          (K500 * (3 : ℝ) ^ 501 * (q₂ : ℝ) ^ (k + 1504)) * (q₂ : ℝ) ^ (500 * (k + 1)) := by
        have hq2_lt_c : ((q₂ ^ (k + 1) : ℕ) : ℝ) < ((q₁ ^ c * (q₂ - 1) : ℕ) : ℝ) := by exact_mod_cast hgt_qk
        have hq2_500 : (q₂ : ℝ) ^ (500 * (k + 1)) < ((q₁ ^ c * (q₂ - 1) : ℕ) : ℝ) ^ 500 := by
          rw [mul_comm, pow_mul, ← Nat.cast_pow]
          exact pow_lt_pow_left₀ hq2_lt_c (Nat.cast_nonneg _) (by omega)
        have hexp : k + 1504 + 500 * (k + 1) = (k + 4) * 501 := by omega
        have hre3 : ∀ a b c : ℝ, a * (b * c) = b * (c * a) := fun a b c ↦ by ring
        have hre4 : ∀ a b c d : ℝ, a * (b * (c * d)) = (a * b * c) * d := fun a b c d ↦ by ring
        calc (q₃ : ℝ) ^ 501 * (q₂ : ℝ) ^ (500 * (k + 1))
            < (q₃ : ℝ) ^ 501 * ((q₁ ^ c * (q₂ - 1) : ℕ) : ℝ) ^ 500 :=
              mul_lt_mul_of_pos_left hq2_500 (pow_pos (Nat.cast_pos.mpr hq₃_p.pos) 501)
          _ < (q₃ : ℝ) ^ 501 * (K500 * ((q₁ * q₂ * (q₂ - 1) * D : ℕ) : ℝ) ^ 501) :=
              mul_lt_mul_of_pos_left habc (pow_pos (Nat.cast_pos.mpr hq₃_p.pos) 501)
          _ = K500 * (((q₁ * q₂ * (q₂ - 1) * D : ℕ) : ℝ) * (q₃ : ℝ)) ^ 501 := by
              rw [mul_pow]; exact hre3 _ _ _
          _ < K500 * (3 * (q₂ : ℝ) ^ (k + 4)) ^ 501 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hRq3_r (by positivity) (by omega)) hK500_pos
          _ = (K500 * (3 : ℝ) ^ 501 * (q₂ : ℝ) ^ (k + 1504)) * (q₂ : ℝ) ^ (500 * (k + 1)) := by
              rw [mul_pow, ← pow_mul (q₂ : ℝ), ← hexp, pow_add]; exact hre4 _ _ _ _
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    have hq2_lb : q₂ ^ (2 * e₂ - k + 1) < 4 * q₃ ^ 3 := by
      have hq2q4 : q₂ * q₄ < 2 * q₃ ^ 2 := by
        have hle : q₂ * q₄ ≤ q₂ ^ r * q₄ := Nat.mul_le_mul_right q₄ (Nat.le_self_pow (by omega) q₂)
        have h1 : q₃ + 1 < q₃ ^ 2 := by
          rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
        omega
      have hrs_eq : r + s = 2 * e₂ - k := by omega
      calc q₂ ^ (2 * e₂ - k + 1) = q₂ * q₂ ^ (r + s) := by rw [← hrs_eq, pow_succ']
        _ < q₂ * (2 * (q₃ * q₄)) := Nat.mul_lt_mul_of_pos_left hdelta.2.2 hq₂_p.pos
        _ = 2 * q₃ * (q₂ * q₄) := by ring
        _ < 2 * q₃ * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2q4 (by positivity)
        _ = 4 * q₃ ^ 3 := by ring
    have hq2_lb_r : (q₂ : ℝ) ^ (2 * e₂ - k + 1) < 4 * (q₃ : ℝ) ^ 3 := by exact_mod_cast hq2_lb
    have hq2_2e : (q₂ : ℝ) ^ (2 * e₂) < C_B := by
      have hcomb : (q₂ : ℝ) ^ (2 * e₂) * (q₂ : ℝ) ^ (3 * k + 4512) <
          C_B * (q₂ : ℝ) ^ (3 * k + 4512) := by
        have hle_exp : 2 * e₂ + (3 * k + 4512) ≤ (2 * e₂ - k + 1) * 501 := by
          clear * - he2_ge6 hk_ge2 hk_eq hbrB
          have hk_le : k ≤ 2 * e₂ := by omega
          zify [hk_le]
          have hbrBz : (504 : ℤ) * (k : ℤ) + 4011 ≤ 1000 * (e₂ : ℤ) := by exact_mod_cast hbrB
          linarith
        have h3 := pow_lt_pow_left₀ hq3_501 (by positivity) (by decide : 3 ≠ 0)
        calc (q₂ : ℝ) ^ (2 * e₂) * (q₂ : ℝ) ^ (3 * k + 4512)
            = (q₂ : ℝ) ^ (2 * e₂ + (3 * k + 4512)) := (pow_add _ _ _).symm
          _ ≤ (q₂ : ℝ) ^ ((2 * e₂ - k + 1) * 501) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) hle_exp
          _ = ((q₂ : ℝ) ^ (2 * e₂ - k + 1)) ^ 501 := pow_mul _ _ _
          _ < (4 * (q₃ : ℝ) ^ 3) ^ 501 := pow_lt_pow_left₀ hq2_lb_r (by positivity) (by omega)
          _ = (4 : ℝ) ^ 501 * ((q₃ : ℝ) ^ 501) ^ 3 := by
              rw [mul_pow, ← pow_mul (q₃ : ℝ), ← pow_mul (q₃ : ℝ), mul_comm 3 501]
          _ < (4 : ℝ) ^ 501 * (K500 * (3 : ℝ) ^ 501 * (q₂ : ℝ) ^ (k + 1504)) ^ 3 :=
              mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num : (0 : ℝ) < 4) 501)
          _ = C_B * (q₂ : ℝ) ^ (3 * k + 4512) := by
              dsimp only [C_B]
              rw [mul_pow, mul_pow, pow_pow_eq_lc4q (by norm_num : 501 * 3 = 1503),
                ← pow_mul (q₂ : ℝ), show (k + 1504) * 3 = 3 * k + 4512 by ring]
              have hre : ∀ a b c d : ℝ, a * (b * c * d) = (a * c * b) * d := fun a b c d ↦ by ring
              exact hre _ _ _ _
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    exact lt_trans (by exact_mod_cast hrad_lt_q2sq) (pow_lt_pow_left₀ hq2_2e (by positivity) (by decide))

/-- **Theorem 5 (`ω(d) = 4, q₀ = q_min` Reciprocal `Φ₃`: 100% Total Closure for `q₁ = 3` and `q₁ ∤ σ(q₃²)σ(q₄²)` — `EffectiveABC` ALONE, Zero `Poly`)**:
Annihilates the `(0, 0, 1/2, 1/2)` surviving ray for ALL `q₁ = 3` and ALL `q₁` not dividing
`σ(q₃²)σ(q₄²)` (in particular ALL `q₁ % 3 = 2`), combining:
- Theorem 1 (`phi3_reciprocal_no_sq_dvd_pure_nat`) for `b = 2`;
- Elementary LTE for `3` + unconditional radical bound for `q₁ = 3`;
- `abc(1/48)` + `elim_g(1/96)` + Nielsen for `¬ (q₃ * q₄ ∣ σ(q₂^(2e₂)))`;
- `k = 0, 1` unconditional + Prober Fix #3 (`c ≥ k + 1` at `e₂ ∈ {3, 4, 5}`) + `k`-ABC (`N = 500`)
  for `e₂ ≥ 6` when `σ(q₂^(2e₂)) = q₁^c * q₃ * q₄`. -/
theorem lock_c_omega_four_qmin_recip_q1_3_or_ndvd_total_zero_poly_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₁ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) →
      P.m.factorization q₃ = 1 → P.m.factorization q₄ = 1 →
      q₄ ∣ σ 1 (q₃ ^ 2) → q₃ ∣ σ 1 (q₄ ^ 2) →
      (q₁ = 3 ∨ (¬ (q₁ ∣ σ 1 (q₃ ^ 2)) ∧ ¬ (q₁ ∣ σ 1 (q₄ ^ 2)))) →
      n < B := by
  let K48 : ℝ := K (1 / 48) ^ 48
  let K500 : ℝ := K (1 / 500) ^ 500
  let C_q2 : ℝ := K48 ^ 3 * (8 : ℝ) ^ 49
  let C_p2 : ℝ := (8 : ℝ) ^ 83 * C_q2 ^ 15
  let M1_e2 : ℝ := (K (1 / 96) ^ 288) ^ 249 * C_p2 ^ 291
  let R_e2 : ℝ := M1_e2 * (C_p2 * M1_e2 ^ 2205)
  let C_q3 : ℝ := K48 ^ 46 * K48 ^ 1
  let C_q4 : ℝ := K48 ^ 2159 * C_q3 ^ 49
  let M2_ge3 : ℝ := K48 ^ 99314 * C_q4 ^ 49
  let R_ge3 : ℝ := (C_q4 * M2_ge3 ^ 331338) ^ 4
  let M_k2 : ℝ := max (K48 ^ 3 * (2 : ℝ) ^ 49) K48
  let C_B : ℝ := (4 : ℝ) ^ 501 * (3 : ℝ) ^ 1503 * K500 ^ 3
  let R_nb : ℝ := max R_e2 R_ge3
  let R_both : ℝ := max (((2 * 1260 ^ 2 : ℕ) : ℝ) ^ 4) (max (M_k2 ^ 12) (max (K500 ^ 2) (C_B ^ 2)))
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R_nb R_both)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC
    (max ((2 * 171 ^ 18) ^ 4) R_nat)
  refine ⟨max B_rad (nielBound_lc4q 42),
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₁_m hp_dvd he3_1 he4_1 hd4 hd3 hq1_cond ↦ ?_⟩
  have hclose_rad : (radical P.index : ℝ) < max R_nb R_both → n < max B_rad (nielBound_lc4q 42) := fun hlt ↦ by
    have hle : radical P.index ≤ max ((2 * 171 ^ 18) ^ 4) R_nat :=
      le_trans (Nat.cast_le.mp (le_of_lt (lt_trans hlt hR_nat))) (le_max_right _ _)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hle) (le_max_left _ _)
  by_cases hq1_3 : q₁ = 3
  · subst hq1_3
    have hrad := qmin_recip_q1_eq_three_rad_bound_lc4q P hα1 h12 h23 h34 hpf hp_dvd he3_1 he4_1 hd4 hd3
    exact lt_of_lt_of_le (hB_rad n hodd hperf P (le_trans hrad (le_max_left _ _))) (le_max_left _ _)
  obtain ⟨hnd1_3, hnd1_4⟩ := hq1_cond.resolve_left hq1_3
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq1_odd : Odd q₁ := by
    rcases Nat.even_or_odd q₁ with he | ho
    · exfalso
      exact (Nat.not_even_iff_odd.mpr (index_odd_lc4q hodd P))
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) (Nat.dvd_of_mem_primeFactors hq₁_d)))
    · exact ho
  have hq1_ge5 : 5 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq1_odd; omega
  set e₂ : ℕ := P.m.factorization q₂
  have hσ3_eq : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := sigma_one_prime_sq_lc4q hq₃_p
  have hσ4_eq : σ 1 (q₄ ^ 2) = q₄ ^ 2 + q₄ + 1 := sigma_one_prime_sq_lc4q hq₄_p
  have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := by
    rw [sigma_one_prime_pow hq₂_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₂_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hσ3_pos : 0 < σ 1 (q₃ ^ 2) := by rw [hσ3_eq]; positivity
  have hσ4_pos : 0 < σ 1 (q₄ ^ 2) := by rw [hσ4_eq]; positivity
  have hprod_dvd : σ 1 (q₂ ^ (2 * e₂)) * σ 1 (q₃ ^ 2) * σ 1 (q₄ ^ 2) ∣ P.index := by
    have h := sigma_prod_dvd_index_pf4_lc4q P hα1 h12 h23 h34 hpf hp_dvd
    rwa [he3_1, he4_1, mul_one] at h
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hfac_sum : ∀ q, (σ 1 (q₂ ^ (2 * e₂))).factorization q +
      (σ 1 (q₃ ^ 2)).factorization q + (σ 1 (q₄ ^ 2)).factorization q ≤ 2 * P.m.factorization q := fun q ↦ by
    have h1 := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.mul_pos hσ2_pos hσ3_pos) hσ4_pos).ne' (index_pos_lc4q P).ne').mpr hprod_dvd q
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_lc4q P).ne'
      (pow_ne_zero 2 (m_pos_lc4q P).ne')).mpr hd_m2 q
    rw [Nat.factorization_mul (Nat.mul_pos hσ2_pos hσ3_pos).ne' hσ4_pos.ne',
      Nat.factorization_mul hσ2_pos.ne' hσ3_pos.ne', add_apply, add_apply] at h1
    simpa only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using le_trans h1 h2
  have hv4_σ3 : (σ 1 (q₃ ^ 2)).factorization q₄ = 1 := by
    have hge1 := (hq₄_p.dvd_iff_one_le_factorization hσ3_pos.ne').mp hd4
    have hlt2 : ¬ 2 ≤ (σ 1 (q₃ ^ 2)).factorization q₄ := fun h2 ↦ by
      have hsq : q₄ ^ 2 ∣ q₃ ^ 2 + q₃ + 1 :=
        hσ3_eq ▸ (hq₄_p.pow_dvd_iff_le_factorization hσ3_pos.ne').mpr h2
      have hle := Nat.le_of_dvd (by positivity) hsq
      have ho3 := Nat.odd_iff.mp (hq₃_p.odd_of_ne_two (by omega))
      have ho4 := Nat.odd_iff.mp (hq₄_p.odd_of_ne_two (by omega))
      have hq4_ge : q₃ + 2 ≤ q₄ := by omega
      nlinarith
    omega
  have hv3_σ4 : (σ 1 (q₄ ^ 2)).factorization q₃ = 1 := by
    have hge1 := (hq₃_p.dvd_iff_one_le_factorization hσ4_pos.ne').mp hd3
    have hle2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≤ 2 := by have := hfac_sum q₃; omega
    have hne2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≠ 2 := fun h2 ↦
      phi3_reciprocal_no_sq_dvd_pure_nat q₃ q₄ hq₃_p hq₄_p h34
        ⟨hσ3_eq ▸ hd4, hσ4_eq ▸ (hq₃_p.pow_dvd_iff_le_factorization hσ4_pos.ne').mpr (by omega)⟩
    omega
  set r := (σ 1 (q₃ ^ 2)).factorization q₂
  set s := (σ 1 (q₄ ^ 2)).factorization q₂
  have hrs_le : r + s ≤ 2 * e₂ := by have := hfac_sum q₂; omega
  have hσ3_fac : q₃ ^ 2 + q₃ + 1 = q₂ ^ r * q₄ := by
    have hfac := factorization_eq_prod2_lc4q hσ3_pos (lt_trans h23 h34).ne fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
          (index_pos_lc4q P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with hp1 | hp2 | hp3 | hp4
      · exact absurd (hp1 ▸ hpσ) hnd1_3
      · exact Or.inl hp2
      · rw [hp3] at hpσ
        have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₃_p.not_dvd_one)
      · exact Or.inr hp4
    rw [hv4_σ3, pow_one] at hfac
    change σ 1 (q₃ ^ 2) = q₂ ^ r * q₄ at hfac
    rwa [hσ3_eq] at hfac
  have hσ4_fac : q₄ ^ 2 + q₄ + 1 = q₂ ^ s * q₃ := by
    have hfac := factorization_eq_prod2_lc4q hσ4_pos h23.ne fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4q P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with hp1 | hp2 | hp3 | hp4
      · exact absurd (hp1 ▸ hpσ) hnd1_4
      · exact Or.inl hp2
      · exact Or.inr hp3
      · rw [hp4] at hpσ
        have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₄_p.not_dvd_one)
    rw [hv3_σ4, pow_one] at hfac
    change σ 1 (q₄ ^ 2) = q₂ ^ s * q₃ at hfac
    rwa [hσ4_eq] at hfac
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0
    have hq4_eq : q₄ = q₃ ^ 2 + q₃ + 1 := by
      have : r = 0 := by omega
      rw [this, pow_zero, one_mul] at hσ3_fac; exact hσ3_fac.symm
    have hdvd3 : q₃ ∣ 3 := by
      have h1 : q₃ ∣ q₄ ^ 2 + q₄ + 1 := hσ4_eq ▸ hd3
      have hid : q₄ ^ 2 + q₄ + 1 = q₃ * (q₃ ^ 3 + 2 * q₃ ^ 2 + 4 * q₃ + 3) + 3 := by
        rw [hq4_eq]; ring
      rw [hid] at h1
      exact (Nat.dvd_add_right (dvd_mul_right q₃ _)).mp h1
    exact absurd (Nat.le_of_dvd (by decide) hdvd3) (by omega)
  have hs_gt : r + 1 ≤ s := by
    by_contra hle
    have hs_le_r : q₂ ^ s ≤ q₂ ^ r := Nat.pow_le_pow_right hq₂_p.pos (by omega)
    have h1 : q₂ ^ r * q₄ = q₃ ^ 2 + q₃ + 1 := hσ3_fac.symm
    have h2 : q₂ ^ s * q₃ = q₄ ^ 2 + q₄ + 1 := hσ4_fac.symm
    have hlt : q₂ ^ s * q₃ < q₂ ^ r * q₄ := Nat.mul_lt_mul_of_le_of_lt' hs_le_r h34 (pow_pos hq₂_p.pos s)
    have hgt : q₃ ^ 2 + q₃ + 1 < q₄ ^ 2 + q₄ + 1 := by nlinarith
    omega
  have hprod_phi3 : q₂ ^ (r + s) * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by
    rw [hσ3_fac, hσ4_fac, pow_add]; ring
  have hq3q4_lt : q₃ * q₄ < q₂ ^ (r + s) :=
    (recip_phi3_delta_bound_lc4q (by omega : 5 ≤ q₃) h34 hprod_phi3).1
  by_cases hboth : q₃ * q₄ ∣ σ 1 (q₂ ^ (2 * e₂))
  · have hv3_σ2 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₃ = 1 := by
      have hge1 := (hq₃_p.dvd_iff_one_le_factorization hσ2_pos.ne').mp (dvd_trans (dvd_mul_right q₃ q₄) hboth)
      have hle1 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₃ ≤ 1 := by have := hfac_sum q₃; omega
      omega
    have hv4_σ2 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₄ = 1 := by
      have hge1 := (hq₄_p.dvd_iff_one_le_factorization hσ2_pos.ne').mp (dvd_trans (dvd_mul_left q₄ q₃) hboth)
      have hle1 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₄ ≤ 1 := by have := hfac_sum q₄; omega
      omega
    have hσ2_fac : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ * q₃ * q₄ := by
      have hfac := factorization_eq_prod3_lc4q hσ2_pos (lt_trans h12 h23).ne
        (lt_trans h12 (lt_trans h23 h34)).ne h34.ne fun p hp hpσ ↦ by
          have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
              (index_pos_lc4q P).ne'⟩
          rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
          rcases hpd with hp1 | hp2 | hp3 | hp4
          · exact Or.inl hp1
          · rw [hp2] at hpσ
            have hcop := coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)
            exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₂_p.not_dvd_one)
          · exact Or.inr (Or.inl hp3)
          · exact Or.inr (Or.inr hp4)
      simpa only [hv3_σ2, hv4_σ2, pow_one] using hfac
    have hrad := qmin_recip_ndvd_both_lc4q K hABC P hq1_ge5 h12 h23 h34 hpf hr_ge1 hs_gt hrs_le
      hσ3_fac hσ4_fac hσ2_fac
    exact hclose_rad (lt_of_lt_of_le hrad (le_max_right _ _))
  · have hdiv4 : ∀ p, p.Prime → p ∣ σ 1 (q₄ ^ 2) → p ∣ q₂ * q₃ := fun p hp hpσ ↦ by
      rw [hσ4_eq, hσ4_fac] at hpσ
      rcases hp.dvd_mul.mp hpσ with hps | hp3
      · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hps) q₃
      · exact dvd_mul_of_dvd_right hp3 q₂
    have hdiv2 : ∀ p, p.Prime → p ∣ σ 1 (q₂ ^ (2 * e₂)) → p ∣ q₁ * q₃ * q₄ := fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
          (index_pos_lc4q P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with hp1 | hp2 | hp3 | hp4
      · rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_right q₁ q₃) q₄
      · rw [hp2] at hpσ
        have hcop := coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₂_p.not_dvd_one)
      · rw [hp3]; exact dvd_mul_of_dvd_left (dvd_mul_left q₃ q₁) q₄
      · rw [hp4]; exact dvd_mul_left q₄ (q₁ * q₃)
    rcases qmin_recip_ndvd_not_both_lc4q K hABC hodd hperf P hα1 hq1_ge5 h12 h23 h34 hpf hq₁_m hp_dvd
        he3_1 he4_1 hr_ge1 hs_gt hrs_le hσ3_fac hσ4_fac hq3q4_lt hboth hdiv4 hdiv2 with hrad | hn42
    · exact hclose_rad (lt_of_lt_of_le hrad (le_max_left _ _))
    · exact lt_of_lt_of_le hn42 (le_max_right _ _)

/-! ### Block 5 — Anti-Spoof & Exact Pure-`ℕ` Margin Certificate -/

/-- **Theorem 6 (Anti-Spoof & Pure-`ℕ` Margin Certificate for `ω(d) = 4, q₀ ∈ {q_min, q₃}`)**:
Certifies Descartes' spoof (`22021 = 19^2 * 61`), Voight's negative spoof (`-127`),
the concrete `q₂ = 7, e₂ = 4` factorization `σ 1 (7 ^ 8) = 3 ^ 2 * 19 * 37 * 1063`, and all key
pure-`ℕ` margins across Theorems 1–5 (`478 * 46 > 9 * 49 * 48`, `94 * 998 > 291 ^ 2`,
`11 * 51 ^ 2 > 554 * 51 + 277`, `7 ^ 20 > 4 * 10 ^ 7 * 21 ^ 7`, plus `N = 384`, `N = 96`,
`N = 48`, and `N = 500` elimination margins). -/
theorem descartes_and_voight_omega4_qmin_q3_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    478 * 46 > 9 * 49 * 48 ∧ 94 * 998 > 291 ^ 2 ∧
    11 * 51 ^ 2 > 554 * 51 + 277 ∧ 7 ^ 20 > 4 * 10 ^ 7 * 21 ^ 7 ∧
    (σ 1 (7 ^ 8) = 3 ^ 2 * 19 * 37 * 1063 ∧ Nat.Prime 19 ∧ Nat.Prime 37 ∧ Nat.Prime 1063) ∧
    (34753 * 3811587 > 220896 * 590590 ∧ 255649 * 582532 > 441792 * 295295 ∧
      189 * 99314 > 49 * 331338 ∧ 3 * 238 > 14 * 49 ∧ 3 * 334 > 20 * 49 ∧
      498984 * 6 > 2514018) := by
  have h := descartes_and_voight_hirzebruch_filter
  have hσ78 : σ 1 (7 ^ 8) = 3 ^ 2 * 19 * 37 * 1063 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨hσ78, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

end Strategy.Proofs
