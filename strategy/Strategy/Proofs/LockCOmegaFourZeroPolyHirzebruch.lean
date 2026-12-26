module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockCAlphaOneStrata
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C (`ω(d) = 4` & All-`k` `3k + 3 → 3k`) — First Zero-`Poly`, Zero-`JRB` Breach

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global instances [`IMP-06`], strictly anti-`IMP-12`, zero warnings):

1. `hv_elim_g_general_k`: uniform-in-`g` Hirzebruch–Vojta elimination for all `k = ω(d) ≥ 2`:
   `(q₀ : ℝ) ^ (2 * e₀ - 2 - 2 * ε) ≤ (12 * C ^ 2) * (radical P.index / q₀ : ℝ) ^ 3`.
2. `lock_c_parametric_k_qmax_3k_zero_poly_of_hirzebruch_vojta`: all-`k` (`k ≥ 3`) upgrade
   from `3 * k + 3 ≤ 2 * e₀` down to `3 * k ≤ 2 * e₀` at `q₀ = q_max` (all `g ≥ 1`, 0 `Poly`, 0 `JRB`).
3. `lock_c_omega_four_qmax_e0_ge5_zero_poly_of_hirzebruch_vojta` &
   `lock_c_omega_four_qmax_e0_four_collapse_zero_poly`: 100% closure of `ω(d) = 4, q₀ = q_max, 5 ≤ e₀`
   and tight collapse of `e₀ = 4` (`4 ≤ e_a ∧ 4 ≤ e_b`, `5 ≤ e_a ∧ 3 ≤ e_b`, `∀ i, e_i ≤ 3` all closed).
4. `lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc`: 100% closure of `ω(d) = 4, q₀ < q_max, 2 ≤ e_max`
   under `EffectiveABC` ALONE (forces `e_max = 1` above `B`).
5. `lock_c_omega_four_q1_q2_e3_ge3_closed_of_effective_abc`: 100% closure of `ω(d) = 4, q₀ ∈ {q₁, q₂}, 3 ≤ e₃`
   under `EffectiveABC` ALONE (forces `e₄ = 1 ∧ e₃ ≤ 2` above `B`).
6. `lock_c_omega_four_m_matrix_all_orderings_zero_poly_master`: 5 all-4-ordering M-matrix closures via
   symmetric dual-weight helper `lp_dual4_sym_bound` (`(8,2)`, `(5,3)` under `EffectiveABC` alone;
   `(6,2)` at `N = 96`, `(3,3)` at `N = 48`, `(2,4)` at `N = 96` under `EffectiveABC + hTV`).
7. `descartes_and_voight_omega4_hirzebruch_filter`: anti-spoof & pure-`ℕ` margin certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Radical, Elimination & Dual-Weight Helpers (`_lc4h`) -/

private theorem m_pos_lc4h {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc4h {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_lc4h (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc4h {a M : ℕ} (hM : 0 < M)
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

private theorem squarefree_le_of_prime_dvd_lc4h {s M : ℕ} (hs_pos : 0 < s) (hsq : Squarefree s)
    (hM : 0 < M) (h : ∀ r, r.Prime → r ∣ s → r ∣ M) : s ≤ M := by
  have hrad_eq : s = radical s := by
    refine Nat.dvd_antisymm ?_ (by unfold radical; exact Nat.prod_primeFactors_dvd s)
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_pos.ne']
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
    have hle : s.factorization r ≤ 1 := by
      by_contra h2
      exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (hsq r (by
        rw [← sq]
        exact (Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hs_pos.ne' |>.mpr (by omega)))
    simpa only [pow_one] using pow_dvd_pow r hle
  rw [hrad_eq]
  exact radical_le_of_prime_dvd_lc4h hM h

private theorem prime_mem_m_of_mem_index_lc4h {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc4h P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc4h P).ne').mp hqm⟩

private theorem q0_mem_index_pf_lc4h {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_lc4h P).ne'⟩

private theorem sigma_prime_pow_dvd_index_of_ne_lc4h
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q (prime_mem_m_of_mem_index_lc4h P hq_d).1 hne

private theorem real_le_pow_lc4h {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private theorem mul_lt_mul_of_le_of_lt_pos_lc4h {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c < d) (ha : 0 < a) (hc : 0 ≤ c) : a * c < b * d :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_left hcd ha) (mul_le_mul_of_nonneg_right hab (le_trans hc hcd.le))

private def nielBound_lc4h (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_lc4h {a b : ℕ} (h : a ≤ b) :
    nielBound_lc4h a ≤ nielBound_lc4h b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem niel_bound_of_sum_le_lc4h
    {n q₀ E : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hsum : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ E) :
    n < nielBound_lc4h (2 * E + 2) := by
  obtain ⟨_, hΩ_le, hn_lt⟩ :=
    alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
  have hΩ_bd : bigOmega P.index + 2 ≤ 2 * E + 2 := by omega
  exact lt_of_lt_of_le hn_lt (nielBound_mono_lc4h hΩ_bd)

private theorem abc_nat_pow_lc4h (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc4h (a * b * c)) hrad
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

private theorem abc_sigma_prime_pow_rad_lc4h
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
      refine radical_le_of_prime_dvd_lc4h (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc4h K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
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

private theorem abc_nongen_erase_rad_lc4h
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
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4h P.index) hq_dvd_rad) hq_p.pos
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4h hodd hperf P hα1 hq₀_m hp_dvd hq_d hne
  exact abc_sigma_prime_pow_rad_lc4h K hABC N hN q (P.m.factorization q) (radical P.index / q)
    hq_p (prime_mem_m_of_mem_index_lc4h P hq_d).2 hR_pos fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * P.m.factorization q)
      have hr_ne : r ≠ q := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lc4h P).ne'⟩
      have hr_rad : r ∣ q * (radical P.index / q) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrd
      exact ((Nat.coprime_primes hr hq_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad

private theorem elim_g_abc96_lc4h
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : 3 ≤ P.m.factorization q₀) :
    (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) <
      K (1 / 96) ^ 288 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 291 := by
  set e₀ := P.m.factorization q₀
  set R' := radical P.index / q₀
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  have hR'_pos : 0 < R' := Nat.div_pos
    (Nat.le_of_dvd (radical_pos_lc4h P.index) (Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d)) hq₀_p.pos
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    (1 / 96) (by norm_num)
  dsimp only at hu
  have h96 := pow_lt_pow_left₀ hu (by positivity) (by decide : 96 ≠ 0)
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

private theorem elim_two_pow_lc4h {x y C₁ C₂ : ℝ} {a b c d m : ℕ}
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
  have hxm : x ^ m < C₁ ^ c * C₂ ^ b := lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _)
  exact lt_of_le_of_lt (real_le_pow_lc4h hx hm) hxm

private theorem elim_three_pow_lc4h {x y z C₀ C₁ C₂ : ℝ} {a b c d e f m : ℕ}
    (hx : 1 ≤ x) (hy : 0 < y) (hz : 0 < z) (hC₀ : 0 < C₀) (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (heq : m + b * (e * d + f * c) = a * c * d)
    (h0 : x ^ a < C₀ * y ^ b * z ^ b)
    (h1 : y ^ c < C₁ * x ^ e)
    (h2 : z ^ d < C₂ * x ^ f) :
    x < C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c) := by
  have hx0 : 0 < x := by linarith
  have hcd_ne : c * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hbd_ne : b * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hbc_ne : b * c ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp0 := pow_lt_pow_left₀ h0 (pow_nonneg hx0.le a) hcd_ne
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hy.le c) hbd_ne
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hz.le d) hbc_ne
  have hcomb : x ^ m * x ^ (b * (e * d + f * c)) <
      (C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c)) * x ^ (b * (e * d + f * c)) := by
    have hL : x ^ m * x ^ (b * (e * d + f * c)) = (x ^ a) ^ (c * d) := by
      rw [← pow_add, heq, ← pow_mul, mul_assoc]
    have hM : (C₀ * y ^ b * z ^ b) ^ (c * d) =
        C₀ ^ (c * d) * ((y ^ c) ^ (b * d) * (z ^ d) ^ (b * c)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
      congr 2 <;> [congr 1; congr 1] <;> ring
    have hR : C₀ ^ (c * d) * ((C₁ * x ^ e) ^ (b * d) * (C₂ * x ^ f) ^ (b * c)) =
        (C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c)) * x ^ (b * (e * d + f * c)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc C₀ ^ (c * d) * (C₁ ^ (b * d) * x ^ (e * (b * d)) * (C₂ ^ (b * c) * x ^ (f * (b * c))))
          = (C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c)) * (x ^ (e * (b * d)) * x ^ (f * (b * c))) := by ring
        _ = (C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c)) * x ^ (b * (e * d + f * c)) := by
            rw [← pow_add]; congr 2; ring
    calc x ^ m * x ^ (b * (e * d + f * c)) = (x ^ a) ^ (c * d) := hL
      _ < (C₀ * y ^ b * z ^ b) ^ (c * d) := hp0
      _ = C₀ ^ (c * d) * ((y ^ c) ^ (b * d) * (z ^ d) ^ (b * c)) := hM
      _ < C₀ ^ (c * d) * ((C₁ * x ^ e) ^ (b * d) * (C₂ * x ^ f) ^ (b * c)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity))
            (pow_pos hC₀ (c * d))
      _ = (C₀ ^ (c * d) * C₁ ^ (b * d) * C₂ ^ (b * c)) * x ^ (b * (e * d + f * c)) := hR
  exact lt_of_le_of_lt (real_le_pow_lc4h hx hm) (lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _))

private theorem subst_pow_lc4h {x y z C₁ C₂ : ℝ} {a b c d e f m : ℕ}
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

private theorem lp_dual4_sym_bound
    {x₀ x₁ x₂ x₃ C₀ C₁ : ℝ} {A₀ B₀ A₁ B₁ w₀ w₁ m₀ m₁ : ℕ}
    (hx₀ : 1 ≤ x₀) (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (hw₁ : 1 ≤ w₁) (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁)
    (heq₀ : m₀ + 3 * w₁ * B₁ = w₀ * A₀)
    (heq₁ : m₁ + w₀ * B₀ + 2 * w₁ * B₁ = w₁ * A₁)
    (h0 : x₀ ^ A₀ ≤ C₀ * (x₁ * x₂ * x₃) ^ B₀)
    (h1 : x₁ ^ A₁ < C₁ * (x₀ * x₂ * x₃) ^ B₁)
    (h2 : x₂ ^ A₁ < C₁ * (x₀ * x₁ * x₃) ^ B₁)
    (h3 : x₃ ^ A₁ < C₁ * (x₀ * x₁ * x₂) ^ B₁) :
    x₀ * x₁ * x₂ * x₃ < C₀ ^ w₀ * C₁ ^ (3 * w₁) := by
  have hx₀p : 0 < x₀ := by linarith
  have hx₁p : 0 < x₁ := by linarith
  have hx₂p : 0 < x₂ := by linarith
  have hx₃p : 0 < x₃ := by linarith
  have hp0 := pow_le_pow_left₀ (pow_nonneg hx₀p.le A₀) h0 w₀
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hx₁p.le A₁) (by omega : w₁ ≠ 0)
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hx₂p.le A₁) (by omega : w₁ ≠ 0)
  have hp3 := pow_lt_pow_left₀ h3 (pow_nonneg hx₃p.le A₁) (by omega : w₁ ≠ 0)
  set E₀ := 3 * w₁ * B₁
  set E₁ := w₀ * B₀ + 2 * w₁ * B₁
  have hprod_lt : (x₀ ^ A₀) ^ w₀ * (x₁ ^ A₁) ^ w₁ * (x₂ ^ A₁) ^ w₁ * (x₃ ^ A₁) ^ w₁ <
      (C₀ * (x₁ * x₂ * x₃) ^ B₀) ^ w₀ * (C₁ * (x₀ * x₂ * x₃) ^ B₁) ^ w₁ *
      (C₁ * (x₀ * x₁ * x₃) ^ B₁) ^ w₁ * (C₁ * (x₀ * x₁ * x₂) ^ B₁) ^ w₁ := by
    have h01 := mul_lt_mul_of_le_of_lt_pos_lc4h hp0 hp1
      (pow_pos (pow_pos hx₀p A₀) w₀) (pow_nonneg (pow_nonneg hx₁p.le A₁) w₁)
    have h012 := mul_lt_mul'' h01 hp2 (by positivity) (by positivity)
    exact mul_lt_mul'' h012 hp3 (by positivity) (by positivity)
  have hL : (x₀ ^ A₀) ^ w₀ * (x₁ ^ A₁) ^ w₁ * (x₂ ^ A₁) ^ w₁ * (x₃ ^ A₁) ^ w₁ =
      (x₀ ^ m₀ * x₁ ^ m₁ * x₂ ^ m₁ * x₃ ^ m₁) * (x₀ ^ E₀ * x₁ ^ E₁ * x₂ ^ E₁ * x₃ ^ E₁) := by
    have h0' : (x₀ ^ A₀) ^ w₀ = x₀ ^ m₀ * x₀ ^ E₀ := by
      rw [← pow_mul, mul_comm A₀ w₀, ← heq₀, pow_add]
    have h1' : (x₁ ^ A₁) ^ w₁ = x₁ ^ m₁ * x₁ ^ E₁ := by
      rw [← pow_mul, mul_comm A₁ w₁, ← heq₁, add_assoc, pow_add]
    have h2' : (x₂ ^ A₁) ^ w₁ = x₂ ^ m₁ * x₂ ^ E₁ := by
      rw [← pow_mul, mul_comm A₁ w₁, ← heq₁, add_assoc, pow_add]
    have h3' : (x₃ ^ A₁) ^ w₁ = x₃ ^ m₁ * x₃ ^ E₁ := by
      rw [← pow_mul, mul_comm A₁ w₁, ← heq₁, add_assoc, pow_add]
    rw [h0', h1', h2', h3']; ring
  have hR : (C₀ * (x₁ * x₂ * x₃) ^ B₀) ^ w₀ * (C₁ * (x₀ * x₂ * x₃) ^ B₁) ^ w₁ *
      (C₁ * (x₀ * x₁ * x₃) ^ B₁) ^ w₁ * (C₁ * (x₀ * x₁ * x₂) ^ B₁) ^ w₁ =
      (C₀ ^ w₀ * C₁ ^ (3 * w₁)) * (x₀ ^ E₀ * x₁ ^ E₁ * x₂ ^ E₁ * x₃ ^ E₁) := by
    simp only [mul_pow, ← pow_mul]
    have hC1 : C₁ ^ w₁ * C₁ ^ w₁ * C₁ ^ w₁ = C₁ ^ (3 * w₁) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have h0' : x₀ ^ (B₁ * w₁) * x₀ ^ (B₁ * w₁) * x₀ ^ (B₁ * w₁) = x₀ ^ E₀ := by
      rw [← pow_add, ← pow_add]; dsimp only [E₀]; congr 1; ring
    have h1' : x₁ ^ (B₀ * w₀) * x₁ ^ (B₁ * w₁) * x₁ ^ (B₁ * w₁) = x₁ ^ E₁ := by
      rw [← pow_add, ← pow_add]; dsimp only [E₁]; congr 1; ring
    have h2' : x₂ ^ (B₀ * w₀) * x₂ ^ (B₁ * w₁) * x₂ ^ (B₁ * w₁) = x₂ ^ E₁ := by
      rw [← pow_add, ← pow_add]; dsimp only [E₁]; congr 1; ring
    have h3' : x₃ ^ (B₀ * w₀) * x₃ ^ (B₁ * w₁) * x₃ ^ (B₁ * w₁) = x₃ ^ E₁ := by
      rw [← pow_add, ← pow_add]; dsimp only [E₁]; congr 1; ring
    calc C₀ ^ w₀ * (x₁ ^ (B₀ * w₀) * x₂ ^ (B₀ * w₀) * x₃ ^ (B₀ * w₀)) *
          (C₁ ^ w₁ * (x₀ ^ (B₁ * w₁) * x₂ ^ (B₁ * w₁) * x₃ ^ (B₁ * w₁))) *
          (C₁ ^ w₁ * (x₀ ^ (B₁ * w₁) * x₁ ^ (B₁ * w₁) * x₃ ^ (B₁ * w₁))) *
          (C₁ ^ w₁ * (x₀ ^ (B₁ * w₁) * x₁ ^ (B₁ * w₁) * x₂ ^ (B₁ * w₁)))
        = (C₀ ^ w₀ * (C₁ ^ w₁ * C₁ ^ w₁ * C₁ ^ w₁)) *
          ((x₀ ^ (B₁ * w₁) * x₀ ^ (B₁ * w₁) * x₀ ^ (B₁ * w₁)) *
           (x₁ ^ (B₀ * w₀) * x₁ ^ (B₁ * w₁) * x₁ ^ (B₁ * w₁)) *
           (x₂ ^ (B₀ * w₀) * x₂ ^ (B₁ * w₁) * x₂ ^ (B₁ * w₁)) *
           (x₃ ^ (B₀ * w₀) * x₃ ^ (B₁ * w₁) * x₃ ^ (B₁ * w₁))) := by ring
      _ = (C₀ ^ w₀ * C₁ ^ (3 * w₁)) * (x₀ ^ E₀ * x₁ ^ E₁ * x₂ ^ E₁ * x₃ ^ E₁) := by
          rw [hC1, h0', h1', h2', h3']
  rw [hL, hR] at hprod_lt
  have hmain : x₀ ^ m₀ * x₁ ^ m₁ * x₂ ^ m₁ * x₃ ^ m₁ < C₀ ^ w₀ * C₁ ^ (3 * w₁) :=
    lt_of_mul_lt_mul_right hprod_lt (by positivity)
  have hle : x₀ * x₁ * x₂ * x₃ ≤ x₀ ^ m₀ * x₁ ^ m₁ * x₂ ^ m₁ * x₃ ^ m₁ := by
    have ha := real_le_pow_lc4h hx₀ hm₀
    have hb := real_le_pow_lc4h hx₁ hm₁
    have hc := real_le_pow_lc4h hx₂ hm₁
    have hd := real_le_pow_lc4h hx₃ hm₁
    gcongr
  exact lt_of_le_of_lt hle hmain

private theorem omega_four_sorted_primes_lc4h {n : ℕ} (P : OddPerfectParams n)
    (hω4 : omega P.index = 4) :
    ∃ q₁ q₂ q₃ q₄ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ P.index.primeFactors = {q₁, q₂, q₃, q₄} := by
  unfold omega at hω4
  set S := P.index.primeFactors
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set q₄ := S.max' hS_ne
  have hq₄_mem : q₄ ∈ S := Finset.max'_mem S hS_ne
  set S₃ := S.erase q₄
  have hS₃_card : S₃.card = 3 := by rw [Finset.card_erase_of_mem hq₄_mem, hω4]
  have hS₃_ne : S₃.Nonempty := Finset.card_pos.mp (by omega)
  set q₃ := S₃.max' hS₃_ne
  have hq₃_mem : q₃ ∈ S₃ := Finset.max'_mem S₃ hS₃_ne
  have h34 : q₃ < q₄ :=
    lt_of_le_of_ne (Finset.le_max' S q₃ (Finset.mem_of_mem_erase hq₃_mem)) (Finset.ne_of_mem_erase hq₃_mem)
  set S₂ := S₃.erase q₃
  have hS₂_card : S₂.card = 2 := by rw [Finset.card_erase_of_mem hq₃_mem, hS₃_card]
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  set q₂ := S₂.max' hS₂_ne
  have hq₂_mem : q₂ ∈ S₂ := Finset.max'_mem S₂ hS₂_ne
  have h23 : q₂ < q₃ :=
    lt_of_le_of_ne (Finset.le_max' S₃ q₂ (Finset.mem_of_mem_erase hq₂_mem)) (Finset.ne_of_mem_erase hq₂_mem)
  set S₁ := S₂.erase q₂
  have hS₁_card : S₁.card = 1 := by rw [Finset.card_erase_of_mem hq₂_mem, hS₂_card]
  obtain ⟨q₁, hS₁_eq⟩ := Finset.card_eq_one.mp hS₁_card
  have hq₁_mem : q₁ ∈ S₁ := by rw [hS₁_eq]; exact Finset.mem_singleton_self q₁
  have h12 : q₁ < q₂ :=
    lt_of_le_of_ne (Finset.le_max' S₂ q₁ (Finset.mem_of_mem_erase hq₁_mem)) (Finset.ne_of_mem_erase hq₁_mem)
  have hS_eq : S = {q₁, q₂, q₃, q₄} := by
    have h1 : S₂ = insert q₂ S₁ := (Finset.insert_erase hq₂_mem).symm
    have h2 : S₃ = insert q₃ S₂ := (Finset.insert_erase hq₃_mem).symm
    have h3 : S = insert q₄ S₃ := (Finset.insert_erase hq₄_mem).symm
    rw [h3, h2, h1, hS₁_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨q₁, q₂, q₃, q₄, h12, h23, h34, hS_eq⟩

private theorem rad_div_eq_mul3_of_pf4_lc4h {n a b c d : ℕ} (P : OddPerfectParams n)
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

/-! ### Block 1 — General-`k` Hirzebruch–Vojta `g`-Elimination & Parametric `3k + 3 → 3k` Upgrade -/

/-- **Theorem 1 (General-`k` Hirzebruch–Vojta `g`-Elimination)**:
For every `e₀ ≥ 2` and `ε > 0`, `TruncatedVojtaSigmaSurfaceStmt` gives `C > 0` such that
for EVERY odd perfect number with `P.α = 1`, `2 ≤ omega P.index`, and Euler generator `q₀`
of exponent `e₀`, setting `R' := radical P.index / q₀`:
`(q₀ : ℝ) ^ (2 * e₀ - 2 - 2 * ε) ≤ (12 * C ^ 2) * (R' : ℝ) ^ 3`. -/
theorem hv_elim_g_general_k
    (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e₀ : ℕ) (he₀ : 2 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → 2 ≤ omega P.index →
        q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
        let R' : ℕ := radical P.index / q₀
        (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) ≤ (12 * C ^ 2) * (R' : ℝ) ^ 3 := by
  obtain ⟨C, hC_pos, hHV⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hε
  refine ⟨C, hC_pos, fun n hodd hperf P q₀ hα1 _hω2 hq₀_m he0_eq hp_dvd ↦ ?_⟩
  intro R'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m (he0_eq.symm ▸ hp_dvd)
  have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
  have hrad_eq : q₀ * R' = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
  have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4h P.index) hq₀_dvd_rad) hq₀_p.pos
  have hprime_dvd_R' : ∀ r : ℕ, r.Prime → r ∣ P.index → r ≠ q₀ → r ∣ R' := fun r hr hrd hrne ↦ by
    have hrmem : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrd, (index_pos_lc4h P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrmem
    exact ((Nat.coprime_primes hr hq₀_p).mpr hrne).dvd_of_dvd_mul_left hr_rad
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hg_eq : g = eulerGeneratorCofactor P q₀ := by
    dsimp only [g]; unfold eulerGeneratorCofactor; rw [he0_eq]
  obtain ⟨hg_pos, _, _, hcop_gq0, _, hg_dvd_d, _⟩ :=
    alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m (he0_eq.symm ▸ hp_dvd)
  rw [← hg_eq] at hg_pos hcop_gq0 hg_dvd_d
  have hrad_g : radical g ≤ R' :=
    radical_le_of_prime_dvd_lc4h hR'_pos fun r hr hrg ↦
      hprime_dvd_R' r hr (dvd_trans hrg hg_dvd_d) fun h ↦
        hr.not_dvd_one (by rw [← hcop_gq0.gcd_eq_one]; exact Nat.dvd_gcd hrg (h ▸ dvd_rfl))
  have h2s_le : 2 * P.s ≤ 3 * g * R' := by
    by_cases hq0_s : q₀ ∣ P.s
    · have hcong := (q0_dvd_g_add_one_and_two_mul_le_three_mul_g P hα1 hq₀_p hq0_s hp_dvd).2.2.2
      have hndvd : ¬ (q₀ ∣ P.s / q₀) := fun hd ↦ hq₀_p.not_isUnit
        (P.hs_squarefree q₀ (by rw [← Nat.mul_div_cancel' hq0_s]; exact mul_dvd_mul_left _ hd))
      have hsq_le : P.s / q₀ ≤ R' :=
        squarefree_le_of_prime_dvd_lc4h
          (Nat.div_pos (Nat.le_of_dvd P.hs_pos hq0_s) hq₀_p.pos)
          (P.hs_squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hq0_s)) hR'_pos fun r hr hrs ↦
            hprime_dvd_R' r hr (dvd_trans hrs (dvd_trans (Nat.div_dvd_of_dvd hq0_s) ⟨P.u ^ 2, rfl⟩))
              fun h ↦ hndvd (h ▸ hrs)
      calc 2 * P.s = (2 * q₀) * (P.s / q₀) := by rw [mul_assoc, Nat.mul_div_cancel' hq0_s]
        _ ≤ (3 * g) * R' := Nat.mul_le_mul hcong hsq_le
    · have hs_le : P.s ≤ R' :=
        squarefree_le_of_prime_dvd_lc4h P.hs_pos P.hs_squarefree hR'_pos fun r hr hrs ↦
          hprime_dvd_R' r hr (dvd_trans hrs ⟨P.u ^ 2, rfl⟩) fun h ↦ hq0_s (h ▸ hrs)
      calc 2 * P.s ≤ 3 * 1 * R' := by omega
        _ ≤ 3 * g * R' := Nat.mul_le_mul_right R' (Nat.mul_le_mul_left 3 hg_pos)
  have hmaster := (hHV n P q₀ hα1 hq₀_m he0_eq hp_dvd).2.2
  have hrad_r : (radical g : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hrad_g
  have hs_r : (P.s : ℝ) ≤ (3 / 2 : ℝ) * (g : ℝ) * (R' : ℝ) := by
    have hc : (2 : ℝ) * (P.s : ℝ) ≤ 3 * (g : ℝ) * (R' : ℝ) := by exact_mod_cast h2s_le
    linarith
  have hcomb : (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * (g : ℝ) ≤
      ((12 * C ^ 2) * (R' : ℝ) ^ 3) * (g : ℝ) := by
    calc (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * (g : ℝ)
        ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmaster
      _ ≤ (8 * C ^ 2) * (R' : ℝ) ^ 2 * ((3 / 2 : ℝ) * (g : ℝ) * (R' : ℝ)) := by gcongr
      _ = ((12 * C ^ 2) * (R' : ℝ) ^ 3) * (g : ℝ) := by ring
  exact le_of_mul_le_mul_right hcomb (Nat.cast_pos.mpr hg_pos)

/-- **Theorem 2 (All-`k` Parametric Upgrade `3k + 3 → 3k`, Zero `Poly`, Zero `JRB`)**:
For EVERY `k ≥ 3`, under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt`,
every odd perfect number with `P.α = 1`, `omega P.index = k`, `q₀ = max(P.index.primeFactors)`,
and `3 * k ≤ 2 * P.m.factorization q₀` satisfies `n < B` (all unbounded `g ≥ 1`). -/
theorem lock_c_parametric_k_qmax_3k_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (k : ℕ) (hk3 : 3 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = k →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      3 * k ≤ 2 * P.m.factorization q₀ → n < B := by
  let N_k : ℕ := 9 * k + 12
  let e_a : ℕ := (3 * k + 1) / 2
  let e_b : ℕ := (3 * k + 1) / 2 + 1
  obtain ⟨C_a, hC_a, hHV_a⟩ := hv_elim_g_general_k hTV e_a (by omega) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C_b, hC_b, hHV_b⟩ := hv_elim_g_general_k hTV e_b (by omega) (by norm_num : (0 : ℝ) < 1 / 4)
  let C : ℝ := max C_a C_b
  have hC_pos : 0 < C := lt_of_lt_of_le hC_a (le_max_left _ _)
  let R_real : ℝ := max (K (1 / (N_k : ℝ)) ^ (3 * k * N_k)) (((12 * C ^ 2) ^ 2) ^ k)
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R_real
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨B_rad, fun n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hq₀_max he_ge ↦ ?_⟩
  by_cases he_high : 3 * k + 3 ≤ 2 * P.m.factorization q₀
  · have hrad := (alpha_one_parametric_k_any_g_abc K hABC n k hodd hperf P hα1 (by omega) hωk
      q₀ hq₀_m hp_dvd hq₀_max he_high).2
    have hrad_le : radical P.index ≤ R_nat :=
      Nat.cast_le.mp (le_of_lt (lt_trans hrad (lt_of_le_of_lt (le_max_left _ _) hR_nat)))
    exact hB_rad n hodd hperf P hrad_le
  · have he_ab : P.m.factorization q₀ = e_a ∨ P.m.factorization q₀ = e_b := by omega
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
    have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
    set R' : ℕ := radical P.index / q₀
    have hrad_eq : q₀ * R' = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
    have hR'_lt : R' < q₀ ^ (k - 1) := by
      have hcard : (P.index.primeFactors.erase q₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
      have hrad_split : radical P.index = q₀ * ∏ q ∈ P.index.primeFactors.erase q₀, q := by
        unfold radical; exact (Finset.mul_prod_erase _ _ hq₀_d).symm
      have hR'_eq : R' = ∏ q ∈ P.index.primeFactors.erase q₀, q :=
        Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by rw [hrad_eq, hrad_split])
      rw [hR'_eq]
      obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < (P.index.primeFactors.erase q₀).card)
      have hq₁_lt : q₁ < q₀ :=
        lt_of_le_of_ne (hq₀_max q₁ (Finset.mem_of_mem_erase hq₁)) (Finset.ne_of_mem_erase hq₁)
      calc ∏ q ∈ P.index.primeFactors.erase q₀, q
          = q₁ * ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
            (Finset.mul_prod_erase _ _ hq₁).symm
        _ < q₀ * ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ := by
            have hle : ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q ≤
                ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ :=
              Finset.prod_le_prod fun q hq ↦
                hq₀_max q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
            have hpos : 0 < ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
              Finset.prod_pos fun q hq ↦
                (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).pos
            exact Nat.mul_lt_mul_of_lt_of_le' hq₁_lt hle hpos
        _ = q₀ ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hq₁, ← pow_succ', hcard,
              Nat.sub_add_cancel (by omega : 1 ≤ k - 1)]
    have hHV : (q₀ : ℝ) ^ ((2 * P.m.factorization q₀ : ℝ) - 2 - 2 * (1 / 4 : ℝ)) ≤
        (12 * C ^ 2) * (R' : ℝ) ^ 3 := by
      rcases he_ab with h | h
      · have h1 := hHV_a n hodd hperf P q₀ hα1 (by omega) hq₀_m h (h ▸ hp_dvd)
        have hC_le : C_a ≤ C := le_max_left _ _
        rw [h]; exact le_trans h1 (by gcongr)
      · have h1 := hHV_b n hodd hperf P q₀ hα1 (by omega) hq₀_m h (h ▸ hp_dvd)
        have hC_le : C_b ≤ C := le_max_right _ _
        rw [h]; exact le_trans h1 (by gcongr)
    have hq0_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < 12 * C ^ 2 := by
      have hexp : ((3 * (k - 1) : ℕ) : ℝ) + (1 : ℝ) / 2 ≤
          (2 * P.m.factorization q₀ : ℝ) - 2 - 2 * (1 / 4 : ℝ) := by
        have hk_r : (3 : ℝ) * (k : ℝ) ≤ 2 * (P.m.factorization q₀ : ℝ) := by exact_mod_cast he_ge
        have hkm1 : ((3 * (k - 1) : ℕ) : ℝ) = 3 * (k : ℝ) - 3 := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
        rw [hkm1]; linarith
      have hR'_r : (R' : ℝ) < (q₀ : ℝ) ^ (k - 1) := by exact_mod_cast hR'_lt
      have hR3 : (R' : ℝ) ^ 3 < (q₀ : ℝ) ^ (3 * (k - 1)) := by
        calc (R' : ℝ) ^ 3 < ((q₀ : ℝ) ^ (k - 1)) ^ 3 := pow_lt_pow_left₀ hR'_r (Nat.cast_nonneg _) (by decide)
          _ = (q₀ : ℝ) ^ (3 * (k - 1)) := by rw [← pow_mul, mul_comm]
      have hcomb : (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ (3 * (k - 1)) <
          (12 * C ^ 2) * (q₀ : ℝ) ^ (3 * (k - 1)) := by
        calc (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ (3 * (k - 1))
            = (q₀ : ℝ) ^ (((3 * (k - 1) : ℕ) : ℝ) + (1 : ℝ) / 2) := by
              rw [Real.rpow_add (Nat.cast_pos.mpr hq₀_p.pos), Real.rpow_natCast, mul_comm]
          _ ≤ (q₀ : ℝ) ^ ((2 * P.m.factorization q₀ : ℝ) - 2 - 2 * (1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₀_p.one_le) hexp
          _ ≤ (12 * C ^ 2) * (R' : ℝ) ^ 3 := hHV
          _ < (12 * C ^ 2) * (q₀ : ℝ) ^ (3 * (k - 1)) := mul_lt_mul_of_pos_left hR3 (by positivity)
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_lt : (q₀ : ℝ) < (12 * C ^ 2) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hq0_half (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q₀)] at hsq
      simpa only [show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one] using hsq
    have hrad_lt_qk : radical P.index < q₀ ^ k := by
      rw [← hrad_eq]
      calc q₀ * R' < q₀ * q₀ ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hR'_lt hq₀_p.pos
        _ = q₀ ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hrad_r : (radical P.index : ℝ) < ((12 * C ^ 2) ^ 2) ^ k :=
      lt_trans (by exact_mod_cast hrad_lt_qk)
        (pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg q₀) (by omega))
    have hrad_le : radical P.index ≤ R_nat :=
      Nat.cast_le.mp (le_of_lt (lt_trans hrad_r (lt_of_le_of_lt (le_max_right _ _) hR_nat)))
    exact hB_rad n hodd hperf P hrad_le

/-! ### Block 2 — `ω(d) = 4, q₀ = q_max`: 100% Closure of `5 ≤ e₀` & Tight Collapse of `e₀ = 4` -/

/-- **Theorem 3a (`ω(d) = 4, q₀ = q_max, 5 ≤ e₀` — 100% Closed, Zero `Poly`, Zero `JRB`)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt`, every odd perfect
number with `P.α = 1`, `omega P.index = 4`, `q₀ = q_max`, and `5 ≤ e₀` satisfies `n < B`. -/
theorem lock_c_omega_four_qmax_e0_ge5_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      5 ≤ P.m.factorization q₀ → n < B := by
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  obtain ⟨B_ge6, hB_ge6⟩ := lock_c_parametric_k_qmax_3k_zero_poly_of_hirzebruch_vojta K hABC hTV 4 (by decide)
  obtain ⟨C, hC_pos, hHV⟩ := hv_elim_g_general_k hTV 5 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  let C24 : ℝ := (12 * C ^ 2) ^ 24
  let M_q0 : ℝ := C24 ^ 238 * (K (1 / 48) ^ 48) ^ 72
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q0
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  refine ⟨max B_ge6 (max B_rad (nielBound_lc4h 24)),
    fun n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd hq₀_max he5 ↦ ?_⟩
  by_cases he6 : 6 ≤ P.m.factorization q₀
  · exact lt_of_lt_of_le (hB_ge6 n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd hq₀_max (by omega))
      (le_max_left _ _)
  have he0_5 : P.m.factorization q₀ = 5 := by omega
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  set S := P.index.primeFactors.erase q₀
  have hS_card : S.card = 3 := by rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hω4
  by_cases hall_le2 : ∀ q ∈ S, P.m.factorization q ≤ 2
  · have hsum_le11 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 11 := by
      rw [← Finset.add_sum_erase _ _ hq₀_d]
      change P.m.factorization q₀ + ∑ q ∈ S, P.m.factorization q ≤ 11
      have hS_sum : ∑ q ∈ S, P.m.factorization q ≤ 6 := by
        calc ∑ q ∈ S, P.m.factorization q ≤ ∑ _q ∈ S, 2 := Finset.sum_le_sum hall_le2
          _ = 6 := by rw [Finset.sum_const, hS_card]; decide
      omega
    have hn24 := niel_bound_of_sum_le_lc4h hodd hperf P hα1 hq₀_m hp_dvd hsum_le11
    rw [show 2 * 11 + 2 = 24 by decide] at hn24
    exact lt_of_lt_of_le hn24 (le_trans (le_max_right _ _) (le_max_right _ _))
  · push Not at hall_le2
    obtain ⟨a, ha_S, hea3⟩ := hall_le2
    have ha_d : a ∈ P.index.primeFactors := Finset.mem_of_mem_erase ha_S
    have ha_ne : a ≠ q₀ := Finset.ne_of_mem_erase ha_S
    have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_d
    have hSa_card : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha_S, hS_card]
    obtain ⟨b, c, hbc, hSa_eq⟩ := Finset.card_eq_two.mp hSa_card
    have hb_S : b ∈ S := Finset.mem_of_mem_erase (by rw [hSa_eq]; simp)
    have hc_S : c ∈ S := Finset.mem_of_mem_erase (by rw [hSa_eq]; simp)
    have hb_lt : b < q₀ := lt_of_le_of_ne (hq₀_max b (Finset.mem_of_mem_erase hb_S)) (Finset.ne_of_mem_erase hb_S)
    have hc_lt : c < q₀ := lt_of_le_of_ne (hq₀_max c (Finset.mem_of_mem_erase hc_S)) (Finset.ne_of_mem_erase hc_S)
    have ha_lt : a < q₀ := lt_of_le_of_ne (hq₀_max a ha_d) ha_ne
    have hpf : P.index.primeFactors = {q₀, a, b, c} := by
      have h1 : S = insert a (S.erase a) := (Finset.insert_erase ha_S).symm
      have h2 : P.index.primeFactors = insert q₀ S := (Finset.insert_erase hq₀_d).symm
      rw [h2, h1, hSa_eq]
    have hrad_split := rad_div_eq_mul3_of_pf4_lc4h P ha_ne.symm (Finset.ne_of_mem_erase hb_S).symm
      (Finset.ne_of_mem_erase hc_S).symm
      (Finset.ne_of_mem_erase (by rw [hSa_eq]; simp : b ∈ S.erase a)).symm
      (Finset.ne_of_mem_erase (by rw [hSa_eq]; simp : c ∈ S.erase a)).symm hbc hpf
    have hHV5 := hHV n hodd hperf P q₀ hα1 (by omega) hq₀_m he0_5 (he0_5 ▸ hp_dvd)
    rw [show ((2 * (5 : ℕ) : ℝ) - 2 - 2 * (1 / 48 : ℝ)) = 191 / 24 by push_cast; ring, hrad_split.2] at hHV5
    have hq0_47 : (q₀ : ℝ) ^ 47 < C24 * (a : ℝ) ^ 72 := by
      have h24 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) hHV5 24
      have hL : ((q₀ : ℝ) ^ ((191 : ℝ) / 24)) ^ 24 = (q₀ : ℝ) ^ 47 * (q₀ : ℝ) ^ 144 := by
        rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
        norm_num; ring
      have hbc_lt : (b : ℝ) * (c : ℝ) < (q₀ : ℝ) ^ 2 := by
        have hnat : b * c < q₀ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' hb_lt hc_lt
        have hcast : ((b * c : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hcomb : (q₀ : ℝ) ^ 47 * (q₀ : ℝ) ^ 144 < (C24 * (a : ℝ) ^ 72) * (q₀ : ℝ) ^ 144 := by
        rw [← hL]
        calc ((q₀ : ℝ) ^ ((191 : ℝ) / 24)) ^ 24
            ≤ ((12 * C ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3) ^ 24 := h24
          _ = C24 * (a : ℝ) ^ 72 * ((b : ℝ) * (c : ℝ)) ^ 72 := by
              dsimp only [C24]; push_cast; ring
          _ < C24 * (a : ℝ) ^ 72 * ((q₀ : ℝ) ^ 2) ^ 72 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbc_lt (by positivity) (by decide))
                (mul_pos (pow_pos (by positivity) 24) (pow_pos (Nat.cast_pos.mpr ha_p.pos) 72))
          _ = (C24 * (a : ℝ) ^ 72) * (q₀ : ℝ) ^ 144 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have ha_238 : (a : ℝ) ^ 238 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 := by
      have habc := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd ha_d ha_ne
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc
      have hR_lt : radical P.index / a < q₀ ^ 3 := by
        have hrad_a : radical P.index = a * (q₀ * b * c) := by rw [hrad_split.1]; ring
        have hdiv : radical P.index / a = q₀ * b * c := by rw [hrad_a, Nat.mul_div_cancel_left _ ha_p.pos]
        rw [hdiv]
        have hbc' : b * c < q₀ * q₀ := Nat.mul_lt_mul'' hb_lt hc_lt
        calc q₀ * b * c = q₀ * (b * c) := by ring
          _ < q₀ * (q₀ * q₀) := Nat.mul_lt_mul_of_pos_left hbc' hq₀_p.pos
          _ = q₀ ^ 3 := by ring
      have hR_r : ((radical P.index / a : ℕ) : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hR_lt
      calc (a : ℝ) ^ 238 ≤ (a : ℝ) ^ ((2 * P.m.factorization a - 1) * 48 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)
        _ < K (1 / 48) ^ 48 * ((radical P.index / a : ℕ) : ℝ) ^ 49 := habc
        _ < K (1 / 48) ^ 48 * ((q₀ : ℝ) ^ 3) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
              (pow_pos hK48_pos 48)
        _ = K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 := by rw [← pow_mul]
    have hq0_lt : (q₀ : ℝ) < M_q0 := elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₀_p.one_le)
      (Nat.cast_pos.mpr ha_p.pos) (by positivity) (pow_pos hK48_pos 48)
      (by decide) (by decide) (by decide) (by norm_num : 602 + 72 * 147 = 47 * 238) hq0_47 ha_238
    have hq0_nat : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hq0_lt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad_split.1]
      calc q₀ * a * b * c ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq0_nat.le (le_trans ha_lt.le hq0_nat.le))
              (le_trans hb_lt.le hq0_nat.le)) (le_trans hc_lt.le hq0_nat.le)
        _ = Q_bd ^ 4 := by ring
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_trans (le_max_left _ _) (le_max_right _ _))

/-- **Theorem 3b (`ω(d) = 4, q₀ = q_max, e₀ = 4` — Tight Zero-`Poly` Collapse)**:
Closes `4 ≤ e_a ∧ 4 ≤ e_b` (`71 * 334 - 72 * 294 = 2546`), `5 ≤ e_a ∧ 3 ≤ e_b`
(`71 * 430 * 238 - 72 * 147 * 668 = 196028`), and `∀ i, e_i ≤ 3` (Nielsen `∑ e_i ≤ 13`),
forcing a unique `a ∈ P.index.primeFactors.erase q₀` with `4 ≤ e_a` and tight bounds on the
remaining two primes above `B`. -/
theorem lock_c_omega_four_qmax_e0_four_collapse_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      P.m.factorization q₀ = 4 → B ≤ n →
      ∃ a ∈ P.index.primeFactors.erase q₀,
        4 ≤ P.m.factorization a ∧
        ∀ b ∈ (P.index.primeFactors.erase q₀).erase a,
          P.m.factorization b ≤ 3 ∧ (5 ≤ P.m.factorization a → P.m.factorization b ≤ 2) := by
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  obtain ⟨C, hC_pos, hHV⟩ := hv_elim_g_general_k hTV 4 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  let C24 : ℝ := (12 * C ^ 2) ^ 24
  let M_44 : ℝ := C24 ^ 334 * (K (1 / 48) ^ 48 * K (1 / 48) ^ 48) ^ 72
  let M_53 : ℝ := C24 ^ (430 * 238) * (K (1 / 48) ^ 48) ^ (72 * 238) * (K (1 / 48) ^ 48) ^ (72 * 430)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt (max M_44 M_53)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  refine ⟨max B_rad (nielBound_lc4h 28),
    fun n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd hq₀_max he0_4 hBn ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  set S := P.index.primeFactors.erase q₀
  have hS_card : S.card = 3 := by rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hω4
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha_S, ha_max⟩ := Finset.exists_max_image S P.m.factorization hS_ne
  have hea_ge4 : 4 ≤ P.m.factorization a := by
    by_contra hlt4
    have hsum_le13 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 13 := by
      rw [← Finset.add_sum_erase _ _ hq₀_d]
      change P.m.factorization q₀ + ∑ q ∈ S, P.m.factorization q ≤ 13
      have hS_sum : ∑ q ∈ S, P.m.factorization q ≤ 9 := by
        calc ∑ q ∈ S, P.m.factorization q ≤ ∑ _q ∈ S, 3 :=
              Finset.sum_le_sum fun q hq ↦ le_trans (ha_max q hq) (by omega)
          _ = 9 := by rw [Finset.sum_const, hS_card]; decide
      omega
    have hn28 := niel_bound_of_sum_le_lc4h hodd hperf P hα1 hq₀_m hp_dvd hsum_le13
    rw [show 2 * 13 + 2 = 28 by decide] at hn28
    have hle : nielBound_lc4h 28 ≤ n := le_trans (le_max_right _ _) hBn
    omega
  refine ⟨a, ha_S, hea_ge4, fun b hb_Sa ↦ ?_⟩
  have ha_d : a ∈ P.index.primeFactors := Finset.mem_of_mem_erase ha_S
  have ha_ne : a ≠ q₀ := Finset.ne_of_mem_erase ha_S
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_d
  have ha_lt : a < q₀ := lt_of_le_of_ne (hq₀_max a ha_d) ha_ne
  have hb_S : b ∈ S := Finset.mem_of_mem_erase hb_Sa
  have hba_ne : b ≠ a := Finset.ne_of_mem_erase hb_Sa
  have hb_d : b ∈ P.index.primeFactors := Finset.mem_of_mem_erase hb_S
  have hb_ne : b ≠ q₀ := Finset.ne_of_mem_erase hb_S
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_d
  have hb_lt : b < q₀ := lt_of_le_of_ne (hq₀_max b hb_d) hb_ne
  have hSab_card : ((S.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb_Sa, Finset.card_erase_of_mem ha_S, hS_card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hSab_card
  have hc_Sab : c ∈ (S.erase a).erase b := by rw [hc_eq]; exact Finset.mem_singleton_self c
  have hcb_ne : c ≠ b := Finset.ne_of_mem_erase hc_Sab
  have hc_Sa : c ∈ S.erase a := Finset.mem_of_mem_erase hc_Sab
  have hca_ne : c ≠ a := Finset.ne_of_mem_erase hc_Sa
  have hc_S : c ∈ S := Finset.mem_of_mem_erase hc_Sa
  have hc_d : c ∈ P.index.primeFactors := Finset.mem_of_mem_erase hc_S
  have hc_ne : c ≠ q₀ := Finset.ne_of_mem_erase hc_S
  have hc_lt : c < q₀ := lt_of_le_of_ne (hq₀_max c hc_d) hc_ne
  have hpf : P.index.primeFactors = {q₀, a, b, c} := by
    have h1 : S.erase a = insert b ((S.erase a).erase b) := (Finset.insert_erase hb_Sa).symm
    have h2 : S = insert a (S.erase a) := (Finset.insert_erase ha_S).symm
    have h3 : P.index.primeFactors = insert q₀ S := (Finset.insert_erase hq₀_d).symm
    rw [h3, h2, h1, hc_eq]
  have hrad_split := rad_div_eq_mul3_of_pf4_lc4h P ha_ne.symm hb_ne.symm hc_ne.symm
    hba_ne.symm hca_ne.symm hcb_ne.symm hpf
  have hclose_q0 : (q₀ : ℝ) < max M_44 M_53 → False := fun hlt ↦ by
    have hq0_nat : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad_split.1]
      calc q₀ * a * b * c ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq0_nat.le (le_trans ha_lt.le hq0_nat.le))
              (le_trans hb_lt.le hq0_nat.le)) (le_trans hc_lt.le hq0_nat.le)
        _ = Q_bd ^ 4 := by ring
    have hlt_n := hB_rad n hodd hperf P hrad_le
    have hle_n : B_rad ≤ n := le_trans (le_max_left _ _) hBn
    omega
  have hHV4 := hHV n hodd hperf P q₀ hα1 (by omega) hq₀_m he0_4 (he0_4 ▸ hp_dvd)
  rw [show ((2 * (4 : ℕ) : ℝ) - 2 - 2 * (1 / 48 : ℝ)) = 143 / 24 by push_cast; ring, hrad_split.2] at hHV4
  have hq0_71 : (q₀ : ℝ) ^ 71 < C24 * (a : ℝ) ^ 72 * (b : ℝ) ^ 72 := by
    have h24 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) hHV4 24
    have hL : ((q₀ : ℝ) ^ ((143 : ℝ) / 24)) ^ 24 = (q₀ : ℝ) ^ 71 * (q₀ : ℝ) ^ 72 := by
      rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
      norm_num; ring
    have hc_r : (c : ℝ) < (q₀ : ℝ) := by exact_mod_cast hc_lt
    have hcomb : (q₀ : ℝ) ^ 71 * (q₀ : ℝ) ^ 72 < (C24 * (a : ℝ) ^ 72 * (b : ℝ) ^ 72) * (q₀ : ℝ) ^ 72 := by
      rw [← hL]
      calc ((q₀ : ℝ) ^ ((143 : ℝ) / 24)) ^ 24
          ≤ ((12 * C ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3) ^ 24 := h24
        _ = (C24 * (a : ℝ) ^ 72 * (b : ℝ) ^ 72) * (c : ℝ) ^ 72 := by dsimp only [C24]; push_cast; ring
        _ < (C24 * (a : ℝ) ^ 72 * (b : ℝ) ^ 72) * (q₀ : ℝ) ^ 72 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc_r (Nat.cast_nonneg _) (by decide))
              (mul_pos (mul_pos (pow_pos (by positivity) 24) (pow_pos (Nat.cast_pos.mpr ha_p.pos) 72))
                (pow_pos (Nat.cast_pos.mpr hb_p.pos) 72))
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have habc_elem : ∀ x ∈ P.index.primeFactors, x ≠ q₀ →
      (x : ℝ) ^ ((2 * P.m.factorization x - 1) * 48 - 2) < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 := by
    intro x hx hne
    have hraw := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hx hne
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
    have hx_p := Nat.prime_of_mem_primeFactors hx
    have hx_lt : x < q₀ := lt_of_le_of_ne (hq₀_max x hx) hne
    have hR_lt : radical P.index / x < q₀ ^ 3 := by
      have hrad_lt : radical P.index < x * q₀ ^ 3 := by
        rw [hrad_split.1]
        have hperm : q₀ * a * b * c < x * q₀ ^ 3 := by
          rw [hpf] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxq0 | hxa | hxb | hxc
          · exact absurd hxq0 hne
          · rw [hxa]
            have : b * c < q₀ * q₀ := Nat.mul_lt_mul'' hb_lt hc_lt
            calc q₀ * a * b * c = a * (q₀ * (b * c)) := by ring
              _ < a * (q₀ * (q₀ * q₀)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₀_p.pos) ha_p.pos
              _ = a * q₀ ^ 3 := by ring
          · rw [hxb]
            have : a * c < q₀ * q₀ := Nat.mul_lt_mul'' ha_lt hc_lt
            calc q₀ * a * b * c = b * (q₀ * (a * c)) := by ring
              _ < b * (q₀ * (q₀ * q₀)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₀_p.pos) hb_p.pos
              _ = b * q₀ ^ 3 := by ring
          · rw [hxc]
            have : a * b < q₀ * q₀ := Nat.mul_lt_mul'' ha_lt hb_lt
            calc q₀ * a * b * c = c * (q₀ * (a * b)) := by ring
              _ < c * (q₀ * (q₀ * q₀)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₀_p.pos) (Nat.prime_of_mem_primeFactors hc_d).pos
              _ = c * q₀ ^ 3 := by ring
        exact hperm
      have hdvd : x ∣ radical P.index := Finset.dvd_prod_of_mem (fun t ↦ t) hx
      exact Nat.lt_of_mul_lt_mul_left (a := x) (by rwa [Nat.mul_div_cancel' hdvd])
    have hR_r : ((radical P.index / x : ℕ) : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hR_lt
    calc (x : ℝ) ^ ((2 * P.m.factorization x - 1) * 48 - 2)
        < K (1 / 48) ^ 48 * ((radical P.index / x : ℕ) : ℝ) ^ 49 := hraw
      _ < K (1 / 48) ^ 48 * ((q₀ : ℝ) ^ 3) ^ 49 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
            (pow_pos hK48_pos 48)
      _ = K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 := by rw [← pow_mul]
  refine ⟨?_, fun hea5 ↦ ?_⟩
  · by_contra hgt3
    have ha_334 : (a : ℝ) ^ 334 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega))
        (habc_elem a ha_d ha_ne)
    have hb_334 : (b : ℝ) ^ 334 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega))
        (habc_elem b hb_d hb_ne)
    have hab_334 : ((a : ℝ) * (b : ℝ)) ^ 334 < (K (1 / 48) ^ 48 * K (1 / 48) ^ 48) * (q₀ : ℝ) ^ 294 := by
      rw [mul_pow]
      calc (a : ℝ) ^ 334 * (b : ℝ) ^ 334
          < (K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147) * (K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147) :=
            mul_lt_mul'' ha_334 hb_334 (by positivity) (by positivity)
        _ = (K (1 / 48) ^ 48 * K (1 / 48) ^ 48) * (q₀ : ℝ) ^ 294 := by ring
    have hq0_71' : (q₀ : ℝ) ^ 71 < C24 * ((a : ℝ) * (b : ℝ)) ^ 72 := by
      simpa only [mul_pow, mul_assoc] using hq0_71
    have hq0_lt : (q₀ : ℝ) < M_44 := elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₀_p.one_le)
      (mul_pos (Nat.cast_pos.mpr ha_p.pos) (Nat.cast_pos.mpr hb_p.pos))
      (by positivity) (by positivity) (by decide) (by decide) (by decide)
      (by norm_num : 2546 + 72 * 294 = 71 * 334) hq0_71' hab_334
    exact hclose_q0 (lt_of_lt_of_le hq0_lt (le_max_left _ _))
  · by_contra hgt2
    have ha_430 : (a : ℝ) ^ 430 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega))
        (habc_elem a ha_d ha_ne)
    have hb_238 : (b : ℝ) ^ 238 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 147 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega))
        (habc_elem b hb_d hb_ne)
    have hq0_lt : (q₀ : ℝ) < M_53 := elim_three_pow_lc4h (Nat.one_le_cast.mpr hq₀_p.one_le)
      (Nat.cast_pos.mpr ha_p.pos) (Nat.cast_pos.mpr hb_p.pos) (by positivity)
      (pow_pos hK48_pos 48) (pow_pos hK48_pos 48) (by decide) (by decide) (by decide) (by decide)
      (by norm_num : 196028 + 72 * (147 * 238 + 147 * 430) = 71 * 430 * 238) hq0_71 ha_430 hb_238
    exact hclose_q0 (lt_of_lt_of_le hq0_lt (le_max_right _ _))

/-! ### Block 3 — `EffectiveABC` ALONE Closures of `ω(d) = 4, q₀ < q_max` (`2 ≤ e₄` & `3 ≤ e₃`) -/

/-- **Theorem 4 (`ω(d) = 4, q₀ < q_max, 2 ≤ e_max` — 100% Closed under `EffectiveABC` ALONE)**:
Forces `P.m.factorization q_max = 1` above `B` whenever `omega P.index = 4` and `q₀ < q_max`
(ZERO `hTV`, ZERO `Poly`, ZERO `JRB`). -/
theorem lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ q_max : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q_max ∈ P.index.primeFactors → (∀ q ∈ P.index.primeFactors, q ≤ q_max) →
      q₀ < q_max → 2 ≤ P.m.factorization q_max → n < B := by
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  let M_e3 : ℝ := K (1 / 24) ^ 24
  let M_ng : ℝ := (K (1 / 48) ^ 48) ^ 238 * (K (1 / 48) ^ 48) ^ 49
  let M_e0 : ℝ := (K (1 / 96) ^ 96) ^ 1016 * (K (1 / 96) ^ 288) ^ 97
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt (max M_e3 (max M_ng M_e0))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  refine ⟨max B_rad (nielBound_lc4h 28),
    fun n hodd hperf P q₀ q_max hα1 hω4 hq₀_m hp_dvd hqm_d hqm_max hq0_ltm he4_ge2 ↦ ?_⟩
  obtain ⟨q₁, q₂, q₃, q₄, h12, h23, h34, hpf⟩ := omega_four_sorted_primes_lc4h P hω4
  have hqm_eq : q_max = q₄ := by
    have hq4_le : q₄ ≤ q_max := hqm_max q₄ (by rw [hpf]; simp)
    rw [hpf] at hqm_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm_d
    rcases hqm_d with rfl | rfl | rfl | rfl <;> omega
  subst q_max
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hqm_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  have hrad_4 := rad_div_eq_mul3_of_pf4_lc4h P h34.ne' (lt_trans h23 h34).ne'
    (lt_trans h12 (lt_trans h23 h34)).ne' h23.ne' (lt_trans h12 h23).ne' h12.ne'
    (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hclose_q4 : (q₄ : ℝ) < max M_e3 (max M_ng M_e0) → n < max B_rad (nielBound_lc4h 28) := fun hlt ↦ by
    have hq4_nat : q₄ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad_4.1]
      calc q₄ * q₃ * q₂ * q₁ ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq4_nat.le (le_trans h34.le hq4_nat.le))
              (le_trans (lt_trans h23 h34).le hq4_nat.le))
              (le_trans (lt_trans h12 (lt_trans h23 h34)).le hq4_nat.le)
        _ = Q_bd ^ 4 := by ring
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_max_left _ _)
  -- Subcase 1: `3 ≤ e₄` ⇒ `abc(1/24)` gives `q₄^43 < K(1/24)^24`.
  by_cases he4_ge3 : 3 ≤ P.m.factorization q₄
  · have hraw := abc_nongen_erase_rad_lc4h K hABC 24 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hqm_d hq0_ltm.ne'
    rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at hraw
    have hR_lt : radical P.index / q₄ < q₄ ^ 3 := by
      rw [hrad_4.2]
      have h1 : q₃ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' h34 (lt_trans h23 h34)
      calc q₃ * q₂ * q₁ < (q₄ * q₄) * q₄ :=
            Nat.mul_lt_mul'' h1 (lt_trans h12 (lt_trans h23 h34))
        _ = q₄ ^ 3 := by ring
    have hR_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₄ : ℝ) ^ 3 := by exact_mod_cast hR_lt
    have hq4_43 : (q₄ : ℝ) ^ 43 < M_e3 := by
      have hcomb : (q₄ : ℝ) ^ 43 * (q₄ : ℝ) ^ 75 < M_e3 * (q₄ : ℝ) ^ 75 := by
        calc (q₄ : ℝ) ^ 43 * (q₄ : ℝ) ^ 75 = (q₄ : ℝ) ^ 118 := by ring
          _ ≤ (q₄ : ℝ) ^ ((2 * P.m.factorization q₄ - 1) * 24 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₄_p.one_le) (by omega)
          _ < K (1 / 24) ^ 24 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 25 := hraw
          _ < K (1 / 24) ^ 24 * ((q₄ : ℝ) ^ 3) ^ 25 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK24_pos 24)
          _ = M_e3 * (q₄ : ℝ) ^ 75 := by dsimp only [M_e3]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    exact hclose_q4 (lt_of_le_of_lt (real_le_pow_lc4h (k := 43) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
      (lt_of_lt_of_le hq4_43 (le_max_left _ _)))
  -- Subcase 2: `e₄ = 2`.
  have he4_2 : P.m.factorization q₄ = 2 := by omega
  set S_ng := (P.index.primeFactors.erase q₄).erase q₀
  have hq₀_e4 : q₀ ∈ P.index.primeFactors.erase q₄ := Finset.mem_erase.mpr ⟨hq0_ltm.ne, hq₀_d⟩
  have hSng_card : S_ng.card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_e4, Finset.card_erase_of_mem hqm_d]; exact congrArg (· - 2) hω4
  obtain ⟨a, b, hab, hSng_eq⟩ := Finset.card_eq_two.mp hSng_card
  have ha_Sng : a ∈ S_ng := by rw [hSng_eq]; simp
  have hb_Sng : b ∈ S_ng := by rw [hSng_eq]; simp
  have ha_d : a ∈ P.index.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_Sng)
  have hb_d : b ∈ P.index.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_Sng)
  have ha_ne0 : a ≠ q₀ := Finset.ne_of_mem_erase ha_Sng
  have hb_ne0 : b ≠ q₀ := Finset.ne_of_mem_erase hb_Sng
  have ha_ne4 : a ≠ q₄ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha_Sng)
  have hb_ne4 : b ≠ q₄ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_Sng)
  have ha_lt4 : a < q₄ := lt_of_le_of_ne (hqm_max a ha_d) ha_ne4
  have hb_lt4 : b < q₄ := lt_of_le_of_ne (hqm_max b hb_d) hb_ne4
  have hpf' : P.index.primeFactors = {q₄, q₀, a, b} := by
    have h1 : P.index.primeFactors.erase q₄ = insert q₀ S_ng := (Finset.insert_erase hq₀_e4).symm
    have h2 : P.index.primeFactors = insert q₄ (P.index.primeFactors.erase q₄) :=
      (Finset.insert_erase hqm_d).symm
    rw [h2, h1, hSng_eq]
  have hrad_4' := rad_div_eq_mul3_of_pf4_lc4h P hq0_ltm.ne' ha_ne4.symm hb_ne4.symm
    ha_ne0.symm hb_ne0.symm hab hpf'
  -- Subcase 2a: some non-generator `x ∈ {a, b}` has `3 ≤ e_x` (`44*238 - 49*147 = 3269`).
  by_cases hng3 : ∃ x ∈ S_ng, 3 ≤ P.m.factorization x
  · obtain ⟨x, hx_Sng, hex3⟩ := hng3
    have hx_d : x ∈ P.index.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_Sng)
    have hx_ne0 : x ≠ q₀ := Finset.ne_of_mem_erase hx_Sng
    have hx_ne4 : x ≠ q₄ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx_Sng)
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_d
    have hR4_lt : radical P.index / q₄ < x * q₄ ^ 2 := by
      rw [hrad_4'.2]
      rw [hSng_eq] at hx_Sng; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_Sng
      rcases hx_Sng with rfl | rfl
      · have : q₀ * b < q₄ * q₄ := Nat.mul_lt_mul'' hq0_ltm hb_lt4
        calc q₀ * x * b = x * (q₀ * b) := by ring
          _ < x * (q₄ * q₄) := Nat.mul_lt_mul_of_pos_left this hx_p.pos
          _ = x * q₄ ^ 2 := by ring
      · have : q₀ * a < q₄ * q₄ := Nat.mul_lt_mul'' hq0_ltm ha_lt4
        calc q₀ * a * x = x * (q₀ * a) := by ring
          _ < x * (q₄ * q₄) := Nat.mul_lt_mul_of_pos_left this hx_p.pos
          _ = x * q₄ ^ 2 := by ring
    have hq4_44 : (q₄ : ℝ) ^ 44 < K (1 / 48) ^ 48 * (x : ℝ) ^ 49 := by
      have hraw := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hqm_d hq0_ltm.ne'
      rw [he4_2, show (2 * 2 - 1) * 48 - 2 = 142 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
      have hR_r : ((radical P.index / q₄ : ℕ) : ℝ) < (x : ℝ) * (q₄ : ℝ) ^ 2 := by exact_mod_cast hR4_lt
      have hcomb : (q₄ : ℝ) ^ 44 * (q₄ : ℝ) ^ 98 < (K (1 / 48) ^ 48 * (x : ℝ) ^ 49) * (q₄ : ℝ) ^ 98 := by
        calc (q₄ : ℝ) ^ 44 * (q₄ : ℝ) ^ 98 = (q₄ : ℝ) ^ 142 := by ring
          _ < K (1 / 48) ^ 48 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 49 := hraw
          _ < K (1 / 48) ^ 48 * ((x : ℝ) * (q₄ : ℝ) ^ 2) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK48_pos 48)
          _ = (K (1 / 48) ^ 48 * (x : ℝ) ^ 49) * (q₄ : ℝ) ^ 98 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hx_238 : (x : ℝ) ^ 238 < K (1 / 48) ^ 48 * (q₄ : ℝ) ^ 147 := by
      have hraw := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hx_d hx_ne0
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
      have hRx_lt : radical P.index / x < q₄ ^ 3 := by
        have hdvd : x ∣ radical P.index := Finset.dvd_prod_of_mem (fun t ↦ t) hx_d
        refine Nat.lt_of_mul_lt_mul_left (a := x) ?_
        rw [Nat.mul_div_cancel' hdvd, hrad_4'.1]
        rw [hSng_eq] at hx_Sng; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_Sng
        rcases hx_Sng with rfl | rfl
        · have : q₀ * b < q₄ * q₄ := Nat.mul_lt_mul'' hq0_ltm hb_lt4
          calc q₄ * q₀ * x * b = x * (q₄ * (q₀ * b)) := by ring
            _ < x * (q₄ * (q₄ * q₄)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₄_p.pos) hx_p.pos
            _ = x * q₄ ^ 3 := by ring
        · have : q₀ * a < q₄ * q₄ := Nat.mul_lt_mul'' hq0_ltm ha_lt4
          calc q₄ * q₀ * a * x = x * (q₄ * (q₀ * a)) := by ring
            _ < x * (q₄ * (q₄ * q₄)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₄_p.pos) hx_p.pos
            _ = x * q₄ ^ 3 := by ring
      have hR_r : ((radical P.index / x : ℕ) : ℝ) < (q₄ : ℝ) ^ 3 := by exact_mod_cast hRx_lt
      calc (x : ℝ) ^ 238 ≤ (x : ℝ) ^ ((2 * P.m.factorization x - 1) * 48 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hx_p.one_le) (by omega)
        _ < K (1 / 48) ^ 48 * ((radical P.index / x : ℕ) : ℝ) ^ 49 := hraw
        _ < K (1 / 48) ^ 48 * ((q₄ : ℝ) ^ 3) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
              (pow_pos hK48_pos 48)
        _ = K (1 / 48) ^ 48 * (q₄ : ℝ) ^ 147 := by rw [← pow_mul]
    have hq4_lt : (q₄ : ℝ) < M_ng := elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₄_p.one_le)
      (Nat.cast_pos.mpr hx_p.pos) (pow_pos hK48_pos 48) (pow_pos hK48_pos 48)
      (by decide) (by decide) (by decide) (by norm_num : 3269 + 49 * 147 = 44 * 238) hq4_44 hx_238
    exact hclose_q4 (lt_of_lt_of_le hq4_lt (le_trans (le_max_left _ _) (le_max_right _ _)))
  -- Subcase 2b: `8 ≤ e₀` (`elim_g(1/96)`: `92 * 1016 - 97 * 873 = 8791`).
  by_cases he0_ge8 : 8 ≤ P.m.factorization q₀
  · have hq4_92 : (q₄ : ℝ) ^ 92 < K (1 / 96) ^ 96 * (q₀ : ℝ) ^ 97 := by
      have hraw := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hqm_d hq0_ltm.ne'
      rw [he4_2, show (2 * 2 - 1) * 96 - 2 = 286 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
      have hR4_lt : radical P.index / q₄ < q₀ * q₄ ^ 2 := by
        rw [hrad_4'.2]
        have : a * b < q₄ * q₄ := Nat.mul_lt_mul'' ha_lt4 hb_lt4
        calc q₀ * a * b = q₀ * (a * b) := by ring
          _ < q₀ * (q₄ * q₄) := Nat.mul_lt_mul_of_pos_left this hq₀_p.pos
          _ = q₀ * q₄ ^ 2 := by ring
      have hR_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₀ : ℝ) * (q₄ : ℝ) ^ 2 := by exact_mod_cast hR4_lt
      have hcomb : (q₄ : ℝ) ^ 92 * (q₄ : ℝ) ^ 194 < (K (1 / 96) ^ 96 * (q₀ : ℝ) ^ 97) * (q₄ : ℝ) ^ 194 := by
        calc (q₄ : ℝ) ^ 92 * (q₄ : ℝ) ^ 194 = (q₄ : ℝ) ^ 286 := by ring
          _ < K (1 / 96) ^ 96 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 97 := hraw
          _ < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₄ : ℝ) ^ 2) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK96_pos 96)
          _ = (K (1 / 96) ^ 96 * (q₀ : ℝ) ^ 97) * (q₄ : ℝ) ^ 194 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_1016 : (q₀ : ℝ) ^ 1016 < K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 873 := by
      have hraw := elim_g_abc96_lc4h K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
      have hR0_lt : radical P.index / q₀ < q₄ ^ 3 := by
        have hdvd : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun t ↦ t) hq₀_d
        refine Nat.lt_of_mul_lt_mul_left (a := q₀) ?_
        rw [Nat.mul_div_cancel' hdvd, hrad_4'.1]
        have : a * b < q₄ * q₄ := Nat.mul_lt_mul'' ha_lt4 hb_lt4
        calc q₄ * q₀ * a * b = q₀ * (q₄ * (a * b)) := by ring
          _ < q₀ * (q₄ * (q₄ * q₄)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this hq₄_p.pos) hq₀_p.pos
          _ = q₀ * q₄ ^ 3 := by ring
      have hR_r : ((radical P.index / q₀ : ℕ) : ℝ) < (q₄ : ℝ) ^ 3 := by exact_mod_cast hR0_lt
      calc (q₀ : ℝ) ^ 1016 ≤ (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
        _ < K (1 / 96) ^ 288 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 291 := hraw
        _ < K (1 / 96) ^ 288 * ((q₄ : ℝ) ^ 3) ^ 291 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_r (Nat.cast_nonneg _) (by decide))
              (pow_pos hK96_pos 288)
        _ = K (1 / 96) ^ 288 * (q₄ : ℝ) ^ 873 := by rw [← pow_mul]
    have hq4_lt : (q₄ : ℝ) < M_e0 := elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₄_p.one_le)
      (Nat.cast_pos.mpr hq₀_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 288)
      (by decide) (by decide) (by decide) (by norm_num : 8791 + 97 * 873 = 92 * 1016) hq4_92 hq0_1016
    exact hclose_q4 (lt_of_lt_of_le hq4_lt (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- Subcase 2c: `e₄ = 2, e_a ≤ 2, e_b ≤ 2, e₀ ≤ 7` ⇒ `∑ e_i ≤ 13` ⇒ Nielsen `n < nielBound 28`.
  push Not at hng3
  have hea_le2 : P.m.factorization a ≤ 2 := by have := hng3 a ha_Sng; omega
  have heb_le2 : P.m.factorization b ≤ 2 := by have := hng3 b hb_Sng; omega
  have hsum_le13 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 13 := by
    have h1 : q₄ ∉ ({q₀, a, b} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hq0_ltm.ne', ha_ne4.symm, hb_ne4.symm⟩
    have h2 : q₀ ∉ ({a, b} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨ha_ne0.symm, hb_ne0.symm⟩
    have h3 : a ∉ ({b} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hab
    rw [hpf', Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    omega
  have hn28 := niel_bound_of_sum_le_lc4h hodd hperf P hα1 hq₀_m hp_dvd hsum_le13
  rw [show 2 * 13 + 2 = 28 by decide] at hn28
  exact lt_of_lt_of_le hn28 (le_max_right _ _)

/-- **Theorem 5 (`ω(d) = 4, q₀ ∈ {q₁, q₂}, 3 ≤ e₃` — 100% Closed under `EffectiveABC` ALONE)**:
Closes 100% of `q₀ ∈ {q₁, q₂} ∧ 3 ≤ e₃`, and combined with Theorem 4 forces `e₄ = 1 ∧ e₃ ≤ 2`
above `B` (ZERO `hTV`, ZERO `Poly`, ZERO `JRB`). Uses exact margin `16996 * 62980 - 18527 * 46463 = 209588079`. -/
theorem lock_c_omega_four_q1_q2_e3_ge3_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (q₀ = q₁ ∨ q₀ = q₂) →
      (3 ≤ P.m.factorization q₃ → n < B) ∧
      (B ≤ n → P.m.factorization q₄ = 1 ∧ P.m.factorization q₃ ≤ 2) := by
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨C96_191, hC96_191_eq⟩ : ∃ x : ℝ, x = (K (1 / 96) ^ 96) ^ 94 * (K (1 / 96) ^ 96) ^ 97 := ⟨_, rfl⟩
  obtain ⟨C96_e0, hC96_e0_eq⟩ : ∃ x : ℝ, x = (K (1 / 96) ^ 288) ^ 94 * (K (1 / 96) ^ 96) ^ 291 := ⟨_, rfl⟩
  have hC96_191_pos : 0 < C96_191 := hC96_191_eq ▸ by positivity
  have hC96_e0_pos : 0 < C96_e0 := hC96_e0_eq ▸ by positivity
  obtain ⟨M3_all, hM3_ge4, hM3_u4, hM3_e12⟩ : ∃ M : ℝ,
      (K (1 / 48) ^ 48) ^ 46 * (K (1 / 48) ^ 48) ^ 49 ≤ M ∧
      C96_191 ^ 62980 * C96_191 ^ 18527 ≤ M ∧
      C96_191 ^ 166192 * C96_e0 ^ 18527 ≤ M :=
    ⟨max ((K (1 / 48) ^ 48) ^ 46 * (K (1 / 48) ^ 48) ^ 49)
      (max (C96_191 ^ 62980 * C96_191 ^ 18527) (C96_191 ^ 166192 * C96_e0 ^ 18527)),
      le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨M4_all, hM4_48, hM4_96⟩ : ∃ M : ℝ,
      K (1 / 48) ^ 48 * M3_all ^ 147 ≤ M ∧ K (1 / 96) ^ 96 * M3_all ^ 291 ≤ M :=
    ⟨max (K (1 / 48) ^ 48 * M3_all ^ 147) (K (1 / 96) ^ 96 * M3_all ^ 291),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M4_all
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  set B : ℕ := max B_e4 (max B_rad (nielBound_lc4h 38))
  have hcore : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (q₀ = q₁ ∨ q₀ = q₂) →
      (2 ≤ P.m.factorization q₄ ∨ 3 ≤ P.m.factorization q₃) → n < B := by
    intro n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 hcase
    have hω4 : omega P.index = 4 := by
      unfold omega; rw [hpf,
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
        Finset.card_singleton]
    have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
    have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
    have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
    have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
      rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have hq0_lt3 : q₀ < q₃ := by rcases hq0_12 with rfl | rfl <;> omega
    have hq0_lt4 : q₀ < q₄ := lt_trans hq0_lt3 h34
    by_cases he4_ge2 : 2 ≤ P.m.factorization q₄
    · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₀ q₄ hα1 hω4 hq₀_m hp_dvd hq₄_d hq4_max hq0_lt4 he4_ge2)
        (le_max_left _ _)
    have he4_1 : P.m.factorization q₄ = 1 := by
      have := (prime_mem_m_of_mem_index_lc4h P hq₄_d).2; omega
    have he3_ge3 : 3 ≤ P.m.factorization q₃ := hcase.resolve_left he4_ge2
    have hrad_4 := rad_div_eq_mul3_of_pf4_lc4h P h34.ne' (lt_trans h23 h34).ne'
      (lt_trans h12 (lt_trans h23 h34)).ne' h23.ne' (lt_trans h12 h23).ne' h12.ne'
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hrad_3 := rad_div_eq_mul3_of_pf4_lc4h P h34.ne h23.ne' (lt_trans h12 h23).ne'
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
    -- Subcase 1: `4 ≤ e₃` (`236 * 46 - 49 * 147 = 3653`).
    by_cases he3_ge4 : 4 ≤ P.m.factorization q₃
    · have hq3_236 : (q₃ : ℝ) ^ 236 < K (1 / 48) ^ 48 * (q₄ : ℝ) ^ 49 := by
        have hraw := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₃_d hq0_lt3.ne'
        rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
        have hR3_lt : radical P.index / q₃ < q₄ * q₃ ^ 2 := by
          rw [hrad_3.2]
          have h12' : q₂ * q₁ < q₃ * q₃ := Nat.mul_lt_mul'' h23 (lt_trans h12 h23)
          calc q₄ * q₂ * q₁ = q₄ * (q₂ * q₁) := by ring
            _ < q₄ * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left h12' hq₄_p.pos
            _ = q₄ * q₃ ^ 2 := by ring
        have hR3_r : ((radical P.index / q₃ : ℕ) : ℝ) < (q₄ : ℝ) * (q₃ : ℝ) ^ 2 := by exact_mod_cast hR3_lt
        have hcomb : (q₃ : ℝ) ^ 236 * (q₃ : ℝ) ^ 98 < (K (1 / 48) ^ 48 * (q₄ : ℝ) ^ 49) * (q₃ : ℝ) ^ 98 := by
          calc (q₃ : ℝ) ^ 236 * (q₃ : ℝ) ^ 98 = (q₃ : ℝ) ^ 334 := by ring
            _ ≤ (q₃ : ℝ) ^ ((2 * P.m.factorization q₃ - 1) * 48 - 2) :=
                pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega)
            _ < K (1 / 48) ^ 48 * ((radical P.index / q₃ : ℕ) : ℝ) ^ 49 := hraw
            _ < K (1 / 48) ^ 48 * ((q₄ : ℝ) * (q₃ : ℝ) ^ 2) ^ 49 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (Nat.cast_nonneg _) (by decide))
                  (pow_pos hK48_pos 48)
            _ = (K (1 / 48) ^ 48 * (q₄ : ℝ) ^ 49) * (q₃ : ℝ) ^ 98 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq4_46 : (q₄ : ℝ) ^ 46 < K (1 / 48) ^ 48 * (q₃ : ℝ) ^ 147 := by
        have hraw := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₄_d hq0_lt4.ne'
        rw [he4_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at hraw
        have hR4_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₃ : ℝ) ^ 3 := by exact_mod_cast hR4_lt3
        calc (q₄ : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 49 := hraw
          _ < K (1 / 48) ^ 48 * ((q₃ : ℝ) ^ 3) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR4_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK48_pos 48)
          _ = K (1 / 48) ^ 48 * (q₃ : ℝ) ^ 147 := by rw [← pow_mul]
      have hq3_lt : (q₃ : ℝ) < M3_all :=
        lt_of_lt_of_le (elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₄_p.pos)
          (pow_pos hK48_pos 48) (pow_pos hK48_pos 48) (by decide) (by decide) (by decide)
          (by norm_num : 3653 + 49 * 147 = 236 * 46) hq3_236 hq4_46) hM3_ge4
      have hq4_lt : (q₄ : ℝ) < M4_all :=
        lt_of_le_of_lt (real_le_pow_lc4h (k := 46) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
          (lt_of_lt_of_le (lt_trans hq4_46 (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK48_pos 48))) hM4_48)
      exact hclose_q4 hq4_lt
    -- Subcase 2: `e₃ = 3, e₄ = 1`.
    have he3_3 : P.m.factorization q₃ = 3 := by omega
    -- Let `q_u` be the non-generator prime in `{q₁, q₂}` so `{q₀, q_u} = {q₁, q₂}`.
    obtain ⟨q_u, hqu_lt3, hqu_ne0, hpf_pair⟩ :
        ∃ q_u : ℕ, q_u < q₃ ∧ q_u ≠ q₀ ∧ P.index.primeFactors = {q₀, q_u, q₃, q₄} := by
      rcases hq0_12 with rfl | rfl
      · exact ⟨q₂, h23, h12.ne', hpf⟩
      · exact ⟨q₁, lt_trans h12 h23, h12.ne,
          by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    have hqu_d : q_u ∈ P.index.primeFactors := by rw [hpf_pair]; simp
    have hqu_p : q_u.Prime := Nat.prime_of_mem_primeFactors hqu_d
    have hrad_4p := rad_div_eq_mul3_of_pf4_lc4h P hq0_lt4.ne' (lt_trans hqu_lt3 h34).ne' h34.ne'
      hqu_ne0.symm hq0_lt3.ne hqu_lt3.ne
      (by clear * - hpf_pair; rw [hpf_pair]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hrad_3p := rad_div_eq_mul3_of_pf4_lc4h P hq0_lt3.ne' hqu_lt3.ne' h34.ne
      hqu_ne0.symm hq0_lt4.ne (lt_trans hqu_lt3 h34).ne
      (by clear * - hpf_pair; rw [hpf_pair]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hq4_94_all : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by
      have hraw := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₄_d hq0_lt4.ne'
      rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
      have hR4_r : ((radical P.index / q₄ : ℕ) : ℝ) < (q₃ : ℝ) ^ 3 := by exact_mod_cast hR4_lt3
      calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((radical P.index / q₄ : ℕ) : ℝ) ^ 97 := hraw
        _ < K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 3) ^ 97 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR4_r (Nat.cast_nonneg _) (by decide))
              (pow_pos hK96_pos 96)
        _ = K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 291 := by rw [← pow_mul]
    -- Universal elimination for either `q_i ∈ {q₀, q_u}`: `q₃^16996 < C96_191 * q_i^18527`.
    have hq3_elim_qi : ∀ qi qj : ℕ, qi.Prime → qj < q₃ →
        radical P.index / q₃ = qi * qj * q₄ → radical P.index / q₄ = qi * qj * q₃ →
        (q₃ : ℝ) ^ 16996 < C96_191 * (qi : ℝ) ^ 18527 := by
      intro qi qj hqi_p hqj_lt3 hR3_eq hR4_eq
      have hq3_381 : (q₃ : ℝ) ^ 381 < K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₄ : ℝ) ^ 97 := by
        have hraw := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₃_d hq0_lt3.ne'
        rw [he3_3, show (2 * 3 - 1) * 96 - 2 = 478 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num, hR3_eq] at hraw
        have hqj_r : (qj : ℝ) < (q₃ : ℝ) := by exact_mod_cast hqj_lt3
        have hcomb : (q₃ : ℝ) ^ 381 * (q₃ : ℝ) ^ 97 <
            (K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₄ : ℝ) ^ 97) * (q₃ : ℝ) ^ 97 := by
          calc (q₃ : ℝ) ^ 381 * (q₃ : ℝ) ^ 97 = (q₃ : ℝ) ^ 478 := by ring
            _ < K (1 / 96) ^ 96 * ((qi * qj * q₄ : ℕ) : ℝ) ^ 97 := hraw
            _ = (K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₄ : ℝ) ^ 97) * (qj : ℝ) ^ 97 := by push_cast; ring
            _ < (K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₄ : ℝ) ^ 97) * (q₃ : ℝ) ^ 97 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hqj_r (Nat.cast_nonneg _) (by decide))
                  (mul_pos (mul_pos (pow_pos hK96_pos 96) (pow_pos (Nat.cast_pos.mpr hqi_p.pos) 97))
                    (pow_pos (Nat.cast_pos.mpr hq₄_p.pos) 97))
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq4_94_qi : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 194 * (qi : ℝ) ^ 97 := by
        have hraw := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₄_d hq0_lt4.ne'
        rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num, hR4_eq] at hraw
        have hqj_r : (qj : ℝ) < (q₃ : ℝ) := by exact_mod_cast hqj_lt3
        calc (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((qi * qj * q₃ : ℕ) : ℝ) ^ 97 := hraw
          _ = (K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₃ : ℝ) ^ 97) * (qj : ℝ) ^ 97 := by push_cast; ring
          _ < (K (1 / 96) ^ 96 * (qi : ℝ) ^ 97 * (q₃ : ℝ) ^ 97) * (q₃ : ℝ) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hqj_r (Nat.cast_nonneg _) (by decide))
                (mul_pos (mul_pos (pow_pos hK96_pos 96) (pow_pos (Nat.cast_pos.mpr hqi_p.pos) 97))
                  (pow_pos (Nat.cast_pos.mpr hq₃_p.pos) 97))
          _ = K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 194 * (qi : ℝ) ^ 97 := by ring
      rw [hC96_191_eq]
      simpa only [show 97 * 94 + 97 * 97 = 18527 by decide] using
        subst_pow_lc4h (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hqi_p.pos)
          (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
          (by decide) (by decide) (by norm_num : 16996 + 97 * 194 = 381 * 94) hq3_381 hq4_94_qi
    -- Sub-branch 2a: `4 ≤ e_u` (`16996 * 62980 - 18527 * 46463 = 209588079`).
    by_cases heu4 : 4 ≤ P.m.factorization q_u
    · have hq3_qu := hq3_elim_qi q_u q₀ hqu_p hq0_lt3
        (by rw [hrad_3p.2]; ring) (by rw [hrad_4p.2]; ring)
      have hqu_670 : (q_u : ℝ) ^ 670 < K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 194 * (q₄ : ℝ) ^ 97 := by
        have hraw := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hqu_d hqu_ne0
        rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at hraw
        have hRu_lt : radical P.index / q_u < q₃ ^ 2 * q₄ := by
          have hdvd : q_u ∣ radical P.index := Finset.dvd_prod_of_mem (fun t ↦ t) hqu_d
          refine Nat.lt_of_mul_lt_mul_left (a := q_u) ?_
          rw [Nat.mul_div_cancel' hdvd, hrad_4p.1]
          calc q₄ * q₀ * q_u * q₃ = q_u * (q₀ * q₃ * q₄) := by ring
            _ < q_u * (q₃ * q₃ * q₄) := Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hq0_lt3 hq₃_p.pos) hq₄_p.pos) hqu_p.pos
            _ = q_u * (q₃ ^ 2 * q₄) := by ring
        have hRu_r : ((radical P.index / q_u : ℕ) : ℝ) < (q₃ : ℝ) ^ 2 * (q₄ : ℝ) := by exact_mod_cast hRu_lt
        calc (q_u : ℝ) ^ 670 ≤ (q_u : ℝ) ^ ((2 * P.m.factorization q_u - 1) * 96 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hqu_p.one_le) (by omega)
          _ < K (1 / 96) ^ 96 * ((radical P.index / q_u : ℕ) : ℝ) ^ 97 := hraw
          _ < K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 2 * (q₄ : ℝ)) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hRu_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK96_pos 96)
          _ = K (1 / 96) ^ 96 * (q₃ : ℝ) ^ 194 * (q₄ : ℝ) ^ 97 := by ring
      have hqu_62980 : (q_u : ℝ) ^ 62980 < C96_191 * (q₃ : ℝ) ^ 46463 := by
        have hq4_pad : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q_u : ℝ) ^ 0 * (q₃ : ℝ) ^ 291 := by
          simpa only [pow_zero, mul_one] using hq4_94_all
        rw [hC96_191_eq]
        simpa only [show 194 * 94 + 97 * 291 = 46463 by decide] using
          subst_pow_lc4h (Nat.cast_pos.mpr hqu_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
            (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 96) (pow_pos hK96_pos 96)
            (by decide) (by decide) (by norm_num : 62980 + 97 * 0 = 670 * 94) hqu_670 hq4_pad
      have hq3_lt : (q₃ : ℝ) < M3_all :=
        lt_of_lt_of_le (elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hqu_p.pos)
          hC96_191_pos hC96_191_pos (by decide) (by decide) (by decide)
          (by norm_num : 209588079 + 18527 * 46463 = 16996 * 62980) hq3_qu hqu_62980) hM3_u4
      have hq4_lt : (q₄ : ℝ) < M4_all :=
        lt_of_le_of_lt (real_le_pow_lc4h (k := 94) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
          (lt_of_lt_of_le (lt_trans hq4_94_all (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK96_pos 96))) hM4_96)
      exact hclose_q4 hq4_lt
    -- Sub-branch 2b: `12 ≤ e₀` (`16996 * 166192 - 18527 * 139389 = 242139229`).
    by_cases he0_12 : 12 ≤ P.m.factorization q₀
    · have hq3_q0 := hq3_elim_qi q₀ q_u hq₀_p hqu_lt3 hrad_3p.2 hrad_4p.2
      have hq0_1768 : (q₀ : ℝ) ^ 1768 < K (1 / 96) ^ 288 * (q₃ : ℝ) ^ 582 * (q₄ : ℝ) ^ 291 := by
        have hraw := elim_g_abc96_lc4h K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
        have hR0_lt : radical P.index / q₀ < q₃ ^ 2 * q₄ := by
          have hdvd : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun t ↦ t) (by rw [hpf_pair]; simp)
          refine Nat.lt_of_mul_lt_mul_left (a := q₀) ?_
          rw [Nat.mul_div_cancel' hdvd, hrad_4p.1]
          calc q₄ * q₀ * q_u * q₃ = q₀ * (q_u * q₃ * q₄) := by ring
            _ < q₀ * (q₃ * q₃ * q₄) := Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hqu_lt3 hq₃_p.pos) hq₄_p.pos) hq₀_p.pos
            _ = q₀ * (q₃ ^ 2 * q₄) := by ring
        have hR0_r : ((radical P.index / q₀ : ℕ) : ℝ) < (q₃ : ℝ) ^ 2 * (q₄ : ℝ) := by exact_mod_cast hR0_lt
        calc (q₀ : ℝ) ^ 1768 ≤ (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
          _ < K (1 / 96) ^ 288 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 291 := hraw
          _ < K (1 / 96) ^ 288 * ((q₃ : ℝ) ^ 2 * (q₄ : ℝ)) ^ 291 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR0_r (Nat.cast_nonneg _) (by decide))
                (pow_pos hK96_pos 288)
          _ = K (1 / 96) ^ 288 * (q₃ : ℝ) ^ 582 * (q₄ : ℝ) ^ 291 := by ring
      have hq0_166192 : (q₀ : ℝ) ^ 166192 < C96_e0 * (q₃ : ℝ) ^ 139389 := by
        have hq4_pad : (q₄ : ℝ) ^ 94 < K (1 / 96) ^ 96 * (q₀ : ℝ) ^ 0 * (q₃ : ℝ) ^ 291 := by
          simpa only [pow_zero, mul_one] using hq4_94_all
        rw [hC96_e0_eq]
        simpa only [show 582 * 94 + 291 * 291 = 139389 by decide] using
          subst_pow_lc4h (Nat.cast_pos.mpr hq₀_p.pos) (Nat.cast_pos.mpr hq₃_p.pos)
            (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK96_pos 288) (pow_pos hK96_pos 96)
            (by decide) (by decide) (by norm_num : 166192 + 291 * 0 = 1768 * 94) hq0_1768 hq4_pad
      have hq3_lt : (q₃ : ℝ) < M3_all :=
        lt_of_lt_of_le (elim_two_pow_lc4h (Nat.one_le_cast.mpr hq₃_p.one_le) (Nat.cast_pos.mpr hq₀_p.pos)
          hC96_191_pos hC96_e0_pos (by decide) (by decide) (by decide)
          (by norm_num : 242139229 + 18527 * 139389 = 16996 * 166192) hq3_q0 hq0_166192) hM3_e12
      have hq4_lt : (q₄ : ℝ) < M4_all :=
        lt_of_le_of_lt (real_le_pow_lc4h (k := 94) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
          (lt_of_lt_of_le (lt_trans hq4_94_all (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK96_pos 96))) hM4_96)
      exact hclose_q4 hq4_lt
    -- Sub-branch 2c: `e₄ = 1, e₃ = 3, e_u ≤ 3, e₀ ≤ 11` ⇒ `∑ e_i ≤ 18` ⇒ Nielsen `n < nielBound 38`.
    have hsum_le18 : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 18 := by
      have h1 : q₀ ∉ ({q_u, q₃, q₄} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨hqu_ne0.symm, hq0_lt3.ne, hq0_lt4.ne⟩
      have h2 : q_u ∉ ({q₃, q₄} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨hqu_lt3.ne, (lt_trans hqu_lt3 h34).ne⟩
      have h3 : q₃ ∉ ({q₄} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact h34.ne
      rw [hpf_pair, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      omega
    have hn38 := niel_bound_of_sum_le_lc4h hodd hperf P hα1 hq₀_m hp_dvd hsum_le18
    rw [show 2 * 18 + 2 = 38 by decide] at hn38
    exact lt_of_lt_of_le hn38 (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 ↦
    ⟨fun he3 ↦ hcore n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 (Or.inr he3),
     fun hBn ↦ ?_⟩⟩
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp
  have he4_pos := (prime_mem_m_of_mem_index_lc4h P hq₄_d).2
  have hnot_e4 : ¬ (2 ≤ P.m.factorization q₄) := fun h ↦
    not_lt_of_ge hBn (hcore n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 (Or.inl h))
  have hnot_e3 : ¬ (3 ≤ P.m.factorization q₃) := fun h ↦
    not_lt_of_ge hBn (hcore n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 (Or.inr h))
  exact ⟨by omega, by omega⟩

/-! ### Block 4 — All-4-Ordering M-Matrix Master (`5` Exact Closures via `lp_dual4_sym_bound`) -/

private theorem m_matrix_abc_only_lc4h
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B_abc : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ((8 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 2 ≤ P.m.factorization q) ∨
       (5 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 3 ≤ P.m.factorization q)) →
      n < B_abc := by
  let C0 : ℝ := K (1 / 96) ^ 288
  let C1 : ℝ := K (1 / 96) ^ 96
  let R_real : ℝ := max (C0 ^ 3 * C1 ^ (3 * 10)) (C0 ^ 3 * C1 ^ (3 * 4))
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R_real
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨B_rad, fun n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd hcase ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  have hS_card : (P.index.primeFactors.erase q₀).card = 3 := by
    rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hω4
  obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := Finset.card_eq_three.mp hS_card
  have ha_S : a ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have hb_S : b ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have hc_S : c ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have ha_d := Finset.mem_of_mem_erase ha_S; have hb_d := Finset.mem_of_mem_erase hb_S; have hc_d := Finset.mem_of_mem_erase hc_S
  have ha_ne := Finset.ne_of_mem_erase ha_S; have hb_ne := Finset.ne_of_mem_erase hb_S; have hc_ne := Finset.ne_of_mem_erase hc_S
  have ha_p := Nat.prime_of_mem_primeFactors ha_d
  have hb_p := Nat.prime_of_mem_primeFactors hb_d
  have hc_p := Nat.prime_of_mem_primeFactors hc_d
  have hpf : P.index.primeFactors = {q₀, a, b, c} := by
    rw [← Finset.insert_erase hq₀_d, hS_eq]
  have hrad0 := rad_div_eq_mul3_of_pf4_lc4h P ha_ne.symm hb_ne.symm hc_ne.symm hab hac hbc hpf
  have hrad_a : radical P.index / a = q₀ * b * c :=
    (rad_div_eq_mul3_of_pf4_lc4h P ha_ne hab hac hb_ne.symm hc_ne.symm hbc
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_b : radical P.index / b = q₀ * a * c :=
    (rad_div_eq_mul3_of_pf4_lc4h P hb_ne hab.symm hbc ha_ne.symm hc_ne.symm hac
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_c : radical P.index / c = q₀ * a * b :=
    (rad_div_eq_mul3_of_pf4_lc4h P hc_ne hac.symm hbc.symm ha_ne.symm hb_ne.symm hab
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_eq_r : (radical P.index : ℝ) = (q₀ : ℝ) * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [hrad0.1]; push_cast; ring
  have habc_a := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd ha_d ha_ne
  have habc_b := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hb_d hb_ne
  have habc_c := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hc_d hc_ne
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_a] at habc_a
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_b] at habc_b
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_c] at habc_c
  have hrad_lt_R : (radical P.index : ℝ) < R_real := by
    rcases hcase with ⟨he0, hall⟩ | ⟨he0, hall⟩
    · have h0_raw := elim_g_abc96_lc4h K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
      rw [hrad0.2] at h0_raw
      have h0 : (q₀ : ℝ) ^ 1016 ≤ C0 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 291 := by
        have h1 : (q₀ : ℝ) ^ 1016 < C0 * ((a * b * c : ℕ) : ℝ) ^ 291 :=
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)) h0_raw
        simpa only [C0, Nat.cast_mul] using h1.le
      have h1 : (a : ℝ) ^ 286 < C1 * ((q₀ : ℝ) * (b : ℝ) * (c : ℝ)) ^ 97 := by
        have := hall a ha_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)) habc_a
      have h2 : (b : ℝ) ^ 286 < C1 * ((q₀ : ℝ) * (a : ℝ) * (c : ℝ)) ^ 97 := by
        have := hall b hb_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)) habc_b
      have h3 : (c : ℝ) ^ 286 < C1 * ((q₀ : ℝ) * (a : ℝ) * (b : ℝ)) ^ 97 := by
        have := hall c hc_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le) (by omega)) habc_c
      rw [hrad_eq_r]
      exact lt_of_lt_of_le (lp_dual4_sym_bound (Nat.one_le_cast.mpr hq₀_p.one_le)
        (Nat.one_le_cast.mpr ha_p.one_le) (Nat.one_le_cast.mpr hb_p.one_le) (Nat.one_le_cast.mpr hc_p.one_le)
        (by decide) (by decide) (by decide) (by norm_num : 138 + 3 * 10 * 97 = 3 * 1016)
        (by norm_num : 47 + 3 * 291 + 2 * 10 * 97 = 10 * 286) h0 h1 h2 h3) (le_max_left _ _)
    · have h0_raw := elim_g_abc96_lc4h K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
      rw [hrad0.2] at h0_raw
      have h0 : (q₀ : ℝ) ^ 452 ≤ C0 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 291 := by
        have h1 : (q₀ : ℝ) ^ 452 < C0 * ((a * b * c : ℕ) : ℝ) ^ 291 :=
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)) h0_raw
        simpa only [C0, Nat.cast_mul] using h1.le
      have h1 : (a : ℝ) ^ 478 < C1 * ((q₀ : ℝ) * (b : ℝ) * (c : ℝ)) ^ 97 := by
        have := hall a ha_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)) habc_a
      have h2 : (b : ℝ) ^ 478 < C1 * ((q₀ : ℝ) * (a : ℝ) * (c : ℝ)) ^ 97 := by
        have := hall b hb_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)) habc_b
      have h3 : (c : ℝ) ^ 478 < C1 * ((q₀ : ℝ) * (a : ℝ) * (b : ℝ)) ^ 97 := by
        have := hall c hc_S
        simpa only [C1, Nat.cast_mul] using
          lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le) (by omega)) habc_c
      rw [hrad_eq_r]
      exact lt_of_lt_of_le (lp_dual4_sym_bound (Nat.one_le_cast.mpr hq₀_p.one_le)
        (Nat.one_le_cast.mpr ha_p.one_le) (Nat.one_le_cast.mpr hb_p.one_le) (Nat.one_le_cast.mpr hc_p.one_le)
        (by decide) (by decide) (by decide) (by norm_num : 192 + 3 * 4 * 97 = 3 * 452)
        (by norm_num : 263 + 3 * 291 + 2 * 4 * 97 = 4 * 478) h0 h1 h2 h3) (le_max_right _ _)
  exact hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_trans hrad_lt_R hR_nat)))

/-- **Theorem 6 (All-4-Ordering M-Matrix Master — 5 Exact Zero-`Poly` Closures)**:
Combines `EffectiveABC` ALONE closures (`(8 ≤ e₀, 2 ≤ e_i)` and `(5 ≤ e₀, 3 ≤ e_i)`) and
`EffectiveABC + TruncatedVojtaSigmaSurfaceStmt` closures (`(6 ≤ e₀, 2 ≤ e_i)` at `N = 96`,
`(3 ≤ e₀, 3 ≤ e_i)` at `N = 48`, and `(e₀ = 2, 4 ≤ e_i)` at `N = 96`) across ALL 4 orderings
of `q₀` and ALL unbounded `g ≥ 1`. -/
theorem lock_c_omega_four_m_matrix_all_orderings_zero_poly_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    (∃ B_abc : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ((8 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 2 ≤ P.m.factorization q) ∨
       (5 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 3 ≤ P.m.factorization q)) →
      n < B_abc) ∧
    (∃ B_hv : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 4 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ((6 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 2 ≤ P.m.factorization q) ∨
       (3 ≤ P.m.factorization q₀ ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 3 ≤ P.m.factorization q) ∨
       (P.m.factorization q₀ = 2 ∧ ∀ q ∈ P.index.primeFactors.erase q₀, 4 ≤ P.m.factorization q)) →
      n < B_hv) := by
  obtain ⟨B_abc, hB_abc⟩ := m_matrix_abc_only_lc4h K hABC
  refine ⟨⟨B_abc, hB_abc⟩, ?_⟩
  obtain ⟨C6, hC6, hHV6⟩ := hv_elim_g_general_k hTV 6 (by decide) (by norm_num : (0 : ℝ) < 1 / 96)
  obtain ⟨C7, hC7, hHV7⟩ := hv_elim_g_general_k hTV 7 (by decide) (by norm_num : (0 : ℝ) < 1 / 96)
  obtain ⟨C3, hC3, hHV3⟩ := hv_elim_g_general_k hTV 3 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  obtain ⟨C4, hC4, hHV4⟩ := hv_elim_g_general_k hTV 4 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  obtain ⟨C2, hC2, hHV2⟩ := hv_elim_g_general_k hTV 2 (by decide) (by norm_num : (0 : ℝ) < 1 / 96)
  let C67 : ℝ := max C6 C7
  let C34 : ℝ := max C3 C4
  have hC67_pos : 0 < C67 := lt_of_lt_of_le hC6 (le_max_left _ _)
  have hC34_pos : 0 < C34 := lt_of_lt_of_le hC3 (le_max_left _ _)
  let R62 : ℝ := ((12 * C67 ^ 2) ^ 48) ^ 5 * (K (1 / 96) ^ 96) ^ (3 * 8)
  let R33 : ℝ := ((12 * C34 ^ 2) ^ 24) ^ 5 * (K (1 / 48) ^ 48) ^ (3 * 3)
  let R24 : ℝ := ((12 * C2 ^ 2) ^ 48) ^ 16 * (K (1 / 96) ^ 96) ^ (3 * 5)
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R62 (max R33 R24))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_abc B_rad, fun n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd hcase ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4h hodd hperf P hα1 hq₀_m hp_dvd
  have hS_card : (P.index.primeFactors.erase q₀).card = 3 := by
    rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hω4
  obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := Finset.card_eq_three.mp hS_card
  have ha_S : a ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have hb_S : b ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have hc_S : c ∈ P.index.primeFactors.erase q₀ := by rw [hS_eq]; simp
  have ha_d := Finset.mem_of_mem_erase ha_S; have hb_d := Finset.mem_of_mem_erase hb_S; have hc_d := Finset.mem_of_mem_erase hc_S
  have ha_ne := Finset.ne_of_mem_erase ha_S; have hb_ne := Finset.ne_of_mem_erase hb_S; have hc_ne := Finset.ne_of_mem_erase hc_S
  have ha_p := Nat.prime_of_mem_primeFactors ha_d
  have hb_p := Nat.prime_of_mem_primeFactors hb_d
  have hc_p := Nat.prime_of_mem_primeFactors hc_d
  have hpf : P.index.primeFactors = {q₀, a, b, c} := by
    rw [← Finset.insert_erase hq₀_d, hS_eq]
  have hrad0 := rad_div_eq_mul3_of_pf4_lc4h P ha_ne.symm hb_ne.symm hc_ne.symm hab hac hbc hpf
  have hrad_a : radical P.index / a = q₀ * b * c :=
    (rad_div_eq_mul3_of_pf4_lc4h P ha_ne hab hac hb_ne.symm hc_ne.symm hbc
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_b : radical P.index / b = q₀ * a * c :=
    (rad_div_eq_mul3_of_pf4_lc4h P hb_ne hab.symm hbc ha_ne.symm hc_ne.symm hac
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_c : radical P.index / c = q₀ * a * b :=
    (rad_div_eq_mul3_of_pf4_lc4h P hc_ne hac.symm hbc.symm ha_ne.symm hb_ne.symm hab
      (by rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
  have hrad_eq_r : (radical P.index : ℝ) = (q₀ : ℝ) * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [hrad0.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) < max R62 (max R33 R24) → n < max B_abc B_rad := fun hlt ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_trans hlt hR_nat)))) (le_max_right _ _)
  rcases hcase with ⟨he0_6, hall2⟩ | ⟨he0_3, hall3⟩ | ⟨he0_2, hall4⟩
  · -- Case `(6 ≤ e₀, 2 ≤ e_i)`: `8 ≤ e₀` by `B_abc`; `e₀ ∈ {6, 7}` via `HV(1/96)` + `abc(1/96)` weights `(5, 8, 8, 8)`.
    by_cases he0_8 : 8 ≤ P.m.factorization q₀
    · exact lt_of_lt_of_le (hB_abc n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd (Or.inl ⟨he0_8, hall2⟩))
        (le_max_left _ _)
    have hq0_479 : (q₀ : ℝ) ^ 479 ≤ (12 * C67 ^ 2) ^ 48 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 144 := by
      have hhv : (q₀ : ℝ) ^ ((479 : ℝ) / 48) ≤ (12 * C67 ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3 := by
        rcases (by omega : P.m.factorization q₀ = 6 ∨ P.m.factorization q₀ = 7) with h6 | h7
        · have h1 := hHV6 n hodd hperf P q₀ hα1 (by omega) hq₀_m h6 (h6 ▸ hp_dvd)
          rw [hrad0.2, show ((2 * (6 : ℕ) : ℝ) - 2 - 2 * (1 / 96 : ℝ)) = 479 / 48 by push_cast; ring] at h1
          have hC_le : C6 ≤ C67 := le_max_left _ _
          exact le_trans h1 (by gcongr)
        · have h1 := hHV7 n hodd hperf P q₀ hα1 (by omega) hq₀_m h7 (h7 ▸ hp_dvd)
          rw [hrad0.2] at h1
          have hC_le : C7 ≤ C67 := le_max_right _ _
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₀_p.one_le)
            (by push_cast; norm_num)) (le_trans h1 (by gcongr))
      have h48 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) hhv 48
      have hL : ((q₀ : ℝ) ^ ((479 : ℝ) / 48)) ^ 48 = (q₀ : ℝ) ^ 479 := by
        rw [← Real.rpow_natCast _ 48, ← Real.rpow_mul (Nat.cast_nonneg q₀)]; norm_num
      rw [hL] at h48
      calc (q₀ : ℝ) ^ 479 ≤ ((12 * C67 ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3) ^ 48 := h48
        _ = (12 * C67 ^ 2) ^ 48 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 144 := by push_cast; ring
    have habc_a := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd ha_d ha_ne
    have habc_b := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hb_d hb_ne
    have habc_c := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hc_d hc_ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_a] at habc_a
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_b] at habc_b
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_c] at habc_c
    have h1 : (a : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (b : ℝ) * (c : ℝ)) ^ 97 := by
      have := hall2 a ha_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)) habc_a
    have h2 : (b : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (a : ℝ) * (c : ℝ)) ^ 97 := by
      have := hall2 b hb_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)) habc_b
    have h3 : (c : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (a : ℝ) * (b : ℝ)) ^ 97 := by
      have := hall2 c hc_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le) (by omega)) habc_c
    refine hclose_rad ?_
    rw [hrad_eq_r]
    exact lt_of_lt_of_le (lp_dual4_sym_bound
      (Nat.one_le_cast.mpr hq₀_p.one_le) (Nat.one_le_cast.mpr ha_p.one_le)
      (Nat.one_le_cast.mpr hb_p.one_le) (Nat.one_le_cast.mpr hc_p.one_le)
      (by decide) (by decide) (by decide) (by norm_num : 67 + 3 * 8 * 97 = 5 * 479)
      (by norm_num : 16 + 5 * 144 + 2 * 8 * 97 = 8 * 286) hq0_479 h1 h2 h3) (le_max_left _ _)
  · -- Case `(3 ≤ e₀, 3 ≤ e_i)`: `5 ≤ e₀` by `B_abc`; `e₀ ∈ {3, 4}` via `HV(1/48)` + `abc(1/48)` weights `(5, 3, 3, 3)`.
    by_cases he0_5 : 5 ≤ P.m.factorization q₀
    · exact lt_of_lt_of_le (hB_abc n hodd hperf P q₀ hα1 hω4 hq₀_m hp_dvd (Or.inr ⟨he0_5, hall3⟩))
        (le_max_left _ _)
    have hq0_95 : (q₀ : ℝ) ^ 95 ≤ (12 * C34 ^ 2) ^ 24 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 72 := by
      have hhv : (q₀ : ℝ) ^ ((95 : ℝ) / 24) ≤ (12 * C34 ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3 := by
        rcases (by omega : P.m.factorization q₀ = 3 ∨ P.m.factorization q₀ = 4) with h3 | h4
        · have h1 := hHV3 n hodd hperf P q₀ hα1 (by omega) hq₀_m h3 (h3 ▸ hp_dvd)
          rw [hrad0.2, show ((2 * (3 : ℕ) : ℝ) - 2 - 2 * (1 / 48 : ℝ)) = 95 / 24 by push_cast; ring] at h1
          have hC_le : C3 ≤ C34 := le_max_left _ _
          exact le_trans h1 (by gcongr)
        · have h1 := hHV4 n hodd hperf P q₀ hα1 (by omega) hq₀_m h4 (h4 ▸ hp_dvd)
          rw [hrad0.2] at h1
          have hC_le : C4 ≤ C34 := le_max_right _ _
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₀_p.one_le)
            (by push_cast; norm_num)) (le_trans h1 (by gcongr))
      have h24 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) hhv 24
      have hL : ((q₀ : ℝ) ^ ((95 : ℝ) / 24)) ^ 24 = (q₀ : ℝ) ^ 95 := by
        rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (Nat.cast_nonneg q₀)]; norm_num
      rw [hL] at h24
      calc (q₀ : ℝ) ^ 95 ≤ ((12 * C34 ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3) ^ 24 := h24
        _ = (12 * C34 ^ 2) ^ 24 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 72 := by push_cast; ring
    have habc_a := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd ha_d ha_ne
    have habc_b := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hb_d hb_ne
    have habc_c := abc_nongen_erase_rad_lc4h K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hc_d hc_ne
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad_a] at habc_a
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad_b] at habc_b
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad_c] at habc_c
    have h1 : (a : ℝ) ^ 238 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (b : ℝ) * (c : ℝ)) ^ 49 := by
      have := hall3 a ha_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)) habc_a
    have h2 : (b : ℝ) ^ 238 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (a : ℝ) * (c : ℝ)) ^ 49 := by
      have := hall3 b hb_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)) habc_b
    have h3 : (c : ℝ) ^ 238 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (a : ℝ) * (b : ℝ)) ^ 49 := by
      have := hall3 c hc_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le) (by omega)) habc_c
    refine hclose_rad ?_
    rw [hrad_eq_r]
    exact lt_of_lt_of_le (lp_dual4_sym_bound
      (Nat.one_le_cast.mpr hq₀_p.one_le) (Nat.one_le_cast.mpr ha_p.one_le)
      (Nat.one_le_cast.mpr hb_p.one_le) (Nat.one_le_cast.mpr hc_p.one_le)
      (by decide) (by decide) (by decide) (by norm_num : 34 + 3 * 3 * 49 = 5 * 95)
      (by norm_num : 60 + 5 * 72 + 2 * 3 * 49 = 3 * 238) hq0_95 h1 h2 h3)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · -- Case `(e₀ = 2, 4 ≤ e_i)`: `HV(1/96)` + `abc(1/96)` weights `(16, 5, 5, 5)`.
    have hq0_95 : (q₀ : ℝ) ^ 95 ≤ (12 * C2 ^ 2) ^ 48 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 144 := by
      have h1 := hHV2 n hodd hperf P q₀ hα1 (by omega) hq₀_m he0_2 (he0_2 ▸ hp_dvd)
      rw [hrad0.2, show ((2 * (2 : ℕ) : ℝ) - 2 - 2 * (1 / 96 : ℝ)) = 95 / 48 by push_cast; ring] at h1
      have h48 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) h1 48
      have hL : ((q₀ : ℝ) ^ ((95 : ℝ) / 48)) ^ 48 = (q₀ : ℝ) ^ 95 := by
        rw [← Real.rpow_natCast _ 48, ← Real.rpow_mul (Nat.cast_nonneg q₀)]; norm_num
      rw [hL] at h48
      calc (q₀ : ℝ) ^ 95 ≤ ((12 * C2 ^ 2) * ((a * b * c : ℕ) : ℝ) ^ 3) ^ 48 := h48
        _ = (12 * C2 ^ 2) ^ 48 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 144 := by push_cast; ring
    have habc_a := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd ha_d ha_ne
    have habc_b := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hb_d hb_ne
    have habc_c := abc_nongen_erase_rad_lc4h K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hc_d hc_ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_a] at habc_a
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_b] at habc_b
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad_c] at habc_c
    have h1 : (a : ℝ) ^ 670 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (b : ℝ) * (c : ℝ)) ^ 97 := by
      have := hall4 a ha_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)) habc_a
    have h2 : (b : ℝ) ^ 670 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (a : ℝ) * (c : ℝ)) ^ 97 := by
      have := hall4 b hb_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)) habc_b
    have h3 : (c : ℝ) ^ 670 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (a : ℝ) * (b : ℝ)) ^ 97 := by
      have := hall4 c hc_S
      simpa only [Nat.cast_mul] using lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le) (by omega)) habc_c
    refine hclose_rad ?_
    rw [hrad_eq_r]
    exact lt_of_lt_of_le (lp_dual4_sym_bound
      (Nat.one_le_cast.mpr hq₀_p.one_le) (Nat.one_le_cast.mpr ha_p.one_le)
      (Nat.one_le_cast.mpr hb_p.one_le) (Nat.one_le_cast.mpr hc_p.one_le)
      (by decide) (by decide) (by decide) (by norm_num : 65 + 3 * 5 * 97 = 16 * 95)
      (by norm_num : 76 + 16 * 144 + 2 * 5 * 97 = 5 * 670) hq0_95 h1 h2 h3)
      (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Block 5 — Anti-Spoof & Exact Pure-`ℕ` Margin Certificate -/

/-- **Theorem 7 (Anti-Spoof & Exact Margin Certificate for `ω(d) = 4` Zero-`Poly` Breach)**:
Certifies Descartes' spoof (`22021 = 19^2 * 61`), Voight's negative spoof (`-127`), Hirzebruch
self-intersections (`8, 12`), and EVERY integer elimination margin across Theorems 2–6 (including
both verified prober fixes: `209588079` and `N = 96` for `(6 ≤ e₀, 2 ≤ e_i)`). -/
theorem descartes_and_voight_omega4_hirzebruch_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
    hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 ∧
    (47 * 238 - 72 * 147 = 602 ∧ 71 * 334 - 72 * 294 = 2546 ∧
      71 * 430 * 238 - 72 * 147 * 668 = 196028) ∧
    (118 - 75 = 43 ∧ 44 * 238 - 49 * 147 = 3269 ∧ 92 * 1016 - 97 * 873 = 8791) ∧
    (236 * 46 - 49 * 147 = 3653 ∧ 478 * 94 - 97 * 97 - 97 * 191 = 16996 ∧
      16996 * 62980 - 18527 * 46463 = 209588079 ∧
      16996 * 166192 - 18527 * 139389 = 242139229) ∧
    ((3 * 1016 - 3 * 10 * 97 = 138 ∧ 10 * 286 - 3 * 291 - 2 * 10 * 97 = 47) ∧
     (3 * 452 - 3 * 4 * 97 = 192 ∧ 4 * 478 - 3 * 291 - 2 * 4 * 97 = 263) ∧
     (5 * 479 - 3 * 8 * 97 = 67 ∧ 8 * 286 - 5 * 144 - 2 * 8 * 97 = 16) ∧
     (5 * 95 - 3 * 3 * 49 = 34 ∧ 3 * 238 - 5 * 72 - 2 * 3 * 49 = 60) ∧
     (16 * 95 - 3 * 5 * 97 = 65 ∧ 5 * 670 - 16 * 144 - 2 * 5 * 97 = 76)) := by
  have h := descartes_and_voight_hirzebruch_filter
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Strategy.Proofs
