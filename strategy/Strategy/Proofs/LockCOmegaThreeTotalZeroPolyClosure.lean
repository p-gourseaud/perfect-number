module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.LockCOmegaThreeZeroPolyHirzebruch
import Assumptions.Proofs.Nielsen
import Strategy.Proofs.DrisNarrowBandTight
import Strategy.Proofs.IndexABC
import Strategy.Proofs.IndexBounds
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaTwoComplete
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C (`P.α = 1`, `ω(d) ≤ 3`) — 100.00% Zero-`Poly`, Zero-`JRB` Total Closure

Closes the final micro-pocket remaining from `LockCOmegaThreeZeroPolyHirzebruch` and achieves
100% zero-`Poly`, zero-`JRB` closure of ALL odd perfect numbers with `P.α = 1 ∧ omega P.index ≤ 3`
under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` alone:

1. `micro_pocket_q0_lt_q1_pow_two_c`: pure-`ℕ` congruence bound `q₀ ∣ r²+r+1 ∧ q₀ ∣ r q₁ᶜ+1 → 1 ≤ c ∧ q₀ < q₁^(2c)`.
2. `micro_pocket_branch1_not_r_dvd_s_closed`: closes Branch 1 (`¬ (r ∣ P.s)`, `q₀ ∣ P.s`) via
   24th-power Hirzebruch–Vojta elimination (`q₀^35 < (8 C²)^24 q₁^72 r^24`), Nielsen (`e₁ ≤ 14`),
   and dual weights `(13, 1, 8)` (`15 ≤ e₁`).
3. `sigma_prime_pow_eq_prime_pow_ge2_abc48`: *abc*(1/48) bound on `σ 1 (w^(2e)) = q₁^β` (`2 ≤ β`)
   using `M48 := max 1 (K (1 / 48))`.
4. `goormaghtigh_even_ge2_abc12`: *abc*(1/12) bound on `σ 1 (x^(2a)) = σ 1 (y^(2b)) = q₁`
   (`2 ≤ a < b`) yielding `y < x ∧ q₁^35 < (4 K(1/12))^144`.
5. `micro_pocket_branch2_r_dvd_s_closed`: closes Branch 2 (`r ∣ P.s`) via `EffectiveABC` alone
   + Nielsen (`omega n ≤ 8 + max 2 Q₀`).
6. `lock_c_omega_three_total_zero_poly_of_hirzebruch_vojta`: 100% closure of `P.α = 1 ∧ omega P.index = 3`.
7. `lock_c_omega_le_three_total_zero_poly_of_hirzebruch_vojta`: 100% closure of `P.α = 1 ∧ omega P.index ≤ 3`
   and simultaneous upgrade of `ResLockCOmegaGe3G1` and `ResLockCOmegaGe3GGt1` to `4 ≤ omega P.index`.
8. `descartes_and_voight_omega3_total_closure_filter`: anti-spoof & pure-`ℕ` margin certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Radical, Factorization & *abc* Helpers (`_lc3t`) -/

private theorem m_pos_lc3t {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc3t {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_lc3t (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc3t {a M : ℕ} (hM : 0 < M)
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

private theorem squarefree_le_of_prime_dvd_lc3t {s M : ℕ} (hs_pos : 0 < s) (hsq : Squarefree s)
    (hM : 0 < M) (h : ∀ r, r.Prime → r ∣ s → r ∣ M) : s ≤ M := by
  have hrad_eq : s = radical s := by
    refine Nat.dvd_antisymm ?_ (by unfold radical; exact Nat.prod_primeFactors_dvd s)
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_pos.ne']
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
    have hle : s.factorization r ≤ 1 := by
      by_contra h2
      exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (hsq r (by
        rw [← sq]; exact (Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hs_pos.ne' |>.mpr (by omega)))
    simpa only [pow_one] using pow_dvd_pow r hle
  rw [hrad_eq]
  exact radical_le_of_prime_dvd_lc3t hM h

private theorem odd_of_dvd_odd_lc3t {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_mem_m_of_mem_index_lc3t {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc3t P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc3t P).ne').mp hqm⟩

private theorem prime_ge3_of_mem_m_lc3t {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hqo : Odd q := odd_of_dvd_odd_lc3t hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_n)
  have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega

private theorem sigma_prime_pow_pos_lc3t {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc3t {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_lt_two_mul_lc3t {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq a
  have hq2 := hq.two_le
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (
    calc (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ a) := by ring)

private theorem sigma_even_strictMono_base_lc3t {x y e : ℕ} (he : 1 ≤ e)
    (hx : x.Prime) (hy : y.Prime) (hlt : x < y) :
    σ 1 (x ^ (2 * e)) < σ 1 (y ^ (2 * e)) := by
  rw [sigma_one_prime_pow hx, sigma_one_prime_pow hy]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  exact ⟨2 * e, Finset.mem_range.mpr (by omega), Nat.pow_lt_pow_left hlt (by omega)⟩

private theorem real_le_pow_lc3t {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private theorem abc_nat_pow_lc3t (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc3t (a * b * c)) hrad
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

private theorem abc_sigma_prime_pow_rad_lc3t
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos := sigma_prime_pow_pos_lc3t hq (2 * e)
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lc3t (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc3t K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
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

private theorem prime_pow_factorization_eq_lc3t {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsupp : ∀ r, r.Prime → r ∣ m → r ∣ p * q) :
    m = p ^ m.factorization p * q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne' fun r ↦ ?_
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne', add_apply,
    hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hrp : p = r
  · subst hrp; simp only [↓reduceIte, hne, add_zero]
  · by_cases hrq : q = r
    · subst hrq; simp only [Ne.symm hne, ↓reduceIte, zero_add]
    · simp only [Ne.symm hrp, Ne.symm hrq, ↓reduceIte, add_zero]
      by_contra hne0
      have hr_mem : r ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
      have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
      rcases hr_prime.dvd_mul.mp (hsupp r hr_prime (Nat.dvd_of_mem_primeFactors hr_mem)) with h1 | h2
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp h1).symm
      · exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp h2).symm

private theorem factorization_finset_prod_lc3t {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ S, 0 < f i) :
    (∏ i ∈ S, f i).factorization p = ∑ i ∈ S, (f i).factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.factorization_mul hfa.ne' hfs.ne', add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem sigma_prime_pow_dvd_index_of_ne_lc3t
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q hq_m hne

private theorem omega_three_sorted_primes_lc3t {n : ℕ} (P : OddPerfectParams n)
    (hω3 : omega P.index = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} := by
  unfold omega at hω3
  obtain ⟨a, b, c, hab, hac, hbc, hpf⟩ := Finset.card_eq_three.mp hω3
  have hsort : ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      ∃ u v w : ℕ, u < v ∧ v < w ∧ ({x, y, z} : Finset ℕ) = {u, v, w} := by
    intro x y z hxy hxz hyz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact ⟨x, y, z, h1, h3, rfl⟩
    · exact ⟨x, z, y, h2, h3, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨z, x, y, h2, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨y, x, z, h1, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨y, z, x, h3, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨z, y, x, h3, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  obtain ⟨q₁, q₂, q₃, h12, h23, heq⟩ := hsort a b c hab hac hbc
  exact ⟨q₁, q₂, q₃, h12, h23, hpf.trans heq⟩

private def nielBound_lc3t (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_lc3t {a b : ℕ} (h : a ≤ b) :
    nielBound_lc3t a ≤ nielBound_lc3t b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-! ### Block 1 — Pure-`ℕ` Micro-Pocket Congruence Bound (`Lemma 1`) -/

/-- **Lemma 1 (Pure-`ℕ` Micro-Pocket Congruence Bound)**:
If `q₀` is prime, `3 ≤ q₁`, `1 ≤ r`, `q₀ ∣ r² + r + 1`, and `q₀ ∣ r * q₁ ^ c + 1`, then
`1 ≤ c` and `q₀ < q₁ ^ (2 * c)`. -/
theorem micro_pocket_q0_lt_q1_pow_two_c
    {q₀ q₁ r c : ℕ} (hq₀ : q₀.Prime) (hq₁ : 3 ≤ q₁) (hr : 1 ≤ r)
    (h1 : q₀ ∣ r ^ 2 + r + 1) (h2 : q₀ ∣ r * q₁ ^ c + 1) :
    1 ≤ c ∧ q₀ < q₁ ^ (2 * c) := by
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hcz : c = 0 := by omega
    rw [hcz, pow_zero, mul_one] at h2
    have hsplit : r ^ 2 + r + 1 = r * (r + 1) + 1 := by ring
    rw [hsplit] at h1
    exact hq₀.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2 r)).mp h1)
  set Q : ℕ := q₁ ^ c
  have hQ3 : 3 ≤ Q := by
    calc 3 ≤ q₁ := hq₁
      _ = q₁ ^ 1 := (pow_one q₁).symm
      _ ≤ q₁ ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hQ2_eq : q₁ ^ (2 * c) = Q ^ 2 := by
    dsimp only [Q]; rw [show 2 * c = c * 2 by ring, pow_mul]
  have hrQ_pos : 1 ≤ r * Q + Q :=
    le_trans (le_trans (by decide : 1 ≤ 1 * 3) (Nat.mul_le_mul hr hQ3)) (Nat.le_add_right _ _)
  have hQ_le_sq : Q ≤ Q ^ 2 := by nlinarith
  have hid : Q ^ 2 * (r ^ 2 + r + 1) =
      (r * Q + 1) * (r * Q + Q - 1) + (Q ^ 2 - Q + 1) := by
    zify [hrQ_pos, hQ_le_sq]
    ring
  have hdvd_lhs : q₀ ∣ Q ^ 2 * (r ^ 2 + r + 1) := dvd_mul_of_dvd_right h1 (Q ^ 2)
  have hdvd_term : q₀ ∣ (r * Q + 1) * (r * Q + Q - 1) := dvd_mul_of_dvd_left h2 _
  have hdvd_rem : q₀ ∣ Q ^ 2 - Q + 1 :=
    (Nat.dvd_add_right hdvd_term).mp (hid ▸ hdvd_lhs)
  have hrem_pos : 0 < Q ^ 2 - Q + 1 := by omega
  have hq0_le : q₀ ≤ Q ^ 2 - Q + 1 := Nat.le_of_dvd hrem_pos hdvd_rem
  have hrem_lt : Q ^ 2 - Q + 1 < Q ^ 2 := by omega
  rw [hQ2_eq]
  exact ⟨hc1, lt_of_le_of_lt hq0_le hrem_lt⟩

/-! ### Block 2 — Micro-Pocket Branch 1 (`¬ (r ∣ P.s)`, `q₀ ∣ P.s`) Closure -/

private theorem branch1_dual_weights_lc3t {q₀ q₁ r C24 K48 : ℝ}
    (hq₀1 : 1 ≤ q₀) (hq₁1 : 1 ≤ q₁) (hr1 : 1 ≤ r)
    (hq0_35 : q₀ ^ 35 < C24 * q₁ ^ 72 * r ^ 24)
    (hq1_1390 : q₁ ^ 1390 < K48 ^ 48 * (q₀ * r) ^ 49)
    (hr_46 : r ^ 46 < K48 ^ 48 * (q₀ * q₁) ^ 49) :
    q₀ < C24 ^ 13 * K48 ^ (48 * 9) ∧
    q₁ < C24 ^ 13 * K48 ^ (48 * 9) ∧
    r < C24 ^ 13 * K48 ^ (48 * 9) := by
  have hp0 := pow_lt_pow_left₀ hq0_35 (by positivity) (by decide : 13 ≠ 0)
  have hpr := pow_lt_pow_left₀ hr_46 (by positivity) (by decide : 8 ≠ 0)
  have hcomb : (q₀ ^ 14 * q₁ ^ 62 * r ^ 7) * (q₀ ^ 441 * q₁ ^ 1328 * r ^ 361) <
      (C24 ^ 13 * K48 ^ (48 * 9)) * (q₀ ^ 441 * q₁ ^ 1328 * r ^ 361) := by
    calc (q₀ ^ 14 * q₁ ^ 62 * r ^ 7) * (q₀ ^ 441 * q₁ ^ 1328 * r ^ 361)
        = (q₀ ^ 35) ^ 13 * q₁ ^ 1390 * (r ^ 46) ^ 8 := by ring
      _ < (C24 * q₁ ^ 72 * r ^ 24) ^ 13 * (K48 ^ 48 * (q₀ * r) ^ 49) *
          (K48 ^ 48 * (q₀ * q₁) ^ 49) ^ 8 :=
          mul_lt_mul'' (mul_lt_mul'' hp0 hq1_1390 (by positivity) (by positivity))
            hpr (by positivity) (by positivity)
      _ = (C24 ^ 13 * K48 ^ (48 * 9)) * (q₀ ^ 441 * q₁ ^ 1328 * r ^ 361) := by ring
  have hprod : q₀ ^ 14 * q₁ ^ 62 * r ^ 7 < C24 ^ 13 * K48 ^ (48 * 9) :=
    lt_of_mul_lt_mul_right hcomb (by positivity)
  have h0_le : q₀ ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by
    have h1 := real_le_pow_lc3t hq₀1 (k := 14) (by decide)
    have h2 : (1 : ℝ) ≤ q₁ ^ 62 := one_le_pow₀ hq₁1
    have h3 : (1 : ℝ) ≤ r ^ 7 := one_le_pow₀ hr1
    calc q₀ = q₀ * 1 * 1 := by ring
      _ ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by gcongr
  have h1_le : q₁ ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by
    have h1 : (1 : ℝ) ≤ q₀ ^ 14 := one_le_pow₀ hq₀1
    have h2 := real_le_pow_lc3t hq₁1 (k := 62) (by decide)
    have h3 : (1 : ℝ) ≤ r ^ 7 := one_le_pow₀ hr1
    calc q₁ = 1 * q₁ * 1 := by ring
      _ ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by gcongr
  have hr_le : r ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by
    have h1 : (1 : ℝ) ≤ q₀ ^ 14 := one_le_pow₀ hq₀1
    have h2 : (1 : ℝ) ≤ q₁ ^ 62 := one_le_pow₀ hq₁1
    have h3 := real_le_pow_lc3t hr1 (k := 7) (by decide)
    calc r = 1 * 1 * r := by ring
      _ ≤ q₀ ^ 14 * q₁ ^ 62 * r ^ 7 := by gcongr
  exact ⟨lt_of_le_of_lt h0_le hprod, lt_of_le_of_lt h1_le hprod, lt_of_le_of_lt hr_le hprod⟩

/-- **Theorem 2 (Micro-Pocket Branch 1 Closure — `¬ (r ∣ P.s)`, `q₀ ∣ P.s`)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt`, every surviving
`ω(d) = 3` micro-pocket with `¬ (r ∣ P.s)` and `q₀ ∣ P.s` is effectively bounded (`n < B`). -/
theorem micro_pocket_branch1_not_r_dvd_s_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₀ r : ℕ),
      P.α = 1 → q₁ < q₀ → q₁ < r → q₀ ≠ r →
      P.index.primeFactors = {q₁, q₀, r} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 2 → P.m.factorization r = 1 →
      (eulerGeneratorCofactor P q₀).factorization r = 1 →
      q₀ ∣ r ^ 2 + r + 1 → ¬ (r ∣ P.s) → q₀ ∣ P.s →
      n < B := by
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  obtain ⟨C, hC_pos, hHV⟩ :=
    hirzebruch_vojta_opn_master_ineq hTV 2 (by decide) (by norm_num : (0 : ℝ) < 1 / 48)
  let C24 : ℝ := (8 * C ^ 2) ^ 24
  let M_b1 : ℝ := C24 ^ 13 * K (1 / 48) ^ (48 * 9)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_b1
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  refine ⟨max B_rad (nielBound_lc3t 36),
    fun n hodd hperf P q₁ q₀ r hα1 h10 h1r h0r hpf hq₀_m hp_dvd he0_2 her_1 hvrg_1 hq0_phi hr_ns hq0_s ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hr_d : r ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_d
  have hq₁_m := (prime_mem_m_of_mem_index_lc3t P hq₁_d).1
  have hr_m := (prime_mem_m_of_mem_index_lc3t P hr_d).1
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_m_lc3t hodd P hq₁_m
  -- Subcase 1: `e₁ ≤ 14` ⇒ `bigOmega P.index ≤ 34` ⇒ Nielsen `n < nielBound_lc3t 36`.
  by_cases he1_le14 : P.m.factorization q₁ ≤ 14
  · obtain ⟨_, hΩ_le, hn_lt⟩ :=
      alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
    have hsum_pf : ∑ q ∈ P.index.primeFactors, P.m.factorization q =
        P.m.factorization q₁ + P.m.factorization q₀ + P.m.factorization r := by
      rw [hpf,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h0r),
        Finset.sum_singleton, add_assoc]
    have hΩ_bd : bigOmega P.index + 2 ≤ 36 := by omega
    have hn36 : n < nielBound_lc3t 36 :=
      lt_of_lt_of_le hn_lt (nielBound_mono_lc3t hΩ_bd)
    exact lt_of_lt_of_le hn36 (le_max_right _ _)
  -- Subcase 2: `15 ≤ e₁`.
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 1 ≤ g := hstruct.1
  have hcop_gq0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_supp : ∀ s, s.Prime → s ∣ g → s ∣ r * q₁ := fun s hs hsg ↦ by
    have hsd : s ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hs, dvd_trans hsg hg_dvd_d, (index_pos_lc3t P).ne'⟩
    rw [hpf] at hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
    rcases hsd with rfl | rfl | rfl
    · exact dvd_mul_left s r
    · exact absurd (by rw [← hcop_gq0.gcd_eq_one]; exact Nat.dvd_gcd hsg dvd_rfl) hs.not_dvd_one
    · exact dvd_mul_right s q₁
  have hg_eq : g = r * q₁ ^ g.factorization q₁ := by
    have h1 := prime_pow_factorization_eq_lc3t hg_pos hr_p hq₁_p h1r.ne' hg_supp
    rwa [hvrg_1, pow_one] at h1
  set c : ℕ := g.factorization q₁
  have hrad_g : radical g ≤ q₁ * r :=
    radical_le_of_prime_dvd_lc3t (Nat.mul_pos hq₁_p.pos hr_p.pos) fun s hs hsg ↦ by
      rw [mul_comm]; exact hg_supp s hs hsg
  have hs_le : P.s ≤ q₀ * q₁ :=
    squarefree_le_of_prime_dvd_lc3t P.hs_pos P.hs_squarefree (Nat.mul_pos hq₀_p.pos hq₁_p.pos)
      fun s hs hss ↦ by
        have hsd : s ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hs, dvd_trans hss ⟨P.u ^ 2, rfl⟩, (index_pos_lc3t P).ne'⟩
        rw [hpf] at hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
        rcases hsd with rfl | rfl | rfl
        · exact dvd_mul_left s q₀
        · exact dvd_mul_right s q₁
        · exact absurd hss hr_ns
  have hg_def : σ 1 (q₀ ^ (2 * 2)) / P.p = g := by
    dsimp only [g]; unfold eulerGeneratorCofactor; rw [he0_2]
  have hq0_dvd_g1 : q₀ ∣ r * q₁ ^ c + 1 := by
    have hcong := (q0_dvd_g_add_one_and_two_mul_le_three_mul_g P hα1 hq₀_p hq0_s (he0_2 ▸ hp_dvd)).2.1
    rw [hg_def, hg_eq] at hcong; exact hcong
  have ⟨_, hq0_lt_q12c⟩ := micro_pocket_q0_lt_q1_pow_two_c hq₀_p hq₁_ge3 hr_p.one_le hq0_phi hq0_dvd_g1
  have hq0_12_lt : (q₀ : ℝ) ^ 12 < ((q₁ ^ c : ℕ) : ℝ) ^ 24 := by
    have hnat : q₀ ^ 12 < (q₁ ^ c) ^ 24 := by
      have h1 := Nat.pow_lt_pow_left hq0_lt_q12c (by decide : 12 ≠ 0)
      calc q₀ ^ 12 < (q₁ ^ (2 * c)) ^ 12 := h1
        _ = (q₁ ^ c) ^ 24 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hc : ((q₀ ^ 12 : ℕ) : ℝ) < (((q₁ ^ c) ^ 24 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow] using hc
  -- Raise Hirzebruch–Vojta (`e₀ = 2, ε = 1/48`) to 24th power and cancel `q₀^24 * r^24`.
  have hmaster := (hHV n P q₀ hα1 hq₀_m he0_2 (he0_2 ▸ hp_dvd)).2.2
  rw [hg_def, show ((2 * (2 : ℕ) : ℝ) - 2 - 2 * (1 / 48 : ℝ)) = 47 / 24 by push_cast; ring] at hmaster
  have hq0_35 : (q₀ : ℝ) ^ 35 < C24 * (q₁ : ℝ) ^ 72 * (r : ℝ) ^ 24 := by
    have hrad_r : (radical g : ℝ) ≤ (q₁ : ℝ) * (r : ℝ) := by exact_mod_cast hrad_g
    have hs_r : (P.s : ℝ) ≤ (q₀ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hs_le
    have hg_r : (g : ℝ) = (r : ℝ) * ((q₁ ^ c : ℕ) : ℝ) := by rw [hg_eq, Nat.cast_mul]
    have hstep1 : (q₀ : ℝ) ^ ((47 : ℝ) / 24) * ((r : ℝ) * ((q₁ ^ c : ℕ) : ℝ)) ≤
        (8 * C ^ 2) * (q₀ : ℝ) * (q₁ : ℝ) ^ 3 * (r : ℝ) ^ 2 := by
      calc (q₀ : ℝ) ^ ((47 : ℝ) / 24) * ((r : ℝ) * ((q₁ ^ c : ℕ) : ℝ))
          = (q₀ : ℝ) ^ ((47 : ℝ) / 24) * (g : ℝ) := by rw [hg_r]
        _ ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmaster
        _ ≤ (8 * C ^ 2) * ((q₁ : ℝ) * (r : ℝ)) ^ 2 * ((q₀ : ℝ) * (q₁ : ℝ)) := by gcongr
        _ = (8 * C ^ 2) * (q₀ : ℝ) * (q₁ : ℝ) ^ 3 * (r : ℝ) ^ 2 := by ring
    have h24 := pow_le_pow_left₀ (by positivity) hstep1 24
    have hL24 : ((q₀ : ℝ) ^ ((47 : ℝ) / 24) * ((r : ℝ) * ((q₁ ^ c : ℕ) : ℝ))) ^ 24 =
        (q₀ : ℝ) ^ 47 * (r : ℝ) ^ 24 * ((q₁ ^ c : ℕ) : ℝ) ^ 24 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
      norm_num; ring
    rw [hL24] at h24
    have hcomb : (q₀ : ℝ) ^ 35 * ((q₀ : ℝ) ^ 24 * (r : ℝ) ^ 24) <
        (C24 * (q₁ : ℝ) ^ 72 * (r : ℝ) ^ 24) * ((q₀ : ℝ) ^ 24 * (r : ℝ) ^ 24) := by
      calc (q₀ : ℝ) ^ 35 * ((q₀ : ℝ) ^ 24 * (r : ℝ) ^ 24)
          = (q₀ : ℝ) ^ 47 * (r : ℝ) ^ 24 * (q₀ : ℝ) ^ 12 := by ring
        _ < (q₀ : ℝ) ^ 47 * (r : ℝ) ^ 24 * ((q₁ ^ c : ℕ) : ℝ) ^ 24 :=
            mul_lt_mul_of_pos_left hq0_12_lt
              (mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 47) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 24))
        _ ≤ ((8 * C ^ 2) * (q₀ : ℝ) * (q₁ : ℝ) ^ 3 * (r : ℝ) ^ 2) ^ 24 := h24
        _ = (C24 * (q₁ : ℝ) ^ 72 * (r : ℝ) ^ 24) * ((q₀ : ℝ) ^ 24 * (r : ℝ) ^ 24) := by
            dsimp only [C24]; ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- *abc*(1/48) on `q₁` (`15 ≤ e₁`) and `r` (`e_r = 1`).
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_lc3t hodd hperf P hα1 hq₀_m hp_dvd hq₁_m h10.ne
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_lc3t hodd hperf P hα1 hq₀_m hp_dvd hr_m h0r.symm
  have hq1_1390 : (q₁ : ℝ) ^ 1390 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (r : ℝ)) ^ 49 := by
    have h := abc_sigma_prime_pow_rad_lc3t K hABC 48 (by decide) q₁ (P.m.factorization q₁) (q₀ * r)
      hq₁_p (by omega) (Nat.mul_pos hq₀_p.pos hr_p.pos) fun s hs hsσ ↦ by
        have hcop := coprime_prime_sigma_one_prime_pow hq₁_p (2 * P.m.factorization q₁)
        have hs_ne : s ≠ q₁ := fun h ↦ by
          subst h; exact hs.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hsσ)
        have hsd : s ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hs, dvd_trans hsσ hσ1_dvd, (index_pos_lc3t P).ne'⟩
        rw [hpf] at hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
        rcases hsd with rfl | rfl | rfl
        · exact absurd rfl hs_ne
        · exact dvd_mul_right s r
        · exact dvd_mul_left s q₀
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
    calc (q₁ : ℝ) ^ 1390 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 48 - 2) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
      _ < K (1 / 48) ^ 48 * ((q₀ * r : ℕ) : ℝ) ^ 49 := h
      _ = K (1 / 48) ^ 48 * ((q₀ : ℝ) * (r : ℝ)) ^ 49 := by rw [Nat.cast_mul]
  have hr_46 : (r : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₁ : ℝ)) ^ 49 := by
    have h := abc_sigma_prime_pow_rad_lc3t K hABC 48 (by decide) r (P.m.factorization r) (q₀ * q₁)
      hr_p (by omega) (Nat.mul_pos hq₀_p.pos hq₁_p.pos) fun s hs hsσ ↦ by
        have hcop := coprime_prime_sigma_one_prime_pow hr_p (2 * P.m.factorization r)
        have hs_ne : s ≠ r := fun h ↦ by
          subst h; exact hs.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hsσ)
        have hsd : s ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hs, dvd_trans hsσ hσr_dvd, (index_pos_lc3t P).ne'⟩
        rw [hpf] at hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
        rcases hsd with rfl | rfl | rfl
        · exact dvd_mul_left s q₀
        · exact dvd_mul_right s q₁
        · exact absurd rfl hs_ne
    rw [her_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
    simpa only [Nat.cast_mul] using h
  obtain ⟨hq0_lt, hq1_lt, hr_lt⟩ := branch1_dual_weights_lc3t
    (Nat.one_le_cast.mpr hq₀_p.one_le) (Nat.one_le_cast.mpr hq₁_p.one_le) (Nat.one_le_cast.mpr hr_p.one_le)
    hq0_35 hq1_1390 hr_46
  have hq0_nat : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hq0_lt hQ_bd)
  have hq1_nat : q₁ < Q_bd := Nat.cast_lt.mp (lt_trans hq1_lt hQ_bd)
  have hr_nat : r < Q_bd := Nat.cast_lt.mp (lt_trans hr_lt hQ_bd)
  have hrad_le : radical P.index ≤ Q_bd ^ 3 := by
    have hrad_eq : radical P.index = q₁ * q₀ * r := by
      unfold radical
      rw [hpf,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; exact h0r),
        Finset.prod_singleton, mul_assoc]
    rw [hrad_eq]
    calc q₁ * q₀ * r ≤ Q_bd * Q_bd * Q_bd :=
          Nat.mul_le_mul (Nat.mul_le_mul hq1_nat.le hq0_nat.le) hr_nat.le
      _ = Q_bd ^ 3 := by ring
  exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_max_left _ _)

/-! ### Block 3 — *abc*(1/48) Prime-Power `σ` Bound & *abc*(1/12) Even Goormaghtigh Bound -/

/-- **Lemma 3 (*abc*(1/48) Bound on `σ 1 (w ^ (2 * e)) = q₁ ^ β`, `2 ≤ β`)**:
Using `M48 := max 1 (K (1 / 48))` (without assuming `1 ≤ K (1 / 48)`), every solution in primes
`w ≥ 3` and `q₁` with `1 ≤ e`, `2 ≤ β` satisfies
`w < M48 ^ 144 * 2 ^ 49 + 1` and `q₁ < 2 ^ 71 * M48 ^ 144 + 1`. -/
theorem sigma_prime_pow_eq_prime_pow_ge2_abc48
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {w q₁ e β : ℕ} (hw : w.Prime) (hw3 : 3 ≤ w) (hq₁ : q₁.Prime)
    (he : 1 ≤ e) (hβ : 2 ≤ β) (hσ : σ 1 (w ^ (2 * e)) = q₁ ^ β) :
    let M48 : ℝ := max 1 (K (1 / 48))
    (w : ℝ) < M48 ^ 144 * 2 ^ 49 + 1 ∧ (q₁ : ℝ) < 2 ^ 71 * M48 ^ 144 + 1 := by
  intro M48
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hM1 : (1 : ℝ) ≤ M48 := le_max_left _ _
  have hKM : K (1 / 48) ≤ M48 := le_max_right _ _
  have hM_pos : 0 < M48 := by linarith
  have habc_raw := abc_sigma_prime_pow_rad_lc3t K hABC 48 (by decide) w e q₁ hw he hq₁.pos
    fun r hr hrσ ↦ by rw [hσ] at hrσ; exact hr.dvd_of_dvd_pow hrσ
  rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc_raw
  have habc : (w : ℝ) ^ (96 * e - 50) < M48 ^ 48 * (q₁ : ℝ) ^ 49 := by
    have hexp : (2 * e - 1) * 48 - 2 = 96 * e - 50 := by omega
    rw [hexp] at habc_raw
    exact lt_of_lt_of_le habc_raw
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK48_pos.le hKM 48) (by positivity))
  have hqβ_lt : q₁ ^ β < 2 * w ^ (2 * e) := hσ ▸ sigma_prime_pow_lt_two_mul_lc3t hw (2 * e)
  by_cases he1 : e = 1
  · -- Subcase `e = 1`: `β = 2` is impossible; `3 ≤ β` gives `w^40 < M48^144 * 2^49` and `q₁ < w`.
    have hσ2 : σ 1 (w ^ (2 * 1)) = w ^ 2 + w + 1 := by
      rw [show 2 * 1 = 2 by decide, sigma_one_prime_pow hw]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    have hβ3 : 3 ≤ β := by
      by_contra hlt3
      have hβ2 : β = 2 := by omega
      rw [he1, hσ2, hβ2] at hσ
      have h1 : w < q₁ := by nlinarith
      have h2 : q₁ < w + 1 := by nlinarith
      omega
    have hq3_lt_2w2 : q₁ ^ 3 < 2 * w ^ 2 := by
      calc q₁ ^ 3 ≤ q₁ ^ β := Nat.pow_le_pow_right hq₁.pos hβ3
        _ < 2 * w ^ (2 * e) := hqβ_lt
        _ = 2 * w ^ 2 := by rw [he1, mul_one]
    have hq1_lt_w : q₁ < w := by
      have h1 : q₁ ^ 3 < w ^ 3 := by nlinarith
      by_contra hge
      have : w ^ 3 ≤ q₁ ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    rw [he1, show 96 * 1 - 50 = 46 by decide] at habc
    have hcube := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
    have hq3_r : (q₁ : ℝ) ^ 3 < 2 * (w : ℝ) ^ 2 := by exact_mod_cast hq3_lt_2w2
    have hw_40 : (w : ℝ) ^ 40 < M48 ^ 144 * 2 ^ 49 := by
      have hcomb : (w : ℝ) ^ 40 * (w : ℝ) ^ 98 < (M48 ^ 144 * 2 ^ 49) * (w : ℝ) ^ 98 := by
        calc (w : ℝ) ^ 40 * (w : ℝ) ^ 98 = ((w : ℝ) ^ 46) ^ 3 := by ring
          _ < (M48 ^ 48 * (q₁ : ℝ) ^ 49) ^ 3 := hcube
          _ = M48 ^ 144 * ((q₁ : ℝ) ^ 3) ^ 49 := by ring
          _ < M48 ^ 144 * (2 * (w : ℝ) ^ 2) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_r (by positivity) (by decide))
                (pow_pos hM_pos 144)
          _ = (M48 ^ 144 * 2 ^ 49) * (w : ℝ) ^ 98 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hw_lt : (w : ℝ) < M48 ^ 144 * 2 ^ 49 + 1 := by
      have hle := real_le_pow_lc3t (k := 40) (Nat.one_le_cast.mpr hw.one_le) (by decide); linarith
    have hq1_lt : (q₁ : ℝ) < 2 ^ 71 * M48 ^ 144 + 1 := by
      have hq_w : (q₁ : ℝ) < (w : ℝ) := by exact_mod_cast hq1_lt_w
      have h2le : (2 : ℝ) ^ 49 ≤ 2 ^ 71 := by norm_num
      have hM0 : 0 ≤ M48 ^ 144 := by positivity
      nlinarith
    exact ⟨hw_lt, hq1_lt⟩
  · -- Subcase `2 ≤ e`: `w^(94e - 100) < M48^96 * 2^49`, `44e ≤ 94e - 100`, `q₁^44 < 2^71 * M48^96`.
    have he2 : 2 ≤ e := by omega
    have hq2_lt : q₁ ^ 2 < 2 * w ^ (2 * e) :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos hβ) hqβ_lt
    have hq2_r : (q₁ : ℝ) ^ 2 < 2 * (w : ℝ) ^ (2 * e) := by exact_mod_cast hq2_lt
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hw_net : (w : ℝ) ^ (94 * e - 100) < M48 ^ 96 * 2 ^ 49 := by
      have hcomb : (w : ℝ) ^ (94 * e - 100) * (w : ℝ) ^ (98 * e) <
          (M48 ^ 96 * 2 ^ 49) * (w : ℝ) ^ (98 * e) := by
        have hL : (w : ℝ) ^ (94 * e - 100) * (w : ℝ) ^ (98 * e) = ((w : ℝ) ^ (96 * e - 50)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        have hR : (2 * (w : ℝ) ^ (2 * e)) ^ 49 = 2 ^ 49 * (w : ℝ) ^ (98 * e) := by
          rw [mul_pow, ← pow_mul]; congr 2; ring
        calc (w : ℝ) ^ (94 * e - 100) * (w : ℝ) ^ (98 * e)
            = ((w : ℝ) ^ (96 * e - 50)) ^ 2 := hL
          _ < (M48 ^ 48 * (q₁ : ℝ) ^ 49) ^ 2 := hsq
          _ = M48 ^ 96 * ((q₁ : ℝ) ^ 2) ^ 49 := by ring
          _ < M48 ^ 96 * (2 * (w : ℝ) ^ (2 * e)) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_r (by positivity) (by decide))
                (pow_pos hM_pos 96)
          _ = (M48 ^ 96 * 2 ^ 49) * (w : ℝ) ^ (98 * e) := by rw [hR]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hM96_le : M48 ^ 96 ≤ M48 ^ 144 := pow_le_pow_right₀ hM1 (by decide)
    have hw_lt : (w : ℝ) < M48 ^ 144 * 2 ^ 49 + 1 := by
      have hle := real_le_pow_lc3t (k := 94 * e - 100) (Nat.one_le_cast.mpr hw.one_le) (by omega)
      have : M48 ^ 96 * 2 ^ 49 ≤ M48 ^ 144 * 2 ^ 49 := by gcongr
      linarith
    have hq1_44 : (q₁ : ℝ) ^ 44 < 2 ^ 71 * M48 ^ 144 := by
      have h22 := pow_lt_pow_left₀ hq2_r (by positivity) (by decide : 22 ≠ 0)
      have hw_44e : (w : ℝ) ^ (44 * e) < M48 ^ 96 * 2 ^ 49 :=
        lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hw.one_le) (by omega)) hw_net
      calc (q₁ : ℝ) ^ 44 = ((q₁ : ℝ) ^ 2) ^ 22 := by ring
        _ < (2 * (w : ℝ) ^ (2 * e)) ^ 22 := h22
        _ = 2 ^ 22 * (w : ℝ) ^ (44 * e) := by rw [mul_pow, ← pow_mul]; congr 2; ring
        _ < 2 ^ 22 * (M48 ^ 96 * 2 ^ 49) := mul_lt_mul_of_pos_left hw_44e (by positivity)
        _ = 2 ^ 71 * M48 ^ 96 := by ring
        _ ≤ 2 ^ 71 * M48 ^ 144 := by gcongr
    have hq1_lt : (q₁ : ℝ) < 2 ^ 71 * M48 ^ 144 + 1 := by
      have hle := real_le_pow_lc3t (k := 44) (Nat.one_le_cast.mpr hq₁.one_le) (by decide); linarith
    exact ⟨hw_lt, hq1_lt⟩

/-- **Lemma 4 (*abc*(1/12) Even-Exponent Goormaghtigh Bound)**:
If `x, y ≥ 3` are primes, `2 ≤ a < b`, and `σ 1 (x ^ (2 * a)) = q₁ = σ 1 (y ^ (2 * b))`, then
`y < x` and `(q₁ : ℝ) ^ 35 < (4 * K (1 / 12)) ^ 144`. -/
theorem goormaghtigh_even_ge2_abc12
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {x y q₁ a b : ℕ} (hx : x.Prime) (hy : y.Prime) (hx3 : 3 ≤ x) (hy3 : 3 ≤ y)
    (ha : 2 ≤ a) (hab : a < b)
    (hσx : σ 1 (x ^ (2 * a)) = q₁) (hσy : σ 1 (y ^ (2 * b)) = q₁) :
    y < x ∧ (q₁ : ℝ) ^ 35 < (4 * K (1 / 12)) ^ 144 := by
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  have hy_lt_x : y < x := by
    by_contra hge
    have hxy : x ≤ y := by omega
    have hlt_exp : σ 1 (x ^ (2 * a)) < σ 1 (y ^ (2 * b)) := by
      have h1 : σ 1 (x ^ (2 * a)) ≤ σ 1 (y ^ (2 * a)) := by
        rw [sigma_one_prime_pow hx, sigma_one_prime_pow hy]
        exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hxy i
      have h2 : σ 1 (y ^ (2 * a)) < σ 1 (y ^ (2 * b)) := by
        rw [sigma_one_prime_pow hy, sigma_one_prime_pow hy]
        exact Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
          (Finset.mem_range.mpr (by omega)) (Finset.mem_range.not.mpr (by omega))
          (pow_pos hy.pos (2 * b)) (fun _ _ _ ↦ Nat.zero_le _)
      omega
    omega
  have hx_id : 1 + (x - 1) * q₁ = x ^ (2 * a + 1) :=
    hσx ▸ one_add_pred_mul_sigma_one_prime_pow hx (2 * a)
  have hy_id : 1 + (y - 1) * q₁ = y ^ (2 * b + 1) :=
    hσy ▸ one_add_pred_mul_sigma_one_prime_pow hy (2 * b)
  have heq : (x - y) + (y - 1) * x ^ (2 * a + 1) = (x - 1) * y ^ (2 * b + 1) := by
    zify [show 1 ≤ x by omega, show 1 ≤ y by omega, hy_lt_x.le] at hx_id hy_id ⊢
    linear_combination (x - 1 : ℤ) * hy_id - (y - 1 : ℤ) * hx_id
  set A : ℕ := x - y
  set B : ℕ := (y - 1) * x ^ (2 * a + 1)
  set C : ℕ := (x - 1) * y ^ (2 * b + 1)
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := Nat.mul_pos (by omega) (pow_pos hx.pos _)
  set G : ℕ := Nat.gcd A B
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
  have hG_A : G ∣ A := Nat.gcd_dvd_left A B
  have hG_B : G ∣ B := Nat.gcd_dvd_right A B
  have hG_C : G ∣ C := by rw [← heq]; exact dvd_add hG_A hG_B
  set A' : ℕ := A / G
  set B' : ℕ := B / G
  set C' : ℕ := C / G
  have hA_eq : G * A' = A := Nat.mul_div_cancel' hG_A
  have hB_eq : G * B' = B := Nat.mul_div_cancel' hG_B
  have hC_eq : G * C' = C := Nat.mul_div_cancel' hG_C
  have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA_pos hG_A) hG_pos
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB_pos hG_B) hG_pos
  have hsum' : A' + B' = C' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact heq)
  have hcop' : Nat.Coprime A' B' := Nat.coprime_div_gcd_div_gcd hG_pos
  set R' : ℕ := A' * (y - 1) * x * (x - 1) * y
  have hR'_pos : 0 < R' :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA'_pos (by omega)) hx.pos) (by omega)) hy.pos
  have hrad_le : radical (A' * B' * C') ≤ R' := by
    refine radical_le_of_prime_dvd_lc3t hR'_pos fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with hab' | hc'
    · rcases hr.dvd_mul.mp hab' with ha' | hb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha' _) _) _) _
      · have hrb : r ∣ (y - 1) * x ^ (2 * a + 1) :=
          dvd_trans hb' ⟨G, by dsimp only [B] at hB_eq; rw [mul_comm B' G]; exact hB_eq.symm⟩
        rcases hr.dvd_mul.mp hrb with hym1 | hxpow
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hym1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hxpow) _) _) _
    · have hrc : r ∣ (x - 1) * y ^ (2 * b + 1) :=
        dvd_trans hc' ⟨G, by dsimp only [C] at hC_eq; rw [mul_comm C' G]; exact hC_eq.symm⟩
      rcases hr.dvd_mul.mp hrc with hxm1 | hypow
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxm1 _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hypow) _
  have habc := abc_nat_pow_lc3t K hABC 12 hA'_pos hB'_pos hsum' hcop' hrad_le (by decide)
  rw [show ((12 : ℕ) : ℝ) = 12 by norm_num] at habc
  have hGR'_lt : G * R' < x ^ 3 * y ^ 2 := by
    have heqG : G * R' = A * (x - 1) * x * ((y - 1) * y) := by
      calc G * R' = (G * A') * (x - 1) * x * ((y - 1) * y) := by dsimp only [R']; ring
        _ = A * (x - 1) * x * ((y - 1) * y) := by rw [hA_eq]
    rw [heqG]
    have h1 : A < x := by omega
    have h2 : x - 1 < x := by omega
    have h3 : y - 1 < y := by omega
    have hx_part : A * (x - 1) * x < x ^ 3 := by
      have : A * (x - 1) < x * x := Nat.mul_lt_mul'' h1 h2
      calc A * (x - 1) * x < (x * x) * x := Nat.mul_lt_mul_of_pos_right this hx.pos
        _ = x ^ 3 := by ring
    have hy_part : (y - 1) * y < y ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right h3 hy.pos
    exact Nat.mul_lt_mul'' hx_part hy_part
  have hxyq_lt_4C : x * y * q₁ < 4 * C := by
    have hxm : x < 2 * (x - 1) := by omega
    have hym : y < 2 * (y - 1) := by omega
    have h4xy : x * y < 4 * (x - 1) * (y - 1) := by nlinarith
    have hq1_pos : 0 < q₁ := hσx ▸ sigma_prime_pow_pos_lc3t hx (2 * a)
    have h1 : x * y * q₁ < 4 * (x - 1) * (y - 1) * q₁ := Nat.mul_lt_mul_of_pos_right h4xy hq1_pos
    have h2 : (y - 1) * q₁ < y ^ (2 * b + 1) := by omega
    calc x * y * q₁ < 4 * (x - 1) * ((y - 1) * q₁) := by linarith
      _ < 4 * (x - 1) * y ^ (2 * b + 1) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = 4 * C := by dsimp only [C]; ring
  have hC12 : (C : ℝ) ^ 12 < K (1 / 12) ^ 12 * ((x : ℝ) ^ 3 * (y : ℝ) ^ 2) ^ 13 := by
    have hG12_le13 : (G : ℝ) ^ 12 ≤ (G : ℝ) ^ 13 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by decide)
    have hGR'_r : ((G * R' : ℕ) : ℝ) < (x : ℝ) ^ 3 * (y : ℝ) ^ 2 := by
      have hcast : ((G * R' : ℕ) : ℝ) < ((x ^ 3 * y ^ 2 : ℕ) : ℝ) := by exact_mod_cast hGR'_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    calc (C : ℝ) ^ 12 = (G : ℝ) ^ 12 * (C' : ℝ) ^ 12 := by rw [← hC_eq, Nat.cast_mul, mul_pow]
      _ < (G : ℝ) ^ 12 * (K (1 / 12) ^ 12 * (R' : ℝ) ^ 13) :=
          mul_lt_mul_of_pos_left habc (by positivity)
      _ ≤ (G : ℝ) ^ 13 * (K (1 / 12) ^ 12 * (R' : ℝ) ^ 13) := by gcongr
      _ = K (1 / 12) ^ 12 * ((G * R' : ℕ) : ℝ) ^ 13 := by
          rw [show ((G * R' : ℕ) : ℝ) ^ 13 = (G : ℝ) ^ 13 * (R' : ℝ) ^ 13 by rw [Nat.cast_mul, mul_pow]]
          ring
      _ < K (1 / 12) ^ 12 * ((x : ℝ) ^ 3 * (y : ℝ) ^ 2) ^ 13 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hGR'_r (by positivity) (by decide))
            (pow_pos hK12_pos 12)
  have hq1_12 : (q₁ : ℝ) ^ 12 < (4 * K (1 / 12)) ^ 12 * (x : ℝ) ^ 27 * (y : ℝ) ^ 14 := by
    have hxyq_r : (x : ℝ) * (y : ℝ) * (q₁ : ℝ) < 4 * (C : ℝ) := by exact_mod_cast hxyq_lt_4C
    have h12 := pow_lt_pow_left₀ hxyq_r (by positivity) (by decide : 12 ≠ 0)
    have hcomb : (q₁ : ℝ) ^ 12 * ((x : ℝ) ^ 12 * (y : ℝ) ^ 12) <
        ((4 * K (1 / 12)) ^ 12 * (x : ℝ) ^ 27 * (y : ℝ) ^ 14) * ((x : ℝ) ^ 12 * (y : ℝ) ^ 12) := by
      calc (q₁ : ℝ) ^ 12 * ((x : ℝ) ^ 12 * (y : ℝ) ^ 12)
          = ((x : ℝ) * (y : ℝ) * (q₁ : ℝ)) ^ 12 := by ring
        _ < (4 * (C : ℝ)) ^ 12 := h12
        _ = 4 ^ 12 * (C : ℝ) ^ 12 := by ring
        _ < 4 ^ 12 * (K (1 / 12) ^ 12 * ((x : ℝ) ^ 3 * (y : ℝ) ^ 2) ^ 13) :=
            mul_lt_mul_of_pos_left hC12 (by positivity)
        _ = ((4 * K (1 / 12)) ^ 12 * (x : ℝ) ^ 27 * (y : ℝ) ^ 14) * ((x : ℝ) ^ 12 * (y : ℝ) ^ 12) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hx4_lt : (x : ℝ) ^ 4 < (q₁ : ℝ) := by
    have hnat : x ^ 4 < q₁ := by
      rw [← hσx]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hx.pos (by omega))
        (prime_pow_lt_sigma_lc3t hx (by omega))
    exact_mod_cast hnat
  have hy6_lt : (y : ℝ) ^ 6 < (q₁ : ℝ) := by
    have hnat : y ^ 6 < q₁ := by
      rw [← hσy]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hy.pos (by omega))
        (prime_pow_lt_sigma_lc3t hy (by omega))
    exact_mod_cast hnat
  have hq1_35 : (q₁ : ℝ) ^ 35 < (4 * K (1 / 12)) ^ 144 := by
    have h12 := pow_lt_pow_left₀ hq1_12 (by positivity) (by decide : 12 ≠ 0)
    have hx81 := pow_lt_pow_left₀ hx4_lt (by positivity) (by decide : 81 ≠ 0)
    have hy28 := pow_lt_pow_left₀ hy6_lt (by positivity) (by decide : 28 ≠ 0)
    have hcomb : (q₁ : ℝ) ^ 35 * (q₁ : ℝ) ^ 109 < (4 * K (1 / 12)) ^ 144 * (q₁ : ℝ) ^ 109 := by
      calc (q₁ : ℝ) ^ 35 * (q₁ : ℝ) ^ 109 = ((q₁ : ℝ) ^ 12) ^ 12 := by ring
        _ < ((4 * K (1 / 12)) ^ 12 * (x : ℝ) ^ 27 * (y : ℝ) ^ 14) ^ 12 := h12
        _ = (4 * K (1 / 12)) ^ 144 * (((x : ℝ) ^ 4) ^ 81 * ((y : ℝ) ^ 6) ^ 28) := by ring
        _ < (4 * K (1 / 12)) ^ 144 * ((q₁ : ℝ) ^ 81 * (q₁ : ℝ) ^ 28) :=
            mul_lt_mul_of_pos_left (mul_lt_mul'' hx81 hy28 (by positivity) (by positivity))
              (pow_pos (by positivity) 144)
        _ = (4 * K (1 / 12)) ^ 144 * (q₁ : ℝ) ^ 109 := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  exact ⟨hy_lt_x, hq1_35⟩

/-! ### Block 4 — Micro-Pocket Branch 2 (`r ∣ P.s`) Closure (`EffectiveABC` Alone + Nielsen) -/

private theorem card_W0_le_lc3t
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {W₀ : Finset ℕ} {e_fn : ℕ → ℕ} {q₁ Q₀ : ℕ} (hq₁_p : q₁.Prime)
    (hQ₀ : max (2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1) ((4 * max 1 (K (1 / 12))) ^ 144) < (Q₀ : ℝ))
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
        have hq1_lt : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans hq1_bd (lt_of_le_of_lt (le_max_left _ _) hQ₀))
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
    have hcard1 : (W₀.filter (fun w ↦ e_fn w = 1)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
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
    have hcard2 : (W₀.filter (fun w ↦ 2 ≤ e_fn w)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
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
          real_le_pow_lc3t (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
        have hM12_bd : (4 * K (1 / 12)) ^ 144 ≤ (4 * max 1 (K (1 / 12))) ^ 144 := by gcongr
        have : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hq1_le (lt_of_lt_of_le hbd hM12_bd))
          (lt_of_le_of_lt (le_max_right _ _) hQ₀))
        omega
      · rw [heq] at hσx
        rcases lt_or_gt_of_ne hxy_ne with h1 | h1
        · have := sigma_even_strictMono_base_lc3t (by omega) hxp hyp h1; omega
        · have := sigma_even_strictMono_base_lc3t (by omega) hyp hxp h1; omega
      · have hbd := (goormaghtigh_even_ge2_abc12 K hABC hyp hxp hy3 hx3 hey2 hgt hσy hσx).2
        have hq1_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 35 :=
          real_le_pow_lc3t (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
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
            (prime_pow_lt_sigma_lc3t hw_p (by omega))
        omega
    exact le_trans (le_trans (Finset.card_le_card hsub_range) (by rw [Finset.card_range]))
      (le_max_right 2 Q₀)

/-- **Theorem 5 (Micro-Pocket Branch 2 Closure — `r ∣ P.s`, `EffectiveABC` Alone)**:
Under `EffectiveABCConjectureStmt K` ALONE (ZERO `hTV`, ZERO `Poly`), every surviving
`ω(d) = 3` micro-pocket with `r ∣ P.s` has `omega n ≤ 8 + max 2 Q₀` and hence is bounded
by Nielsen's theorem `n < 2 ^ (4 ^ (8 + max 2 Q₀))`. -/
theorem micro_pocket_branch2_r_dvd_s_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₀ r : ℕ),
      P.α = 1 → q₁ < q₀ → q₁ < r → q₀ ≠ r →
      P.index.primeFactors = {q₁, q₀, r} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 2 → P.m.factorization r = 1 →
      (eulerGeneratorCofactor P q₀).factorization r = 1 →
      r ∣ P.s →
      n < B := by
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt
    (max (2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1) ((4 * max 1 (K (1 / 12))) ^ 144))
  refine ⟨nielBound_lc3t (8 + max 2 Q₀),
    fun n hodd hperf P q₁ q₀ r hα1 h10 h1r h0r hpf hq₀_m hp_dvd he0_2 her_1 hvrg_1 hr_s ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hr_d : r ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_d
  -- Step 1: `r ∣ P.s ∧ v_r(P.m) = 1 ∧ v_r(g) = 1 ⇒ ¬ (r ∣ σ 1 (m₀ ^ 2))`.
  set g : ℕ := eulerGeneratorCofactor P q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  obtain ⟨hg_pos, _, _, _, hd_eq_gσ, _⟩ :=
    alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hσm0_pos : 0 < σ 1 (m₀ ^ 2) := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hd_eq_gσ; exact (index_pos_lc3t P).ne' hd_eq_gσ
  have hm_fac_r : P.m.factorization r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
  have hvs_r : 1 ≤ P.s.factorization r := (hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mp hr_s
  have hvu_r : P.u.factorization r = 0 := by omega
  have hvs_r_eq1 : P.s.factorization r = 1 := by omega
  have hvd_r : P.index.factorization r = 1 := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_pos P.hu_pos 2).ne', add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, hvs_r_eq1, hvu_r]
  have hσm0_fac_r : (σ 1 (m₀ ^ 2)).factorization r = 0 := by
    have hsplit : P.index.factorization r = g.factorization r + (σ 1 (m₀ ^ 2)).factorization r := by
      rw [hd_eq_gσ, Nat.factorization_mul (by omega) hσm0_pos.ne', add_apply]
    omega
  have hr_nσm0 : ¬ (r ∣ σ 1 (m₀ ^ 2)) := fun hd ↦ by
    have := (hr_p.dvd_iff_one_le_factorization hσm0_pos.ne').mp hd; omega
  -- Step 2: Partition `W := P.m.primeFactors \ {q₁, q₀, r}` into `W₁` (`1 ≤ α_w`) and `W₀` (`α_w = 0`).
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hσm0_prod : σ 1 (m₀ ^ 2) = ∏ w ∈ m₀.primeFactors, σ 1 (w ^ (2 * m₀.factorization w)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm₀_pos.ne'), Nat.primeFactors_pow m₀ (by decide)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  let W : Finset ℕ := P.m.primeFactors \ {q₁, q₀, r}
  have hW_sub_m₀ : W ⊆ m₀.primeFactors := fun w hw ↦ by
    rcases Finset.mem_sdiff.mp hw with ⟨hw_m, hw_not⟩
    rw [hm₀_pf]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hw_not (by simp [h]), hw_m⟩
  have hW_spec : ∀ w ∈ W, w.Prime ∧ 3 ≤ w ∧ 1 ≤ P.m.factorization w ∧
      σ 1 (w ^ (2 * P.m.factorization w)) =
        q₀ ^ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ *
        q₁ ^ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₁ := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hw_m, _⟩
    have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m
    have hw_ge3 : 3 ≤ w := prime_ge3_of_mem_m_lc3t hodd P hw_m
    have hew_pos : 1 ≤ P.m.factorization w :=
      (hw_p.dvd_iff_one_le_factorization (m_pos_lc3t P).ne').mp (Nat.dvd_of_mem_primeFactors hw_m)
    have hw_m₀ : w ∈ m₀.primeFactors := hW_sub_m₀ hw
    have hσw_dvd_σm0 : σ 1 (w ^ (2 * P.m.factorization w)) ∣ σ 1 (m₀ ^ 2) := by
      rw [hσm0_prod, ← hm₀_fact w hw_m₀]
      exact Finset.dvd_prod_of_mem _ hw_m₀
    have hσw_dvd_d : σ 1 (w ^ (2 * P.m.factorization w)) ∣ P.index :=
      dvd_trans hσw_dvd_σm0 ⟨g, by rw [hd_eq_gσ, mul_comm]⟩
    have hσw_eq := prime_pow_factorization_eq_lc3t
      (sigma_prime_pow_pos_lc3t hw_p (2 * P.m.factorization w)) hq₀_p hq₁_p h10.ne'
      fun s hs hsσ ↦ by
        have hsd : s ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hs, dvd_trans hsσ hσw_dvd_d, (index_pos_lc3t P).ne'⟩
        rw [hpf] at hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
        rcases hsd with rfl | rfl | rfl
        · exact dvd_mul_left s q₀
        · exact dvd_mul_right s q₁
        · exact absurd (dvd_trans hsσ hσw_dvd_σm0) hr_nσm0
    exact ⟨hw_p, hw_ge3, hew_pos, hσw_eq⟩
  let W₁ : Finset ℕ := W.filter (fun w ↦ 1 ≤ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀)
  let W₀ : Finset ℕ := W.filter (fun w ↦ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ = 0)
  have hW_sub_union : W ⊆ W₁ ∪ W₀ := fun w hw ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h0 : (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ = 0
    · exact Or.inr ⟨hw, h0⟩
    · exact Or.inl ⟨hw, by omega⟩
  -- Step 3: `W₁.card ≤ 4` (from `v_{q₀}(P.m^2) = 4`).
  have hW₁_le4 : W₁.card ≤ 4 := by
    have hW₁_sub_m₀ : W₁ ⊆ m₀.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) hW_sub_m₀
    have hprod_dvd_σm0 : (∏ w ∈ W₁, σ 1 (w ^ (2 * P.m.factorization w))) ∣ σ 1 (m₀ ^ 2) := by
      have hcongr : ∏ w ∈ W₁, σ 1 (w ^ (2 * P.m.factorization w)) =
          ∏ w ∈ W₁, σ 1 (w ^ (2 * m₀.factorization w)) :=
        Finset.prod_congr rfl fun w hw ↦ by rw [hm₀_fact w (hW₁_sub_m₀ hw)]
      rw [hcongr, hσm0_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hW₁_sub_m₀
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    have hprod_dvd_m2 : (∏ w ∈ W₁, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.m ^ 2 :=
      dvd_trans hprod_dvd_σm0 (dvd_trans ⟨g, by rw [hd_eq_gσ, mul_comm]⟩ hd_m2)
    have hprod_pos : ∀ w ∈ W₁, 0 < σ 1 (w ^ (2 * P.m.factorization w)) := fun w hw ↦
      sigma_prime_pow_pos_lc3t (hW_spec w (Finset.mem_filter.mp hw).1).1 _
    have hfac_le := (Nat.factorization_le_iff_dvd (Finset.prod_pos hprod_pos).ne'
      (pow_ne_zero 2 (m_pos_lc3t P).ne')).mpr hprod_dvd_m2 q₀
    rw [factorization_finset_prod_lc3t W₁ _ q₀ hprod_pos,
      Nat.factorization_pow, smul_apply, smul_eq_mul, he0_2] at hfac_le
    calc W₁.card = ∑ _w ∈ W₁, 1 := Finset.card_eq_sum_ones W₁
      _ ≤ ∑ w ∈ W₁, (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ :=
          Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
      _ ≤ 2 * 2 := hfac_le
  -- Step 4: `W₀.card ≤ max 2 Q₀` via clean helper `card_W0_le_lc3t`.
  have hW₀_le : W₀.card ≤ max 2 Q₀ :=
    card_W0_le_lc3t K hABC (e_fn := fun w ↦ P.m.factorization w) hq₁_p hQ₀ fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hw_W, hα0⟩
      obtain ⟨hw_p, hw_ge3, hew_pos, hσw_eq⟩ := hW_spec w hw_W
      rw [hα0, pow_zero, one_mul] at hσw_eq
      set β : ℕ := (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₁
      have hβ1 : 1 ≤ β := by
        by_contra h0
        have hβz : β = 0 := by omega
        change σ 1 (w ^ (2 * P.m.factorization w)) = q₁ ^ β at hσw_eq
        rw [hβz, pow_zero] at hσw_eq
        have hlt := prime_pow_lt_sigma_lc3t hw_p (by omega : 1 ≤ 2 * P.m.factorization w)
        have h1 := Nat.one_le_pow (2 * P.m.factorization w) w hw_p.pos
        omega
      exact ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσw_eq⟩
  -- Step 5: `omega n ≤ 8 + max 2 Q₀` ⇒ Nielsen bound `n < nielBound_lc3t (8 + max 2 Q₀)`.
  have hω_m_le : omega P.m ≤ 7 + max 2 Q₀ := by
    have hm_sub : P.m.primeFactors ⊆ ({q₁, q₀, r} : Finset ℕ) ∪ W := fun w hw ↦ by
      by_cases hmem : w ∈ ({q₁, q₀, r} : Finset ℕ)
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
    have hcard3 : ({q₁, q₀, r} : Finset ℕ).card ≤ 3 := by
      calc ({q₁, q₀, r} : Finset ℕ).card ≤ ({q₀, r} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({r} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hW_le : W.card ≤ 4 + max 2 Q₀ := by
      calc W.card ≤ (W₁ ∪ W₀).card := Finset.card_le_card hW_sub_union
        _ ≤ W₁.card + W₀.card := Finset.card_union_le W₁ W₀
        _ ≤ 4 + max 2 Q₀ := Nat.add_le_add hW₁_le4 hW₀_le
    unfold omega
    calc P.m.primeFactors.card ≤ (({q₁, q₀, r} : Finset ℕ) ∪ W).card := Finset.card_le_card hm_sub
      _ ≤ ({q₁, q₀, r} : Finset ℕ).card + W.card := Finset.card_union_le _ _
      _ ≤ 3 + (4 + max 2 Q₀) := Nat.add_le_add hcard3 hW_le
      _ = 7 + max 2 Q₀ := by ring
  have hω_n_le : omega n ≤ 8 + max 2 Q₀ := by
    have ⟨hpf_n, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
    have hω_eq : omega n = omega P.m + 1 := by
      unfold omega; rw [hpf_n, Finset.card_insert_of_notMem hp_not_m]
    omega
  exact lt_of_lt_of_le (nielsen_upper_bound n hodd hperf) (nielBound_mono_lc3t hω_n_le)

/-! ### Block 5 — Total Zero-`Poly`, Zero-`JRB` Closure of `P.α = 1 ∧ ω(d) ≤ 3` & Anti-Spoof -/

/-- **Theorem 6 (100% Zero-`Poly`, Zero-`JRB` Total Closure of `P.α = 1 ∧ omega P.index = 3`)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` ALONE (ZERO `Poly = 0`,
ZERO `JRB`, ALL `g ≥ 1`, ALL `e₀`, ALL orderings of `q₀`), there exists `B : ℕ` such that every
odd perfect number with `P.α = 1` and `omega P.index = 3` satisfies `n < B`. -/
theorem lock_c_omega_three_total_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index = 3 → n < B := by
  obtain ⟨B_ne2, hB_ne2⟩ := lock_c_omega_three_e0_ne_two_total_zero_poly_of_hirzebruch_vojta K hABC hTV
  obtain ⟨B_min, hB_min⟩ := lock_c_omega_three_qmin_total_zero_poly_of_effective_abc K hABC
  obtain ⟨B_e2, hB_e2⟩ := lock_c_omega3_e0_two_collapse_lc3h K hABC hTV
  obtain ⟨B_b1, hB_b1⟩ := micro_pocket_branch1_not_r_dvd_s_closed K hABC hTV
  obtain ⟨B_b2, hB_b2⟩ := micro_pocket_branch2_r_dvd_s_closed K hABC
  let B : ℕ := max (max B_ne2 B_min) (max B_e2 (max B_b1 B_b2))
  refine ⟨B, fun n hodd hperf P hα1 hω3 ↦ ?_⟩
  obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  by_cases he0_2 : P.m.factorization q₀ = 2
  · by_cases hlt_e2 : n < B_e2
    · exact lt_of_lt_of_le hlt_e2 (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hBe2_le : B_e2 ≤ n := by omega
      obtain ⟨q₁, q₂, q₃, h12, h23, hpf⟩ := omega_three_sorted_primes_lc3t P hω3
      have hq0_d : q₀ ∈ P.index.primeFactors := by
        have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_lc3t P).ne'⟩
      rw [hpf] at hq0_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hq0_d
      rcases hq0_d with rfl | rfl | rfl
      · have hmin : ∀ q ∈ P.index.primeFactors, q₀ ≤ q := fun q hq ↦ by
          rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> omega
        exact lt_of_lt_of_le
          (hB_min n hodd hperf P q₀ hα1 hω3 hq₀_m hp_dvd (by omega) (by omega) hmin)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · obtain ⟨her1, _, hvrg1, hq0_phi, _, hps⟩ :=
          hB_e2 n hodd hperf P q₁ q₀ q₃ hα1 h12 (lt_trans h12 h23) h23.ne hpf hq₀_m hp_dvd he0_2 hBe2_le
        by_cases hr_s : q₃ ∣ P.s
        · exact lt_of_lt_of_le
            (hB_b2 n hodd hperf P q₁ q₀ q₃ hα1 h12 (lt_trans h12 h23) h23.ne hpf hq₀_m hp_dvd he0_2 her1 hvrg1 hr_s)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have hq0_s : q₀ ∣ P.s := hps.resolve_right hr_s
          exact lt_of_lt_of_le
            (hB_b1 n hodd hperf P q₁ q₀ q₃ hα1 h12 (lt_trans h12 h23) h23.ne hpf hq₀_m hp_dvd he0_2 her1 hvrg1
              hq0_phi hr_s hq0_s)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · have hpf' : P.index.primeFactors = {q₁, q₀, q₂} := by
          rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨her1, _, hvrg1, hq0_phi, _, hps⟩ :=
          hB_e2 n hodd hperf P q₁ q₀ q₂ hα1 (lt_trans h12 h23) h12 h23.ne' hpf' hq₀_m hp_dvd he0_2 hBe2_le
        by_cases hr_s : q₂ ∣ P.s
        · exact lt_of_lt_of_le
            (hB_b2 n hodd hperf P q₁ q₀ q₂ hα1 (lt_trans h12 h23) h12 h23.ne' hpf' hq₀_m hp_dvd he0_2 her1 hvrg1 hr_s)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have hq0_s : q₀ ∣ P.s := hps.resolve_right hr_s
          exact lt_of_lt_of_le
            (hB_b1 n hodd hperf P q₁ q₀ q₂ hα1 (lt_trans h12 h23) h12 h23.ne' hpf' hq₀_m hp_dvd he0_2 her1 hvrg1
              hq0_phi hr_s hq0_s)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact lt_of_lt_of_le (hB_ne2 n hodd hperf P q₀ hα1 hω3 hq₀_m hp_dvd he0_2)
      (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **Theorem 7 (100% Zero-`Poly`, Zero-`JRB` Total Closure of `P.α = 1 ∧ omega P.index ≤ 3`
& Upgrade of `ResLockCOmegaGe3G1` / `ResLockCOmegaGe3GGt1` to `4 ≤ omega P.index`)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` ALONE:
1. Every odd perfect number with `P.α = 1` and `omega P.index ≤ 3` satisfies `n < B`;
2. Every survivor of `ResLockCOmegaGe3G1` with `B ≤ n` satisfies `4 ≤ omega P.index`;
3. Every survivor of `ResLockCOmegaGe3GGt1` with `B ≤ n` satisfies `4 ≤ omega P.index`. -/
theorem lock_c_omega_le_three_total_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (R K_d M : ℕ) :
    ∃ B : ℕ,
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index ≤ 3 → n < B) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3G1 R K_d M n P q₀ → B ≤ n → 4 ≤ omega P.index) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3GGt1 R K_d M n P q₀ → B ≤ n → 4 ≤ omega P.index) := by
  obtain ⟨B₁, hB₁⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B₂, hB₂⟩ := (alpha_one_omega_two_complete_finite_of_abc.1 K hABC).1
  obtain ⟨B₃, hB₃⟩ := lock_c_omega_three_total_zero_poly_of_hirzebruch_vojta K hABC hTV
  let B : ℕ := max B₁ (max B₂ B₃)
  have hle3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index ≤ 3 → n < B := by
    intro n hodd hperf P hα1 hωle3
    have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
    have hω_pos : 1 ≤ omega P.index := by
      unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    rcases (by omega : omega P.index = 1 ∨ omega P.index = 2 ∨ omega P.index = 3) with
      hω1 | hω2 | hω3
    · have hm_lt : P.m < P.p :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.1.mpr hω1
      obtain ⟨_, _, _, _, _, _, hn_lt_r, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
      have hn_lt_B1 : n < B₁ := Nat.cast_lt.mp (lt_trans hn_lt_r hB₁)
      exact lt_of_lt_of_le hn_lt_B1 (le_max_left _ _)
    · exact lt_of_lt_of_le (hB₂ n hodd hperf P hα1 hω2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact lt_of_lt_of_le (hB₃ n hodd hperf P hα1 hω3) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨B, hle3, ?_, ?_⟩
  · intro n hodd hperf P q₀ hRes hBn
    by_contra hlt4
    have hlt := hle3 n hodd hperf P hRes.hα1 (by omega)
    omega
  · intro n hodd hperf P q₀ hRes hBn
    by_contra hlt4
    have hlt := hle3 n hodd hperf P hRes.hα1 (by omega)
    omega

/-- **Theorem 8 (Anti-Spoof & Exact Margin Certificate for `ω(d) ≤ 3` Total Closure)**:
Certifies Descartes' spoof (`22021 = 19^2 * 61`), Voight's negative spoof (`-127`), Hirzebruch
self-intersections (`8, 12`), and pure-`ℕ` margin positivity for Branch 1 `(13, 1, 8)`,
Lemma 3 (`σ(w^(2e)) = q₁^β`), and Lemma 4 (Goormaghtigh `144 - 81 - 28 = 35`). -/
theorem descartes_and_voight_omega3_total_closure_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
    hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 ∧
    (13 * 35 - 1 * 49 - 8 * 49 = 14 ∧ 1 * 1390 - 13 * 72 - 8 * 49 = 62 ∧
      8 * 46 - 13 * 24 - 1 * 49 = 7) ∧
    (3 * 46 - 2 * 49 = 40 ∧ 2 * (96 * 2 - 50) - 98 * 2 = 88 ∧ 22 + 49 = 71) ∧
    (12 * 12 - 81 - 28 = 35 ∧ 4 * 81 = 27 * 12 ∧ 6 * 28 = 14 * 12) := by
  have h := descartes_and_voight_lock_c_omega3_hirzebruch_filter
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩ <;> norm_num

end Strategy.Proofs
