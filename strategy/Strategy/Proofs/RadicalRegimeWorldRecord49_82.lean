module

public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeOchemMaster
public import Strategy.Proofs.RadicalRegimeInnerC1Sub73
public import Strategy.Proofs.RadicalRegimeInnerC2ASub73
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Core
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Track 4 — New Unconditional Global World-Record Radical Bound `(radical n) ^ 82 < n ^ 49`

Assembles the complete 9-branch unconditional proof of the new global world record
$$
\operatorname{rad}(n)^{82} < n^{49}
\qquad \left(\frac{49}{82} \approx 0.597561 < \frac{55}{92} \approx 0.597826 < \frac{73}{122} \approx 0.598361 < \frac{3}{5}\right)
$$
for **every odd perfect number** (`Odd n → Nat.Perfect n`), and extends it to **all perfect
numbers** (even and odd) with exact sharp thresholds (`n > 8128` for constant `1`, and universal
constant `2 ^ 86` for all `n ≥ 1`), strictly surpassing both the previous `55/92` world record
(`RadicalRegimeWorldRecord55_92`) and Bradley Arthur Taylor's December 2026 Lean 4 bound
(`rad(n)^122 ≤ 2^100049 · n^73`) in **exponent**, **denominator** (`82 < 92 < 122`), and
**explicit constant**, using zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance` (`IMP-06`), and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## 9-Branch Unconditional Odd-Perfect Synthesis
1. `α ≥ 5` (`1/2`): `radical_m_quotient_and_alpha_ge_five_tight` (`RadicalRegimeTight`)
2. `H1` (`e_q ≥ 2`, `7/12`): `odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two` (`RadicalRegimeCore`)
3. `H2b` (`f_r ≥ 3`, `43/72`): `odd_perfect_branch_H2b_sub_73_122` (`RadicalRegimeSubThreeFifthsOuter`)
4. `H2a` (`f_r = 2`, `49/82`): `odd_perfect_branch_H2a_sub_49_82` (`RadicalRegimeSubThreeFifthsOuter`)
5. `C1 (r ∥ h)` (`43/72`): `odd_perfect_branch_C1_r_dvd_h_sub_73_122` (`RadicalRegimeSubThreeFifthsOuter`)
6. `C1 (r ∤ h)` (`49/82`, zero `10^17`): `odd_perfect_case_C1_ndvd_h_sub_49_82` (`RadicalRegimeInnerC1Sub73`)
7. `C2-A (r₂ ∤ h)` (`49/82`, zero `10^17`): `odd_perfect_case_C2_A_sub_49_82` (`RadicalRegimeInnerC2ASub73`)
8. `C2-B (r₂ ∥ h ∧ r₁ ∥ h)` (`False`): `odd_perfect_case_C2_B_exfalso` (`RadicalRegimeC2BAnnihilation`)
9. `C2-C (r₂ ∥ h ∧ r₁ ∤ h)` (`49/82`, zero `10^17`):
   `odd_perfect_case_C2_C_reduce_to_tight_49_82` (`RadicalRegimeInnerC2CSub73Core`) +
   `odd_perfect_case_C2_C_tight_L1_sub_49_82` & `odd_perfect_case_C2_C_tight_L2_sub_49_82`
   (`RadicalRegimeInnerC2CSub73Tight`)

## Headline Theorems
1. `odd_perfect_radical_pow_eightytwo_lt_pow_fortynine`:
   `Odd n → Nat.Perfect n → (radical n) ^ 82 < n ^ 49`.
2. `perfect_radical_pow_eightytwo_lt_pow_fortynine_of_gt_8128`:
   `Nat.Perfect n → 8128 < n → (radical n) ^ 82 < n ^ 49` (all perfect numbers, sharp threshold).
3. `perfect_radical_pow_eightytwo_lt_two_pow_86_mul_pow_fortynine`:
   `Nat.Perfect n → (radical n) ^ 82 < 2 ^ 86 * n ^ 49` (all perfect numbers, exact minimal power of `2`).
4. `odd_perfect_radical_49_82_beats_55_92_and_taylor`:
   unconditional pointwise domination of both `55/92` (`2 * rad^92 < n^55`), Taylor's `73/122`
   (`45 * rad^122 < n^73` and `2 ^ 5 * rad^122 < n^73`), and `3/5` (`rad^5 < n^3`).
5. `descartesSpoof_fortynine_eightyseconds_filter`:
   exact anti-spoof evaluation on Descartes' spoof `N = 198585576189`.
6. `perfect_radical_49_82_sharpness_witnesses`:
   sharpness certificates at `n = 8128`, `n = 6`, and `n = 496`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Local Dispatch, Exponent-Upgrade & Even-Perfect Helpers -/

private theorem sigma_m_prod_wr49 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_one_prime_sq_wr49 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem prime_dvd_finset_prod_wr49 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem prime_sq_dvd_finset_prod_wr49 {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_wr49 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_wr49 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_wr49 hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hk_pos : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hq_dvd_p1 : q ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hqh 2
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hid : k * (P.p + 1) = q * (q + 1) + (k + 1) := by
      calc k * (P.p + 1) = P.p * k + k := by ring
        _ = (q ^ 2 + q + 1) + k := by rw [← hk]
        _ = q * (q + 1) + (k + 1) := by ring
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp
      (hid ▸ dvd_mul_of_dvd_right hq_dvd_p1 k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k)
      (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have h2q_le_p1 : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh; omega
  have hprod : (2 * q - 1) * (2 * q - 1) ≤ P.p * k :=
    Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : (2 * q - 1) * (2 * q - 1) + 4 * q = 4 * q ^ 2 + 1 := by
    zify [show 1 ≤ 2 * q by omega]; ring
  have hq2_ge : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
  omega

/-- Upgrade `(radical n) ^ 72 < n ^ 43` to `(radical n) ^ 82 < n ^ 49` (`43 * 41 ≤ 49 * 36`). -/
private theorem rad82_of_rad72_wr49 {n : ℕ} (hn_pos : 0 < n)
    (h72 : (radical n) ^ 72 < n ^ 43) : (radical n) ^ 82 < n ^ 49 := by
  have hpow : ((radical n) ^ 82) ^ 36 < (n ^ 49) ^ 36 := by
    calc ((radical n) ^ 82) ^ 36 = ((radical n) ^ 72) ^ 41 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 43) ^ 41 := pow_lt_pow_left₀ h72 (Nat.zero_le _) (by decide)
      _ = n ^ (43 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 36) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 49) ^ 36 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 36 (Nat.zero_le _) hpow

/-- Upgrade `(radical n) ^ 12 < n ^ 7` to `(radical n) ^ 82 < n ^ 49` (`7 * 41 ≤ 49 * 6`). -/
private theorem rad82_of_rad12_wr49 {n : ℕ} (hn_pos : 0 < n)
    (h12 : (radical n) ^ 12 < n ^ 7) : (radical n) ^ 82 < n ^ 49 := by
  have hpow : ((radical n) ^ 82) ^ 6 < (n ^ 49) ^ 6 := by
    calc ((radical n) ^ 82) ^ 6 = ((radical n) ^ 12) ^ 41 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 7) ^ 41 := pow_lt_pow_left₀ h12 (Nat.zero_le _) (by decide)
      _ = n ^ (7 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 6) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 49) ^ 6 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) hpow

/-- Self-contained Euclid–Euler decomposition for even perfect numbers. -/
private theorem even_perfect_decomp_wr49 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧ σ 1 M = M + 1 := by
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
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']
    ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom
    omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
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
    have ht_lt_m : t < m := by
      have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3
      omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm⟩

private theorem sigma_gt_succ_of_proper_dvd_wr49 {M d : ℕ} (hd1 : 1 < d) (hdM : d < M)
    (hdvd : d ∣ M) : M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    ring
  omega

private theorem mersenne_even_perfect_wr49 (k : ℕ) (hM : Nat.Prime (2 ^ (k + 1) - 1)) :
    Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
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
    rw [show M + 1 = 2 ^ (k + 1) by omega, hpow]
    ring
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul
    (Nat.mul_pos (pow_pos (by decide) k) hM_pos)).mpr (by rwa [← sigma_one_apply])

private theorem radical_two_pow_mul_odd_prime_wr49 {k M : ℕ} (hk : 1 ≤ k) (hM : M.Prime)
    (hM_ne2 : M ≠ 2) : radical (2 ^ k * M) = 2 * M := by
  unfold radical
  have hpf : (2 ^ k * M).primeFactors = {2, M} := by
    rw [Nat.primeFactors_mul (pow_ne_zero k (by decide)) hM.ne_zero,
      Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  rw [hpf, Finset.prod_pair hM_ne2.symm]

/-! ### Block 2 — Complete Case `C2-C` & Complete Case `C2` at `(radical n) ^ 82 < n ^ 49` -/

/-- **[Complete Inner Case `C2-C` (`r₂ ∥ h ∧ r₁ ∤ h`) — Unconditional `(radical n) ^ 82 < n ^ 49`]**:
Unifies `odd_perfect_case_C2_C_reduce_to_tight_49_82` (`RadicalRegimeInnerC2CSub73Core`) with
`odd_perfect_case_C2_C_tight_L1_sub_49_82` and `odd_perfect_case_C2_C_tight_L2_sub_49_82`
(`RadicalRegimeInnerC2CSub73Tight`), with zero `10 ^ 17 ≤ n` dependence. -/
theorem odd_perfect_case_C2_C_sub_49_82
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 82 < n ^ 49 := by
  rcases odd_perfect_case_C2_C_reduce_to_tight_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h with
    h82 | hres
  · exact h82
  · obtain ⟨L, hM, hL12, u, hu_mem, hu_e1, hlast_u, hu_cases⟩ := hres.hexit
    rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
    · have hget : ([r₂] : List ℕ).getLast hM.hne = r₂ := rfl
      rw [hget] at hlast_u
      have hu_exit : u = r₁ ∨
          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
            u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
        rcases hu_cases with rfl | ⟨huq, hur1, huL, huh⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hu_mem, hu_e1, huq, hur1, ?_, huh⟩
          intro h; exact huL (by simp [h])
      exact odd_perfect_case_C2_C_tight_L1_sub_49_82 hodd hperf P hα1 hres.hp224
        hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
        hr₂_dvd_h hres.hr₂_sq_nh hr₁_ndvd_h hres.hr₁_dvd_r₂ hlast_u hu_exit
    · have hget : ([r₂, t] : List ℕ).getLast hM.hne = t := rfl
      rw [hget] at hlast_u
      have ht_mem_L : t ∈ ([r₂, t] : List ℕ) := by simp
      obtain ⟨ht_mem, _, hft1, ht_dvd_h, ht_sq_ndvd⟩ := hM.hval t ht_mem_L
      have ht_neq : t ≠ q := fun h ↦ hres.hq_nh (h ▸ ht_dvd_h)
      have ht_ner1 : t ≠ r₁ := fun h ↦ hr₁_ndvd_h (h ▸ ht_dvd_h)
      have ht_ner2 : t ≠ r₂ := by
        have hnd := hM.hnodup
        simp only [List.nodup_cons, List.mem_singleton] at hnd
        exact Ne.symm hnd.1
      have hu_exit : u = r₁ ∨
          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
            u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
        rcases hu_cases with rfl | ⟨huq, hur1, huL, huh⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hu_mem, hu_e1, huq, hur1, ?_, ?_, huh⟩
          · intro h; exact huL (by simp [h])
          · intro h; exact huL (by simp [h])
      exact odd_perfect_case_C2_C_tight_L2_sub_49_82 hodd hperf P hα1 hres.hp224
        hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
        hr₂_dvd_h hres.hr₂_sq_nh hr₁_ndvd_h hres.hr₁_dvd_r₂
        ht_mem hft1 ht_neq ht_ner1 ht_ner2 ht_dvd_h ht_sq_ndvd hr2_t hlast_u hu_exit

/-- **[Complete Inner Case `C2` — Unconditional `(radical n) ^ 82 < n ^ 49`]**:
Unifies `C2-A` (`odd_perfect_case_C2_A_sub_49_82`), `C2-B` (`odd_perfect_case_C2_B_exfalso`),
and `C2-C` (`odd_perfect_case_C2_C_sub_49_82`), with zero `10 ^ 17 ≤ n` dependence. -/
theorem odd_perfect_case_C2_sub_49_82
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    (radical n) ^ 82 < n ^ 49 := by
  by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
  · by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · exact False.elim (odd_perfect_case_C2_B_exfalso hodd hperf P hα1 hq_mem he1 hp_dvd_σq
        hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hd1 hd2 hr₁_h hr₂_h)
    · exact odd_perfect_case_C2_C_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
        hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_h hr₁_h
  · exact odd_perfect_case_C2_A_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_h

/-! ### Block 3 — Main Headline Theorems (`49/82` Odd-Perfect & All-Perfect World Records) -/

/-- **[Main Theorem 1 — New Unconditional Global World Record (`49/82 < 55/92 < 73/122`)]**:
Every odd perfect number `n` unconditionally satisfies `(radical n) ^ 82 < n ^ 49`,
strictly beating both the `55/92` world record and Bradley Arthur Taylor's Dec. 2026
exponent `73/122` with explicit constant `1` and smaller denominator (`82 < 92 < 122`),
using only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem odd_perfect_radical_pow_eightytwo_lt_pow_fortynine
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 82 < n ^ 49 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · -- `P.α = 1`: complete 8-way dispatch (`H1`, `H2b`, `H2a`, `C1(r∥h)`, `C1(r∤h)`, `C2-A/B/C`)
    have hm_pos : 0 < P.m := m_pos_oc P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · -- Branch `H1` (`e_q ≥ 2`): `52488 * rad^12 < n^7` ⇒ `rad^82 < n^49`
      have h12_raw := (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
        n hodd hperf P hα1 hq_mem h2p_lt he2).1
      exact rad82_of_rad12_wr49 hperf.2
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h12_raw)
    · have he1 : P.m.factorization q = 1 := by omega
      have hqh : ¬ (q ∣ P.s * P.v ^ 2) :=
        fun h ↦ q_dvd_h_contra_wr49 hodd P hα1 hq_mem he1 hp_dvd_σq h
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        have hq2_d : q ^ 2 ∣ P.index :=
          ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
        rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
      by_cases hH2b : ∃ r ∈ P.m.primeFactors.erase q,
          3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · -- Branch `H2b` (`f_r ≥ 3`): `rad^72 < n^43` ⇒ `rad^82 < n^49`
        obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b
        have h72 := (odd_perfect_branch_H2b_sub_73_122 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          (Finset.mem_erase.mp hr_er).2 (Finset.mem_erase.mp hr_er).1 hf3 hq_r hq2_dvd_σm).1
        exact rad82_of_rad72_wr49 hperf.2 h72
      · by_cases hH2a : ∃ r ∈ P.m.primeFactors.erase q,
            P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
        · -- Branch `H2a` (`f_r = 2`): directly `rad^82 < n^49`
          obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a
          have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
              q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
            intro t ht_mem ht_neq _ hq_t
            by_contra hgt
            exact hH2b ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
          exact odd_perfect_branch_H2a_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
            hr_mem hr_neq hf2 (by simpa only [hf2] using hq_r) hq2_dvd_σm hno_h2b
        · -- Every `r ≠ q` with `q ∣ σ(r^(2*e_r))` has `e_r = 1`: Case `C1` or Case `C2`
          have hall1_q : ∀ r ∈ P.m.primeFactors.erase q,
              q ∣ σ 1 (r ^ (2 * P.m.factorization r)) → P.m.factorization r = 1 := by
            intro r hr_er hq_r
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hr_ge1 : 1 ≤ P.m.factorization r :=
              ((Nat.prime_of_mem_primeFactors hr_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hr_mem)
            by_contra hne1
            by_cases hf2 : P.m.factorization r = 2
            · exact hH2a ⟨r, hr_er, hf2, hq_r⟩
            · exact hH2b ⟨r, hr_er, by omega, hq_r⟩
          have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q,
              σ 1 (r ^ (2 * P.m.factorization r)) := by
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
              rw [sigma_m_prod_wr49 P, ← Finset.mul_prod_erase _ _ hq_mem]
            exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_wr49 (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · -- Case `C1` (`q^2 ∣ r^2 + r + 1`)
            have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hf1 : P.m.factorization r = 1 :=
              hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
            have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
              rwa [hf1, mul_one, sigma_one_prime_sq_wr49 (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
            by_cases hr_dvd : r ∣ P.s * P.v ^ 2
            · -- `C1 (r ∥ h)`: `rad^72 < n^43` ⇒ `rad^82 < n^49`
              have h72 := ((odd_perfect_branch_C1_r_dvd_h_sub_73_122 hodd hperf P hα1 hq_mem he1
                hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd).2 hn17).1
              exact rad82_of_rad72_wr49 hperf.2 h72
            · -- `C1 (r ∤ h)`: unconditionally `rad^82 < n^49`
              exact odd_perfect_case_C1_ndvd_h_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr_mem hr_neq hf1 hq2_quad hr_dvd
          · -- Case `C2` (`q ∣ r₁^2 + r₁ + 1` and `q ∣ r₂^2 + r₂ + 1`, `r₁ ≠ r₂`)
            have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
            have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rwa [hf₁1, mul_one, sigma_one_prime_sq_wr49 (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rwa [hf₂1, mul_one, sigma_one_prime_sq_wr49 (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact odd_perfect_case_C2_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
            · exact odd_perfect_case_C2_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
  · -- Branch `5 ≤ P.α`: `968877 * rad(n)^2 ≤ n` ⇒ `rad(n)^82 < n^49`
    have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have h2 : (radical n) ^ 2 < n := by nlinarith
    calc (radical n) ^ 82 = ((radical n) ^ 2) ^ 41 := by rw [← pow_mul]
      _ < n ^ 41 := pow_lt_pow_left₀ h2 (Nat.zero_le _) (by decide)
      _ ≤ n ^ 49 := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)

/-- **[Main Theorem 2 — All-Perfect `49/82` Bound Beyond `8128` (Exact Threshold)]**:
Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 82 < n ^ 49`.
Both `n = 496` and `n = 8128` violate this inequality (see
`perfect_radical_49_82_sharpness_witnesses`), so `8128 < n` is sharp. -/
theorem perfect_radical_pow_eightytwo_lt_pow_fortynine_of_gt_8128
    (n : ℕ) (hperf : Nat.Perfect n) (hgt : 8128 < n) :
    (radical n) ^ 82 < n ^ 49 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, _, hM_eq, hn_eq, hσM⟩ := even_perfect_decomp_wr49 n hev hperf
    have hk_ge8 : 8 ≤ k := by
      by_contra hlt8
      by_cases hk6 : k ≤ 6
      · have h2k : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk6
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 8128 := by
          calc n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 6 * (2 ^ 7 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 8128 := by decide
        omega
      · have hk7 : k = 7 := by omega
        have hM255 : M = 255 := by rw [hM_eq, hk7]; decide
        rw [hM255] at hσM
        have hgt_σ := sigma_gt_succ_of_proper_dvd_wr49 (M := 255) (d := 3)
          (by decide) (by decide) ⟨85, by decide⟩
        omega
    have hn_ge : 2 ^ 16 ≤ n := by
      have h2k : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge8
      have h2k1 : 2 ^ 9 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ 16 ≤ 2 ^ 8 * (2 ^ 9 - 1) := by decide
        _ ≤ 2 ^ k * M := Nat.mul_le_mul h2k (by omega)
        _ = n := hn_eq.symm
    have h8_le : 8 ^ 41 ≤ n ^ 8 := by
      calc 8 ^ 41 = 2 ^ 123 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
        _ ≤ 2 ^ 128 := pow_le_pow_right₀ (by decide) (by decide)
        _ = (2 ^ 16) ^ 8 := by rw [← pow_mul]
        _ ≤ n ^ 8 := Nat.pow_le_pow_left hn_ge 8
    have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
    calc (radical n) ^ 82 = ((radical n) ^ 2) ^ 41 := by rw [← pow_mul]
      _ < (8 * n) ^ 41 := pow_lt_pow_left₀ hsq (Nat.zero_le _) (by decide)
      _ = 8 ^ 41 * n ^ 41 := mul_pow 8 n 41
      _ ≤ n ^ 8 * n ^ 41 := Nat.mul_le_mul_right _ h8_le
      _ = n ^ 49 := by rw [← pow_add]
  · exact odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf

/-- **[Main Theorem 3 — Universal All-Perfect `49/82` Bound with Exact Constant `2 ^ 86`]**:
Every perfect number `n` (even or odd, all `n ≥ 1`) satisfies
`(radical n) ^ 82 < 2 ^ 86 * n ^ 49`. The constant `2 ^ 86` is the exact minimal power of `2`
(`2 ^ 85` fails at `n = 6`, see `perfect_radical_49_82_sharpness_witnesses`). -/
theorem perfect_radical_pow_eightytwo_lt_two_pow_86_mul_pow_fortynine
    (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 82 < 2 ^ 86 * n ^ 49 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, hk1, hM_eq, hn_eq, _⟩ := even_perfect_decomp_wr49 n hev hperf
    by_cases hk_eq1 : k = 1
    · have hn6 : n = 6 := by rw [hn_eq, hM_eq, hk_eq1]; decide
      have hrad6 : radical 6 = 6 := by
        have h := radical_two_pow_mul_odd_prime_wr49 (k := 1) (M := 3)
          (by decide) (by norm_num) (by decide)
        simpa only [pow_one] using h
      rw [hn6, hrad6]
      have h3_lt : 3 ^ 33 < 2 ^ 53 := by norm_num
      have hL : 6 ^ 82 = 3 ^ 33 * (2 ^ 33 * 6 ^ 49) := by
        have h : ∀ a b : ℕ, (a * b) ^ 82 = b ^ 33 * (a ^ 33 * (a * b) ^ 49) := fun _ _ ↦ by ring
        exact h 2 3
      have hR : 2 ^ 86 * 6 ^ 49 = 2 ^ 53 * (2 ^ 33 * 6 ^ 49) := by
        have h : ∀ a b : ℕ, a ^ 86 * b ^ 49 = a ^ 53 * (a ^ 33 * b ^ 49) := fun _ _ ↦ by ring
        exact h 2 6
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right h3_lt (by positivity)
    · have hk2 : 2 ≤ k := by omega
      have hn28 : 28 ≤ n := by
        have h2k : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
        have h2k1 : 8 ≤ 2 ^ (k + 1) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 28 = 4 * 7 := by decide
          _ ≤ 2 ^ k * M := Nat.mul_le_mul h2k (by omega)
          _ = n := hn_eq.symm
      have h2_37 : 2 ^ 37 ≤ n ^ 8 := by
        have h14 : 2 ^ 14 ≤ 28 ^ 3 := by decide
        have h9 : 2 ^ 9 ≤ 28 ^ 2 := by decide
        have h28_8 : 2 ^ 37 ≤ 28 ^ 8 := by
          calc 2 ^ 37 = (2 ^ 14) ^ 2 * 2 ^ 9 := by rw [← pow_mul, ← pow_add]
            _ ≤ (28 ^ 3) ^ 2 * 28 ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left h14 2) h9
            _ = 28 ^ 8 := by rw [← pow_mul, ← pow_add]
        exact le_trans h28_8 (Nat.pow_le_pow_left hn28 8)
      have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
      have h8_split : (8 * n) ^ 41 = 2 ^ 86 * (2 ^ 37 * n ^ 41) := by
        have h : ∀ a x : ℕ, (a ^ 3 * x) ^ 41 = a ^ 86 * (a ^ 37 * x ^ 41) := fun _ _ ↦ by ring
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact h 2 n
      calc (radical n) ^ 82 = ((radical n) ^ 2) ^ 41 := by rw [← pow_mul]
        _ < (8 * n) ^ 41 := pow_lt_pow_left₀ hsq (Nat.zero_le _) (by decide)
        _ = 2 ^ 86 * (2 ^ 37 * n ^ 41) := h8_split
        _ ≤ 2 ^ 86 * (n ^ 8 * n ^ 41) :=
            Nat.mul_le_mul_left (2 ^ 86) (Nat.mul_le_mul_right _ h2_37)
        _ = 2 ^ 86 * n ^ 49 := by rw [← pow_add]
  · exact lt_of_lt_of_le (odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf)
      (Nat.le_mul_of_pos_left _ (by positivity))

/-- **[Main Theorem 4 — Unconditional Pointwise Domination of `55/92`, Taylor (`73/122`), and `3/5`]**:
Every odd perfect number `n` unconditionally satisfies:
- `2 * (radical n) ^ 92 < n ^ 55` and `(radical n) ^ 92 < n ^ 55` (strictly beating `55/92`),
- `45 * (radical n) ^ 122 < n ^ 73` and `2 ^ 5 * (radical n) ^ 122 < n ^ 73`
  (strictly beating Taylor's `2 ^ 100049` by `> 2 ^ 100054×` for every `n ≥ 1`, zero crossover!),
- `(radical n) ^ 5 < n ^ 3`. -/
theorem odd_perfect_radical_49_82_beats_55_92_and_taylor
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2 * (radical n) ^ 92 < n ^ 55 ∧
    (radical n) ^ 92 < n ^ 55 ∧
    45 * (radical n) ^ 122 < n ^ 73 ∧
    2 ^ 5 * (radical n) ^ 122 < n ^ 73 ∧
    (radical n) ^ 5 < n ^ 3 := by
  have h82 := odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  have h2_92 : 2 * (radical n) ^ 92 < n ^ 55 := by
    have h2_le_n : 2 ^ 41 ≤ n := le_trans (by norm_num : 2 ^ 41 ≤ 10 ^ 17) hn17
    have hpow : (2 * (radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
      calc (2 * (radical n) ^ 92) ^ 41 = 2 ^ 41 * ((radical n) ^ 82) ^ 46 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ < 2 ^ 41 * (n ^ 49) ^ 46 :=
            Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h82 (Nat.zero_le _) (by decide)) (by positivity)
        _ ≤ n * (n ^ 49) ^ 46 := Nat.mul_le_mul_right _ h2_le_n
        _ = n ^ (1 + 49 * 46) := by rw [← pow_mul, pow_add, pow_one]
        _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow
  have h92 : (radical n) ^ 92 < n ^ 55 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h2_92
  have h45_122 : 45 * (radical n) ^ 122 < n ^ 73 := by
    have h45_le : 45 ^ 41 ≤ n ^ 4 := by
      calc 45 ^ 41 ≤ 10 ^ 68 := by norm_num
        _ = (10 ^ 17) ^ 4 := by rw [← pow_mul]
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn17 4
    have hpow : (45 * (radical n) ^ 122) ^ 41 < (n ^ 73) ^ 41 := by
      calc (45 * (radical n) ^ 122) ^ 41 = 45 ^ 41 * ((radical n) ^ 82) ^ 61 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ < 45 ^ 41 * (n ^ 49) ^ 61 :=
            Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h82 (Nat.zero_le _) (by decide)) (by positivity)
        _ ≤ n ^ 4 * (n ^ 49) ^ 61 := Nat.mul_le_mul_right _ h45_le
        _ = n ^ (4 + 49 * 61) := by rw [← pow_mul, ← pow_add]
        _ = (n ^ 73) ^ 41 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow
  have h32_122 : 2 ^ 5 * (radical n) ^ 122 < n ^ 73 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ^ 5 ≤ 45)) h45_122
  have h35 : (radical n) ^ 5 < n ^ 3 := by
    have hpow : ((radical n) ^ 5) ^ 82 < (n ^ 3) ^ 82 := by
      calc ((radical n) ^ 5) ^ 82 = ((radical n) ^ 82) ^ 5 := by rw [← pow_mul, ← pow_mul]
        _ < (n ^ 49) ^ 5 := pow_lt_pow_left₀ h82 (Nat.zero_le _) (by decide)
        _ = n ^ (49 * 5) := by rw [← pow_mul]
        _ ≤ n ^ (3 * 82) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
        _ = (n ^ 3) ^ 82 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 82 (Nat.zero_le _) hpow
  exact ⟨h2_92, h92, h45_122, h32_122, h35⟩

/-! ### Block 4 — Descartes `49/82` Anti-Spoof Filter & All-Perfect Sharpness Witnesses -/

/-- **[Main Theorem 5 — Descartes `49/82` Anti-Spoof Filter]**:
Evaluates the new `49/82` world record (together with `55/92`, `73/122`, and `3/5`) on
Descartes' odd spoof `N = 198585576189 = 22021 * 3003 ^ 2` (`F = 66129063`, `rad(N) = 3480477`):
- Formal spoof radical `F` violates `rad ^ 82 < N ^ 49` by more than `10 ^ 87`,
  violates `rad ^ 92 < N ^ 55` by more than `10 ^ 98`,
  violates `rad ^ 122 < N ^ 73` by more than `10 ^ 129`, and violates `rad ^ 5 < N ^ 3` by `> 10 ^ 5`;
- True `rad(N)` satisfies `15 * 10 ^ 16 * (radical N) ^ 82 < N ^ 49` (`≈ 1.53 × 10^17` margin),
  `10 ^ 17 * (radical N) ^ 82 < N ^ 49`, `2 * (radical N) ^ 92 < N ^ 55`,
  `45 * (radical N) ^ 122 < N ^ 73`, and `(radical N) ^ 5 < N ^ 3`,
  confirming zero contradiction with Descartes' spoof. -/
theorem descartesSpoof_fortynine_eightyseconds_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F : ℕ := 22021 * 3003
    (N = 198585576189 ∧ radical N = 3480477) ∧
    (10 ^ 87 * N ^ 49 < F ^ 82 ∧ 10 ^ 98 * N ^ 55 < F ^ 92 ∧
      10 ^ 129 * N ^ 73 < F ^ 122 ∧ 10 ^ 5 * N ^ 3 < F ^ 5) ∧
    (15 * 10 ^ 16 * (radical N) ^ 82 < N ^ 49 ∧ 10 ^ 17 * (radical N) ^ 82 < N ^ 49 ∧
      2 * (radical N) ^ 92 < N ^ 55 ∧ 45 * (radical N) ^ 122 < N ^ 73 ∧
      (radical N) ^ 5 < N ^ 3) := by
  have hN : (spoofValue descartesSpoof).natAbs = 198585576189 := by decide
  have hrad : radical (spoofValue descartesSpoof).natAbs = 3480477 :=
    descartesSpoof_radical_regime_tight_v4_filter.2.1.1
  refine ⟨⟨hN, hrad⟩,
    ⟨by rw [hN]; norm_num, by rw [hN]; norm_num, by rw [hN]; norm_num, by rw [hN]; norm_num⟩,
    ⟨by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num,
      by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num⟩⟩

/-- **[Main Theorem 6 — Exact All-Perfect `49/82` Sharpness Witnesses (`n = 8128`, `n = 6`, `n = 496`)]**:
Certifies simultaneously:
1. `Nat.Perfect 8128`, `radical 8128 = 254`, and `8128 ^ 49 ≤ (radical 8128) ^ 82`
   (so `8128 < n` in `perfect_radical_pow_eightytwo_lt_pow_fortynine_of_gt_8128` is sharp);
2. `Nat.Perfect 6`, `radical 6 = 6`, and `2 ^ 85 * 6 ^ 49 ≤ (radical 6) ^ 82`
   (so `2 ^ 86` in `perfect_radical_pow_eightytwo_lt_two_pow_86_mul_pow_fortynine` is sharp);
3. `Nat.Perfect 496`, `radical 496 = 62`, and `496 ^ 49 ≤ (radical 496) ^ 82`. -/
theorem perfect_radical_49_82_sharpness_witnesses :
    (Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 8128 ^ 49 ≤ (radical 8128) ^ 82) ∧
    (Nat.Perfect 6 ∧ radical 6 = 6 ∧ 2 ^ 85 * 6 ^ 49 ≤ (radical 6) ^ 82) ∧
    (Nat.Perfect 496 ∧ radical 496 = 62 ∧ 496 ^ 49 ≤ (radical 496) ^ 82) := by
  have h127p : Nat.Prime 127 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have hperf8128 : Nat.Perfect 8128 := by
    have h := mersenne_even_perfect_wr49 6 (by simpa only [show 2 ^ (6 + 1) - 1 = 127 by decide] using h127p)
    rwa [show 2 ^ 6 * (2 ^ (6 + 1) - 1) = 8128 by decide] at h
  have hrad8128 : radical 8128 = 254 := by
    have h := radical_two_pow_mul_odd_prime_wr49 (k := 6) (M := 127) (by decide) h127p (by decide)
    simpa only [show 2 ^ 6 * 127 = 8128 by decide, show 2 * 127 = 254 by decide] using h
  have h8128_fail : 8128 ^ 49 ≤ (radical 8128) ^ 82 := by
    rw [hrad8128]
    have hpow : 2 ^ 212 ≤ 127 ^ 33 := by
      have h13 : 2 ^ 13 ≤ 127 ^ 2 := by decide
      have h4 : 2 ^ 4 ≤ 127 := by decide
      calc 2 ^ 212 = (2 ^ 13) ^ 16 * 2 ^ 4 := by rw [← pow_mul, ← pow_add]
        _ ≤ (127 ^ 2) ^ 16 * 127 := Nat.mul_le_mul (Nat.pow_le_pow_left h13 16) h4
        _ = 127 ^ 33 := by rw [← pow_mul, ← pow_succ]
    have hL : 8128 ^ 49 = 2 ^ 212 * (2 ^ 82 * 127 ^ 49) := by
      have h : ∀ a b : ℕ, (a ^ 6 * b) ^ 49 = a ^ 212 * (a ^ 82 * b ^ 49) := fun _ _ ↦ by ring
      rw [show (8128 : ℕ) = 2 ^ 6 * 127 by decide]
      exact h 2 127
    have hR : 254 ^ 82 = 127 ^ 33 * (2 ^ 82 * 127 ^ 49) := by
      have h : ∀ a b : ℕ, (a * b) ^ 82 = b ^ 33 * (a ^ 82 * b ^ 49) := fun _ _ ↦ by ring
      rw [show (254 : ℕ) = 2 * 127 by decide]
      exact h 2 127
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ hpow
  have hperf6 : Nat.Perfect 6 := by
    have h := mersenne_even_perfect_wr49 1 (by simpa only [show 2 ^ (1 + 1) - 1 = 3 by decide] using h3p)
    rwa [show 2 ^ 1 * (2 ^ (1 + 1) - 1) = 6 by decide] at h
  have hrad6 : radical 6 = 6 := by
    have h := radical_two_pow_mul_odd_prime_wr49 (k := 1) (M := 3) (by decide) h3p (by decide)
    simpa only [pow_one] using h
  have h6_fail : 2 ^ 85 * 6 ^ 49 ≤ (radical 6) ^ 82 := by
    rw [hrad6]
    have h52 : 2 ^ 52 ≤ 3 ^ 33 := by norm_num
    have hL : 2 ^ 85 * 6 ^ 49 = 2 ^ 52 * (2 ^ 33 * 6 ^ 49) := by
      have h : ∀ a b : ℕ, a ^ 85 * b ^ 49 = a ^ 52 * (a ^ 33 * b ^ 49) := fun _ _ ↦ by ring
      exact h 2 6
    have hR : 6 ^ 82 = 3 ^ 33 * (2 ^ 33 * 6 ^ 49) := by
      have h : ∀ a b : ℕ, (a * b) ^ 82 = b ^ 33 * (a ^ 33 * (a * b) ^ 49) := fun _ _ ↦ by ring
      exact h 2 3
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ h52
  have hperf496 : Nat.Perfect 496 := by
    have h := mersenne_even_perfect_wr49 4 (by simpa only [show 2 ^ (4 + 1) - 1 = 31 by decide] using h31p)
    rwa [show 2 ^ 4 * (2 ^ (4 + 1) - 1) = 496 by decide] at h
  have hrad496 : radical 496 = 62 := by
    have h := radical_two_pow_mul_odd_prime_wr49 (k := 4) (M := 31) (by decide) h31p (by decide)
    simpa only [show 2 ^ 4 * 31 = 496 by decide, show 2 * 31 = 62 by decide] using h
  have h496_fail : 496 ^ 49 ≤ (radical 496) ^ 82 := by
    rw [hrad496]
    have hpow : 2 ^ 114 ≤ 31 ^ 33 := by
      have h4 : 2 ^ 4 ≤ 31 := by decide
      have h2 : 2 ^ 2 ≤ 31 := by decide
      calc 2 ^ 114 = (2 ^ 4) ^ 28 * 2 ^ 2 := by rw [← pow_mul, ← pow_add]
        _ ≤ 31 ^ 28 * 31 := Nat.mul_le_mul (Nat.pow_le_pow_left h4 28) h2
        _ = 31 ^ 29 := by rw [← pow_succ]
        _ ≤ 31 ^ 33 := pow_le_pow_right₀ (by decide) (by decide)
    have hL : 496 ^ 49 = 2 ^ 114 * (2 ^ 82 * 31 ^ 49) := by
      have h : ∀ a b : ℕ, (a ^ 4 * b) ^ 49 = a ^ 114 * (a ^ 82 * b ^ 49) := fun _ _ ↦ by ring
      rw [show (496 : ℕ) = 2 ^ 4 * 31 by decide]
      exact h 2 31
    have hR : 62 ^ 82 = 31 ^ 33 * (2 ^ 82 * 31 ^ 49) := by
      have h : ∀ a b : ℕ, (a * b) ^ 82 = b ^ 33 * (a ^ 82 * b ^ 49) := fun _ _ ↦ by ring
      rw [show (62 : ℕ) = 2 * 31 by decide]
      exact h 2 31
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ hpow
  exact ⟨⟨hperf8128, hrad8128, h8128_fail⟩, ⟨hperf6, hrad6, h6_fail⟩, ⟨hperf496, hrad496, h496_fail⟩⟩

end Strategy.Proofs
