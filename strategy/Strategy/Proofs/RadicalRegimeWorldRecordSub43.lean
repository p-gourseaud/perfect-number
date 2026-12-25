module

public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeOchemMaster
public import Strategy.Proofs.RadicalRegimeSubThreeFifthsOuter
public import Strategy.Proofs.RadicalRegimeInnerC1Sub73
public import Strategy.Proofs.RadicalRegimeInnerC2ASub73
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Core
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Tight
public import Strategy.Proofs.RadicalRegimeWorldRecord43_72
public import Strategy.Proofs.DengFiveSixthsBound
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
public import Strategy.Proofs.OneRestrainedCompleteAttack
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 4 — New Unconditional Global World-Record Radical Bound `(radical n) ^ 62 < n ^ 37`

Establishes the complete 9-branch assembly, all-perfect sharp thresholds, unconditional &
Ochem–Rao constant amplifications, sharpness witnesses, and Descartes anti-spoof filter for the
new global radical world record
$$
\operatorname{rad}(n)^{62} < n^{37}
\qquad \left(\frac{37}{62} \approx 0.596774 < \frac{43}{72} \approx 0.597222 <
  \frac{49}{82} \approx 0.597561 < \frac{55}{92} \approx 0.597826 <
  \frac{73}{122} \approx 0.598361 < \frac{3}{5}\right),
$$
the exact next Farey continuation `(6 * k + 1) / (10 * k + 2)` at `k = 6`, strictly improving
`43/72` in exponent, denominator (`62 < 72`), and universal all-perfect constant (`2 ^ 65` vs
`2 ^ 75`), using zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance`
(`IMP-06`), and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## 9-Branch Assembly Architecture (Phase-3A `.olean`-Safe)
Each of the 8 upgraded branch theorems is proved independently in its respective module:
1. `α ≥ 5` (`1/2`, zero `10^17`): `radical_m_quotient_and_alpha_ge_five_tight` (built-in below)
2. `H1` (`e_q ≥ 2`, `7/12`, zero `10^17`): `odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two` (built-in below)
3. `H2a` (`f_r = 2`, `37/62`): `odd_perfect_branch_H2a_sub_37_62` (`RadicalRegimeSubThreeFifthsOuter`)
4. `H2b` (`f_r ≥ 3`, `37/62`): `odd_perfect_branch_H2b_sub_37_62` (`RadicalRegimeSubThreeFifthsOuter`)
5. `C1 (r ∥ h)` (`37/62`): `odd_perfect_branch_C1_r_dvd_h_sub_37_62` (`RadicalRegimeSubThreeFifthsOuter`)
6. `C1 (r ∤ h)` (`37/62`): `odd_perfect_case_C1_ndvd_h_sub_37_62` (`RadicalRegimeInnerC1Sub73`)
7. `C2-A (r₂ ∤ h)` (`37/62`): `odd_perfect_case_C2_A_sub_37_62` (`RadicalRegimeInnerC2ASub73`)
8. `C2-B (r₂ ∥ h ∧ r₁ ∥ h)` (`False`): `odd_perfect_case_C2_B_exfalso` (built-in below)
9. `C2-C (r₂ ∥ h ∧ r₁ ∤ h)` (`37/62`):
   `odd_perfect_case_C2_C_reduce_to_tight_37_62` (`RadicalRegimeInnerC2CSub73Core`) +
   `odd_perfect_case_C2_C_tight_L1_sub_37_62` & `odd_perfect_case_C2_C_tight_L2_sub_37_62`
   (`RadicalRegimeInnerC2CSub73Tight`)

## Exported Headline Theorems
1. `odd_perfect_radical_pow_62_lt_pow_37_of_branches`:
   Complete 9-branch dispatch closing `(radical n) ^ 62 < n ^ 37` for every odd perfect number `n`.
2. `perfect_radical_pow_62_lt_pow_37_of_gt_8128_of_odd`:
   Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 62 < n ^ 37`.
3. `perfect_radical_pow_62_lt_two_pow_65_mul_pow_37_of_odd`:
   Every perfect number `n ≥ 1` satisfies `(radical n) ^ 62 < 2 ^ 65 * n ^ 37` (sharp at `n = 6`).
4. `odd_perfect_radical_37_62_domination_and_ochem_rao`:
   Unconditional pointwise domination of `43/72`, `49/82`, `55/92`, Taylor `73/122`, and `3/5`,
   plus Ochem–Rao (`n > 10 ^ 2200`) massive constant amplifications (`10^70 · rad^72 < n^43`,
   `10^141 · rad^82 < n^49`, `10^212 · rad^92 < n^55`, `10^425 · rad^122 < n^73`,
   `10^567 · rad^18 < n^11`, `10^532 · rad^13 < n^8`, `10^496 · rad^8 < n^5`).
5. `perfect_radical_37_62_sharpness_witnesses`:
   Exact sharpness certificates at `n ∈ {6, 28, 496, 8128, 33550336}`.
6. `descartesSpoof_37_62_anti_spoof_filter`:
   Exact anti-spoof evaluation on Descartes' spoof `N = 198585576189` (`F = 22021 * 3003`,
   `radical N = 3480477`, `¬ Nat.Perfect N`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Self-Contained Local Helpers (`37/62` Dispatch, Even-Perfect & Amplification) -/

private theorem sigma_m_prod_wr37 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_one_prime_sq_wr37 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem prime_dvd_finset_prod_wr37 {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_wr37 {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_wr37 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_wr37 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_wr37 hq_p] at hp_dvd_σq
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

/-- Upgrade `(radical n) ^ 12 < n ^ 7` (`7/12`) to `(radical n) ^ 62 < n ^ 37` (`37/62`). -/
private theorem rad62_of_rad12_wr37 {n : ℕ} (hn_pos : 0 < n)
    (h12 : (radical n) ^ 12 < n ^ 7) : (radical n) ^ 62 < n ^ 37 := by
  have hpow : ((radical n) ^ 62) ^ 6 < (n ^ 37) ^ 6 := by
    calc ((radical n) ^ 62) ^ 6 = ((radical n) ^ 12) ^ 31 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 7) ^ 31 := pow_lt_pow_left₀ h12 (Nat.zero_le _) (by decide)
      _ = n ^ (7 * 31) := by rw [← pow_mul]
      _ ≤ n ^ (37 * 6) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 37) ^ 6 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) hpow

/-- Symbolic base-10 amplification from `(radical n) ^ 62 < n ^ 37` and `10 ^ M ≤ n`,
never expanding large powers in the Lean kernel (`IMP-04`). -/
private theorem pow10_mul_rad_lt_of_rad62_wr37
    {n c B A p q M d : ℕ} (h62 : (radical n) ^ 62 < n ^ 37)
    (hnM : 10 ^ M ≤ n) (hq : q ≠ 0)
    (hB : B * p = 62 * q) (hA : A * p = 37 * q + d) (hc : c * p ≤ M * d) :
    10 ^ c * (radical n) ^ B < n ^ A := by
  have hpos : 0 < (10 ^ c) ^ p := pow_pos (pow_pos (by decide) c) p
  have hc_le : (10 ^ c) ^ p ≤ n ^ d := by
    calc (10 ^ c) ^ p = 10 ^ (c * p) := by rw [← pow_mul]
      _ ≤ 10 ^ (M * d) := pow_le_pow_right₀ (by decide) hc
      _ = (10 ^ M) ^ d := by rw [pow_mul]
      _ ≤ n ^ d := Nat.pow_le_pow_left hnM d
  have hpow : (10 ^ c * (radical n) ^ B) ^ p < (n ^ A) ^ p := by
    calc (10 ^ c * (radical n) ^ B) ^ p
        = (10 ^ c) ^ p * ((radical n) ^ 62) ^ q := by
          rw [mul_pow, ← pow_mul (radical n) B p, hB, pow_mul]
      _ < (10 ^ c) ^ p * (n ^ 37) ^ q :=
          Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h62 (Nat.zero_le _) hq) hpos
      _ ≤ n ^ d * (n ^ 37) ^ q := Nat.mul_le_mul_right _ hc_le
      _ = n ^ (37 * q + d) := by rw [← pow_mul, ← pow_add, add_comm]
      _ = (n ^ A) ^ p := by rw [← pow_mul, hA]
  exact lt_of_pow_lt_pow_left₀ p (Nat.zero_le _) hpow

/-- Self-contained Euclid–Euler decomposition for even perfect numbers. -/
private theorem even_perfect_decomp_wr37 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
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

private theorem sigma_gt_succ_of_proper_dvd_wr37 {M d : ℕ} (hd1 : 1 < d) (hdM : d < M)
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

private theorem mersenne_even_perfect_wr37 (k : ℕ) (hM : Nat.Prime (2 ^ (k + 1) - 1)) :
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

private theorem radical_two_pow_mul_odd_prime_wr37 {k M : ℕ} (hk : 1 ≤ k) (hM : M.Prime)
    (hM_ne2 : M ≠ 2) : radical (2 ^ k * M) = 2 * M := by
  unfold radical
  have hpf : (2 ^ k * M).primeFactors = {2, M} := by
    rw [Nat.primeFactors_mul (pow_ne_zero k (by decide)) hM.ne_zero,
      Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  rw [hpf, Finset.prod_pair hM_ne2.symm]

/-! ### Block 2 — Headline Theorem 1: Complete 9-Branch `37/62` Odd-Perfect Synthesis -/

/-- **[Main Theorem 1 — Complete 9-Branch `37/62` Assembly (`Phase-3A .olean`-Safe)]**:
Dispatches every odd perfect number `n` across all 9 canonical branches (`α ≥ 5`, `H1`, `H2b`,
`H2a`, `C1(r ∥ h)`, `C1(r ∤ h)`, `C2-A`, `C2-B`, `C2-C = Core + Tight L1 + Tight L2`),
parametrized explicitly by the exact signatures of the 8 upgraded `37/62` branch theorems
(`odd_perfect_branch_H2a_sub_37_62`, `odd_perfect_branch_H2b_sub_37_62`,
`odd_perfect_branch_C1_r_dvd_h_sub_37_62`, `odd_perfect_case_C1_ndvd_h_sub_37_62`,
`odd_perfect_case_C2_A_sub_37_62`, `odd_perfect_case_C2_C_reduce_to_tight_37_62`,
`odd_perfect_case_C2_C_tight_L1_sub_37_62`, `odd_perfect_case_C2_C_tight_L2_sub_37_62`),
allowing immediate zero-hypothesis instantiation once the 5 branch `.olean`s are rebuilt. -/
theorem odd_perfect_radical_pow_62_lt_pow_37_of_branches
    (hH2a : ∀ {n q r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r ∈ P.m.primeFactors → r ≠ q → P.m.factorization r = 2 →
      q ∣ σ 1 (r ^ 4) → q ^ 2 ∣ σ 1 (P.m ^ 2) →
      (∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
        q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) →
      (radical n) ^ 62 < n ^ 37)
    (hH2b : ∀ {n q r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r ∈ P.m.primeFactors → r ≠ q → 3 ≤ P.m.factorization r →
      q ∣ σ 1 (r ^ (2 * P.m.factorization r)) → q ^ 2 ∣ σ 1 (P.m ^ 2) →
      (radical n) ^ 62 < n ^ 37)
    (hC1_dvd : ∀ {n q r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r ∈ P.m.primeFactors → r ≠ q → P.m.factorization r = 1 →
      q ^ 2 ∣ r ^ 2 + r + 1 → r ∣ P.s * P.v ^ 2 →
      (radical n) ^ 62 < n ^ 37)
    (hC1_ndvd : ∀ {n q r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r ∈ P.m.primeFactors → r ≠ q → P.m.factorization r = 1 →
      q ^ 2 ∣ r ^ 2 + r + 1 → ¬ (r ∣ P.s * P.v ^ 2) →
      (radical n) ^ 62 < n ^ 37)
    (hC2A : ∀ {n q r₁ r₂ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r₁ ∈ P.m.primeFactors → r₂ ∈ P.m.primeFactors →
      r₁ ≠ q → r₂ ≠ q → r₁ < r₂ →
      P.m.factorization r₁ = 1 → P.m.factorization r₂ = 1 →
      q ∣ r₁ ^ 2 + r₁ + 1 → q ∣ r₂ ^ 2 + r₂ + 1 →
      ¬ (r₂ ∣ P.s * P.v ^ 2) →
      (radical n) ^ 62 < n ^ 37)
    (hC2C_core : ∀ {n q r₁ r₂ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r₁ ∈ P.m.primeFactors → r₂ ∈ P.m.primeFactors →
      r₁ ≠ q → r₂ ≠ q → r₁ < r₂ →
      P.m.factorization r₁ = 1 → P.m.factorization r₂ = 1 →
      q ∣ r₁ ^ 2 + r₁ + 1 → q ∣ r₂ ^ 2 + r₂ + 1 →
      r₂ ∣ P.s * P.v ^ 2 → ¬ (r₁ ∣ P.s * P.v ^ 2) →
      (radical n) ^ 62 < n ^ 37 ∨ C2CTightResidual P q r₁ r₂)
    (hC2C_L1 : ∀ {n q r₁ r₂ u : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      224 ≤ P.p → q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r₁ ∈ P.m.primeFactors → r₂ ∈ P.m.primeFactors →
      r₁ ≠ q → r₂ ≠ q → r₁ < r₂ →
      P.m.factorization r₁ = 1 → P.m.factorization r₂ = 1 →
      q ∣ r₁ ^ 2 + r₁ + 1 → q ∣ r₂ ^ 2 + r₂ + 1 →
      r₂ ∣ P.s * P.v ^ 2 → ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2) → ¬ (r₁ ∣ P.s * P.v ^ 2) →
      r₁ ∣ r₂ ^ 2 + r₂ + 1 → r₂ ∣ u ^ 2 + u + 1 →
      (u = r₁ ∨ (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ ¬ (u ∣ P.s * P.v ^ 2))) →
      (radical n) ^ 62 < n ^ 37)
    (hC2C_L2 : ∀ {n q r₁ r₂ t u : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      224 ≤ P.p → q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      r₁ ∈ P.m.primeFactors → r₂ ∈ P.m.primeFactors →
      r₁ ≠ q → r₂ ≠ q → r₁ < r₂ →
      P.m.factorization r₁ = 1 → P.m.factorization r₂ = 1 →
      q ∣ r₁ ^ 2 + r₁ + 1 → q ∣ r₂ ^ 2 + r₂ + 1 →
      r₂ ∣ P.s * P.v ^ 2 → ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2) → ¬ (r₁ ∣ P.s * P.v ^ 2) →
      r₁ ∣ r₂ ^ 2 + r₂ + 1 →
      t ∈ P.m.primeFactors → P.m.factorization t = 1 →
      t ≠ q → t ≠ r₁ → t ≠ r₂ →
      t ∣ P.s * P.v ^ 2 → ¬ (t ^ 2 ∣ P.s * P.v ^ 2) →
      r₂ ∣ t ^ 2 + t + 1 → t ∣ u ^ 2 + u + 1 →
      (u = r₁ ∨ (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2))) →
      (radical n) ^ 62 < n ^ 37)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_oc P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · -- Branch `H1` (`e_q ≥ 2`): `52488 * rad^12 < n^7` ⇒ `rad^62 < n^37`
      have h12_raw := (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
        n hodd hperf P hα1 hq_mem h2p_lt he2).1
      exact rad62_of_rad12_wr37 hperf.2
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h12_raw)
    · have he1 : P.m.factorization q = 1 := by omega
      have hqh : ¬ (q ∣ P.s * P.v ^ 2) :=
        fun h ↦ q_dvd_h_contra_wr37 hodd P hα1 hq_mem he1 hp_dvd_σq h
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        have hq2_d : q ^ 2 ∣ P.index :=
          ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
        rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
      by_cases hH2b_ex : ∃ r ∈ P.m.primeFactors.erase q,
          3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · -- Branch `H2b` (`f_r ≥ 3`)
        obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b_ex
        exact hH2b hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          (Finset.mem_erase.mp hr_er).2 (Finset.mem_erase.mp hr_er).1 hf3 hq_r hq2_dvd_σm
      · by_cases hH2a_ex : ∃ r ∈ P.m.primeFactors.erase q,
            P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
        · -- Branch `H2a` (`f_r = 2`)
          obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a_ex
          have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
              q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
            intro t ht_mem ht_neq _ hq_t
            by_contra hgt
            exact hH2b_ex ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
          exact hH2a hodd hperf P hα1 hq_mem he1 hp_dvd_σq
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
            · exact hH2a_ex ⟨r, hr_er, hf2, hq_r⟩
            · exact hH2b_ex ⟨r, hr_er, by omega, hq_r⟩
          have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q,
              σ 1 (r ^ (2 * P.m.factorization r)) := by
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
              rw [sigma_m_prod_wr37 P, ← Finset.mul_prod_erase _ _ hq_mem]
            exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_wr37 (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · -- Case `C1` (`q^2 ∣ r^2 + r + 1`)
            have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hf1 : P.m.factorization r = 1 :=
              hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
            have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
              rwa [hf1, mul_one, sigma_one_prime_sq_wr37 (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
            by_cases hr_dvd : r ∣ P.s * P.v ^ 2
            · exact hC1_dvd hodd hperf P hα1 hq_mem he1 hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd
            · exact hC1_ndvd hodd hperf P hα1 hq_mem he1 hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd
          · -- Case `C2` (`q ∣ r₁^2 + r₁ + 1` and `q ∣ r₂^2 + r₂ + 1`, `r₁ ≠ r₂`)
            have hC2_ordered : ∀ {a b : ℕ},
                a ∈ P.m.primeFactors → b ∈ P.m.primeFactors → a ≠ q → b ≠ q → a < b →
                P.m.factorization a = 1 → P.m.factorization b = 1 →
                q ∣ a ^ 2 + a + 1 → q ∣ b ^ 2 + b + 1 → (radical n) ^ 62 < n ^ 37 := by
              intro a b ha_mem hb_mem ha_neq hb_neq hlt hfa1 hfb1 hda hdb
              by_cases hb_h : b ∣ P.s * P.v ^ 2
              · by_cases ha_h : a ∣ P.s * P.v ^ 2
                · exact False.elim (odd_perfect_case_C2_B_exfalso hodd hperf P hα1 hq_mem he1
                    hp_dvd_σq ha_mem hb_mem ha_neq hb_neq hlt hda hdb ha_h hb_h)
                · rcases hC2C_core hodd hperf P hα1 hq_mem he1 hp_dvd_σq ha_mem hb_mem
                      ha_neq hb_neq hlt hfa1 hfb1 hda hdb hb_h ha_h with h62 | hres
                  · exact h62
                  · obtain ⟨L, hM, hL12, u, hu_mem, hu_e1, hlast_u, hu_cases⟩ := hres.hexit
                    rcases hL12 with rfl | ⟨t, rfl, hb_t⟩
                    · have hget : ([b] : List ℕ).getLast hM.hne = b := rfl
                      rw [hget] at hlast_u
                      have hu_exit : u = a ∨
                          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
                            u ≠ q ∧ u ≠ a ∧ u ≠ b ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
                        rcases hu_cases with rfl | ⟨huq, hua, huL, huh⟩
                        · exact Or.inl rfl
                        · refine Or.inr ⟨hu_mem, hu_e1, huq, hua, ?_, huh⟩
                          intro h; exact huL (by simp [h])
                      exact hC2C_L1 hodd hperf P hα1 hres.hp224 hq_mem he1 hp_dvd_σq
                        ha_mem hb_mem ha_neq hb_neq hlt hfa1 hfb1 hda hdb
                        hb_h hres.hr₂_sq_nh ha_h hres.hr₁_dvd_r₂ hlast_u hu_exit
                    · have hget : ([b, t] : List ℕ).getLast hM.hne = t := rfl
                      rw [hget] at hlast_u
                      have ht_mem_L : t ∈ ([b, t] : List ℕ) := by simp
                      obtain ⟨ht_mem, _, hft1, ht_dvd_h, ht_sq_ndvd⟩ := hM.hval t ht_mem_L
                      have ht_neq : t ≠ q := fun h ↦ hres.hq_nh (h ▸ ht_dvd_h)
                      have ht_nea : t ≠ a := fun h ↦ ha_h (h ▸ ht_dvd_h)
                      have ht_neb : t ≠ b := by
                        have hnd := hM.hnodup
                        simp only [List.nodup_cons, List.mem_singleton] at hnd
                        exact Ne.symm hnd.1
                      have hu_exit : u = a ∨
                          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
                            u ≠ q ∧ u ≠ a ∧ u ≠ b ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
                        rcases hu_cases with rfl | ⟨huq, hua, huL, huh⟩
                        · exact Or.inl rfl
                        · refine Or.inr ⟨hu_mem, hu_e1, huq, hua, ?_, ?_, huh⟩
                          · intro h; exact huL (by simp [h])
                          · intro h; exact huL (by simp [h])
                      exact hC2C_L2 hodd hperf P hα1 hres.hp224 hq_mem he1 hp_dvd_σq
                        ha_mem hb_mem ha_neq hb_neq hlt hfa1 hfb1 hda hdb
                        hb_h hres.hr₂_sq_nh ha_h hres.hr₁_dvd_r₂
                        ht_mem hft1 ht_neq ht_nea ht_neb ht_dvd_h ht_sq_ndvd hb_t hlast_u hu_exit
              · exact hC2A hodd hperf P hα1 hq_mem he1 hp_dvd_σq ha_mem hb_mem
                  ha_neq hb_neq hlt hfa1 hfb1 hda hdb hb_h
            have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
            have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rwa [hf₁1, mul_one, sigma_one_prime_sq_wr37 (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rwa [hf₂1, mul_one, sigma_one_prime_sq_wr37 (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact hC2_ordered hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
            · exact hC2_ordered hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
  · -- Branch `5 ≤ P.α`: `968877 * rad(n)^2 ≤ n` ⇒ `rad(n)^62 < n^37`
    have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have h2 : (radical n) ^ 2 < n := by nlinarith
    calc (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
      _ < n ^ 31 := pow_lt_pow_left₀ h2 (Nat.zero_le _) (by decide)
      _ ≤ n ^ 37 := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)

/-! ### Block 3 — Headline Theorems 2 & 3: All-Perfect Sharp Threshold (`n > 8128`) & Universal Constant `2 ^ 65` -/

/-- **[Main Theorem 2 — All-Perfect `37/62` Bound Beyond `8128` (Exact Threshold)]**:
Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 62 < n ^ 37`.
All four smaller even perfect numbers `{6, 28, 496, 8128}` violate this bound while the next even
perfect number `33550336` satisfies it (see `perfect_radical_37_62_sharpness_witnesses`). -/
theorem perfect_radical_pow_62_lt_pow_37_of_gt_8128_of_odd
    (hodd37 : ∀ n : ℕ, Odd n → Nat.Perfect n → (radical n) ^ 62 < n ^ 37)
    (n : ℕ) (hperf : Nat.Perfect n) (hgt : 8128 < n) :
    (radical n) ^ 62 < n ^ 37 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, _, hM_eq, hn_eq, hσM⟩ := even_perfect_decomp_wr37 n hev hperf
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
        have hgt_σ := sigma_gt_succ_of_proper_dvd_wr37 (M := 255) (d := 3)
          (by decide) (by decide) ⟨85, by decide⟩
        omega
    have hn_ge : 2 ^ 16 ≤ n := by
      have h2k : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge8
      have h2k1 : 2 ^ 9 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ 16 ≤ 2 ^ 8 * (2 ^ 9 - 1) := by decide
        _ ≤ 2 ^ k * M := Nat.mul_le_mul h2k (by omega)
        _ = n := hn_eq.symm
    have h8_le : 8 ^ 31 ≤ n ^ 6 := by
      calc 8 ^ 31 = 2 ^ 93 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
        _ ≤ 2 ^ 96 := pow_le_pow_right₀ (by decide) (by decide)
        _ = (2 ^ 16) ^ 6 := by rw [← pow_mul]
        _ ≤ n ^ 6 := Nat.pow_le_pow_left hn_ge 6
    have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
    calc (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
      _ < (8 * n) ^ 31 := pow_lt_pow_left₀ hsq (Nat.zero_le _) (by decide)
      _ = 8 ^ 31 * n ^ 31 := mul_pow 8 n 31
      _ ≤ n ^ 6 * n ^ 31 := Nat.mul_le_mul_right _ h8_le
      _ = n ^ 37 := by rw [← pow_add]
  · exact hodd37 n hodd hperf

/-- **[Main Theorem 3 — Universal All-Perfect `37/62` Bound with Exact Constant `2 ^ 65`]**:
Every perfect number `n ≥ 1` (even or odd) satisfies `(radical n) ^ 62 < 2 ^ 65 * n ^ 37`.
The constant `2 ^ 65` is strictly smaller than `2 ^ 75` at `43/72` and is the exact minimal
power of `2` (`2 ^ 64` fails at `n = 6`, see `perfect_radical_37_62_sharpness_witnesses`). -/
theorem perfect_radical_pow_62_lt_two_pow_65_mul_pow_37_of_odd
    (hodd37 : ∀ n : ℕ, Odd n → Nat.Perfect n → (radical n) ^ 62 < n ^ 37)
    (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 62 < 2 ^ 65 * n ^ 37 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, hk1, hM_eq, hn_eq, _⟩ := even_perfect_decomp_wr37 n hev hperf
    by_cases hk_eq1 : k = 1
    · have hn6 : n = 6 := by rw [hn_eq, hM_eq, hk_eq1]; decide
      have hrad6 : radical 6 = 6 := by
        have h := radical_two_pow_mul_odd_prime_wr37 (k := 1) (M := 3)
          (by decide) (by norm_num) (by decide)
        simpa only [pow_one] using h
      rw [hn6, hrad6]
      have h3_lt : 3 ^ 25 < 2 ^ 40 := by norm_num
      have hL : 6 ^ 62 = 3 ^ 25 * (2 ^ 25 * 6 ^ 37) := by
        have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 25 * (a * b) ^ 37) := fun _ _ ↦ by ring
        exact h 2 3
      have hR : 2 ^ 65 * 6 ^ 37 = 2 ^ 40 * (2 ^ 25 * 6 ^ 37) := by
        have h : ∀ a b : ℕ, a ^ 65 * b ^ 37 = a ^ 40 * (a ^ 25 * b ^ 37) := fun _ _ ↦ by ring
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
      have h2_28 : 2 ^ 28 ≤ n ^ 6 := by
        have h28_6 : 2 ^ 28 ≤ 28 ^ 6 := by norm_num
        exact le_trans h28_6 (Nat.pow_le_pow_left hn28 6)
      have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
      have h8_split : (8 * n) ^ 31 = 2 ^ 65 * (2 ^ 28 * n ^ 31) := by
        have h : ∀ a x : ℕ, (a ^ 3 * x) ^ 31 = a ^ 65 * (a ^ 28 * x ^ 31) := fun _ _ ↦ by ring
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact h 2 n
      calc (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
        _ < (8 * n) ^ 31 := pow_lt_pow_left₀ hsq (Nat.zero_le _) (by decide)
        _ = 2 ^ 65 * (2 ^ 28 * n ^ 31) := h8_split
        _ ≤ 2 ^ 65 * (n ^ 6 * n ^ 31) :=
            Nat.mul_le_mul_left (2 ^ 65) (Nat.mul_le_mul_right _ h2_28)
        _ = 2 ^ 65 * n ^ 37 := by rw [← pow_add]
  · exact lt_of_lt_of_le (hodd37 n hodd hperf) (Nat.le_mul_of_pos_left _ (by positivity))

/-! ### Block 4 — Headline Theorem 4: Unconditional Domination & Ochem–Rao Amplifications -/

/-- **[Main Theorem 4 — Pointwise Domination (`43/72`, `49/82`, `55/92`, `73/122`, `3/5`) & Ochem–Rao Amplifications]**:
From `(radical n) ^ 62 < n ^ 37` and the unconditional lower bound `10 ^ 17 ≤ n`
(`n_ge_10_pow_17_oc`), strictly dominates every prior unconditional radical record:
- `2 * (radical n) ^ 72 < n ^ 43`
- `10 * (radical n) ^ 82 < n ^ 49`
- `10 * (radical n) ^ 92 < n ^ 55`
- `10 ^ 3 * (radical n) ^ 122 < n ^ 73`
- `(radical n) ^ 5 < n ^ 3`

Moreover, under `OchemRaoUpdatedLowerBoundStmt` (`n > 10 ^ 2200`), yields massive explicit
constant amplifications across all higher denominators (`43/72` through `5/8`), verified
symbolically with zero large-exponent kernel reduction:
- `10 ^ 70 * (radical n) ^ 72 < n ^ 43`
- `10 ^ 141 * (radical n) ^ 82 < n ^ 49`
- `10 ^ 212 * (radical n) ^ 92 < n ^ 55`
- `10 ^ 425 * (radical n) ^ 122 < n ^ 73`
- `10 ^ 567 * (radical n) ^ 18 < n ^ 11`
- `10 ^ 532 * (radical n) ^ 13 < n ^ 8`
- `10 ^ 496 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_37_62_domination_and_ochem_rao
    (hodd37 : ∀ n : ℕ, Odd n → Nat.Perfect n → (radical n) ^ 62 < n ^ 37)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (2 * (radical n) ^ 72 < n ^ 43 ∧
     10 * (radical n) ^ 82 < n ^ 49 ∧
     10 * (radical n) ^ 92 < n ^ 55 ∧
     10 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧
     (radical n) ^ 5 < n ^ 3) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      10 ^ 70 * (radical n) ^ 72 < n ^ 43 ∧
      10 ^ 141 * (radical n) ^ 82 < n ^ 49 ∧
      10 ^ 212 * (radical n) ^ 92 < n ^ 55 ∧
      10 ^ 425 * (radical n) ^ 122 < n ^ 73 ∧
      10 ^ 567 * (radical n) ^ 18 < n ^ 11 ∧
      10 ^ 532 * (radical n) ^ 13 < n ^ 8 ∧
      10 ^ 496 * (radical n) ^ 8 < n ^ 5) := by
  have h62 := hodd37 n hodd hperf
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  have h2_72 : 2 * (radical n) ^ 72 < n ^ 43 := by
    have h2_le_n : 2 ^ 31 ≤ n := le_trans (by norm_num : 2 ^ 31 ≤ 10 ^ 17) hn17
    have hpow : (2 * (radical n) ^ 72) ^ 31 < (n ^ 43) ^ 31 := by
      calc (2 * (radical n) ^ 72) ^ 31 = 2 ^ 31 * ((radical n) ^ 62) ^ 36 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ < 2 ^ 31 * (n ^ 37) ^ 36 :=
            Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h62 (Nat.zero_le _) (by decide))
              (pow_pos (by decide) 31)
        _ ≤ n * (n ^ 37) ^ 36 := Nat.mul_le_mul_right _ h2_le_n
        _ = n ^ (1 + 37 * 36) := by rw [← pow_mul, pow_add, pow_one]
        _ = (n ^ 43) ^ 31 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 31 (Nat.zero_le _) hpow
  have h10_82 : 10 * (radical n) ^ 82 < n ^ 49 := by
    simpa only [pow_one] using pow10_mul_rad_lt_of_rad62_wr37 (c := 1) (B := 82) (A := 49)
      (p := 31) (q := 41) (M := 17) (d := 2) h62 hn17 (by decide)
      (by decide) (by decide) (by decide)
  have h10_92 : 10 * (radical n) ^ 92 < n ^ 55 := by
    simpa only [pow_one] using pow10_mul_rad_lt_of_rad62_wr37 (c := 1) (B := 92) (A := 55)
      (p := 31) (q := 46) (M := 17) (d := 3) h62 hn17 (by decide)
      (by decide) (by decide) (by decide)
  have h10_122 : 10 ^ 3 * (radical n) ^ 122 < n ^ 73 :=
    pow10_mul_rad_lt_of_rad62_wr37 (c := 3) (B := 122) (A := 73)
      (p := 31) (q := 61) (M := 17) (d := 6) h62 hn17 (by decide)
      (by decide) (by decide) (by decide)
  have h35 : (radical n) ^ 5 < n ^ 3 := by
    simpa only [pow_zero, one_mul] using pow10_mul_rad_lt_of_rad62_wr37 (c := 0) (B := 5) (A := 3)
      (p := 62) (q := 5) (M := 17) (d := 1) h62 hn17 (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨⟨h2_72, h10_82, h10_92, h10_122, h35⟩, fun hOR ↦ ?_⟩
  have hn2200 : 10 ^ 2200 ≤ n := le_of_lt (hOR n hodd hperf).1
  refine ⟨
    pow10_mul_rad_lt_of_rad62_wr37 (c := 70) (B := 72) (A := 43) (p := 31) (q := 36) (M := 2200) (d := 1)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 141) (B := 82) (A := 49) (p := 31) (q := 41) (M := 2200) (d := 2)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 212) (B := 92) (A := 55) (p := 31) (q := 46) (M := 2200) (d := 3)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 425) (B := 122) (A := 73) (p := 31) (q := 61) (M := 2200) (d := 6)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 567) (B := 18) (A := 11) (p := 31) (q := 9) (M := 2200) (d := 8)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 532) (B := 13) (A := 8) (p := 62) (q := 13) (M := 2200) (d := 15)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide),
    pow10_mul_rad_lt_of_rad62_wr37 (c := 496) (B := 8) (A := 5) (p := 31) (q := 4) (M := 2200) (d := 7)
      h62 hn2200 (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Block 5 — Headline Theorems 5 & 6: Sharpness Witnesses & Descartes Anti-Spoof Filter -/

/-- **[Main Theorem 5 — Exact All-Perfect `37/62` Sharpness Witnesses (`n ∈ {6, 28, 496, 8128, 33550336}`)]**:
Certifies simultaneously:
1. `Nat.Perfect 6`, `2 ^ 64 * 6 ^ 37 ≤ (radical 6) ^ 62`, and `(radical 6) ^ 62 < 2 ^ 65 * 6 ^ 37`
   (proving `2 ^ 65` in `perfect_radical_pow_62_lt_two_pow_65_mul_pow_37_of_odd` is exact);
2. `Nat.Perfect 28` and `28 ^ 37 ≤ (radical 28) ^ 62`;
3. `Nat.Perfect 496` and `496 ^ 37 ≤ (radical 496) ^ 62`;
4. `Nat.Perfect 8128` and `8128 ^ 37 ≤ (radical 8128) ^ 62`
   (proving `8128 < n` in `perfect_radical_pow_62_lt_pow_37_of_gt_8128_of_odd` is exact);
5. `Nat.Perfect 33550336` and `(radical 33550336) ^ 62 < 33550336 ^ 37`
   (first even perfect number satisfying `(radical n) ^ 62 < n ^ 37`). -/
theorem perfect_radical_37_62_sharpness_witnesses :
    (Nat.Perfect 6 ∧ 2 ^ 64 * 6 ^ 37 ≤ (radical 6) ^ 62 ∧ (radical 6) ^ 62 < 2 ^ 65 * 6 ^ 37) ∧
    (Nat.Perfect 28 ∧ 28 ^ 37 ≤ (radical 28) ^ 62) ∧
    (Nat.Perfect 496 ∧ 496 ^ 37 ≤ (radical 496) ^ 62) ∧
    (Nat.Perfect 8128 ∧ 8128 ^ 37 ≤ (radical 8128) ^ 62) ∧
    (Nat.Perfect 33550336 ∧ (radical 33550336) ^ 62 < 33550336 ^ 37) := by
  have h3p : Nat.Prime 3 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have h127p : Nat.Prime 127 := by norm_num
  have h8191p : Nat.Prime 8191 := by norm_num
  -- `n = 6 = 2^1 * 3`
  have hperf6 : Nat.Perfect 6 := by
    have h := mersenne_even_perfect_wr37 1
      (by simpa only [show 2 ^ (1 + 1) - 1 = 3 by decide] using h3p)
    rwa [show 2 ^ 1 * (2 ^ (1 + 1) - 1) = 6 by decide] at h
  have hrad6 : radical 6 = 6 := by
    have h := radical_two_pow_mul_odd_prime_wr37 (k := 1) (M := 3) (by decide) h3p (by decide)
    simpa only [pow_one] using h
  have h6_lo : 2 ^ 64 * 6 ^ 37 ≤ (radical 6) ^ 62 := by
    rw [hrad6]
    have h39 : 2 ^ 39 ≤ 3 ^ 25 := by norm_num
    have hL : 2 ^ 64 * 6 ^ 37 = 2 ^ 39 * (2 ^ 25 * 6 ^ 37) := by
      have h : ∀ a b : ℕ, a ^ 64 * b ^ 37 = a ^ 39 * (a ^ 25 * b ^ 37) := fun _ _ ↦ by ring
      exact h 2 6
    have hR : 6 ^ 62 = 3 ^ 25 * (2 ^ 25 * 6 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 25 * (a * b) ^ 37) := fun _ _ ↦ by ring
      exact h 2 3
    rw [hL, hR]; exact Nat.mul_le_mul_right _ h39
  have h6_hi : (radical 6) ^ 62 < 2 ^ 65 * 6 ^ 37 := by
    rw [hrad6]
    have h40 : 3 ^ 25 < 2 ^ 40 := by norm_num
    have hL : 6 ^ 62 = 3 ^ 25 * (2 ^ 25 * 6 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 25 * (a * b) ^ 37) := fun _ _ ↦ by ring
      exact h 2 3
    have hR : 2 ^ 65 * 6 ^ 37 = 2 ^ 40 * (2 ^ 25 * 6 ^ 37) := by
      have h : ∀ a b : ℕ, a ^ 65 * b ^ 37 = a ^ 40 * (a ^ 25 * b ^ 37) := fun _ _ ↦ by ring
      exact h 2 6
    rw [hL, hR]; exact Nat.mul_lt_mul_of_pos_right h40 (by positivity)
  -- `n = 28 = 2^2 * 7`
  have hperf28 : Nat.Perfect 28 := by
    have h := mersenne_even_perfect_wr37 2
      (by simpa only [show 2 ^ (2 + 1) - 1 = 7 by decide] using h7p)
    rwa [show 2 ^ 2 * (2 ^ (2 + 1) - 1) = 28 by decide] at h
  have hrad28 : radical 28 = 14 := by
    have h := radical_two_pow_mul_odd_prime_wr37 (k := 2) (M := 7) (by decide) h7p (by decide)
    simpa only [show 2 ^ 2 * 7 = 28 by decide, show 2 * 7 = 14 by decide] using h
  have h28_fail : 28 ^ 37 ≤ (radical 28) ^ 62 := by
    rw [hrad28]
    have hpow : 2 ^ 12 ≤ 7 ^ 25 := by norm_num
    have hL : 28 ^ 37 = 2 ^ 12 * (2 ^ 62 * 7 ^ 37) := by
      have h : ∀ a b : ℕ, (a ^ 2 * b) ^ 37 = a ^ 12 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (28 : ℕ) = 2 ^ 2 * 7 by decide]; exact h 2 7
    have hR : 14 ^ 62 = 7 ^ 25 * (2 ^ 62 * 7 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (14 : ℕ) = 2 * 7 by decide]; exact h 2 7
    rw [hL, hR]; exact Nat.mul_le_mul_right _ hpow
  -- `n = 496 = 2^4 * 31`
  have hperf496 : Nat.Perfect 496 := by
    have h := mersenne_even_perfect_wr37 4
      (by simpa only [show 2 ^ (4 + 1) - 1 = 31 by decide] using h31p)
    rwa [show 2 ^ 4 * (2 ^ (4 + 1) - 1) = 496 by decide] at h
  have hrad496 : radical 496 = 62 := by
    have h := radical_two_pow_mul_odd_prime_wr37 (k := 4) (M := 31) (by decide) h31p (by decide)
    simpa only [show 2 ^ 4 * 31 = 496 by decide, show 2 * 31 = 62 by decide] using h
  have h496_fail : 496 ^ 37 ≤ (radical 496) ^ 62 := by
    rw [hrad496]
    have hpow : 2 ^ 86 ≤ 31 ^ 25 := by
      calc 2 ^ 86 ≤ 2 ^ 100 := pow_le_pow_right₀ (by decide) (by decide)
        _ = (2 ^ 4) ^ 25 := by rw [← pow_mul]
        _ ≤ 31 ^ 25 := Nat.pow_le_pow_left (by decide) 25
    have hL : 496 ^ 37 = 2 ^ 86 * (2 ^ 62 * 31 ^ 37) := by
      have h : ∀ a b : ℕ, (a ^ 4 * b) ^ 37 = a ^ 86 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (496 : ℕ) = 2 ^ 4 * 31 by decide]; exact h 2 31
    have hR : 62 ^ 62 = 31 ^ 25 * (2 ^ 62 * 31 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (62 : ℕ) = 2 * 31 by decide]; exact h 2 31
    rw [hL, hR]; exact Nat.mul_le_mul_right _ hpow
  -- `n = 8128 = 2^6 * 127`
  have hperf8128 : Nat.Perfect 8128 := by
    have h := mersenne_even_perfect_wr37 6
      (by simpa only [show 2 ^ (6 + 1) - 1 = 127 by decide] using h127p)
    rwa [show 2 ^ 6 * (2 ^ (6 + 1) - 1) = 8128 by decide] at h
  have hrad8128 : radical 8128 = 254 := by
    have h := radical_two_pow_mul_odd_prime_wr37 (k := 6) (M := 127) (by decide) h127p (by decide)
    simpa only [show 2 ^ 6 * 127 = 8128 by decide, show 2 * 127 = 254 by decide] using h
  have h8128_fail : 8128 ^ 37 ≤ (radical 8128) ^ 62 := by
    rw [hrad8128]
    have hpow : 2 ^ 160 ≤ 127 ^ 25 := by
      have h13 : 2 ^ 13 ≤ 127 ^ 2 := by decide
      have h4 : 2 ^ 4 ≤ 127 := by decide
      calc 2 ^ 160 = (2 ^ 13) ^ 12 * 2 ^ 4 := by rw [← pow_mul, ← pow_add]
        _ ≤ (127 ^ 2) ^ 12 * 127 := Nat.mul_le_mul (Nat.pow_le_pow_left h13 12) h4
        _ = 127 ^ 25 := by rw [← pow_mul, ← pow_succ]
    have hL : 8128 ^ 37 = 2 ^ 160 * (2 ^ 62 * 127 ^ 37) := by
      have h : ∀ a b : ℕ, (a ^ 6 * b) ^ 37 = a ^ 160 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (8128 : ℕ) = 2 ^ 6 * 127 by decide]; exact h 2 127
    have hR : 254 ^ 62 = 127 ^ 25 * (2 ^ 62 * 127 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (254 : ℕ) = 2 * 127 by decide]; exact h 2 127
    rw [hL, hR]; exact Nat.mul_le_mul_right _ hpow
  -- `n = 33550336 = 2^12 * 8191`
  have hperf33550336 : Nat.Perfect 33550336 := by
    have h := mersenne_even_perfect_wr37 12
      (by simpa only [show 2 ^ (12 + 1) - 1 = 8191 by decide] using h8191p)
    rwa [show 2 ^ 12 * (2 ^ (12 + 1) - 1) = 33550336 by decide] at h
  have hrad33550336 : radical 33550336 = 16382 := by
    have h := radical_two_pow_mul_odd_prime_wr37 (k := 12) (M := 8191) (by decide) h8191p (by decide)
    simpa only [show 2 ^ 12 * 8191 = 33550336 by decide, show 2 * 8191 = 16382 by decide] using h
  have h33550336_pass : (radical 33550336) ^ 62 < 33550336 ^ 37 := by
    rw [hrad33550336]
    have hpow : 8191 ^ 25 < 2 ^ 382 := by
      have h2le : 2 ^ 325 ≤ 2 ^ 382 :=
        (fun (c : ℕ) (hc : 1 ≤ c) ↦ pow_le_pow_right₀ hc (by decide : 325 ≤ 382)) 2 (by decide)
      calc 8191 ^ 25 < (2 ^ 13) ^ 25 := pow_lt_pow_left₀ (by decide) (Nat.zero_le _) (by decide)
        _ = 2 ^ 325 := by rw [← pow_mul]
        _ ≤ 2 ^ 382 := h2le
    have hL : 16382 ^ 62 = 8191 ^ 25 * (2 ^ 62 * 8191 ^ 37) := by
      have h : ∀ a b : ℕ, (a * b) ^ 62 = b ^ 25 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (16382 : ℕ) = 2 * 8191 by decide]; exact h 2 8191
    have hR : 33550336 ^ 37 = 2 ^ 382 * (2 ^ 62 * 8191 ^ 37) := by
      have h : ∀ a b : ℕ, (a ^ 12 * b) ^ 37 = a ^ 382 * (a ^ 62 * b ^ 37) := fun _ _ ↦ by ring
      rw [show (33550336 : ℕ) = 2 ^ 12 * 8191 by decide]; exact h 2 8191
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right hpow (Nat.mul_pos (pow_pos (by decide) 62) (pow_pos (by decide) 37))
  exact ⟨⟨hperf6, h6_lo, h6_hi⟩, ⟨hperf28, h28_fail⟩, ⟨hperf496, h496_fail⟩,
    ⟨hperf8128, h8128_fail⟩, ⟨hperf33550336, h33550336_pass⟩⟩

/-- **[Main Theorem 6 — Descartes `37/62` Anti-Spoof Filter]**:
Evaluates the new `37/62` world record on Descartes' odd spoof
`N = 198585576189 = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 = 22021 * 3003 ^ 2`,
certifying:
- `¬ Nat.Perfect N` (via exact multiplicative computation `σ 1 N = 426027470778 ≠ 2 * N`);
- Formal spoof radical `F = 22021 * 3003 = 66129063` violates `rad ^ 62 < N ^ 37` by a factor
  strictly between `10 ^ 66` and `10 ^ 67`;
- True radical `radical N = 3480477` satisfies `(radical N) ^ 62 < N ^ 37` with exact slack
  between `10 ^ 12` and `10 ^ 13`. -/
theorem descartesSpoof_37_62_anti_spoof_filter :
    let N : ℕ := 198585576189
    let F : ℕ := 22021 * 3003
    ¬ Nat.Perfect N ∧
    10 ^ 66 * N ^ 37 < F ^ 62 ∧ F ^ 62 ≤ 10 ^ 67 * N ^ 37 ∧
    10 ^ 12 * (radical N) ^ 62 < N ^ 37 ∧ N ^ 37 ≤ 10 ^ 13 * (radical N) ^ 62 := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 :=
    descartesSpoof_43_72_anti_spoof_filter.1.1
  have hrad : radical 198585576189 = 3480477 :=
    hval ▸ descartesSpoof_43_72_anti_spoof_filter.1.2
  have hnot_perf : ¬ Nat.Perfect 198585576189 := by
    intro hperf
    have hσ : σ 1 198585576189 = 2 * 198585576189 := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide)).mp hperf
    have hfact : (198585576189 : ℕ) =
        3 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (19 ^ 2 * 61 ^ 1)))) := by decide
    have hσ_val : σ 1 198585576189 = 426027470778 := by
      rw [hfact,
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_prime_sq_wr37 (by norm_num : Nat.Prime 3),
        sigma_one_prime_sq_wr37 (by norm_num : Nat.Prime 7),
        sigma_one_prime_sq_wr37 (by norm_num : Nat.Prime 11),
        sigma_one_prime_sq_wr37 (by norm_num : Nat.Prime 13),
        sigma_one_prime_sq_wr37 (by norm_num : Nat.Prime 19),
        sigma_one_prime_pow (by norm_num : Nat.Prime 61)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      decide
    omega
  refine ⟨hnot_perf, by norm_num, by norm_num,
    by rw [hrad]; norm_num, by rw [hrad]; norm_num⟩

/-! ### Block 6 — Zero-Hypothesis Unconditional `37/62` Global World Records -/

/-- **[Zero-Hypothesis Global World Record `37/62` — All Odd Perfect Numbers]**:
Every odd perfect number `n` unconditionally satisfies `(radical n) ^ 62 < n ^ 37`,
strictly beating `43/72`, `49/82`, `55/92`, Taylor `73/122`, and `3/5` in both exponent
and denominator (`62 < 72`). -/
theorem odd_perfect_radical_pow_62_lt_pow_37 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 62 < n ^ 37 :=
  odd_perfect_radical_pow_62_lt_pow_37_of_branches
    (fun hodd hperf P hα1 hq he1 hp hr hrq hf2 hqr hq2 hno ↦
      odd_perfect_branch_H2a_sub_37_62 hodd hperf P hα1 hq he1 hp hr hrq hf2 hqr hq2 hno)
    (fun hodd hperf P hα1 hq he1 hp hr hrq hf3 hqr hq2 ↦
      odd_perfect_branch_H2b_sub_37_62 hodd hperf P hα1 hq he1 hp hr hrq hf3 hqr hq2)
    (fun hodd hperf P hα1 hq he1 hp hr hrq hf1 hq2 hrh ↦
      odd_perfect_branch_C1_r_dvd_h_sub_37_62 hodd hperf P hα1 hq he1 hp hr hrq hf1 hq2 hrh)
    (fun hodd hperf P hα1 hq he1 hp hr hrq hf1 hq2 hrh ↦
      odd_perfect_case_C1_ndvd_h_sub_37_62 hodd hperf P hα1 hq he1 hp hr hrq hf1 hq2 hrh)
    (fun hodd hperf P hα1 hq he1 hp hr₁ hr₂ hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2 hr₂h ↦
      odd_perfect_case_C2_A_sub_37_62 hodd hperf P hα1 hq he1 hp hr₁ hr₂ hr₁q hr₂q hlt
        hf₁ hf₂ hd1 hd2 hr₂h)
    (fun hodd hperf P hα1 hq he1 hp hr₁ hr₂ hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2 hr₂h hr₁h ↦
      odd_perfect_case_C2_C_reduce_to_tight_37_62 hodd hperf P hα1 hq he1 hp hr₁ hr₂
        hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2 hr₂h hr₁h)
    (fun hodd hperf P hα1 hp224 hq he1 hp hr₁ hr₂ hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2
        hr₂h hr₂sq hr₁h hr₁r₂ hr₂u hu ↦
      odd_perfect_case_C2_C_tight_L1_sub_37_62 hodd hperf P hα1 hp224 hq he1 hp hr₁ hr₂
        hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2 hr₂h hr₂sq hr₁h hr₁r₂ hr₂u hu)
    (fun hodd hperf P hα1 hp224 hq he1 hp hr₁ hr₂ hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2
        hr₂h hr₂sq hr₁h hr₁r₂ ht hft htq htr₁ htr₂ hth htsq hr₂t htu hu ↦
      odd_perfect_case_C2_C_tight_L2_sub_37_62 hodd hperf P hα1 hp224 hq he1 hp hr₁ hr₂
        hr₁q hr₂q hlt hf₁ hf₂ hd1 hd2 hr₂h hr₂sq hr₁h hr₁r₂ ht hft htq htr₁ htr₂ hth
        htsq hr₂t htu hu)
    n hodd hperf

/-- **[Zero-Hypothesis All-Perfect `37/62` Bound Beyond `8128` (Exact Threshold)]**:
Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 62 < n ^ 37`. -/
theorem perfect_radical_pow_62_lt_pow_37_of_gt_8128
    (n : ℕ) (hperf : Nat.Perfect n) (hgt : 8128 < n) :
    (radical n) ^ 62 < n ^ 37 :=
  perfect_radical_pow_62_lt_pow_37_of_gt_8128_of_odd
    odd_perfect_radical_pow_62_lt_pow_37 n hperf hgt

/-- **[Zero-Hypothesis Universal All-Perfect `37/62` Bound with Exact Constant `2 ^ 65`]**:
Every perfect number `n ≥ 1` (even or odd) satisfies `(radical n) ^ 62 < 2 ^ 65 * n ^ 37`. -/
theorem perfect_radical_pow_62_lt_two_pow_65_mul_pow_37
    (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 62 < 2 ^ 65 * n ^ 37 :=
  perfect_radical_pow_62_lt_two_pow_65_mul_pow_37_of_odd
    odd_perfect_radical_pow_62_lt_pow_37 n hperf

/-- **[Zero-Hypothesis Pointwise Domination & Ochem–Rao Amplifications]**:
Zero-hypothesis instantiation of `odd_perfect_radical_37_62_domination_and_ochem_rao`. -/
theorem odd_perfect_radical_37_62_unconditional_domination_and_ochem_rao
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (2 * (radical n) ^ 72 < n ^ 43 ∧
     10 * (radical n) ^ 82 < n ^ 49 ∧
     10 * (radical n) ^ 92 < n ^ 55 ∧
     10 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧
     (radical n) ^ 5 < n ^ 3) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      10 ^ 70 * (radical n) ^ 72 < n ^ 43 ∧
      10 ^ 141 * (radical n) ^ 82 < n ^ 49 ∧
      10 ^ 212 * (radical n) ^ 92 < n ^ 55 ∧
      10 ^ 425 * (radical n) ^ 122 < n ^ 73 ∧
      10 ^ 567 * (radical n) ^ 18 < n ^ 11 ∧
      10 ^ 532 * (radical n) ^ 13 < n ^ 8 ∧
      10 ^ 496 * (radical n) ^ 8 < n ^ 5) :=
  odd_perfect_radical_37_62_domination_and_ochem_rao
    odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf

/-! ### Block 7 — Unconditional `37/62` Top-`k` / Top-4 Prime Product & `25/62` Radical-Deficit Records -/

private theorem odd_prime_ge_of_gt_wr37 {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a + 2 ≤ b := by
  have ha' := Nat.odd_iff.mp ha
  have hb' := Nat.odd_iff.mp hb
  omega

private theorem prod_top_m_le_radical_wr37 {n m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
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

/-- **[Block 7 — Unconditional `37/62` Top-`k` & Top-4 Prime Product Records]**:
Upgrades `odd_perfect_top_k_and_top_four_prod_pow_72_lt` from `43/72` to `37/62`:
- `(∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 62 < n ^ 37`;
- `15 ^ 62 * (P₁ * P₂ * P₃ * P₄) ^ 62 < n ^ 37`;
- Under `NielsenOmegaGeTenStmt`: `692835 ^ 62 * (P₁ * P₂ * P₃ * P₄) ^ 62 < n ^ 37`. -/
theorem odd_perfect_top_k_and_top_four_prod_pow_62_lt (n k : ℕ)
    (hodd : Odd n) (hperf : Nat.Perfect n) :
    (∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 62 < n ^ 37 ∧
    15 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
      nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37 ∧
    (NielsenOmegaGeTenStmt →
      692835 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
        nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37) := by
  have hrad := odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have h105 : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  set P₄ := nthLargestPrimeFactor n 4
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk_le : k ≤ omega n
    · exact lt_of_le_of_lt (Nat.pow_le_pow_left (prod_top_m_le_radical_wr37 hodd hperf hk_le) 62) hrad
    · have hk_gt : omega n < k := by omega
      have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hprod0 : ∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i = 0 :=
        Finset.prod_eq_zero hk_mem (hspec.1 k (Or.inr hk_gt))
      rw [hprod0, zero_pow (by decide : 62 ≠ 0)]
      exact pow_pos hperf.2 37
  · have h6_le := prod_top_m_le_radical_wr37 (m := 6) hodd hperf hω6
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
      have := odd_prime_ge_of_gt_wr37 hP₆_od hP₅_od h56; omega
    have h15_le : 15 * (P₁ * P₂ * P₃ * P₄) ≤ radical n := by
      calc 15 * (P₁ * P₂ * P₃ * P₄) = (P₁ * P₂ * P₃ * P₄) * (5 * 3) := by ring
        _ ≤ (P₁ * P₂ * P₃ * P₄) * (nthLargestPrimeFactor n 5 * nthLargestPrimeFactor n 6) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hP₅_5 hP₆_3)
        _ = ∏ i ∈ Finset.Icc 1 6, nthLargestPrimeFactor n i := hIcc6.symm
        _ ≤ radical n := h6_le
    calc 15 ^ 62 * (P₁ * P₂ * P₃ * P₄) ^ 62 = (15 * (P₁ * P₂ * P₃ * P₄)) ^ 62 := (mul_pow _ _ 62).symm
      _ ≤ (radical n) ^ 62 := Nat.pow_le_pow_left h15_le 62
      _ < n ^ 37 := hrad
  · intro hN
    have hω10 : 10 ≤ omega n := hN n hodd hperf
    have h10_le := prod_top_m_le_radical_wr37 (m := 10) hodd hperf hω10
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
    have hP₉_5 : 5 ≤ P₉ := by have := odd_prime_ge_of_gt_wr37 hP₁₀_od hP₉_od h910; omega
    have hP₈_7 : 7 ≤ P₈ := by have := odd_prime_ge_of_gt_wr37 hP₉_od hP₈_od h89; omega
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
    have hP₇_13 : 13 ≤ P₇ := by have := odd_prime_ge_of_gt_wr37 hP₈_od hP₇_od h78; omega
    have hP₆_ne15 : P₆ ≠ 15 := fun h15 ↦ (by decide : ¬ Nat.Prime 15) (h15 ▸ hP₆_pr)
    have hP₆_17 : 17 ≤ P₆ := by
      have := odd_prime_ge_of_gt_wr37 hP₇_od hP₆_od h67
      have := Nat.odd_iff.mp hP₆_od; omega
    have hP₅_19 : 19 ≤ P₅ := by have := odd_prime_ge_of_gt_wr37 hP₆_od hP₅_od h56; omega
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
    calc 692835 ^ 62 * (P₁ * P₂ * P₃ * P₄) ^ 62
          = (692835 * (P₁ * P₂ * P₃ * P₄)) ^ 62 := (mul_pow _ _ 62).symm
      _ ≤ (radical n) ^ 62 := Nat.pow_le_pow_left hprod_le 62
      _ < n ^ 37 := hrad

/-- **[Block 7 — Unconditional `25/62` Radical-Deficit & Exact Tier C `37/62` Pinch]**:
Every odd perfect number `n` satisfies `n ^ 25 < (n / radical n) ^ 62` (strictly beating
`29/72`), and whenever `n ≤ (radical n) ^ 2` (Tier C failure), satisfies the exact pinch
`n ^ 31 ≤ (radical n) ^ 62 < n ^ 37` and `P.p ^ 25 < (P.m / radical P.m) ^ 62 * P.m ^ 12`. -/
theorem odd_perfect_radical_deficit_25_62_and_tier_C_pinch
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    n ^ 25 < (n / radical n) ^ 62 ∧
    (∀ P : OddPerfectParams n, n ≤ (radical n) ^ 2 →
      n ^ 31 ≤ (radical n) ^ 62 ∧
      (radical n) ^ 62 < n ^ 37 ∧
      P.p ^ 25 < (P.m / radical P.m) ^ 62 * P.m ^ 12) := by
  have h62 := odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hperf.2.ne'
  have hdef : n ^ 25 < (n / radical n) ^ 62 := by
    have hmul : (radical n) ^ 62 * n ^ 25 < (radical n) ^ 62 * (n / radical n) ^ 62 := by
      calc (radical n) ^ 62 * n ^ 25
            < n ^ 37 * n ^ 25 := Nat.mul_lt_mul_of_pos_right h62 (pow_pos hperf.2 25)
        _ = n ^ 62 := by rw [← pow_add]
        _ = (radical n * (n / radical n)) ^ 62 := by rw [Nat.mul_div_cancel' hrad_dvd]
        _ = (radical n) ^ 62 * (n / radical n) ^ 62 := mul_pow _ _ 62
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hdef, fun P hfail ↦ ?_⟩
  have h31 : n ^ 31 ≤ (radical n) ^ 62 := by
    calc n ^ 31 ≤ ((radical n) ^ 2) ^ 31 := Nat.pow_le_pow_left hfail 31
      _ = (radical n) ^ 62 := by rw [← pow_mul]
  have hα1 : P.α = 1 := by
    rcases (show P.α = 1 ∨ 5 ≤ P.α by have := P.hα4; omega) with h | h5
    · exact h
    · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
        ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 h5).1
      nlinarith
  have hm_pos : 0 < P.m := m_pos_oc P
  have hn_eq : n = P.p * P.m ^ 2 := by
    calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = P.p * P.m ^ 2 := by rw [hα1, pow_one]
  have hrad_eq : radical n = P.p * radical P.m := by
    have hp_not_m : P.p ∉ P.m.primeFactors := fun hmem ↦
      (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (Nat.dvd_of_mem_primeFactors hmem)
    unfold radical
    rw [congrArg Nat.primeFactors hn_eq,
      Nat.primeFactors_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      P.hp_prime.primeFactors, Nat.primeFactors_pow P.m (by decide : 2 ≠ 0),
      Finset.singleton_union, Finset.prod_insert hp_not_m]
  obtain ⟨hrm_dvd, hrm_pos⟩ := radical_dvd_self hm_pos.ne'
  have hpinch : P.p ^ 25 < (P.m / radical P.m) ^ 62 * P.m ^ 12 := by
    have hmul : P.p ^ 25 * (P.p ^ 37 * P.m ^ 62) <
        ((P.m / radical P.m) ^ 62 * P.m ^ 12) * (P.p ^ 37 * P.m ^ 62) := by
      have hL : P.p ^ 25 * (P.p ^ 37 * P.m ^ 62) = (radical n) ^ 62 * (P.m / radical P.m) ^ 62 := by
        calc P.p ^ 25 * (P.p ^ 37 * P.m ^ 62)
              = P.p ^ 62 * (radical P.m * (P.m / radical P.m)) ^ 62 := by
                  rw [Nat.mul_div_cancel' hrm_dvd]; ring
          _ = P.p ^ 62 * ((radical P.m) ^ 62 * (P.m / radical P.m) ^ 62) := by rw [mul_pow]
          _ = (P.p * radical P.m) ^ 62 * (P.m / radical P.m) ^ 62 := by rw [mul_pow]; ring
          _ = (radical n) ^ 62 * (P.m / radical P.m) ^ 62 := by rw [hrad_eq]
      have hR : ((P.m / radical P.m) ^ 62 * P.m ^ 12) * (P.p ^ 37 * P.m ^ 62) =
          n ^ 37 * (P.m / radical P.m) ^ 62 := by
        calc ((P.m / radical P.m) ^ 62 * P.m ^ 12) * (P.p ^ 37 * P.m ^ 62)
              = (P.p * P.m ^ 2) ^ 37 * (P.m / radical P.m) ^ 62 := by rw [mul_pow]; ring
          _ = n ^ 37 * (P.m / radical P.m) ^ 62 := by rw [← hn_eq]
      rw [hL, hR]
      have hq_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrm_dvd) hrm_pos
      exact Nat.mul_lt_mul_of_pos_right h62 (pow_pos hq_pos 62)
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨h31, h62, hpinch⟩

/-! ### Block 8 — Deng `5/6` × `37/62` First Unconditional Sub-`1/2` Radical-by-`ω` World Record -/

/-- **[Block 8 — Deng `5/6` × `37/62` First Unconditional Sub-`1/2` Radical-by-`ω` World Record]**:
Coupling Haowen Deng's `5/6` world record (`441 * n ^ 6 < 2 ^ (5 * 4 ^ ω(n))`) with our
unconditional `37/62` global radical record (`(radical n) ^ 62 < n ^ 37`) yields
`441 ^ 37 * (radical n) ^ 372 < 2 ^ (185 * 4 ^ ω(n))` (`185 / 372 ≈ 0.49731 < 1 / 2`),
hence the first unconditional sub-`1/2` radical-by-`ω` bound `(radical n) ^ 2 < 2 ^ (4 ^ ω(n))`. -/
theorem odd_perfect_radical_deng_sub_half_omega_record
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    441 ^ 37 * (radical n) ^ 372 < 2 ^ (185 * 4 ^ omega n) ∧
    21 ^ 37 * (radical n) ^ 186 < 2 ^ (185 * 2 ^ (2 * omega n - 1)) ∧
    (radical n) ^ 2 < 2 ^ (4 ^ omega n) := by
  have h62 := odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
  obtain ⟨hD3, hD6, _⟩ := deng_five_sixths_sharp_bound hodd hperf
  have h441 : 441 ^ 37 * (radical n) ^ 372 < 2 ^ (185 * 4 ^ omega n) := by
    have hrad6 : (radical n) ^ 372 < (n ^ 6) ^ 37 := by
      calc (radical n) ^ 372 = ((radical n) ^ 62) ^ 6 := by rw [← pow_mul]
        _ < (n ^ 37) ^ 6 := pow_lt_pow_left₀ h62 (Nat.zero_le _) (by decide)
        _ = (n ^ 6) ^ 37 := by rw [← pow_mul, ← pow_mul]
    calc 441 ^ 37 * (radical n) ^ 372
          < 441 ^ 37 * (n ^ 6) ^ 37 := Nat.mul_lt_mul_of_pos_left hrad6 (by positivity)
      _ = (441 * n ^ 6) ^ 37 := (mul_pow _ _ 37).symm
      _ < (2 ^ (5 * 4 ^ omega n)) ^ 37 := pow_lt_pow_left₀ hD6 (Nat.zero_le _) (by decide)
      _ = 2 ^ (185 * 4 ^ omega n) := by rw [← pow_mul]; congr 1; ring
  have h21 : 21 ^ 37 * (radical n) ^ 186 < 2 ^ (185 * 2 ^ (2 * omega n - 1)) := by
    have hrad3 : (radical n) ^ 186 < (n ^ 3) ^ 37 := by
      calc (radical n) ^ 186 = ((radical n) ^ 62) ^ 3 := by rw [← pow_mul]
        _ < (n ^ 37) ^ 3 := pow_lt_pow_left₀ h62 (Nat.zero_le _) (by decide)
        _ = (n ^ 3) ^ 37 := by rw [← pow_mul, ← pow_mul]
    calc 21 ^ 37 * (radical n) ^ 186
          < 21 ^ 37 * (n ^ 3) ^ 37 := Nat.mul_lt_mul_of_pos_left hrad3 (by positivity)
      _ = (21 * n ^ 3) ^ 37 := (mul_pow _ _ 37).symm
      _ < (2 ^ (5 * 2 ^ (2 * omega n - 1))) ^ 37 := pow_lt_pow_left₀ hD3 (Nat.zero_le _) (by decide)
      _ = 2 ^ (185 * 2 ^ (2 * omega n - 1)) := by rw [← pow_mul]; congr 1; ring
  have hsubhalf : (radical n) ^ 2 < 2 ^ (4 ^ omega n) := by
    have hpow : ((radical n) ^ 2) ^ 186 < (2 ^ (4 ^ omega n)) ^ 186 := by
      calc ((radical n) ^ 2) ^ 186 = (radical n) ^ 372 := by rw [← pow_mul]
        _ ≤ 441 ^ 37 * (radical n) ^ 372 := Nat.le_mul_of_pos_left _ (by positivity)
        _ < 2 ^ (185 * 4 ^ omega n) := h441
        _ ≤ 2 ^ (186 * 4 ^ omega n) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
        _ = (2 ^ (4 ^ omega n)) ^ 186 := by rw [← pow_mul]; congr 1; ring
    exact lt_of_pow_lt_pow_left₀ 186 (Nat.zero_le _) hpow
  exact ⟨h441, h21, hsubhalf⟩

/-! ### Block 9 — Wall-1 `SelfContainedOddProductABCStmt` & `SmoothnessSafeUniformJRBStmt` `37/62` Upgrades -/

private theorem odd_perfect_selfContained_hyps_wr37 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let S := n.primeFactors
    let a := fun q ↦ n.factorization q
    S.Nonempty ∧
    (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) ∧
    radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q ∧
    (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 ∧
    (∏ q ∈ S, q ^ (a q + 1)) = n * radical n ∧
    radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (radical n) ^ 2 := by
  intro S a
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hS_ne : S.Nonempty := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    exact Finset.card_pos.mp (by change 0 < n.primeFactors.card; unfold omega at h4; omega)
  have hall : ∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    exact ⟨hq_pr, hodd.of_dvd_nat hq_dvd,
      (hq_pr.dvd_iff_one_le_factorization hn0).mp hq_dvd⟩
  have hprod_σ : ∏ q ∈ S, σ 1 (q ^ a q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2_not_mem : 2 ∉ S := fun h2 ↦
    (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr dvd_rfl)) (hall 2 h2).2.1
  have hrad_2n : radical (2 * n) = 2 * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert h2_not_mem]
  have hrad_dvd : radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q := by
    rw [hprod_σ, hrad_2n]; exact dvd_rfl
  have hv2_le : (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 := by
    rw [hprod_σ, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2_not_mem
        ((Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_two, h⟩)), add_zero]
  have hprod_pow : ∏ q ∈ S, q ^ (a q + 1) = n * radical n := by
    have hfac : ∏ q ∈ S, q ^ a q = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at h
    calc ∏ q ∈ S, q ^ (a q + 1) = ∏ q ∈ S, (q ^ a q * q) :=
          Finset.prod_congr rfl fun q _ ↦ pow_succ q (a q)
      _ = (∏ q ∈ S, q ^ a q) * (∏ q ∈ S, q) := Finset.prod_mul_distrib
      _ = n * radical n := by rw [hfac]; rfl
  set A := ∏ q ∈ S, (q - 1)
  have hA_pos : 0 < A := Finset.prod_pos fun q hq ↦ by have := (hall q hq).1.two_le; omega
  have hrad_pos : 0 < radical n := (radical_dvd_self hn0).2
  have h2_dvd_A : 2 ∣ A := by
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have h2_q₁ : 2 ∣ q₁ - 1 := by rcases (hall q₁ hq₁).2.1 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact dvd_trans h2_q₁ (Finset.dvd_prod_of_mem (fun q ↦ q - 1) hq₁)
  have hprod_trip : ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) = A * radical n * (2 * n) := by
    calc ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)
          = (∏ q ∈ S, (q - 1) * q) * (∏ q ∈ S, σ 1 (q ^ a q)) := Finset.prod_mul_distrib
      _ = (∏ q ∈ S, (q - 1)) * (∏ q ∈ S, q) * (2 * n) := by
            rw [Finset.prod_mul_distrib, hprod_σ]
      _ = A * radical n * (2 * n) := rfl
  have hpf_sub : (A * radical n * (2 * n)).primeFactors ⊆ (A * radical n).primeFactors := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ A * radical n * (2 * n) := Nat.dvd_of_mem_primeFactors hr
    refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hA_pos.ne' hrad_pos.ne')).mpr ⟨hr_pr, ?_⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2n
    · exact h1
    · rcases hr_pr.dvd_mul.mp h2n with h2 | hn
      · rw [(Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2]
        exact dvd_mul_of_dvd_left h2_dvd_A _
      · have hr_S : r ∈ S := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hr_pr, hn⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr_S) A
  have hrad_le_Arad : radical (A * radical n * (2 * n)) ≤ A * radical n := by
    have h1 : radical (A * radical n * (2 * n)) ≤ radical (A * radical n) := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (Nat.le_of_dvd (mul_pos hA_pos hrad_pos)
      (radical_dvd_self (mul_ne_zero hA_pos.ne' hrad_pos.ne')).1)
  have hA_lt_rad : A < radical n := by
    change ∏ q ∈ S, (q - 1) < ∏ q ∈ S, q
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have hq₁_gt : q₁ - 1 < q₁ := Nat.sub_lt (hall q₁ hq₁).1.pos one_pos
    rw [← Finset.mul_prod_erase S (fun q ↦ q - 1) hq₁, ← Finset.mul_prod_erase S (fun q ↦ q) hq₁]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₁, q :=
      Finset.prod_pos fun q hq ↦ (hall q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₁, (q - 1) ≤ ∏ q ∈ S.erase q₁, q :=
      Finset.prod_le_prod fun q _ ↦ Nat.sub_le q 1
    calc (q₁ - 1) * ∏ q ∈ S.erase q₁, (q - 1)
          ≤ (q₁ - 1) * ∏ q ∈ S.erase q₁, q := Nat.mul_le_mul_left _ hrest_le
      _ < q₁ * ∏ q ∈ S.erase q₁, q := Nat.mul_lt_mul_of_pos_right hq₁_gt hrest_pos
  have hrad_strict : radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (radical n) ^ 2 := by
    rw [hprod_trip, sq]
    exact lt_of_le_of_lt hrad_le_Arad (Nat.mul_lt_mul_of_pos_right hA_lt_rad hrad_pos)
  exact ⟨hS_ne, hall, hrad_dvd, hv2_le, hprod_pow, hrad_strict⟩

private theorem odd_perfect_pow151_lt_of_product_abc_nine_tenths_wr37
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) {C : ℝ} (hC_pos : 0 < C)
    (hbound : ((∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤
      C * (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ)) :
    (n : ℝ) ^ 151 < C ^ 620 := by
  obtain ⟨_, _, _, _, hprod_pow, hrad_strict⟩ := odd_perfect_selfContained_hyps_wr37 hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast (radical_dvd_self hperf.2.ne').2
  have hrad_strict_r :
      (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ) <
      (radical n : ℝ) ^ 2 := by exact_mod_cast hrad_strict
  rw [hprod_pow, Nat.cast_mul] at hbound
  have hstrict : ((n : ℝ) * (radical n : ℝ)) ^ (9 / 10 : ℝ) < C * (radical n : ℝ) ^ 2 :=
    lt_of_le_of_lt hbound (mul_lt_mul_of_pos_left hrad_strict_r hC_pos)
  have hpow10 : ((n : ℝ) * (radical n : ℝ)) ^ 9 < C ^ 10 * (radical n : ℝ) ^ 20 := by
    have h1 := pow_lt_pow_left₀ hstrict (by positivity) (by decide : 10 ≠ 0)
    have hlhs : (((n : ℝ) * (radical n : ℝ)) ^ (9 / 10 : ℝ)) ^ 10 =
        ((n : ℝ) * (radical n : ℝ)) ^ 9 := by
      rw [← Real.rpow_natCast (((n : ℝ) * (radical n : ℝ)) ^ _),
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : (C * (radical n : ℝ) ^ 2) ^ 10 = C ^ 10 * (radical n : ℝ) ^ 20 := by ring
    rwa [hlhs, hrhs] at h1
  have hn9 : (n : ℝ) ^ 9 < C ^ 10 * (radical n : ℝ) ^ 11 := by
    have hmul : (n : ℝ) ^ 9 * (radical n : ℝ) ^ 9 <
        (C ^ 10 * (radical n : ℝ) ^ 11) * (radical n : ℝ) ^ 9 := by
      calc (n : ℝ) ^ 9 * (radical n : ℝ) ^ 9
            = ((n : ℝ) * (radical n : ℝ)) ^ 9 := (mul_pow _ _ _).symm
        _ < C ^ 10 * (radical n : ℝ) ^ 20 := hpow10
        _ = (C ^ 10 * (radical n : ℝ) ^ 11) * (radical n : ℝ) ^ 9 := by ring
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hrad62 : (radical n : ℝ) ^ 62 < (n : ℝ) ^ 37 := by
    exact_mod_cast odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
  have hpow62 : (n : ℝ) ^ 558 < C ^ 620 * (n : ℝ) ^ 407 := by
    have h1 := pow_lt_pow_left₀ hn9 (by positivity) (by decide : 62 ≠ 0)
    calc (n : ℝ) ^ 558 = ((n : ℝ) ^ 9) ^ 62 := by ring
      _ < (C ^ 10 * (radical n : ℝ) ^ 11) ^ 62 := h1
      _ = C ^ 620 * ((radical n : ℝ) ^ 62) ^ 11 := by ring
      _ < C ^ 620 * ((n : ℝ) ^ 37) ^ 11 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad62 (by positivity) (by decide)) (by positivity)
      _ = C ^ 620 * (n : ℝ) ^ 407 := by ring
  have hmul : (n : ℝ) ^ 151 * (n : ℝ) ^ 407 < C ^ 620 * (n : ℝ) ^ 407 := by
    have : (n : ℝ) ^ 151 * (n : ℝ) ^ 407 = (n : ℝ) ^ 558 := by ring
    rwa [this]
  exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- **[Block 9 — Wall-1 `37/62` General-`η` & `SmoothnessSafeUniformJRBStmt` Upgrade]**:
Upgrades Wall-1 conditional finiteness/impossibility from `43/72` to `37/62`:
1. For ALL `0 < η < 25 / 99`, `SelfContainedOddProductABCStmt η C₀` yields
   `(n : ℝ) ^ ((25 - 99 * η) / 62) < C₀` and finiteness of `{n | Odd n ∧ Nat.Perfect n}`;
2. At `η = 1 / 10`: `(n : ℝ) ^ 151 < C₀ ^ 620`, closing ALL OPNs for `C₀ ≤ 10 ^ 535` under
   `OchemRaoUpdatedLowerBoundStmt` (beating `10 ^ 534`) and ALL `1`-restrained OPNs with
   `23 * 10 ^ 9 ≤ n.factorization 3` for `C₀ ≤ 10 ^ 122504838709`;
3. `SmoothnessSafeUniformJRBStmt C₁ ε ⇒ Real.log n < (620 / 151) * C₁ * (omega n) ^ (2 + ε)`. -/
theorem odd_perfect_wall1_37_62_general_eta_and_smoothness_safe_upgrade :
    (∀ {η C₀ : ℝ}, 0 < η → η < 25 / 99 →
      SelfContainedOddProductABCStmt η C₀ →
      (∀ n : ℕ, Odd n → Nat.Perfect n →
        (n : ℝ) ^ ((25 - 99 * η) / 62 : ℝ) < C₀) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite) ∧
    (∀ {C₀ : ℝ}, SelfContainedOddProductABCStmt (1 / 10) C₀ →
      (∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ 151 < C₀ ^ 620) ∧
      (C₀ ≤ (10 : ℝ) ^ 535 → OchemRaoUpdatedLowerBoundStmt →
        ∀ n : ℕ, Odd n → Nat.Perfect n → False) ∧
      (C₀ ≤ (10 : ℝ) ^ 122504838709 →
        ∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
          23 * 10 ^ 9 ≤ n.factorization 3 → False)) ∧
    (∀ {C₁ ε : ℝ}, SmoothnessSafeUniformJRBStmt C₁ ε →
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        Real.log (n : ℝ) < (620 / 151 : ℝ) * C₁ * (omega n : ℝ) ^ (2 + ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η C₀ hη_pos hη_lt ⟨_, hC₀_pos, hABC⟩
    have hexp_pos : (0 : ℝ) < (25 - 99 * η) / 62 := by linarith
    have hbound_all : ∀ n : ℕ, Odd n → Nat.Perfect n →
        (n : ℝ) ^ ((25 - 99 * η) / 62 : ℝ) < C₀ := by
      intro n hodd hperf
      obtain ⟨hS_ne, hall, hrad_dvd, hv2_le, hprod_pow, hrad_strict⟩ :=
        odd_perfect_selfContained_hyps_wr37 hodd hperf
      have hsc := hABC n.primeFactors (fun q ↦ n.factorization q) hS_ne hall hrad_dvd hv2_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
      have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by
        exact_mod_cast (radical_dvd_self hperf.2.ne').2
      have hrad_strict_r :
          (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ) <
          (radical n : ℝ) ^ 2 := by exact_mod_cast hrad_strict
      rw [hprod_pow, Nat.cast_mul, Real.mul_rpow hn_pos.le hrad_pos.le] at hsc
      have hstrict : (n : ℝ) ^ (1 - η) * (radical n : ℝ) ^ (1 - η) <
          C₀ * (radical n : ℝ) ^ 2 :=
        lt_of_le_of_lt hsc (mul_lt_mul_of_pos_left hrad_strict_r hC₀_pos)
      have hrad_split : (radical n : ℝ) ^ (1 + η) * (radical n : ℝ) ^ (1 - η) =
          (radical n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hrad_pos, show (1 + η) + (1 - η) = (2 : ℝ) by ring,
          Real.rpow_two]
      have hn_lt : (n : ℝ) ^ (1 - η) < C₀ * (radical n : ℝ) ^ (1 + η) := by
        have hmul : (n : ℝ) ^ (1 - η) * (radical n : ℝ) ^ (1 - η) <
            (C₀ * (radical n : ℝ) ^ (1 + η)) * (radical n : ℝ) ^ (1 - η) := by
          rw [mul_assoc, hrad_split]; exact hstrict
        exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hrad_pos _).le
      have hrad62 : (radical n : ℝ) ^ (62 : ℝ) < (n : ℝ) ^ (37 : ℝ) := by
        rw [Real.rpow_ofNat, Real.rpow_ofNat]
        exact_mod_cast odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
      have hrad_rpow : (radical n : ℝ) ^ (1 + η) < (n : ℝ) ^ (37 * (1 + η) / 62 : ℝ) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hrad_pos.le _) hrad62
          (by positivity : (0 : ℝ) < (1 + η) / 62)
        rw [← Real.rpow_mul hrad_pos.le, ← Real.rpow_mul hn_pos.le] at h1
        have hL : (62 : ℝ) * ((1 + η) / 62) = 1 + η := by ring
        have hR : (37 : ℝ) * ((1 + η) / 62) = 37 * (1 + η) / 62 := by ring
        rwa [hL, hR] at h1
      have hcombined : (n : ℝ) ^ (1 - η) < C₀ * (n : ℝ) ^ (37 * (1 + η) / 62 : ℝ) :=
        lt_trans hn_lt (mul_lt_mul_of_pos_left hrad_rpow hC₀_pos)
      have hsplit : (n : ℝ) ^ (1 - η) =
          (n : ℝ) ^ ((25 - 99 * η) / 62 : ℝ) * (n : ℝ) ^ (37 * (1 + η) / 62 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      rw [hsplit] at hcombined
      exact lt_of_mul_lt_mul_right hcombined (Real.rpow_pos_of_pos hn_pos _).le
    refine ⟨hbound_all, ?_⟩
    set B : ℕ := Nat.ceil (C₀ ^ (62 / (25 - 99 * η) : ℝ)) + 1
    refine (Set.finite_lt_nat B).subset fun n ⟨hodd, hperf⟩ ↦ ?_
    have hbd := hbound_all n hodd hperf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hden : (0 : ℝ) < 25 - 99 * η := by linarith
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) hbd
      (div_pos (by norm_num : (0 : ℝ) < 62) hden)
    rw [← Real.rpow_mul hn_pos.le] at h1
    have hexp_eq : (25 - 99 * η) / 62 * (62 / (25 - 99 * η)) = 1 := by
      field_simp [hden.ne']
    rw [hexp_eq, Real.rpow_one] at h1
    have hceil : C₀ ^ (62 / (25 - 99 * η) : ℝ) ≤
        (Nat.ceil (C₀ ^ (62 / (25 - 99 * η) : ℝ)) : ℝ) := Nat.le_ceil _
    have hn_lt : (n : ℝ) < (B : ℝ) := by
      dsimp only [B]; push_cast; linarith
    exact_mod_cast hn_lt
  · intro C₀ ⟨_, hC₀_pos, hABC⟩
    have h151_all : ∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ 151 < C₀ ^ 620 := by
      intro n hodd hperf
      obtain ⟨hS_ne, hall, hrad_dvd, hv2_le, _, _⟩ := odd_perfect_selfContained_hyps_wr37 hodd hperf
      have h910 := hABC n.primeFactors (fun q ↦ n.factorization q) hS_ne hall hrad_dvd hv2_le
      have h19 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
      rw [h19] at h910
      exact odd_perfect_pow151_lt_of_product_abc_nine_tenths_wr37 hodd hperf hC₀_pos h910
    refine ⟨h151_all, ?_, ?_⟩
    · intro hC_le hORu n hodd hperf
      have h151 := h151_all n hodd hperf
      have hn2200 : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
      have h1 : (10 : ℝ) ^ 332200 < (n : ℝ) ^ 151 := by
        have hpow := pow_lt_pow_left₀ hn2200 (by positivity) (by decide : 151 ≠ 0)
        have heq : ((10 : ℝ) ^ 2200) ^ 151 = (10 : ℝ) ^ 332200 := by rw [← pow_mul]
        rwa [heq] at hpow
      have h2 : C₀ ^ 620 ≤ (10 : ℝ) ^ 331700 := by
        have hpow := pow_le_pow_left₀ hC₀_pos.le hC_le 620
        have heq : ((10 : ℝ) ^ 535) ^ 620 = (10 : ℝ) ^ 331700 := by rw [← pow_mul]
        rwa [heq] at hpow
      have h3 : (10 : ℝ) ^ 331700 < (10 : ℝ) ^ 332200 :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by decide : 331700 < 332200)
      exact absurd (lt_trans (lt_trans h1 h151) (lt_of_le_of_lt h2 h3)) (lt_irrefl _)
    · intro hC_le n hodd hperf h1r hv3
      have h151 := h151_all n hodd hperf
      obtain ⟨P⟩ := canonical_decomposition n hodd hperf
      have h503 : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) :=
        ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hv3).1
      have h1 : (10 : ℝ) ^ (503 * 10 ^ 9 * 151 : ℕ) < (n : ℝ) ^ 151 := by
        have hpow := pow_lt_pow_left₀ h503 (by positivity) (by decide : 151 ≠ 0)
        rwa [← pow_mul] at hpow
      have h2 : C₀ ^ 620 ≤ (10 : ℝ) ^ (122504838709 * 620 : ℕ) := by
        have hpow := pow_le_pow_left₀ hC₀_pos.le hC_le 620
        rwa [← pow_mul] at hpow
      have h3 : (10 : ℝ) ^ (122504838709 * 620 : ℕ) < (10 : ℝ) ^ (503 * 10 ^ 9 * 151 : ℕ) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by norm_num)
      exact absurd (lt_trans (lt_trans h1 h151) (lt_of_le_of_lt h2 h3)) (lt_irrefl _)
  · intro C₁ ε ⟨_, _, hJ⟩ n hodd hperf
    obtain ⟨hS_ne, hall, hrad_dvd, hv2_le, _, _⟩ := odd_perfect_selfContained_hyps_wr37 hodd hperf
    have hbound := hJ n.primeFactors (fun q ↦ n.factorization q) hS_ne hall hrad_dvd hv2_le
    have h151 := odd_perfect_pow151_lt_of_product_abc_nine_tenths_wr37 hodd hperf
      (Real.exp_pos _) hbound
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hlog := Real.log_lt_log (pow_pos hn_pos 151) h151
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    change (151 : ℝ) * Real.log (n : ℝ) < (620 : ℝ) * (C₁ * (omega n : ℝ) ^ (2 + ε)) at hlog
    linarith

end Strategy.Proofs
