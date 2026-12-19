module

public import Assumptions.Proofs.SylvesterOmega
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Track 4 — Radical foundation (`even_perfect_radical_sq_lt_eight_mul`, `radical_m_quotient_and_alpha_ge_five_tight` & Hagis–McDaniel / `5/8` building blocks)

Gathers the minimal foundation reused by `RadicalRegimeTight.lean`:
1. `even_perfect_radical_sq_lt_eight_mul` (`(radical n)^2 < 8 * n` for every even perfect number);
2. `radical_m_quotient_and_alpha_ge_five_tight` (quotient `m / radical m` and `5 ≤ P.α`);
3. The 5 Hagis–McDaniel cubic descent building blocks and `H₂` / `p² ≤ m` / `2 ≤ e₀` subbranches.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Radical bound for even perfect numbers -/

/-- **[Block 3 — Theorem 2 (Radical bound for even perfect numbers)]**:
Every even perfect number `n` satisfies `(radical n) ^ 2 < 8 * n`. -/
theorem even_perfect_radical_sq_lt_eight_mul (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    (radical n) ^ 2 < 8 * n := by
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
    calc
      4 = 2 ^ 2 := by decide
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
      calc
        M * σ 1 m = 2 ^ (k + 1) * m := hMσ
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
  have hm_lt : m < 2 ^ (k + 1) := by omega
  have hrad_le : radical n ≤ 2 * m := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    rw [hn_eq]
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  calc
    (radical n) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hrad_le 2
    _ = 4 * m * m := by ring
    _ < 4 * 2 ^ (k + 1) * m :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hm_lt (by decide)) hm_pos
    _ = 8 * (2 ^ k * m) := by rw [pow_succ']; ring
    _ = 8 * n := by rw [← hn_eq]

/-! ### Block 2 — Quotient `m / rad(m)` and regime `5 ≤ P.α` -/

private theorem m_pos_rrt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos


private theorem odd_of_dvd_odd_rrt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od


private theorem radical_factorization_apply_rrt (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
      ∑ p ∈ m.primeFactors, if q = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]


private theorem m_div_radical_properties_rrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    let k := P.m / radical P.m
    0 < k ∧ Odd k ∧ k * radical P.m = P.m ∧ 15 ≤ k ∧
    (∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1) ∧
    (∀ q : ℕ, q.Prime → k ≠ q) ∧
    (∀ q : ℕ, q.Prime → k = q ^ 2 → 3 ∣ n ∧ q % 3 = 1 ∧ q ≠ 7 ∧ q ≠ 13) := by
  intro k
  have hm_pos : 0 < P.m := m_pos_rrt P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hm_eq
    omega
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hk_dvd_m (by decide)) _
  have hk_odd : Odd k := odd_of_dvd_odd_rrt hodd hk_dvd_n
  have hk_ge15 : 15 ≤ k := by
    have h15 : 15 * radical P.m ≤ k * radical P.m :=
      le_trans (fifteen_mul_radical_m_le n hodd hperf P).1 hm_eq.symm.le
    exact Nat.le_of_mul_le_mul_right h15 hrad_pos
  have hfact : ∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1 := by
    intro q hq
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply,
      radical_factorization_apply_rrt P.m q]
    simp only [hq, ↓reduceIte]
  have hk_not_prime : ∀ q : ℕ, q.Prime → k ≠ q := by
    intro q hq heq
    have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, heq ▸ hk_dvd_m, hm0⟩
    have hq_e : P.m.factorization q = 2 := by
      rw [hfact q hq_mem, heq, hq.factorization_self]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkq : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp hdvd)
      rw [hfact r hr, hkq, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hq_mem hq_e hrest
  have hk_sq : ∀ q : ℕ, q.Prime → k = q ^ 2 → 3 ∣ n ∧ q % 3 = 1 ∧ q ≠ 7 ∧ q ≠ 13 := by
    intro q hq heq
    have hq_dvd_m : q ∣ P.m := dvd_trans (dvd_pow_self q (by decide)) (heq ▸ hk_dvd_m)
    have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_m, hm0⟩
    have hq_e : P.m.factorization q = 3 := by
      rw [hfact q hq_mem, heq, hq.factorization_pow, Finsupp.single_eq_same]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkq : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow hdvd))
      rw [hfact r hr, hkq, zero_add]
    exact hagis_mcdaniel_cubic_three_dvd_and_cases n hodd hperf P hq_mem hq_e hrest
  exact ⟨hk_pos, hk_odd, hm_eq, hk_ge15, hfact, hk_not_prime, hk_sq⟩


/-- **[Block 1 — `T1` (100% `ℕ`)]** Exact minima of `k = P.m / rad(P.m)` (`15`, `21` if `5 ∤ m`,
`35` if `3 ∤ m`, `77` if `3 ∤ m ∧ 5 ∤ m`) and unconditional strengthening of the `5 ≤ P.α` regime:
`968877 * (radical n) ^ 2 ≤ n` (all `5 ≤ α`), `34453125 * (radical n) ^ 2 ≤ n` (`9 ≤ α`),
`¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n`, and `(radical n) ^ 8 < n ^ 5`. -/
theorem radical_m_quotient_and_alpha_ge_five_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (15 * radical P.m ≤ P.m) ∧
    (¬ (5 ∣ P.m) → 21 * radical P.m ≤ P.m) ∧
    (¬ (3 ∣ P.m) → 35 * radical P.m ≤ P.m) ∧
    (¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 * radical P.m ≤ P.m) ∧
    (5 ≤ P.α →
      968877 * (radical n) ^ 2 ≤ n ∧
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) ∧
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) ∧
      (radical n) ^ 8 < n ^ 5) := by
  have hprops := m_div_radical_properties_rrt hodd hperf P
  dsimp only at hprops
  rcases hprops with ⟨hk_pos, hk_odd, hm_eq, hk_ge15, _, hk_not_prime, hk_sq⟩
  set k := P.m / radical P.m
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_odd_m : k % 2 = 1 := Nat.odd_iff.mp hk_odd
  have hno5 : ¬ (5 ∣ P.m) → 21 ≤ k := by
    intro h5m
    by_contra hlt
    have hcases : k = 15 ∨ k = 17 ∨ k = 19 := by omega
    rcases hcases with h | h | h
    · exact h5m (dvd_trans (by decide : 5 ∣ 15) (h ▸ hk_dvd_m))
    · exact hk_not_prime 17 (by norm_num) h
    · exact hk_not_prime 19 (by norm_num) h
  have hno3 : ¬ (3 ∣ P.m) → 35 ≤ k := by
    intro h3m
    have h3nk : ¬ (3 ∣ k) := fun h ↦ h3m (dvd_trans h hk_dvd_m)
    have h3m' : k % 3 ≠ 0 := fun h ↦ h3nk (Nat.dvd_of_mod_eq_zero h)
    by_contra hlt
    have hcases : k = 17 ∨ k = 19 ∨ k = 23 ∨ k = 25 ∨ k = 29 ∨ k = 31 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact hk_not_prime 17 (by norm_num) h
    · exact hk_not_prime 19 (by norm_num) h
    · exact hk_not_prime 23 (by norm_num) h
    · have h5 := (hk_sq 5 (by norm_num) (by rw [h]; decide)).2.1
      omega
    · exact hk_not_prime 29 (by norm_num) h
    · exact hk_not_prime 31 (by norm_num) h
  have hno35 : ¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 ≤ k := by
    intro h3m h5m
    have h35 : 35 ≤ k := hno3 h3m
    have h3nk : ¬ (3 ∣ k) := fun h ↦ h3m (dvd_trans h hk_dvd_m)
    have h5nk : ¬ (5 ∣ k) := fun h ↦ h5m (dvd_trans h hk_dvd_m)
    have h3m' : k % 3 ≠ 0 := fun h ↦ h3nk (Nat.dvd_of_mod_eq_zero h)
    have h5m' : k % 5 ≠ 0 := fun h ↦ h5nk (Nat.dvd_of_mod_eq_zero h)
    by_contra hlt
    have hk_lt : k < 77 := by omega
    interval_cases k <;>
      first
      | omega
      | exact (hk_sq 7 (by norm_num) (by decide)).2.2.1 rfl
      | (refine hk_not_prime _ ?_ rfl; norm_num)
  refine ⟨(fifteen_mul_radical_m_le n hodd hperf P).1,
    fun h5 ↦ le_trans (Nat.mul_le_mul_right _ (hno5 h5)) hm_eq.le,
    fun h3 ↦ le_trans (Nat.mul_le_mul_right _ (hno3 h3)) hm_eq.le,
    fun h3 h5 ↦ le_trans (Nat.mul_le_mul_right _ (hno35 h3 h5)) hm_eq.le, ?_⟩
  intro hα5
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn_id : k ^ 2 * P.p ^ (P.α - 2) * (radical n) ^ 2 = n := by
    have hpow : P.p ^ (P.α - 2) * P.p ^ 2 = P.p ^ P.α := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ P.α)]
    calc
      k ^ 2 * P.p ^ (P.α - 2) * (radical n) ^ 2
        = (P.p ^ (P.α - 2) * P.p ^ 2) * (k * radical P.m) ^ 2 := by rw [hrad_eq]; ring
      _ = P.p ^ P.α * P.m ^ 2 := by rw [hpow, hm_eq]
      _ = n := P.hn_eq.symm
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h5_not_m_of_p5 : P.p = 5 → ¬ (5 ∣ P.m) := fun hp5eq h5m ↦ by
    have h5g : 5 ∣ Nat.gcd P.p P.m := Nat.dvd_gcd (by rw [hp5eq]) h5m
    rw [P.hcop.gcd_eq_one] at h5g
    exact absurd h5g (by decide)
  have hp13_of_ne5 : P.p ≠ 5 → 13 ≤ P.p := fun hne ↦ by
    have h4 := P.hp4
    by_contra hlt
    have h9 : P.p = 9 := by omega
    exact absurd (h9 ▸ P.hp_prime) (by norm_num)
  have hα9_bd : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := by
    intro hα9
    conv_rhs => rw [← hn_id]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hp5eq : P.p = 5
    · have hk21 : 21 ≤ k := hno5 (h5_not_m_of_p5 hp5eq)
      calc
        34453125 = 21 ^ 2 * 5 ^ 7 := by decide
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk21 2)
            (Nat.pow_le_pow_left hp5 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    · have hp13 : 13 ≤ P.p := hp13_of_ne5 hp5eq
      calc
        34453125 ≤ 15 ^ 2 * 13 ^ 7 := by norm_num
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk_ge15 2)
            (Nat.pow_le_pow_left hp13 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
  have h968877 : 968877 * (radical n) ^ 2 ≤ n := by
    by_cases hα9 : 9 ≤ P.α
    · exact le_trans (Nat.mul_le_mul_right _ (by decide : 968877 ≤ 34453125)) (hα9_bd hα9)
    · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
      have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hα_eq5]
      have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
      have hp13 : 13 ≤ P.p := hsr.2.2.2.2.1
      conv_rhs => rw [← hn_id, hα_eq5]
      refine Nat.mul_le_mul_right _ ?_
      by_cases h5n : 5 ∣ n
      · have hp7 : P.p % 7 = 1 := (hsr.2.2.2.2.2.2.1 h5n).1
        have hp29 : 29 ≤ P.p := by have := P.hp4; omega
        calc
          968877 ≤ 15 ^ 2 * 29 ^ 3 := by norm_num
          _ ≤ k ^ 2 * P.p ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hk_ge15 2)
              (Nat.pow_le_pow_left hp29 3)
      · have h5nm : ¬ (5 ∣ P.m) := fun h5m ↦ h5n (by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow h5m (by decide)) _)
        have hk21 : 21 ≤ k := hno5 h5nm
        calc
          968877 = 21 ^ 2 * 13 ^ 3 := by decide
          _ ≤ k ^ 2 * P.p ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hk21 2)
              (Nat.pow_le_pow_left hp13 3)
  have hno3_part : ¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n := by
    intro h3n
    have h3nm : ¬ (3 ∣ P.m) := fun h3m ↦ h3n (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
    have hα9 : 9 ≤ P.α := by
      by_contra hlt
      have hα_eq5 : P.α = 5 := by have := P.hα4; omega
      have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 (by rw [hα_eq5])
      exact h3n hsr.2.1
    refine ⟨hα9, ?_⟩
    conv_rhs => rw [← hn_id]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hp5eq : P.p = 5
    · have hk77 : 77 ≤ k := hno35 h3nm (h5_not_m_of_p5 hp5eq)
      calc
        463203125 = 77 ^ 2 * 5 ^ 7 := by decide
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk77 2)
            (Nat.pow_le_pow_left hp5 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    · have hp13 : 13 ≤ P.p := hp13_of_ne5 hp5eq
      have hk35 : 35 ≤ k := hno3 h3nm
      calc
        463203125 ≤ 35 ^ 2 * 13 ^ 7 := by norm_num
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk35 2)
            (Nat.pow_le_pow_left hp13 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
  have hrad8 : (radical n) ^ 8 < n ^ 5 := by
    have h1 : (radical n) ^ 2 < n := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      have : 1 * (radical n) ^ 2 < 968877 * (radical n) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hrad_pos 2)
      omega
    have h4 : ((radical n) ^ 2) ^ 4 < n ^ 4 := Nat.pow_lt_pow_left h1 (by decide)
    have hn4_le : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hperf.2 (by decide)
    calc
      (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
      _ < n ^ 4 := h4
      _ ≤ n ^ 5 := hn4_le
  exact ⟨h968877, hα9_bd, hno3_part, hrad8⟩

/-! ### Block 3 — Hagis–McDaniel cubic descent and regimes `2 ≤ e₀`, `H₂ ≥ 3`, `p² ≤ m` -/

private theorem m_pos_rrt3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_rrt3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf

private theorem odd_of_dvd_odd_rrt3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt3 hodd hqdvd

private theorem alpha_one_basic_eqs_rrt3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    change n = P.p ^ P.α * P.m ^ 2 at h
    rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_rrt3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_ge_quad_rrt3 {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * e)) := by
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : Finset.range 3 ⊆ Finset.range (2 * e + 1) :=
    Finset.range_mono (by omega)
  rw [sigma_one_prime_pow hr]
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
  have h3 : ∑ i ∈ Finset.range 3, r ^ i = r ^ 2 + r + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  omega

private theorem q_dvd_h_contra_rrt3 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_rrt3 hq_prime, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k :=
    le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos)
  have hadd : q ^ 3 + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ 3 + ((q - 1) * k - 1) = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right (dvd_pow_self q (by decide))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hqh _)
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      have hsub1 : (q - 1) * k - 1 + 1 = (q - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q - 1 + 1 = q := by omega
      calc
        ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
        _ = (q - 1) * k + k := by rw [hsub1]
        _ = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have hp_lt_q : P.p < q := by
    have hquad_lt : q ^ 2 + q + 1 < (2 * q - 1) * q := by
      have h1 : (2 * q - 1) * q + q = 2 * q ^ 2 := by
        calc (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = 2 * q * q := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    by_contra hle
    have h1 : (2 * q - 1) * q ≤ k * P.p := Nat.mul_le_mul (by omega) (Nat.le_of_not_lt hle)
    omega
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh
    omega
  omega

/-- **[Block 0]**: `3 * q ^ 2 * radical n ≤ P.p * P.m` for `v_q(m) = 3` via `no_odd_perfect_hagis_mcdaniel_cubic`. -/
theorem hagis_mcdaniel_cubic_three_mul_q_sq_rad_le {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he3 : P.m.factorization q = 3) :
    P.m / radical P.m ≠ q ^ 2 ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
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
  have hk_ne_q2 : k ≠ q ^ 2 := by
    intro heq
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkr : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp (hr_p.dvd_of_dvd_pow hdvd))
      rw [hfact r hr, hkr, zero_add]
    exact no_odd_perfect_hagis_mcdaniel_cubic n hodd hperf P q hq_mem he3 hrest
  have hq2_dvd_k : q ^ 2 ∣ k := by
    have hkq : k.factorization q = 2 := by have := hfact q hq_mem; omega
    exact (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hq2_dvd_k
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := odd_of_dvd_odd_rrt3 hodd (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ hk_ne_q2 (by rw [ht, h1, mul_one])
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q2_le : 3 * q ^ 2 ≤ k := by
    rw [ht, mul_comm (q ^ 2) t]
    exact Nat.mul_le_mul_right (q ^ 2) ht_ge3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  refine ⟨hk_ne_q2, ?_⟩
  calc
    3 * q ^ 2 * radical n = P.p * ((3 * q ^ 2) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q2_le)
    _ = P.p * P.m := by rw [hm_eq]

/-! ### Block 1 — Master Lemma `403 / 116467 / 1402843` (`v_q(m) = 1`) & contrapositive `P.m ≤ 14 * P.p` -/

/-- **[Block 1 — Thm 1]**: Unified chain `403 / 116467 / 1402843` for `α = 1, v_q(m) = 1`
via `kuhnel_omega_ge_six`. -/
theorem alpha_one_euler_gen_exp_one_index_and_ratio_bounds
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    403 * q ^ 2 ≤ P.index ∧
    403 * P.p ^ 2 < 3 * P.m ^ 2 ∧
    403 * P.p ^ 3 < 3 * n ∧
    116467 * P.p ^ 2 < 614 * P.m ^ 2 ∧
    116467 * P.p ^ 3 < 614 * n ∧
    1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
    1402843 * P.p ^ 3 < 7082 * n := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2) :=
    fun hqh ↦ q_dvd_h_contra_rrt3 hodd P hα1 hq_mem he1 hp_dvd_σq hqh
  have hq2_dvd_idx : q ^ 2 ∣ P.index :=
    ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
  set d' : ℕ := P.index / q ^ 2
  have hidx_eq : P.index = q ^ 2 * d' := (Nat.mul_div_cancel' hq2_dvd_idx).symm
  have hd'_pos : 0 < d' := by
    have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    rcases Nat.eq_zero_or_pos d' with h0 | hp
    · rw [h0, mul_zero] at hidx_eq; omega
    · exact hp
  have hq_ndvd_d' : ¬ (q ∣ d') := by
    intro hqd'
    have hq3_m2 : q ^ 3 ∣ P.m ^ 2 := by
      rw [hm2_eq, hidx_eq]
      exact dvd_mul_of_dvd_right (by rw [pow_succ]; exact mul_dvd_mul_left (q ^ 2) hqd') _
    have hle := (hq_prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)).mp hq3_m2
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he1] at hle
    omega
  set S : Finset ℕ := P.m.primeFactors.erase q
  have hσm_prod :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0), Nat.primeFactors_pow P.m (by decide)]
    have hcongr : ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (P.m ^ 2).factorization r) =
        ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r _ ↦ by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hcongr, ← Finset.mul_prod_erase P.m.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_σq : σ 1 (q ^ (2 * P.m.factorization q)) = P.p * k := by
    rw [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime]; exact hk
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hprod_eq : q ^ 2 * d' = k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hmul : P.p * (q ^ 2 * d') = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by
      calc
        P.p * (q ^ 2 * d') = P.p * P.index := by rw [← hidx_eq]
        _ = σ 1 (P.m ^ 2) := hσm_eq.symm
        _ = (P.p * k) * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by rw [hσm_prod, hk_σq]
        _ = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hσ_pos : ∀ r ∈ S, 0 < σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    rw [sigma_one_prime_pow hr_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set Sq : Finset ℕ := S.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  set T : Finset ℕ := S.filter (fun r ↦ ¬ (q ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  have hSq_card : Sq.card ≤ 2 := by
    have hprod_dvd : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' :=
      ⟨k, by rw [hprod_eq, mul_comm]⟩
    have hsum_le : Sq.card ≤ ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      have h1 : Sq.card ≤ ∑ r ∈ Sq, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact (hq_prime.dvd_iff_one_le_factorization (hσ_pos r (Finset.mem_filter.mp hr).1).ne').mp
          (Finset.mem_filter.mp hr).2
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))
    have hprod_fact : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q =
        ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q :=
      Nat.factorization_prod_apply fun r hr ↦ (hσ_pos r hr).ne'
    have hle_rhs : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q ≤
        (q ^ 2 * d').factorization q :=
      (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hσ_pos r hr).ne')
        (Nat.mul_pos (pow_pos hq_prime.pos 2) hd'_pos).ne').mpr hprod_dvd q
    have hrhs_eq : (q ^ 2 * d').factorization q = 2 := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos 2).ne' hd'_pos.ne', add_apply,
        hq_prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d', add_zero]
    omega
  have hS_card : 4 ≤ S.card := by
    have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hS_eq : S.card = P.m.primeFactors.card - 1 := Finset.card_erase_of_mem hq_mem
    unfold omega at hω6 hω_eq
    omega
  have hT_card : 2 ≤ T.card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    dsimp only [Sq, T] at hSq_card ⊢
    omega
  have hcop_k_q : Nat.Coprime k q := by
    have hcop_quad : Nat.Coprime (q ^ 2 + q + 1) q := by
      rw [← sigma_one_prime_sq_rrt3 hq_prime]
      exact (coprime_prime_sigma_one_prime_pow hq_prime 2).symm
    exact hcop_quad.coprime_dvd_left ⟨P.p, by rw [hk, mul_comm]⟩
  have hkT_dvd_d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ d' := by
    have hT_dvd_S : (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ S)
    have hkT_dvd_q2d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' := by
      rw [hprod_eq]; exact mul_dvd_mul_left k hT_dvd_S
    have hcop_T : Nat.Coprime (k * ∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) (q ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left hcop_k_q (Nat.Coprime.prod_left fun r hr ↦ ?_))
      exact (hq_prime.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2).symm
    exact hcop_T.dvd_of_dvd_mul_left hkT_dvd_q2d'
  obtain ⟨r₁, hr₁, r₂, hr₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hpair_sub : ({r₁, r₂} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hkpair_dvd : k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) ∣ d' := by
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hpair_sub
    rw [Finset.prod_pair hne12] at h1
    exact dvd_trans (mul_dvd_mul_left k h1) hkT_dvd_d'
  have hodd_ge3 : ∀ r ∈ T, 3 ≤ r ∧ Odd r ∧ r ≠ q := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_neq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hrm
    exact ⟨by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega, hr_odd, hr_neq⟩
  have hσ_ge_quad : ∀ r ∈ T, r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hf1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hrm)
    exact sigma_prime_pow_ge_quad_rrt3 hr_p hf1
  obtain ⟨hr₁3, hr₁_odd, hr₁_neq⟩ := hodd_ge3 r₁ hr₁
  obtain ⟨hr₂3, hr₂_odd, hr₂_neq⟩ := hodd_ge3 r₂ hr₂
  have h403_le_pair : 403 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
    have h1 : (3 ≤ r₁ ∧ 5 ≤ r₂) ∨ (5 ≤ r₁ ∧ 3 ≤ r₂) := by
      have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa : 13 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
    · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 13 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
  have hd'_ge_403k : 403 * k ≤ d' := by
    have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
    have hmul := Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)
    calc
      403 * k = k * 403 := by ring
      _ ≤ k * ((r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) := Nat.mul_le_mul_left k h403_le_pair
      _ ≤ k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) :=
          Nat.mul_le_mul_left k hmul
      _ ≤ d' := hle
  have hk_ge1 : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hd'_ge403 : 403 ≤ d' := le_trans (by omega : 403 ≤ 403 * k) hd'_ge_403k
  have hidx_ge : 403 * q ^ 2 ≤ P.index := by
    rw [hidx_eq, mul_comm (q ^ 2) d']
    exact Nat.mul_le_mul_right (q ^ 2) hd'_ge403
  have h1402843 : 1402843 * P.p ^ 2 < 7082 * P.m ^ 2 := by
    by_cases hk1 : k = 1
    · have hp_eq_quad : P.p = q ^ 2 + q + 1 := by rw [hk, hk1, mul_one]
      by_cases hq_eq3 : q = 3
      · have hp13 : P.p = 13 := by rw [hp_eq_quad, hq_eq3]; decide
        have hr₁5 : 5 ≤ r₁ := by have := Nat.odd_iff.mp hr₁_odd; omega
        have hr₂5 : 5 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
        have h1767_le : 1767 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
          have h1 : (5 ≤ r₁ ∧ 7 ≤ r₂) ∨ (7 ≤ r₁ ∧ 5 ≤ r₂) := by
            have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 57 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
          · have hqa : 57 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
        have hd'_1767 : 1767 ≤ d' := by
          have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
          rw [hk1, one_mul] at hle
          exact le_trans h1767_le (le_trans (Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)) hle)
        have hm2_ge : 111321 ≤ P.m ^ 2 := by
          have h1 : 2 * 111321 ≤ 2 * P.m ^ 2 := by
            calc
              2 * 111321 = (13 + 1) * (3 ^ 2 * 1767) := by norm_num
              _ ≤ (P.p + 1) * (q ^ 2 * d') := by
                  rw [hp13, hq_eq3]
                  exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left 9 hd'_1767)
              _ = (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1, ← hidx_eq]
              _ = 2 * P.m ^ 2 := by rw [hm2_eq]; ring
          omega
        rw [hp13]
        omega
      · have hq_mod4 : q % 4 = 3 := by
          have h1 := P.hp4
          rw [hp_eq_quad] at h1
          have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
          have hmod : (q ^ 2 + q + 1) % 4 = ((q % 4) ^ 2 + q % 4 + 1) % 4 := by
            have hsq : q ^ 2 % 4 = (q % 4) ^ 2 % 4 := Nat.pow_mod q 2 4
            calc
              (q ^ 2 + q + 1) % 4 = ((q ^ 2 + q) % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
              _ = ((q ^ 2 % 4 + q % 4) % 4 + 1 % 4) % 4 := by rw [Nat.add_mod (q ^ 2)]
              _ = (((q % 4) ^ 2 % 4 + (q % 4) % 4) % 4 + 1 % 4) % 4 := by rw [hsq, Nat.mod_eq_of_lt hlt]
              _ = (((q % 4) ^ 2 + q % 4) % 4 + 1 % 4) % 4 := by rw [← Nat.add_mod ((q % 4) ^ 2)]
              _ = ((q % 4) ^ 2 + q % 4 + 1) % 4 := (Nat.add_mod _ _ _).symm
          rw [hmod] at h1
          have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
          interval_cases h : q % 4 <;> omega
        have hq_mod3 : q % 3 = 2 := by
          have hq_nd3 : ¬ (3 ∣ q) := fun h3 ↦
            hq_eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp h3).symm
          have hq_m3_ne0 : q % 3 ≠ 0 := fun h0 ↦ hq_nd3 (Nat.dvd_of_mod_eq_zero h0)
          by_contra hne2
          have hq_m3 : q % 3 = 1 := by omega
          have h3_dvd_p : 3 ∣ P.p := by
            rw [hp_eq_quad]
            exact Nat.dvd_of_mod_eq_zero (by
              have hsq : q ^ 2 % 3 = (q % 3) ^ 2 % 3 := Nat.pow_mod q 2 3
              calc
                (q ^ 2 + q + 1) % 3 = ((q ^ 2 + q) % 3 + 1 % 3) % 3 := Nat.add_mod _ _ _
                _ = ((q ^ 2 % 3 + q % 3) % 3 + 1 % 3) % 3 := by rw [Nat.add_mod (q ^ 2)]
                _ = ((1 + 1) % 3 + 1 % 3) % 3 := by rw [hsq, hq_m3]; decide
                _ = 0 := by decide)
          have hp3 : P.p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3_dvd_p).symm
          have := P.hp4; omega
        have hq_ge59 : 59 ≤ q := by
          by_contra hlt59
          have hq_cases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
          rcases hq_cases with rfl | rfl | rfl | rfl
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · norm_num at hq_prime
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
        have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 := by
          rw [hp_eq_quad]
          have hq_sq : 59 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge59
          omega
        have hmul : 2 * (1402843 * P.p ^ 2) < 2 * (7082 * P.m ^ 2) := by
          calc
            2 * (1402843 * P.p ^ 2) = 403 * P.p * (2 * (3481 * P.p)) := by ring
            _ ≤ 403 * P.p * (2 * (3541 * q ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h3481)
            _ = 7082 * P.p * (403 * q ^ 2) := by ring
            _ < 7082 * (P.p + 1) * P.index := by
                calc
                  7082 * P.p * (403 * q ^ 2) < 7082 * (P.p + 1) * (403 * q ^ 2) :=
                      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by decide) (pow_pos hq_prime.pos 2))
                  _ ≤ 7082 * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hidx_ge
            _ = 7082 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (7082 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (7082 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
    · have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
      have hd'_1209 : 1209 ≤ d' := le_trans (by omega : 1209 ≤ 403 * k) hd'_ge_403k
      have hidx_1209 : 1209 * q ^ 2 ≤ P.index := by
        rw [hidx_eq, mul_comm (q ^ 2) d']
        exact Nat.mul_le_mul_right (q ^ 2) hd'_1209
      have h3p_lt : 3 * P.p < 2 * q ^ 2 := by
        have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        have h3p_le : 3 * P.p ≤ k * P.p := Nat.mul_le_mul_right P.p hk3
        have : k * P.p = q ^ 2 + q + 1 := by rw [mul_comm, ← hk]
        omega
      have h3627 : 3627 * P.p ^ 2 < 4 * P.m ^ 2 := by
        have hmul : 2 * (3627 * P.p ^ 2) < 2 * (4 * P.m ^ 2) := by
          calc
            2 * (3627 * P.p ^ 2) = 2 * 1209 * P.p * (3 * P.p) := by ring
            _ < 2 * 1209 * P.p * (2 * q ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h3p_lt (Nat.mul_pos (by decide) P.hp_prime.pos)
            _ = 4 * P.p * (1209 * q ^ 2) := by ring
            _ ≤ 4 * (P.p + 1) * P.index :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ P.p)) hidx_1209
            _ = 4 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (4 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (4 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : 4 * (1402843 * P.p ^ 2) < 4 * (7082 * P.m ^ 2) := by
        calc
          4 * (1402843 * P.p ^ 2) = (4 * 1402843) * P.p ^ 2 := by ring
          _ < (7082 * 3627) * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
          _ = 7082 * (3627 * P.p ^ 2) := by ring
          _ < 7082 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3627 (by norm_num)
          _ = 4 * (7082 * P.m ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  have h116467 : 116467 * P.p ^ 2 < 614 * P.m ^ 2 := by
    have hmul : 7082 * (116467 * P.p ^ 2) < 7082 * (614 * P.m ^ 2) := by
      calc
        7082 * (116467 * P.p ^ 2) = (7082 * 116467) * P.p ^ 2 := by ring
        _ < (614 * 1402843) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 614 * (1402843 * P.p ^ 2) := by ring
        _ < 614 * (7082 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h1402843 (by norm_num)
        _ = 7082 * (614 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h403 : 403 * P.p ^ 2 < 3 * P.m ^ 2 := by
    have hmul : 614 * (403 * P.p ^ 2) < 614 * (3 * P.m ^ 2) := by
      calc
        614 * (403 * P.p ^ 2) = (614 * 403) * P.p ^ 2 := by ring
        _ < (3 * 116467) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 3 * (116467 * P.p ^ 2) := by ring
        _ < 3 * (614 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h116467 (by decide)
        _ = 614 * (3 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hmul_p : ∀ A B : ℕ, A * P.p ^ 2 < B * P.m ^ 2 → A * P.p ^ 3 < B * n := fun A B h ↦ by
    calc
      A * P.p ^ 3 = (A * P.p ^ 2) * P.p := by ring
      _ < (B * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h P.hp_prime.pos
      _ = B * (P.p * P.m ^ 2) := by ring
      _ = B * n := by rw [← hn1]
  exact ⟨hidx_ge, h403, hmul_p _ _ h403, h116467, hmul_p _ _ h116467, h1402843, hmul_p _ _ h1402843⟩

/-- **[Block 1 — Thm 2]**: `P.m ≤ 14 * P.p` (and `2 * P.m ≤ 27 * P.p`) forces `2 ≤ P.m.factorization q`. -/
theorem alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q) ∧
    (2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have h14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q := by
    intro hle
    by_contra hlt
    have he1 : P.m.factorization q = 1 := by omega
    have hrat := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.1
    have hsq : P.m ^ 2 ≤ (14 * P.p) ^ 2 := Nat.pow_le_pow_left hle 2
    have hle2 : 7082 * P.m ^ 2 ≤ 7082 * (14 * P.p) ^ 2 := Nat.mul_le_mul_left 7082 hsq
    have hlt2 : 7082 * (14 * P.p) ^ 2 < 1402843 * P.p ^ 2 := by
      have : 7082 * 196 < 1402843 := by norm_num
      calc
        7082 * (14 * P.p) ^ 2 = (7082 * 196) * P.p ^ 2 := by ring
        _ < 1402843 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right this (pow_pos P.hp_prime.pos 2)
    omega
  exact ⟨h14, fun h27 ↦ h14 (by omega)⟩

/-! ### Block 2 — The 3 unconditional sub-`5/8` regimes in pure `ℕ` -/

private theorem pow_pred_mul_radical_le_rrt3 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem euler_prime_cube_lt_three_mul_rrt3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt3 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc
      (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem brauer_or_cubic_mul_rad_le_rrt3 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) :
    (P.m.factorization q = 2 → 3 * q * radical n ≤ P.p * P.m) ∧
    (P.m.factorization q = 3 → 3 * q ^ 2 * radical n ≤ P.p * P.m) := by
  refine ⟨?_, fun he3 ↦ (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hq_mem he3).2⟩
  intro he2
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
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
  have ht_odd : Odd t := odd_of_dvd_odd_rrt3 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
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
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q : 3 * q ≤ k := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht_ge3
  calc
    3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q)
    _ = P.p * P.m := by rw [hm_eq]

/-- **[Block 2 — Thm 3]**: Regime 1 (`2 ≤ v_q(m)`): `52488 * rad(n)^12 < n^7` and `3 ≤ v_q(m) → rad(n)^9 < n^5`. -/
theorem odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (he2 : 2 ≤ P.m.factorization q) :
    52488 * (radical n) ^ 12 < n ^ 7 ∧
    (3 ≤ P.m.factorization q → (radical n) ^ 9 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_rrt3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have h3q := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hq_mem).1 he_eq2
    have h2p_q4 : 2 * P.p < 3 * q ^ 4 := by simpa only [he_eq2] using h2p_lt
    have h54 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hmul : (3 * P.p) * (54 * (radical n) ^ 4) < (3 * P.p) * (P.p * n ^ 2) := by
        calc
          (3 * P.p) * (54 * (radical n) ^ 4) = (2 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (3 * q ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h2p_q4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 3 * (3 * q * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3q 4)
          _ = (3 * P.p) * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = (3 * P.p) * (P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
      have hmul : 3 * (52488 * (radical n) ^ 12) < 3 * n ^ 7 := by
        calc
          3 * (52488 * (radical n) ^ 12) = (54 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨h52488, fun h3 ↦ absurd h3 (by omega)⟩
  · by_cases he_eq3 : e = 3
    · have h3q2 := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hq_mem).2 he_eq3
      have h2p_q6 : 2 * P.p < 3 * q ^ 6 := by simpa only [he_eq3] using h2p_lt
      have h4p2 : 4 * P.p ^ 2 < 9 * (q ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h2p_q6 (by decide : 2 ≠ 0)
        calc
          4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
          _ < (3 * q ^ 6) ^ 2 := hsq
          _ = 9 * (q ^ 2) ^ 6 := by ring
      have h324 : 324 * (radical n) ^ 6 < P.p * n ^ 3 := by
        have hmul : (9 * P.p ^ 2) * (324 * (radical n) ^ 6) < (9 * P.p ^ 2) * (P.p * n ^ 3) := by
          calc
            (9 * P.p ^ 2) * (324 * (radical n) ^ 6) = (4 * P.p ^ 2) * (3 ^ 6 * (radical n) ^ 6) := by ring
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
          calc
            3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p * n ^ 3) ^ 3 := hcube
            _ = P.p ^ 3 * n ^ 9 := by ring
            _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
            _ = 3 * n ^ 10 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have hsq : ((radical n) ^ 9) ^ 2 < (n ^ 5) ^ 2 := by
          calc
            ((radical n) ^ 9) ^ 2 = (radical n) ^ 18 := by ring
            _ ≤ 11337408 * (radical n) ^ 18 := Nat.le_mul_of_pos_left _ (by decide)
            _ < n ^ 10 := h18
            _ = (n ^ 5) ^ 2 := by ring
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hsq := Nat.pow_lt_pow_left h18 (by decide : 2 ≠ 0)
        have hc : 52488 ^ 3 ≤ 11337408 ^ 2 * n := by
          have : 52488 ^ 3 ≤ 11337408 ^ 2 * 2 := by norm_num
          exact le_trans this (Nat.mul_le_mul_left _ (by omega : 2 ≤ n))
        have hcube : (52488 * (radical n) ^ 12) ^ 3 < (n ^ 7) ^ 3 := by
          have hmul : 11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3 < 11337408 ^ 2 * (n ^ 7) ^ 3 := by
            calc
              11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3
                = 52488 ^ 3 * (11337408 * (radical n) ^ 18) ^ 2 := by ring
              _ < 52488 ^ 3 * (n ^ 10) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 52488 ^ 3 * n ^ 20 := by ring
              _ ≤ (11337408 ^ 2 * n) * n ^ 20 := Nat.mul_le_mul_right _ hc
              _ = 11337408 ^ 2 * (n ^ 7) ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hcube
      exact ⟨h52488, fun _ ↦ h59⟩
    · have he4 : 4 ≤ e := by omega
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hq_mem
        calc
          q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p3 : 8 * P.p ^ 3 < 27 * (q ^ (e - 1)) ^ 8 := by
        have hcube := Nat.pow_lt_pow_left h2p_lt (by decide : 3 ≠ 0)
        have hle : q ^ (6 * e) ≤ q ^ (8 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
        calc
          8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ < (3 * q ^ (2 * e)) ^ 3 := hcube
          _ = 27 * q ^ (6 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 3 = 6 * e by ring]; ring
          _ ≤ 27 * q ^ (8 * (e - 1)) := Nat.mul_le_mul_left 27 hle
          _ = 27 * (q ^ (e - 1)) ^ 8 := by rw [mul_comm 8 (e - 1), pow_mul]
      have hrad8 : 8 * (radical n) ^ 8 < 27 * P.p * n ^ 4 := by
        have hmul : P.p ^ 3 * (8 * (radical n) ^ 8) < P.p ^ 3 * (27 * P.p * n ^ 4) := by
          calc
            P.p ^ 3 * (8 * (radical n) ^ 8) = (8 * P.p ^ 3) * (radical n) ^ 8 := by ring
            _ < (27 * (q ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
                Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos hrad_pos 8)
            _ = 27 * (q ^ (e - 1) * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_rad 8)
            _ = P.p ^ 3 * (27 * P.p * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p ^ 3 * (27 * P.p * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h24 : 512 * (radical n) ^ 24 < 59049 * n ^ 13 := by
        have hcube := Nat.pow_lt_pow_left hrad8 (by decide : 3 ≠ 0)
        calc
          512 * (radical n) ^ 24 = (8 * (radical n) ^ 8) ^ 3 := by ring
          _ < (27 * P.p * n ^ 4) ^ 3 := hcube
          _ = 19683 * P.p ^ 3 * n ^ 12 := by ring
          _ < 19683 * (3 * n) * n ^ 12 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 12)
          _ = 59049 * n ^ 13 := by ring
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hc : 52488 ^ 2 * 59049 ≤ 512 * n :=
          le_trans (by norm_num : 52488 ^ 2 * 59049 ≤ 512 * 10 ^ 17) (Nat.mul_le_mul_left 512 hn17)
        have hsq : (52488 * (radical n) ^ 12) ^ 2 < (n ^ 7) ^ 2 := by
          have hmul : 512 * (52488 * (radical n) ^ 12) ^ 2 < 512 * (n ^ 7) ^ 2 := by
            calc
              512 * (52488 * (radical n) ^ 12) ^ 2 = 52488 ^ 2 * (512 * (radical n) ^ 24) := by ring
              _ < 52488 ^ 2 * (59049 * n ^ 13) := Nat.mul_lt_mul_of_pos_left h24 (by positivity)
              _ = (52488 ^ 2 * 59049) * n ^ 13 := by ring
              _ ≤ (512 * n) * n ^ 13 := Nat.mul_le_mul_right _ hc
              _ = 512 * (n ^ 7) ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have h3 := Nat.pow_lt_pow_left h24 (by decide : 3 ≠ 0)
        have hc : 59049 ^ 3 ≤ 512 ^ 3 * n :=
          le_trans (by norm_num : 59049 ^ 3 ≤ 512 ^ 3 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have h8 : ((radical n) ^ 9) ^ 8 < (n ^ 5) ^ 8 := by
          have hmul : 512 ^ 3 * ((radical n) ^ 9) ^ 8 < 512 ^ 3 * (n ^ 5) ^ 8 := by
            calc
              512 ^ 3 * ((radical n) ^ 9) ^ 8 = (512 * (radical n) ^ 24) ^ 3 := by ring
              _ < (59049 * n ^ 13) ^ 3 := h3
              _ = 59049 ^ 3 * n ^ 39 := by ring
              _ ≤ (512 ^ 3 * n) * n ^ 39 := Nat.mul_le_mul_right _ hc
              _ = 512 ^ 3 * (n ^ 5) ^ 8 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) h8
      exact ⟨h52488, fun _ ↦ h59⟩

/-- **[Block 2 — Thm 4]**: Regime 2 (H2 `3 ≤ f`, ZERO `N_MIN`): `1020 * (radical n) ^ 18 < n ^ 11`. -/
theorem odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    1020 * (radical n) ^ 18 < n ^ 11 ∧ 935 * (radical n) ^ 18 < n ^ 11 ∧
    469 * (radical n) ^ 18 < n ^ 11 ∧ 161 * (radical n) ^ 18 < n ^ 11 := by
  have h1402843_p3 : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_rrt3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hr_mem
  set f : ℕ := P.m.factorization r
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have hσ_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hle : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd hσ_pos (by simpa only [he1, mul_one] using hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hq_prime hq_odd 2)
  have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
    have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
      rw [sigma_one_prime_pow hr_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hr_prime hr_odd (2 * f))
  have h8p_pow6 : 8 * P.p < 27 * (r ^ (f - 1)) ^ 6 := by
    have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
    have hle : r ^ (4 * f) ≤ r ^ (6 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
    calc
      8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
      _ = 3 * (2 * q) ^ 2 := by ring
      _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
      _ ≤ 27 * r ^ (6 * (f - 1)) := Nat.mul_le_mul_left 27 hle
      _ = 27 * (r ^ (f - 1)) ^ 6 := by rw [mul_comm 6 (f - 1), pow_mul]
  have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hr_mem
    calc
      r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hrad6 : 8 * (radical n) ^ 6 < 27 * P.p ^ 2 * n ^ 3 := by
    have hmul : P.p * (8 * (radical n) ^ 6) < P.p * (27 * P.p ^ 2 * n ^ 3) := by
      calc
        P.p * (8 * (radical n) ^ 6) = (8 * P.p) * (radical n) ^ 6 := by ring
        _ < (27 * (r ^ (f - 1)) ^ 6) * (radical n) ^ 6 :=
            Nat.mul_lt_mul_of_pos_right h8p_pow6 (pow_pos hrad_pos 6)
        _ = 27 * (r ^ (f - 1) * radical n) ^ 6 := by ring
        _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr_rad 6)
        _ = P.p * (27 * P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
        _ = P.p * (27 * P.p ^ 2 * n ^ 3) := by rw [← hn1]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h1020 : 1020 * (radical n) ^ 18 < n ^ 11 := by
    have hcube := Nat.pow_lt_pow_left hrad6 (by decide : 3 ≠ 0)
    have hp6 := Nat.pow_lt_pow_left h1402843_p3 (by decide : 2 ≠ 0)
    have hc : 1020 * (19683 * 7082 ^ 2) ≤ 512 * 1402843 ^ 2 := by norm_num
    have hmul : (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18) < (19683 * 7082 ^ 2) * n ^ 11 := by
      calc
        (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18)
          = (1020 * (19683 * 7082 ^ 2)) * (radical n) ^ 18 := by ring
        _ ≤ (512 * 1402843 ^ 2) * (radical n) ^ 18 := Nat.mul_le_mul_right _ hc
        _ = 1402843 ^ 2 * (8 * (radical n) ^ 6) ^ 3 := by ring
        _ < 1402843 ^ 2 * (27 * P.p ^ 2 * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
        _ = 19683 * (1402843 * P.p ^ 3) ^ 2 * n ^ 9 := by ring
        _ < 19683 * (7082 * n) ^ 2 * n ^ 9 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp6 (by decide)) (pow_pos hperf.2 9)
        _ = (19683 * 7082 ^ 2) * n ^ 11 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 935 ≤ 1020)) h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 469 ≤ 1020)) h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 161 ≤ 1020)) h1020⟩

/-- **[Block 2 — Thm 5]**: Regime 3 (`P.p ^ 2 ≤ P.m`, all `α`, ZERO `N_MIN`): `759375 * (radical n) ^ 5 < n ^ 3`. -/
theorem odd_perfect_radical_three_fifths_of_p_sq_le_m
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hp2_le : P.p ^ 2 ≤ P.m) :
    759375 * (radical n) ^ 5 < n ^ 3 := by
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
    have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
    calc
      225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
      _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
      _ ≤ P.p * n := h1
  have hp2_lt : P.p ^ 2 < P.m := by
    refine lt_of_le_of_ne hp2_le fun heq ↦ ?_
    have hp_dvd_m : P.p ∣ P.m := heq ▸ dvd_pow_self P.p (by decide)
    have h1 : P.p ∣ Nat.gcd P.p P.m := Nat.dvd_gcd dvd_rfl hp_dvd_m
    rw [P.hcop.gcd_eq_one] at h1
    exact P.hp_prime.not_dvd_one h1
  have hp5_lt_n : P.p ^ 5 < n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpow : P.p ≤ P.p ^ P.α := by
      simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
    have h4 : (P.p ^ 2) ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hp2_lt (by decide : 2 ≠ 0)
    calc
      P.p ^ 5 = P.p * (P.p ^ 2) ^ 2 := by ring
      _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left h4 P.hp_prime.pos
      _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hpow
      _ = n := P.hn_eq.symm
  have h5 := Nat.pow_le_pow_left h225 5
  have hsq : (759375 * (radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
    calc
      (759375 * (radical n) ^ 5) ^ 2 = (225 * (radical n) ^ 2) ^ 5 := by ring
      _ ≤ (P.p * n) ^ 5 := h5
      _ = P.p ^ 5 * n ^ 5 := by ring
      _ < n * n ^ 5 := Nat.mul_lt_mul_of_pos_right hp5_lt_n (pow_pos hperf.2 5)
      _ = (n ^ 3) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

end Strategy.Proofs
