module

public import Strategy.Proofs.RadicalRegimeOchemCore
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# `C2-B` Total Annihilation, `Φ₃²` Reciprocity, `v₁`-Square Exclusions & Master Unitary Escape (`RadicalRegimeC2BAnnihilation`)

Foundation engine (zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only)
for the unconditional odd-perfect radical bound `(radical n)^92 < n^55`:

1. **Block 1 (`c2_B_annihilation_exfalso`, `odd_perfect_case_C2_B_exfalso`)**:
   Total annihilation of Case `C2-B` (`r₁ ∣ (p + 1) / 2` and `r₂ ∣ (p + 1) / 2` for distinct
   odd primes `r₁ < r₂` with `q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1`, `p ∣ q^2 + q + 1`)
   with zero exceptions and no `p ≥ 101` hypothesis.
2. **Block 2 (`c2_r1_ge_17_of_p_ge_101`)**:
   Under `101 ≤ p`, proves `17 ≤ r₁ ∧ 73 ≤ q`.
3. **Block 3 (`phi3_sq_mutual_reciprocity_exfalso`)**:
   For odd primes `a, r`, `r ∣ a^2 + a + 1` and `a^2 ∣ r^2 + r + 1` is impossible.
4. **Block 4 (`odd_squarefree_sigma_sq_ne_prime_sq`, `sq_ndvd_sigma_v1_sq_of_gt_p`,
   `c2_r2_sq_ndvd_sigma_v1_sq`, `c2_r1_sq_ndvd_sigma_v1_sq`)**:
   Rules out `r^2 ∣ σ 1 (v₁^2)` for squarefree `v₁ ∣ P.m` with `v₁^2 ∣ h`.
5. **Block 5 (`proper_unitary_sigma_lt_p_mul_dB`, `closed_graph_exfalso_of_index_lt`,
   `closed_graph_exfalso_5/6/7`, `master_unitary_v1_escape_bound`)**:
   Proper unitary divisor bound `σ 1 (B^2) < P.p * d_B`, closed-graph exclusions for
   `5/6/7`-prime sets, and the master `V₁`-absorbing unitary escape inequality.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Local Arithmetic & Factorization Helpers -/

private theorem sigma_one_prime_sq_c2b {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_c2b {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem two_mul_sigma_prime_pow_lt_three_mul_c2b {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem prime_mod3_eq_one_of_dvd_quad_c2b {a b : ℕ} (ha : a.Prime) (ha3 : a ≠ 3)
    (hdvd : a ∣ b ^ 2 + b + 1) : a % 3 = 1 := by
  have hne0 : a % 3 ≠ 0 := fun h0 ↦
    ha3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hne2 : a % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two_v4 ha h2 b hdvd
  omega

private theorem three_dvd_quad_of_mod3_eq_one_c2b {r : ℕ} (hr1 : r % 3 = 1) :
    3 ∣ r ^ 2 + r + 1 := by
  have hmod : (r ^ 2 + r + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq, Nat.mul_mod, hr1]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem prime_dvd_quad_pair_split_c2b {q r₁ r₂ : ℕ} (hq : q.Prime) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q ∣ r₁ + r₂ + 1 ∨ q ∣ r₂ - r₁ := by
  have hdiff_eq : (r₂ ^ 2 + r₂ + 1) - (r₁ ^ 2 + r₁ + 1) = (r₂ - r₁) * (r₁ + r₂ + 1) := by
    zify [hlt.le, show r₁ ^ 2 + r₁ + 1 ≤ r₂ ^ 2 + r₂ + 1 by nlinarith]
    ring
  have hd_diff : q ∣ (r₂ - r₁) * (r₁ + r₂ + 1) := by
    rw [← hdiff_eq]
    exact Nat.dvd_sub hd2 hd1
  rcases hq.dvd_mul.mp hd_diff with hsub | hadd
  · exact Or.inr hsub
  · exact Or.inl hadd

private theorem prime_dvd_quad_pair_lt_two_r2_c2b {q r₁ r₂ : ℕ} (hq : q.Prime)
    (hr₁_odd : Odd r₁) (hr₂_odd : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q < 2 * r₂ := by
  rcases prime_dvd_quad_pair_split_c2b hq hlt hd1 hd2 with hadd | hsub
  · have hle : q ≤ r₁ + r₂ + 1 := Nat.le_of_dvd (by omega) hadd
    have := Nat.odd_iff.mp hr₁_odd
    have := Nat.odd_iff.mp hr₂_odd
    omega
  · have hle : q ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) hsub
    omega

/-! ### Block 1 — Total Annihilation of Case `C2-B` (Zero Exceptions) -/

/-- **[Total `C2-B` Annihilation — Pure Arithmetic Form]**:
For primes `p ≡ 1 [MOD 4]`, odd `q`, and odd `r₁ < r₂` (both distinct from `q`) satisfying
`p ∣ q^2 + q + 1`, `q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1`, we can NEVER have both
`r₁ ∣ (p + 1) / 2` and `r₂ ∣ (p + 1) / 2`. Zero exceptions, no `101 ≤ p` needed. -/
theorem c2_B_annihilation_exfalso
    {p q r₁ r₂ : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq_odd : Odd q)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁)
    (hr₂ : r₂.Prime) (hr₂_odd : Odd r₂)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hp_dvd : p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_h : r₁ ∣ (p + 1) / 2) (hr₂_h : r₂ ∣ (p + 1) / 2) : False := by
  have _ := hr₁_neq
  have _ := hr₂_neq
  have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_ge5 : 5 ≤ r₂ := by have := hr₂.two_le; have := Nat.odd_iff.mp hr₂_odd; omega
  have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
  have hcop_r : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁ hr₂).mpr hlt.ne
  have hr₁r₂_dvd : r₁ * r₂ ∣ (p + 1) / 2 := hcop_r.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
  obtain ⟨H, hH_eq⟩ := hr₁r₂_dvd
  have hH_pos : 1 ≤ H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0, mul_zero] at hH_eq
    omega
  have hp1_eq : p + 1 = 2 * r₁ * r₂ * H := by
    calc p + 1 = 2 * ((p + 1) / 2) := by omega
      _ = 2 * (r₁ * r₂ * H) := by rw [hH_eq]
      _ = 2 * r₁ * r₂ * H := by ring
  have hp_ge29 : 29 ≤ p := by
    have : 2 * 3 * 5 * 1 ≤ 2 * r₁ * r₂ * H := by
      have h1 : 3 * 5 ≤ r₁ * r₂ := Nat.mul_le_mul hr₁_ge3 hr₂_ge5
      nlinarith
    omega
  have hq_ne3 : q ≠ 3 := by
    intro hq3
    rw [hq3] at hp_dvd
    have hp_le13 : p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd
    omega
  have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2b hq hq_ne3 hd1
  obtain ⟨k, hk_eq⟩ := hp_dvd
  have hk_eq' : q ^ 2 + q + 1 = k * p := by linarith
  have h3_dvd_k : 3 ∣ k := by
    have h3q : 3 ∣ k * p := hk_eq' ▸ three_dvd_quad_of_mod3_eq_one_c2b hq_mod3
    rcases Nat.prime_three.dvd_mul.mp h3q with h3k | h3p
    · exact h3k
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
      omega
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hk_eq'; nlinarith
  have hk_ge3 : 3 ≤ k := Nat.le_of_dvd hk_pos h3_dvd_k
  have hq_ne7 : q ≠ 7 := by
    intro hq7
    rw [hq7] at hk_eq'
    have : 3 * 29 ≤ k * p := Nat.mul_le_mul hk_ge3 hp_ge29
    omega
  have hq_ne13 : q ≠ 13 := by
    intro hq13
    rw [hq13] at hk_eq'
    have hp_dvd183 : p ∣ 3 * 61 := ⟨k, by linarith⟩
    rcases hp.dvd_mul.mp hp_dvd183 with hp3 | hp61
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3; omega
    · have hp_eq61 : p = 61 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 61)).mp hp61
      rw [hp_eq61] at hr₁_h hr₂_h
      have h31p : Nat.Prime 31 := by norm_num
      have hr₁_31 : r₁ = 31 := (Nat.prime_dvd_prime_iff_eq hr₁ h31p).mp hr₁_h
      have hr₂_31 : r₂ = 31 := (Nat.prime_dvd_prime_iff_eq hr₂ h31p).mp hr₂_h
      omega
  have hq_ge19 : 19 ≤ q := by
    have hq_o := Nat.odd_iff.mp hq_odd
    have hq_t := hq.two_le
    omega
  have hr₁_ne3 : r₁ ≠ 3 := by
    intro hr3
    rw [hr3] at hd1
    have hq_le13 : q ≤ 13 := Nat.le_of_dvd (by decide) hd1
    omega
  have hr₁_ge5 : 5 ≤ r₁ := by
    have := Nat.odd_iff.mp hr₁_odd
    omega
  have hr₂_ge7 : 7 ≤ r₂ := by
    have := Nat.odd_iff.mp hr₂_odd
    omega
  have hp_ge69 : 69 ≤ p := by
    have h1 : 5 * 7 ≤ r₁ * r₂ := Nat.mul_le_mul hr₁_ge5 hr₂_ge7
    have h2 : 2 * 35 * 1 ≤ 2 * r₁ * r₂ * H := by nlinarith
    omega
  have hmaster : 2 * k * H * r₁ * r₂ = q ^ 2 + q + 1 + k := by
    calc 2 * k * H * r₁ * r₂ = k * (2 * r₁ * r₂ * H) := by ring
      _ = k * (p + 1) := by rw [← hp1_eq]
      _ = k * p + k := by ring
      _ = q ^ 2 + q + 1 + k := by rw [← hk_eq']
  rcases prime_dvd_quad_pair_split_c2b hq hlt hd1 hd2 with hadd | hsub
  · -- Case 1: `q ∣ r₁ + r₂ + 1`
    have hr₁r₂_ge1 : 1 ≤ r₁ * r₂ := by nlinarith
    have hq_dvd_prod : q ∣ r₁ * r₂ - 1 := by
      have hid : (r₁ ^ 2 + r₁ + 1) + (r₁ * r₂ - 1) = r₁ * (r₁ + r₂ + 1) := by
        zify [hr₁r₂_ge1]; ring
      exact (Nat.dvd_add_right hd1).mp (hid ▸ dvd_mul_of_dvd_right hadd r₁)
    have h2kH_ge : k + 1 + 2 ≤ 2 * k * H := by nlinarith
    have hq_dvd_diff : q ∣ 2 * k * H - (k + 1) := by
      have hid : 2 * k * H * (r₁ * r₂ - 1) + (2 * k * H - (k + 1)) = q * (q + 1) := by
        zify [hr₁r₂_ge1, show k + 1 ≤ 2 * k * H by omega]
        have hm_z : (2 : ℤ) * k * H * r₁ * r₂ = (q : ℤ) ^ 2 + q + 1 + k := by exact_mod_cast hmaster
        linarith
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hq_dvd_prod (2 * k * H))).mp
        (hid ▸ dvd_mul_right q (q + 1))
    have hq_le_diff : q ≤ 2 * k * H - (k + 1) := Nat.le_of_dvd (by omega) hq_dvd_diff
    have hq_lt_2kH : q < 2 * k * H := by omega
    have hq_le_sum : q ≤ r₁ + r₂ + 1 := Nat.le_of_dvd (by omega) hadd
    have hq1_le_2r₂ : q + 1 ≤ 2 * r₂ := by
      have := Nat.odd_iff.mp hr₁_odd
      have := Nat.odd_iff.mp hr₂_odd
      omega
    have h5q_le : 5 * (q + 1) ≤ 2 * r₁ * r₂ := by
      calc 5 * (q + 1) ≤ 5 * (2 * r₂) := Nat.mul_le_mul_left 5 hq1_le_2r₂
        _ = 2 * (5 * r₂) := by ring
        _ ≤ 2 * (r₁ * r₂) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r₂ hr₁_ge5)
        _ = 2 * r₁ * r₂ := by ring
    have h2k_le : 2 * k ≤ q ^ 2 + q + 1 := by
      have : 2 * k ≤ k * p := by nlinarith
      linarith
    have hcontra : 5 * q * (q + 1) < 3 * (q ^ 2 + q + 1) := by
      calc 5 * q * (q + 1) = q * (5 * (q + 1)) := by ring
        _ < (2 * k * H) * (5 * (q + 1)) := Nat.mul_lt_mul_of_pos_right hq_lt_2kH (by omega)
        _ ≤ (2 * k * H) * (2 * r₁ * r₂) := Nat.mul_le_mul_left _ h5q_le
        _ = 2 * (2 * k * H * r₁ * r₂) := by ring
        _ = 2 * (q ^ 2 + q + 1 + k) := by rw [hmaster]
        _ ≤ 3 * (q ^ 2 + q + 1) := by omega
    nlinarith
  · -- Case 2: `q ∣ r₂ - r₁`
    have h2_dvd_sub : 2 ∣ r₂ - r₁ := by
      have := Nat.odd_iff.mp hr₁_odd
      have := Nat.odd_iff.mp hr₂_odd
      omega
    have h2q_dvd_sub : 2 * q ∣ r₂ - r₁ :=
      hq_odd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2_dvd_sub hsub
    have h2q_le_sub : 2 * q ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) h2q_dvd_sub
    have h2q_lt_r₂ : 2 * q < r₂ := by omega
    set U : ℕ := 2 * k * H
    set V : ℕ := k + 1
    have hU_eq : U * r₁ * r₂ = q * (q + 1) + V := by
      rw [hmaster]; dsimp only [V]; ring
    have hq_dvd_UV : q ∣ U ^ 2 + U * V + V ^ 2 := by
      suffices hz : (q : ℤ) ∣ (U : ℤ) ^ 2 + (U : ℤ) * (V : ℤ) + (V : ℤ) ^ 2 by
        exact Int.ofNat_dvd.mp (by exact_mod_cast hz)
      have hd1_z : (q : ℤ) ∣ (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 := by exact_mod_cast hd1
      have hsub_z : (q : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := by
        obtain ⟨t, ht⟩ := hsub
        refine ⟨(t : ℤ), ?_⟩
        have : (r₂ : ℤ) - (r₁ : ℤ) = ((r₂ - r₁ : ℕ) : ℤ) := by omega
        rw [this, ht]; push_cast; ring
      have hUV_z : (q : ℤ) ∣ (U : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) - (V : ℤ) := by
        refine ⟨(q : ℤ) + 1, ?_⟩
        have h1 : (U : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) = (q : ℤ) * ((q : ℤ) + 1) + (V : ℤ) := by
          exact_mod_cast hU_eq
        linarith
      have hUr1_z : (q : ℤ) ∣ (U : ℤ) * (r₁ : ℤ) ^ 2 - (V : ℤ) := by
        have hid : (U : ℤ) * (r₁ : ℤ) ^ 2 - (V : ℤ) =
            ((U : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) - (V : ℤ)) -
              (U : ℤ) * (r₁ : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ)) := by ring
        rw [hid]
        exact dvd_sub hUV_z (dvd_mul_of_dvd_right hsub_z _)
      have hUVr_z : (q : ℤ) ∣ (U : ℤ) - (V : ℤ) * (r₁ : ℤ) := by
        have hid : (U : ℤ) - (V : ℤ) * (r₁ : ℤ) =
            (r₁ : ℤ) * ((U : ℤ) * (r₁ : ℤ) ^ 2 - (V : ℤ)) -
              (U : ℤ) * ((r₁ : ℤ) - 1) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hUr1_z _) (dvd_mul_of_dvd_right hd1_z _)
      have hid_fin : (U : ℤ) ^ 2 + (U : ℤ) * (V : ℤ) + (V : ℤ) ^ 2 =
          ((U : ℤ) + (V : ℤ) * (r₁ : ℤ) + (V : ℤ)) * ((U : ℤ) - (V : ℤ) * (r₁ : ℤ)) +
            (V : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) := by ring
      rw [hid_fin]
      exact dvd_add (dvd_mul_of_dvd_right hUVr_z _) (dvd_mul_of_dvd_right hd1_z _)
    have hq_le_UV : q ≤ U ^ 2 + U * V + V ^ 2 :=
      Nat.le_of_dvd (by dsimp only [U, V]; positivity) hq_dvd_UV
    have h3V_le_2U : 3 * V ≤ 2 * U := by
      dsimp only [U, V]; nlinarith
    have h9q_le_19U2 : 9 * q ≤ 19 * U ^ 2 := by
      calc 9 * q ≤ 9 * (U ^ 2 + U * V + V ^ 2) := Nat.mul_le_mul_left 9 hq_le_UV
        _ = 9 * U ^ 2 + 3 * U * (3 * V) + (3 * V) ^ 2 := by ring
        _ ≤ 9 * U ^ 2 + 3 * U * (2 * U) + (2 * U) ^ 2 := by nlinarith
        _ = 19 * U ^ 2 := by ring
    have h25q_le_31r1 : 25 * q ≤ 31 * r₁ ^ 2 := by
      have hq_le_r1 : q ≤ r₁ ^ 2 + r₁ + 1 := Nat.le_of_dvd (by positivity) hd1
      have h25r1 : 25 * (r₁ ^ 2 + r₁ + 1) ≤ 31 * r₁ ^ 2 := by nlinarith only [hr₁_ge5]
      omega
    have h69_k : 69 * (q ^ 2 + q + 1 + k) ≤ 70 * (q ^ 2 + q + 1) := by
      have : 69 * k ≤ k * p := by rw [mul_comm]; exact Nat.mul_le_mul_left k hp_ge69
      linarith
    have h361_q : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by nlinarith only [hq_ge19]
    have hU_r1_lt : 8303 * (U * r₁) < 4445 * q := by
      have hU_pos : 0 < U * r₁ := by dsimp only [U]; positivity
      have hmul : (6 * q) * (8303 * (U * r₁)) < (6 * q) * (4445 * q) := by
        calc (6 * q) * (8303 * (U * r₁))
            = 69 * 361 * (U * r₁ * (2 * q)) := by ring
          _ < 69 * 361 * (U * r₁ * r₂) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h2q_lt_r₂ hU_pos) (by decide)
          _ = 361 * (69 * (q ^ 2 + q + 1 + k)) := by
              have : U * r₁ * r₂ = q ^ 2 + q + 1 + k := by dsimp only [U]; exact hmaster
              rw [this]; ring
          _ ≤ 361 * (70 * (q ^ 2 + q + 1)) := Nat.mul_le_mul_left 361 h69_k
          _ = 70 * (361 * (q ^ 2 + q + 1)) := by ring
          _ ≤ 70 * (381 * q ^ 2) := Nat.mul_le_mul_left 70 h361_q
          _ = (6 * q) * (4445 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq : (8303 * (U * r₁)) ^ 2 < (4445 * q) ^ 2 :=
      Nat.pow_lt_pow_left hU_r1_lt (by decide)
    have hq_pos : 0 < q := hq.pos
    have hU2_lt : 8303 ^ 2 * 25 * U ^ 2 < 31 * 4445 ^ 2 * q := by
      have hmul : q * (8303 ^ 2 * 25 * U ^ 2) < q * (31 * 4445 ^ 2 * q) := by
        calc q * (8303 ^ 2 * 25 * U ^ 2)
            = 8303 ^ 2 * U ^ 2 * (25 * q) := by ring
          _ ≤ 8303 ^ 2 * U ^ 2 * (31 * r₁ ^ 2) := Nat.mul_le_mul_left _ h25q_le_31r1
          _ = 31 * (8303 * (U * r₁)) ^ 2 := by ring
          _ < 31 * (4445 * q) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = q * (31 * 4445 ^ 2 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : 8303 ^ 2 * 25 * 9 * q < 19 * 31 * 4445 ^ 2 * q := by
      calc 8303 ^ 2 * 25 * 9 * q = 8303 ^ 2 * 25 * (9 * q) := by ring
        _ ≤ 8303 ^ 2 * 25 * (19 * U ^ 2) := Nat.mul_le_mul_left _ h9q_le_19U2
        _ = 19 * (8303 ^ 2 * 25 * U ^ 2) := by ring
        _ < 19 * (31 * 4445 ^ 2 * q) := Nat.mul_lt_mul_of_pos_left hU2_lt (by decide)
        _ = 19 * 31 * 4445 ^ 2 * q := by ring
    have hcoef : 19 * 31 * 4445 ^ 2 ≤ 8303 ^ 2 * 25 * 9 := by norm_num
    have hcontra : 19 * 31 * 4445 ^ 2 * q ≤ 8303 ^ 2 * 25 * 9 * q :=
      Nat.mul_le_mul_right q hcoef
    omega

/-- **[Odd-Perfect `C2-B` Annihilation Wrapper]**:
Direct wrapper around `c2_B_annihilation_exfalso` for `OddPerfectParams n` with `P.α = 1`. -/
theorem odd_perfect_case_C2_B_exfalso
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_h : r₁ ∣ P.s * P.v ^ 2) (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) : False := by
  have _ := hperf
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c2b hq] at hp_dvd_σq
  have hh_eq : (P.p + 1) / 2 = P.s * P.v ^ 2 := by
    have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
    omega
  exact c2_B_annihilation_exfalso P.hp_prime P.hp4 hq hq_odd hr₁ hr₁_odd hr₂ hr₂_odd
    hr₁_neq hr₂_neq hlt hp_dvd hd1 hd2 (hh_eq ▸ hr₁_dvd_h) (hh_eq ▸ hr₂_dvd_h)

/-! ### Block 2 — Small-Prime Exclusion under `101 ≤ p` -/

/-- Under `101 ≤ p` (`p ≡ 1 [MOD 4]`), `p ∣ q^2 + q + 1`, and `q ∣ r₁^2 + r₁ + 1`,
every prime factor `q` satisfies `73 ≤ q` and every odd prime `r₁` satisfies `17 ≤ r₁`. -/
theorem c2_r1_ge_17_of_p_ge_101
    {p q r₁ : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp101 : 101 ≤ p)
    (hq : q.Prime) (hq_odd : Odd q)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁) (hr₁_neq : r₁ ≠ q)
    (hp_dvd : p ∣ q ^ 2 + q + 1) (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) :
    17 ≤ r₁ ∧ 73 ≤ q := by
  have _ := hr₁_neq
  have hq_ne3 : q ≠ 3 := by
    intro hq3
    rw [hq3] at hp_dvd
    have := Nat.le_of_dvd (by decide) hp_dvd
    omega
  have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2b hq hq_ne3 hd1
  have h3p_dvd : 3 * p ∣ q ^ 2 + q + 1 := by
    have hcop : Nat.Coprime 3 p :=
      (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    exact hcop.mul_dvd_of_dvd_of_dvd (three_dvd_quad_of_mod3_eq_one_c2b hq_mod3) hp_dvd
  have h303_le : 303 ≤ q ^ 2 + q + 1 := by
    have := Nat.le_of_dvd (by positivity) h3p_dvd
    omega
  have hq_ge19 : 19 ≤ q := by
    have hq_o := Nat.odd_iff.mp hq_odd
    have hq17 : 17 ≤ q := by nlinarith
    omega
  have hq_ge73 : 73 ≤ q := by
    by_contra hlt
    have hq_o := Nat.odd_iff.mp hq_odd
    have hq_cases : q = 19 ∨ q = 25 ∨ q = 31 ∨ q = 37 ∨ q = 43 ∨ q = 49 ∨
        q = 55 ∨ q = 61 ∨ q = 67 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp_d : p ∣ 3 * 127 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h3 | h127
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)).mp h127; omega
    · norm_num at hq
    · have hp_d : p ∣ 3 * 331 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h3 | h331
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 331)).mp h331; omega
    · have hp_d : p ∣ 3 * 7 * 67 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h21 | h67
      · have := Nat.le_of_dvd (by decide) h21; omega
      · have := Nat.le_of_dvd (by decide) h67; omega
    · have hp_d : p ∣ 3 * 631 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h3 | h631
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 631)).mp h631; omega
    · norm_num at hq
    · norm_num at hq
    · have hp_d : p ∣ 3 * 13 * 97 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h39 | h97
      · have := Nat.le_of_dvd (by decide) h39; omega
      · have := Nat.le_of_dvd (by decide) h97; omega
    · have hp_d : p ∣ 3 * 49 * 31 := by simpa using hp_dvd
      rcases hp.dvd_mul.mp hp_d with h147 | h31
      · rcases hp.dvd_mul.mp h147 with h3 | h49
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h49; omega
      · have := Nat.le_of_dvd (by decide) h31; omega
  have hr₁_ge17 : 17 ≤ r₁ := by
    by_contra hlt
    have hr₁_o := Nat.odd_iff.mp hr₁_odd
    have hr₁_2 := hr₁.two_le
    have hr₁_cases : r₁ = 3 ∨ r₁ = 5 ∨ r₁ = 7 ∨ r₁ = 9 ∨ r₁ = 11 ∨ r₁ = 13 ∨ r₁ = 15 := by omega
    rcases hr₁_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := Nat.le_of_dvd (by decide) hd1; omega
    · have := Nat.le_of_dvd (by decide) hd1; omega
    · have := Nat.le_of_dvd (by decide) hd1; omega
    · norm_num at hr₁
    · have hq_d : q ∣ 7 * 19 := by simpa using hd1
      rcases hq.dvd_mul.mp hq_d with h7 | h19
      · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) h19; omega
    · have hq_d : q ∣ 3 * 61 := by simpa using hd1
      rcases hq.dvd_mul.mp hq_d with h3 | h61
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h61; omega
    · norm_num at hr₁
  exact ⟨hr₁_ge17, hq_ge73⟩

/-! ### Block 3 — Quadratic-Square Mutual `Φ₃` Reciprocity Annihilation -/

private theorem phi3_sq_finite_check_lt66 :
    ∀ a : Fin 32, ∀ c : Fin 66,
      let A := 2 * a.1 + 3
      1 ≤ c.1 → c.1 ≤ A → (A ^ 2 + A + 1) % c.1 = 0 →
      (c.1 ^ 2 + (A + 1) * c.1 + (2 * A + 1)) % A ^ 2 ≠ 0 := by
  decide

/-- **[`Φ₃²` Mutual Reciprocity Annihilation]**:
For odd primes `a` and `r`, it is impossible that `r ∣ a^2 + a + 1` and `a^2 ∣ r^2 + r + 1`. -/
theorem phi3_sq_mutual_reciprocity_exfalso
    {a r : ℕ} (ha : a.Prime) (ha_odd : Odd a)
    (hr : r.Prime) (hr_odd : Odd r)
    (h1 : r ∣ a ^ 2 + a + 1) (h2 : a ^ 2 ∣ r ^ 2 + r + 1) : False := by
  have _ := hr_odd
  have ha3 : 3 ≤ a := by have := ha.two_le; have := Nat.odd_iff.mp ha_odd; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  obtain ⟨c, hc_eq⟩ := h1
  have hc_eq' : c * r = a ^ 2 + a + 1 := by linarith
  have hc_pos : 1 ≤ c := by
    by_contra h0; have hc0 : c = 0 := by omega
    rw [hc0, zero_mul] at hc_eq'; nlinarith
  have ha2_dvd_c : a ^ 2 ∣ c ^ 2 + (a + 1) * c + (2 * a + 1) := by
    have hmul : a ^ 2 ∣ c ^ 2 * (r ^ 2 + r + 1) := dvd_mul_of_dvd_right h2 (c ^ 2)
    have hsub : c ^ 2 * (r ^ 2 + r + 1) = (a ^ 2 + a + 1) ^ 2 + c * (a ^ 2 + a + 1) + c ^ 2 := by
      calc c ^ 2 * (r ^ 2 + r + 1) = (c * r) ^ 2 + c * (c * r) + c ^ 2 := by ring
        _ = (a ^ 2 + a + 1) ^ 2 + c * (a ^ 2 + a + 1) + c ^ 2 := by rw [hc_eq']
    have hsplit : (a ^ 2 + a + 1) ^ 2 + c * (a ^ 2 + a + 1) + c ^ 2 =
        a ^ 2 * (a ^ 2 + 2 * a + 3 + c) + (c ^ 2 + (a + 1) * c + (2 * a + 1)) := by ring
    rw [hsub, hsplit] at hmul
    exact (Nat.dvd_add_right (dvd_mul_right (a ^ 2) _)).mp hmul
  have ha2_le_c : a ^ 2 ≤ c ^ 2 + (a + 1) * c + (2 * a + 1) :=
    Nat.le_of_dvd (by positivity) ha2_dvd_c
  have h3a2_le : 3 * a ^ 2 ≤ r ^ 2 + r + 1 := by
    obtain ⟨m, hm_eq⟩ := h2
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm_eq; nlinarith
    have hrq_odd : Odd (r ^ 2 + r + 1) := by
      obtain ⟨u, rfl⟩ := hr_odd; exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
    have hm_odd : Odd m := odd_of_dvd_odd_oc hrq_odd ⟨a ^ 2, by linarith⟩
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, mul_one] at hm_eq
      have hlt1 : r ^ 2 < a ^ 2 := by nlinarith
      have hlt2 : a ^ 2 < (r + 1) ^ 2 := by nlinarith
      have hr_lt : r < a := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le a) hlt1
      have ha_lt : a < r + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le (r + 1)) hlt2
      omega
    have hm_ge3 : 3 ≤ m := by obtain ⟨u, hu⟩ := hm_odd; omega
    calc 3 * a ^ 2 = a ^ 2 * 3 := by ring
      _ ≤ a ^ 2 * m := Nat.mul_le_mul_left (a ^ 2) hm_ge3
      _ = r ^ 2 + r + 1 := hm_eq.symm
  by_cases ha66 : 66 ≤ a
  · by_cases h5c : 5 * c ≤ 3 * a
    · have h25 : 25 * a ^ 2 ≤ 24 * a ^ 2 + 65 * a + 25 := by
        calc 25 * a ^ 2 ≤ 25 * (c ^ 2 + (a + 1) * c + (2 * a + 1)) :=
              Nat.mul_le_mul_left 25 ha2_le_c
          _ = (5 * c) ^ 2 + 5 * (a + 1) * (5 * c) + 50 * a + 25 := by ring
          _ ≤ (3 * a) ^ 2 + 5 * (a + 1) * (3 * a) + 50 * a + 25 := by nlinarith
          _ = 24 * a ^ 2 + 65 * a + 25 := by ring
      nlinarith only [h25, ha66]
    · have h3a_lt_5c : 3 * a < 5 * c := by omega
      have h3ar_lt : 3 * a * r < 5 * (a ^ 2 + a + 1) := by
        calc 3 * a * r < 5 * c * r := Nat.mul_lt_mul_of_pos_right h3a_lt_5c hr.pos
          _ = 5 * (c * r) := by ring
          _ = 5 * (a ^ 2 + a + 1) := by rw [hc_eq']
      have h27 : 27 * a ^ 4 < 25 * (a ^ 2 + a + 1) ^ 2 + 15 * a * (a ^ 2 + a + 1) + 9 * a ^ 2 := by
        have hsq : (3 * a * r) ^ 2 < (5 * (a ^ 2 + a + 1)) ^ 2 :=
          Nat.pow_lt_pow_left h3ar_lt (by decide)
        calc 27 * a ^ 4 = 9 * a ^ 2 * (3 * a ^ 2) := by ring
          _ ≤ 9 * a ^ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left _ h3a2_le
          _ = (3 * a * r) ^ 2 + 3 * a * (3 * a * r) + 9 * a ^ 2 := by ring
          _ < (5 * (a ^ 2 + a + 1)) ^ 2 + 3 * a * (5 * (a ^ 2 + a + 1)) + 9 * a ^ 2 := by
              have hlin : 3 * a * (3 * a * r) < 3 * a * (5 * (a ^ 2 + a + 1)) :=
                Nat.mul_lt_mul_of_pos_left h3ar_lt (by omega)
              omega
          _ = 25 * (a ^ 2 + a + 1) ^ 2 + 15 * a * (a ^ 2 + a + 1) + 9 * a ^ 2 := by ring
      have hgap : 25 * (a ^ 2 + a + 1) ^ 2 + 15 * a * (a ^ 2 + a + 1) + 9 * a ^ 2 ≤ 27 * a ^ 4 := by
        have h2a : 65 * a ^ 3 + 99 * a ^ 2 + 65 * a + 25 ≤ 2 * a ^ 4 := by
          have ha2 : 66 * a ≤ a ^ 2 := by nlinarith only [ha66]
          have ha3 : 66 * a ^ 2 ≤ a ^ 3 := by nlinarith only [ha66, ha2]
          have ha4 : 66 * a ^ 3 ≤ a ^ 4 := by nlinarith only [ha66, ha3]
          nlinarith only [ha66, ha2, ha3, ha4]
        linarith
      omega
  · -- Finite check for odd `3 ≤ a < 66`
    have ha_lt_r : a < r := by
      by_contra hle
      have : r ^ 2 + r + 1 ≤ a ^ 2 + a + 1 := by nlinarith
      nlinarith only [this, h3a2_le, ha3]
    have hc_le_a : c ≤ a := by
      have hmul : c * (a + 1) < (a + 1) * (a + 1) := by
        calc c * (a + 1) ≤ c * r := Nat.mul_le_mul_left c ha_lt_r
          _ = a ^ 2 + a + 1 := hc_eq'
          _ < (a + 1) * (a + 1) := by nlinarith
      have : c < a + 1 := Nat.lt_of_mul_lt_mul_right hmul
      omega
    obtain ⟨u, hu⟩ := ha_odd
    have hu_lt : u - 1 < 32 := by omega
    have hA_eq : 2 * (u - 1) + 3 = a := by omega
    have hc_lt66 : c < 66 := by omega
    have hmod1 : (a ^ 2 + a + 1) % c = 0 := Nat.mod_eq_zero_of_dvd ⟨r, hc_eq'.symm⟩
    have hmod2 : (c ^ 2 + (a + 1) * c + (2 * a + 1)) % a ^ 2 = 0 :=
      Nat.mod_eq_zero_of_dvd ha2_dvd_c
    have hchk := phi3_sq_finite_check_lt66 ⟨u - 1, hu_lt⟩ ⟨c, hc_lt66⟩
    dsimp only at hchk
    rw [hA_eq] at hchk
    exact hchk hc_pos hc_le_a hmod1 hmod2

/-! ### Block 4 — Squarefree `σ(v₁²)` Prime-Square Exclusion & `C2` `r₂²`/`r₁²` Non-Divisibility -/

private theorem sigma_one_sq_eq_prod_of_squarefree_c2b {v : ℕ} (hv : Squarefree v) :
    σ 1 (v ^ 2) = ∏ x ∈ v.primeFactors, (x ^ 2 + x + 1) := by
  have hv0 : v ≠ 0 := hv.ne_zero
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hv0), Nat.primeFactors_pow v (by decide)]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx
  have hle1 : v.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hv0).mp hv x
  have hge1 : 1 ≤ v.factorization x :=
    (hx_p.dvd_iff_one_le_factorization hv0).mp (Nat.dvd_of_mem_primeFactors hx)
  have hfac1 : v.factorization x = 1 := by omega
  rw [Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul, hfac1, mul_one]
  exact sigma_one_prime_sq_c2b hx_p

/-- For every squarefree `v`, `σ 1 (v ^ 2)` is odd. -/
theorem odd_sigma_one_sq_of_squarefree {v : ℕ} (hv : Squarefree v) :
    Odd (σ 1 (v ^ 2)) := by
  rw [sigma_one_sq_eq_prod_of_squarefree_c2b hv]
  induction v.primeFactors using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact odd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_odd : Odd (a ^ 2 + a + 1) := by
      rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
      · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
    exact ha_odd.mul ih

/-- For every squarefree `v` and every prime `r`, `σ 1 (v ^ 2) ≠ r ^ 2`. -/
theorem odd_squarefree_sigma_sq_ne_prime_sq {v r : ℕ} (hv : Squarefree v) (hr : r.Prime) :
    σ 1 (v ^ 2) ≠ r ^ 2 := by
  intro heq
  rw [sigma_one_sq_eq_prod_of_squarefree_c2b hv] at heq
  set S := v.primeFactors
  have hS_prime : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors hx
  by_cases h0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hSe, Finset.prod_empty] at heq
    have := hr.two_le; nlinarith
  · by_cases h1 : S.card = 1
    · obtain ⟨x, hSx⟩ := Finset.card_eq_one.mp h1
      have hx_p : x.Prime := hS_prime x (hSx ▸ Finset.mem_singleton_self x)
      rw [hSx, Finset.prod_singleton] at heq
      have hx1 : 1 ≤ x := hx_p.pos
      have hlt1 : x ^ 2 < r ^ 2 := by nlinarith
      have hlt2 : r ^ 2 < (x + 1) ^ 2 := by nlinarith
      have hxr : x < r := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le r) hlt1
      have hrx : r < x + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le (x + 1)) hlt2
      omega
    · by_cases h2 : S.card = 2
      · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
        have hx_p : x.Prime := hS_prime x (hSxy ▸ Finset.mem_insert_self x {y})
        have hy_p : y.Prime := hS_prime y (hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rw [hSxy, Finset.prod_pair hxy] at heq
        have hfx_gt1 : 1 < x ^ 2 + x + 1 := by have := hx_p.two_le; nlinarith
        have hfy_gt1 : 1 < y ^ 2 + y + 1 := by have := hy_p.two_le; nlinarith
        have hfx_dvd : x ^ 2 + x + 1 ∣ r ^ 2 := ⟨y ^ 2 + y + 1, heq.symm⟩
        obtain ⟨k, hk_le, hfx_eq⟩ := (Nat.dvd_prime_pow hr).mp hfx_dvd
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · rw [pow_zero] at hfx_eq; omega
        · rw [pow_one] at hfx_eq
          have hfy_eq : y ^ 2 + y + 1 = r := by
            rw [hfx_eq, show r ^ 2 = r * r by ring] at heq
            exact Nat.eq_of_mul_eq_mul_left hr.pos heq
          have heq_xy : x ^ 2 + x + 1 = y ^ 2 + y + 1 := by omega
          rcases lt_trichotomy x y with hlt | heq' | hgt
          · have : x ^ 2 + x + 1 < y ^ 2 + y + 1 := by nlinarith
            omega
          · exact hxy heq'
          · have : y ^ 2 + y + 1 < x ^ 2 + x + 1 := by nlinarith
            omega
        · rw [hfx_eq] at heq
          have hfy1 : y ^ 2 + y + 1 = 1 :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (by simpa only [mul_one] using heq)
          omega
      · have h3 : 3 ≤ S.card := by omega
        have hle_each : ∀ x ∈ S, r ≤ x ^ 2 + x + 1 := by
          intro x hx
          have hx_p : x.Prime := hS_prime x hx
          have hgt1 : 1 < x ^ 2 + x + 1 := by have := hx_p.two_le; nlinarith
          have hdvd : x ^ 2 + x + 1 ∣ r ^ 2 := by
            rw [← heq]
            exact Finset.dvd_prod_of_mem (fun z ↦ z ^ 2 + z + 1) hx
          obtain ⟨k, _, hfx_eq⟩ := (Nat.dvd_prime_pow hr).mp hdvd
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this, pow_zero] at hfx_eq; omega
          rw [hfx_eq]
          simpa only [pow_one] using Nat.pow_le_pow_right hr.pos hk1
        have hpow_le : r ^ 3 ≤ r ^ 2 := by
          calc r ^ 3 ≤ r ^ S.card := Nat.pow_le_pow_right hr.pos h3
            _ = ∏ _x ∈ S, r := by rw [Finset.prod_const]
            _ ≤ ∏ x ∈ S, (x ^ 2 + x + 1) := Finset.prod_le_prod hle_each
            _ = r ^ 2 := heq
        have hr2 : 2 ≤ r := hr.two_le
        have : r ^ 2 * r ≤ r ^ 2 * 1 := by simpa only [pow_succ, mul_one] using hpow_le
        have : r ≤ 1 := Nat.le_of_mul_le_mul_left this (pow_pos hr.pos 2)
        omega

/-- If `v` is squarefree, `r` is prime, and `r^2 ∣ σ 1 (v^2)`, then `3 * r^2 ≤ σ 1 (v^2)`. -/
theorem three_mul_prime_sq_le_sigma_sq_of_dvd {v r : ℕ} (hv : Squarefree v) (hr : r.Prime)
    (hdvd : r ^ 2 ∣ σ 1 (v ^ 2)) : 3 * r ^ 2 ≤ σ 1 (v ^ 2) := by
  obtain ⟨c, hc⟩ := hdvd
  have hσ_pos : 0 < σ 1 (v ^ 2) := by
    rw [sigma_one_sq_eq_prod_of_squarefree_c2b hv]
    exact Finset.prod_pos fun x _ ↦ by positivity
  have hc_pos : 1 ≤ c := by
    by_contra h0; have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc; omega
  have hc_ne1 : c ≠ 1 := by
    intro hc1; rw [hc1, mul_one] at hc
    exact odd_squarefree_sigma_sq_ne_prime_sq hv hr hc
  have hc_odd : Odd c :=
    odd_of_dvd_odd_oc (odd_sigma_one_sq_of_squarefree hv) ⟨r ^ 2, by linarith⟩
  have hc_ge3 : 3 ≤ c := by obtain ⟨u, hu⟩ := hc_odd; omega
  calc 3 * r ^ 2 = r ^ 2 * 3 := by ring
    _ ≤ r ^ 2 * c := Nat.mul_le_mul_left (r ^ 2) hc_ge3
    _ = σ 1 (v ^ 2) := hc.symm

/-- General exclusion of `x ^ 2 ∣ σ 1 (v₁ ^ 2)` when `s₁ * v₁ ^ 2 ≤ h` and `P.p ≤ s₁ * x ^ 2`. -/
theorem sq_ndvd_sigma_v1_sq_of_gt_p
    {n v₁ s₁ x : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv₁_pos : 0 < v₁) (hv₁_dvd : v₁ ∣ P.m) (hv₁_lt : v₁ < P.m)
    (hs1_pos : 0 < s₁) (hs1_le : s₁ * v₁ ^ 2 ≤ P.s * P.v ^ 2)
    (hx_ge : P.p ≤ s₁ * x ^ 2) :
    ¬ (x ^ 2 ∣ σ 1 (v₁ ^ 2)) := by
  intro hdvd
  have hσ_pos : 0 < σ 1 (v₁ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hv₁_pos.ne')⟩
  have hle : x ^ 2 ≤ σ 1 (v₁ ^ 2) := Nat.le_of_dvd hσ_pos hdvd
  have hlt : s₁ * σ 1 (v₁ ^ 2) < P.p :=
    sigma_div_sq_lt_p_of_sq_dvd_h P hα1 hv₁_pos hv₁_dvd hv₁_lt hs1_le
  have hmul : s₁ * x ^ 2 ≤ s₁ * σ 1 (v₁ ^ 2) := Nat.mul_le_mul_left s₁ hle
  have _ := hs1_pos
  omega

/-- Sharp prime-square exclusion for squarefree `v₁`: `P.p ≤ 3 * s₁ * r ^ 2` rules out
`r ^ 2 ∣ σ 1 (v₁ ^ 2)`. -/
theorem prime_sq_ndvd_sigma_v1_sq_of_three_mul_ge_p
    {n v₁ s₁ r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv₁_sf : Squarefree v₁) (hv₁_dvd : v₁ ∣ P.m) (hv₁_lt : v₁ < P.m)
    (hs1_pos : 0 < s₁) (hs1_le : s₁ * v₁ ^ 2 ≤ P.s * P.v ^ 2)
    (hr : r.Prime) (hr_ge : P.p ≤ 3 * s₁ * r ^ 2) :
    ¬ (r ^ 2 ∣ σ 1 (v₁ ^ 2)) := by
  intro hdvd
  have h3r2 : 3 * r ^ 2 ≤ σ 1 (v₁ ^ 2) :=
    three_mul_prime_sq_le_sigma_sq_of_dvd hv₁_sf hr hdvd
  have hlt : s₁ * σ 1 (v₁ ^ 2) < P.p :=
    sigma_div_sq_lt_p_of_sq_dvd_h P hα1 (Nat.pos_of_ne_zero hv₁_sf.ne_zero) hv₁_dvd hv₁_lt hs1_le
  have hmul : 3 * s₁ * r ^ 2 ≤ s₁ * σ 1 (v₁ ^ 2) := by
    calc 3 * s₁ * r ^ 2 = s₁ * (3 * r ^ 2) := by ring
      _ ≤ s₁ * σ 1 (v₁ ^ 2) := Nat.mul_le_mul_left s₁ h3r2
  have _ := hs1_pos
  omega

private theorem odd_perfect_squarefree_lt_m_c2b
    {n v : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hv : Squarefree v) (hdvd : v ∣ P.m) :
    v < P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hv0 : v ≠ 0 := hv.ne_zero
  have hv_dvd_rad : v ∣ radical P.m := by
    have hsub : v.primeFactors ⊆ P.m.primeFactors := Nat.primeFactors_mono hdvd hm0
    have hv_eq : v = ∏ x ∈ v.primeFactors, x := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv0]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hle1 : v.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hv0).mp hv x
      have hge1 : 1 ≤ v.factorization x :=
        (hx_p.dvd_iff_one_le_factorization hv0).mp (Nat.dvd_of_mem_primeFactors hx)
      have h1 : v.factorization x = 1 := by omega
      rw [h1, pow_one]
    rw [hv_eq]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hv_le_rad : v ≤ radical P.m := Nat.le_of_dvd (radical_dvd_self hm0).2 hv_dvd_rad
  have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm0).2
  omega

/-- **[`C2` `r₂² ∤ σ(v₁²)` — Unconditional]**:
In Case `C2`, for any squarefree `v₁ ∣ P.m` with `v₁ ^ 2 ∣ P.s * P.v ^ 2`, we have
`P.p < 3 * r₂ ^ 2` and therefore `¬ (r₂ ^ 2 ∣ σ 1 (v₁ ^ 2))`. -/
theorem c2_r2_sq_ndvd_sigma_v1_sq
    {n q r₁ r₂ v₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hq_odd : Odd q) (hp_dvd : P.p ∣ q ^ 2 + q + 1)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁) (hr₂ : r₂.Prime) (hr₂_odd : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hv₁_sf : Squarefree v₁) (hv₁_dvd : v₁ ∣ P.m) (hv₁_h : v₁ ^ 2 ∣ P.s * P.v ^ 2) :
    ¬ (r₂ ^ 2 ∣ σ 1 (v₁ ^ 2)) := by
  have _ := hq_odd
  have _ := hr₁
  have hv₁_lt : v₁ < P.m := odd_perfect_squarefree_lt_m_c2b hodd hperf P hv₁_sf hv₁_dvd
  have hv₁_le : 1 * v₁ ^ 2 ≤ P.s * P.v ^ 2 := by
    rw [one_mul]
    exact Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hv₁_h
  have hp_le : P.p ≤ 3 * 1 * r₂ ^ 2 := by
    by_cases hq3 : q = 3
    · rw [hq3] at hp_dvd
      have hp_le13 : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd
      have hr₂_ge5 : 5 ≤ r₂ := by
        have := hr₁.two_le; have := Nat.odd_iff.mp hr₁_odd
        have := Nat.odd_iff.mp hr₂_odd; omega
      nlinarith
    · have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2b hq hq3 hd1
      have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
      have h3p_dvd : 3 * P.p ∣ q ^ 2 + q + 1 :=
        ((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd
          (three_dvd_quad_of_mod3_eq_one_c2b hq_mod3) hp_dvd
      have h3p_le : 3 * P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) h3p_dvd
      have hq_lt : q < 2 * r₂ :=
        prime_dvd_quad_pair_lt_two_r2_c2b hq hr₁_odd hr₂_odd hlt hd1 hd2
      have hq_le : q + 1 ≤ 2 * r₂ := hq_lt
      have hr₂_pos : 1 ≤ r₂ := hr₂.pos
      nlinarith
  exact prime_sq_ndvd_sigma_v1_sq_of_three_mul_ge_p P hα1 hv₁_sf hv₁_dvd hv₁_lt
    (by decide) hv₁_le hr₂ hp_le

/-- **[`C2` `r₁² ∤ σ(v₁²)` when `r₂ ∣ h`]**:
In Case `C2` with `r₂ ∣ P.s * P.v ^ 2`, for any squarefree `v₁ ∣ P.m` with `v₁ ^ 2 ∣ P.s * P.v ^ 2`,
we have `¬ (r₁ ^ 2 ∣ σ 1 (v₁ ^ 2))`. -/
theorem c2_r1_sq_ndvd_sigma_v1_sq
    {n q r₁ r₂ v₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hq_odd : Odd q) (hp_dvd : P.p ∣ q ^ 2 + q + 1)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁) (hr₂ : r₂.Prime) (hr₂_odd : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2)
    (hv₁_sf : Squarefree v₁) (hv₁_dvd : v₁ ∣ P.m) (hv₁_h : v₁ ^ 2 ∣ P.s * P.v ^ 2) :
    ¬ (r₁ ^ 2 ∣ σ 1 (v₁ ^ 2)) := by
  have hv₁_lt : v₁ < P.m := odd_perfect_squarefree_lt_m_c2b hodd hperf P hv₁_sf hv₁_dvd
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_ge5 : 5 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
  by_cases hq3 : q = 3
  · rw [hq3] at hp_dvd
    have hp_le13 : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd
    have hv₁_le : 1 * v₁ ^ 2 ≤ P.s * P.v ^ 2 := by rw [one_mul]; exact Nat.le_of_dvd hh_pos hv₁_h
    have hp_le : P.p ≤ 3 * 1 * r₁ ^ 2 := by nlinarith
    exact prime_sq_ndvd_sigma_v1_sq_of_three_mul_ge_p P hα1 hv₁_sf hv₁_dvd hv₁_lt
      (by decide) hv₁_le hr₁ hp_le
  · have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2b hq hq3 hd1
    have hq_ge7 : 7 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
    obtain ⟨k, hk_eq⟩ := hp_dvd
    obtain ⟨B₂, hB₂_eq⟩ := hd2
    have hr₂_sq_ndvd_h : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2) := by
      intro hr₂_sq
      have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
      have h2r2 : 2 * r₂ ^ 2 ∣ P.p + 1 := by
        rw [hp1]; exact mul_dvd_mul_left 2 hr₂_sq
      exact lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq hq_mod3 hr₂ hr₂_ge5
        (k := k) (B := B₂) (by rw [hk_eq, mul_comm]) (by rw [hB₂_eq, mul_comm]) h2r2
    have hr₂_ndvd_v₁ : ¬ (r₂ ∣ v₁) := fun h ↦ hr₂_sq_ndvd_h (dvd_trans (pow_dvd_pow_of_dvd h 2) hv₁_h)
    have hcop : Nat.Coprime r₂ (v₁ ^ 2) := (hr₂.coprime_iff_not_dvd.mpr hr₂_ndvd_v₁).pow_right 2
    have hr₂v₁_le : r₂ * v₁ ^ 2 ≤ P.s * P.v ^ 2 :=
      Nat.le_of_dvd hh_pos (hcop.mul_dvd_of_dvd_of_dvd hr₂_dvd_h hv₁_h)
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have h3p_dvd : 3 * P.p ∣ q ^ 2 + q + 1 :=
      ((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd
        (three_dvd_quad_of_mod3_eq_one_c2b hq_mod3) ⟨k, hk_eq⟩
    have h3p_le : 3 * P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) h3p_dvd
    have hq_lt : q < 2 * r₂ :=
      prime_dvd_quad_pair_lt_two_r2_c2b hq hr₁_odd hr₂_odd hlt hd1 ⟨B₂, hB₂_eq⟩
    have hq_le_r1 : q ≤ r₁ ^ 2 + r₁ + 1 := Nat.le_of_dvd (by positivity) hd1
    have h9q_le : 9 * q ≤ 13 * r₁ ^ 2 := by
      have : 9 * (r₁ ^ 2 + r₁ + 1) ≤ 13 * r₁ ^ 2 := by nlinarith only [hr₁_ge3]
      omega
    have h7q_le : 7 * (q ^ 2 + q + 1) ≤ 9 * q ^ 2 := by nlinarith only [hq_ge7]
    have hp_le : P.p ≤ 3 * r₂ * r₁ ^ 2 := by
      have h189 : 189 * P.p < 234 * r₂ * r₁ ^ 2 := by
        calc 189 * P.p = 63 * (3 * P.p) := by ring
          _ ≤ 63 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 63 h3p_le
          _ = 9 * (7 * (q ^ 2 + q + 1)) := by ring
          _ ≤ 9 * (9 * q ^ 2) := Nat.mul_le_mul_left 9 h7q_le
          _ = (9 * q) * (9 * q) := by ring
          _ < (9 * (2 * r₂)) * (13 * r₁ ^ 2) :=
              Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_pos_left hq_lt (by decide))
                h9q_le (by positivity)
          _ = 234 * r₂ * r₁ ^ 2 := by ring
      have hmul : 189 * P.p < 189 * (3 * r₂ * r₁ ^ 2) := by
        calc 189 * P.p < 234 * r₂ * r₁ ^ 2 := h189
          _ ≤ 567 * r₂ * r₁ ^ 2 := by nlinarith
          _ = 189 * (3 * r₂ * r₁ ^ 2) := by ring
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
    exact prime_sq_ndvd_sigma_v1_sq_of_three_mul_ge_p P hα1 hv₁_sf hv₁_dvd hv₁_lt
      hr₂.pos hr₂v₁_le hr₁ hp_le

/-! ### Block 5 — Proper Unitary Divisor Bound, Closed-Graph Exclusions & Master `V₁`-Escape -/

private theorem gcd_mul_of_coprime_c2b {h a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd h (a * b) = Nat.gcd h a * Nat.gcd h b := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hg : Nat.gcd h (a * b) ∣ a * b := Nat.gcd_dvd_right h (a * b)
    have heq : Nat.gcd (Nat.gcd h (a * b)) a * Nat.gcd (Nat.gcd h (a * b)) b =
        Nat.gcd h (a * b) :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hg
    rw [← heq]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd
      ((hcop.gcd_both h h).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private theorem coprime_prime_prod_of_not_mem_c2b {a : ℕ} {s : Finset ℕ} (ha : a.Prime)
    (hmem : a ∉ s) (hs : ∀ x ∈ s, x.Prime) : Nat.Coprime a (∏ x ∈ s, x) :=
  Nat.Coprime.prod_right fun x hx ↦
    (Nat.coprime_primes ha (hs x hx)).mpr (fun heq ↦ hmem (heq ▸ hx))

private theorem gcd_prod_dvd_of_each_c2b {h : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime) (hf : ∀ x ∈ S, ¬ (x ^ 2 ∣ h)) :
    Nat.gcd h ((∏ x ∈ S, x) ^ 2) ∣ ∏ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) :=
      (coprime_prime_prod_of_not_mem_c2b ha_p ha hs_p).pow 2 2
    rw [Finset.prod_insert ha, mul_pow, gcd_mul_of_coprime_c2b hcop]
    have ha_gcd : Nat.gcd h (a ^ 2) ∣ a := by
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow ha_p).mp (Nat.gcd_dvd_right h (a ^ 2))
      have hk_ne2 : k ≠ 2 := by
        intro hk2
        rw [hk2] at hk_eq
        exact hf a (Finset.mem_insert_self a s) (hk_eq ▸ Nat.gcd_dvd_left h (a ^ 2))
      have hk_le1 : k ≤ 1 := by omega
      rw [hk_eq]
      simpa only [pow_one] using pow_dvd_pow a hk_le1
    exact Nat.mul_dvd_mul ha_gcd (ih hs_p (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private theorem prod_sq_dvd_of_each_c2b {h : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime) (hf : ∀ x ∈ S, x ^ 2 ∣ h) :
    (∏ x ∈ S, x) ^ 2 ∣ h := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) :=
      (coprime_prime_prod_of_not_mem_c2b ha_p ha hs_p).pow 2 2
    rw [Finset.prod_insert ha, mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd (hf a (Finset.mem_insert_self a s))
      (ih hs_p (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private theorem sigma_one_prod_sq_of_primes_c2b {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    σ 1 ((∏ x ∈ S, x) ^ 2) = ∏ x ∈ S, (x ^ 2 + x + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) :=
      (coprime_prime_prod_of_not_mem_c2b ha_p ha hs_p).pow 2 2
    rw [Finset.prod_insert ha, mul_pow, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_sq_c2b ha_p, ih hs_p, Finset.prod_insert ha]

private theorem primeFactors_prod_primes_c2b {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    (∏ x ∈ S, x).primeFactors = S := by
  have hpos : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx ↦ (hS x hx).pos
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨x, hxS, hpx⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have heq : p = x := (Nat.prime_dvd_prime_iff_eq hp (hS x hxS)).mp hpx
    rwa [heq]
  · intro hpS
    exact ⟨hS p hpS, Finset.dvd_prod_of_mem _ hpS, hpos.ne'⟩

private theorem unitary_subset_split_c2b {m : ℕ} (hm0 : m ≠ 0) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ m.primeFactors ∧ m.factorization x = 1) :
    let B := ∏ x ∈ S, x
    let A := m / B
    B * A = m ∧ Nat.Coprime B A ∧ A.primeFactors = m.primeFactors \ S ∧
      (∀ z ∈ A.primeFactors, A.factorization z = m.factorization z) := by
  intro B A
  have hS_sub : S ⊆ m.primeFactors := fun x hx ↦ (hS x hx).1
  have hS_p : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS x hx).1
  have hB_pos : 0 < B := Finset.prod_pos fun x hx ↦ (hS_p x hx).pos
  set A' := ∏ x ∈ m.primeFactors \ S, x ^ m.factorization x
  have hBA' : B * A' = m := by
    have hm_fac : ∏ x ∈ m.primeFactors, x ^ m.factorization x = m := by
      rw [← Nat.support_factorization, ← Finsupp.prod]
      exact Nat.prod_factorization_pow_eq_self hm0
    have hS_pow : ∏ x ∈ S, x ^ m.factorization x = B := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [(hS x hx).2, pow_one]
    calc B * A' = A' * (∏ x ∈ S, x ^ m.factorization x) := by rw [hS_pow, mul_comm]
      _ = ∏ x ∈ m.primeFactors, x ^ m.factorization x := Finset.prod_sdiff hS_sub
      _ = m := hm_fac
  have hA_eq : A = A' := by
    change m / B = A'
    rw [← hBA', Nat.mul_div_cancel_left A' hB_pos]
  have hBA : B * A = m := by rw [hA_eq, hBA']
  have hcop : Nat.Coprime B A := by
    rw [hA_eq]
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hy_mem : y ∈ m.primeFactors := (Finset.mem_sdiff.mp hy).1
    have hy_not : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hne : x ≠ y := fun heq ↦ hy_not (heq ▸ hx)
    exact ((Nat.coprime_primes (hS_p x hx) (Nat.prime_of_mem_primeFactors hy_mem)).mpr hne).pow_right _
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hBA; exact hm0 hBA.symm
  have hB_pf : B.primeFactors = S := primeFactors_prod_primes_c2b hS_p
  have hA_pf : A.primeFactors = m.primeFactors \ S := by
    have hdisj : Disjoint B.primeFactors A.primeFactors := hcop.disjoint_primeFactors
    have hunion : m.primeFactors = B.primeFactors ∪ A.primeFactors := by
      rw [← hBA, Nat.primeFactors_mul hB_pos.ne' hA0]
    rw [hunion, hB_pf, Finset.union_sdiff_cancel_left (hB_pf ▸ hdisj)]
  have hA_fac : ∀ z ∈ A.primeFactors, A.factorization z = m.factorization z := by
    intro z hz
    have hz_notB : z ∉ B.primeFactors := by
      rw [hB_pf]; rw [hA_pf] at hz; exact (Finset.mem_sdiff.mp hz).2
    have hBz0 : B.factorization z = 0 := by
      by_contra hne
      exact hz_notB (Nat.mem_primeFactors.mpr
        ⟨(Nat.prime_of_mem_primeFactors (by rw [hA_pf] at hz; exact (Finset.mem_sdiff.mp hz).1)),
         (Nat.prime_of_mem_primeFactors (by rw [hA_pf] at hz; exact (Finset.mem_sdiff.mp hz).1)).dvd_iff_one_le_factorization hB_pos.ne' |>.mpr (by omega),
         hB_pos.ne'⟩)
    rw [← hBA, Nat.factorization_mul hB_pos.ne' hA0, add_apply, hBz0, zero_add]
  exact ⟨hBA, hcop, hA_pf, hA_fac⟩

/-- **[Sharp Proper Unitary Divisor Bound with `h_A` Factor]**:
For any proper unitary divisor `B ∣ P.m` (`Nat.Coprime B (P.m / B)`, `B < P.m`),
`Nat.gcd (P.s * P.v ^ 2) ((P.m / B) ^ 2) * σ 1 (B ^ 2) < P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2))`. -/
theorem proper_unitary_hA_mul_sigma_lt_p_mul_dB
    {n B : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hB_dvd : B ∣ P.m) (hB_cop : Nat.Coprime B (P.m / B)) (hB_lt : B < P.m) :
    Nat.gcd (P.s * P.v ^ 2) ((P.m / B) ^ 2) * σ 1 (B ^ 2) <
      P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hB_pos : 0 < B := Nat.pos_of_dvd_of_pos hB_dvd hm_pos
  set A := P.m / B
  have hBA : B * A = P.m := Nat.mul_div_cancel' hB_dvd
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set h := P.s * P.v ^ 2
  have hB2_lt : B ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hB_lt (by decide)
  have hstrict : P.m ^ 2 * σ 1 (B ^ 2) < B ^ 2 * σ 1 (P.m ^ 2) :=
    mul_sigma_lt_of_strict_dvd (pow_pos hB_pos 2) (pow_dvd_pow_of_dvd hB_dvd 2) hB2_lt
  rw [hσm_eq, hm2_eq] at hstrict
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hh_lt : h * σ 1 (B ^ 2) < P.p * B ^ 2 := by
    have hmul : P.index * (h * σ 1 (B ^ 2)) < P.index * (P.p * B ^ 2) := by
      calc P.index * (h * σ 1 (B ^ 2)) = h * P.index * σ 1 (B ^ 2) := by ring
        _ < B ^ 2 * (P.p * P.index) := hstrict
        _ = P.index * (P.p * B ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
    have : B ^ 2 * A ^ 2 = P.m ^ 2 := by rw [← mul_pow, hBA]
    rw [this, hm2_eq]
    exact dvd_mul_right h P.index
  have hh_split : Nat.gcd h (B ^ 2) * Nat.gcd h (A ^ 2) = h :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hB_cop.pow 2 2)).mpr hh_dvd
  have hdB_eq : Nat.gcd h (B ^ 2) * (B ^ 2 / Nat.gcd h (B ^ 2)) = B ^ 2 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hg_pos : 0 < Nat.gcd h (B ^ 2) := Nat.gcd_pos_of_pos_right h (pow_pos hB_pos 2)
  have hmul2 : Nat.gcd h (B ^ 2) * (Nat.gcd h (A ^ 2) * σ 1 (B ^ 2)) <
      Nat.gcd h (B ^ 2) * (P.p * (B ^ 2 / Nat.gcd h (B ^ 2))) := by
    calc Nat.gcd h (B ^ 2) * (Nat.gcd h (A ^ 2) * σ 1 (B ^ 2))
        = (Nat.gcd h (B ^ 2) * Nat.gcd h (A ^ 2)) * σ 1 (B ^ 2) := by ring
      _ = h * σ 1 (B ^ 2) := by rw [hh_split]
      _ < P.p * B ^ 2 := hh_lt
      _ = P.p * (Nat.gcd h (B ^ 2) * (B ^ 2 / Nat.gcd h (B ^ 2))) := congrArg (P.p * ·) hdB_eq.symm
      _ = Nat.gcd h (B ^ 2) * (P.p * (B ^ 2 / Nat.gcd h (B ^ 2))) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul2

/-- **[Proper Unitary Divisor Bound (`σ(B²) < p * d_B`)]**:
For any proper unitary divisor `B ∣ P.m` (`Nat.Coprime B (P.m / B)`, `B < P.m`),
`σ 1 (B ^ 2) < P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2))`. -/
theorem proper_unitary_sigma_lt_p_mul_dB
    {n B : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hB_dvd : B ∣ P.m) (hB_cop : Nat.Coprime B (P.m / B)) (hB_lt : B < P.m) :
    σ 1 (B ^ 2) < P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) := by
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hA_pos : 1 ≤ Nat.gcd (P.s * P.v ^ 2) ((P.m / B) ^ 2) :=
    Nat.gcd_pos_of_pos_left _ hh_pos
  have hlt := proper_unitary_hA_mul_sigma_lt_p_mul_dB P hα1 hB_dvd hB_cop hB_lt
  calc σ 1 (B ^ 2) = 1 * σ 1 (B ^ 2) := (one_mul _).symm
    _ ≤ Nat.gcd (P.s * P.v ^ 2) ((P.m / B) ^ 2) * σ 1 (B ^ 2) := Nat.mul_le_mul_right _ hA_pos
    _ < P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) := hlt

/-- Direct non-divisibility corollary of `proper_unitary_sigma_lt_p_mul_dB`:
`¬ (P.p * d_B ∣ σ 1 (B ^ 2))`. -/
theorem proper_unitary_not_dvd_sigma
    {n B : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hB_dvd : B ∣ P.m) (hB_cop : Nat.Coprime B (P.m / B)) (hB_lt : B < P.m) :
    ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ σ 1 (B ^ 2)) := by
  intro hdvd
  have hB_pos : 0 < B := Nat.pos_of_dvd_of_pos hB_dvd (m_pos_oc P)
  have hσ_pos : 0 < σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hB_pos.ne')⟩
  have hle : P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ≤ σ 1 (B ^ 2) :=
    Nat.le_of_dvd hσ_pos hdvd
  have hlt := proper_unitary_sigma_lt_p_mul_dB P hα1 hB_dvd hB_cop hB_lt
  omega

/-- **[Abundancy-Product Threshold Monotonicity]**:
If `S.card ≤ T.card`, every element of `S \ T` is `≥ M`, and every element of `T \ S` is `≤ M`
(with `0 < M`), then the `Φ₃`-abundancy product over `S` is `≤` the product over `T`. -/
theorem prod_phi3_le_of_threshold
    {S T : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hcard : S.card ≤ T.card)
    (hS_ge : ∀ x ∈ S \ T, M ≤ x) (hT_le : ∀ y ∈ T \ S, y ≤ M) :
    (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
  set I := S ∩ T
  set S' := S \ T
  set T' := T \ S
  have hS_split : S = I ∪ S' := by
    ext x; simp only [I, S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hT_split : T = I ∪ T' := by
    ext x; simp only [I, T', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjS : Disjoint I S' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjT : Disjoint I T' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard' : S'.card ≤ T'.card := by
    have h1 : S.card = I.card + S'.card := by rw [hS_split, Finset.card_union_of_disjoint hdisjS]
    have h2 : T.card = I.card + T'.card := by rw [hT_split, Finset.card_union_of_disjoint hdisjT]
    omega
  have hS'_bound : (M ^ 2) ^ S'.card * (∏ x ∈ S', (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S', x ^ 2) * (M ^ 2 + M + 1) ^ S'.card := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun x hx ↦ ?_
    have hMx : M ≤ x := hS_ge x hx
    have h1 : M ^ 2 * x ≤ M * x ^ 2 := by
      have : M * x * M ≤ M * x * x := Nat.mul_le_mul_left (M * x) hMx
      linarith
    have h2 : M ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hMx 2
    linarith
  have hT'_bound : (∏ y ∈ T', y ^ 2) * (M ^ 2 + M + 1) ^ T'.card ≤
      (M ^ 2) ^ T'.card * (∏ y ∈ T', (y ^ 2 + y + 1)) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun y hy ↦ ?_
    have hyM : y ≤ M := hT_le y hy
    have h1 : y ^ 2 * M ≤ y * M ^ 2 := by
      have : y * M * y ≤ y * M * M := Nat.mul_le_mul_left (y * M) hyM
      linarith
    have h2 : y ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hyM 2
    linarith
  have hpow_gap : (M ^ 2) ^ T'.card * (M ^ 2 + M + 1) ^ S'.card ≤
      (M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card := by
    set d := T'.card - S'.card
    have hd : T'.card = S'.card + d := (Nat.add_sub_of_le hcard').symm
    rw [hd, pow_add, pow_add]
    have hstep : (M ^ 2) ^ d ≤ (M ^ 2 + M + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc (M ^ 2) ^ S'.card * (M ^ 2) ^ d * (M ^ 2 + M + 1) ^ S'.card
        = (M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ S'.card * (M ^ 2) ^ d := by ring
      _ ≤ (M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ S'.card * (M ^ 2 + M + 1) ^ d :=
          Nat.mul_le_mul_left _ hstep
      _ = (M ^ 2) ^ S'.card * ((M ^ 2 + M + 1) ^ S'.card * (M ^ 2 + M + 1) ^ d) := by ring
  have hcore : (∏ y ∈ T', y ^ 2) * (∏ x ∈ S', (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S', x ^ 2) * (∏ y ∈ T', (y ^ 2 + y + 1)) := by
    have hfac_pos : 0 < (M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card := by positivity
    have hmul : ((M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card) *
        ((∏ y ∈ T', y ^ 2) * (∏ x ∈ S', (x ^ 2 + x + 1))) ≤
        ((M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card) *
        ((∏ x ∈ S', x ^ 2) * (∏ y ∈ T', (y ^ 2 + y + 1))) := by
      calc ((M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card) *
            ((∏ y ∈ T', y ^ 2) * (∏ x ∈ S', (x ^ 2 + x + 1)))
          = ((M ^ 2) ^ S'.card * (∏ x ∈ S', (x ^ 2 + x + 1))) *
            ((∏ y ∈ T', y ^ 2) * (M ^ 2 + M + 1) ^ T'.card) := by ring
        _ ≤ ((∏ x ∈ S', x ^ 2) * (M ^ 2 + M + 1) ^ S'.card) *
            ((M ^ 2) ^ T'.card * (∏ y ∈ T', (y ^ 2 + y + 1))) :=
            Nat.mul_le_mul hS'_bound hT'_bound
        _ = ((M ^ 2) ^ T'.card * (M ^ 2 + M + 1) ^ S'.card) *
            ((∏ x ∈ S', x ^ 2) * (∏ y ∈ T', (y ^ 2 + y + 1))) := by ring
        _ ≤ ((M ^ 2) ^ S'.card * (M ^ 2 + M + 1) ^ T'.card) *
            ((∏ x ∈ S', x ^ 2) * (∏ y ∈ T', (y ^ 2 + y + 1))) :=
            Nat.mul_le_mul_right _ hpow_gap
    exact Nat.le_of_mul_le_mul_left hmul hfac_pos
  calc (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1))
      = ((∏ y ∈ I, y ^ 2) * (∏ y ∈ T', y ^ 2)) *
          ((∏ x ∈ I, (x ^ 2 + x + 1)) * (∏ x ∈ S', (x ^ 2 + x + 1))) := by
        rw [hT_split, Finset.prod_union hdisjT, hS_split, Finset.prod_union hdisjS]
    _ = ((∏ y ∈ I, y ^ 2) * (∏ x ∈ I, (x ^ 2 + x + 1))) *
          ((∏ y ∈ T', y ^ 2) * (∏ x ∈ S', (x ^ 2 + x + 1))) := by ring
    _ ≤ ((∏ y ∈ I, y ^ 2) * (∏ x ∈ I, (x ^ 2 + x + 1))) *
          ((∏ x ∈ S', x ^ 2) * (∏ y ∈ T', (y ^ 2 + y + 1))) := Nat.mul_le_mul_left _ hcore
    _ = ((∏ x ∈ I, x ^ 2) * (∏ x ∈ S', x ^ 2)) *
          ((∏ y ∈ I, (y ^ 2 + y + 1)) * (∏ y ∈ T', (y ^ 2 + y + 1))) := by ring
    _ = (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
        rw [hS_split, Finset.prod_union hdisjS, hT_split, Finset.prod_union hdisjT]

/-- **[Closed-Graph Exclusion from Abundancy Inequality]**:
For any `S ⊆ P.m.primeFactors` with `P.m.factorization x = 1` for all `x ∈ S`, let `B = ∏ x ∈ S, x`.
If `(P.p + 1) * ∏ x ∈ S, (x^2 + x + 1) < 2 * P.p * B^2`, then `B < P.m` and
`¬ (P.p * (B^2 / Nat.gcd (P.s * P.v^2) (B^2)) ∣ ∏ x ∈ S, (x^2 + x + 1))`. -/
theorem closed_graph_exfalso_of_index_lt
    {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hidx : (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * (∏ x ∈ S, x) ^ 2) :
    let B := ∏ x ∈ S, x
    B < P.m ∧ ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  have hm_pos : 0 < P.m := m_pos_oc P
  have hS_p : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS x hx).1
  obtain ⟨hBA, hcop, _, _⟩ := unitary_subset_split_c2b hm_pos.ne' hS
  have hB_dvd : B ∣ P.m := ⟨P.m / B, hBA.symm⟩
  have hσB : σ 1 (B ^ 2) = ∏ x ∈ S, (x ^ 2 + x + 1) := sigma_one_prod_sq_of_primes_c2b hS_p
  have hB_lt : B < P.m := by
    have hle : B ≤ P.m := Nat.le_of_dvd hm_pos hB_dvd
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨_, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
      have hfull : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by
        calc (P.p + 1) * σ 1 (P.m ^ 2) = 2 * (P.s * P.v ^ 2) * (P.p * P.index) := by rw [hp1, hσm_eq]
          _ = 2 * P.p * ((P.s * P.v ^ 2) * P.index) := by ring
          _ = 2 * P.p * P.m ^ 2 := by rw [← hm2_eq]
      rw [← hσB] at hidx
      change (P.p + 1) * σ 1 (B ^ 2) < 2 * P.p * B ^ 2 at hidx
      rw [heq] at hidx
      omega
  refine ⟨hB_lt, ?_⟩
  rw [← hσB]
  exact proper_unitary_not_dvd_sigma P hα1 hB_dvd hcop hB_lt

/-- **[Unconditional Closed-Graph Exclusion for Odd Perfect Numbers]**:
Using `15 * radical P.m ≤ P.m`, ANY squarefree unitary subset `S` (`factorization = 1`)
satisfies `B < P.m` and `¬ (P.p * d_B ∣ ∏ x ∈ S, (x^2 + x + 1))` with no cardinality cap. -/
theorem closed_graph_exfalso_of_odd_perfect
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1) :
    let B := ∏ x ∈ S, x
    B < P.m ∧ ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  have hm_pos : 0 < P.m := m_pos_oc P
  have hS_p : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS x hx).1
  obtain ⟨hBA, hcop, _, _⟩ := unitary_subset_split_c2b hm_pos.ne' hS
  have hB_dvd : B ∣ P.m := ⟨P.m / B, hBA.symm⟩
  have hB_dvd_rad : B ∣ radical P.m := by
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun x hx ↦ (hS x hx).1)
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  have hB_le_rad : B ≤ radical P.m := Nat.le_of_dvd hrad_pos hB_dvd_rad
  have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hB_lt : B < P.m := by omega
  have hσB : σ 1 (B ^ 2) = ∏ x ∈ S, (x ^ 2 + x + 1) := sigma_one_prod_sq_of_primes_c2b hS_p
  refine ⟨hB_lt, ?_⟩
  rw [← hσB]
  exact proper_unitary_not_dvd_sigma P hα1 hB_dvd hcop hB_lt

private theorem index_lt_of_prod_threshold_c2b
    {n : ℕ} (P : OddPerfectParams n) (hp101 : 101 ≤ P.p)
    {S T : Finset ℕ} (hT_pos : ∀ y ∈ T, 0 < y)
    (hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)))
    (hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2)) :
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * (∏ x ∈ S, x) ^ 2 := by
  have hT2_pos : 0 < ∏ y ∈ T, y ^ 2 := Finset.prod_pos fun y hy ↦ pow_pos (hT_pos y hy) 2
  have hS2_eq : (∏ x ∈ S, x) ^ 2 = ∏ x ∈ S, x ^ 2 := (Finset.prod_pow S 2 (fun x ↦ x)).symm
  have hp_ratio : 101 * (P.p + 1) ≤ 102 * P.p := by omega
  have hS_prod_pos : 0 < ∏ x ∈ S, x ^ 2 := by
    by_contra h0
    have hS2_0 : ∏ x ∈ S, x ^ 2 = 0 := by omega
    rw [hS2_0, zero_mul] at hmono
    have hL_pos : 0 < (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) :=
      Nat.mul_pos hT2_pos (Finset.prod_pos fun x _ ↦ by positivity)
    omega
  have hmul : (101 * (∏ y ∈ T, y ^ 2)) * ((P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1))) <
      (101 * (∏ y ∈ T, y ^ 2)) * (2 * P.p * (∏ x ∈ S, x) ^ 2) := by
    calc (101 * (∏ y ∈ T, y ^ 2)) * ((P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)))
        = (101 * (P.p + 1)) * ((∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1))) := by ring
      _ ≤ (102 * P.p) * ((∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1))) :=
          Nat.mul_le_mul hp_ratio hmono
      _ = 2 * P.p * (∏ x ∈ S, x ^ 2) * (51 * (∏ y ∈ T, (y ^ 2 + y + 1))) := by ring
      _ < 2 * P.p * (∏ x ∈ S, x ^ 2) * (101 * (∏ y ∈ T, y ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left hnum (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hS_prod_pos)
      _ = (101 * (∏ y ∈ T, y ^ 2)) * (2 * P.p * (∏ x ∈ S, x) ^ 2) := by rw [hS2_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[5-Prime Closed-Graph Exclusion (`3 ∉ S`, `101 ≤ p`)]**: -/
theorem closed_graph_exfalso_5
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hcard : S.card ≤ 5) (h3 : 3 ∉ S) :
    let B := ∏ x ∈ S, x
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * B ^ 2 ∧
      ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  let T : Finset ℕ := {5, 7, 11, 13, 17}
  have hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
    refine prod_phi3_le_of_threshold (M := 17) (by decide)
      (by simpa [T] using hcard) ?_ (fun y hy ↦ by
        have hyT := (Finset.mem_sdiff.mp hy).1
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT; omega)
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hS x hxS).1
    have hxo : Odd x := odd_of_mem_m_primeFactors_oc hodd P (hS x hxS).1
    have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hxS)
    have hx5 : x ≠ 5 := fun h ↦ hxT (by simp [T, h])
    have hx7 : x ≠ 7 := fun h ↦ hxT (by simp [T, h])
    have hx11 : x ≠ 11 := fun h ↦ hxT (by simp [T, h])
    have hx13 : x ≠ 13 := fun h ↦ hxT (by simp [T, h])
    have hx17 : x ≠ 17 := fun h ↦ hxT (by simp [T, h])
    have hx9 : x ≠ 9 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx15 : x ≠ 15 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have := hxp.two_le; have := Nat.odd_iff.mp hxo; omega
  have hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2) := by
    dsimp only [T]; decide
  have hidx := index_lt_of_prod_threshold_c2b P hp101 (by decide) hmono hnum
  exact ⟨hidx, (closed_graph_exfalso_of_index_lt P hα1 S hS hidx).2⟩

/-- **[5-Prime Closed-Graph Exclusion (`{3, 13, 61} ⊆ S`, others `≥ 11`, `101 ≤ p`)]**: -/
theorem closed_graph_exfalso_5_with_3
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hcard : S.card ≤ 5) (h3 : 3 ∈ S) (h13 : 13 ∈ S) (h61 : 61 ∈ S)
    (hrest : ∀ x ∈ S, x = 3 ∨ x = 13 ∨ x = 61 ∨ 11 ≤ x) :
    let B := ∏ x ∈ S, x
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * B ^ 2 ∧
      ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  let T : Finset ℕ := {3, 11, 13, 17, 61}
  have hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
    refine prod_phi3_le_of_threshold (M := 17) (by decide)
      (by simpa [T] using hcard) ?_ ?_
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hS x hxS).1
      have hxo : Odd x := odd_of_mem_m_primeFactors_oc hodd P (hS x hxS).1
      have hx3 : x ≠ 3 := fun h ↦ hxT (by simp [T, h])
      have hx11 : x ≠ 11 := fun h ↦ hxT (by simp [T, h])
      have hx13 : x ≠ 13 := fun h ↦ hxT (by simp [T, h])
      have hx17 : x ≠ 17 := fun h ↦ hxT (by simp [T, h])
      have hx61 : x ≠ 61 := fun h ↦ hxT (by simp [T, h])
      have hx15 : x ≠ 15 := fun h ↦ by rw [h] at hxp; norm_num at hxp
      have hge11 : 11 ≤ x := by
        rcases hrest x hxS with h | h | h | h
        · exact (hx3 h).elim
        · exact (hx13 h).elim
        · exact (hx61 h).elim
        · exact h
      have := Nat.odd_iff.mp hxo; omega
    · intro y hy
      have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have hy61 : y ≠ 61 := fun h ↦ hyS (h ▸ h61)
      have hy_cases : y = 3 ∨ y = 11 ∨ y = 13 ∨ y = 17 ∨ y = 61 := by
        simpa [T] using hyT
      omega
  have hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2) := by
    dsimp only [T]; decide
  have hidx := index_lt_of_prod_threshold_c2b P hp101 (by decide) hmono hnum
  have _ := h3; have _ := h13
  exact ⟨hidx, (closed_graph_exfalso_of_index_lt P hα1 S hS hidx).2⟩

/-- **[6-Prime Closed-Graph Exclusion (`3 ∉ S`, `101 ≤ p`)]**: -/
theorem closed_graph_exfalso_6
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hcard : S.card ≤ 6) (h3 : 3 ∉ S) :
    let B := ∏ x ∈ S, x
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * B ^ 2 ∧
      ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  let T : Finset ℕ := {5, 7, 11, 13, 17, 19}
  have hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
    refine prod_phi3_le_of_threshold (M := 19) (by decide)
      (by simpa [T] using hcard) ?_ (fun y hy ↦ by
        have hyT := (Finset.mem_sdiff.mp hy).1
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT; omega)
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hS x hxS).1
    have hxo : Odd x := odd_of_mem_m_primeFactors_oc hodd P (hS x hxS).1
    have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hxS)
    have hx5 : x ≠ 5 := fun h ↦ hxT (by simp [T, h])
    have hx7 : x ≠ 7 := fun h ↦ hxT (by simp [T, h])
    have hx11 : x ≠ 11 := fun h ↦ hxT (by simp [T, h])
    have hx13 : x ≠ 13 := fun h ↦ hxT (by simp [T, h])
    have hx17 : x ≠ 17 := fun h ↦ hxT (by simp [T, h])
    have hx19 : x ≠ 19 := fun h ↦ hxT (by simp [T, h])
    have hx9 : x ≠ 9 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx15 : x ≠ 15 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have := hxp.two_le; have := Nat.odd_iff.mp hxo; omega
  have hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2) := by
    dsimp only [T]; decide
  have hidx := index_lt_of_prod_threshold_c2b P hp101 (by decide) hmono hnum
  exact ⟨hidx, (closed_graph_exfalso_of_index_lt P hα1 S hS hidx).2⟩

/-- **[7-Prime Closed-Graph Exclusion (`3 ∉ S`, `5 ∉ S`, `101 ≤ p`)]**: -/
theorem closed_graph_exfalso_7_no5
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hcard : S.card ≤ 7) (h3 : 3 ∉ S) (h5 : 5 ∉ S) :
    let B := ∏ x ∈ S, x
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * B ^ 2 ∧
      ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  let T : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
  have hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
    refine prod_phi3_le_of_threshold (M := 29) (by decide)
      (by simpa [T] using hcard) ?_ (fun y hy ↦ by
        have hyT := (Finset.mem_sdiff.mp hy).1
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT; omega)
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hS x hxS).1
    have hxo : Odd x := odd_of_mem_m_primeFactors_oc hodd P (hS x hxS).1
    have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hxS)
    have hx5 : x ≠ 5 := fun h ↦ h5 (h ▸ hxS)
    have hx7 : x ≠ 7 := fun h ↦ hxT (by simp [T, h])
    have hx11 : x ≠ 11 := fun h ↦ hxT (by simp [T, h])
    have hx13 : x ≠ 13 := fun h ↦ hxT (by simp [T, h])
    have hx17 : x ≠ 17 := fun h ↦ hxT (by simp [T, h])
    have hx19 : x ≠ 19 := fun h ↦ hxT (by simp [T, h])
    have hx23 : x ≠ 23 := fun h ↦ hxT (by simp [T, h])
    have hx29 : x ≠ 29 := fun h ↦ hxT (by simp [T, h])
    have hx9 : x ≠ 9 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx15 : x ≠ 15 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx21 : x ≠ 21 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx25 : x ≠ 25 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have hx27 : x ≠ 27 := fun h ↦ by rw [h] at hxp; norm_num at hxp
    have := hxp.two_le; have := Nat.odd_iff.mp hxo; omega
  have hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2) := by
    dsimp only [T]; decide
  have hidx := index_lt_of_prod_threshold_c2b P hp101 (by decide) hmono hnum
  exact ⟨hidx, (closed_graph_exfalso_of_index_lt P hα1 S hS hidx).2⟩

/-- **[7-Prime Closed-Graph Exclusion (`3 ∉ S`, `{5, 31, 331, 5233} ⊆ S`, `101 ≤ p`)]**: -/
theorem closed_graph_exfalso_7_with_5
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hcard : S.card ≤ 7) (h3 : 3 ∉ S)
    (h5 : 5 ∈ S) (h31 : 31 ∈ S) (h331 : 331 ∈ S) (h5233 : 5233 ∈ S) :
    let B := ∏ x ∈ S, x
    (P.p + 1) * (∏ x ∈ S, (x ^ 2 + x + 1)) < 2 * P.p * B ^ 2 ∧
      ¬ (P.p * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) ∣ ∏ x ∈ S, (x ^ 2 + x + 1)) := by
  intro B
  let T : Finset ℕ := {5, 7, 11, 13, 31, 331, 5233}
  have hmono : (∏ y ∈ T, y ^ 2) * (∏ x ∈ S, (x ^ 2 + x + 1)) ≤
      (∏ x ∈ S, x ^ 2) * (∏ y ∈ T, (y ^ 2 + y + 1)) := by
    refine prod_phi3_le_of_threshold (M := 13) (by decide)
      (by simpa [T] using hcard) ?_ ?_
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hS x hxS).1
      have hxo : Odd x := odd_of_mem_m_primeFactors_oc hodd P (hS x hxS).1
      have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hxS)
      have hx5 : x ≠ 5 := fun h ↦ hxT (by simp [T, h])
      have hx7 : x ≠ 7 := fun h ↦ hxT (by simp [T, h])
      have hx11 : x ≠ 11 := fun h ↦ hxT (by simp [T, h])
      have hx13 : x ≠ 13 := fun h ↦ hxT (by simp [T, h])
      have hx9 : x ≠ 9 := fun h ↦ by rw [h] at hxp; norm_num at hxp
      have := hxp.two_le; have := Nat.odd_iff.mp hxo; omega
    · intro y hy
      have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have hy31 : y ≠ 31 := fun h ↦ hyS (h ▸ h31)
      have hy331 : y ≠ 331 := fun h ↦ hyS (h ▸ h331)
      have hy5233 : y ≠ 5233 := fun h ↦ hyS (h ▸ h5233)
      have hy_cases : y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 13 ∨ y = 31 ∨ y = 331 ∨ y = 5233 := by
        simpa [T] using hyT
      omega
  have hnum : 51 * (∏ y ∈ T, (y ^ 2 + y + 1)) < 101 * (∏ y ∈ T, y ^ 2) := by
    dsimp only [T]; decide
  have hidx := index_lt_of_prod_threshold_c2b P hp101 (by decide) hmono hnum
  have _ := h5
  exact ⟨hidx, (closed_graph_exfalso_of_index_lt P hα1 S hS hidx).2⟩

private theorem m2_sq_dvd_K_pow_four_c2b {m : ℕ} (hm0 : m ≠ 0) {A₂ : Finset ℕ}
    (hA₂ : ∀ y ∈ A₂, y ∈ m.primeFactors ∧ 2 ≤ m.factorization y) :
    (∏ y ∈ A₂, y ^ m.factorization y) ^ 2 ∣ (m / radical m) ^ 4 := by
  set K := m / radical m
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hKm : K * radical m = m := Nat.div_mul_cancel hrad_dvd
  have hK0 : K ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hKm; exact hm0 hKm.symm
  have hrad_fac : ∀ q : ℕ, (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
    intro q
    unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
        ∑ p ∈ m.primeFactors, if q = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hK_fac : ∀ y ∈ m.primeFactors, m.factorization y = K.factorization y + 1 := by
    intro y hy
    rw [← hKm, Nat.factorization_mul hK0 hrad_pos.ne', add_apply, hrad_fac y]
    simp only [hy, ↓reduceIte]
  set M₂ := ∏ y ∈ A₂, y ^ m.factorization y
  have hM₂_ne0 : M₂ ≠ 0 :=
    (Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (hA₂ y hy).1).pos _).ne'
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hM₂_ne0) (pow_ne_zero 4 hK0)]
  intro q
  rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hM₂_fac : M₂.factorization q = if q ∈ A₂ then m.factorization q else 0 := by
    dsimp only [M₂]
    rw [Nat.factorization_prod_apply fun y hy ↦
      (pow_pos (Nat.prime_of_mem_primeFactors (hA₂ y hy).1).pos _).ne']
    have hsum : ∑ y ∈ A₂, (y ^ m.factorization y).factorization q =
        ∑ y ∈ A₂, if q = y then m.factorization y else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors (hA₂ y hy).1).factorization, Finsupp.single_apply]
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq]
  rw [hM₂_fac]
  split_ifs with hq
  · have hq_mem : q ∈ m.primeFactors := (hA₂ q hq).1
    have hq_ge2 : 2 ≤ m.factorization q := (hA₂ q hq).2
    have hK_q := hK_fac q hq_mem
    omega
  · simp

/-- **[Master Unitary `V₁`-Absorbing Escape Bound]**:
For any `S₀ ⊆ P.m.primeFactors` whose primes all have `P.m.factorization x = 1` and
`¬ (x ^ 2 ∣ P.s * P.v ^ 2)`, absorb the full `V₁` block (`factorization = 1 ∧ x^2 ∣ h`)
into `B = (∏ S₀) * (∏ V₁)` and set `A = P.m / B`, `h_B = gcd(h, B²)`, `d_B = B² / h_B`.
Then:
1. `Nat.Coprime B A ∧ B * A = P.m ∧ 1 < A`,
2. `d_B = (∏ x ∈ S₀, x)^2 / Nat.gcd (P.s * P.v^2) ((∏ x ∈ S₀, x)^2)`,
3. `∃ x ∈ insert P.p S₀, ∃ z ∈ A.primeFactors, x ∣ σ 1 (z ^ (2 * P.m.factorization z))`,
4. For every such `(x, z)`:
   - `(P.p * (P.p + 1) * d_B)^2 * x < 6 * n^2 * (P.m / radical P.m)^4` (and `< 8 * n^2 * K^4`),
   - when `P.m.factorization z = 1`: `(P.p * (P.p + 1) * d_B)^2 * x < 6 * n^2`. -/
theorem master_unitary_v1_escape_bound
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    let V₁ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2)
    let B := (∏ x ∈ S₀, x) * (∏ x ∈ V₁, x)
    let A := P.m / B
    let h_B := Nat.gcd (P.s * P.v ^ 2) (B ^ 2)
    let d_B := B ^ 2 / h_B
    (Nat.Coprime B A ∧ B * A = P.m ∧ 1 < A) ∧
    (d_B = (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2)) ∧
    (∃ x ∈ insert P.p S₀, ∃ z ∈ A.primeFactors,
      x ∣ σ 1 (z ^ (2 * P.m.factorization z))) ∧
    (∀ x z, z ∈ A.primeFactors → x ∣ σ 1 (z ^ (2 * P.m.factorization z)) →
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∧
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 8 * n ^ 2 * (P.m / radical P.m) ^ 4) ∧
    (∀ x z, z ∈ A.primeFactors → P.m.factorization z = 1 →
      x ∣ σ 1 (z ^ (2 * P.m.factorization z)) →
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2) := by
  intro V₁ B A h_B d_B
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hdisj : Disjoint S₀ V₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hxV
    exact (hS₀ x hx0).2.2 (Finset.mem_filter.mp hxV).2.2
  set S := S₀ ∪ V₁
  have hB_eq_S : B = ∏ x ∈ S, x := (Finset.prod_union hdisj).symm
  have hS : ∀ x ∈ S, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx0 | hxV
    · exact ⟨(hS₀ x hx0).1, (hS₀ x hx0).2.1⟩
    · exact ⟨(Finset.mem_filter.mp hxV).1, (Finset.mem_filter.mp hxV).2.1⟩
  have hS₀_p : ∀ x ∈ S₀, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS₀ x hx).1
  have hV₁_p : ∀ x ∈ V₁, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  obtain ⟨hBA_S, hcop_S, hA_pf_S, hA_fac_S⟩ := unitary_subset_split_c2b hm0 hS
  have hBA : B * A = P.m := by simpa only [← hB_eq_S] using hBA_S
  have hcop : Nat.Coprime B A := by simpa only [← hB_eq_S] using hcop_S
  have hA_pf : A.primeFactors = P.m.primeFactors \ S := by
    simpa only [← hB_eq_S] using hA_pf_S
  have hA_fac : ∀ z ∈ A.primeFactors, A.factorization z = P.m.factorization z := by
    simpa only [← hB_eq_S] using hA_fac_S
  have hB_dvd : B ∣ P.m := ⟨A, hBA.symm⟩
  have hB_pos : 0 < B := Nat.pos_of_dvd_of_pos hB_dvd hm_pos
  have hA_pos : 0 < A :=
    Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hBA; exact hm0 hBA.symm)
  have hB_dvd_rad : B ∣ radical P.m := by
    rw [hB_eq_S]; unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun x hx ↦ (hS x hx).1)
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm0).2
  have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hB_le_rad : B ≤ radical P.m := Nat.le_of_dvd hrad_pos hB_dvd_rad
  have hB_lt : B < P.m := by omega
  have hA_gt1 : 1 < A := by
    by_contra hle
    have hA1 : A = 1 := by omega
    rw [hA1, mul_one] at hBA
    omega
  -- Part 2: `d_B = B₀^2 / gcd(h, B₀^2)`
  set B₀ := ∏ x ∈ S₀, x
  set V := ∏ x ∈ V₁, x
  have hV_pos : 0 < V := Finset.prod_pos fun x hx ↦ (hV₁_p x hx).pos
  have hcop_BV : Nat.Coprime B₀ V := by
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hne : x ≠ y := fun heq ↦ (Finset.disjoint_left.mp hdisj hx) (heq ▸ hy)
    exact (Nat.coprime_primes (hS₀_p x hx) (hV₁_p y hy)).mpr hne
  have hV2_dvd_h : V ^ 2 ∣ h :=
    prod_sq_dvd_of_each_c2b hV₁_p fun x hx ↦ (Finset.mem_filter.mp hx).2.2
  have hhB_eq : h_B = Nat.gcd h (B₀ ^ 2) * V ^ 2 := by
    change Nat.gcd h ((B₀ * V) ^ 2) = Nat.gcd h (B₀ ^ 2) * V ^ 2
    rw [mul_pow, gcd_mul_of_coprime_c2b (hcop_BV.pow 2 2), Nat.gcd_eq_right hV2_dvd_h]
  have hdB_eq_S0 : d_B = B₀ ^ 2 / Nat.gcd h (B₀ ^ 2) := by
    change (B₀ * V) ^ 2 / h_B = B₀ ^ 2 / Nat.gcd h (B₀ ^ 2)
    rw [mul_pow, hhB_eq, Nat.mul_div_mul_right _ _ (pow_pos hV_pos 2)]
  -- Basic equations for `h_A`, `d_A`, and `P.index`
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set h_A := Nat.gcd h (A ^ 2)
  set d_A := A ^ 2 / h_A
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
    have : B ^ 2 * A ^ 2 = P.m ^ 2 := by rw [← mul_pow, hBA]
    rw [this, hm2_eq]; exact dvd_mul_right h P.index
  have hh_split : h_B * h_A = h :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop.pow 2 2)).mpr hh_dvd
  have hB2_split : h_B * d_B = B ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hA2_split : h_A * d_A = A ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (A ^ 2))
  have hidx_eq : P.index = d_B * d_A := by
    have hmul : h * P.index = h * (d_B * d_A) := by
      calc h * P.index = P.m ^ 2 := hm2_eq.symm
        _ = B ^ 2 * A ^ 2 := by rw [← hBA, mul_pow]
        _ = (h_B * d_B) * (h_A * d_A) := by rw [← hB2_split, ← hA2_split]
        _ = (h_B * h_A) * (d_B * d_A) := by ring
        _ = h * (d_B * d_A) := by rw [hh_split]
    exact Nat.eq_of_mul_eq_mul_left hh_pos hmul
  -- Part 3: Existence of `(x, z)`
  have hexists : ∃ x ∈ insert P.p S₀, ∃ z ∈ A.primeFactors,
      x ∣ σ 1 (z ^ (2 * P.m.factorization z)) := by
    have hσ_split : σ 1 (B ^ 2) * σ 1 (A ^ 2) = (P.p * d_B) * d_A := by
      calc σ 1 (B ^ 2) * σ 1 (A ^ 2)
          = σ 1 (B ^ 2 * A ^ 2) := (isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)).symm
        _ = σ 1 (P.m ^ 2) := by rw [← mul_pow, hBA]
        _ = P.p * P.index := hσm_eq
        _ = (P.p * d_B) * d_A := by rw [hidx_eq]; ring
    have hpdB_dvd : P.p * d_B ∣ σ 1 (B ^ 2) * σ 1 (A ^ 2) := ⟨d_A, hσ_split⟩
    have hpdB_ndvd : ¬ (P.p * d_B ∣ σ 1 (B ^ 2)) :=
      proper_unitary_not_dvd_sigma P hα1 hB_dvd hcop hB_lt
    have hnot_cop : ¬ Nat.Coprime (P.p * d_B) (σ 1 (A ^ 2)) := fun hcop' ↦
      hpdB_ndvd (hcop'.dvd_of_dvd_mul_right hpdB_dvd)
    set g := Nat.gcd (P.p * d_B) (σ 1 (A ^ 2))
    have hg_ne1 : g ≠ 1 := hnot_cop
    have hdB_pos : 0 < d_B :=
      Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hB2_split; exact (pow_pos hB_pos 2).ne' hB2_split.symm)
    have _ : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos P.hp_prime.pos hdB_pos)
    set x := g.minFac
    have hx_p : x.Prime := Nat.minFac_prime hg_ne1
    have hx_dvd_g : x ∣ g := Nat.minFac_dvd g
    have hx_dvd_pdB : x ∣ P.p * d_B := dvd_trans hx_dvd_g (Nat.gcd_dvd_left _ _)
    have hx_dvd_σA : x ∣ σ 1 (A ^ 2) := dvd_trans hx_dvd_g (Nat.gcd_dvd_right _ _)
    have hx_mem : x ∈ insert P.p S₀ := by
      rcases hx_p.dvd_mul.mp hx_dvd_pdB with hxp | hxdB
      · rw [(Nat.prime_dvd_prime_iff_eq hx_p P.hp_prime).mp hxp]
        exact Finset.mem_insert_self P.p S₀
      · have hdB_dvd_B0 : d_B ∣ B₀ ^ 2 := by
          rw [hdB_eq_S0]
          exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h (B₀ ^ 2))
        have hx_B0 : x ∣ B₀ := hx_p.dvd_of_dvd_pow (dvd_trans hxdB hdB_dvd_B0)
        obtain ⟨y, hyS₀, hxy⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hx_B0
        rw [(Nat.prime_dvd_prime_iff_eq hx_p (hS₀_p y hyS₀)).mp hxy]
        exact Finset.mem_insert_of_mem hyS₀
    have hσA_prod : σ 1 (A ^ 2) = ∏ z ∈ A.primeFactors, σ 1 (z ^ (2 * P.m.factorization z)) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hA_pos.ne'), Nat.primeFactors_pow A (by decide)]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      rw [Nat.factorization_pow]
      simp only [smul_apply, smul_eq_mul, hA_fac z hz]
    rw [hσA_prod] at hx_dvd_σA
    obtain ⟨z, hzA, hxz⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hx_dvd_σA
    exact ⟨x, hx_mem, z, hzA, hxz⟩
  -- Part 4 & 5: Split `A = m₁ * m₂` and bound `(P.p * (P.p + 1) * d_B)^2 * x`
  set A₁ := A.primeFactors.filter (fun y ↦ P.m.factorization y = 1)
  set A₂ := A.primeFactors.filter (fun y ↦ 2 ≤ P.m.factorization y)
  set m₁ := ∏ y ∈ A₁, y
  set m₂ := ∏ y ∈ A₂, y ^ P.m.factorization y
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (Finset.mem_filter.mp hy1).2
    have h2 := (Finset.mem_filter.mp hy2).2
    omega
  have hA_union : A₁ ∪ A₂ = A.primeFactors := by
    ext y
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      have hy_m : y ∈ P.m.primeFactors := by rw [hA_pf] at hy; exact (Finset.mem_sdiff.mp hy).1
      have hy_ge1 : 1 ≤ P.m.factorization y :=
        ((Nat.prime_of_mem_primeFactors hy_m).dvd_iff_one_le_factorization hm0).mp
          (Nat.dvd_of_mem_primeFactors hy_m)
      by_cases h1 : P.m.factorization y = 1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, by omega⟩
  have hA_eq_m12 : A = m₁ * m₂ := by
    have hA_fac_prod : ∏ y ∈ A.primeFactors, y ^ P.m.factorization y = A := by
      have h1 : ∏ y ∈ A.primeFactors, y ^ A.factorization y = A := by
        rw [← Nat.support_factorization, ← Finsupp.prod]
        exact Nat.prod_factorization_pow_eq_self hA_pos.ne'
      calc ∏ y ∈ A.primeFactors, y ^ P.m.factorization y
          = ∏ y ∈ A.primeFactors, y ^ A.factorization y :=
            Finset.prod_congr rfl fun y hy ↦ by rw [hA_fac y hy]
        _ = A := h1
    have hm1_eq : ∏ y ∈ A₁, y ^ P.m.factorization y = m₁ :=
      Finset.prod_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, pow_one]
    calc A = ∏ y ∈ A.primeFactors, y ^ P.m.factorization y := hA_fac_prod.symm
      _ = (∏ y ∈ A₁, y ^ P.m.factorization y) * (∏ y ∈ A₂, y ^ P.m.factorization y) := by
          rw [← hA_union, Finset.prod_union hA_disj]
      _ = m₁ * m₂ := by rw [hm1_eq]
  have hcop_m12 : Nat.Coprime m₁ m₂ := by
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
    have hy_p : y.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1
    have hne : x ≠ y := fun heq ↦ (Finset.disjoint_left.mp hA_disj hx) (heq ▸ hy)
    exact ((Nat.coprime_primes hx_p hy_p).mpr hne).pow_right _
  have hm₁_pos : 0 < m₁ :=
    Finset.prod_pos fun y hy ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos
  have hm₂_pos : 0 < m₂ :=
    Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos _
  set h₁ := Nat.gcd h (m₁ ^ 2)
  set h₂ := Nat.gcd h (m₂ ^ 2)
  have hhA_split : h_A = h₁ * h₂ := by
    dsimp only [h_A, h₁, h₂]
    rw [hA_eq_m12, mul_pow, gcd_mul_of_coprime_c2b (hcop_m12.pow 2 2)]
  have hh₁_le : h₁ ≤ m₁ := by
    have hdvd : h₁ ∣ m₁ := by
      refine gcd_prod_dvd_of_each_c2b
        (fun y hy ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1) ?_
      intro y hy hy2
      have hyA : y ∈ A.primeFactors := (Finset.mem_filter.mp hy).1
      have hy1 : P.m.factorization y = 1 := (Finset.mem_filter.mp hy).2
      rw [hA_pf] at hyA
      have hym : y ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hyA).1
      have hynotS : y ∉ S := (Finset.mem_sdiff.mp hyA).2
      have hyV₁ : y ∈ V₁ := Finset.mem_filter.mpr ⟨hym, hy1, hy2⟩
      exact hynotS (Finset.mem_union_right S₀ hyV₁)
    exact Nat.le_of_dvd hm₁_pos hdvd
  have hh₂_le : h₂ ≤ m₂ ^ 2 := Nat.le_of_dvd (pow_pos hm₂_pos 2) (Nat.gcd_dvd_right h (m₂ ^ 2))
  have hh₁_pos : 0 < h₁ := Nat.gcd_pos_of_pos_left _ hh_pos
  have hh₂_pos : 0 < h₂ := Nat.gcd_pos_of_pos_left _ hh_pos
  have hhA_pos : 0 < h_A := Nat.gcd_pos_of_pos_left _ hh_pos
  have hLHS_id : P.p * (P.p + 1) * d_B = 2 * P.p * B ^ 2 * h_A := by
    calc P.p * (P.p + 1) * d_B = P.p * (2 * h) * d_B := by rw [hp1]
      _ = P.p * (2 * (h_B * h_A)) * d_B := by rw [← hh_split]
      _ = 2 * P.p * (h_B * d_B) * h_A := by ring
      _ = 2 * P.p * B ^ 2 * h_A := by rw [hB2_split]
  have hn_id : n = P.p * B ^ 2 * A ^ 2 := by
    calc n = P.p * P.m ^ 2 := hn1
      _ = P.p * (B * A) ^ 2 := by rw [← hBA]
      _ = P.p * B ^ 2 * A ^ 2 := by ring
  set K := P.m / radical P.m
  have hK_ge1 : 1 ≤ K := by
    have := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).1
    omega
  have hm₂_le_K4 : m₂ ^ 2 ≤ K ^ 4 := by
    have hdvd : m₂ ^ 2 ∣ K ^ 4 := m2_sq_dvd_K_pow_four_c2b hm0 fun y hy ↦ by
      have hyA : y ∈ A.primeFactors := (Finset.mem_filter.mp hy).1
      rw [hA_pf] at hyA
      exact ⟨(Finset.mem_sdiff.mp hyA).1, (Finset.mem_filter.mp hy).2⟩
    exact Nat.le_of_dvd (pow_pos (by omega : 0 < K) 4) hdvd
  have hbound_e1 : ∀ x z, z ∈ A.primeFactors → P.m.factorization z = 1 →
      x ∣ σ 1 (z ^ (2 * P.m.factorization z)) →
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2 := by
    intro x z hzA hz1 hxz
    have hzm : z ∈ P.m.primeFactors := by rw [hA_pf] at hzA; exact (Finset.mem_sdiff.mp hzA).1
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hzm
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hzm
    have h2x_lt : 2 * x < 3 * z ^ 2 := by
      have hx_le : x ≤ σ 1 (z ^ 2) := by
        rw [hz1, mul_one] at hxz
        exact Nat.le_of_dvd (sigma_prime_pow_pos_c2b hz_p) hxz
      have h3 := two_mul_sigma_prime_pow_lt_three_mul_c2b hz_p hz_odd 2
      omega
    have hz_dvd_m1 : z ∣ m₁ := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hzA, hz1⟩)
    have hz_le_m1 : z ≤ m₁ := Nat.le_of_dvd hm₁_pos hz_dvd_m1
    have h4hA : 4 * h_A ^ 2 * x < 6 * A ^ 4 := by
      calc 4 * h_A ^ 2 * x = 2 * h_A ^ 2 * (2 * x) := by ring
        _ < 2 * h_A ^ 2 * (3 * z ^ 2) := Nat.mul_lt_mul_of_pos_left h2x_lt (by positivity)
        _ = 6 * h₁ ^ 2 * h₂ ^ 2 * z ^ 2 := by rw [hhA_split]; ring
        _ ≤ 6 * m₁ ^ 2 * (m₂ ^ 2) ^ 2 * m₁ ^ 2 := by
            have h1 : h₁ ^ 2 ≤ m₁ ^ 2 := Nat.pow_le_pow_left hh₁_le 2
            have h2 : h₂ ^ 2 ≤ (m₂ ^ 2) ^ 2 := Nat.pow_le_pow_left hh₂_le 2
            have h3 : z ^ 2 ≤ m₁ ^ 2 := Nat.pow_le_pow_left hz_le_m1 2
            exact Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) h2) h3
        _ = 6 * (m₁ * m₂) ^ 4 := by ring
        _ = 6 * A ^ 4 := by rw [← hA_eq_m12]
    calc (P.p * (P.p + 1) * d_B) ^ 2 * x
        = (2 * P.p * B ^ 2 * h_A) ^ 2 * x := by rw [hLHS_id]
      _ = (P.p ^ 2 * B ^ 4) * (4 * h_A ^ 2 * x) := by ring
      _ < (P.p ^ 2 * B ^ 4) * (6 * A ^ 4) :=
          Nat.mul_lt_mul_of_pos_left h4hA (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hB_pos 4))
      _ = 6 * (P.p * B ^ 2 * A ^ 2) ^ 2 := by ring
      _ = 6 * n ^ 2 := by rw [← hn_id]
  have hbound_all : ∀ x z, z ∈ A.primeFactors → x ∣ σ 1 (z ^ (2 * P.m.factorization z)) →
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2 * K ^ 4 ∧
      (P.p * (P.p + 1) * d_B) ^ 2 * x < 8 * n ^ 2 * K ^ 4 := by
    intro x z hzA hxz
    have h6 : (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2 * K ^ 4 := by
      have hzm : z ∈ P.m.primeFactors := by rw [hA_pf] at hzA; exact (Finset.mem_sdiff.mp hzA).1
      have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hzm
      have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hzm
      have hz_ge1 : 1 ≤ P.m.factorization z :=
        (hz_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hzm)
      by_cases hz1 : P.m.factorization z = 1
      · have hlt := hbound_e1 x z hzA hz1 hxz
        have hK4_ge1 : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K hK_ge1
        calc (P.p * (P.p + 1) * d_B) ^ 2 * x < 6 * n ^ 2 := hlt
          _ = 6 * n ^ 2 * 1 := (mul_one _).symm
          _ ≤ 6 * n ^ 2 * K ^ 4 := Nat.mul_le_mul_left _ hK4_ge1
      · have hz2 : 2 ≤ P.m.factorization z := by omega
        have h2x_lt : 2 * x < 3 * z ^ (2 * P.m.factorization z) := by
          have hx_le : x ≤ σ 1 (z ^ (2 * P.m.factorization z)) :=
            Nat.le_of_dvd (sigma_prime_pow_pos_c2b hz_p) hxz
          have h3 := two_mul_sigma_prime_pow_lt_three_mul_c2b hz_p hz_odd (2 * P.m.factorization z)
          omega
        have hz_dvd_m2 : z ^ P.m.factorization z ∣ m₂ :=
          Finset.dvd_prod_of_mem (fun y ↦ y ^ P.m.factorization y) (Finset.mem_filter.mpr ⟨hzA, hz2⟩)
        have hz_le_m2 : z ^ P.m.factorization z ≤ m₂ := Nat.le_of_dvd hm₂_pos hz_dvd_m2
        have hz2e_le : z ^ (2 * P.m.factorization z) ≤ K ^ 4 := by
          calc z ^ (2 * P.m.factorization z) = (z ^ P.m.factorization z) ^ 2 := by
                rw [← pow_mul, mul_comm]
            _ ≤ m₂ ^ 2 := Nat.pow_le_pow_left hz_le_m2 2
            _ ≤ K ^ 4 := hm₂_le_K4
        have hm1_le : m₁ ^ 2 ≤ m₁ ^ 4 := by
          have : 1 ≤ m₁ ^ 2 := pow_pos hm₁_pos 2
          calc m₁ ^ 2 = m₁ ^ 2 * 1 := (mul_one _).symm
            _ ≤ m₁ ^ 2 * m₁ ^ 2 := Nat.mul_le_mul_left _ this
            _ = m₁ ^ 4 := by ring
        have h4hA : 4 * h_A ^ 2 * x < 6 * A ^ 4 * K ^ 4 := by
          calc 4 * h_A ^ 2 * x = 2 * h_A ^ 2 * (2 * x) := by ring
            _ < 2 * h_A ^ 2 * (3 * z ^ (2 * P.m.factorization z)) :=
                Nat.mul_lt_mul_of_pos_left h2x_lt (by positivity)
            _ = 6 * h₁ ^ 2 * h₂ ^ 2 * z ^ (2 * P.m.factorization z) := by rw [hhA_split]; ring
            _ ≤ 6 * m₁ ^ 2 * (m₂ ^ 2) ^ 2 * K ^ 4 := by
                have h1 : h₁ ^ 2 ≤ m₁ ^ 2 := Nat.pow_le_pow_left hh₁_le 2
                have h2 : h₂ ^ 2 ≤ (m₂ ^ 2) ^ 2 := Nat.pow_le_pow_left hh₂_le 2
                exact Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) h2) hz2e_le
            _ ≤ 6 * m₁ ^ 4 * (m₂ ^ 2) ^ 2 * K ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hm1_le))
            _ = 6 * (m₁ * m₂) ^ 4 * K ^ 4 := by ring
            _ = 6 * A ^ 4 * K ^ 4 := by rw [← hA_eq_m12]
        calc (P.p * (P.p + 1) * d_B) ^ 2 * x
            = (2 * P.p * B ^ 2 * h_A) ^ 2 * x := by rw [hLHS_id]
          _ = (P.p ^ 2 * B ^ 4) * (4 * h_A ^ 2 * x) := by ring
          _ < (P.p ^ 2 * B ^ 4) * (6 * A ^ 4 * K ^ 4) :=
              Nat.mul_lt_mul_of_pos_left h4hA (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hB_pos 4))
          _ = 6 * (P.p * B ^ 2 * A ^ 2) ^ 2 * K ^ 4 := by ring
          _ = 6 * n ^ 2 * K ^ 4 := by rw [← hn_id]
    have h8 : (P.p * (P.p + 1) * d_B) ^ 2 * x < 8 * n ^ 2 * K ^ 4 := by
      have : 6 * n ^ 2 * K ^ 4 ≤ 8 * n ^ 2 * K ^ 4 := by
        have : 6 ≤ 8 := by decide
        calc 6 * n ^ 2 * K ^ 4 = 6 * (n ^ 2 * K ^ 4) := by ring
          _ ≤ 8 * (n ^ 2 * K ^ 4) := Nat.mul_le_mul_right _ this
          _ = 8 * n ^ 2 * K ^ 4 := by ring
      exact lt_of_lt_of_le h6 this
    exact ⟨h6, h8⟩
  exact ⟨⟨hcop, hBA, hA_gt1⟩, hdB_eq_S0, hexists, hbound_all, hbound_e1⟩

end Strategy.Proofs
