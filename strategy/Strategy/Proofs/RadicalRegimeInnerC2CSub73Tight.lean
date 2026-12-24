module

public import Strategy.Proofs.RadicalRegimeC2BAnnihilation
public import Strategy.Proofs.RadicalRegimeSub73Resultants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Inner Case `C2-C` Tight `L1` and `L2` Sub-`55/92` Radical Bounds (`RadicalRegimeInnerC2CSub73Tight`)

Proves the two unconditional tight `C2-C` radical-bound theorems `(radical n) ^ 92 < n ^ 55`
(zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only):

1. `odd_perfect_case_C2_C_tight_L1_sub_55_92` (`|L| = 1`, `r₁ ∣ r₂^2 + r₂ + 1`, Exit 4 `u = r₁`
   or Exit 5 `u ∈ w₁`),
2. `odd_perfect_case_C2_C_tight_L2_sub_55_92` (`|L| = 2`, `L = [r₂, t]`, `r₁ ∣ r₂^2 + r₂ + 1`,
   Exit 4 `u = r₁` or Exit 5 `u ∈ w₁`).

Architecture:
- **Block 1**: `rad92_of_p_n_K`, elementary `Φ₃` / prime / mutual-reciprocity / twin-root /
  unified `Tw2 & {SR1, SR2+QR1}` polytope `(U1, U2, U3)` bounds, unitary `V₁`-absorbing
  saturation & factor-destination engine.
- **Block 2**: Complete proof of `odd_perfect_case_C2_C_tight_L1_sub_55_92`.
- **Block 3**: Complete proof of `L2` Exit 4 (`u = r₁`, pure `c2_resultant_Res6` + saturation chase).
- **Block 4**: Complete proof of `L2` Exit 5 (`u ∈ w₁`) and `odd_perfect_case_C2_C_tight_L2_sub_55_92`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — `K`-Preserving Converter, Algebraic Bounds & Saturation Engine -/

/-- Master `K`-preserving converter: from `C₀ * P.p ^ a < D₀ * n ^ b * K ^ c` with
`c ≤ 2 * a`, `41 * b ≤ 8 * a`, and `D₀ ≤ C₀ * 15 ^ (2 * a - c)`, directly yields
`(radical n) ^ 82 < n ^ 49`. -/
private theorem rad92_of_p_n_K_t {n a b c C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hc_le : c ≤ 2 * a) (hexp : 41 * b ≤ 8 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - c))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ c) :
    (radical n) ^ 82 < n ^ 49 := by
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := by omega
  have hK_split : K ^ c * K ^ (2 * a - c) = K ^ (2 * a) := by
    rw [← pow_add, Nat.add_sub_of_le hc_le]
  have hK_bound : C₀ * K ^ (2 * a - c) * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := K ^ c) ?_
    calc K ^ c * (C₀ * K ^ (2 * a - c) * (radical n) ^ (2 * a))
        = C₀ * (K ^ c * K ^ (2 * a - c)) * (radical n) ^ (2 * a) := by ring
      _ = C₀ * K ^ (2 * a) * (radical n) ^ (2 * a) := by rw [hK_split]
      _ = C₀ * (K ^ 2 * (radical n) ^ 2) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = C₀ * (P.p * n) ^ a := by rw [hK2_eq]
      _ = (C₀ * P.p ^ a) * n ^ a := by rw [mul_pow]; ring
      _ < (D₀ * n ^ b * K ^ c) * n ^ a := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hperf.2 a)
      _ = K ^ c * (D₀ * (n ^ a * n ^ b)) := by ring
      _ = K ^ c * (D₀ * n ^ (a + b)) := by rw [← pow_add]
  have hD_pos : 0 < D₀ := by
    by_contra h0
    have hD0 : D₀ = 0 := by omega
    rw [hD0, zero_mul, zero_mul] at hineq
    omega
  have hrad_2a : (radical n) ^ (2 * a) < n ^ (a + b) := by
    have h15_pow : D₀ ≤ C₀ * K ^ (2 * a - c) :=
      le_trans hconst (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h15_K _))
    have hmul : D₀ * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h15_pow) hK_bound
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpow82 : ((radical n) ^ 82) ^ (2 * a) < (n ^ 49) ^ (2 * a) := by
    calc ((radical n) ^ 82) ^ (2 * a) = ((radical n) ^ (2 * a)) ^ 82 := by
          rw [← pow_mul, ← pow_mul, mul_comm 82 (2 * a)]
      _ < (n ^ (a + b)) ^ 82 := Nat.pow_lt_pow_left hrad_2a (by decide)
      _ = n ^ ((a + b) * 82) := by rw [← pow_mul]
      _ ≤ n ^ (49 * (2 * a)) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by omega)
      _ = (n ^ 49) ^ (2 * a) := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ (2 * a) (Nat.zero_le _) hpow82

/-- Upgrade from the stronger `49/82` bound to the legacy `55/92` bound (`49 * 46 ≤ 55 * 41`). -/
private theorem rad92_of_rad82_t {n : ℕ} (hperf : Nat.Perfect n)
    (h82 : (radical n) ^ 82 < n ^ 49) : (radical n) ^ 92 < n ^ 55 := by
  have hpow : ((radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
    calc ((radical n) ^ 92) ^ 41 = ((radical n) ^ 82) ^ 46 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 49) ^ 46 := pow_lt_pow_left₀ h82 (Nat.zero_le _) (by decide)
      _ = n ^ (49 * 46) := by rw [← pow_mul]
      _ ≤ n ^ (55 * 41) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow

private theorem sigma_one_prime_sq_t {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_t {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem two_mul_sigma_prime_pow_lt_three_mul_t {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem two_mul_quad_lt_three_sq_t {r : ℕ} (hr : r.Prime) (hodd : Odd r) :
    2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := by
  rw [← sigma_one_prime_sq_t hr]
  exact two_mul_sigma_prime_pow_lt_three_mul_t hr hodd 2

private theorem two_mul_lt_three_sq_of_dvd_quad_t {a x : ℕ} (hx : x.Prime) (hx_odd : Odd x)
    (hd : a ∣ x ^ 2 + x + 1) : 2 * a < 3 * x ^ 2 := by
  have hle : a ≤ x ^ 2 + x + 1 := Nat.le_of_dvd (by positivity) hd
  have hlt := two_mul_quad_lt_three_sq_t hx hx_odd
  omega

private theorem two_mul_sq_lt_sq_of_sq_dvd_quad_t {r x : ℕ}
    (hr : r.Prime) (hx : x.Prime) (hx_odd : Odd x) (hdvd : r ^ 2 ∣ x ^ 2 + x + 1) :
    2 * r ^ 2 < x ^ 2 := by
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 1 ≤ c := by
    by_contra h0; have : c = 0 := by omega
    rw [this, mul_zero] at hc; nlinarith
  have hc_ne1 : c ≠ 1 := fun h1 ↦
    phi3_quotient_not_sq hx.pos hr.pos (by rw [hc, h1, mul_one, one_mul]) ⟨1, by decide⟩
  have hx_quad_odd : Odd (x ^ 2 + x + 1) := by
    obtain ⟨t, rfl⟩ := hx_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hc_odd : Odd c := odd_of_dvd_odd_oc hx_quad_odd ⟨r ^ 2, by rw [hc, mul_comm]⟩
  have hc3 : 3 ≤ c := by obtain ⟨t, ht⟩ := hc_odd; omega
  have h3r2 : 3 * r ^ 2 ≤ x ^ 2 + x + 1 := by
    rw [hc]; calc 3 * r ^ 2 = r ^ 2 * 3 := by ring
      _ ≤ r ^ 2 * c := Nat.mul_le_mul_left _ hc3
  have h2q := two_mul_quad_lt_three_sq_t hx hx_odd
  omega

private theorem prime_mod3_eq_one_of_dvd_quad_t {a b : ℕ} (ha : a.Prime) (ha3 : a ≠ 3)
    (hdvd : a ∣ b ^ 2 + b + 1) : a % 3 = 1 := by
  have hne0 : a % 3 ≠ 0 := fun h0 ↦
    ha3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hne2 : a % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two_v4 ha h2 b hdvd
  omega

private theorem three_dvd_quad_of_mod3_eq_one_t {r : ℕ} (hr1 : r % 3 = 1) :
    3 ∣ r ^ 2 + r + 1 := by
  have hmod : (r ^ 2 + r + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq, Nat.mul_mod, hr1]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem phi3_twin_sign_split_t {m x y : ℕ} (hm : m.Prime) (hxy : x < y)
    (hx : m ∣ x ^ 2 + x + 1) (hy : m ∣ y ^ 2 + y + 1) :
    ∃ c : ℕ, 1 ≤ c ∧ (x + y + 1 = c * m ∨ y = c * m + x) := by
  have hsub : (y - x) * (x + y + 1) + (x ^ 2 + x + 1) = y ^ 2 + y + 1 := by
    zify [le_of_lt hxy]; ring
  have hdvd : m ∣ (y - x) * (x + y + 1) :=
    (Nat.dvd_add_left hx).mp (hsub.symm ▸ hy)
  rcases hm.dvd_mul.mp hdvd with h1 | h2
  · obtain ⟨c, hc⟩ := h1
    have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inr (by rw [mul_comm]; omega)⟩
  · obtain ⟨c, hc⟩ := h2
    have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inl (by rw [mul_comm]; exact hc)⟩

private theorem prime_dvd_quad_pair_lt_two_r2_t {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q < 2 * r₂ := by
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split_t hq hlt hd1 hd2
  have hq_le_cq : q ≤ c * q := Nat.le_mul_of_pos_left q hc1
  rcases hsign with hp_s | hm_s
  · have := Nat.odd_iff.mp h1; have := Nat.odd_iff.mp h2; omega
  · omega

/-- Mutual `Φ₃` reciprocity bound: if odd primes `a, b` satisfy `5 ≤ b`, `a ∣ b^2 + b + 1`,
and `b ∣ a^2 + a + 1`, then `a ^ 2 < 3 * b ^ 3`. -/
private theorem phi3_mutual_reciprocity_bound_t {a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hb_odd : Odd b) (hb5 : 5 ≤ b)
    (hab : a ∣ b ^ 2 + b + 1) (hba : b ∣ a ^ 2 + a + 1) :
    a ^ 2 < 3 * b ^ 3 := by
  obtain ⟨cb, hcb⟩ := hab
  have hcb' : cb * a = b ^ 2 + b + 1 := by rw [mul_comm]; exact hcb.symm
  have hcb_pos : 1 ≤ cb := by
    by_contra h0; have : cb = 0 := by omega
    rw [this, zero_mul] at hcb'; nlinarith
  have hb_dvd_cb : b ∣ cb ^ 2 + cb + 1 := by
    have hmul : b ∣ cb ^ 2 * (a ^ 2 + a + 1) := dvd_mul_of_dvd_right hba (cb ^ 2)
    have hid : cb ^ 2 * (a ^ 2 + a + 1) =
        b * (b ^ 3 + 2 * b ^ 2 + 3 * b + 2 + cb * (b + 1)) + (cb ^ 2 + cb + 1) := by
      calc cb ^ 2 * (a ^ 2 + a + 1) = (cb * a) ^ 2 + cb * (cb * a) + cb ^ 2 := by ring
        _ = (b ^ 2 + b + 1) ^ 2 + cb * (b ^ 2 + b + 1) + cb ^ 2 := by rw [hcb']
        _ = b * (b ^ 3 + 2 * b ^ 2 + 3 * b + 2 + cb * (b + 1)) + (cb ^ 2 + cb + 1) := by ring
    rw [hid] at hmul
    exact (Nat.dvd_add_right (dvd_mul_right b _)).mp hmul
  have hcb_ne1 : cb ≠ 1 := by
    intro h1; rw [h1] at hb_dvd_cb
    have := Nat.le_of_dvd (by decide) hb_dvd_cb; omega
  have hcb_odd : Odd cb := by
    have hodd_b2 : Odd (b ^ 2 + b + 1) := by
      obtain ⟨t, rfl⟩ := hb_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hodd_b2 ⟨a, hcb'.symm⟩
  have hcb3 : 3 ≤ cb := by obtain ⟨t, ht⟩ := hcb_odd; omega
  have h9b : 9 * b ≤ 13 * cb ^ 2 := by
    have h1 : b ≤ cb ^ 2 + cb + 1 := Nat.le_of_dvd (by positivity) hb_dvd_cb
    have h2 : 9 * (cb ^ 2 + cb + 1) ≤ 13 * cb ^ 2 := by nlinarith only [hcb3]
    omega
  have h25cb : 25 * (cb * a) ≤ 31 * b ^ 2 := by rw [hcb']; nlinarith only [hb5]
  have hmul : (9 * 25 ^ 2 * b) * a ^ 2 < (9 * 25 ^ 2 * b) * (3 * b ^ 3) := by
    calc (9 * 25 ^ 2 * b) * a ^ 2 = 25 ^ 2 * a ^ 2 * (9 * b) := by ring
      _ ≤ 25 ^ 2 * a ^ 2 * (13 * cb ^ 2) := Nat.mul_le_mul_left _ h9b
      _ = 13 * (25 * (cb * a)) ^ 2 := by ring
      _ ≤ 13 * (31 * b ^ 2) ^ 2 := Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left h25cb 2)
      _ = (13 * 31 ^ 2) * b ^ 4 := by ring
      _ < (3 * 9 * 25 ^ 2) * b ^ 4 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hb.pos 4)
      _ = (9 * 25 ^ 2 * b) * (3 * b ^ 3) := by ring
  have _ := ha
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Extracts `q ^ 2 + q + 1 = k * P.p` with `3 ∣ k`, `Odd k`, `3 ≤ k`, `17 ≤ r₁`, `73 ≤ q`,
`19 ≤ r₂`, and `29 * P.p < 10 * q ^ 2`. -/
private theorem c2_base_facts_t
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    (17 ≤ r₁ ∧ 73 ≤ q ∧ 19 ≤ r₂) ∧
    (∃ k : ℕ, 3 ≤ k ∧ 3 ∣ k ∧ Odd k ∧ q ^ 2 + q + 1 = k * P.p) ∧
    (29 * P.p < 10 * q ^ 2) ∧ (P.p < 2 * r₂ ^ 2) ∧ (q < 2 * r₂) := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
  obtain ⟨hr1_17, hq_73⟩ :=
    c2_r1_ge_17_of_p_ge_101 P.hp_prime P.hp4 (by omega) hq hq_odd hr₁ hr₁_odd hr₁_neq hp_dvd hd1
  have hr2_19 : 19 ≤ r₂ := by
    have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
  have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_t hq (by omega) hd1
  obtain ⟨k, hk⟩ := hp_dvd
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by linarith
  have h3_dvd_k : 3 ∣ k := by
    have h3q : 3 ∣ k * P.p := hk_eq ▸ three_dvd_quad_of_mod3_eq_one_t hq_mod3
    rcases Nat.prime_three.dvd_mul.mp h3q with h3k | h3p
    · exact h3k
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p; omega
  have hk_odd : Odd k := by
    have hodd_q2 : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hodd_q2 ⟨P.p, by linarith⟩
  have hk_pos : 1 ≤ k := by obtain ⟨t, ht⟩ := hk_odd; omega
  have hk_ge3 : 3 ≤ k := Nat.le_of_dvd hk_pos h3_dvd_k
  have h29p : 29 * P.p < 10 * q ^ 2 := by
    have h3p : 3 * P.p ≤ q ^ 2 + q + 1 := by
      calc 3 * P.p ≤ k * P.p := Nat.mul_le_mul_right P.p hk_ge3
        _ = q ^ 2 + q + 1 := hk_eq.symm
    nlinarith only [h3p, hq_73]
  have hq_lt_2r2 : q < 2 * r₂ := prime_dvd_quad_pair_lt_two_r2_t hq hr₁_odd hr₂_odd hlt hd1 hd2
  have hp_lt_2r2sq : P.p < 2 * r₂ ^ 2 := by nlinarith only [h29p, hq_lt_2r2]
  have _ := hα1
  exact ⟨⟨hr1_17, hq_73, hr2_19⟩, ⟨k, hk_ge3, h3_dvd_k, hk_odd, hk_eq⟩,
    h29p, hp_lt_2r2sq, hq_lt_2r2⟩

private theorem q_ndvd_h_t {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    ¬ (q ∣ P.s * P.v ^ 2) := by
  intro hqh
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_t hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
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
  have hprod : (2 * q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : (2 * q - 1) * (2 * q - 1) + 4 * q = 4 * q ^ 2 + 1 := by
    zify [show 1 ≤ 2 * q by omega]; ring
  have hq2_ge : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
  omega

/-- Combined `Tw1 / Tw2 / Tw3` disjunction: in `Tw1`, yields BOTH `q ^ 2 ≤ 32 * r₁ * r₂`
AND `q ^ 5 < 5037 * r₂ ^ 4` simultaneously. -/
private theorem twin_root_disjunction_combined_t
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq19 : 19 ≤ q) (hr1_11 : 11 ≤ r₁) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    (q ^ 2 ≤ 32 * r₁ * r₂ ∧ q ^ 5 < 5037 * r₂ ^ 4) ∨
      q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2 := by
  obtain ⟨c, hc1, hsign, hr2_le⟩ :=
    twin_root_congruence_unified hq hq_odd hr1_odd hr2_odd hr12 hk ha1 hq_r2 hr2_p1
  have hsign' : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁ := by
    rcases hsign with hp_s | ⟨_, hm_s⟩
    · exact Or.inl hp_s
    · exact Or.inr hm_s
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign' with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  set T₁ : ℕ := (c ^ 2 + c) * r₁ + c ^ 2
  set T₂ : ℕ := a₁ * (r₁ + 1)
  set T₃ : ℕ := c ^ 3 * (k + 1)
  have hsum : r₂ ≤ T₁ + T₂ + T₃ := by
    have : (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ = T₁ + T₂ + T₃ := by
      dsimp only [T₁, T₂, T₃]; ring
    omega
  by_cases h1 : T₂ ≤ T₁ ∧ T₃ ≤ T₁
  · left
    have hr2_3T1 : r₂ ≤ 3 * T₁ := by omega
    have hq5 := tw1_not_tw2_q5_lt_r2_pow4 hr1_11 hr12 hc1 hsign' ha1 hr2_3T1 h1.1
    have hT1_lt : T₁ ≤ 2 * c ^ 2 * (r₁ + 1) := by
      have hc2 : c ≤ c ^ 2 := by nlinarith only [hc1]
      dsimp only [T₁]; nlinarith only [hc2]
    have hr1_43 : 3 * (r₁ + 1) ≤ 4 * r₁ := by omega
    have hmul : (3 * r₂) * q ^ 2 ≤ (3 * r₂) * (32 * r₁ * r₂) := by
      calc (3 * r₂) * q ^ 2 = 3 * q ^ 2 * r₂ := by ring
        _ ≤ 3 * q ^ 2 * (3 * T₁) := Nat.mul_le_mul_left _ hr2_3T1
        _ ≤ 3 * q ^ 2 * (3 * (2 * c ^ 2 * (r₁ + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT1_lt)
        _ = 6 * (3 * (r₁ + 1)) * (c * q) ^ 2 := by ring
        _ ≤ 6 * (4 * r₁) * (2 * r₂) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 6 hr1_43) (Nat.pow_le_pow_left hcq_le 2)
        _ = (3 * r₂) * (32 * r₁ * r₂) := by ring
    exact ⟨Nat.le_of_mul_le_mul_left hmul (by positivity), hq5⟩
  · by_cases h2 : T₃ ≤ T₂ ∧ T₁ ≤ T₂
    · right; left
      have hr2_3T2 : r₂ ≤ 3 * T₂ := by omega
      have hrat : 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) ≤ 4 * r₁ ^ 3 := by
        have h1' : 121 * (r₁ ^ 2 + r₁ + 1) ≤ 133 * r₁ ^ 2 := by nlinarith only [hr1_11]
        have h2' : 11 * (r₁ + 1) ≤ 12 * r₁ := by omega
        have h3' := Nat.mul_le_mul h1' h2'
        nlinarith only [h3']
      calc q * r₂ ≤ q * (3 * (a₁ * (r₁ + 1))) := Nat.mul_le_mul_left q hr2_3T2
        _ = 3 * (a₁ * q) * (r₁ + 1) := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) := by rw [← ha1]
        _ ≤ 4 * r₁ ^ 3 := hrat
    · right; right
      have hr2_3T3 : r₂ ≤ 3 * T₃ := by omega
      have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
      have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
      have hmul : (361 * q ^ 2 * r₂) * (p * q) ≤ (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by
        calc (361 * q ^ 2 * r₂) * (p * q) = 361 * p * q ^ 3 * r₂ := by ring
          _ ≤ 361 * p * q ^ 3 * (3 * (c ^ 3 * (k + 1))) := Nat.mul_le_mul_left _ hr2_3T3
          _ = 361 * (3 * (k + 1)) * p * (c * q) ^ 3 := by ring
          _ ≤ 361 * (4 * k) * p * (2 * r₂) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1))
                (Nat.pow_le_pow_left hcq_le 3)
          _ = 32 * r₂ ^ 3 * (361 * (k * p)) := by ring
          _ ≤ 32 * r₂ ^ 3 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
          _ = (32 * 381) * q ^ 2 * r₂ ^ 3 := by ring
          _ ≤ (34 * 361) * q ^ 2 * r₂ ^ 3 := by
              have : 0 ≤ q ^ 2 * r₂ ^ 3 := Nat.zero_le _
              nlinarith only [this]
          _ = (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Clean monomial wrapper for `c2_reciprocal_super_rigidity` under `17 ≤ r₁`:
yields `q^3 ≤ 33 * r₁^4` (`SR1`), `(q^3 * r₁^2 ≤ 48 * r₂^4 ∧ q^2 ≤ 4 * r₁^3)` (`SR2+QR1`),
or `q^2 * r₁ ≤ 4 * r₂^2` (`QR2`). -/
private theorem c2_super_rigidity_clean_t
    {q r₁ r₂ : ℕ} (hq : q.Prime) (hr₁ : r₁.Prime) (hr₁_neq : r₁ ≠ q) (hr1_17 : 17 ≤ r₁)
    (hr12 : r₁ < r₂) (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr1_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) :
    (q ^ 3 ≤ 33 * r₁ ^ 4) ∨
    (q ^ 3 * r₁ ^ 2 ≤ 48 * r₂ ^ 4 ∧ q ^ 2 ≤ 4 * r₁ ^ 3) ∨
    (q ^ 2 * r₁ ≤ 4 * r₂ ^ 2) := by
  obtain ⟨a₁, ha1⟩ := hd1
  have ha1' : r₁ ^ 2 + r₁ + 1 = a₁ * q := by rw [mul_comm]; exact ha1
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split_t hq hr12 ⟨a₁, ha1⟩ hd2
  have hqr1 : q * r₁ ∣ r₂ ^ 2 + r₂ + 1 :=
    ((Nat.coprime_primes hq hr₁).mpr hr₁_neq.symm).mul_dvd_of_dvd_of_dvd hd2 hr1_r2
  have hrat : 289 * (r₁ ^ 2 + r₁ + 1) ≤ 307 * r₁ ^ 2 := by nlinarith only [hr1_17]
  rcases c2_reciprocal_super_rigidity hq.pos hc1 hr₁.pos hr12 ha1' hsign hqr1 with
    hSR1 | ⟨hSR2, hQR1⟩ | hQR2
  · left
    have hmul : (289 ^ 3 * r₁ ^ 2) * q ^ 3 ≤ (289 ^ 3 * r₁ ^ 2) * (33 * r₁ ^ 4) := by
      calc (289 ^ 3 * r₁ ^ 2) * q ^ 3 = 289 ^ 3 * (q ^ 3 * r₁ ^ 2) := by ring
        _ ≤ 289 ^ 3 * (27 * (r₁ ^ 2 + r₁ + 1) ^ 3) := Nat.mul_le_mul_left _ hSR1
        _ = 27 * (289 * (r₁ ^ 2 + r₁ + 1)) ^ 3 := by ring
        _ ≤ 27 * (307 * r₁ ^ 2) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hrat 3)
        _ = (27 * 307 ^ 3) * r₁ ^ 6 := by ring
        _ ≤ (33 * 289 ^ 3) * r₁ ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (289 ^ 3 * r₁ ^ 2) * (33 * r₁ ^ 4) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · right; left
    have hSR2' : q ^ 3 * r₁ ^ 2 ≤ 48 * r₂ ^ 4 := by
      calc q ^ 3 * r₁ ^ 2 = r₁ ^ 2 * q ^ 3 := by ring
        _ ≤ (r₁ ^ 2 + r₁ + 1) * q ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 48 * r₂ ^ 4 := hSR2
    have hQR1' : q ^ 2 ≤ 4 * r₁ ^ 3 := by
      have hmul : (289 ^ 2 * r₁) * q ^ 2 ≤ (289 ^ 2 * r₁) * (4 * r₁ ^ 3) := by
        calc (289 ^ 2 * r₁) * q ^ 2 = 289 ^ 2 * (q ^ 2 * r₁) := by ring
          _ ≤ 289 ^ 2 * (3 * (r₁ ^ 2 + r₁ + 1) ^ 2) := Nat.mul_le_mul_left _ hQR1
          _ = 3 * (289 * (r₁ ^ 2 + r₁ + 1)) ^ 2 := by ring
          _ ≤ 3 * (307 * r₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hrat 2)
          _ = (3 * 307 ^ 2) * r₁ ^ 4 := by ring
          _ ≤ (4 * 289 ^ 2) * r₁ ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (289 ^ 2 * r₁) * (4 * r₁ ^ 3) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    exact ⟨hSR2', hQR1'⟩
  · exact Or.inr (Or.inr hQR2)

/-- Unified convex-hull bounds `(U1, U2, U3)` holding simultaneously under `Tw2 ∧ SR1` AND
`Tw2 ∧ SR2`: `p ^ 7 ≤ 87534 * r₁ ^ 20`, `p ≤ 2 * r₂ ^ 2`, `p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4`. -/
private theorem tw2_sr12_unified_bounds_t
    {p q r₁ r₂ : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂)
    (h29p : 29 * p < 10 * q ^ 2) (hp_r2 : p < 2 * r₂ ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hSR12 : q ^ 3 ≤ 33 * r₁ ^ 4 ∨ q ^ 3 * r₁ ^ 2 ≤ 48 * r₂ ^ 4) :
    p ^ 7 ≤ 87534 * r₁ ^ 20 ∧ p ≤ 2 * r₂ ^ 2 ∧ p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4 := by
  have hU2 : p ≤ 2 * r₂ ^ 2 := le_of_lt hp_r2
  have h29p_le : 29 * p ≤ 10 * q ^ 2 := le_of_lt h29p
  rcases hSR12 with hSR1 | hSR2
  · have hp3 : p ^ 3 ≤ 45 * r₁ ^ 8 := by
      have hmul : 29 ^ 3 * p ^ 3 ≤ 29 ^ 3 * (45 * r₁ ^ 8) := by
        calc 29 ^ 3 * p ^ 3 = (29 * p) ^ 3 := by ring
          _ ≤ (10 * q ^ 2) ^ 3 := Nat.pow_le_pow_left h29p_le 3
          _ = 1000 * (q ^ 3) ^ 2 := by ring
          _ ≤ 1000 * (33 * r₁ ^ 4) ^ 2 := Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hSR1 2)
          _ = (1000 * 33 ^ 2) * r₁ ^ 8 := by ring
          _ ≤ (29 ^ 3 * 45) * r₁ ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 29 ^ 3 * (45 * r₁ ^ 8) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hU1 : p ^ 7 ≤ 87534 * r₁ ^ 20 := by
      have hr1_ge1 : 1 ≤ r₁ := hr1_pos
      have hpow3 : (p ^ 7) ^ 3 ≤ (87534 * r₁ ^ 20) ^ 3 := by
        calc (p ^ 7) ^ 3 = (p ^ 3) ^ 7 := by ring
          _ ≤ (45 * r₁ ^ 8) ^ 7 := Nat.pow_le_pow_left hp3 7
          _ = 45 ^ 7 * r₁ ^ 56 := by ring
          _ ≤ 87534 ^ 3 * r₁ ^ 56 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 87534 ^ 3 * r₁ ^ 56 * 1 := (mul_one _).symm
          _ ≤ 87534 ^ 3 * r₁ ^ 56 * r₁ ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow 4 r₁ hr1_ge1)
          _ = (87534 * r₁ ^ 20) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hpow3
    have hU3 : p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4 := by
      calc p ^ 5 = p ^ 3 * p ^ 2 := by ring
        _ ≤ (45 * r₁ ^ 8) * (2 * r₂ ^ 2) ^ 2 := Nat.mul_le_mul hp3 (Nat.pow_le_pow_left hU2 2)
        _ = 180 * r₁ ^ 8 * r₂ ^ 4 := by ring
        _ ≤ 2876 * r₁ ^ 8 * r₂ ^ 4 := by
            have : 180 ≤ 2876 := by decide
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    exact ⟨hU1, hU2, hU3⟩
  · have hq7 : q ^ 7 ≤ 12288 * r₁ ^ 10 := by
      have hmul : (r₁ ^ 2 * r₂ ^ 4) * q ^ 7 ≤ (r₁ ^ 2 * r₂ ^ 4) * (12288 * r₁ ^ 10) := by
        calc (r₁ ^ 2 * r₂ ^ 4) * q ^ 7 = (q ^ 3 * r₁ ^ 2) * (q * r₂) ^ 4 := by ring
          _ ≤ (48 * r₂ ^ 4) * (4 * r₁ ^ 3) ^ 4 :=
              Nat.mul_le_mul hSR2 (Nat.pow_le_pow_left hTw2 4)
          _ = (r₁ ^ 2 * r₂ ^ 4) * (12288 * r₁ ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hU1 : p ^ 7 ≤ 87534 * r₁ ^ 20 := by
      have hmul : 29 ^ 7 * p ^ 7 ≤ 29 ^ 7 * (87534 * r₁ ^ 20) := by
        calc 29 ^ 7 * p ^ 7 = (29 * p) ^ 7 := by ring
          _ ≤ (10 * q ^ 2) ^ 7 := Nat.pow_le_pow_left h29p_le 7
          _ = 10 ^ 7 * (q ^ 7) ^ 2 := by ring
          _ ≤ 10 ^ 7 * (12288 * r₁ ^ 10) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq7 2)
          _ = (10 ^ 7 * 12288 ^ 2) * r₁ ^ 20 := by ring
          _ ≤ (29 ^ 7 * 87534) * r₁ ^ 20 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 29 ^ 7 * (87534 * r₁ ^ 20) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hq11 : q ^ 11 ≤ 1769472 * r₂ ^ 10 := by
      have hmul : (r₁ ^ 6 * r₂ ^ 2) * q ^ 11 ≤ (r₁ ^ 6 * r₂ ^ 2) * (1769472 * r₂ ^ 10) := by
        calc (r₁ ^ 6 * r₂ ^ 2) * q ^ 11 = (q ^ 3 * r₁ ^ 2) ^ 3 * (q * r₂) ^ 2 := by ring
          _ ≤ (48 * r₂ ^ 4) ^ 3 * (4 * r₁ ^ 3) ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hSR2 3) (Nat.pow_le_pow_left hTw2 2)
          _ = (r₁ ^ 6 * r₂ ^ 2) * (1769472 * r₂ ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hp11 : p ^ 11 ≤ 25663118 * r₂ ^ 20 := by
      have hmul : 29 ^ 11 * p ^ 11 ≤ 29 ^ 11 * (25663118 * r₂ ^ 20) := by
        calc 29 ^ 11 * p ^ 11 = (29 * p) ^ 11 := by ring
          _ ≤ (10 * q ^ 2) ^ 11 := Nat.pow_le_pow_left h29p_le 11
          _ = 10 ^ 11 * (q ^ 11) ^ 2 := by ring
          _ ≤ 10 ^ 11 * (1769472 * r₂ ^ 10) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq11 2)
          _ = (10 ^ 11 * 1769472 ^ 2) * r₂ ^ 20 := by ring
          _ ≤ (29 ^ 11 * 25663118) * r₂ ^ 20 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 29 ^ 11 * (25663118 * r₂ ^ 20) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hU3 : p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4 := by
      have hpow5 : (p ^ 5) ^ 5 ≤ (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 := by
        calc (p ^ 5) ^ 5 = (p ^ 7) ^ 2 * p ^ 11 := by ring
          _ ≤ (87534 * r₁ ^ 20) ^ 2 * (25663118 * r₂ ^ 20) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hU1 2) hp11
          _ = (87534 ^ 2 * 25663118) * (r₁ ^ 40 * r₂ ^ 20) := by ring
          _ ≤ 2876 ^ 5 * (r₁ ^ 40 * r₂ ^ 20) := Nat.mul_le_mul_right _ (by norm_num)
          _ = (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 := by ring
      exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hpow5
    have _ := hp_pos; have _ := hq_pos
    exact ⟨hU1, hU2, hU3⟩

/-! ### Unitary `V₁`-Absorbing Helpers, `d_B` Induction & Saturation Engine -/

private theorem gcd_mul_of_coprime_t {h a b : ℕ} (hcop : Nat.Coprime a b) :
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

private theorem gcd_prime_sq_of_par_t {h r : ℕ} (hr : r.Prime)
    (hr_h : r ∣ h) (hr2_nh : ¬ (r ^ 2 ∣ h)) : Nat.gcd h (r ^ 2) = r := by
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_right h (r ^ 2))
  have hr_dvd_g : r ∣ Nat.gcd h (r ^ 2) := Nat.dvd_gcd hr_h (dvd_pow_self r (by decide))
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hk_eq; exact hr.not_dvd_one (hk_eq ▸ hr_dvd_g)
  have hk_ne2 : k ≠ 2 := fun h2 ↦ hr2_nh (h2 ▸ hk_eq ▸ Nat.gcd_dvd_left h (r ^ 2))
  have hk1 : k = 1 := by omega
  rw [hk_eq, hk1, pow_one]

private theorem gcd_prime_sq_of_ndvd_t {h r : ℕ} (hr : r.Prime) (hr_nh : ¬ (r ∣ h)) :
    Nat.gcd h (r ^ 2) = 1 :=
  (hr.coprime_iff_not_dvd.mpr hr_nh).symm.pow_right 2

private theorem coprime_prime_prod_t {a : ℕ} {S : Finset ℕ} (ha : a.Prime) (hnot : a ∉ S)
    (hS : ∀ x ∈ S, x.Prime) : Nat.Coprime a (∏ x ∈ S, x) :=
  Nat.Coprime.prod_right fun x hx ↦
    (Nat.coprime_primes ha (hS x hx)).mpr fun heq ↦ hnot (heq ▸ hx)

private theorem dB_insert_w1_t {h x : ℕ} {S : Finset ℕ}
    (hx : x.Prime) (hnot : x ∉ S) (hx_nh : ¬ (x ∣ h)) (hS : ∀ y ∈ S, y.Prime) :
    (∏ y ∈ insert x S, y) ^ 2 / Nat.gcd h ((∏ y ∈ insert x S, y) ^ 2) =
      x ^ 2 * ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2)) := by
  have hcop : Nat.Coprime (x ^ 2) ((∏ y ∈ S, y) ^ 2) :=
    (coprime_prime_prod_t hx hnot hS).pow 2 2
  rw [Finset.prod_insert hnot, mul_pow, gcd_mul_of_coprime_t hcop,
    gcd_prime_sq_of_ndvd_t hx hx_nh, one_mul]
  exact Nat.mul_div_assoc (x ^ 2) (Nat.gcd_dvd_right h _)

private theorem dB_insert_s1_t {h x : ℕ} {S : Finset ℕ}
    (hx : x.Prime) (hnot : x ∉ S) (hx_h : x ∣ h) (hx2_nh : ¬ (x ^ 2 ∣ h))
    (hS : ∀ y ∈ S, y.Prime) :
    (∏ y ∈ insert x S, y) ^ 2 / Nat.gcd h ((∏ y ∈ insert x S, y) ^ 2) =
      x * ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2)) := by
  have hcop : Nat.Coprime (x ^ 2) ((∏ y ∈ S, y) ^ 2) :=
    (coprime_prime_prod_t hx hnot hS).pow 2 2
  rw [Finset.prod_insert hnot, mul_pow, gcd_mul_of_coprime_t hcop,
    gcd_prime_sq_of_par_t hx hx_h hx2_nh]
  have hgx : x ∣ x ^ 2 := dvd_pow_self x (by decide)
  have hgs : Nat.gcd h ((∏ y ∈ S, y) ^ 2) ∣ (∏ y ∈ S, y) ^ 2 := Nat.gcd_dvd_right h _
  have hx_eq : x ^ 2 = x * x := sq x
  have hpos_x : 0 < x := hx.pos
  have hpos_g : 0 < Nat.gcd h ((∏ y ∈ S, y) ^ 2) :=
    Nat.gcd_pos_of_pos_right h (pow_pos (Finset.prod_pos fun y hy ↦ (hS y hy).pos) 2)
  have hcancel : (x * Nat.gcd h ((∏ y ∈ S, y) ^ 2)) *
      (x * ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2))) =
      x ^ 2 * (∏ y ∈ S, y) ^ 2 := by
    calc (x * Nat.gcd h ((∏ y ∈ S, y) ^ 2)) *
          (x * ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2)))
        = (x * x) * (Nat.gcd h ((∏ y ∈ S, y) ^ 2) *
            ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2))) := by ring
      _ = x ^ 2 * (∏ y ∈ S, y) ^ 2 := by rw [← hx_eq, Nat.mul_div_cancel' hgs]
  rw [← hcancel, Nat.mul_div_cancel_left _ (Nat.mul_pos hpos_x hpos_g)]

private theorem dB_insert_ge_mul_t {h x : ℕ} {S : Finset ℕ}
    (hx : x.Prime) (hnot : x ∉ S) (hx2_nh : ¬ (x ^ 2 ∣ h)) (hS : ∀ y ∈ S, y.Prime) :
    x * ((∏ y ∈ S, y) ^ 2 / Nat.gcd h ((∏ y ∈ S, y) ^ 2)) ≤
      (∏ y ∈ insert x S, y) ^ 2 / Nat.gcd h ((∏ y ∈ insert x S, y) ^ 2) := by
  by_cases hxh : x ∣ h
  · rw [dB_insert_s1_t hx hnot hxh hx2_nh hS]
  · rw [dB_insert_w1_t hx hnot hxh hS]
    have hx_le : x ≤ x ^ 2 := by rw [sq]; exact Nat.le_mul_self x
    exact Nat.mul_le_mul_right _ hx_le

private theorem dB_singleton_w1_t {h x : ℕ} (hx : x.Prime) (hx_nh : ¬ (x ∣ h)) :
    (∏ y ∈ ({x} : Finset ℕ), y) ^ 2 / Nat.gcd h ((∏ y ∈ ({x} : Finset ℕ), y) ^ 2) = x ^ 2 := by
  simp only [Finset.prod_singleton, gcd_prime_sq_of_ndvd_t hx hx_nh, Nat.div_one]

/-- Zero-`K` base lower bound for ANY `S₀` with `hS₀`: `P.p ^ 2 * d_B < 2 * n`. -/
private theorem unitary_base_n_bound_t
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    let d_B := (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2)
    P.p ^ 2 * d_B < 2 * n := by
  intro d_B
  obtain ⟨⟨hcop, hBA, _⟩, hdB_eq, _, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  set V₁ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2)
  set B := (∏ x ∈ S₀, x) * (∏ x ∈ V₁, x)
  set A := P.m / B
  set h := P.s * P.v ^ 2
  set h_B := Nat.gcd h (B ^ 2)
  set h_A := Nat.gcd h (A ^ 2)
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hBA; omega
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hBA; omega
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
    rw [← mul_pow, hBA, hm2_eq]; exact dvd_mul_right h P.index
  have hh_split : h_B * h_A = h :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop.pow 2 2)).mpr hh_dvd
  have hB2_split : h_B * (B ^ 2 / h_B) = B ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hhA_le : h_A ≤ A ^ 2 := Nat.le_of_dvd (pow_pos hA_pos 2) (Nat.gcd_dvd_right h (A ^ 2))
  have hdB_pos : 0 < d_B := by
    have hB0_pos : 0 < ∏ x ∈ S₀, x :=
      Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors (hS₀ x hx).1).pos
    have hmul : Nat.gcd h ((∏ x ∈ S₀, x) ^ 2) * d_B = (∏ x ∈ S₀, x) ^ 2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right h _)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; exact (pow_pos hB0_pos 2).ne' hmul.symm
  have hlt : P.p ^ 2 * d_B < P.p * (P.p + 1) * d_B := by
    have h1 : P.p ^ 2 < P.p * (P.p + 1) := by have := P.hp_prime.pos; nlinarith
    exact Nat.mul_lt_mul_of_pos_right h1 hdB_pos
  have hle : P.p * (P.p + 1) * d_B ≤ 2 * n := by
    have hdB_eq' : B ^ 2 / h_B = d_B := hdB_eq
    calc P.p * (P.p + 1) * d_B = P.p * (2 * h) * (B ^ 2 / h_B) := by rw [hp1, ← hdB_eq']
      _ = P.p * (2 * (h_B * h_A)) * (B ^ 2 / h_B) := by rw [← hh_split]
      _ = 2 * P.p * (h_B * (B ^ 2 / h_B)) * h_A := by ring
      _ = 2 * P.p * B ^ 2 * h_A := by rw [hB2_split]
      _ ≤ 2 * P.p * B ^ 2 * A ^ 2 := Nat.mul_le_mul_left _ hhA_le
      _ = 2 * (P.p * (B * A) ^ 2) := by ring
      _ = 2 * (P.p * P.m ^ 2) := by rw [hBA]
      _ = 2 * n := by rw [← hn1]
  exact lt_of_lt_of_le hlt hle

/-- If `z ∈ P.m.primeFactors`, `2 ≤ P.m.factorization z`, and `x ∣ σ 1 (z ^ (2 * e_z))`,
then `2 * x < 3 * (P.m / radical P.m) ^ 4`. -/
private theorem e_ge_two_K_bound_t
    {n z x : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hz_mem : z ∈ P.m.primeFactors) (hz2 : 2 ≤ P.m.factorization z)
    (hxz : x ∣ σ 1 (z ^ (2 * P.m.factorization z))) :
    2 * x < 3 * (P.m / radical P.m) ^ 4 := by
  have hm0 : P.m ≠ 0 := (m_pos_oc P).ne'
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_mem
  set K := P.m / radical P.m
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK0 : K ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hKm; exact hm0 hKm.symm
  have hrad_fac : (radical P.m).factorization z = 1 := by
    unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization z =
        ∑ p ∈ P.m.primeFactors, if z = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]; simp only [hz_mem, ↓reduceIte]
  have hK_fac : P.m.factorization z = K.factorization z + 1 := by
    rw [← hKm, Nat.factorization_mul hK0 hrad_pos.ne', add_apply, hrad_fac]
  have hpow_dvd : z ^ (2 * P.m.factorization z) ∣ K ^ 4 := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hz_p.ne_zero) (pow_ne_zero 4 hK0)]
    intro q
    rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hz_p.factorization, Finsupp.single_apply]
    split_ifs with hq
    · subst hq; omega
    · simp
  have hpow_le : z ^ (2 * P.m.factorization z) ≤ K ^ 4 :=
    Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hK0) 4) hpow_dvd
  have hx_le : x ≤ σ 1 (z ^ (2 * P.m.factorization z)) :=
    Nat.le_of_dvd (sigma_prime_pow_pos_t hz_p) hxz
  have h3 := two_mul_sigma_prime_pow_lt_three_mul_t hz_p hz_odd (2 * P.m.factorization z)
  have h3le : 3 * z ^ (2 * P.m.factorization z) ≤ 3 * K ^ 4 := Nat.mul_le_mul_left 3 hpow_le
  omega

/-- For `V₁ = P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x^2 ∣ h)` and any
`s₁ ∣ h` (`0 < s₁`) with `∀ p ∈ V₁, ¬ (p ∣ s₁)`, we have `s₁ * σ 1 ((∏ x ∈ V₁, x) ^ 2) < P.p`. -/
private theorem v1_sigma_lt_p_t
    {n s₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hs1_pos : 0 < s₁) (hs1_h : s₁ ∣ P.s * P.v ^ 2)
    (hs1_cop : ∀ p ∈ P.m.primeFactors.filter
        (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2), ¬ (p ∣ s₁)) :
    let V₁ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2)
    s₁ * σ 1 ((∏ x ∈ V₁, x) ^ 2) < P.p := by
  intro V₁
  set V := ∏ x ∈ V₁, x
  have hm0 : P.m ≠ 0 := (m_pos_oc P).ne'
  have hV₁_p : ∀ x ∈ V₁, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hV_pos : 0 < V := Finset.prod_pos fun x hx ↦ (hV₁_p x hx).pos
  have hV_dvd_rad : V ∣ radical P.m := by
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).1
  have hV_dvd_m : V ∣ P.m := dvd_trans hV_dvd_rad (radical_dvd_self hm0).1
  have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm0).2
  have hV_le_rad : V ≤ radical P.m := Nat.le_of_dvd hrad_pos hV_dvd_rad
  have hV_lt : V < P.m := by omega
  have hV2_dvd_h : V ^ 2 ∣ P.s * P.v ^ 2 := by
    have haux : ∀ S : Finset ℕ, (∀ x ∈ S, x.Prime ∧ x ^ 2 ∣ P.s * P.v ^ 2) →
        (∏ x ∈ S, x) ^ 2 ∣ P.s * P.v ^ 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hS
        have ha_p := (hS a (Finset.mem_insert_self a s)).1
        have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ (hS x (Finset.mem_insert_of_mem hx)).1
        have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) :=
          (coprime_prime_prod_t ha_p ha hs_p).pow 2 2
        rw [Finset.prod_insert ha, mul_pow]
        exact hcop.mul_dvd_of_dvd_of_dvd (hS a (Finset.mem_insert_self a s)).2
          (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
    exact haux V₁ fun x hx ↦ ⟨hV₁_p x hx, (Finset.mem_filter.mp hx).2.2⟩
  have hcop_sV : Nat.Coprime s₁ (V ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    refine Nat.Coprime.prod_right fun x hx ↦ ?_
    exact ((hV₁_p x hx).coprime_iff_not_dvd.mpr (hs1_cop x hx)).symm
  have hsV_le : s₁ * V ^ 2 ≤ P.s * P.v ^ 2 :=
    Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
      (hcop_sV.mul_dvd_of_dvd_of_dvd hs1_h hV2_dvd_h)
  have _ := hs1_pos
  exact sigma_div_sq_lt_p_of_sq_dvd_h P hα1 hV_pos hV_dvd_m hV_lt hsV_le

private theorem squarefree_prod_primes_t {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    Squarefree (∏ x ∈ S, x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul (coprime_prime_prod_t ha_p ha hs_p)).mpr ⟨ha_p.squarefree, ih hs_p⟩

private theorem sigma_prod_sq_primes_t {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    σ 1 ((∏ x ∈ S, x) ^ 2) = ∏ x ∈ S, (x ^ 2 + x + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) :=
      (coprime_prime_prod_t ha_p ha hs_p).pow 2 2
    rw [Finset.prod_insert ha, mul_pow, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_sq_t ha_p, ih hs_p, Finset.prod_insert ha]

/-- Core factorization of `σ 1 (P.m ^ 2) = σ 1 (B ^ 2) * σ 1 (A ^ 2) = P.p * d_B * d_A`
for `B = (∏ S₀) * (∏ V₁)` and `A = P.m / B`, together with `σ 1 (B ^ 2)` and `σ 1 (A ^ 2)`
product expansions. -/
private theorem unitary_v1_sigma_eq_t
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    let V₁ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2)
    let B₀ := ∏ x ∈ S₀, x
    let V := ∏ x ∈ V₁, x
    let B := B₀ * V
    let A := P.m / B
    let d_B := B₀ ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B₀ ^ 2)
    let d_A := A ^ 2 / Nat.gcd (P.s * P.v ^ 2) (A ^ 2)
    Nat.Coprime B A ∧ B * A = P.m ∧
    σ 1 (B ^ 2) = (∏ x ∈ S₀, (x ^ 2 + x + 1)) * σ 1 (V ^ 2) ∧
    σ 1 (A ^ 2) = ∏ z ∈ A.primeFactors, σ 1 (z ^ (2 * P.m.factorization z)) ∧
    σ 1 (B ^ 2) * σ 1 (A ^ 2) = P.p * d_B * d_A ∧
    (∀ z ∈ A.primeFactors, z ∈ P.m.primeFactors ∧ z ∉ S₀ ∧
      (P.m.factorization z = 1 → ¬ (z ^ 2 ∣ P.s * P.v ^ 2))) := by
  intro V₁ B₀ V B A d_B d_A
  obtain ⟨⟨hcop, hBA, hA_gt1⟩, hdB_eq, _, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hS₀_p : ∀ x ∈ S₀, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS₀ x hx).1
  have hV₁_p : ∀ x ∈ V₁, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hdisj : Disjoint S₀ V₁ := by
    rw [Finset.disjoint_left]; intro x hx0 hxV
    exact (hS₀ x hx0).2.2 (Finset.mem_filter.mp hxV).2.2
  have hcop_BV : Nat.Coprime B₀ V := by
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hne : x ≠ y := fun heq ↦ (Finset.disjoint_left.mp hdisj hx) (heq ▸ hy)
    exact (Nat.coprime_primes (hS₀_p x hx) (hV₁_p y hy)).mpr hne
  have hσB : σ 1 (B ^ 2) = (∏ x ∈ S₀, (x ^ 2 + x + 1)) * σ 1 (V ^ 2) := by
    dsimp only [B]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_BV.pow 2 2),
      sigma_prod_sq_primes_t hS₀_p]
  have hB_pos : 0 < B :=
    Nat.mul_pos (Finset.prod_pos fun x hx ↦ (hS₀_p x hx).pos)
      (Finset.prod_pos fun x hx ↦ (hV₁_p x hx).pos)
  have hA_pos : 0 < A := by
    have hA_gt1' : 1 < A := hA_gt1
    omega
  have hA_fac : ∀ z ∈ A.primeFactors, A.factorization z = P.m.factorization z := by
    intro z hz
    have hcop_zB : Nat.Coprime z B := by
      have hz_p := Nat.prime_of_mem_primeFactors hz
      exact (Nat.coprime_of_dvd' fun k hk hkz hkB ↦
        (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸
          Nat.dvd_gcd hkB (dvd_trans hkz (Nat.dvd_of_mem_primeFactors hz)))
    have hBz0 : B.factorization z = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        (Nat.prime_of_mem_primeFactors hz).not_dvd_one (Nat.dvd_gcd (dvd_refl z) h |>.trans
          (by rw [hcop_zB.gcd_eq_one]))
    rw [← hBA, Nat.factorization_mul hB_pos.ne' hA_pos.ne', add_apply, hBz0, zero_add]
  have hσA : σ 1 (A ^ 2) = ∏ z ∈ A.primeFactors, σ 1 (z ^ (2 * P.m.factorization z)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hA_pos.ne'), Nat.primeFactors_pow A (by decide)]
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hA_fac z hz]
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by rw [← mul_pow, hBA, hm2_eq]; exact dvd_mul_right h P.index
  have hh_split : Nat.gcd h (B ^ 2) * Nat.gcd h (A ^ 2) = h :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop.pow 2 2)).mpr hh_dvd
  have hB2_split : Nat.gcd h (B ^ 2) * d_B = B ^ 2 := by
    have hdB_eq' : B ^ 2 / Nat.gcd h (B ^ 2) = d_B := hdB_eq
    rw [← hdB_eq']
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hA2_split : Nat.gcd h (A ^ 2) * d_A = A ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (A ^ 2))
  have hidx_eq : P.index = d_B * d_A := by
    have hmul : h * P.index = h * (d_B * d_A) := by
      calc h * P.index = P.m ^ 2 := hm2_eq.symm
        _ = B ^ 2 * A ^ 2 := by rw [← hBA, mul_pow]
        _ = (Nat.gcd h (B ^ 2) * d_B) * (Nat.gcd h (A ^ 2) * d_A) :=
            congrArg₂ (· * ·) hB2_split.symm hA2_split.symm
        _ = (Nat.gcd h (B ^ 2) * Nat.gcd h (A ^ 2)) * (d_B * d_A) := by ring
        _ = h * (d_B * d_A) := by rw [hh_split]
    exact Nat.eq_of_mul_eq_mul_left hh_pos hmul
  have hσ_eq : σ 1 (B ^ 2) * σ 1 (A ^ 2) = P.p * d_B * d_A := by
    calc σ 1 (B ^ 2) * σ 1 (A ^ 2)
        = σ 1 (B ^ 2 * A ^ 2) := (isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)).symm
      _ = σ 1 (P.m ^ 2) := by rw [← mul_pow, hBA]
      _ = P.p * P.index := hσm_eq
      _ = P.p * d_B * d_A := by rw [hidx_eq]; ring
  have hA_mem : ∀ z ∈ A.primeFactors, z ∈ P.m.primeFactors ∧ z ∉ S₀ ∧
      (P.m.factorization z = 1 → ¬ (z ^ 2 ∣ h)) := by
    intro z hz
    have hz_p := Nat.prime_of_mem_primeFactors hz
    have hz_dvd_A : z ∣ A := Nat.dvd_of_mem_primeFactors hz
    have hz_m : z ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hz_p, dvd_trans hz_dvd_A ⟨B, by rw [mul_comm, hBA]⟩, (m_pos_oc P).ne'⟩
    have hz_notB : ¬ (z ∣ B) := fun hB' ↦
      hz_p.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hcop ▸ Nat.dvd_gcd hB' hz_dvd_A)
    have hz_notS0 : z ∉ S₀ := fun h0 ↦
      hz_notB (dvd_trans (Finset.dvd_prod_of_mem _ h0) (dvd_mul_right B₀ V))
    have hz_notV1 : P.m.factorization z = 1 → ¬ (z ^ 2 ∣ h) := fun h1 h2 ↦ by
      have hzV : z ∈ V₁ := Finset.mem_filter.mpr ⟨hz_m, h1, h2⟩
      exact hz_notB (dvd_trans (Finset.dvd_prod_of_mem _ hzV) (dvd_mul_left V B₀))
    exact ⟨hz_m, hz_notS0, hz_notV1⟩
  exact ⟨hcop, hBA, hσB, hσA, hσ_eq, hA_mem⟩

/-- Saturation Lemma 1: if `q ∈ S₀` (`P.p ∣ q^2 + q + 1`), then `P.p` cannot divide `σ(A^2)`. -/
private theorem escape_prime_not_p_t
    {n q z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2))
    (hqS : q ∈ S₀) (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hzA : z ∈ (P.m / ((∏ x ∈ S₀, x) *
      ∏ x ∈ P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2), x)).primeFactors)
    (hpz : P.p ∣ σ 1 (z ^ (2 * P.m.factorization z))) : False := by
  obtain ⟨_, hBA, hσB, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  set V₁ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2)
  set B₀ := ∏ x ∈ S₀, x
  set V := ∏ x ∈ V₁, x
  set A := P.m / (B₀ * V)
  have hp_σB : P.p ∣ σ 1 ((B₀ * V) ^ 2) := by
    rw [hσB]; exact dvd_mul_of_dvd_left (dvd_trans hp_dvd_q (Finset.dvd_prod_of_mem (fun w ↦ w ^ 2 + w + 1) hqS)) _
  have hp_σA : P.p ∣ σ 1 (A ^ 2) := by
    rw [hσA]; exact dvd_trans hpz (Finset.dvd_prod_of_mem _ hzA)
  have hp2 : P.p ^ 2 ∣ P.p * (B₀ ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B₀ ^ 2)) *
      (A ^ 2 / Nat.gcd (P.s * P.v ^ 2) (A ^ 2)) := by
    rw [← hσ_eq, sq]; exact mul_dvd_mul hp_σB hp_σA
  have hp_dvd_dBdA : P.p ∣ (B₀ ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B₀ ^ 2)) *
      (A ^ 2 / Nat.gcd (P.s * P.v ^ 2) (A ^ 2)) := by
    rw [sq, mul_assoc] at hp2
    exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hp2
  have hdvd_m2 : (B₀ ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B₀ ^ 2)) *
      (A ^ 2 / Nat.gcd (P.s * P.v ^ 2) (A ^ 2)) ∣ P.m ^ 2 := by
    have h1 : B₀ ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B₀ ^ 2) ∣ B₀ ^ 2 :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have h2 : A ^ 2 / Nat.gcd (P.s * P.v ^ 2) (A ^ 2) ∣ A ^ 2 :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have h3 : B₀ ^ 2 * A ^ 2 ∣ (B₀ * V * A) ^ 2 := by
      refine ⟨V ^ 2, by ring⟩
    rw [hBA] at h3
    exact dvd_trans (mul_dvd_mul h1 h2) h3
  have hp_dvd_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hp_dvd_dBdA hdvd_m2)
  exact P.hp_prime.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp P.hcop ▸ Nat.dvd_gcd (dvd_refl P.p) hp_dvd_m)

/-- Saturation Lemma 2: for `x ∈ S₀` with `x ∣ h` (hence `x ∥ h`), if `x ∣ σ(B^2)`, then `x ∤ σ(A^2)`. -/
private theorem escape_prime_not_sat_s1_t
    {n x z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ y ∈ S₀, y ∈ P.m.primeFactors ∧ P.m.factorization y = 1 ∧
      ¬ (y ^ 2 ∣ P.s * P.v ^ 2))
    (hxS : x ∈ S₀) (hx_h : x ∣ P.s * P.v ^ 2)
    (hx_sat : x ∣ σ 1 (((∏ y ∈ S₀, y) *
      ∏ y ∈ P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2), y) ^ 2))
    (hzA : z ∈ (P.m / ((∏ y ∈ S₀, y) *
      ∏ y ∈ P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2), y)).primeFactors)
    (hxz : x ∣ σ 1 (z ^ (2 * P.m.factorization z))) : False := by
  obtain ⟨hcop, _, _, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  set V₁ := P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2)
  set B₀ := ∏ y ∈ S₀, y
  set V := ∏ y ∈ V₁, y
  set A := P.m / (B₀ * V)
  set h := P.s * P.v ^ 2
  set d_B := B₀ ^ 2 / Nat.gcd h (B₀ ^ 2)
  set d_A := A ^ 2 / Nat.gcd h (A ^ 2)
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hxS).1
  have hx_σA : x ∣ σ 1 (A ^ 2) := by rw [hσA]; exact dvd_trans hxz (Finset.dvd_prod_of_mem _ hzA)
  have hx2 : x ^ 2 ∣ P.p * d_B * d_A := by rw [← hσ_eq, sq]; exact mul_dvd_mul hx_sat hx_σA
  -- Compute `d_B = x * d_rest` where `¬ (x ∣ d_rest)`
  have hx_not_er : x ∉ S₀.erase x := Finset.notMem_erase x S₀
  have hS_er_p : ∀ y ∈ S₀.erase x, y.Prime :=
    fun y hy ↦ Nat.prime_of_mem_primeFactors (hS₀ y (Finset.mem_erase.mp hy).2).1
  have hdB_split : d_B = x * ((∏ y ∈ S₀.erase x, y) ^ 2 / Nat.gcd h ((∏ y ∈ S₀.erase x, y) ^ 2)) := by
    have hins : insert x (S₀.erase x) = S₀ := Finset.insert_erase hxS
    dsimp only [d_B, B₀]
    conv_lhs => rw [← hins]
    exact dB_insert_s1_t hx_p hx_not_er hx_h (hS₀ x hxS).2.2 hS_er_p
  set d_rest := (∏ y ∈ S₀.erase x, y) ^ 2 / Nat.gcd h ((∏ y ∈ S₀.erase x, y) ^ 2)
  rw [hdB_split] at hx2
  have hx_dvd_rest : x ∣ P.p * d_rest * d_A := by
    have hmul : x * x ∣ x * (P.p * d_rest * d_A) := by
      calc x * x = x ^ 2 := (sq x).symm
        _ ∣ P.p * (x * d_rest) * d_A := hx2
        _ = x * (P.p * d_rest * d_A) := by ring
    exact (Nat.mul_dvd_mul_iff_left hx_p.pos).mp hmul
  have hx_ndvd_p : ¬ (x ∣ P.p) := fun h1 ↦
    hx_p.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp P.hcop ▸
      Nat.dvd_gcd h1 (Nat.dvd_of_mem_primeFactors (hS₀ x hxS).1))
  have hx_ndvd_drest : ¬ (x ∣ d_rest) := fun h1 ↦ by
    have hd1 : d_rest ∣ (∏ y ∈ S₀.erase x, y) ^ 2 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have hx_prod : x ∣ ∏ y ∈ S₀.erase x, y := hx_p.dvd_of_dvd_pow (dvd_trans h1 hd1)
    exact hx_p.not_dvd_one ((coprime_prime_prod_t hx_p hx_not_er hS_er_p).gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl x) hx_prod)
  have hx_ndvd_dA : ¬ (x ∣ d_A) := fun h1 ↦ by
    have hx_A : x ∣ A := hx_p.dvd_of_dvd_pow (dvd_trans h1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
    have hx_B : x ∣ B₀ * V := dvd_trans (Finset.dvd_prod_of_mem _ hxS) (dvd_mul_right B₀ V)
    exact hx_p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hx_B hx_A)
  rcases hx_p.dvd_mul.mp hx_dvd_rest with hpd | hdA
  · rcases hx_p.dvd_mul.mp hpd with hp | hd
    · exact hx_ndvd_p hp
    · exact hx_ndvd_drest hd
  · exact hx_ndvd_dA hdA

/-- Saturation Lemma 3: for `x ∈ S₀` with `¬ (x ∣ h)`, if `x ^ 2 ∣ σ(B^2)`, then `x ∤ σ(A^2)`. -/
private theorem escape_prime_not_sat_w1_t
    {n x z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ y ∈ S₀, y ∈ P.m.primeFactors ∧ P.m.factorization y = 1 ∧
      ¬ (y ^ 2 ∣ P.s * P.v ^ 2))
    (hxS : x ∈ S₀) (hx_nh : ¬ (x ∣ P.s * P.v ^ 2))
    (hx_sat : x ^ 2 ∣ σ 1 (((∏ y ∈ S₀, y) *
      ∏ y ∈ P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2), y) ^ 2))
    (hzA : z ∈ (P.m / ((∏ y ∈ S₀, y) *
      ∏ y ∈ P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2), y)).primeFactors)
    (hxz : x ∣ σ 1 (z ^ (2 * P.m.factorization z))) : False := by
  obtain ⟨hcop, _, _, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  set V₁ := P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ P.s * P.v ^ 2)
  set B₀ := ∏ y ∈ S₀, y
  set V := ∏ y ∈ V₁, y
  set A := P.m / (B₀ * V)
  set h := P.s * P.v ^ 2
  set d_B := B₀ ^ 2 / Nat.gcd h (B₀ ^ 2)
  set d_A := A ^ 2 / Nat.gcd h (A ^ 2)
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hxS).1
  have hx_σA : x ∣ σ 1 (A ^ 2) := by rw [hσA]; exact dvd_trans hxz (Finset.dvd_prod_of_mem _ hzA)
  have hx3 : x ^ 3 ∣ P.p * d_B * d_A := by
    rw [← hσ_eq, show x ^ 3 = x ^ 2 * x by ring]; exact mul_dvd_mul hx_sat hx_σA
  have hx_not_er : x ∉ S₀.erase x := Finset.notMem_erase x S₀
  have hS_er_p : ∀ y ∈ S₀.erase x, y.Prime :=
    fun y hy ↦ Nat.prime_of_mem_primeFactors (hS₀ y (Finset.mem_erase.mp hy).2).1
  have hdB_split : d_B = x ^ 2 * ((∏ y ∈ S₀.erase x, y) ^ 2 / Nat.gcd h ((∏ y ∈ S₀.erase x, y) ^ 2)) := by
    have hins : insert x (S₀.erase x) = S₀ := Finset.insert_erase hxS
    dsimp only [d_B, B₀]
    conv_lhs => rw [← hins]
    exact dB_insert_w1_t hx_p hx_not_er hx_nh hS_er_p
  set d_rest := (∏ y ∈ S₀.erase x, y) ^ 2 / Nat.gcd h ((∏ y ∈ S₀.erase x, y) ^ 2)
  rw [hdB_split] at hx3
  have hx_dvd_rest : x ∣ P.p * d_rest * d_A := by
    have hmul : x ^ 2 * x ∣ x ^ 2 * (P.p * d_rest * d_A) := by
      calc x ^ 2 * x = x ^ 3 := by ring
        _ ∣ P.p * (x ^ 2 * d_rest) * d_A := hx3
        _ = x ^ 2 * (P.p * d_rest * d_A) := by ring
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hx_p.pos 2)).mp hmul
  have hx_ndvd_p : ¬ (x ∣ P.p) := fun h1 ↦
    hx_p.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp P.hcop ▸
      Nat.dvd_gcd h1 (Nat.dvd_of_mem_primeFactors (hS₀ x hxS).1))
  have hx_ndvd_drest : ¬ (x ∣ d_rest) := fun h1 ↦ by
    have hd1 : d_rest ∣ (∏ y ∈ S₀.erase x, y) ^ 2 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have hx_prod : x ∣ ∏ y ∈ S₀.erase x, y := hx_p.dvd_of_dvd_pow (dvd_trans h1 hd1)
    exact hx_p.not_dvd_one ((coprime_prime_prod_t hx_p hx_not_er hS_er_p).gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl x) hx_prod)
  have hx_ndvd_dA : ¬ (x ∣ d_A) := fun h1 ↦ by
    have hx_A : x ∣ A := hx_p.dvd_of_dvd_pow (dvd_trans h1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
    have hx_B : x ∣ B₀ * V := dvd_trans (Finset.dvd_prod_of_mem _ hxS) (dvd_mul_right B₀ V)
    exact hx_p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hx_B hx_A)
  rcases hx_p.dvd_mul.mp hx_dvd_rest with hpd | hdA
  · rcases hx_p.dvd_mul.mp hpd with hp | hd
    · exact hx_ndvd_p hp
    · exact hx_ndvd_drest hd
  · exact hx_ndvd_dA hdA

/-- Convenience: `x ∣ σ(B^2)` from a single witness `y ∈ S₀` with `x ∣ y^2 + y + 1`. -/
private theorem dvd_sigma_B_of_mem_S0_t
    {n x y : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hyS : y ∈ S₀) (hxy : x ∣ y ^ 2 + y + 1) :
    x ∣ σ 1 (((∏ w ∈ S₀, w) *
      ∏ w ∈ P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
  obtain ⟨_, _, hσB, _, _, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  rw [hσB]
  exact dvd_mul_of_dvd_left (dvd_trans hxy (Finset.dvd_prod_of_mem (fun w ↦ w ^ 2 + w + 1) hyS)) _

/-- Convenience: `x^2 ∣ σ(B^2)` from two distinct witnesses `y₁ ≠ y₂ ∈ S₀`. -/
private theorem sq_dvd_sigma_B_of_two_mem_S0_t
    {n x y₁ y₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hy₁ : y₁ ∈ S₀) (hy₂ : y₂ ∈ S₀) (hne : y₁ ≠ y₂)
    (h1 : x ∣ y₁ ^ 2 + y₁ + 1) (h2 : x ∣ y₂ ^ 2 + y₂ + 1) :
    x ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) *
      ∏ w ∈ P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
  obtain ⟨_, _, hσB, _, _, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  rw [hσB]
  have hprod : (y₁ ^ 2 + y₁ + 1) * (y₂ ^ 2 + y₂ + 1) ∣ ∏ w ∈ S₀, (w ^ 2 + w + 1) := by
    have hsub : ({y₁, y₂} : Finset ℕ) ⊆ S₀ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun w ↦ w ^ 2 + w + 1) hsub
    rwa [Finset.prod_pair hne] at hd
  exact dvd_mul_of_dvd_left (dvd_trans (by rw [sq]; exact mul_dvd_mul h1 h2) hprod) _

/-- Convenience: `x^2 ∣ σ(B^2)` from one witness `y ∈ S₀` with `x^2 ∣ y^2 + y + 1`. -/
private theorem sq_dvd_sigma_B_of_sq_mem_S0_t
    {n x y : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hy : y ∈ S₀) (h1 : x ^ 2 ∣ y ^ 2 + y + 1) :
    x ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) *
      ∏ w ∈ P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
  obtain ⟨_, _, hσB, _, _, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  rw [hσB]
  exact dvd_mul_of_dvd_left (dvd_trans h1 (Finset.dvd_prod_of_mem (fun w ↦ w ^ 2 + w + 1) hy)) _

/-- Convenience: `x^2 ∣ σ(B^2)` from `y ∈ S₀` (`x ∣ y^2+y+1`) AND `x ∣ σ(V^2)`. -/
private theorem sq_dvd_sigma_B_of_mem_S0_and_V1_t
    {n x y : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hy : y ∈ S₀) (h1 : x ∣ y ^ 2 + y + 1)
    (hV : x ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
      (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2)) :
    x ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) *
      ∏ w ∈ P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
  obtain ⟨_, _, hσB, _, _, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  rw [hσB, sq]
  exact mul_dvd_mul (dvd_trans h1 (Finset.dvd_prod_of_mem _ hy)) hV

private theorem prime_dvd_of_sq_dvd_mul_t {r A B : ℕ} (hr : r.Prime)
    (hdvd : r ^ 2 ∣ A * B) (hnot : ¬ (r ^ 2 ∣ A)) : r ∣ B := by
  by_cases hrA : r ∣ A
  · obtain ⟨w, hw⟩ := hrA
    have hnw : ¬ (r ∣ w) := fun h ↦ hnot (by rw [sq, hw]; exact mul_dvd_mul_left r h)
    have h1 : r * r ∣ r * (w * B) := by rw [← sq, ← mul_assoc, ← hw]; exact hdvd
    exact (hr.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hr.pos).mp h1)
  · exact dvd_trans (dvd_pow_self r (by decide))
      (((hr.coprime_iff_not_dvd.mpr hrA).pow_left 2).dvd_of_dvd_mul_left hdvd)

private theorem prime_sq_dvd_finset_prod_split_t {S : Finset ℕ} {f : ℕ → ℕ} {r : ℕ}
    (hr : r.Prime) (hdvd : r ^ 2 ∣ ∏ x ∈ S, f x) :
    (∃ x ∈ S, r ^ 2 ∣ f x) ∨ (∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧ r ∣ f x₁ ∧ r ∣ f x₂) := by
  classical
  have hr_dvd : r ∣ ∏ x ∈ S, f x := dvd_trans (dvd_pow_self r (by decide)) hdvd
  obtain ⟨x₁, hx₁, hr_x₁⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_dvd
  by_cases hsq : r ^ 2 ∣ f x₁
  · exact Or.inl ⟨x₁, hx₁, hsq⟩
  · right
    rw [← Finset.mul_prod_erase S f hx₁] at hdvd
    have hr_rest : r ∣ ∏ x ∈ S.erase x₁, f x := prime_dvd_of_sq_dvd_mul_t hr hdvd hsq
    obtain ⟨x₂, hx₂_er, hr_x₂⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_rest
    exact ⟨x₁, hx₁, x₂, (Finset.mem_erase.mp hx₂_er).2, (Finset.mem_erase.mp hx₂_er).1.symm,
      hr_x₁, hr_x₂⟩

/-- Factor destination for `x ∈ S₀` with `¬ (x ∣ h)` already having one factor `x ∣ y₀^2 + y₀ + 1`:
the second factor of `x` lands in `y₀^2+y₀+1` (`x^2`), another `y ∈ S₀ \ {y₀}`, `σ(V₁^2)`,
or some `z ∈ A.primeFactors`. -/
private theorem prime_second_factor_dest_t
    {n x y₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hxS : x ∈ S₀) (hx_nh : ¬ (x ∣ P.s * P.v ^ 2))
    (hy₀S : y₀ ∈ S₀) :
    let V₁ := P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2)
    let A := P.m / ((∏ w ∈ S₀, w) * ∏ w ∈ V₁, w)
    (x ^ 2 ∣ y₀ ^ 2 + y₀ + 1) ∨
    (∃ y ∈ S₀, y ≠ y₀ ∧ x ∣ y ^ 2 + y + 1) ∨
    (x ∣ σ 1 ((∏ w ∈ V₁, w) ^ 2)) ∨
    (∃ z ∈ A.primeFactors, x ∣ σ 1 (z ^ (2 * P.m.factorization z))) := by
  classical
  intro V₁ A
  obtain ⟨_, _, hσB, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hxS).1
  have hx_not_er : x ∉ S₀.erase x := Finset.notMem_erase x S₀
  have hS_er_p : ∀ w ∈ S₀.erase x, w.Prime :=
    fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w (Finset.mem_erase.mp hw).2).1
  have hx2_dB : x ^ 2 ∣ (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) := by
    rw [← Finset.insert_erase hxS, dB_insert_w1_t hx_p hx_not_er hx_nh hS_er_p]
    exact dvd_mul_right _ _
  have hx2_prod : x ^ 2 ∣ ((∏ w ∈ S₀, (w ^ 2 + w + 1)) * σ 1 ((∏ w ∈ V₁, w) ^ 2)) * σ 1 (A ^ 2) := by
    rw [← hσB, hσ_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx2_dB P.p) _
  by_cases hsq : x ^ 2 ∣ y₀ ^ 2 + y₀ + 1
  · exact Or.inl hsq
  · have hsplit : ((∏ w ∈ S₀, (w ^ 2 + w + 1)) * σ 1 ((∏ w ∈ V₁, w) ^ 2)) * σ 1 (A ^ 2) =
        (y₀ ^ 2 + y₀ + 1) * (((∏ w ∈ S₀.erase y₀, (w ^ 2 + w + 1)) * σ 1 ((∏ w ∈ V₁, w) ^ 2)) *
          σ 1 (A ^ 2)) := by
      rw [← Finset.mul_prod_erase S₀ (fun w ↦ w ^ 2 + w + 1) hy₀S]; ring
    rw [hsplit] at hx2_prod
    have hrest := prime_dvd_of_sq_dvd_mul_t hx_p hx2_prod hsq
    rcases hx_p.dvd_mul.mp hrest with hBV | hA
    · rcases hx_p.dvd_mul.mp hBV with hS_er | hV
      · obtain ⟨y, hy_er, hxy⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hS_er
        exact Or.inr (Or.inl ⟨y, (Finset.mem_erase.mp hy_er).2, (Finset.mem_erase.mp hy_er).1, hxy⟩)
      · exact Or.inr (Or.inr (Or.inl hV))
    · rw [hσA] at hA
      obtain ⟨z, hzA, hxz⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hA
      exact Or.inr (Or.inr (Or.inr ⟨z, hzA, hxz⟩))

/-- Destination for `x ∈ S₀` with `¬ (x ∣ h)`, `∀ y ∈ S₀, ¬ (x ∣ y^2 + y + 1)`, and
`¬ (x^2 ∣ σ(V₁^2))`: either `x ∣ σ(V₁^2) ∧ ∃ z ∈ A, x ∣ σ(z^(2 e_z))`, OR
`∃ z ∈ A, x^2 ∣ σ(z^(2 e_z))`, OR `∃ z₁ ≠ z₂ ∈ A, x ∣ σ(z₁) ∧ x ∣ σ(z₂)`. -/
private theorem prime_sq_dest_outside_S0_t
    {n x : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hxS : x ∈ S₀) (hx_nh : ¬ (x ∣ P.s * P.v ^ 2))
    (hx_notS0 : ∀ y ∈ S₀, ¬ (x ∣ y ^ 2 + y + 1))
    (hx_notV2 : ¬ (x ^ 2 ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
      (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2))) :
    let V₁ := P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2)
    let A := P.m / ((∏ w ∈ S₀, w) * ∏ w ∈ V₁, w)
    (x ∣ σ 1 ((∏ w ∈ V₁, w) ^ 2) ∧ ∃ z ∈ A.primeFactors, x ∣ σ 1 (z ^ (2 * P.m.factorization z))) ∨
    (∃ z ∈ A.primeFactors, x ^ 2 ∣ σ 1 (z ^ (2 * P.m.factorization z))) ∨
    (∃ z₁ ∈ A.primeFactors, ∃ z₂ ∈ A.primeFactors, z₁ ≠ z₂ ∧
      x ∣ σ 1 (z₁ ^ (2 * P.m.factorization z₁)) ∧ x ∣ σ 1 (z₂ ^ (2 * P.m.factorization z₂))) := by
  intro V₁ A
  obtain ⟨_, _, hσB, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hxS).1
  have hx_not_er : x ∉ S₀.erase x := Finset.notMem_erase x S₀
  have hS_er_p : ∀ w ∈ S₀.erase x, w.Prime :=
    fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w (Finset.mem_erase.mp hw).2).1
  have hx2_dB : x ^ 2 ∣ (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) := by
    rw [← Finset.insert_erase hxS, dB_insert_w1_t hx_p hx_not_er hx_nh hS_er_p]
    exact dvd_mul_right _ _
  have hx2_prod : x ^ 2 ∣ (∏ w ∈ S₀, (w ^ 2 + w + 1)) * (σ 1 ((∏ w ∈ V₁, w) ^ 2) * σ 1 (A ^ 2)) := by
    have h1 : x ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) * ∏ w ∈ V₁, w) ^ 2) * σ 1 (A ^ 2) := by
      rw [hσ_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx2_dB P.p) _
    rw [hσB, mul_assoc] at h1; exact h1
  have hcop_S0 : Nat.Coprime (x ^ 2) (∏ w ∈ S₀, (w ^ 2 + w + 1)) := by
    refine Nat.Coprime.pow_left 2 ?_
    exact Nat.Coprime.prod_right fun y hy ↦ hx_p.coprime_iff_not_dvd.mpr (hx_notS0 y hy)
  have hx2_VA : x ^ 2 ∣ σ 1 ((∏ w ∈ V₁, w) ^ 2) * σ 1 (A ^ 2) :=
    hcop_S0.dvd_of_dvd_mul_left hx2_prod
  by_cases hxV : x ∣ σ 1 ((∏ w ∈ V₁, w) ^ 2)
  · left
    have hx_σA : x ∣ σ 1 (A ^ 2) := prime_dvd_of_sq_dvd_mul_t hx_p hx2_VA hx_notV2
    rw [hσA] at hx_σA
    obtain ⟨z, hzA, hxz⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hx_σA
    exact ⟨hxV, z, hzA, hxz⟩
  · right
    have hx2_σA : x ^ 2 ∣ σ 1 (A ^ 2) :=
      ((hx_p.coprime_iff_not_dvd.mpr hxV).pow_left 2).dvd_of_dvd_mul_left hx2_VA
    rw [hσA] at hx2_σA
    exact prime_sq_dvd_finset_prod_split_t hx_p hx2_σA

/-- Factor destination for `x ∈ S₀` with `x ∣ h` (`x ∥ h`): lands in `S₀`, `σ(V₁^2)`, or `A`. -/
private theorem prime_s1_dest_t
    {n x : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (S₀ : Finset ℕ)
    (hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hxS : x ∈ S₀) (hx_h : x ∣ P.s * P.v ^ 2) :
    let V₁ := P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2)
    let A := P.m / ((∏ w ∈ S₀, w) * ∏ w ∈ V₁, w)
    (∃ y ∈ S₀, x ∣ y ^ 2 + y + 1) ∨
    (x ∣ σ 1 ((∏ w ∈ V₁, w) ^ 2)) ∨
    (∃ z ∈ A.primeFactors, x ∣ σ 1 (z ^ (2 * P.m.factorization z))) := by
  intro V₁ A
  obtain ⟨_, _, hσB, hσA, hσ_eq, _⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hxS).1
  have hx_not_er : x ∉ S₀.erase x := Finset.notMem_erase x S₀
  have hS_er_p : ∀ w ∈ S₀.erase x, w.Prime :=
    fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w (Finset.mem_erase.mp hw).2).1
  have hx_dB : x ∣ (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) := by
    rw [← Finset.insert_erase hxS, dB_insert_s1_t hx_p hx_not_er hx_h (hS₀ x hxS).2.2 hS_er_p]
    exact dvd_mul_right _ _
  have hx_prod : x ∣ ((∏ w ∈ S₀, (w ^ 2 + w + 1)) * σ 1 ((∏ w ∈ V₁, w) ^ 2)) * σ 1 (A ^ 2) := by
    rw [← hσB, hσ_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx_dB P.p) _
  rcases hx_p.dvd_mul.mp hx_prod with hBV | hA
  · rcases hx_p.dvd_mul.mp hBV with hS0 | hV
    · obtain ⟨y, hyS, hxy⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hS0
      exact Or.inl ⟨y, hyS, hxy⟩
    · exact Or.inr (Or.inl hV)
  · rw [hσA] at hA
    obtain ⟨z, hzA, hxz⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hA
    exact Or.inr (Or.inr ⟨z, hzA, hxz⟩)

private theorem pow_le_pow15_of_le_t {a k m : ℕ} (h : a ≤ 15 ^ k) : a ^ m ≤ 15 ^ (k * m) := by
  calc a ^ m ≤ (15 ^ k) ^ m := Nat.pow_le_pow_left h m
    _ = 15 ^ (k * m) := (pow_mul 15 k m).symm

private theorem le_mul_pow15_t {D C e₁ e₂ : ℕ} (hC : 0 < C) (h1 : D ≤ 15 ^ e₁) (he : e₁ ≤ e₂) :
    D ≤ C * 15 ^ e₂ := by
  calc D ≤ 15 ^ e₁ := h1
    _ ≤ 15 ^ e₂ := Nat.pow_le_pow_right (by decide) he
    _ = 1 * 15 ^ e₂ := (one_mul _).symm
    _ ≤ C * 15 ^ e₂ := Nat.mul_le_mul_right _ hC

/-! ### Block 2 — Complete Proof of `L1` (`odd_perfect_case_C2_C_tight_L1_sub_55_92`) -/

/-- `L1` Exit 4 (`u = r₁`, so `r₂ ∣ r₁^2 + r₁ + 1`): closed in one shot via `c2_no_twin_reciprocity`
and `master_unitary_v1_escape_bound` on `S₀ = {q, r₁, r₂}`. -/
private theorem l1_exit4_sub_55_92_t
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_dvd_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1) :
    (radical n) ^ 82 < n ^ 49 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  obtain ⟨⟨hr1_17, hq_73, _⟩, ⟨k, hk3, _, _, hk_eq⟩, h29p, _, _⟩ :=
    c2_base_facts_t hodd P hα1 hp224 hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hlt hd1 hd2
  have h2p_q2 : 2 * P.p ≤ q ^ 2 := by omega
  have hr₂_p1 : r₂ ∣ P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_dvd_h 2
  have hNTR : P.p ^ 2 < 38 * r₂ ^ 3 :=
    c2_no_twin_reciprocity hq (by omega) (by omega) hlt hk3 hk_eq hd1 hd2 hr₂_dvd_r1 hr₂_p1
  have hqr2_r1 : 2 * (q * r₂) < 3 * r₁ ^ 2 := by
    have hcop : Nat.Coprime q r₂ := (Nat.coprime_primes hq hr₂).mpr hr₂_neq.symm
    exact two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd (hcop.mul_dvd_of_dvd_of_dvd hd1 hr₂_dvd_r1)
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := q_ndvd_h_t hodd P hα1 hq_mem he1 hp_dvd_σq
  set S₀ : Finset ℕ := {q, r₁, r₂}
  have hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_ndvd_h (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_ndvd⟩
  obtain ⟨_, hdB_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound_all, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hx_neq : x ≠ q := by
    intro hxq; subst hxq
    have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
      (by simp [S₀] : r₁ ∈ S₀) (by simp [S₀] : r₂ ∈ S₀) hlt.ne hd1 hd2
    exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
  have hx_nep : x ≠ P.p := by
    intro hxp; subst hxp
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
      rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
    exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hp_dvd hzA hxz
  have hr1_le_x : r₁ ≤ x := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl
    · exact (hx_nep rfl).elim
    · exact (hx_neq rfl).elim
    · exact le_rfl
    · exact le_of_lt hlt
  have hdB_val : (∏ y ∈ S₀, y) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ y ∈ S₀, y) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ := by
    have h1 : r₂ ∉ ({r₁} : Finset ℕ) := by simp [hlt.ne']
    have h2 : q ∉ ({r₂, r₁} : Finset ℕ) := by simp [hr₁_neq.symm, hr₂_neq.symm]
    have hS0_eq : S₀ = insert q (insert r₂ {r₁}) := by
      ext y; simp only [S₀, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hS0_eq, dB_insert_w1_t hq h2 hq_nh (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption),
      dB_insert_s1_t hr₂ h1 hr₂_dvd_h hr₂_sq_ndvd (by intro y hy; simp at hy; rwa [hy]),
      dB_singleton_w1_t hr₁ hr₁_ndvd_h]
    ring
  have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 := by
    have hraw := (hbound_all x z hzA hxz).1
    rw [hdB_eq, hdB_val] at hraw
    have h1 : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 ≤
        (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂)) ^ 2 * x := by
      have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := by have := P.hp_prime.pos; nlinarith
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂)) ^ 2 * r₁ := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂)) ^ 2 * x :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2) hr1_le_x
    exact lt_of_le_of_lt h1 hraw
  set K := P.m / radical P.m
  have hmain : (2 ^ 23) * P.p ^ 41 < (6 ^ 4 * 38 ^ 6 * 3 ^ 10) * n ^ 8 * K ^ 16 := by
    have hpos : 0 < q ^ 26 * r₁ ^ 20 * r₂ ^ 18 := by positivity
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26 * r₁ ^ 20 * r₂ ^ 18) ?_
    calc (q ^ 26 * r₁ ^ 20 * r₂ ^ 18) * (2 ^ 23 * P.p ^ 41)
        = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2) ^ 4 * (2 * P.p) ^ 13 * (P.p ^ 2) ^ 6 *
            (2 * (q * r₂)) ^ 10 := by ring
      _ < (6 * n ^ 2 * K ^ 4) ^ 4 * (q ^ 2) ^ 13 * (38 * r₂ ^ 3) ^ 6 * (3 * r₁ ^ 2) ^ 10 := by
          have h1 := Nat.pow_lt_pow_left hesc (by decide : 4 ≠ 0)
          have h2 := Nat.pow_le_pow_left h2p_q2 13
          have h3 := Nat.pow_le_pow_left (le_of_lt hNTR) 6
          have h4 := Nat.pow_le_pow_left (le_of_lt hqr2_r1) 10
          exact Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
            h4 (by positivity)
      _ = (q ^ 26 * r₁ ^ 20 * r₂ ^ 18) * ((6 ^ 4 * 38 ^ 6 * 3 ^ 10) * n ^ 8 * K ^ 16) := by ring
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
  refine le_mul_pow15_t (by positivity) ?_ (by omega : 4 + 12 + 10 ≤ 2 * 41 - 16)
  calc 6 ^ 4 * 38 ^ 6 * 3 ^ 10
      ≤ 15 ^ (1 * 4) * 15 ^ (2 * 6) * 15 ^ (1 * 10) :=
        Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
          (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
    _ = 15 ^ (4 + 12 + 10) := by ring

/-- `L1` Exit 5: `Tw3` (`P.p * q ≤ 34 * r₂ ^ 2`) closes directly at `S₀ = {q, r₁, r₂, u}`. -/
private theorem l1_exit5_tw3_t
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (_hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (_hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_r1 : 2 * q < 3 * r₁ ^ 2) (hr2_u : 2 * r₂ < 3 * u ^ 2)
    (hTw3 : P.p * q ≤ 34 * r₂ ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∨
      P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  rcases hesc with he_r1 | he_u
  · have hmain : 2 ^ 35 * P.p ^ 41 < (6 ^ 4 * 3 ^ 18 * 34 ^ 8) * n ^ 8 * K ^ 16 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 34 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) ?_
      calc (q ^ 34 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) * (2 ^ 35 * P.p ^ 41)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 4 * (2 * P.p) ^ 17 *
              (2 * q) ^ 10 * (P.p * q) ^ 8 * (2 * r₂) ^ 8 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 4 * (q ^ 2) ^ 17 * (3 * r₁ ^ 2) ^ 10 *
              (34 * r₂ ^ 2) ^ 8 * (3 * u ^ 2) ^ 8 := by
            have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 4 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 17
            have h3 := Nat.pow_le_pow_left (le_of_lt hq_r1) 10
            have h4 := Nat.pow_le_pow_left hTw3 8
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 8
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 34 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) * ((6 ^ 4 * 3 ^ 18 * 34 ^ 8) * n ^ 8 * K ^ 16) := by
            ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 4 + 18 + 16 ≤ 2 * 41 - 16)
    calc 6 ^ 4 * 3 ^ 18 * 34 ^ 8
        ≤ 15 ^ (1 * 4) * 15 ^ (1 * 18) * 15 ^ (2 * 8) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (4 + 18 + 16) := by ring
  · have hmain : 2 ^ 69 * P.p ^ 83 < (6 ^ 8 * 3 ^ 36 * 34 ^ 18) * n ^ 16 * K ^ 32 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 66 * r₁ ^ 32 * r₂ ^ 36 * u ^ 40) ?_
      calc (q ^ 66 * r₁ ^ 32 * r₂ ^ 36 * u ^ 40) * (2 ^ 69 * P.p ^ 83)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 8 * (2 * P.p) ^ 33 *
              (2 * q) ^ 16 * (P.p * q) ^ 18 * (2 * r₂) ^ 20 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 8 * (q ^ 2) ^ 33 * (3 * r₁ ^ 2) ^ 16 *
              (34 * r₂ ^ 2) ^ 18 * (3 * u ^ 2) ^ 20 := by
            have h1 := Nat.pow_lt_pow_left he_u (by decide : 8 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 33
            have h3 := Nat.pow_le_pow_left (le_of_lt hq_r1) 16
            have h4 := Nat.pow_le_pow_left hTw3 18
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 20
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 66 * r₁ ^ 32 * r₂ ^ 36 * u ^ 40) * ((6 ^ 8 * 3 ^ 36 * 34 ^ 18) * n ^ 16 * K ^ 32) := by
            ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 8 + 36 + 36 ≤ 2 * 83 - 32)
    calc 6 ^ 8 * 3 ^ 36 * 34 ^ 18
        ≤ 15 ^ (1 * 8) * 15 ^ (1 * 36) * 15 ^ (2 * 18) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (8 + 36 + 36) := by ring

/-- `L1` Exit 5: combined `Tw1` (`q^2 ≤ 32*r₁*r₂ ∧ q^5 < 5037*r₂^4`) closes directly at `S₀`. -/
private theorem l1_exit5_tw1_t
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (_hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (_hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_r1 : 2 * q < 3 * r₁ ^ 2) (hr2_u : 2 * r₂ < 3 * u ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂) (hTw1B : q ^ 5 < 5037 * r₂ ^ 4)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∨
      P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  rcases hesc with he_r1 | he_u
  · have hmain : 2 ^ 35 * P.p ^ 41 < (6 ^ 4 * 32 ^ 16 * 3 ^ 10) * n ^ 8 * K ^ 16 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) ?_
      calc (q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) * (2 ^ 35 * P.p ^ 41)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 4 * (2 * P.p) ^ 25 *
              (2 * q) ^ 2 * (q ^ 2) ^ 16 * (2 * r₂) ^ 8 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 4 * (q ^ 2) ^ 25 * (3 * r₁ ^ 2) ^ 2 *
              (32 * r₁ * r₂) ^ 16 * (3 * u ^ 2) ^ 8 := by
            have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 4 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 25
            have h3 := Nat.pow_le_pow_left (le_of_lt hq_r1) 2
            have h4 := Nat.pow_le_pow_left hTw1A 16
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 8
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * u ^ 16) * ((6 ^ 4 * 32 ^ 16 * 3 ^ 10) * n ^ 8 * K ^ 16) := by
            ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 4 + 32 + 10 ≤ 2 * 41 - 16)
    calc 6 ^ 4 * 32 ^ 16 * 3 ^ 10
        ≤ 15 ^ (1 * 4) * 15 ^ (2 * 16) * 15 ^ (1 * 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (4 + 32 + 10) := by ring
  · have hmain : 2 ^ 141 * P.p ^ 165 < (6 ^ 16 * 32 ^ 64 * 5037 ^ 2 * 3 ^ 40) * n ^ 32 * K ^ 64 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 202 * r₁ ^ 64 * r₂ ^ 72 * u ^ 80) ?_
      calc (q ^ 202 * r₁ ^ 64 * r₂ ^ 72 * u ^ 80) * (2 ^ 141 * P.p ^ 165)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 16 * (2 * P.p) ^ 101 *
              (q ^ 2) ^ 64 * (q ^ 5) ^ 2 * (2 * r₂) ^ 40 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 101 * (32 * r₁ * r₂) ^ 64 *
              (5037 * r₂ ^ 4) ^ 2 * (3 * u ^ 2) ^ 40 := by
            have h1 := Nat.pow_lt_pow_left he_u (by decide : 16 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 101
            have h3 := Nat.pow_le_pow_left hTw1A 64
            have h4 := Nat.pow_le_pow_left (le_of_lt hTw1B) 2
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 40
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 202 * r₁ ^ 64 * r₂ ^ 72 * u ^ 80) *
              ((6 ^ 16 * 32 ^ 64 * 5037 ^ 2 * 3 ^ 40) * n ^ 32 * K ^ 64) := by ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 128 + 8 + 40 ≤ 2 * 165 - 64)
    calc 6 ^ 16 * 32 ^ 64 * 5037 ^ 2 * 3 ^ 40
        ≤ 15 ^ (1 * 16) * 15 ^ (2 * 64) * 15 ^ (4 * 2) * 15 ^ (1 * 40) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
            (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (16 + 128 + 8 + 40) := by ring

/-- `L1` Exit 5: `Tw2 ∧ QR2` closes directly at `S₀ = {q, r₁, r₂, u}`. -/
private theorem l1_exit5_tw2_qr2_t
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (_hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (_hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hr2_u : 2 * r₂ < 3 * u ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3) (hQR2 : q ^ 2 * r₁ ≤ 4 * r₂ ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∨
      P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  rcases hesc with he_r1 | he_u
  · have hmain : 2 ^ 44 * P.p ^ 54 < (6 ^ 5 * 4 ^ 31 * 3 ^ 10) * n ^ 10 * K ^ 20 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 68 * r₁ ^ 42 * r₂ ^ 34 * u ^ 20) ?_
      calc (q ^ 68 * r₁ ^ 42 * r₂ ^ 34 * u ^ 20) * (2 ^ 44 * P.p ^ 54)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 5 * (2 * P.p) ^ 34 *
              (q * r₂) ^ 14 * (q ^ 2 * r₁) ^ 17 * (2 * r₂) ^ 10 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 5 * (q ^ 2) ^ 34 * (4 * r₁ ^ 3) ^ 14 *
              (4 * r₂ ^ 2) ^ 17 * (3 * u ^ 2) ^ 10 := by
            have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 5 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 34
            have h3 := Nat.pow_le_pow_left hTw2 14
            have h4 := Nat.pow_le_pow_left hQR2 17
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 10
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 68 * r₁ ^ 42 * r₂ ^ 34 * u ^ 20) * ((6 ^ 5 * 4 ^ 31 * 3 ^ 10) * n ^ 10 * K ^ 20) := by
            ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 5 + 31 + 10 ≤ 2 * 54 - 20)
    calc 6 ^ 5 * 4 ^ 31 * 3 ^ 10
        ≤ 15 ^ (1 * 5) * 15 ^ (1 * 31) * 15 ^ (1 * 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (5 + 31 + 10) := by ring
  · have hmain : 2 ^ 37 * P.p ^ 43 < (6 ^ 4 * 4 ^ 24 * 3 ^ 10) * n ^ 8 * K ^ 16 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 54 * r₁ ^ 30 * r₂ ^ 28 * u ^ 20) ?_
      calc (q ^ 54 * r₁ ^ 30 * r₂ ^ 28 * u ^ 20) * (2 ^ 37 * P.p ^ 43)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 4 * (2 * P.p) ^ 27 *
              (q * r₂) ^ 10 * (q ^ 2 * r₁) ^ 14 * (2 * r₂) ^ 10 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 4 * (q ^ 2) ^ 27 * (4 * r₁ ^ 3) ^ 10 *
              (4 * r₂ ^ 2) ^ 14 * (3 * u ^ 2) ^ 10 := by
            have h1 := Nat.pow_lt_pow_left he_u (by decide : 4 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 27
            have h3 := Nat.pow_le_pow_left hTw2 10
            have h4 := Nat.pow_le_pow_left hQR2 14
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 10
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 54 * r₁ ^ 30 * r₂ ^ 28 * u ^ 20) * ((6 ^ 4 * 4 ^ 24 * 3 ^ 10) * n ^ 8 * K ^ 16) := by
            ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 4 + 24 + 10 ≤ 2 * 43 - 16)
    calc 6 ^ 4 * 4 ^ 24 * 3 ^ 10
        ≤ 15 ^ (1 * 4) * 15 ^ (1 * 24) * 15 ^ (1 * 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (4 + 24 + 10) := by ring

/-- `L1` Exit 5: `Tw2 ∧ {SR1, SR2+QR1}` special internal divisibilities at `S₀`:
`r₁ ∣ k`, `u ∣ k`, `r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1`, `r₁ ∣ u ^ 2 + u + 1`, `u ∣ r₂ ^ 2 + r₂ + 1`. -/
private theorem l1_exit5_tw2_special_S0_t
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hu : u.Prime)
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hu_mem : u ∈ P.m.primeFactors)
    (hr₁_odd : Odd r₁) (hr₂_odd : Odd r₂) (hu_odd : Odd u)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂)
    (hlt : r₁ < r₂) (hr1_17 : 17 ≤ r₁) (hu5 : 5 ≤ u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_lt_2r2 : q < 2 * r₂)
    (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1)
    (k : ℕ) (h3k : 3 ∣ k) (hk_eq : q ^ 2 + q + 1 = k * P.p) (hq_odd : Odd q)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∨
      P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    (hspec : r₁ ∣ q ^ 2 + q + 1 ∨ u ∣ q ^ 2 + q + 1 ∨
      (r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1 ∧
        P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) ∨
      (r₁ ∣ u ^ 2 + u + 1 ∧
        P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) ∨
      u ∣ r₂ ^ 2 + r₂ + 1) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hq_pos : 0 < q := hq.pos; have hr1_pos : 0 < r₁ := hr₁.pos
  have hr2_pos : 0 < r₂ := hr₂.pos; have hu_pos : 0 < u := hu.pos
  have hr2_u : 2 * r₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd hr₂_dvd_u
  have h2q2 : 2 * (q ^ 2 + q + 1) < 3 * q ^ 2 := two_mul_quad_lt_three_sq_t hq hq_odd
  have _ := hlt; have _ := hd1; have _ := hr₁_odd; have _ := hr₂_neq
  rcases hspec with hr1_k | hu_k | ⟨hr1_sq_r2, he_u⟩ | ⟨hr1_u, he_u⟩ | hu_r2
  · -- `r₁ ∣ q^2 + q + 1 ⇒ 3 * r₁ ∣ k ⇒ 2 * P.p * r₁ < q^2`
    have hr1_ndvd_p : ¬ (r₁ ∣ P.p) := fun h ↦
      hr₁.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hr₁_mem))
    have hr1_dvd_k : r₁ ∣ k := by
      rw [hk_eq] at hr1_k
      exact (hr₁.coprime_iff_not_dvd.mpr hr1_ndvd_p).dvd_of_dvd_mul_right hr1_k
    have h3r1_dvd_k : 3 * r₁ ∣ k :=
      ((Nat.coprime_primes Nat.prime_three hr₁).mpr (by omega)).mul_dvd_of_dvd_of_dvd h3k hr1_dvd_k
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, zero_mul] at hk_eq; nlinarith
    have h3r1_le_k : 3 * r₁ ≤ k := Nat.le_of_dvd hk_pos h3r1_dvd_k
    have hpr1_q : 2 * (P.p * r₁) < q ^ 2 := by
      have h1 : 3 * (P.p * r₁) ≤ q ^ 2 + q + 1 := by
        calc 3 * (P.p * r₁) = (3 * r₁) * P.p := by ring
          _ ≤ k * P.p := Nat.mul_le_mul_right P.p h3r1_le_k
          _ = q ^ 2 + q + 1 := hk_eq.symm
      omega
    rcases hesc with he_r1 | he_u
    · have hmain : 2 ^ 21 * P.p ^ 25 < (6 ^ 2 * 2 ^ 17 * 4 ^ 9 * 3 ^ 4) * n ^ 4 * K ^ 8 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 34 * r₁ ^ 27 * r₂ ^ 17 * u ^ 8) ?_
        calc (q ^ 34 * r₁ ^ 27 * r₂ ^ 17 * u ^ 8) * (2 ^ 21 * P.p ^ 25)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 2 * q ^ 17 *
                (q * r₂) ^ 9 * (2 * r₂) ^ 4 * (2 * (P.p * r₁)) ^ 17 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 2 * (2 * r₂) ^ 17 * (4 * r₁ ^ 3) ^ 9 *
                (3 * u ^ 2) ^ 4 * (q ^ 2) ^ 17 := by
              have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 2 ≠ 0)
              have h2 := Nat.pow_le_pow_left (le_of_lt hq_lt_2r2) 17
              have h3 := Nat.pow_le_pow_left hTw2 9
              have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 4
              have h5 := Nat.pow_le_pow_left (le_of_lt hpr1_q) 17
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 34 * r₁ ^ 27 * r₂ ^ 17 * u ^ 8) *
                ((6 ^ 2 * 2 ^ 17 * 4 ^ 9 * 3 ^ 4) * n ^ 4 * K ^ 8) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      norm_num
    · have hmain : 2 ^ 87 * P.p ^ 99 < (6 ^ 8 * 2 ^ 69 * 4 ^ 33 * 3 ^ 20) * n ^ 16 * K ^ 32 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 134 * r₁ ^ 99 * r₂ ^ 69 * u ^ 40) ?_
        calc (q ^ 134 * r₁ ^ 99 * r₂ ^ 69 * u ^ 40) * (2 ^ 87 * P.p ^ 99)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 8 * q ^ 69 *
                (q * r₂) ^ 33 * (2 * r₂) ^ 20 * (2 * (P.p * r₁)) ^ 67 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 8 * (2 * r₂) ^ 69 * (4 * r₁ ^ 3) ^ 33 *
                (3 * u ^ 2) ^ 20 * (q ^ 2) ^ 67 := by
              have h1 := Nat.pow_lt_pow_left he_u (by decide : 8 ≠ 0)
              have h2 := Nat.pow_le_pow_left (le_of_lt hq_lt_2r2) 69
              have h3 := Nat.pow_le_pow_left hTw2 33
              have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 20
              have h5 := Nat.pow_le_pow_left (le_of_lt hpr1_q) 67
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 134 * r₁ ^ 99 * r₂ ^ 69 * u ^ 40) *
                ((6 ^ 8 * 2 ^ 69 * 4 ^ 33 * 3 ^ 20) * n ^ 16 * K ^ 32) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 8 + 69 + 33 + 20 ≤ 2 * 99 - 32)
      calc 6 ^ 8 * 2 ^ 69 * 4 ^ 33 * 3 ^ 20
          ≤ 15 ^ (1 * 8) * 15 ^ (1 * 69) * 15 ^ (1 * 33) * 15 ^ (1 * 20) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (8 + 69 + 33 + 20) := by ring
  · -- `u ∣ q^2 + q + 1 ⇒ 3 * u ∣ k ⇒ 2 * P.p * u < q^2`
    have hu_ndvd_p : ¬ (u ∣ P.p) := fun h ↦
      hu.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hu_mem))
    have hu_dvd_k : u ∣ k := by
      rw [hk_eq] at hu_k
      exact (hu.coprime_iff_not_dvd.mpr hu_ndvd_p).dvd_of_dvd_mul_right hu_k
    have h3u_dvd_k : 3 * u ∣ k :=
      ((Nat.coprime_primes Nat.prime_three hu).mpr (by omega)).mul_dvd_of_dvd_of_dvd h3k hu_dvd_k
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, zero_mul] at hk_eq; nlinarith
    have h3u_le_k : 3 * u ≤ k := Nat.le_of_dvd hk_pos h3u_dvd_k
    have hpu_q : 2 * (P.p * u) < q ^ 2 := by
      have h1 : 3 * (P.p * u) ≤ q ^ 2 + q + 1 := by
        calc 3 * (P.p * u) = (3 * u) * P.p := by ring
          _ ≤ k * P.p := Nat.mul_le_mul_right P.p h3u_le_k
          _ = q ^ 2 + q + 1 := hk_eq.symm
      omega
    rcases hesc with he_r1 | he_u
    · have hmain : 2 ^ 120 * P.p ^ 104 < (6 ^ 9 * 2 ^ 85 * 4 ^ 15 * 3 ^ 52) * n ^ 18 * K ^ 36 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 136 * r₁ ^ 45 * r₂ ^ 85 * u ^ 104) ?_
        calc (q ^ 136 * r₁ ^ 45 * r₂ ^ 85 * u ^ 104) * (2 ^ 120 * P.p ^ 104)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 9 * q ^ 85 *
                (q * r₂) ^ 15 * (2 * r₂) ^ 52 * (2 * (P.p * u)) ^ 68 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 9 * (2 * r₂) ^ 85 * (4 * r₁ ^ 3) ^ 15 *
                (3 * u ^ 2) ^ 52 * (q ^ 2) ^ 68 := by
              have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 9 ≠ 0)
              have h2 := Nat.pow_le_pow_left (le_of_lt hq_lt_2r2) 85
              have h3 := Nat.pow_le_pow_left hTw2 15
              have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 52
              have h5 := Nat.pow_le_pow_left (le_of_lt hpu_q) 68
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 136 * r₁ ^ 45 * r₂ ^ 85 * u ^ 104) *
                ((6 ^ 9 * 2 ^ 85 * 4 ^ 15 * 3 ^ 52) * n ^ 18 * K ^ 36) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 9 + 85 + 15 + 52 ≤ 2 * 104 - 36)
      calc 6 ^ 9 * 2 ^ 85 * 4 ^ 15 * 3 ^ 52
          ≤ 15 ^ (1 * 9) * 15 ^ (1 * 85) * 15 ^ (1 * 15) * 15 ^ (1 * 52) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (9 + 85 + 15 + 52) := by ring
    · have hmain : 2 ^ 123 * P.p ^ 103 < (6 ^ 9 * 2 ^ 86 * 4 ^ 12 * 3 ^ 56) * n ^ 18 * K ^ 36 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 134 * r₁ ^ 36 * r₂ ^ 86 * u ^ 112) ?_
        calc (q ^ 134 * r₁ ^ 36 * r₂ ^ 86 * u ^ 112) * (2 ^ 123 * P.p ^ 103)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 9 * q ^ 86 *
                (q * r₂) ^ 12 * (2 * r₂) ^ 56 * (2 * (P.p * u)) ^ 67 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 9 * (2 * r₂) ^ 86 * (4 * r₁ ^ 3) ^ 12 *
                (3 * u ^ 2) ^ 56 * (q ^ 2) ^ 67 := by
              have h1 := Nat.pow_lt_pow_left he_u (by decide : 9 ≠ 0)
              have h2 := Nat.pow_le_pow_left (le_of_lt hq_lt_2r2) 86
              have h3 := Nat.pow_le_pow_left hTw2 12
              have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 56
              have h5 := Nat.pow_le_pow_left (le_of_lt hpu_q) 67
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 134 * r₁ ^ 36 * r₂ ^ 86 * u ^ 112) *
                ((6 ^ 9 * 2 ^ 86 * 4 ^ 12 * 3 ^ 56) * n ^ 18 * K ^ 36) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 9 + 86 + 12 + 56 ≤ 2 * 103 - 36)
      calc 6 ^ 9 * 2 ^ 86 * 4 ^ 12 * 3 ^ 56
          ≤ 15 ^ (1 * 9) * 15 ^ (1 * 86) * 15 ^ (1 * 12) * 15 ^ (1 * 56) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (9 + 86 + 12 + 56) := by ring
  · -- `r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1`
    have hcop_qr1 : Nat.Coprime q (r₁ ^ 2) :=
      ((Nat.coprime_primes hq hr₁).mpr hr₁_neq.symm).pow_right 2
    have hqr1_r2 : 2 * (q * r₁ ^ 2) < 3 * r₂ ^ 2 :=
      two_mul_lt_three_sq_of_dvd_quad_t hr₂ hr₂_odd (hcop_qr1.mul_dvd_of_dvd_of_dvd hd2 hr1_sq_r2)
    have hmain : 2 ^ 211 * P.p ^ 165 < (6 ^ 16 * 4 ^ 68 * 3 ^ 110) * n ^ 32 * K ^ 64 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 202 * r₁ ^ 204 * r₂ ^ 140 * u ^ 80) ?_
      calc (q ^ 202 * r₁ ^ 204 * r₂ ^ 140 * u ^ 80) * (2 ^ 211 * P.p ^ 165)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 16 * (2 * P.p) ^ 101 *
              (q * r₂) ^ 68 * (2 * r₂) ^ 40 * (2 * (q * r₁ ^ 2)) ^ 70 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 101 * (4 * r₁ ^ 3) ^ 68 *
              (3 * u ^ 2) ^ 40 * (3 * r₂ ^ 2) ^ 70 := by
            have h1 := Nat.pow_lt_pow_left he_u (by decide : 16 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 101
            have h3 := Nat.pow_le_pow_left hTw2 68
            have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 40
            have h5 := Nat.pow_le_pow_left (le_of_lt hqr1_r2) 70
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 202 * r₁ ^ 204 * r₂ ^ 140 * u ^ 80) *
              ((6 ^ 16 * 4 ^ 68 * 3 ^ 110) * n ^ 32 * K ^ 64) := by ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 68 + 110 ≤ 2 * 165 - 64)
    calc 6 ^ 16 * 4 ^ 68 * 3 ^ 110
        ≤ 15 ^ (1 * 16) * 15 ^ (1 * 68) * 15 ^ (1 * 110) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (16 + 68 + 110) := by ring
  · -- `r₁ ∣ u^2 + u + 1`
    have hcop_r1r2 : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁ hr₂).mpr hlt.ne
    have hr1r2_u : 2 * (r₁ * r₂) < 3 * u ^ 2 :=
      two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd (hcop_r1r2.mul_dvd_of_dvd_of_dvd hr1_u hr₂_dvd_u)
    have hmain : 2 ^ 72 * P.p ^ 171 < (6 ^ 16 * 2 ^ 10 * 2876 ^ 13 * 3 ^ 40) * n ^ 32 * K ^ 64 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 104 * r₂ ^ 72 * u ^ 80) ?_
      calc (q ^ 64 * r₁ ^ 104 * r₂ ^ 72 * u ^ 80) * (2 ^ 72 * P.p ^ 171)
          = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 16 * (2 * P.p) ^ 32 *
              P.p ^ 10 * (P.p ^ 5) ^ 13 * (2 * (r₁ * r₂)) ^ 40 := by ring
        _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 32 * (2 * r₂ ^ 2) ^ 10 *
              (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 13 * (3 * u ^ 2) ^ 40 := by
            have h1 := Nat.pow_lt_pow_left he_u (by decide : 16 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 32
            have h3 := Nat.pow_le_pow_left hU2 10
            have h4 := Nat.pow_le_pow_left hU3 13
            have h5 := Nat.pow_le_pow_left (le_of_lt hr1r2_u) 40
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
        _ = (q ^ 64 * r₁ ^ 104 * r₂ ^ 72 * u ^ 80) *
              ((6 ^ 16 * 2 ^ 10 * 2876 ^ 13 * 3 ^ 40) * n ^ 32 * K ^ 64) := by ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 10 + 39 + 40 ≤ 2 * 171 - 64)
    calc 6 ^ 16 * 2 ^ 10 * 2876 ^ 13 * 3 ^ 40
        ≤ 15 ^ (1 * 16) * 15 ^ (1 * 10) * 15 ^ (3 * 13) * 15 ^ (1 * 40) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
            (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (16 + 10 + 39 + 40) := by ring
  · -- `u ∣ r₂^2 + r₂ + 1` (mutual reciprocity `r₂^2 < 3 * u^3` and `q * r₁ * u ∣ r₂^2 + r₂ + 1`)
    have hmut : r₂ ^ 2 < 3 * u ^ 3 :=
      phi3_mutual_reciprocity_bound_t hr₂ hu hu_odd hu5 hr₂_dvd_u hu_r2
    have hqr1u : 2 * (q * r₁ * u) < 3 * r₂ ^ 2 := by
      have hcop1 : Nat.Coprime q r₁ := (Nat.coprime_primes hq hr₁).mpr hr₁_neq.symm
      have hcop2 : Nat.Coprime (q * r₁) u :=
        ((Nat.coprime_primes hq hu).mpr hu_neq.symm).mul_left
          ((Nat.coprime_primes hr₁ hu).mpr hu_ner1.symm)
      exact two_mul_lt_three_sq_of_dvd_quad_t hr₂ hr₂_odd
        (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd hd2 hr₁_dvd_r2) hu_r2)
    have _ := hu_ner2
    rcases hesc with he_r1 | he_u
    · have hmain : 2 ^ 241 * P.p ^ 199 < (6 ^ 18 * 4 ^ 68 * 3 ^ 176) * n ^ 36 * K ^ 72 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 254 * r₁ ^ 204 * r₂ ^ 228 * u ^ 186) ?_
        calc (q ^ 254 * r₁ ^ 204 * r₂ ^ 228 * u ^ 186) * (2 ^ 241 * P.p ^ 199)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4) ^ 18 * (2 * P.p) ^ 127 *
                (q * r₂) ^ 68 * (r₂ ^ 2) ^ 62 * (2 * (q * r₁ * u)) ^ 114 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 18 * (q ^ 2) ^ 127 * (4 * r₁ ^ 3) ^ 68 *
                (3 * u ^ 3) ^ 62 * (3 * r₂ ^ 2) ^ 114 := by
              have h1 := Nat.pow_lt_pow_left he_r1 (by decide : 18 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 127
              have h3 := Nat.pow_le_pow_left hTw2 68
              have h4 := Nat.pow_le_pow_left (le_of_lt hmut) 62
              have h5 := Nat.pow_le_pow_left (le_of_lt hqr1u) 114
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 254 * r₁ ^ 204 * r₂ ^ 228 * u ^ 186) *
                ((6 ^ 18 * 4 ^ 68 * 3 ^ 176) * n ^ 36 * K ^ 72) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 18 + 68 + 176 ≤ 2 * 199 - 72)
      calc 6 ^ 18 * 4 ^ 68 * 3 ^ 176
          ≤ 15 ^ (1 * 18) * 15 ^ (1 * 68) * 15 ^ (1 * 176) :=
            Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (18 + 68 + 176) := by rw [← pow_add, ← pow_add]
    · have hmain : 2 ^ 124 * P.p ^ 100 < (6 ^ 9 * 4 ^ 32 * 3 ^ 95) * n ^ 18 * K ^ 36 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 128 * r₁ ^ 96 * r₂ ^ 120 * u ^ 105) ?_
        calc (q ^ 128 * r₁ ^ 96 * r₂ ^ 120 * u ^ 105) * (2 ^ 124 * P.p ^ 100)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5) ^ 9 * (2 * P.p) ^ 64 *
                (q * r₂) ^ 32 * (r₂ ^ 2) ^ 35 * (2 * (q * r₁ * u)) ^ 60 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 9 * (q ^ 2) ^ 64 * (4 * r₁ ^ 3) ^ 32 *
                (3 * u ^ 3) ^ 35 * (3 * r₂ ^ 2) ^ 60 := by
              have h1 := Nat.pow_lt_pow_left he_u (by decide : 9 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 64
              have h3 := Nat.pow_le_pow_left hTw2 32
              have h4 := Nat.pow_le_pow_left (le_of_lt hmut) 35
              have h5 := Nat.pow_le_pow_left (le_of_lt hqr1u) 60
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                  h3 (by positivity)) h4 (by positivity)) h5 (by positivity)
          _ = (q ^ 128 * r₁ ^ 96 * r₂ ^ 120 * u ^ 105) *
                ((6 ^ 9 * 4 ^ 32 * 3 ^ 95) * n ^ 18 * K ^ 36) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 9 + 32 + 95 ≤ 2 * 100 - 36)
      calc 6 ^ 9 * 4 ^ 32 * 3 ^ 95
          ≤ 15 ^ (1 * 9) * 15 ^ (1 * 32) * 15 ^ (1 * 95) :=
            Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (9 + 32 + 95) := by ring

private theorem p_sq_le_p_mul_succ_t (p : ℕ) : p ^ 2 ≤ p * (p + 1) := by
  rw [sq]; exact Nat.mul_le_mul_left p (Nat.le_succ p)

private theorem dB_S0_l1_t {h q r₁ r₂ u : ℕ}
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hu : u.Prime)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂)
    (hq_nh : ¬ (q ∣ h)) (hr₁_nh : ¬ (r₁ ∣ h))
    (hr₂_h : r₂ ∣ h) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ h)) (hu_nh : ¬ (u ∣ h)) :
    (∏ w ∈ ({q, r₁, r₂, u} : Finset ℕ), w) ^ 2 /
        Nat.gcd h ((∏ w ∈ ({q, r₁, r₂, u} : Finset ℕ), w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 := by
  have h1 : u ∉ ({r₁} : Finset ℕ) := by simp [hu_ner1]
  have h2 : r₂ ∉ ({u, r₁} : Finset ℕ) := by simp [hu_ner2.symm, hlt.ne']
  have h3 : q ∉ ({r₂, u, r₁} : Finset ℕ) := by simp [hr₂_neq.symm, hu_neq.symm, hr₁_neq.symm]
  have hS0_eq : ({q, r₁, r₂, u} : Finset ℕ) = insert q (insert r₂ (insert u {r₁})) := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hS0_eq,
    dB_insert_w1_t hq h3 hq_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption),
    dB_insert_s1_t hr₂ h2 hr₂_h hr₂_sq_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption),
    dB_insert_w1_t hu h1 hu_nh (by intro w hw; simp at hw; rwa [hw]),
    dB_singleton_w1_t hr₁ hr₁_nh]
  ring

/-- Shared helper for `L1 Tw2` (`zr ∈ S_{s₁}`) whenever an extra `u` factor is absorbed into `d_B^2`. -/
private theorem l1_tw2_zr_s1_extra_u_t
    {n q r₁ r₂ u zr C_u D_u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (_hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (_hu_pos : 0 < u) (_hzr_pos : 0 < zr)
    (_hCu : 0 < C_u) (hDu : D_u ≤ 36 * C_u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_u : 2 * r₂ < 3 * u ^ 2) (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hbd : C_u * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2) < D_u * n ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (C_u ^ 8 * 2 ^ 48) * P.p ^ 83 <
      (D_u ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32) * n ^ 16 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) ?_
    calc (q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) * ((C_u ^ 8 * 2 ^ 48) * P.p ^ 83)
        = (C_u * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2)) ^ 8 *
            (2 * P.p) ^ 16 * P.p ^ 10 * (P.p ^ 5) ^ 5 * (2 * r₂) ^ 24 * (2 * r₁) ^ 8 := by ring
      _ < (D_u * n ^ 2) ^ 8 * (q ^ 2) ^ 16 * (2 * r₂ ^ 2) ^ 10 *
            (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (3 * u ^ 2) ^ 24 * (3 * zr ^ 2) ^ 8 := by
          have h1 := Nat.pow_lt_pow_left hbd (by decide : 8 ≠ 0)
          have h2 := Nat.pow_le_pow_left h2p_q2 16
          have h3 := Nat.pow_le_pow_left hU2 10
          have h4 := Nat.pow_le_pow_left hU3 5
          have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 24
          have h6 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 8
          exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
              h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
      _ = (q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) *
            ((D_u ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32) * n ^ 16) := by ring
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
  have hD8 : D_u ^ 8 ≤ C_u ^ 8 * 15 ^ (2 * 8) := by
    calc D_u ^ 8 ≤ (36 * C_u) ^ 8 := Nat.pow_le_pow_left hDu 8
      _ = C_u ^ 8 * 36 ^ 8 := by ring
      _ ≤ C_u ^ 8 * 15 ^ (2 * 8) := Nat.mul_le_mul_left _ (pow_le_pow15_of_le_t (by norm_num))
  have htail : 2 ^ 10 * 2876 ^ 5 * 3 ^ 32 ≤ 15 ^ (10 + 15 + 32) := by
    calc 2 ^ 10 * 2876 ^ 5 * 3 ^ 32
        ≤ 15 ^ (1 * 10) * 15 ^ (3 * 5) * 15 ^ (1 * 32) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (10 + 15 + 32) := by rw [← pow_add, ← pow_add]
  calc D_u ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32
      = D_u ^ 8 * (2 ^ 10 * 2876 ^ 5 * 3 ^ 32) := by ring
    _ ≤ (C_u ^ 8 * 15 ^ (2 * 8)) * 15 ^ (10 + 15 + 32) := Nat.mul_le_mul hD8 htail
    _ = C_u ^ 8 * 15 ^ (16 + (10 + 15 + 32)) := by rw [mul_assoc, ← pow_add]
    _ ≤ (C_u ^ 8 * 2 ^ 48) * 15 ^ (2 * 83 - 0) := by
        calc C_u ^ 8 * 15 ^ (16 + (10 + 15 + 32))
            ≤ C_u ^ 8 * 15 ^ (2 * 83 - 0) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ = C_u ^ 8 * 1 * 15 ^ (2 * 83 - 0) := by ring
          _ ≤ (C_u ^ 8 * 2 ^ 48) * 15 ^ (2 * 83 - 0) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))

/-- Shared helper for `L1 Tw2` (`r₁ ∣ σ(V₁^2)`) when `2 * u < 3 * K ^ 4`. -/
private theorem l1_tw2_r1_v1_e_u_t
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (_hq_pos : 0 < q) (_hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_u : 2 * r₂ < 3 * u ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2) < 2 * n)
    (hKu : 2 * u < 3 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : 2 ^ 34 * P.p ^ 41 < (2 ^ 15 * 2876 ^ 2 * 3 ^ 26) * n ^ 8 * K ^ 48 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28) ?_
    calc (q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28) * (2 ^ 34 * P.p ^ 41)
        = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 8 * (2 * P.p) ^ 8 *
            P.p ^ 7 * (P.p ^ 5) ^ 2 * (2 * r₂) ^ 14 * (2 * u) ^ 12 := by ring
      _ < (2 * n) ^ 8 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 7 *
            (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 2 * (3 * u ^ 2) ^ 14 * (3 * K ^ 4) ^ 12 := by
          have h1 := Nat.pow_lt_pow_left hbase (by decide : 8 ≠ 0)
          have h2 := Nat.pow_le_pow_left h2p_q2 8
          have h3 := Nat.pow_le_pow_left hU2 7
          have h4 := Nat.pow_le_pow_left hU3 2
          have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 14
          have h6 := Nat.pow_le_pow_left (le_of_lt hKu) 12
          exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
              h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
      _ = (q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28) *
            ((2 ^ 15 * 2876 ^ 2 * 3 ^ 26) * n ^ 8 * K ^ 48) := by ring
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
  have h1 : 2876 ^ 2 * 3 ^ 26 ≤ 15 ^ (6 + 26) := by
    calc 2876 ^ 2 * 3 ^ 26 ≤ 15 ^ (3 * 2) * 15 ^ (1 * 26) :=
          Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num)) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (6 + 26) := by rw [← pow_add]
  calc 2 ^ 15 * 2876 ^ 2 * 3 ^ 26 = 2 ^ 15 * (2876 ^ 2 * 3 ^ 26) := by ring
    _ ≤ 2 ^ 34 * 15 ^ (2 * 41 - 48) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Shared helper for `L1 Tw2` (`r₁ ∣ σ(V₁^2)`) when `u^2` gives both `d_B^2 * u^2` and `r₂^2 * r₁^2 * u^2 < C * P.p^2`. -/
private theorem l1_tw2_r1_v1_h_u2_t
    {n q r₁ r₂ u C_b D_b C_h D_h : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (_hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (hu_pos : 0 < u)
    (_hCb : 0 < C_b) (hDb : D_b ≤ 36 * C_b) (hCh : 0 < C_h) (hDh : D_h ≤ 9 * C_h)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_u : 2 * r₂ < 3 * u ^ 2)
    (hbd : C_b * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6) < D_b * n ^ 2)
    (hh : C_h * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2) < D_h * P.p ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (C_b ^ 4 * C_h ^ 4 * 2 ^ 24) * P.p ^ 41 <
      (D_b ^ 4 * D_h ^ 4 * 2 ^ 10 * 2876 ^ 3 * 3 ^ 16) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32) ?_
    calc (P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32) * ((C_b ^ 4 * C_h ^ 4 * 2 ^ 24) * P.p ^ 41)
        = (C_b * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6)) ^ 4 *
            (C_h * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2)) ^ 4 *
            (2 * P.p) ^ 8 * P.p ^ 10 * (P.p ^ 5) ^ 3 * (2 * r₂) ^ 16 := by ring
      _ < (D_b * n ^ 2) ^ 4 * (D_h * P.p ^ 2) ^ 4 *
            (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 10 * (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (3 * u ^ 2) ^ 16 := by
          have h1 := Nat.pow_lt_pow_left hbd (by decide : 4 ≠ 0)
          have h2 := Nat.pow_le_pow_left (le_of_lt hh) 4
          have h3 := Nat.pow_le_pow_left h2p_q2 8
          have h4 := Nat.pow_le_pow_left hU2 10
          have h5 := Nat.pow_le_pow_left hU3 3
          have h6 := Nat.pow_le_pow_left (le_of_lt hr2_u) 16
          exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
              h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
      _ = (P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32) *
            ((D_b ^ 4 * D_h ^ 4 * 2 ^ 10 * 2876 ^ 3 * 3 ^ 16) * n ^ 8) := by ring
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
  have hDb4 : D_b ^ 4 ≤ C_b ^ 4 * 15 ^ (2 * 4) := by
    calc D_b ^ 4 ≤ (36 * C_b) ^ 4 := Nat.pow_le_pow_left hDb 4
      _ = C_b ^ 4 * 36 ^ 4 := by ring
      _ ≤ C_b ^ 4 * 15 ^ (2 * 4) := Nat.mul_le_mul_left _ (pow_le_pow15_of_le_t (by norm_num))
  have hDh4 : D_h ^ 4 ≤ C_h ^ 4 * 15 ^ (1 * 4) := by
    calc D_h ^ 4 ≤ (9 * C_h) ^ 4 := Nat.pow_le_pow_left hDh 4
      _ = C_h ^ 4 * 9 ^ 4 := by ring
      _ ≤ C_h ^ 4 * 15 ^ (1 * 4) := Nat.mul_le_mul_left _ (pow_le_pow15_of_le_t (by norm_num))
  have htail : 2 ^ 10 * 2876 ^ 3 * 3 ^ 16 ≤ 15 ^ (10 + 9 + 16) := by
    calc 2 ^ 10 * 2876 ^ 3 * 3 ^ 16
        ≤ 15 ^ (1 * 10) * 15 ^ (3 * 3) * 15 ^ (1 * 16) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (10 + 9 + 16) := by rw [← pow_add, ← pow_add]
  calc D_b ^ 4 * D_h ^ 4 * 2 ^ 10 * 2876 ^ 3 * 3 ^ 16
      = (D_b ^ 4 * D_h ^ 4) * (2 ^ 10 * 2876 ^ 3 * 3 ^ 16) := by ring
    _ ≤ ((C_b ^ 4 * 15 ^ (2 * 4)) * (C_h ^ 4 * 15 ^ (1 * 4))) * 15 ^ (10 + 9 + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul hDb4 hDh4) htail
    _ = (C_b ^ 4 * C_h ^ 4) * 15 ^ (8 + 4 + (10 + 9 + 16)) := by
        rw [show (C_b ^ 4 * 15 ^ (2 * 4)) * (C_h ^ 4 * 15 ^ (1 * 4)) * 15 ^ (10 + 9 + 16) =
          (C_b ^ 4 * C_h ^ 4) * (15 ^ 8 * 15 ^ 4 * 15 ^ (10 + 9 + 16)) by ring, ← pow_add, ← pow_add]
    _ ≤ (C_b ^ 4 * C_h ^ 4 * 2 ^ 24) * 15 ^ (2 * 41 - 0) := by
        calc (C_b ^ 4 * C_h ^ 4) * 15 ^ (8 + 4 + (10 + 9 + 16))
            ≤ (C_b ^ 4 * C_h ^ 4) * 15 ^ (2 * 41 - 0) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ = (C_b ^ 4 * C_h ^ 4) * 1 * 15 ^ (2 * 41 - 0) := by ring
          _ ≤ (C_b ^ 4 * C_h ^ 4 * 2 ^ 24) * 15 ^ (2 * 41 - 0) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))

/-- `L1` Exit 5: `Tw2 ∧ {SR1, SR2+QR1}` when `r₁ ∣ σ(z_r ^ (2 e_{z_r}))` (`z_r ∈ A`) and
either `2 ≤ e_{z_r}` or (`e_{z_r} = 1 ∧ ¬ (z_r ∣ h)`). -/
private theorem l1_exit5_tw2_zr_W1_or_e2_t
    {n q r₁ r₂ u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hu : u.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (hu_mem : u ∈ P.m.primeFactors) (hfu1 : P.m.factorization u = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1) (hu_odd : Odd u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hzr_mem : zr ∈ P.m.primeFactors) (hzr_not : zr ∉ ({q, r₁, r₂, u} : Finset ℕ))
    (hzr_dvd : r₁ ∣ σ 1 (zr ^ (2 * P.m.factorization zr)))
    (hcase : 2 ≤ P.m.factorization zr ∨
      (P.m.factorization zr = 1 ∧ ¬ (zr ∣ P.s * P.v ^ 2))) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hq_pos : 0 < q := hq.pos; have hr1_pos : 0 < r₁ := hr₁.pos
  have hr2_pos : 0 < r₂ := hr₂.pos; have hu_pos : 0 < u := hu.pos
  have hr2_u : 2 * r₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd hr₂_dvd_u
  set S₀ : Finset ℕ := {q, r₁, r₂, u}
  have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
    · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 :=
    dB_S0_l1_t hq hr₁ hr₂ hu hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
      hq_nh hr₁_nh hr₂_h hr₂_sq_nh hu_nh
  rcases hcase with hzr2 | ⟨hzr1, hzr_nh⟩
  · -- `2 ≤ e_{zr} ⇒ 2 * r₁ < 3 * K^4`
    have hKr1 : 2 * r₁ < 3 * K ^ 4 := e_ge_two_K_bound_t hodd P hzr_mem hzr2 hzr_dvd
    have hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2) < 2 * n := by
      have h := unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
      rwa [hdB0_val] at h
    have hmain : 2 ^ 24 * P.p ^ 41 < (2 ^ 10 * 2876 ^ 3 * 3 ^ 16) * n ^ 8 * K ^ 32 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * u ^ 16) ?_
      calc (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * u ^ 16) * (2 ^ 24 * P.p ^ 41)
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 8 * (2 * P.p) ^ 8 *
              P.p ^ 2 * (P.p ^ 5) ^ 3 * (2 * r₂) ^ 8 * (2 * r₁) ^ 8 := by ring
        _ < (2 * n) ^ 8 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 2 *
              (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (3 * u ^ 2) ^ 8 * (3 * K ^ 4) ^ 8 := by
            have h1 := Nat.pow_lt_pow_left hbase (by decide : 8 ≠ 0)
            have h2 := Nat.pow_le_pow_left h2p_q2 8
            have h3 := Nat.pow_le_pow_left hU2 2
            have h4 := Nat.pow_le_pow_left hU3 3
            have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 8
            have h6 := Nat.pow_le_pow_left (le_of_lt hKr1) 8
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
        _ = (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * u ^ 16) *
              ((2 ^ 10 * 2876 ^ 3 * 3 ^ 16) * n ^ 8 * K ^ 32) := by ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 10 + 9 + 16 ≤ 2 * 41 - 32)
    calc 2 ^ 10 * 2876 ^ 3 * 3 ^ 16
        ≤ 15 ^ (1 * 10) * 15 ^ (3 * 3) * 15 ^ (1 * 16) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (10 + 9 + 16) := by rw [← pow_add, ← pow_add]
  · -- `zr ∈ W₁`: form `S₁ = insert zr S₀`, escape prime `x' ∈ {u, zr}`!
    have hzr_p : zr.Prime := Nat.prime_of_mem_primeFactors hzr_mem
    have hzr_odd : Odd zr := odd_of_mem_m_primeFactors_oc hodd P hzr_mem
    have hzr_pos : 0 < zr := hzr_p.pos
    have hr1_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1 := by
      rwa [hzr1, mul_one, sigma_one_prime_sq_t hzr_p] at hzr_dvd
    have hr1_zr : 2 * r₁ < 3 * zr ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzr_p hzr_odd hr1_dvd_zr
    set S₁ : Finset ℕ := insert zr S₀
    have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw0
      · exact ⟨hzr_mem, hzr1, fun h ↦ hzr_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
      · exact hS₀ w hw0
    have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
        q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr ^ 2 := by
      rw [dB_insert_w1_t hzr_p hzr_not hzr_nh hS₀_p, hdB0_val]; ring
    obtain ⟨_, hdB1_eq, ⟨x', hx'_mem, z', hz'A, hx'z'⟩, hbound1, _⟩ :=
      master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
    have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not (by simp [S₀, h])
    have hx'_cases : x' = u ∨ x' = zr := by
      simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx'_mem
      rcases hx'_mem with hx | hx | hx | hx | hx | hx
      · exfalso; rw [hx] at hx'z'
        have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
        exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hp_dvd hz'A hx'z'
      · exact Or.inr hx
      · exfalso; rw [hx] at hx'z'
        have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
          (by simp [S₁, S₀]) (by simp [S₁, S₀]) hlt.ne hd1 hd2
        exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hz'A hx'z'
      · exfalso; rw [hx] at hx'z'
        have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
          (by simp [S₁, S₀]) (by simp [S₁, S₀]) hzr_ner2.symm hr₁_dvd_r2 hr1_dvd_zr
        exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hz'A hx'z'
      · exfalso; rw [hx] at hx'z'
        have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_dvd_u
        exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hz'A hx'z'
      · exact Or.inl hx
    have hraw := (hbound1 x' z' hz'A hx'z').1
    rw [hdB1_eq, hdB1_val] at hraw
    have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
    rcases hx'_cases with hx' | hx'
    · rw [hx'] at hraw
      have he : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 4 < 6 * n ^ 2 * K ^ 4 := by
        refine lt_of_le_of_lt ?_ hraw
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 4
            = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr ^ 2)) ^ 2 * u := by ring
          _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr ^ 2)) ^ 2 * u :=
              Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
      have hmain : 2 ^ 26 * P.p ^ 42 < (6 ^ 4 * 2 ^ 3 * 2876 ^ 3 * 3 ^ 18) * n ^ 8 * K ^ 16 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 24 * r₂ ^ 18 * u ^ 20 * zr ^ 16) ?_
        calc (q ^ 16 * r₁ ^ 24 * r₂ ^ 18 * u ^ 20 * zr ^ 16) * (2 ^ 26 * P.p ^ 42)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 4) ^ 4 * (2 * P.p) ^ 8 *
                P.p ^ 3 * (P.p ^ 5) ^ 3 * (2 * r₂) ^ 10 * (2 * r₁) ^ 8 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 4 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 3 *
                (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (3 * u ^ 2) ^ 10 * (3 * zr ^ 2) ^ 8 := by
              have h1 := Nat.pow_lt_pow_left he (by decide : 4 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 8
              have h3 := Nat.pow_le_pow_left hU2 3
              have h4 := Nat.pow_le_pow_left hU3 3
              have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 10
              have h6 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 8
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
          _ = (q ^ 16 * r₁ ^ 24 * r₂ ^ 18 * u ^ 20 * zr ^ 16) *
                ((6 ^ 4 * 2 ^ 3 * 2876 ^ 3 * 3 ^ 18) * n ^ 8 * K ^ 16) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 4 + 3 + 9 + 18 ≤ 2 * 42 - 16)
      calc 6 ^ 4 * 2 ^ 3 * 2876 ^ 3 * 3 ^ 18
          ≤ 15 ^ (1 * 4) * 15 ^ (1 * 3) * 15 ^ (3 * 3) * 15 ^ (1 * 18) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (4 + 3 + 9 + 18) := by rw [← pow_add, ← pow_add, ← pow_add]
    · rw [hx'] at hraw
      have he : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 5 < 6 * n ^ 2 * K ^ 4 := by
        refine lt_of_le_of_lt ?_ hraw
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 5
            = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr ^ 2)) ^ 2 * zr := by ring
          _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr ^ 2)) ^ 2 * zr :=
              Nat.mul_le_mul_right zr (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
      have hmain : 2 ^ 104 * P.p ^ 167 < (6 ^ 16 * 2 ^ 6 * 2876 ^ 13 * 3 ^ 72) * n ^ 32 * K ^ 64 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * u ^ 64 * zr ^ 80) ?_
        calc (q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * u ^ 64 * zr ^ 80) * (2 ^ 104 * P.p ^ 167)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 5) ^ 16 * (2 * P.p) ^ 32 *
                P.p ^ 6 * (P.p ^ 5) ^ 13 * (2 * r₂) ^ 32 * (2 * r₁) ^ 40 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 32 * (2 * r₂ ^ 2) ^ 6 *
                (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 13 * (3 * u ^ 2) ^ 32 * (3 * zr ^ 2) ^ 40 := by
              have h1 := Nat.pow_lt_pow_left he (by decide : 16 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 32
              have h3 := Nat.pow_le_pow_left hU2 6
              have h4 := Nat.pow_le_pow_left hU3 13
              have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 32
              have h6 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 40
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
          _ = (q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * u ^ 64 * zr ^ 80) *
                ((6 ^ 16 * 2 ^ 6 * 2876 ^ 13 * 3 ^ 72) * n ^ 32 * K ^ 64) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 6 + 39 + 72 ≤ 2 * 167 - 64)
      calc 6 ^ 16 * 2 ^ 6 * 2876 ^ 13 * 3 ^ 72
          ≤ 15 ^ (1 * 16) * 15 ^ (1 * 6) * 15 ^ (3 * 13) * 15 ^ (1 * 72) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (16 + 6 + 39 + 72) := by rw [← pow_add, ← pow_add, ← pow_add]

/-- `L1` Exit 5: `Tw2 ∧ {SR1, SR2+QR1}` when `r₁ ∣ zr^2 + zr + 1` with `zr ∈ S_{s₁}`. -/
private theorem l1_exit5_tw2_zr_S1_t
    {n q r₁ r₂ u zr k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hu : u.Prime) (hzr : zr.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (hu_mem : u ∈ P.m.primeFactors) (hfu1 : P.m.factorization u = 1)
    (hzr_mem : zr ∈ P.m.primeFactors) (hfzr1 : P.m.factorization zr = 1)
    (hr₁_odd : Odd r₁) (hr₂_odd : Odd r₂) (hu_odd : Odd u) (hzr_odd : Odd zr)
    (hq73 : 73 ≤ q) (hlt : r₁ < r₂)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂)
    (hzr_not : zr ∉ ({q, r₁, r₂, u} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hzr_h : zr ∣ P.s * P.v ^ 2) (hzr_sq_nh : ¬ (zr ^ 2 ∣ P.s * P.v ^ 2))
    (hk3 : 3 ≤ k) (hk_odd : Odd k) (hk_eq : q ^ 2 + q + 1 = k * P.p)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1)
    (hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1)
    (hu_nk : ¬ (u ∣ q ^ 2 + q + 1)) (hu_nr2 : ¬ (u ∣ r₂ ^ 2 + r₂ + 1))
    (hu_nv1sq : ¬ (u ^ 2 ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
      (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2)))
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hq_pos : 0 < q := hq.pos; have hr1_pos : 0 < r₁ := hr₁.pos
  have hr2_pos : 0 < r₂ := hr₂.pos; have hu_pos : 0 < u := hu.pos; have hzr_pos : 0 < zr := hzr.pos
  have hr2_u : 2 * r₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd hr₂_dvd_u
  have hr1_zr : 2 * r₁ < 3 * zr ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzr hzr_odd hr₁_dvd_zr
  set S₀ : Finset ℕ := {q, r₁, r₂, u}
  set S₁ : Finset ℕ := insert zr S₀
  have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
    · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw0
    · exact ⟨hzr_mem, hfzr1, hzr_sq_nh⟩
    · exact hS₀ w hw0
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr := by
    rw [dB_insert_s1_t hzr hzr_not hzr_h hzr_sq_nh hS₀_p,
      dB_S0_l1_t hq hr₁ hr₂ hu hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
        hq_nh hr₁_nh hr₂_h hr₂_sq_nh hu_nh]
    ring
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr) < 2 * n := by
    have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
    rwa [hdB1_val] at h
  have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not (by simp [S₀, h])
  -- Escape on `S₁` always produces `x' ∈ {u, zr}`!
  have hesc1 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2 < 6 * n ^ 2 * K ^ 4 ∨
      P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3 < 6 * n ^ 2 * K ^ 4 := by
    obtain ⟨_, hdB1_eq, ⟨x', hx'_mem, z', hz'A, hx'z'⟩, hbound1, _⟩ :=
      master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
    have hraw := (hbound1 x' z' hz'A hx'z').1
    rw [hdB1_eq, hdB1_val] at hraw
    have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx'_mem
    rcases hx'_mem with hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hx'z'
      have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hp_dvd hz'A hx'z'
    · right; rw [hx] at hraw
      refine lt_of_le_of_lt ?_ hraw
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) ^ 2 * zr := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) ^ 2 * zr :=
            Nat.mul_le_mul_right zr (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
    · exfalso; rw [hx] at hx'z'
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀]) (by simp [S₁, S₀]) hlt.ne hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hz'A hx'z'
    · exfalso; rw [hx] at hx'z'
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀]) (by simp [S₁, S₀]) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hz'A hx'z'
    · exfalso; rw [hx] at hx'z'
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hz'A hx'z'
    · left; rw [hx] at hraw
      refine lt_of_le_of_lt ?_ hraw
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) ^ 2 * u := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) ^ 2 * u :=
            Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
  -- Case 1: `u ∣ zr^2 + zr + 1`
  by_cases hu_zr : u ∣ zr ^ 2 + zr + 1
  · have hr1u_zr : 2 * (r₁ * u) < 3 * zr ^ 2 :=
      two_mul_lt_three_sq_of_dvd_quad_t hzr hzr_odd
        (((Nat.coprime_primes hr₁ hu).mpr hu_ner1.symm).mul_dvd_of_dvd_of_dvd hr₁_dvd_zr hu_zr)
    rcases hesc1 with he_u | he_zr
    · have hmain : 2 ^ 48 * P.p ^ 83 < (6 ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32) * n ^ 16 * K ^ 32 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) ?_
        calc (q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) * (2 ^ 48 * P.p ^ 83)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2) ^ 8 * (2 * P.p) ^ 16 *
                P.p ^ 10 * (P.p ^ 5) ^ 5 * (2 * r₂) ^ 24 * (2 * (r₁ * u)) ^ 8 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 8 * (q ^ 2) ^ 16 * (2 * r₂ ^ 2) ^ 10 *
                (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (3 * u ^ 2) ^ 24 * (3 * zr ^ 2) ^ 8 := by
              have h1 := Nat.pow_lt_pow_left he_u (by decide : 8 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 16
              have h3 := Nat.pow_le_pow_left hU2 10
              have h4 := Nat.pow_le_pow_left hU3 5
              have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 24
              have h6 := Nat.pow_le_pow_left (le_of_lt hr1u_zr) 8
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
          _ = (q ^ 32 * r₁ ^ 40 * r₂ ^ 40 * u ^ 48 * zr ^ 16) *
                ((6 ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32) * n ^ 16 * K ^ 32) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 8 + 10 + 15 + 32 ≤ 2 * 83 - 32)
      calc 6 ^ 8 * 2 ^ 10 * 2876 ^ 5 * 3 ^ 32
          ≤ 15 ^ (1 * 8) * 15 ^ (1 * 10) * 15 ^ (3 * 5) * 15 ^ (1 * 32) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (8 + 10 + 15 + 32) := by rw [← pow_add, ← pow_add, ← pow_add]
    · have hmain : 2 ^ 100 * P.p ^ 167 < (6 ^ 16 * 2 ^ 16 * 2876 ^ 11 * 3 ^ 68) * n ^ 32 * K ^ 64 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 88 * r₂ ^ 76 * u ^ 88 * zr ^ 48) ?_
        calc (q ^ 64 * r₁ ^ 88 * r₂ ^ 76 * u ^ 88 * zr ^ 48) * (2 ^ 100 * P.p ^ 167)
            = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 16 * (2 * P.p) ^ 32 *
                P.p ^ 16 * (P.p ^ 5) ^ 11 * (2 * r₂) ^ 44 * (2 * (r₁ * u)) ^ 24 := by ring
          _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 32 * (2 * r₂ ^ 2) ^ 16 *
                (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 11 * (3 * u ^ 2) ^ 44 * (3 * zr ^ 2) ^ 24 := by
              have h1 := Nat.pow_lt_pow_left he_zr (by decide : 16 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 32
              have h3 := Nat.pow_le_pow_left hU2 16
              have h4 := Nat.pow_le_pow_left hU3 11
              have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 44
              have h6 := Nat.pow_le_pow_left (le_of_lt hr1u_zr) 24
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
          _ = (q ^ 64 * r₁ ^ 88 * r₂ ^ 76 * u ^ 88 * zr ^ 48) *
                ((6 ^ 16 * 2 ^ 16 * 2876 ^ 11 * 3 ^ 68) * n ^ 32 * K ^ 64) := by ring
      refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
      refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 16 + 33 + 68 ≤ 2 * 167 - 64)
      calc 6 ^ 16 * 2 ^ 16 * 2876 ^ 11 * 3 ^ 68
          ≤ 15 ^ (1 * 16) * 15 ^ (1 * 16) * 15 ^ (3 * 11) * 15 ^ (1 * 68) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
              (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
              (pow_le_pow15_of_le_t (by norm_num))
        _ = 15 ^ (16 + 16 + 33 + 68) := by rw [← pow_add, ← pow_add, ← pow_add]
  -- Case 2: `u ∣ r₁^2 + r₁ + 1` (`c2_resultant_Res5`!)
  · by_cases hu_r1 : u ∣ r₁ ^ 2 + r₁ + 1
    · have hqu_r1_dvd : q * u ∣ r₁ ^ 2 + r₁ + 1 :=
        ((Nat.coprime_primes hq hu).mpr hu_neq.symm).mul_dvd_of_dvd_of_dvd hd1 hu_r1
      obtain ⟨b₁, hb1⟩ := hqu_r1_dvd
      have hb1' : r₁ ^ 2 + r₁ + 1 = b₁ * q * u := by rw [hb1]; ring
      have hb1_pos : 1 ≤ b₁ := by
        by_contra h0; have : b₁ = 0 := by omega
        rw [this, zero_mul, zero_mul] at hb1'; nlinarith
      have hr₂_p1 : r₂ ∣ P.p + 1 := by
        rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_h 2
      have hqu_r1 : 2 * (q * u) < 3 * r₁ ^ 2 :=
        two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd ⟨b₁, hb1⟩
      rcases c2_resultant_Res5 hq hr₁_odd hr₂_odd hu_odd (by omega) hlt hk3 hk_odd hb1_pos
          hk_eq hd2 hb1' hr₂_dvd_u hr₂_p1 with hRes5A | hRes5B
      · rcases hesc1 with he_u | he_zr
        · have hmain : 2 ^ 108 * P.p ^ 167 < (6 ^ 16 * 2 ^ 51 * 113 ^ 10 * 3 ^ 76) * n ^ 32 * K ^ 64 := by
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 80 * r₂ ^ 102 * u ^ 120 * zr ^ 32) ?_
            calc (q ^ 64 * r₁ ^ 80 * r₂ ^ 102 * u ^ 120 * zr ^ 32) * (2 ^ 108 * P.p ^ 167)
                = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2) ^ 16 * (2 * P.p) ^ 32 *
                    P.p ^ 51 * (2 * r₂) ^ 60 * (2 * r₁) ^ 16 * (P.p ^ 2 * u ^ 4 * r₂) ^ 10 := by ring
              _ < (6 * n ^ 2 * K ^ 4) ^ 16 * (q ^ 2) ^ 32 * (2 * r₂ ^ 2) ^ 51 *
                    (3 * u ^ 2) ^ 60 * (3 * zr ^ 2) ^ 16 * (113 * r₁ ^ 8) ^ 10 := by
                  have h1 := Nat.pow_lt_pow_left he_u (by decide : 16 ≠ 0)
                  have h2 := Nat.pow_le_pow_left h2p_q2 32
                  have h3 := Nat.pow_le_pow_left hU2 51
                  have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 60
                  have h5 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 16
                  have h6 := Nat.pow_le_pow_left hRes5A 10
                  exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                    (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                      h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
              _ = (q ^ 64 * r₁ ^ 80 * r₂ ^ 102 * u ^ 120 * zr ^ 32) *
                    ((6 ^ 16 * 2 ^ 51 * 113 ^ 10 * 3 ^ 76) * n ^ 32 * K ^ 64) := by ring
          refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
          refine le_mul_pow15_t (by positivity) ?_ (by omega : 16 + 51 + 20 + 76 ≤ 2 * 167 - 64)
          calc 6 ^ 16 * 2 ^ 51 * 113 ^ 10 * 3 ^ 76
              ≤ 15 ^ (1 * 16) * 15 ^ (1 * 51) * 15 ^ (2 * 10) * 15 ^ (1 * 76) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                  (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
                  (pow_le_pow15_of_le_t (by norm_num))
            _ = 15 ^ (16 + 51 + 20 + 76) := by rw [← pow_add, ← pow_add, ← pow_add]
        · have hmain : 2 ^ 220 * P.p ^ 333 < (6 ^ 32 * 2 ^ 97 * 113 ^ 22 * 3 ^ 156) * n ^ 64 * K ^ 128 := by
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 128 * r₁ ^ 176 * r₂ ^ 194 * u ^ 216 * zr ^ 96) ?_
            calc (q ^ 128 * r₁ ^ 176 * r₂ ^ 194 * u ^ 216 * zr ^ 96) * (2 ^ 220 * P.p ^ 333)
                = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 32 * (2 * P.p) ^ 64 *
                    P.p ^ 97 * (2 * r₂) ^ 108 * (2 * r₁) ^ 48 * (P.p ^ 2 * u ^ 4 * r₂) ^ 22 := by ring
              _ < (6 * n ^ 2 * K ^ 4) ^ 32 * (q ^ 2) ^ 64 * (2 * r₂ ^ 2) ^ 97 *
                    (3 * u ^ 2) ^ 108 * (3 * zr ^ 2) ^ 48 * (113 * r₁ ^ 8) ^ 22 := by
                  have h1 := Nat.pow_lt_pow_left he_zr (by decide : 32 ≠ 0)
                  have h2 := Nat.pow_le_pow_left h2p_q2 64
                  have h3 := Nat.pow_le_pow_left hU2 97
                  have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 108
                  have h5 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 48
                  have h6 := Nat.pow_le_pow_left hRes5A 22
                  exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                    (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                      h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
              _ = (q ^ 128 * r₁ ^ 176 * r₂ ^ 194 * u ^ 216 * zr ^ 96) *
                    ((6 ^ 32 * 2 ^ 97 * 113 ^ 22 * 3 ^ 156) * n ^ 64 * K ^ 128) := by ring
          refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
          refine le_mul_pow15_t (by positivity) ?_ (by omega : 32 + 97 + 44 + 156 ≤ 2 * 333 - 128)
          calc 6 ^ 32 * 2 ^ 97 * 113 ^ 22 * 3 ^ 156
              ≤ 15 ^ (1 * 32) * 15 ^ (1 * 97) * 15 ^ (2 * 22) * 15 ^ (1 * 156) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                  (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num)))
                  (pow_le_pow15_of_le_t (by norm_num))
            _ = 15 ^ (32 + 97 + 44 + 156) := by rw [← pow_add, ← pow_add, ← pow_add]
      · rcases hesc1 with he_u | he_zr
        · have hmain : 2 ^ 294 * P.p ^ 295 < (6 ^ 28 * 3 ^ 203 * 24093 ^ 23) * n ^ 56 * K ^ 112 := by
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 182 * r₁ ^ 140 * r₂ ^ 161 * u ^ 210 * zr ^ 56) ?_
            have hstep : (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2) ^ 28 * (2 * P.p) ^ 91 *
                    (2 * r₂) ^ 105 * (2 * r₁) ^ 28 * (2 * (q * u)) ^ 70 * (P.p ^ 4) ^ 23 <
                  (6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 91 * (3 * u ^ 2) ^ 105 *
                    (3 * zr ^ 2) ^ 28 * (3 * r₁ ^ 2) ^ 70 * (24093 * r₂ ^ 7) ^ 23 := by
              have h1 := Nat.pow_lt_pow_left he_u (by decide : 28 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 91
              have h3 := Nat.pow_le_pow_left (le_of_lt hr2_u) 105
              have h4 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 28
              have h5 := Nat.pow_le_pow_left (le_of_lt hqu_r1) 70
              have h6 := Nat.pow_le_pow_left hRes5B 23
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
            have hl : ∀ c2 : ℕ,
                (q ^ 182 * r₁ ^ 140 * r₂ ^ 161 * u ^ 210 * zr ^ 56) * (c2 ^ 294 * P.p ^ 295) =
                (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2) ^ 28 * (c2 * P.p) ^ 91 *
                  (c2 * r₂) ^ 105 * (c2 * r₁) ^ 28 * (c2 * (q * u)) ^ 70 * (P.p ^ 4) ^ 23 := by
              intro c2; simp only [mul_pow, ← pow_mul]; ring
            have hr : ∀ c3 c6 cA : ℕ,
                (c6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 91 * (c3 * u ^ 2) ^ 105 *
                  (c3 * zr ^ 2) ^ 28 * (c3 * r₁ ^ 2) ^ 70 * (cA * r₂ ^ 7) ^ 23 =
                (q ^ 182 * r₁ ^ 140 * r₂ ^ 161 * u ^ 210 * zr ^ 56) *
                  ((c6 ^ 28 * c3 ^ 203 * cA ^ 23) * n ^ 56 * K ^ 112) := by
              intro c3 c6 cA; simp only [mul_pow, ← pow_mul]; ring
            calc (q ^ 182 * r₁ ^ 140 * r₂ ^ 161 * u ^ 210 * zr ^ 56) * (2 ^ 294 * P.p ^ 295)
                = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 * zr ^ 2) ^ 28 * (2 * P.p) ^ 91 *
                    (2 * r₂) ^ 105 * (2 * r₁) ^ 28 * (2 * (q * u)) ^ 70 * (P.p ^ 4) ^ 23 := hl 2
              _ < (6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 91 * (3 * u ^ 2) ^ 105 *
                    (3 * zr ^ 2) ^ 28 * (3 * r₁ ^ 2) ^ 70 * (24093 * r₂ ^ 7) ^ 23 := hstep
              _ = (q ^ 182 * r₁ ^ 140 * r₂ ^ 161 * u ^ 210 * zr ^ 56) *
                    ((6 ^ 28 * 3 ^ 203 * 24093 ^ 23) * n ^ 56 * K ^ 112) := hr 3 6 24093
          refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
          refine le_mul_pow15_t (by positivity) ?_ (by omega : 28 + 203 + 92 ≤ 2 * 295 - 112)
          calc 6 ^ 28 * 3 ^ 203 * 24093 ^ 23
              ≤ 15 ^ (1 * 28) * 15 ^ (1 * 203) * 15 ^ (4 * 23) :=
                Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                  (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
            _ = 15 ^ (28 + 203 + 92) := by rw [← pow_add, ← pow_add]
        · have hmain : 2 ^ 307 * P.p ^ 290 < (6 ^ 28 * 3 ^ 213 * 24093 ^ 21) * n ^ 56 * K ^ 112 := by
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) ?_
            have hstep : (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 28 * (2 * P.p) ^ 94 *
                    (2 * r₂) ^ 94 * (2 * r₁) ^ 42 * (2 * (q * u)) ^ 77 * (P.p ^ 4) ^ 21 <
                  (6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 94 * (3 * u ^ 2) ^ 94 *
                    (3 * zr ^ 2) ^ 42 * (3 * r₁ ^ 2) ^ 77 * (24093 * r₂ ^ 7) ^ 21 := by
              have h1 := Nat.pow_lt_pow_left he_zr (by decide : 28 ≠ 0)
              have h2 := Nat.pow_le_pow_left h2p_q2 94
              have h3 := Nat.pow_le_pow_left (le_of_lt hr2_u) 94
              have h4 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 42
              have h5 := Nat.pow_le_pow_left (le_of_lt hqu_r1) 77
              have h6 := Nat.pow_le_pow_left hRes5B 21
              exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                  h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
            have hl : ∀ c2 : ℕ,
                (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) * (c2 ^ 307 * P.p ^ 290) *
                  (q * r₂ ^ 3 * u) =
                (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 28 * (c2 * P.p) ^ 94 *
                  (c2 * r₂) ^ 94 * (c2 * r₁) ^ 42 * (c2 * (q * u)) ^ 77 * (P.p ^ 4) ^ 21 := by
              intro c2; simp only [mul_pow, ← pow_mul]; ring
            have hr : ∀ c3 c6 cA : ℕ,
                (c6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 94 * (c3 * u ^ 2) ^ 94 *
                  (c3 * zr ^ 2) ^ 42 * (c3 * r₁ ^ 2) ^ 77 * (cA * r₂ ^ 7) ^ 21 =
                (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) *
                  ((c6 ^ 28 * c3 ^ 213 * cA ^ 21) * n ^ 56 * K ^ 112) := by
              intro c3 c6 cA; simp only [mul_pow, ← pow_mul]; ring
            have hdrop : (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) * (2 ^ 307 * P.p ^ 290) ≤
                (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 28 * (2 * P.p) ^ 94 *
                  (2 * r₂) ^ 94 * (2 * r₁) ^ 42 * (2 * (q * u)) ^ 77 * (P.p ^ 4) ^ 21 := by
              have h1 : 1 ≤ q * r₂ ^ 3 * u := Nat.mul_pos (Nat.mul_pos hq_pos (pow_pos hr2_pos 3)) hu_pos
              calc (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) * (2 ^ 307 * P.p ^ 290)
                  = (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) * (2 ^ 307 * P.p ^ 290) * 1 :=
                    (mul_one _).symm
                _ ≤ (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) * (2 ^ 307 * P.p ^ 290) *
                      (q * r₂ ^ 3 * u) := Nat.mul_le_mul_left _ h1
                _ = (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 28 * (2 * P.p) ^ 94 *
                      (2 * r₂) ^ 94 * (2 * r₁) ^ 42 * (2 * (q * u)) ^ 77 * (P.p ^ 4) ^ 21 := hl 2
            refine lt_of_le_of_lt hdrop ?_
            calc (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 4 * zr ^ 3) ^ 28 * (2 * P.p) ^ 94 *
                    (2 * r₂) ^ 94 * (2 * r₁) ^ 42 * (2 * (q * u)) ^ 77 * (P.p ^ 4) ^ 21
                < (6 * n ^ 2 * K ^ 4) ^ 28 * (q ^ 2) ^ 94 * (3 * u ^ 2) ^ 94 *
                    (3 * zr ^ 2) ^ 42 * (3 * r₁ ^ 2) ^ 77 * (24093 * r₂ ^ 7) ^ 21 := hstep
              _ = (q ^ 188 * r₁ ^ 154 * r₂ ^ 147 * u ^ 188 * zr ^ 84) *
                    ((6 ^ 28 * 3 ^ 213 * 24093 ^ 21) * n ^ 56 * K ^ 112) := hr 3 6 24093
          refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
          refine le_mul_pow15_t (by positivity) ?_ (by omega : 28 + 213 + 84 ≤ 2 * 290 - 112)
          calc 6 ^ 28 * 3 ^ 213 * 24093 ^ 21
              ≤ 15 ^ (1 * 28) * 15 ^ (1 * 213) * 15 ^ (4 * 21) :=
                Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                  (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
            _ = 15 ^ (28 + 213 + 84) := by rw [← pow_add, ← pow_add]
    -- Case 3: `u ∤ σ(B₁₀^2)` ⇒ trace `u^2` via `prime_sq_dest_outside_S0_t`!
    · have hu_notS1 : ∀ y ∈ S₁, ¬ (u ∣ y ^ 2 + y + 1) := by
        intro y hy; simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy | hy | hy <;> rw [hy]
        · exact hu_zr
        · exact hu_nk
        · exact hu_r1
        · exact hu_nr2
        · intro h; exact hu.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_refl u) (u + 1))).mp
            (by rw [show u * (u + 1) + 1 = u ^ 2 + u + 1 by ring]; exact h))
      have he_u_kill : 2 * u < 3 * K ^ 4 → (radical n) ^ 82 < n ^ 49 := by
        intro hKu
        have hmain : 2 ^ 58 * P.p ^ 82 < (2 ^ 25 * 2876 ^ 5 * 3 ^ 42) * n ^ 16 * K ^ 48 := by
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 32 * r₁ ^ 40 * r₂ ^ 38 * u ^ 44 * zr ^ 16) ?_
          calc (q ^ 32 * r₁ ^ 40 * r₂ ^ 38 * u ^ 44 * zr ^ 16) * (2 ^ 58 * P.p ^ 82)
              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) ^ 16 * (2 * P.p) ^ 16 *
                  P.p ^ 9 * (P.p ^ 5) ^ 5 * (2 * r₂) ^ 22 * (2 * r₁) ^ 8 * (2 * u) ^ 12 := by ring
            _ < (2 * n) ^ 16 * (q ^ 2) ^ 16 * (2 * r₂ ^ 2) ^ 9 *
                  (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (3 * u ^ 2) ^ 22 * (3 * zr ^ 2) ^ 8 * (3 * K ^ 4) ^ 12 := by
                have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 16 ≠ 0)
                have h2 := Nat.pow_le_pow_left h2p_q2 16
                have h3 := Nat.pow_le_pow_left hU2 9
                have h4 := Nat.pow_le_pow_left hU3 5
                have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 22
                have h6 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 8
                have h7 := Nat.pow_le_pow_left (le_of_lt hKu) 12
                exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                  (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                    (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                      h3 (by positivity)) h4 (by positivity)) h5 (by positivity))
                  h6 (by positivity)) h7 (by positivity)
            _ = (q ^ 32 * r₁ ^ 40 * r₂ ^ 38 * u ^ 44 * zr ^ 16) *
                  ((2 ^ 25 * 2876 ^ 5 * 3 ^ 42) * n ^ 16 * K ^ 48) := by ring
        refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
        refine le_mul_pow15_t (by positivity) ?_ (by omega : 25 + 15 + 42 ≤ 2 * 82 - 48)
        calc 2 ^ 25 * 2876 ^ 5 * 3 ^ 42
            ≤ 15 ^ (1 * 25) * 15 ^ (3 * 5) * 15 ^ (1 * 42) :=
              Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
          _ = 15 ^ (25 + 15 + 42) := by rw [← pow_add, ← pow_add]
      obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
      rcases prime_sq_dest_outside_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hu_nh hu_notS1
          hu_nv1sq with ⟨huV, zu, hzuA, huzu⟩ | ⟨z, hzA, hu2z⟩ | ⟨z₁, hz1A, z₂, hz2A, hz12, huz1, huz2⟩
      · -- `u ∣ σ(V₁^2)` and `u ∣ σ(zu ^ (2 e_{zu}))`
        obtain ⟨hzu_m, hzu_notS1, hzu_notV1⟩ := hA1_mem zu hzuA
        have hzu_p : zu.Prime := Nat.prime_of_mem_primeFactors hzu_m
        have hzu_odd : Odd zu := odd_of_mem_m_primeFactors_oc hodd P hzu_m
        have hzu_ge1 : 1 ≤ P.m.factorization zu :=
          (hzu_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzu_m)
        by_cases hzu1 : P.m.factorization zu = 1
        · have hu_dvd_zu : u ∣ zu ^ 2 + zu + 1 := by
            rwa [hzu1, mul_one, sigma_one_prime_sq_t hzu_p] at huzu
          have hu_zu : 2 * u < 3 * zu ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzu_p hzu_odd hu_dvd_zu
          have hzu_sq_nh : ¬ (zu ^ 2 ∣ P.s * P.v ^ 2) := hzu_notV1 hzu1
          set S₂ : Finset ℕ := insert zu S₁
          have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
              ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact ⟨hzu_m, hzu1, hzu_sq_nh⟩
            · exact hS₁ w hw1
          by_cases hzu_h : zu ∣ P.s * P.v ^ 2
          · -- `zu ∈ S_{s₁} ⇒ r₂ * zr * zu * u < P.p`
            have hzu_ner2 : zu ≠ r₂ := fun h ↦ hzu_notS1 (by simp [S₁, S₀, h])
            have hzu_nezr : zu ≠ zr := fun h ↦ hzu_notS1 (by simp [S₁, h])
            have hs_dvd : r₂ * zr * zu ∣ P.s * P.v ^ 2 := by
              have hc1 : Nat.Coprime r₂ zr := (Nat.coprime_primes hr₂ hzr).mpr hzr_ner2.symm
              have hc2 : Nat.Coprime (r₂ * zr) zu :=
                ((Nat.coprime_primes hr₂ hzu_p).mpr hzu_ner2.symm).mul_left
                  ((Nat.coprime_primes hzr hzu_p).mpr hzu_nezr.symm)
              exact hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hr₂_h hzr_h) hzu_h
            have hzu_pos : 0 < zu := hzu_p.pos
            have hlt_v1 : (r₂ * zr * zu) * σ 1 ((∏ w ∈ P.m.primeFactors.filter
                (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) < P.p := by
              refine v1_sigma_lt_p_t hodd hperf P hα1 (by positivity) hs_dvd ?_
              intro w hw hwd
              have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
              have hw2 := (Finset.mem_filter.mp hw).2.2
              rcases hw_p.dvd_mul.mp hwd with h1 | h3
              · rcases hw_p.dvd_mul.mp h1 with h1a | h1b
                · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1a] at hw2; exact hr₂_sq_nh hw2
                · rw [(Nat.prime_dvd_prime_iff_eq hw_p hzr).mp h1b] at hw2; exact hzr_sq_nh hw2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hzu_p).mp h3] at hw2; exact hzu_sq_nh hw2
            have hσ_pos : 0 < σ 1 ((∏ w ∈ P.m.primeFactors.filter
                (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
              rw [sigma_prod_sq_primes_t (fun w hw ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1)]
              exact Finset.prod_pos fun w _ ↦ by positivity
            have hu_le_σ : u ≤ σ 1 ((∏ w ∈ P.m.primeFactors.filter
                (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) :=
              Nat.le_of_dvd hσ_pos huV
            have hr2zrzuu : r₂ * zr * zu * u < P.p :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ hu_le_σ) hlt_v1
            have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * zu) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
              rw [dB_insert_s1_t hzu_p hzu_notS1 hzu_h hzu_sq_nh hS₁_p, hdB1_val] at h
              simpa only [mul_assoc] using (by convert h using 2; ring)
            have hzu_pos : 0 < zu := hzu_p.pos
            have hmain : 2 ^ 40 * P.p ^ 41 < (2 ^ 18 * 2876 ^ 3 * 3 ^ 32) * n ^ 8 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32 * zr ^ 16 * zu ^ 16) ?_
              calc (P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32 * zr ^ 16 * zu ^ 16) * (2 ^ 40 * P.p ^ 41)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * zu)) ^ 8 * (r₂ * zr * zu * u) ^ 8 *
                      (2 * P.p) ^ 8 * P.p ^ 10 * (P.p ^ 5) ^ 3 * (2 * r₂) ^ 16 *
                      (2 * r₁) ^ 8 * (2 * u) ^ 8 := by ring
                _ < (2 * n) ^ 8 * P.p ^ 8 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 10 *
                      (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (3 * u ^ 2) ^ 16 *
                      (3 * zr ^ 2) ^ 8 * (3 * zu ^ 2) ^ 8 := by
                    have h1 := Nat.pow_lt_pow_left hbase2 (by decide : 8 ≠ 0)
                    have h2 := Nat.pow_le_pow_left (le_of_lt hr2zrzuu) 8
                    have h3 := Nat.pow_le_pow_left h2p_q2 8
                    have h4 := Nat.pow_le_pow_left hU2 10
                    have h5 := Nat.pow_le_pow_left hU3 3
                    have h6 := Nat.pow_le_pow_left (le_of_lt hr2_u) 16
                    have h7 := Nat.pow_le_pow_left (le_of_lt hr1_zr) 8
                    have h8 := Nat.pow_le_pow_left (le_of_lt hu_zu) 8
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                          (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                          h4 (by positivity)) h5 (by positivity)) h6 (by positivity))
                      h7 (by positivity)) h8 (by positivity)
                _ = (P.p ^ 8 * q ^ 16 * r₁ ^ 24 * r₂ ^ 32 * u ^ 32 * zr ^ 16 * zu ^ 16) *
                      ((2 ^ 18 * 2876 ^ 3 * 3 ^ 32) * n ^ 8) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 18 + 9 + 32 ≤ 2 * 41 - 0)
            calc 2 ^ 18 * 2876 ^ 3 * 3 ^ 32
                ≤ 15 ^ (1 * 18) * 15 ^ (3 * 3) * 15 ^ (1 * 32) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (18 + 9 + 32) := by rw [← pow_add, ← pow_add]
          · -- `zu ∈ W₁`: reduce directly to `l1_tw2_zr_s1_extra_u_t`!
            have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * zu ^ 2) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
              rw [dB_insert_w1_t hzu_p hzu_notS1 hzu_h hS₁_p, hdB1_val] at h
              convert h using 2; ring
            have hzu_pos : 0 < zu := hzu_p.pos
            have hbd : 4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2) < 36 * n ^ 2 := by
              refine Nat.lt_of_mul_lt_mul_left (a := zu ^ 4) ?_
              calc zu ^ 4 * (4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2))
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * zu ^ 2)) ^ 2 * (2 * u) ^ 2 := by ring
                _ < (2 * n) ^ 2 * (3 * zu ^ 2) ^ 2 :=
                    Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left hbase2 (by decide))
                      (Nat.pow_le_pow_left (le_of_lt hu_zu) 2) (by positivity)
                _ = zu ^ 4 * (36 * n ^ 2) := by ring
            exact l1_tw2_zr_s1_extra_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos hzr_pos
              (by decide) (by norm_num) h2p_q2 hU2 hU3 hr2_u hr1_zr hbd
        · exact he_u_kill (e_ge_two_K_bound_t hodd P hzu_m (by omega) huzu)
      · -- `u^2 ∣ σ(z^(2 e_z))`
        obtain ⟨hz_m, hz_notS1, hz_notV1⟩ := hA1_mem z hzA
        have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
        have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
        have hz_ge1 : 1 ≤ P.m.factorization z :=
          (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
        by_cases hz1 : P.m.factorization z = 1
        · have hu2_dvd_z : u ^ 2 ∣ z ^ 2 + z + 1 := by
            rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hu2z
          have hu2_lt_z2 : 2 * u ^ 2 < z ^ 2 := two_mul_sq_lt_sq_of_sq_dvd_quad_t hu hz_p hz_odd hu2_dvd_z
          have hz_sq_nh : ¬ (z ^ 2 ∣ P.s * P.v ^ 2) := hz_notV1 hz1
          set S₂ : Finset ℕ := insert z S₁
          have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
              ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact ⟨hz_m, hz1, hz_sq_nh⟩
            · exact hS₁ w hw1
          have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z) < 2 * n := by
            have h := unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
            have hge := dB_insert_ge_mul_t hz_p hz_notS1 hz_sq_nh hS₁_p
            rw [hdB1_val] at hge
            refine lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 2) ?_) h
            calc q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z = z * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr) := by ring
              _ ≤ _ := hge
          have hz_pos : 0 < z := hz_p.pos
          have hbd : 2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2) < 4 * n ^ 2 := by
            refine Nat.lt_of_mul_lt_mul_left (a := z ^ 2) ?_
            calc z ^ 2 * (2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2))
                = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z)) ^ 2 * (2 * u ^ 2) := by ring
              _ < (2 * n) ^ 2 * z ^ 2 :=
                  Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left hbase2 (by decide))
                    (le_of_lt hu2_lt_z2) (by positivity)
              _ = z ^ 2 * (4 * n ^ 2) := by ring
          exact l1_tw2_zr_s1_extra_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos hzr_pos
            (by decide) (by norm_num) h2p_q2 hU2 hU3 hr2_u hr1_zr hbd
        · exact he_u_kill (e_ge_two_K_bound_t hodd P hz_m (by omega)
            (dvd_trans (dvd_pow_self u (by decide)) hu2z))
      · -- `z₁ ≠ z₂ ∈ A₁`, `u ∣ σ(z₁)` and `u ∣ σ(z₂)`
        obtain ⟨hz1_m, hz1_notS1, hz1_notV1⟩ := hA1_mem z₁ hz1A
        obtain ⟨hz2_m, hz2_notS1, hz2_notV1⟩ := hA1_mem z₂ hz2A
        have hz1_p : z₁.Prime := Nat.prime_of_mem_primeFactors hz1_m
        have hz2_p : z₂.Prime := Nat.prime_of_mem_primeFactors hz2_m
        have hz1_odd : Odd z₁ := odd_of_mem_m_primeFactors_oc hodd P hz1_m
        have hz2_odd : Odd z₂ := odd_of_mem_m_primeFactors_oc hodd P hz2_m
        have hz1_ge1 : 1 ≤ P.m.factorization z₁ :=
          (hz1_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz1_m)
        have hz2_ge1 : 1 ≤ P.m.factorization z₂ :=
          (hz2_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz2_m)
        by_cases hz1_1 : P.m.factorization z₁ = 1
        · by_cases hz2_1 : P.m.factorization z₂ = 1
          · have hu_z1 : 2 * u < 3 * z₁ ^ 2 := by
              rw [hz1_1, mul_one, sigma_one_prime_sq_t hz1_p] at huz1
              exact two_mul_lt_three_sq_of_dvd_quad_t hz1_p hz1_odd huz1
            have hu_z2 : 2 * u < 3 * z₂ ^ 2 := by
              rw [hz2_1, mul_one, sigma_one_prime_sq_t hz2_p] at huz2
              exact two_mul_lt_three_sq_of_dvd_quad_t hz2_p hz2_odd huz2
            have hz1_sq_nh : ¬ (z₁ ^ 2 ∣ P.s * P.v ^ 2) := hz1_notV1 hz1_1
            have hz2_sq_nh : ¬ (z₂ ^ 2 ∣ P.s * P.v ^ 2) := hz2_notV1 hz2_1
            set S₂ : Finset ℕ := insert z₁ S₁
            set S₃ : Finset ℕ := insert z₂ S₂
            have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw1
              · exact ⟨hz1_m, hz1_1, hz1_sq_nh⟩
              · exact hS₁ w hw1
            have hS₂_p : ∀ w ∈ S₂, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₂ w hw).1
            have hS₃ : ∀ w ∈ S₃, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw2
              · exact ⟨hz2_m, hz2_1, hz2_sq_nh⟩
              · exact hS₂ w hw2
            have hz2_notS2 : z₂ ∉ S₂ := by
              intro h; rcases Finset.mem_insert.mp h with h1 | h2
              · exact hz12 h1.symm
              · exact hz2_notS1 h2
            have hbase3 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z₁ * z₂) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₃ hS₃
              have hge1 := dB_insert_ge_mul_t hz1_p hz1_notS1 hz1_sq_nh hS₁_p
              have hge2 := dB_insert_ge_mul_t hz2_p hz2_notS2 hz2_sq_nh hS₂_p
              rw [hdB1_val] at hge1
              refine lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 2) ?_) h
              calc q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z₁ * z₂
                  = z₂ * (z₁ * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr)) := by ring
                _ ≤ z₂ * ((∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2)) :=
                    Nat.mul_le_mul_left z₂ hge1
                _ ≤ _ := hge2
            have hz1_pos : 0 < z₁ := hz1_p.pos; have hz2_pos : 0 < z₂ := hz2_p.pos
            have hbd : 4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2) < 36 * n ^ 2 := by
              refine Nat.lt_of_mul_lt_mul_left (a := z₁ ^ 2 * z₂ ^ 2) ?_
              calc (z₁ ^ 2 * z₂ ^ 2) * (4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6 * zr ^ 2))
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * zr * z₁ * z₂)) ^ 2 *
                      (2 * u) * (2 * u) := by ring
                _ < (2 * n) ^ 2 * (3 * z₁ ^ 2) * (3 * z₂ ^ 2) :=
                    Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left hbase3 (by decide))
                        (le_of_lt hu_z1) (by positivity))
                      (le_of_lt hu_z2) (by positivity)
                _ = (z₁ ^ 2 * z₂ ^ 2) * (36 * n ^ 2) := by ring
            exact l1_tw2_zr_s1_extra_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos hzr_pos
              (by decide) (by norm_num) h2p_q2 hU2 hU3 hr2_u hr1_zr hbd
          · exact he_u_kill (e_ge_two_K_bound_t hodd P hz2_m (by omega) huz2)
        · exact he_u_kill (e_ge_two_K_bound_t hodd P hz1_m (by omega) huz1)

/-- `L1` Exit 5: `Tw2 ∧ {SR1, SR2+QR1}` when `r₁ ∣ σ(V₁^2)`. -/
private theorem l1_exit5_tw2_r1_V1_t
    {n q r₁ r₂ u k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hu : u.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (hu_mem : u ∈ P.m.primeFactors) (hfu1 : P.m.factorization u = 1)
    (hr₁_odd : Odd r₁) (hr₂_odd : Odd r₂) (hu_odd : Odd u)
    (hq73 : 73 ≤ q) (hlt : r₁ < r₂)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hk3 : 3 ≤ k) (hk_odd : Odd k) (hk_eq : q ^ 2 + q + 1 = k * P.p)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1)
    (hu_nk : ¬ (u ∣ q ^ 2 + q + 1)) (hu_nr2 : ¬ (u ∣ r₂ ^ 2 + r₂ + 1))
    (hr1_V1 : r₁ ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
      (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2))
    (hu_nv1sq : ¬ (u ^ 2 ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
      (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2)))
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set K := P.m / radical P.m
  set V₁ := P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2)
  set V := ∏ w ∈ V₁, w
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hq_pos : 0 < q := hq.pos; have hr1_pos : 0 < r₁ := hr₁.pos
  have hr2_pos : 0 < r₂ := hr₂.pos; have hu_pos : 0 < u := hu.pos
  have hr2_u : 2 * r₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd hr₂_dvd_u
  have hσV_pos : 0 < σ 1 (V ^ 2) := by
    rw [sigma_prod_sq_primes_t (fun w hw ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1)]
    exact Finset.prod_pos fun w _ ↦ by positivity
  set S₀ : Finset ℕ := {q, r₁, r₂, u}
  have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
    · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 :=
    dB_S0_l1_t hq hr₁ hr₂ hu hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
      hq_nh hr₁_nh hr₂_h hr₂_sq_nh hu_nh
  have hbase0 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2) < 2 * n := by
    have h := unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
    rwa [hdB0_val] at h
  -- Subcase 1: `u ∣ σ(V₁^2) ⇒ r₂ * r₁ * u < P.p`
  by_cases hu_V1 : u ∣ σ 1 (V ^ 2)
  · have hr1u_dvd_V : r₁ * u ∣ σ 1 (V ^ 2) :=
      ((Nat.coprime_primes hr₁ hu).mpr hu_ner1.symm).mul_dvd_of_dvd_of_dvd hr1_V1 hu_V1
    have hlt_v1 : r₂ * σ 1 (V ^ 2) < P.p := by
      refine v1_sigma_lt_p_t hodd hperf P hα1 hr2_pos hr₂_h ?_
      intro w hw hwd
      have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
      have hw2 := (Finset.mem_filter.mp hw).2.2
      rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp hwd] at hw2; exact hr₂_sq_nh hw2
    have hr2r1u : r₂ * r₁ * u < P.p := by
      calc r₂ * r₁ * u = r₂ * (r₁ * u) := by ring
        _ ≤ r₂ * σ 1 (V ^ 2) := Nat.mul_le_mul_left r₂ (Nat.le_of_dvd hσV_pos hr1u_dvd_V)
        _ < P.p := hlt_v1
    have hmain : 2 ^ 28 * P.p ^ 41 < (2 ^ 24 * 2876 ^ 5 * 3 ^ 20) * n ^ 8 * K ^ 0 := by
      rw [pow_zero, mul_one]
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * u ^ 40) ?_
      calc (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * u ^ 40) * (2 ^ 28 * P.p ^ 41)
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 8 * (r₂ * r₁ * u) ^ 24 *
              (2 * P.p) ^ 8 * P.p ^ 16 * (P.p ^ 5) ^ 5 * (2 * r₂) ^ 20 := by ring
        _ < (2 * n) ^ 8 * P.p ^ 24 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 16 *
              (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (3 * u ^ 2) ^ 20 := by
            have h1 := Nat.pow_lt_pow_left hbase0 (by decide : 8 ≠ 0)
            have h2 := Nat.pow_le_pow_left (le_of_lt hr2r1u) 24
            have h3 := Nat.pow_le_pow_left h2p_q2 8
            have h4 := Nat.pow_le_pow_left hU2 16
            have h5 := Nat.pow_le_pow_left hU3 5
            have h6 := Nat.pow_le_pow_left (le_of_lt hr2_u) 20
            exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
        _ = (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * u ^ 40) *
              ((2 ^ 24 * 2876 ^ 5 * 3 ^ 20) * n ^ 8) := by ring
    refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
    refine le_mul_pow15_t (by positivity) ?_ (by omega : 24 + 15 + 20 ≤ 2 * 41 - 0)
    calc 2 ^ 24 * 2876 ^ 5 * 3 ^ 20
        ≤ 15 ^ (1 * 24) * 15 ^ (3 * 5) * 15 ^ (1 * 20) :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
            (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
      _ = 15 ^ (24 + 15 + 20) := by rw [← pow_add, ← pow_add]
  -- Subcase 2: `u ∣ r₁^2 + r₁ + 1` (`Res5` + `S₀` escape forces `x = u → z ∈ A`)
  · obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
    by_cases hu_r1 : u ∣ r₁ ^ 2 + r₁ + 1
    · obtain ⟨_, _, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
      have hxu : x = u := by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with hx | hx | hx | hx | hx
        · exfalso; rw [hx] at hxz
          have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
          exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hp_dvd hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
            (by simp [S₀]) (by simp [S₀]) hlt.ne hd1 hd2
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := sq_dvd_sigma_B_of_mem_S0_and_V1_t hodd hperf P hα1 S₀ hS₀
            (by simp [S₀]) hr₁_dvd_r2 hr1_V1
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_nh hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_u
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_h hsat hzA hxz
        · exact hx
      rw [hxu] at hxz
      obtain ⟨hz_m, hz_notS0, hz_notV1⟩ := hA0_mem z hzA
      have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
      have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
      have hz_ge1 : 1 ≤ P.m.factorization z :=
        (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
      by_cases hz1 : P.m.factorization z = 1
      · have hu_dvd_z : u ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
        have hu_z : 2 * u < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hu_dvd_z
        have hz_sq_nh : ¬ (z ^ 2 ∣ P.s * P.v ^ 2) := hz_notV1 hz1
        have hz_pos : 0 < z := hz_p.pos
        have hqu_r1_dvd : q * u ∣ r₁ ^ 2 + r₁ + 1 :=
          ((Nat.coprime_primes hq hu).mpr hu_neq.symm).mul_dvd_of_dvd_of_dvd hd1 hu_r1
        obtain ⟨b₁, hb1⟩ := hqu_r1_dvd
        have hb1' : r₁ ^ 2 + r₁ + 1 = b₁ * q * u := by rw [hb1]; ring
        have hb1_pos : 1 ≤ b₁ := by
          by_contra h0; have : b₁ = 0 := by omega
          rw [this, zero_mul, zero_mul] at hb1'; nlinarith
        have hr₂_p1 : r₂ ∣ P.p + 1 := by
          rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_h 2
        have hqu_r1 : 2 * (q * u) < 3 * r₁ ^ 2 :=
          two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd ⟨b₁, hb1⟩
        set S₁ : Finset ℕ := insert z S₀
        have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
            ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw0
          · exact ⟨hz_m, hz1, hz_sq_nh⟩
          · exact hS₀ w hw0
        rcases c2_resultant_Res5 hq hr₁_odd hr₂_odd hu_odd (by omega) hlt hk3 hk_odd hb1_pos
            hk_eq hd2 hb1' hr₂_dvd_u hr₂_p1 with hRes5A | hRes5B
        · by_cases hz_h : z ∣ P.s * P.v ^ 2
          · have hz_ner2 : z ≠ r₂ := fun h ↦ hz_notS0 (by simp [S₀, h])
            have hs_dvd : r₂ * z ∣ P.s * P.v ^ 2 :=
              ((Nat.coprime_primes hr₂ hz_p).mpr hz_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_h hz_h
            have hlt_v1 : (r₂ * z) * σ 1 (V ^ 2) < P.p := by
              refine v1_sigma_lt_p_t hodd hperf P hα1 (by positivity) hs_dvd ?_
              intro w hw hwd
              have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
              have hw2 := (Finset.mem_filter.mp hw).2.2
              rcases hw_p.dvd_mul.mp hwd with h1 | h2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1] at hw2; exact hr₂_sq_nh hw2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hz_p).mp h2] at hw2; exact hz_sq_nh hw2
            have hr2zr1 : r₂ * z * r₁ < P.p :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hσV_pos hr1_V1)) hlt_v1
            have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_s1_t hz_p hz_notS0 hz_h hz_sq_nh hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hmain : 2 ^ 42 * P.p ^ 41 < (2 ^ 33 * 113 ^ 4 * 3 ^ 34) * n ^ 8 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 16 * q ^ 16 * r₁ ^ 32 * r₂ ^ 50 * u ^ 44 * z ^ 24) ?_
              calc (P.p ^ 16 * q ^ 16 * r₁ ^ 32 * r₂ ^ 50 * u ^ 44 * z ^ 24) * (2 ^ 42 * P.p ^ 41)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z)) ^ 8 * (r₂ * z * r₁) ^ 16 *
                      (2 * P.p) ^ 8 * P.p ^ 25 * (2 * r₂) ^ 22 *
                      (P.p ^ 2 * u ^ 4 * r₂) ^ 4 * (2 * u) ^ 12 := by ring
                _ < (2 * n) ^ 8 * P.p ^ 16 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 25 *
                      (3 * u ^ 2) ^ 22 * (113 * r₁ ^ 8) ^ 4 * (3 * z ^ 2) ^ 12 := by
                    have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 8 ≠ 0)
                    have h2 := Nat.pow_le_pow_left (le_of_lt hr2zr1) 16
                    have h3 := Nat.pow_le_pow_left h2p_q2 8
                    have h4 := Nat.pow_le_pow_left hU2 25
                    have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 22
                    have h6 := Nat.pow_le_pow_left hRes5A 4
                    have h7 := Nat.pow_le_pow_left (le_of_lt hu_z) 12
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                          h3 (by positivity)) h4 (by positivity)) h5 (by positivity))
                      h6 (by positivity)) h7 (by positivity)
                _ = (P.p ^ 16 * q ^ 16 * r₁ ^ 32 * r₂ ^ 50 * u ^ 44 * z ^ 24) *
                      ((2 ^ 33 * 113 ^ 4 * 3 ^ 34) * n ^ 8) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 33 + 8 + 34 ≤ 2 * 41 - 0)
            calc 2 ^ 33 * 113 ^ 4 * 3 ^ 34
                ≤ 15 ^ (1 * 33) * 15 ^ (2 * 4) * 15 ^ (1 * 34) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (33 + 8 + 34) := by rw [← pow_add, ← pow_add]
          · have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_w1_t hz_p hz_notS0 hz_h hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hmain : 2 ^ 32 * P.p ^ 41 < (2 ^ 21 * 113 ^ 2 * 3 ^ 24) * n ^ 8 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 16 * r₂ ^ 26 * u ^ 32 * z ^ 16) ?_
              calc (q ^ 16 * r₁ ^ 16 * r₂ ^ 26 * u ^ 32 * z ^ 16) * (2 ^ 32 * P.p ^ 41)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2)) ^ 8 * (2 * P.p) ^ 8 *
                      P.p ^ 13 * (2 * r₂) ^ 16 * (P.p ^ 2 * u ^ 4 * r₂) ^ 2 * (2 * u) ^ 8 := by ring
                _ < (2 * n) ^ 8 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 13 *
                      (3 * u ^ 2) ^ 16 * (113 * r₁ ^ 8) ^ 2 * (3 * z ^ 2) ^ 8 := by
                    have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 8 ≠ 0)
                    have h2 := Nat.pow_le_pow_left h2p_q2 8
                    have h3 := Nat.pow_le_pow_left hU2 13
                    have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 16
                    have h5 := Nat.pow_le_pow_left hRes5A 2
                    have h6 := Nat.pow_le_pow_left (le_of_lt hu_z) 8
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                        h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
                _ = (q ^ 16 * r₁ ^ 16 * r₂ ^ 26 * u ^ 32 * z ^ 16) *
                      ((2 ^ 21 * 113 ^ 2 * 3 ^ 24) * n ^ 8) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 21 + 4 + 24 ≤ 2 * 41 - 0)
            calc 2 ^ 21 * 113 ^ 2 * 3 ^ 24
                ≤ 15 ^ (1 * 21) * 15 ^ (2 * 2) * 15 ^ (1 * 24) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (21 + 4 + 24) := by rw [← pow_add, ← pow_add]
        · by_cases hz_h : z ∣ P.s * P.v ^ 2
          · have hz_ner2 : z ≠ r₂ := fun h ↦ hz_notS0 (by simp [S₀, h])
            have hs_dvd : r₂ * z ∣ P.s * P.v ^ 2 :=
              ((Nat.coprime_primes hr₂ hz_p).mpr hz_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_h hz_h
            have hlt_v1 : (r₂ * z) * σ 1 (V ^ 2) < P.p := by
              refine v1_sigma_lt_p_t hodd hperf P hα1 (by positivity) hs_dvd ?_
              intro w hw hwd
              have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
              have hw2 := (Finset.mem_filter.mp hw).2.2
              rcases hw_p.dvd_mul.mp hwd with h1 | h2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1] at hw2; exact hr₂_sq_nh hw2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hz_p).mp h2] at hw2; exact hz_sq_nh hw2
            have hr2zr1 : r₂ * z * r₁ < P.p :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hσV_pos hr1_V1)) hlt_v1
            have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_s1_t hz_p hz_notS0 hz_h hz_sq_nh hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hmain : 2 ^ 182 * P.p ^ 145 < (2 ^ 28 * 3 ^ 133 * 24093 ^ 17) * n ^ 28 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 28 * q ^ 98 * r₁ ^ 84 * r₂ ^ 119 * u ^ 126 * z ^ 56) ?_
              calc (P.p ^ 28 * q ^ 98 * r₁ ^ 84 * r₂ ^ 119 * u ^ 126 * z ^ 56) * (2 ^ 182 * P.p ^ 145)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z)) ^ 28 * (r₂ * z * r₁) ^ 28 *
                      (2 * P.p) ^ 49 * (2 * r₂) ^ 63 * (2 * (q * u)) ^ 42 *
                      (P.p ^ 4) ^ 17 * (2 * u) ^ 28 := by ring
                _ < (2 * n) ^ 28 * P.p ^ 28 * (q ^ 2) ^ 49 * (3 * u ^ 2) ^ 63 *
                      (3 * r₁ ^ 2) ^ 42 * (24093 * r₂ ^ 7) ^ 17 * (3 * z ^ 2) ^ 28 := by
                    have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 28 ≠ 0)
                    have h2 := Nat.pow_le_pow_left (le_of_lt hr2zr1) 28
                    have h3 := Nat.pow_le_pow_left h2p_q2 49
                    have h4 := Nat.pow_le_pow_left (le_of_lt hr2_u) 63
                    have h5 := Nat.pow_le_pow_left (le_of_lt hqu_r1) 42
                    have h6 := Nat.pow_le_pow_left hRes5B 17
                    have h7 := Nat.pow_le_pow_left (le_of_lt hu_z) 28
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                          h3 (by positivity)) h4 (by positivity)) h5 (by positivity))
                      h6 (by positivity)) h7 (by positivity)
                _ = (P.p ^ 28 * q ^ 98 * r₁ ^ 84 * r₂ ^ 119 * u ^ 126 * z ^ 56) *
                      ((2 ^ 28 * 3 ^ 133 * 24093 ^ 17) * n ^ 28) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 28 + 133 + 68 ≤ 2 * 145 - 0)
            calc 2 ^ 28 * 3 ^ 133 * 24093 ^ 17
                ≤ 15 ^ (1 * 28) * 15 ^ (1 * 133) * 15 ^ (4 * 17) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (28 + 133 + 68) := by rw [← pow_add, ← pow_add]
          · have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_w1_t hz_p hz_notS0 hz_h hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hmain : 2 ^ 77 * P.p ^ 73 < (2 ^ 14 * 3 ^ 56 * 24093 ^ 6) * n ^ 14 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 42 * r₁ ^ 28 * r₂ ^ 42 * u ^ 56 * z ^ 28) ?_
              calc (q ^ 42 * r₁ ^ 28 * r₂ ^ 42 * u ^ 56 * z ^ 28) * (2 ^ 77 * P.p ^ 73)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2)) ^ 14 * (2 * P.p) ^ 21 *
                      (2 * r₂) ^ 28 * (2 * (q * u)) ^ 14 * (P.p ^ 4) ^ 6 * (2 * u) ^ 14 := by ring
                _ < (2 * n) ^ 14 * (q ^ 2) ^ 21 * (3 * u ^ 2) ^ 28 *
                      (3 * r₁ ^ 2) ^ 14 * (24093 * r₂ ^ 7) ^ 6 * (3 * z ^ 2) ^ 14 := by
                    have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 14 ≠ 0)
                    have h2 := Nat.pow_le_pow_left h2p_q2 21
                    have h3 := Nat.pow_le_pow_left (le_of_lt hr2_u) 28
                    have h4 := Nat.pow_le_pow_left (le_of_lt hqu_r1) 14
                    have h5 := Nat.pow_le_pow_left hRes5B 6
                    have h6 := Nat.pow_le_pow_left (le_of_lt hu_z) 14
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                        h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
                _ = (q ^ 42 * r₁ ^ 28 * r₂ ^ 42 * u ^ 56 * z ^ 28) *
                      ((2 ^ 14 * 3 ^ 56 * 24093 ^ 6) * n ^ 14) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 14 + 56 + 24 ≤ 2 * 73 - 0)
            calc 2 ^ 14 * 3 ^ 56 * 24093 ^ 6
                ≤ 15 ^ (1 * 14) * 15 ^ (1 * 56) * 15 ^ (4 * 6) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (14 + 56 + 24) := by rw [← pow_add, ← pow_add]
      · exact l1_tw2_r1_v1_e_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
          h2p_q2 hU2 hU3 hr2_u hbase0 (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz)
    -- Subcase 3: `u ∤ σ(B^2)` ⇒ `u^2 ∣ σ(A^2)`!
    · have hu_notS0 : ∀ y ∈ S₀, ¬ (u ∣ y ^ 2 + y + 1) := by
        intro y hy; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy | hy <;> rw [hy]
        · exact hu_nk
        · exact hu_r1
        · exact hu_nr2
        · intro h; exact hu.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_refl u) (u + 1))).mp
            (by rw [show u * (u + 1) + 1 = u ^ 2 + u + 1 by ring]; exact h))
      rcases prime_sq_dest_outside_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hu_nh hu_notS0
          hu_nv1sq with ⟨huV', _⟩ | ⟨z, hzA, hu2z⟩ | ⟨z₁, hz1A, z₂, hz2A, hz12, huz1, huz2⟩
      · exact (hu_V1 huV').elim
      · -- `u^2 ∣ σ(z^(2 e_z))`
        obtain ⟨hz_m, hz_notS0, hz_notV1⟩ := hA0_mem z hzA
        have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
        have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
        have hz_ge1 : 1 ≤ P.m.factorization z :=
          (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
        by_cases hz1 : P.m.factorization z = 1
        · have hu2_dvd_z : u ^ 2 ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hu2z
          have hu2_lt_z2 : 2 * u ^ 2 < z ^ 2 := two_mul_sq_lt_sq_of_sq_dvd_quad_t hu hz_p hz_odd hu2_dvd_z
          have hz_sq_nh : ¬ (z ^ 2 ∣ P.s * P.v ^ 2) := hz_notV1 hz1
          have hz_pos : 0 < z := hz_p.pos
          set S₁ : Finset ℕ := insert z S₀
          have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
              ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw0
            · exact ⟨hz_m, hz1, hz_sq_nh⟩
            · exact hS₀ w hw0
          by_cases hz_h : z ∣ P.s * P.v ^ 2
          · have hz_ner2 : z ≠ r₂ := fun h ↦ hz_notS0 (by simp [S₀, h])
            have hs_dvd : r₂ * z ∣ P.s * P.v ^ 2 :=
              ((Nat.coprime_primes hr₂ hz_p).mpr hz_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_h hz_h
            have hlt_v1 : (r₂ * z) * σ 1 (V ^ 2) < P.p := by
              refine v1_sigma_lt_p_t hodd hperf P hα1 (by positivity) hs_dvd ?_
              intro w hw hwd
              have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
              have hw2 := (Finset.mem_filter.mp hw).2.2
              rcases hw_p.dvd_mul.mp hwd with h1 | h2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1] at hw2; exact hr₂_sq_nh hw2
              · rw [(Nat.prime_dvd_prime_iff_eq hw_p hz_p).mp h2] at hw2; exact hz_sq_nh hw2
            have hr2zr1 : r₂ * z * r₁ < P.p :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hσV_pos hr1_V1)) hlt_v1
            have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_s1_t hz_p hz_notS0 hz_h hz_sq_nh hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hbd : 2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6) < 4 * n ^ 2 := by
              refine Nat.lt_of_mul_lt_mul_left (a := z ^ 2) ?_
              calc z ^ 2 * (2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6))
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z)) ^ 2 * (2 * u ^ 2) := by ring
                _ < (2 * n) ^ 2 * z ^ 2 :=
                    Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left hbase1 (by decide))
                      (le_of_lt hu2_lt_z2) (by positivity)
                _ = z ^ 2 * (4 * n ^ 2) := by ring
            have hh : 2 * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2) < 1 * P.p ^ 2 := by
              refine Nat.lt_of_mul_lt_mul_left (a := z ^ 2) ?_
              calc z ^ 2 * (2 * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2))
                  = (r₂ * z * r₁) ^ 2 * (2 * u ^ 2) := by ring
                _ < P.p ^ 2 * z ^ 2 :=
                    Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left hr2zr1 (by decide))
                      (le_of_lt hu2_lt_z2) (by positivity)
                _ = z ^ 2 * (1 * P.p ^ 2) := by ring
            exact l1_tw2_r1_v1_h_u2_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
              (by decide) (by norm_num) (by decide) (by norm_num) h2p_q2 hU2 hU3 hr2_u hbd hh
          · -- `z ∈ W₁`
            have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2) < 2 * n := by
              have h := unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
              rw [dB_insert_w1_t hz_p hz_notS0 hz_h hS₀_p, hdB0_val] at h
              convert h using 2; ring
            have hmain : 2 ^ 16 * P.p ^ 21 < (2 ^ 8 * 2876 * 3 ^ 8) * n ^ 4 * K ^ 0 := by
              rw [pow_zero, mul_one]
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r₁ ^ 8 * r₂ ^ 12 * u ^ 16 * z ^ 8) ?_
              calc (q ^ 8 * r₁ ^ 8 * r₂ ^ 12 * u ^ 16 * z ^ 8) * (2 ^ 16 * P.p ^ 21)
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z ^ 2)) ^ 4 * (2 * P.p) ^ 4 *
                      P.p ^ 4 * (P.p ^ 5) * (2 * r₂) ^ 8 * (2 * u ^ 2) ^ 4 := by ring
                _ < (2 * n) ^ 4 * (q ^ 2) ^ 4 * (2 * r₂ ^ 2) ^ 4 *
                      (2876 * r₁ ^ 8 * r₂ ^ 4) * (3 * u ^ 2) ^ 8 * (z ^ 2) ^ 4 := by
                    have h1 := Nat.pow_lt_pow_left hbase1 (by decide : 4 ≠ 0)
                    have h2 := Nat.pow_le_pow_left h2p_q2 4
                    have h3 := Nat.pow_le_pow_left hU2 4
                    have h4 := hU3
                    have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 8
                    have h6 := Nat.pow_le_pow_left (le_of_lt hu2_lt_z2) 4
                    exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                      (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)) h3 (by positivity))
                        h4 (by positivity)) h5 (by positivity)) h6 (by positivity)
                _ = (q ^ 8 * r₁ ^ 8 * r₂ ^ 12 * u ^ 16 * z ^ 8) *
                      ((2 ^ 8 * 2876 * 3 ^ 8) * n ^ 4) := by ring
            refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
            refine le_mul_pow15_t (by positivity) ?_ (by omega : 8 + 3 + 8 ≤ 2 * 21 - 0)
            calc 2 ^ 8 * 2876 * 3 ^ 8
                ≤ 15 ^ (1 * 8) * 15 ^ 3 * 15 ^ (1 * 8) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num)) (by norm_num))
                    (pow_le_pow15_of_le_t (by norm_num))
              _ = 15 ^ (8 + 3 + 8) := by rw [← pow_add, ← pow_add]
        · exact l1_tw2_r1_v1_e_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
            h2p_q2 hU2 hU3 hr2_u hbase0
            (e_ge_two_K_bound_t hodd P hz_m (by omega) (dvd_trans (dvd_pow_self u (by decide)) hu2z))
      · -- `z₁ ≠ z₂ ∈ A`, `u ∣ σ(z₁)` and `u ∣ σ(z₂)`
        obtain ⟨hz1_m, hz1_notS0, hz1_notV1⟩ := hA0_mem z₁ hz1A
        obtain ⟨hz2_m, hz2_notS0, hz2_notV1⟩ := hA0_mem z₂ hz2A
        have hz1_p : z₁.Prime := Nat.prime_of_mem_primeFactors hz1_m
        have hz2_p : z₂.Prime := Nat.prime_of_mem_primeFactors hz2_m
        have hz1_odd : Odd z₁ := odd_of_mem_m_primeFactors_oc hodd P hz1_m
        have hz2_odd : Odd z₂ := odd_of_mem_m_primeFactors_oc hodd P hz2_m
        have hz1_ge1 : 1 ≤ P.m.factorization z₁ :=
          (hz1_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz1_m)
        have hz2_ge1 : 1 ≤ P.m.factorization z₂ :=
          (hz2_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz2_m)
        by_cases hz1_1 : P.m.factorization z₁ = 1
        · by_cases hz2_1 : P.m.factorization z₂ = 1
          · have hu_z1 : 2 * u < 3 * z₁ ^ 2 := by
              rw [hz1_1, mul_one, sigma_one_prime_sq_t hz1_p] at huz1
              exact two_mul_lt_three_sq_of_dvd_quad_t hz1_p hz1_odd huz1
            have hu_z2 : 2 * u < 3 * z₂ ^ 2 := by
              rw [hz2_1, mul_one, sigma_one_prime_sq_t hz2_p] at huz2
              exact two_mul_lt_three_sq_of_dvd_quad_t hz2_p hz2_odd huz2
            have hz1_sq_nh : ¬ (z₁ ^ 2 ∣ P.s * P.v ^ 2) := hz1_notV1 hz1_1
            have hz2_sq_nh : ¬ (z₂ ^ 2 ∣ P.s * P.v ^ 2) := hz2_notV1 hz2_1
            have hz1_pos : 0 < z₁ := hz1_p.pos; have hz2_pos : 0 < z₂ := hz2_p.pos
            -- Helper for symmetric `WS` case (`z_a ∉ h`)
            have hWS : ∀ {za zb : ℕ}, za.Prime → zb.Prime →
                za ∈ P.m.primeFactors → P.m.factorization za = 1 → za ∉ S₀ → ¬ (za ∣ P.s * P.v ^ 2) →
                zb ∈ P.m.primeFactors → P.m.factorization zb = 1 → zb ∉ S₀ → ¬ (zb ^ 2 ∣ P.s * P.v ^ 2) →
                za ≠ zb → 2 * u < 3 * za ^ 2 → 2 * u < 3 * zb ^ 2 → (radical n) ^ 82 < n ^ 49 := by
              intro za zb hza hzb hza_m hza1 hza_not hza_nh hzb_m hzb1 hzb_not hzb_sq_nh hne hu_a hu_b
              set Sa : Finset ℕ := insert za S₀
              set Sab : Finset ℕ := insert zb Sa
              have hSa : ∀ w ∈ Sa, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                  ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw0
                · exact ⟨hza_m, hza1, fun h ↦ hza_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
                · exact hS₀ w hw0
              have hSa_p : ∀ w ∈ Sa, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hSa w hw).1
              have hSab : ∀ w ∈ Sab, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                  ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwa
                · exact ⟨hzb_m, hzb1, hzb_sq_nh⟩
                · exact hSa w hwa
              have hzb_notSa : zb ∉ Sa := by
                intro h; rcases Finset.mem_insert.mp h with h1 | h2
                · exact hne h1.symm
                · exact hzb_not h2
              have hbase_ab : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * za ^ 2 * zb) < 2 * n := by
                have h := unitary_base_n_bound_t hodd hperf P hα1 Sab hSab
                have hge := dB_insert_ge_mul_t hzb hzb_notSa hzb_sq_nh hSa_p
                rw [dB_insert_w1_t hza hza_not hza_nh hS₀_p, hdB0_val] at hge
                refine lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 2) ?_) h
                calc q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * za ^ 2 * zb
                    = zb * (za ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) := by ring
                  _ ≤ _ := hge
              have hza_pos : 0 < za := hza.pos; have hzb_pos : 0 < zb := hzb.pos
              have hmain : 2 ^ 34 * P.p ^ 41 < (2 ^ 15 * 2876 ^ 2 * 3 ^ 26) * n ^ 8 * K ^ 0 := by
                rw [pow_zero, mul_one]
                refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28 * za ^ 16 * zb ^ 8) ?_
                calc (q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28 * za ^ 16 * zb ^ 8) * (2 ^ 34 * P.p ^ 41)
                    = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * za ^ 2 * zb)) ^ 8 * (2 * P.p) ^ 8 *
                        P.p ^ 7 * (P.p ^ 5) ^ 2 * (2 * r₂) ^ 14 * (2 * u) ^ 8 * (2 * u) ^ 4 := by ring
                  _ < (2 * n) ^ 8 * (q ^ 2) ^ 8 * (2 * r₂ ^ 2) ^ 7 *
                        (2876 * r₁ ^ 8 * r₂ ^ 4) ^ 2 * (3 * u ^ 2) ^ 14 *
                        (3 * za ^ 2) ^ 8 * (3 * zb ^ 2) ^ 4 := by
                      have h1 := Nat.pow_lt_pow_left hbase_ab (by decide : 8 ≠ 0)
                      have h2 := Nat.pow_le_pow_left h2p_q2 8
                      have h3 := Nat.pow_le_pow_left hU2 7
                      have h4 := Nat.pow_le_pow_left hU3 2
                      have h5 := Nat.pow_le_pow_left (le_of_lt hr2_u) 14
                      have h6 := Nat.pow_le_pow_left (le_of_lt hu_a) 8
                      have h7 := Nat.pow_le_pow_left (le_of_lt hu_b) 4
                      exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                        (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                          (Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
                            h3 (by positivity)) h4 (by positivity)) h5 (by positivity))
                        h6 (by positivity)) h7 (by positivity)
                  _ = (q ^ 16 * r₁ ^ 16 * r₂ ^ 22 * u ^ 28 * za ^ 16 * zb ^ 8) *
                        ((2 ^ 15 * 2876 ^ 2 * 3 ^ 26) * n ^ 8) := by ring
              refine rad92_of_p_n_K_t hodd hperf P hα1 (by omega) (by omega) ?_ hmain
              refine le_mul_pow15_t (by positivity) ?_ (by omega : 15 + 6 + 26 ≤ 2 * 41 - 0)
              calc 2 ^ 15 * 2876 ^ 2 * 3 ^ 26
                  ≤ 15 ^ (1 * 15) * 15 ^ (3 * 2) * 15 ^ (1 * 26) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15_of_le_t (by norm_num))
                      (pow_le_pow15_of_le_t (by norm_num))) (pow_le_pow15_of_le_t (by norm_num))
                _ = 15 ^ (15 + 6 + 26) := by rw [← pow_add, ← pow_add]
            by_cases hz1_h : z₁ ∣ P.s * P.v ^ 2
            · by_cases hz2_h : z₂ ∣ P.s * P.v ^ 2
              · -- Both `z₁, z₂ ∈ S_{s₁}` ⇒ `r₂ * z₁ * z₂ * r₁ < P.p` + `l1_tw2_r1_v1_h_u2_t`!
                have hz1_ner2 : z₁ ≠ r₂ := fun h ↦ hz1_notS0 (by simp [S₀, h])
                have hz2_ner2 : z₂ ≠ r₂ := fun h ↦ hz2_notS0 (by simp [S₀, h])
                have hs_dvd : r₂ * z₁ * z₂ ∣ P.s * P.v ^ 2 := by
                  have hc1 : Nat.Coprime r₂ z₁ := (Nat.coprime_primes hr₂ hz1_p).mpr hz1_ner2.symm
                  have hc2 : Nat.Coprime (r₂ * z₁) z₂ :=
                    ((Nat.coprime_primes hr₂ hz2_p).mpr hz2_ner2.symm).mul_left
                      ((Nat.coprime_primes hz1_p hz2_p).mpr hz12)
                  exact hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hr₂_h hz1_h) hz2_h
                have hlt_v1 : (r₂ * z₁ * z₂) * σ 1 (V ^ 2) < P.p := by
                  refine v1_sigma_lt_p_t hodd hperf P hα1 (by positivity) hs_dvd ?_
                  intro w hw hwd
                  have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
                  have hw2 := (Finset.mem_filter.mp hw).2.2
                  rcases hw_p.dvd_mul.mp hwd with h1 | h3
                  · rcases hw_p.dvd_mul.mp h1 with h1a | h1b
                    · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1a] at hw2; exact hr₂_sq_nh hw2
                    · rw [(Nat.prime_dvd_prime_iff_eq hw_p hz1_p).mp h1b] at hw2; exact hz1_sq_nh hw2
                  · rw [(Nat.prime_dvd_prime_iff_eq hw_p hz2_p).mp h3] at hw2; exact hz2_sq_nh hw2
                have hr2z12r1 : r₂ * z₁ * z₂ * r₁ < P.p :=
                  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hσV_pos hr1_V1)) hlt_v1
                set S₁ : Finset ℕ := insert z₁ S₀
                set S₂ : Finset ℕ := insert z₂ S₁
                have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                    ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                  intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw0
                  · exact ⟨hz1_m, hz1_1, hz1_sq_nh⟩
                  · exact hS₀ w hw0
                have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
                have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                    ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                  intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw1
                  · exact ⟨hz2_m, hz2_1, hz2_sq_nh⟩
                  · exact hS₁ w hw1
                have hz2_notS1 : z₂ ∉ S₁ := by
                  intro h; rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hz12 h1.symm
                  · exact hz2_notS0 h2
                have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z₁ * z₂) < 2 * n := by
                  have h := unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
                  rw [dB_insert_s1_t hz2_p hz2_notS1 hz2_h hz2_sq_nh hS₁_p,
                    dB_insert_s1_t hz1_p hz1_notS0 hz1_h hz1_sq_nh hS₀_p, hdB0_val] at h
                  convert h using 2; ring
                have hbd : 4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6) < 36 * n ^ 2 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := z₁ ^ 2 * z₂ ^ 2) ?_
                  calc (z₁ ^ 2 * z₂ ^ 2) * (4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 6))
                      = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 * z₁ * z₂)) ^ 2 * (2 * u) * (2 * u) := by ring
                    _ < (2 * n) ^ 2 * (3 * z₁ ^ 2) * (3 * z₂ ^ 2) :=
                        Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                          (Nat.pow_lt_pow_left hbase2 (by decide)) (le_of_lt hu_z1) (by positivity))
                          (le_of_lt hu_z2) (by positivity)
                    _ = (z₁ ^ 2 * z₂ ^ 2) * (36 * n ^ 2) := by ring
                have hh : 4 * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2) < 9 * P.p ^ 2 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := z₁ ^ 2 * z₂ ^ 2) ?_
                  calc (z₁ ^ 2 * z₂ ^ 2) * (4 * (r₂ ^ 2 * r₁ ^ 2 * u ^ 2))
                      = (r₂ * z₁ * z₂ * r₁) ^ 2 * (2 * u) * (2 * u) := by ring
                    _ < P.p ^ 2 * (3 * z₁ ^ 2) * (3 * z₂ ^ 2) :=
                        Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le'
                          (Nat.pow_lt_pow_left hr2z12r1 (by decide)) (le_of_lt hu_z1) (by positivity))
                          (le_of_lt hu_z2) (by positivity)
                    _ = (z₁ ^ 2 * z₂ ^ 2) * (9 * P.p ^ 2) := by ring
                exact l1_tw2_r1_v1_h_u2_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
                  (by decide) (by norm_num) (by decide) (by norm_num) h2p_q2 hU2 hU3 hr2_u hbd hh
              · exact hWS hz2_p hz1_p hz2_m hz2_1 hz2_notS0 hz2_h hz1_m hz1_1 hz1_notS0 hz1_sq_nh
                  hz12.symm hu_z2 hu_z1
            · exact hWS hz1_p hz2_p hz1_m hz1_1 hz1_notS0 hz1_h hz2_m hz2_1 hz2_notS0 hz2_sq_nh
                hz12 hu_z1 hu_z2
          · exact l1_tw2_r1_v1_e_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
              h2p_q2 hU2 hU3 hr2_u hbase0 (e_ge_two_K_bound_t hodd P hz2_m (by omega) huz2)
        · exact l1_tw2_r1_v1_e_u_t hodd hperf P hα1 hq_pos hr1_pos hr2_pos hu_pos
            h2p_q2 hU2 hU3 hr2_u hbase0 (e_ge_two_K_bound_t hodd P hz1_m (by omega) huz1)

/-- **[Tight `C2-C`, `|L| = 1`, Sub-`55/92` Radical Bound]**:
For an odd perfect number `n = P.p * P.m ^ 2` (`P.α = 1`, `224 ≤ P.p`) in Case `C2-C` with
`r₁ ∣ r₂ ^ 2 + r₂ + 1`, `r₂ ∥ h`, `¬ (r₁ ∣ h)`, `r₂ ∣ u ^ 2 + u + 1`, and either Exit 4 (`u = r₁`)
or Exit 5 (`u ∈ w₁`), we have `(radical n) ^ 82 < n ^ 49`. -/
theorem odd_perfect_case_C2_C_tight_L1_sub_49_82
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1)
    (hu_exit : u = r₁ ∨
      (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ ¬ (u ∣ P.s * P.v ^ 2))) :
    (radical n) ^ 82 < n ^ 49 := by
  rcases hu_exit with rfl | ⟨hu_mem, hfu1, hu_neq, hu_ner1, hu_ner2, hu_nh⟩
  · exact l1_exit4_sub_55_92_t hodd hperf P hα1 hp224 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₂_sq_ndvd
      hr₁_ndvd_h hr₂_dvd_u
  · have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
    have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
    have hu : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
    have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
    have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
    have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
    have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
    obtain ⟨⟨hr1_17, hq_73, hr2_19⟩, ⟨k, hk3, h3k, hk_odd, hk_eq⟩, h29p, hp_r2sq, hq_lt_2r2⟩ :=
      c2_base_facts_t hodd P hα1 hp224 hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hlt hd1 hd2
    have h2p_q2 : 2 * P.p ≤ q ^ 2 := by omega
    have hq_r1 : 2 * q < 3 * r₁ ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd hd1
    have hr2_u : 2 * r₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd hr₂_dvd_u
    have hu5 : 5 ≤ u := by
      have hu_o := Nat.odd_iff.mp hu_odd; have hu_2 := hu.two_le
      by_contra hlt5; have hu3 : u = 3 := by omega
      rw [hu3] at hr₂_dvd_u; have := Nat.le_of_dvd (by decide) hr₂_dvd_u; omega
    have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := q_ndvd_h_t hodd P hα1 hq_mem he1 hp_dvd_σq
    have hr₂_p1 : r₂ ∣ P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_dvd_h 2
    -- Set up `S₀ = {q, r₁, r₂, u}` and its `master_unitary_v1_escape_bound`
    set S₀ : Finset ℕ := {q, r₁, r₂, u}
    have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
      · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_ndvd_h (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
      · exact ⟨hr₂_mem, hf₂1, hr₂_sq_ndvd⟩
      · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
        q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2 :=
      dB_S0_l1_t hq hr₁ hr₂ hu hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
        hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd hu_nh
    have hesc0 : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 ∨
        P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 := by
      obtain ⟨_, hdB0_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound0, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
      have hraw := (hbound0 x z hzA hxz).1
      rw [hdB0_eq, hdB0_val] at hraw
      have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with hx | hx | hx | hx | hx
      · exfalso; rw [hx] at hxz
        have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
        exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hp_dvd hzA hxz
      · exfalso; rw [hx] at hxz
        have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
          (by simp [S₀]) (by simp [S₀]) hlt.ne hd1 hd2
        exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
      · left; rw [hx] at hraw
        refine lt_of_le_of_lt ?_ hraw
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * u ^ 4
            = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * r₁ := by ring
          _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * r₁ :=
              Nat.mul_le_mul_right r₁ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
      · exfalso; rw [hx] at hxz
        have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_u
        exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_h hsat hzA hxz
      · right; rw [hx] at hraw
        refine lt_of_le_of_lt ?_ hraw
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5
            = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * u := by ring
          _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * u :=
              Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
    -- Split on combined `Tw1 / Tw2 / Tw3`
    obtain ⟨a₁, ha1⟩ := hd1
    have ha1' : r₁ ^ 2 + r₁ + 1 = a₁ * q := by rw [mul_comm]; exact ha1
    rcases twin_root_disjunction_combined_t hq hq_odd hr₁_odd hr₂_odd (by omega) (by omega)
        hlt hk3 hk_eq ha1' hd2 hr₂_p1 with ⟨hTw1A, hTw1B⟩ | hTw2 | hTw3
    · exact l1_exit5_tw1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos hu.pos
        h2p_q2 hq_r1 hr2_u hTw1A hTw1B hesc0
    · -- `Tw2`: apply `c2_super_rigidity_clean_t` and unify `SR1 ∨ SR2`!
      have hSR_split : (q ^ 3 ≤ 33 * r₁ ^ 4 ∨ q ^ 3 * r₁ ^ 2 ≤ 48 * r₂ ^ 4) ∨
          q ^ 2 * r₁ ≤ 4 * r₂ ^ 2 := by
        rcases c2_super_rigidity_clean_t hq hr₁ hr₁_neq hr1_17 hlt ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 with
          hSR1 | ⟨hSR2, _⟩ | hQR2
        · exact Or.inl (Or.inl hSR1)
        · exact Or.inl (Or.inr hSR2)
        · exact Or.inr hQR2
      rcases hSR_split with hSR12 | hQR2
      · obtain ⟨_, hU2, hU3⟩ := tw2_sr12_unified_bounds_t P.hp_prime.pos hq.pos hr₁.pos hr₂.pos
          h29p hp_r2sq hTw2 hSR12
        -- Unconditional `¬ (u ^ 2 ∣ σ(V₁^2))`
        have hu_nv1sq : ¬ (u ^ 2 ∣ σ 1 ((∏ w ∈ P.m.primeFactors.filter
            (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2)) := by
          intro hsq
          set V₁ := P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2)
          have hsf : Squarefree (∏ w ∈ V₁, w) :=
            squarefree_prod_primes_t fun w hw ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
          have h3u2 : 3 * u ^ 2 ≤ σ 1 ((∏ w ∈ V₁, w) ^ 2) :=
            three_mul_prime_sq_le_sigma_sq_of_dvd hsf hu hsq
          have hlt_v1 : r₂ * σ 1 ((∏ w ∈ V₁, w) ^ 2) < P.p := by
            refine v1_sigma_lt_p_t hodd hperf P hα1 hr₂.pos hr₂_dvd_h ?_
            intro w hw hwd
            have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
            have hw2 := (Finset.mem_filter.mp hw).2.2
            rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp hwd] at hw2; exact hr₂_sq_ndvd hw2
          have h1 : 2 * r₂ ^ 2 < r₂ * (3 * u ^ 2) := by
            have := Nat.mul_lt_mul_of_pos_left hr2_u hr₂.pos; linarith
          have h2 : r₂ * (3 * u ^ 2) ≤ r₂ * σ 1 ((∏ w ∈ V₁, w) ^ 2) := Nat.mul_le_mul_left r₂ h3u2
          omega
        by_cases hu_k : u ∣ q ^ 2 + q + 1
        · exact l1_exit5_tw2_special_S0_t hodd hperf P hα1 hq hr₁ hr₂ hu hr₁_mem hu_mem
            hr₁_odd hr₂_odd hu_odd hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hlt hr1_17 hu5
            h2p_q2 hq_lt_2r2 hU2 hU3 hTw2 ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u k h3k hk_eq hq_odd
            hesc0 (Or.inr (Or.inl hu_k))
        · by_cases hu_r2 : u ∣ r₂ ^ 2 + r₂ + 1
          · exact l1_exit5_tw2_special_S0_t hodd hperf P hα1 hq hr₁ hr₂ hu hr₁_mem hu_mem
              hr₁_odd hr₂_odd hu_odd hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hlt hr1_17 hu5
              h2p_q2 hq_lt_2r2 hU2 hU3 hTw2 ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u k h3k hk_eq hq_odd
              hesc0 (Or.inr (Or.inr (Or.inr (Or.inr hu_r2))))
          · have he_u_of_r1sat : ∀ (hsat_r1 : r₁ ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) *
                ∏ w ∈ P.m.primeFactors.filter (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2)),
                P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 := by
              intro hsat_r1
              obtain ⟨_, hdB0_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound0, _⟩ :=
                master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
              have hxu : x = u := by
                simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
                rcases hx_mem with hx | hx | hx | hx | hx
                · exfalso; rw [hx] at hxz
                  have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
                  exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hp_dvd hzA hxz
                · exfalso; rw [hx] at hxz
                  have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
                    (by simp [S₀]) (by simp [S₀]) hlt.ne ⟨a₁, ha1⟩ hd2
                  exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
                · exfalso; rw [hx] at hxz
                  exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_ndvd_h hsat_r1 hzA hxz
                · exfalso; rw [hx] at hxz
                  have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_u
                  exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_h hsat hzA hxz
                · exact hx
              have hraw := (hbound0 x z hzA hxz).1
              rw [hxu, hdB0_eq, hdB0_val] at hraw
              have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
              refine lt_of_le_of_lt ?_ hraw
              calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * u ^ 5
                  = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * u := by ring
                _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * u ^ 2)) ^ 2 * u :=
                    Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
            obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
            rcases prime_second_factor_dest_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_ndvd_h
                (by simp [S₀] : r₂ ∈ S₀) with hr1_sq | ⟨y, hyS, hy_ner2, hr1_y⟩ | hr1_V1 | ⟨zr, hzrA, hr1_zr⟩
            · exact l1_exit5_tw2_special_S0_t hodd hperf P hα1 hq hr₁ hr₂ hu hr₁_mem hu_mem
                hr₁_odd hr₂_odd hu_odd hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hlt hr1_17 hu5
                h2p_q2 hq_lt_2r2 hU2 hU3 hTw2 ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u k h3k hk_eq hq_odd
                hesc0 (Or.inr (Or.inr (Or.inl ⟨hr1_sq, he_u_of_r1sat
                  (sq_dvd_sigma_B_of_sq_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr1_sq)⟩)))
            · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hyS
              rcases hyS with hy | hy | hy | hy
              · rw [hy] at hr1_y
                exact l1_exit5_tw2_special_S0_t hodd hperf P hα1 hq hr₁ hr₂ hu hr₁_mem hu_mem
                  hr₁_odd hr₂_odd hu_odd hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hlt hr1_17 hu5
                  h2p_q2 hq_lt_2r2 hU2 hU3 hTw2 ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u k h3k hk_eq hq_odd
                  hesc0 (Or.inl hr1_y)
              · exfalso; rw [hy] at hr1_y
                exact hr₁.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_refl r₁) (r₁ + 1))).mp
                  (by rw [show r₁ * (r₁ + 1) + 1 = r₁ ^ 2 + r₁ + 1 by ring]; exact hr1_y))
              · exact (hy_ner2 hy).elim
              · rw [hy] at hr1_y
                exact l1_exit5_tw2_special_S0_t hodd hperf P hα1 hq hr₁ hr₂ hu hr₁_mem hu_mem
                  hr₁_odd hr₂_odd hu_odd hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hlt hr1_17 hu5
                  h2p_q2 hq_lt_2r2 hU2 hU3 hTw2 ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u k h3k hk_eq hq_odd
                  hesc0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr1_y, he_u_of_r1sat
                    (sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
                      (by simp [S₀]) (by simp [S₀]) hu_ner2.symm hr₁_dvd_r2 hr1_y)⟩))))
            · exact l1_exit5_tw2_r1_V1_t hodd hperf P hα1 hq hr₁ hr₂ hu hq_mem he1 hp_dvd_σq
                hr₁_mem hf₁1 hr₂_mem hf₂1 hu_mem hfu1 hr₁_odd hr₂_odd hu_odd hq_73 hlt
                hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd hu_nh
                hk3 hk_odd hk_eq ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u hu_k hu_r2 hr1_V1 hu_nv1sq
                h2p_q2 hU2 hU3
            · obtain ⟨hzr_m, hzr_notS0, hzr_notV1⟩ := hA0_mem zr hzrA
              have hzr_p : zr.Prime := Nat.prime_of_mem_primeFactors hzr_m
              have hzr_ge1 : 1 ≤ P.m.factorization zr :=
                (hzr_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzr_m)
              by_cases hzr1 : P.m.factorization zr = 1
              · by_cases hzr_h : zr ∣ P.s * P.v ^ 2
                · have hr1_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1 := by
                    rwa [hzr1, mul_one, sigma_one_prime_sq_t hzr_p] at hr1_zr
                  exact l1_exit5_tw2_zr_S1_t hodd hperf P hα1 hq hr₁ hr₂ hu hzr_p
                    hq_mem he1 hp_dvd_σq hr₁_mem hf₁1 hr₂_mem hf₂1 hu_mem hfu1 hzr_m hzr1
                    hr₁_odd hr₂_odd hu_odd (odd_of_mem_m_primeFactors_oc hodd P hzr_m)
                    hq_73 hlt hr₁_neq hr₂_neq hu_neq hu_ner1 hu_ner2 hzr_notS0
                    hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd hu_nh hzr_h (hzr_notV1 hzr1)
                    hk3 hk_odd hk_eq ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u hr1_dvd_zr
                    hu_k hu_r2 hu_nv1sq h2p_q2 hU2 hU3
                · exact l1_exit5_tw2_zr_W1_or_e2_t hodd hperf P hα1 hq hr₁ hr₂ hu
                    hq_mem he1 hp_dvd_σq hr₁_mem hf₁1 hr₂_mem hf₂1 hu_mem hfu1
                    hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
                    hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd hu_nh
                    ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u hu_odd h2p_q2 hU2 hU3
                    hzr_m hzr_notS0 hr1_zr (Or.inr ⟨hzr1, hzr_h⟩)
              · exact l1_exit5_tw2_zr_W1_or_e2_t hodd hperf P hα1 hq hr₁ hr₂ hu
                  hq_mem he1 hp_dvd_σq hr₁_mem hf₁1 hr₂_mem hf₂1 hu_mem hfu1
                  hr₁_neq hr₂_neq hlt hu_neq hu_ner1 hu_ner2
                  hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd hu_nh
                  ⟨a₁, ha1⟩ hd2 hr₁_dvd_r2 hr₂_dvd_u hu_odd h2p_q2 hU2 hU3
                  hzr_m hzr_notS0 hr1_zr (Or.inl (by omega))
      · exact l1_exit5_tw2_qr2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos hu.pos
          h2p_q2 hr2_u hTw2 hQR2 hesc0
    · exact l1_exit5_tw3_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos hu.pos
        h2p_q2 hq_r1 hr2_u hTw3 hesc0

/-- **[Tight `C2-C`, `|L| = 1`, Sub-`55/92` Radical Bound]**:
Legacy `55/92` corollary of `odd_perfect_case_C2_C_tight_L1_sub_49_82`. -/
theorem odd_perfect_case_C2_C_tight_L1_sub_55_92
    {n q r₁ r₂ u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_u : r₂ ∣ u ^ 2 + u + 1)
    (hu_exit : u = r₁ ∨
      (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ ¬ (u ∣ P.s * P.v ^ 2))) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_t hperf (odd_perfect_case_C2_C_tight_L1_sub_49_82 hodd hperf P hα1 hp224
    hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
    hr₂_dvd_h hr₂_sq_ndvd hr₁_ndvd_h hr₁_dvd_r2 hr₂_dvd_u hu_exit)

/-! ## Section 3: Helper Inequalities & `L2` Exit 4 (`u = r₁`, `t ∣ r₁^2 + r₁ + 1`) -/

private theorem pow_le_pow15₀_t {a k m : ℕ} (h : a ≤ 15 ^ k) : a ^ m ≤ 15 ^ (k * m) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) h m

private theorem pow3_le_pow15_half_t (e : ℕ) : 3 ^ e ≤ 15 ^ ((e + 1) / 2) := by
  have h1 : 3 ^ e ≤ 3 ^ (2 * ((e + 1) / 2)) := pow_le_pow_right₀ (by decide) (by omega)
  exact le_trans h1 (by rw [pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) (by decide : 3 ^ 2 ≤ 15) _)

private theorem pow2_le_pow15_third_t (e : ℕ) : 2 ^ e ≤ 15 ^ ((e + 2) / 3) := by
  have h1 : 2 ^ e ≤ 2 ^ (3 * ((e + 2) / 3)) := pow_le_pow_right₀ (by decide) (by omega)
  exact le_trans h1 (by rw [pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) (by decide : 2 ^ 3 ≤ 15) _)

private theorem pow15_le_pow2_quarter_t (e : ℕ) : 15 ^ (e / 4) ≤ 2 ^ e := by
  have h1 : 15 ^ (e / 4) ≤ 2 ^ (4 * (e / 4)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) (by decide : 15 ≤ 2 ^ 4) _
  exact le_trans h1 (pow_le_pow_right₀ (by decide) (by omega))

private theorem pow3_7_le_pow15_t (k : ℕ) : 3 ^ (7 * k) ≤ 15 ^ (3 * k) := by
  rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) (by decide : 3 ^ 7 ≤ 15 ^ 3) k

private theorem mul_lt_mul_pow_le_t {a b c d : ℕ} (k : ℕ) (h1 : a < b) (h2 : c ≤ d) (hd : 0 < d) :
    a * c ^ k < b * d ^ k :=
  lt_of_le_of_lt (Nat.mul_le_mul_left a (pow_le_pow_left₀ (Nat.zero_le _) h2 k))
    (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hd k))

private theorem h_prod_bound_t {n s : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp224 : 224 ≤ P.p) (hs_dvd : s ∣ P.s * P.v ^ 2) :
    448 * s ≤ 225 * P.p := by
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hs_le : s ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hs_dvd
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs_oc P hα1).2.1
  omega

private theorem dB_singleton_s1_t {n x : ℕ} {P : OddPerfectParams n}
    (hx : x.Prime) (hx_h : x ∣ P.s * P.v ^ 2) (hx_sq_nh : ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    (∏ y ∈ ({x} : Finset ℕ), y) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ y ∈ ({x} : Finset ℕ), y) ^ 2) = x := by
  rw [Finset.prod_singleton]
  have hgcd : Nat.gcd (P.s * P.v ^ 2) (x ^ 2) = x := by
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hx_h (dvd_pow_self x (by decide : 2 ≠ 0)))
    rcases (Nat.dvd_prime_pow hx).mp (Nat.gcd_dvd_right (P.s * P.v ^ 2) (x ^ 2)) with ⟨i, hi, heq⟩
    have hdiv := Nat.gcd_dvd_left (P.s * P.v ^ 2) (x ^ 2)
    rw [heq] at hdiv ⊢
    interval_cases i
    · exact one_dvd x
    · simp
    · exact (hx_sq_nh hdiv).elim
  rw [hgcd, sq, Nat.mul_div_cancel _ hx.pos]

/-- Exact `d_B` formula for `S₀ = {q, r₁, r₂, t}` in `L2 Exit 4`. -/
private theorem dB_S0_l2_e4_t {n q r₁ r₂ t : ℕ} (P : OddPerfectParams n)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2)) :
    (∏ w ∈ ({q, r₁, r₂, t} : Finset ℕ), w) ^ 2 /
        Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ ({q, r₁, r₂, t} : Finset ℕ), w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t := by
  have h1 : r₂ ∉ ({t} : Finset ℕ) := by simp [ht_ner2.symm]
  have h2 : r₁ ∉ ({r₂, t} : Finset ℕ) := by simp [ne_of_lt hlt, ht_ner1.symm]
  have h3 : q ∉ ({r₁, r₂, t} : Finset ℕ) := by simp [hr₁_neq.symm, hr₂_neq.symm, ht_neq.symm]
  rw [dB_insert_w1_t hq h3 hq_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption),
    dB_insert_w1_t hr₁ h2 hr₁_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption),
    dB_insert_s1_t hr₂ h1 hr₂_h hr₂_sq_nh (by intro w hw; simp at hw; rwa [hw]),
    dB_singleton_s1_t ht ht_h ht_sq_nh]
  ring

private theorem l2_e4_c1_t {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t) < 2 * n)
    (hKr1 : 2 * r₁ < 3 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : 2 ^ 315 * P.p ^ 289 < (2 ^ 112 * 3 ^ 182 * 286 ^ 22) * n ^ 56 * (P.m / radical P.m) ^ 336 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 84 (mul_lt_mul_pow_le_t 22 (mul_lt_mul_pow_le_t 98
        (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 133
          (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 56 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hKr1) (lt_trans (Nat.mul_pos (by decide) hr1_pos) hKr1)
    have hl : ∀ c2 : ℕ, (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154) * (c2 ^ 315 * P.p ^ 289) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t)) ^ 56 * (c2 * P.p) ^ 133 * q ^ 56 *
          (c2 * (q * t)) ^ 98 * (P.p ^ 2) ^ 22 * (c2 * r₁) ^ 84 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 56 * (q ^ 2) ^ 133 * (c2 * r₂) ^ 56 * (c3 * r₁ ^ 2) ^ 98 *
          (c286 * t ^ 7) ^ 22 * (c3 * kK ^ 4) ^ 84 =
        (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154) *
          ((c2 ^ 112 * c3 ^ 182 * c286 ^ 22) * n ^ 56 * kK ^ 336) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 3 ^ 182 * 286 ^ 22 ≤ 15 ^ ((182 + 1) / 2 + 3 * 22) := by
    rw [pow_add]; exact Nat.mul_le_mul (pow3_le_pow15_half_t 182) (pow_le_pow15₀_t (by decide))
  rw [mul_assoc]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide))
    (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2a_t
    {n q r₁ r₂ t z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2) < 2 * n)
    (hKz : 2 * z < 3 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 553) * P.p ^ 451 < (2 ^ 176 * 3 ^ 346 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 288 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248) ?_
    have hstep := (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hKz) (lt_trans (Nat.mul_pos (by decide) hz_pos) hKz))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248) * ((c2 ^ 553) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 72 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * kK ^ 4) ^ 72 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248) * ((c2 ^ 176 * c3 ^ 346 * c286 ^ 34) * n ^ 88 * kK ^ 288) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 346 * 286 ^ 34 = (2 ^ 176) * (3 ^ 346 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 346 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 346 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 346 * 286 ^ 34 ≤ 15 ^ ((346 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 346) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2b_t {n q r₁ r₂ t z zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t)
    (hz_pos : 0 < z) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) (hz_zp : 2 * z < 3 * zp ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : 2 ^ 371 * P.p ^ 289 <
      (2 ^ 112 * 3 ^ 238 * 286 ^ 22) * n ^ 56 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 112) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 84 (mul_lt_mul_pow_le_t 22 (mul_lt_mul_pow_le_t 98
        (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 133
          (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 56 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
        (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))
    have hl : ∀ c2 : ℕ, (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 112) * (c2 ^ 371 * P.p ^ 289) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp ^ 2)) ^ 56 * (c2 * P.p) ^ 133 *
          q ^ 56 * (c2 * (q * t)) ^ 98 * (P.p ^ 2) ^ 22 * (c2 * r₁) ^ 84 * (c2 * z) ^ 56 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 : ℕ, (c2 * n) ^ 56 * (q ^ 2) ^ 133 * (c2 * r₂) ^ 56 * (c3 * r₁ ^ 2) ^ 98 *
          (c286 * t ^ 7) ^ 22 * (c3 * z ^ 2) ^ 84 * (c3 * zp ^ 2) ^ 56 =
        (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 112) *
          ((c2 ^ 112 * c3 ^ 238 * c286 ^ 22) * n ^ 56) := by
      intro c2 c3 c286; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 3 ^ 238 * 286 ^ 22 ≤ 15 ^ ((238 + 1) / 2 + 3 * 22) := by
    rw [pow_add]; exact Nat.mul_le_mul (pow3_le_pow15_half_t 238) (pow_le_pow15₀_t (by decide))
  rw [mul_assoc]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide))
    (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2c1_t {n q r₁ r₂ t z zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t)
    (hz_pos : 0 < z) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) (hz_zp : 2 * z < 3 * zp ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : 2 ^ 343 * P.p ^ 289 < (6 ^ 28 * 2 ^ 56 * 3 ^ 210 * 286 ^ 22) * n ^ 56 * (P.m / radical P.m) ^ 112 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 56) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 28 (mul_lt_mul_pow_le_t 84 (mul_lt_mul_pow_le_t 22 (mul_lt_mul_pow_le_t 98
        (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 133
          (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 28 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
        (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))
    have hl : ∀ c2 : ℕ, (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 56) * (c2 ^ 343 * P.p ^ 289) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2) ^ 28 * (c2 * P.p) ^ 133 *
          q ^ 56 * (c2 * (q * t)) ^ 98 * (P.p ^ 2) ^ 22 * (c2 * r₁) ^ 84 * (c2 * z) ^ 28 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 28 * (q ^ 2) ^ 133 * (c2 * r₂) ^ 56 * (c3 * r₁ ^ 2) ^ 98 *
          (c286 * t ^ 7) ^ 22 * (c3 * z ^ 2) ^ 84 * (c3 * zp ^ 2) ^ 28 =
        (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168 * zp ^ 56) *
          ((c6 ^ 28 * c2 ^ 56 * c3 ^ 210 * c286 ^ 22) * n ^ 56 * kK ^ 112) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 6 ^ 28 * 3 ^ 210 * 286 ^ 22 ≤ 15 ^ (1 * 28 + (210 + 1) / 2 + 3 * 22) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow15₀_t (by decide))
      (pow3_le_pow15_half_t 210)) (pow_le_pow15₀_t (by decide))
  have hre : 6 ^ 28 * 2 ^ 56 * 3 ^ 210 * 286 ^ 22 = 2 ^ 56 * (6 ^ 28 * 3 ^ 210 * 286 ^ 22) :=
    (fun a b c d : ℕ ↦ by ring : ∀ a b c d : ℕ, a * b * c * d = b * (a * c * d)) _ _ _ _
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide))
    (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2c2_e2_t
    {n q r₁ r₂ t z zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hKzp : 2 * zp < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 609) * P.p ^ 451 < (2 ^ 176 * 3 ^ 402 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 224 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144) ?_
    have hstep := (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hKzp) (lt_trans (Nat.mul_pos (by decide) hzp_pos) hKzp))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144) * ((c2 ^ 609) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 72 * (c2 * zp) ^ 56 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 72 * (c3 * kK ^ 4) ^ 56 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144) * ((c2 ^ 176 * c3 ^ 402 * c286 ^ 34) * n ^ 88 * kK ^ 224) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 402 * 286 ^ 34 = (2 ^ 176) * (3 ^ 402 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 402 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 402 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 402 * 286 ^ 34 ≤ 15 ^ ((402 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 402) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2c2_w1_t
    {n q r₁ r₂ t z zp z2 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hz2_pos : 0 < z2)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_z2 : 2 * zp < 3 * z2 ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2 ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 609) * P.p ^ 451 < (2 ^ 176 * 3 ^ 402 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) ?_
    have hstep := (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_z2) (Nat.mul_pos (by decide) (pow_pos hz2_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((c2 ^ 609) * P.p ^ 451) * (z2 ^ 64) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2 ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 72 * (c2 * zp) ^ 56 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 72 * (c3 * z2 ^ 2) ^ 56 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((c2 ^ 176 * c3 ^ 402 * c286 ^ 34) * n ^ 88) := by
      intro c2 c3 c286; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((2 ^ 609) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((2 ^ 609) * P.p ^ 451) * (z2 ^ 64) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_pos 64)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 402 * 286 ^ 34 = (2 ^ 176) * (3 ^ 402 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 402 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 402 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 402 * 286 ^ 34 ≤ 15 ^ ((402 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 402) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c2c2_s1_z2_t
    {n q r₁ r₂ t z zp z2 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hz2_pos : 0 < z2)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_z2 : 2 * zp < 3 * z2 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 4 * zp ^ 2 * z2 ^ 3 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 609) * P.p ^ 451 < (2 ^ 88 * 3 ^ 402 * 6 ^ 44 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 176 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) ?_
    have hstep := (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 44 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_z2) (Nat.mul_pos (by decide) (pow_pos hz2_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((c2 ^ 609) * P.p ^ 451) * (z2 ^ 20) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 4 * zp ^ 2 * z2 ^ 3) ^ 44 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 72 * (c2 * zp) ^ 56 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 44 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 72 * (c3 * z2 ^ 2) ^ 56 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((c2 ^ 88 * c3 ^ 402 * c6 ^ 44 * c286 ^ 34) * n ^ 88 * kK ^ 176) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((2 ^ 609) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 144 * z2 ^ 112) * ((2 ^ 609) * P.p ^ 451) * (z2 ^ 20) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_pos 20)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 402 * 6 ^ 44 * 286 ^ 34 = (2 ^ 88) * (3 ^ 402 * 6 ^ 44 * 286 ^ 34) := by
    have h : ∀ c2 c3 c6 c286 : ℕ, c2 ^ 88 * c3 ^ 402 * c6 ^ 44 * c286 ^ 34 = (c2 ^ 88) * (c3 ^ 402 * c6 ^ 44 * c286 ^ 34) := by
      intro c2 c3 c6 c286; ring
    exact h 2 3 6 286
  have hrest : 3 ^ 402 * 6 ^ 44 * 286 ^ 34 ≤ 15 ^ ((402 + 1) / 2 + 1 * 44 + 3 * 34) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 402) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 44 ≤ 15 ^ (1 * 44))) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3a_t {n q r₁ r₂ t z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z) < 2 * n)
    (hKz : 2 * z < 3 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : 2 ^ 427 * P.p ^ 289 < (2 ^ 112 * 3 ^ 294 * 286 ^ 22) * n ^ 56 * (P.m / radical P.m) ^ 448 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 84 (mul_lt_mul_pow_le_t 22 (mul_lt_mul_pow_le_t 98
        (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 133
          (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 56 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
        (le_of_lt hKz) (lt_trans (Nat.mul_pos (by decide) hz_pos) hKz)
    have hl : ∀ c2 : ℕ, (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168) * (c2 ^ 427 * P.p ^ 289) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z)) ^ 56 * (c2 * P.p) ^ 133 * q ^ 56 *
          (c2 * (q * t)) ^ 98 * (P.p ^ 2) ^ 22 * (c2 * r₁) ^ 84 * (c2 * z) ^ 112 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 56 * (q ^ 2) ^ 133 * (c2 * r₂) ^ 56 * (c3 * r₁ ^ 2) ^ 98 *
          (c286 * t ^ 7) ^ 22 * (c3 * z ^ 2) ^ 84 * (c3 * kK ^ 4) ^ 112 =
        (q ^ 266 * r₁ ^ 196 * r₂ ^ 56 * t ^ 154 * z ^ 168) *
          ((c2 ^ 112 * c3 ^ 294 * c286 ^ 22) * n ^ 56 * kK ^ 448) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h3eq : 294 = 7 * 42 := by decide
  have h1 : 3 ^ 294 * 286 ^ 22 ≤ 15 ^ (3 * 42 + 3 * 22) := by
    rw [h3eq, pow_add]
    exact Nat.mul_le_mul (pow3_7_le_pow15_t 42) (pow_le_pow15₀_t (by decide))
  have h2 : 15 ^ (3 * 42 + 3 * 22) ≤ 2 ^ 315 * 15 ^ (2 * 289 - 448) := by
    refine le_trans (pow_le_pow_right₀ (by decide)
      (by decide : 3 * 42 + 3 * 22 ≤ 315 / 4 + (2 * 289 - 448))) ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (pow15_le_pow2_quarter_t 315)
  have h2eq : 112 + 315 = 427 := by decide
  rw [mul_assoc, ← h2eq, pow_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans h1 h2)

private theorem l2_e4_c3b_t {n q r₁ r₂ t z zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t)
    (hz_pos : 0 < z) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) (hz_zp : 2 * z < 3 * zp ^ 2)
    (hh : 448 * (r₂ * t * z * zp) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 225 * 448 ^ 64) * P.p ^ 83 <
      (2 ^ 96 * 3 ^ 146 * 286 ^ 18 * 225 ^ 64) * n ^ 16 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left
      (a := P.p ^ 64 * q ^ 158 * r₁ ^ 92 * r₂ ^ 80 * t ^ 126 * z ^ 120 * zp ^ 80) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 64 (mul_lt_mul_pow_le_t 40 (mul_lt_mul_pow_le_t 60 (mul_lt_mul_pow_le_t 18
        (mul_lt_mul_pow_le_t 46 (mul_lt_mul_pow_le_t 80 (mul_lt_mul_pow_le_t 79
          (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 16 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
        (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2)))
        hh (Nat.mul_pos (by decide) hp_pos)
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 64 * q ^ 158 * r₁ ^ 92 * r₂ ^ 80 * t ^ 126 * z ^ 120 * zp ^ 80) *
          ((c2 ^ 225 * c448 ^ 64) * P.p ^ 83) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp)) ^ 16 * (c2 * P.p) ^ 79 * q ^ 80 *
          (c2 * (q * t)) ^ 46 * (P.p ^ 2) ^ 18 * (c2 * r₁) ^ 60 * (c2 * z) ^ 40 *
          (c448 * (r₂ * t * z * zp)) ^ 64 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c286 : ℕ, (c2 * n) ^ 16 * (q ^ 2) ^ 79 * (c2 * r₂) ^ 80 * (c3 * r₁ ^ 2) ^ 46 *
          (c286 * t ^ 7) ^ 18 * (c3 * z ^ 2) ^ 60 * (c3 * zp ^ 2) ^ 40 * (c225 * P.p) ^ 64 =
        (P.p ^ 64 * q ^ 158 * r₁ ^ 92 * r₂ ^ 80 * t ^ 126 * z ^ 120 * zp ^ 80) *
          ((c2 ^ 96 * c3 ^ 146 * c286 ^ 18 * c225 ^ 64) * n ^ 16) := by
      intro c2 c3 c225 c286; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 3 ^ 146 * 286 ^ 18 ≤ 15 ^ ((146 + 1) / 2 + 3 * 18) := by
    rw [pow_add]; exact Nat.mul_le_mul (pow3_le_pow15_half_t 146) (pow_le_pow15₀_t (by decide))
  have h2 : 2 ^ 96 * 225 ^ 64 ≤ 2 ^ 225 * 448 ^ 64 :=
    Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide))
      (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 64)
  have hre : 2 ^ 96 * 3 ^ 146 * 286 ^ 18 * 225 ^ 64 = (2 ^ 96 * 225 ^ 64) * (3 ^ 146 * 286 ^ 18) :=
    (fun a b c d : ℕ ↦ by ring : ∀ a b c d : ℕ, a * b * c * d = (a * d) * (b * c)) _ _ _ _
  rw [hre]
  exact Nat.mul_le_mul h2 (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c1_t
    {n q r₁ r₂ t z zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2) < 2 * n)
    (hKzp : 2 * zp < 3 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 785) * P.p ^ 451 < (2 ^ 176 * 3 ^ 578 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 576 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320) ?_
    have hstep := (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hKzp) (lt_trans (Nat.mul_pos (by decide) hzp_pos) hKzp))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320) * ((c2 ^ 785) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * kK ^ 4) ^ 144 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320) * ((c2 ^ 176 * c3 ^ 578 * c286 ^ 34) * n ^ 88 * kK ^ 576) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 578 * 286 ^ 34 = (2 ^ 176) * (3 ^ 578 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 578 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 578 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 578 * 286 ^ 34 ≤ 15 ^ ((578 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 578) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  have h2q : 15 ^ ((578 + 1) / 2 + 3 * 34) ≤ 2 ^ 609 * 15 ^ (2 * 451 - 576) := by
    refine le_trans (pow_le_pow_right₀ (by decide) (by decide : (578 + 1) / 2 + 3 * 34 ≤ 609 / 4 + (2 * 451 - 576))) ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (pow15_le_pow2_quarter_t 609)
  have h2eq : 176 + 609 = 785 := by decide
  rw [hre]
  have hre2 : ∀ x z w : ℕ, x * (z * w) = (x * z) * w := fun _ _ _ ↦ by ring
  calc 2 ^ 176 * (3 ^ 578 * 286 ^ 34)
      ≤ 2 ^ 176 * (2 ^ 609 * 15 ^ (2 * 451 - 576)) := Nat.mul_le_mul_left _ (le_trans hrest h2q)
    _ = 2 ^ 785 * 15 ^ (2 * 451 - 576) := by rw [hre2, ← pow_add, h2eq]

private theorem l2_e4_c3c2_t {n q r₁ r₂ t z zp zpp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t)
    (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2) (hh : 448 * (r₂ * t * z * zpp) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 6695 * 448 ^ 1664) * P.p ^ 2137 <
      (2 ^ 2496 * 3 ^ 4654 * 286 ^ 464 * 225 ^ 1664) * n ^ 416 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left
      (a := P.p ^ 1664 * q ^ 4082 * r₁ ^ 2340 * r₂ ^ 2080 * t ^ 3248 * z ^ 3016 * zp ^ 1872 * zpp ^ 2080) ?_
    have hstep :=
      mul_lt_mul_pow_le_t 1664 (mul_lt_mul_pow_le_t 1040 (mul_lt_mul_pow_le_t 936 (mul_lt_mul_pow_le_t 1508
        (mul_lt_mul_pow_le_t 464 (mul_lt_mul_pow_le_t 1170 (mul_lt_mul_pow_le_t 2080 (mul_lt_mul_pow_le_t 2041
          (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 416 ≠ 0))
          h2p_q2 (pow_pos hq_pos 2))
          (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos))
        (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2)))
        (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7)))
        (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
        (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2)))
        (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2)))
        hh (Nat.mul_pos (by decide) hp_pos)
    have hl : ∀ c2 c448 : ℕ,
        (P.p ^ 1664 * q ^ 4082 * r₁ ^ 2340 * r₂ ^ 2080 * t ^ 3248 * z ^ 3016 * zp ^ 1872 * zpp ^ 2080) *
          ((c2 ^ 6695 * c448 ^ 1664) * P.p ^ 2137) * t ^ 2 =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp)) ^ 416 * (c2 * P.p) ^ 2041 *
          q ^ 2080 * (c2 * (q * t)) ^ 1170 * (P.p ^ 2) ^ 464 * (c2 * r₁) ^ 1508 * (c2 * z) ^ 936 *
          (c2 * zp) ^ 1040 * (c448 * (r₂ * t * z * zpp)) ^ 1664 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c286 : ℕ,
        (c2 * n) ^ 416 * (q ^ 2) ^ 2041 * (c2 * r₂) ^ 2080 * (c3 * r₁ ^ 2) ^ 1170 *
          (c286 * t ^ 7) ^ 464 * (c3 * z ^ 2) ^ 1508 * (c3 * zp ^ 2) ^ 936 *
          (c3 * zpp ^ 2) ^ 1040 * (c225 * P.p) ^ 1664 =
        (P.p ^ 1664 * q ^ 4082 * r₁ ^ 2340 * r₂ ^ 2080 * t ^ 3248 * z ^ 3016 * zp ^ 1872 * zpp ^ 2080) *
          ((c2 ^ 2496 * c3 ^ 4654 * c286 ^ 464 * c225 ^ 1664) * n ^ 416) := by
      intro c2 c3 c225 c286; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (P.p ^ 1664 * q ^ 4082 * r₁ ^ 2340 * r₂ ^ 2080 * t ^ 3248 * z ^ 3016 * zp ^ 1872 * zpp ^ 2080) *
          ((2 ^ 6695 * 448 ^ 1664) * P.p ^ 2137) ≤
        (P.p ^ 1664 * q ^ 4082 * r₁ ^ 2340 * r₂ ^ 2080 * t ^ 3248 * z ^ 3016 * zp ^ 1872 * zpp ^ 2080) *
          ((2 ^ 6695 * 448 ^ 1664) * P.p ^ 2137) * t ^ 2 :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos ht_pos 2)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2 448, ← hr 2 3 225 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 3 ^ 4654 * 286 ^ 464 ≤ 15 ^ ((4654 + 1) / 2 + 3 * 464) := by
    rw [pow_add]; exact Nat.mul_le_mul (pow3_le_pow15_half_t 4654) (pow_le_pow15₀_t (by decide))
  have h2 : 2 ^ 2496 * 225 ^ 1664 ≤ 2 ^ 6695 * 448 ^ 1664 :=
    Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide))
      (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 1664)
  have hre : 2 ^ 2496 * 3 ^ 4654 * 286 ^ 464 * 225 ^ 1664 =
      (2 ^ 2496 * 225 ^ 1664) * (3 ^ 4654 * 286 ^ 464) :=
    (fun a b c d : ℕ ↦ by ring : ∀ a b c d : ℕ, a * b * c * d = (a * d) * (b * c)) _ _ _ _
  rw [hre]
  exact Nat.mul_le_mul h2 (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3a_e2_t
    {n q r₁ r₂ t z zp zpp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hKzp : 2 * zp < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 785) * P.p ^ 451 < (2 ^ 176 * 3 ^ 578 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 224 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 176) ?_
    have hstep := (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hKzp) (lt_trans (Nat.mul_pos (by decide) hzp_pos) hKzp))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 176) * ((c2 ^ 785) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 88 * (c2 * zp) ^ 56 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 88 * (c3 * kK ^ 4) ^ 56 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 176) * ((c2 ^ 176 * c3 ^ 578 * c286 ^ 34) * n ^ 88 * kK ^ 224) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 578 * 286 ^ 34 = (2 ^ 176) * (3 ^ 578 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 578 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 578 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 578 * 286 ^ 34 ≤ 15 ^ ((578 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 578) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3a_w1_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzp_z3 : 2 * zp < 3 * z3 ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 785) * P.p ^ 451 < (2 ^ 176 * 3 ^ 578 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 112 * z3 ^ 176) ?_
    have hstep := (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 112 * z3 ^ 176) * ((c2 ^ 785) * P.p ^ 451) * (zpp ^ 64) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 56 * (c2 * zp) ^ 88 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 56 * (c3 * z3 ^ 2) ^ 88 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 112 * z3 ^ 176) * ((c2 ^ 176 * c3 ^ 578 * c286 ^ 34) * n ^ 88) := by
      intro c2 c3 c286; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 112 * z3 ^ 176) * ((2 ^ 785) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 112 * z3 ^ 176) * ((2 ^ 785) * P.p ^ 451) * (zpp ^ 64) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hzpp_pos 64)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 578 * 286 ^ 34 = (2 ^ 176) * (3 ^ 578 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 578 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 578 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 578 * 286 ^ 34 ≤ 15 ^ ((578 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 578) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3a_s1_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzp_z3 : 2 * zp < 3 * z3 ^ 2)
    (hh : 448 * (r₂ * t * z * z3) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 541 * 448 ^ 24) * P.p ^ 287 < (2 ^ 136 * 3 ^ 394 * 225 ^ 24 * 286 ^ 26) * n ^ 56 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 294 * r₁ ^ 204 * r₂ ^ 80 * t ^ 182 * z ^ 184 * zp ^ 208 * zpp ^ 112 * z3 ^ 80) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 40 (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 104 (mul_lt_mul_pow_le_t 92 (mul_lt_mul_pow_le_t 26 (mul_lt_mul_pow_le_t 102 (mul_lt_mul_pow_le_t 80 (mul_lt_mul_pow_le_t 147 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 56 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 24 * q ^ 294 * r₁ ^ 204 * r₂ ^ 80 * t ^ 182 * z ^ 184 * zp ^ 208 * zpp ^ 112 * z3 ^ 80) * ((c2 ^ 541 * c448 ^ 24) * P.p ^ 287) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3)) ^ 56 * (c2 * P.p) ^ 147 * (q) ^ 80 * (c2 * (q * t)) ^ 102 * (P.p ^ 2) ^ 26 * (c2 * r₁) ^ 92 * (c2 * z) ^ 104 * (c2 * zp) ^ 56 * (c2 * zp) ^ 40 * (c448 * (r₂ * t * z * z3)) ^ 24 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c286 : ℕ, (c2 * n) ^ 56 * (q ^ 2) ^ 147 * (c2 * r₂) ^ 80 * (c3 * r₁ ^ 2) ^ 102 * (c286 * t ^ 7) ^ 26 * (c3 * z ^ 2) ^ 92 * (c3 * zp ^ 2) ^ 104 * (c3 * zpp ^ 2) ^ 56 * (c3 * z3 ^ 2) ^ 40 * (c225 * P.p) ^ 24 =
        (P.p ^ 24 * q ^ 294 * r₁ ^ 204 * r₂ ^ 80 * t ^ 182 * z ^ 184 * zp ^ 208 * zpp ^ 112 * z3 ^ 80) * ((c2 ^ 136 * c3 ^ 394 * c225 ^ 24 * c286 ^ 26) * n ^ 56) := by
      intro c2 c3 c225 c286; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 136 * 3 ^ 394 * 225 ^ 24 * 286 ^ 26 = (2 ^ 136 * 225 ^ 24) * (3 ^ 394 * 286 ^ 26) := by
    have h : ∀ c2 c3 c225 c286 : ℕ, c2 ^ 136 * c3 ^ 394 * c225 ^ 24 * c286 ^ 26 = (c2 ^ 136 * c225 ^ 24) * (c3 ^ 394 * c286 ^ 26) := by
      intro c2 c3 c225 c286; ring
    exact h 2 3 225 286
  have hrest : 3 ^ 394 * 286 ^ 26 ≤ 15 ^ ((394 + 1) / 2 + 3 * 26) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 394) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 26 ≤ 15 ^ (3 * 26)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 24)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b1_t
    {n q r₁ r₂ t z zp zpp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hKzpp : 2 * zpp < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 897) * P.p ^ 451 < (2 ^ 176 * 3 ^ 690 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 448 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288) ?_
    have hstep := (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hKzpp) (lt_trans (Nat.mul_pos (by decide) hzpp_pos) hKzpp))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288) * ((c2 ^ 897) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 112 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * kK ^ 4) ^ 112 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288) * ((c2 ^ 176 * c3 ^ 690 * c286 ^ 34) * n ^ 88 * kK ^ 448) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 690 * 286 ^ 34 = (2 ^ 176) * (3 ^ 690 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 690 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 690 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 690 * 286 ^ 34 ≤ 15 ^ ((690 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 690) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b2_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hh : 448 * (r₂ * t * z * z3) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 529 * 448 ^ 136) * P.p ^ 123 < (2 ^ 184 * 3 ^ 386 * 225 ^ 136 * 286 ^ 34) * n ^ 24 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 136 * q ^ 286 * r₁ ^ 156 * r₂ ^ 160 * t ^ 238 * z ^ 216 * zp ^ 112 * zpp ^ 128 * z3 ^ 160) ?_
    have hstep := (mul_lt_mul_pow_le_t 136 (mul_lt_mul_pow_le_t 80 (mul_lt_mul_pow_le_t 64 (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 108 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 78 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 143 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 24 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 136 * q ^ 286 * r₁ ^ 156 * r₂ ^ 160 * t ^ 238 * z ^ 216 * zp ^ 112 * zpp ^ 128 * z3 ^ 160) * ((c2 ^ 529 * c448 ^ 136) * P.p ^ 123) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3)) ^ 24 * (c2 * P.p) ^ 143 * (q) ^ 160 * (c2 * (q * t)) ^ 78 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 108 * (c2 * z) ^ 56 * (c2 * zp) ^ 64 * (c2 * zpp) ^ 80 * (c448 * (r₂ * t * z * z3)) ^ 136 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c286 : ℕ, (c2 * n) ^ 24 * (q ^ 2) ^ 143 * (c2 * r₂) ^ 160 * (c3 * r₁ ^ 2) ^ 78 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 108 * (c3 * zp ^ 2) ^ 56 * (c3 * zpp ^ 2) ^ 64 * (c3 * z3 ^ 2) ^ 80 * (c225 * P.p) ^ 136 =
        (P.p ^ 136 * q ^ 286 * r₁ ^ 156 * r₂ ^ 160 * t ^ 238 * z ^ 216 * zp ^ 112 * zpp ^ 128 * z3 ^ 160) * ((c2 ^ 184 * c3 ^ 386 * c225 ^ 136 * c286 ^ 34) * n ^ 24) := by
      intro c2 c3 c225 c286; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 184 * 3 ^ 386 * 225 ^ 136 * 286 ^ 34 = (2 ^ 184 * 225 ^ 136) * (3 ^ 386 * 286 ^ 34) := by
    have h : ∀ c2 c3 c225 c286 : ℕ, c2 ^ 184 * c3 ^ 386 * c225 ^ 136 * c286 ^ 34 = (c2 ^ 184 * c225 ^ 136) * (c3 ^ 386 * c286 ^ 34) := by
      intro c2 c3 c225 c286; ring
    exact h 2 3 225 286
  have hrest : 3 ^ 386 * 286 ^ 34 ≤ 15 ^ ((386 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 386) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  have h2q : 15 ^ ((386 + 1) / 2 + 3 * 34) ≤ 2 ^ 345 * 15 ^ (2 * 123 - 0) := by
    refine le_trans (pow_le_pow_right₀ (by decide) (by decide : (386 + 1) / 2 + 3 * 34 ≤ 345 / 4 + (2 * 123 - 0))) ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (pow15_le_pow2_quarter_t 345)
  have h2eq : 184 + 345 = 529 := by decide
  have hre2 : ∀ x y z w : ℕ, (x * z * y) * w = (x * y) * (z * w) := fun _ _ _ _ ↦ by ring
  rw [hre, ← h2eq, pow_add, hre2]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) (by decide : 225 ≤ 448) 136))
    (le_trans hrest h2q)

private theorem l2_e4_c3c3b3_zp_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 765) * P.p ^ 451 < (2 ^ 88 * 3 ^ 558 * 6 ^ 44 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 176 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 200 * z3 ^ 48) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 100 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 44 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 200 * z3 ^ 48) * ((c2 ^ 765) * P.p ^ 451) * (z3 ^ 128) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4) ^ 44 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 100 * (c2 * zpp) ^ 24 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 44 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 100 * (c3 * z3 ^ 2) ^ 24 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 200 * z3 ^ 48) * ((c2 ^ 88 * c3 ^ 558 * c6 ^ 44 * c286 ^ 34) * n ^ 88 * kK ^ 176) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 200 * z3 ^ 48) * ((2 ^ 765) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 200 * z3 ^ 48) * ((2 ^ 765) * P.p ^ 451) * (z3 ^ 128) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz3_pos 128)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 558 * 6 ^ 44 * 286 ^ 34 = (2 ^ 88) * (3 ^ 558 * 6 ^ 44 * 286 ^ 34) := by
    have h : ∀ c2 c3 c6 c286 : ℕ, c2 ^ 88 * c3 ^ 558 * c6 ^ 44 * c286 ^ 34 = (c2 ^ 88) * (c3 ^ 558 * c6 ^ 44 * c286 ^ 34) := by
      intro c2 c3 c6 c286; ring
    exact h 2 3 6 286
  have hrest : 3 ^ 558 * 6 ^ 44 * 286 ^ 34 ≤ 15 ^ ((558 + 1) / 2 + 1 * 44 + 3 * 34) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 558) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 44 ≤ 15 ^ (1 * 44))) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b3_zpp_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 853) * P.p ^ 451 < (2 ^ 88 * 3 ^ 646 * 6 ^ 44 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 176 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 136) ?_
    have hstep := (mul_lt_mul_pow_le_t 68 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 44 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 136) * ((c2 ^ 853) * P.p ^ 451) * (z3 ^ 40) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4) ^ 44 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 68 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 44 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * z3 ^ 2) ^ 68 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 136) * ((c2 ^ 88 * c3 ^ 646 * c6 ^ 44 * c286 ^ 34) * n ^ 88 * kK ^ 176) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 136) * ((2 ^ 853) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 136) * ((2 ^ 853) * P.p ^ 451) * (z3 ^ 40) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz3_pos 40)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 646 * 6 ^ 44 * 286 ^ 34 = (2 ^ 88) * (3 ^ 646 * 6 ^ 44 * 286 ^ 34) := by
    have h : ∀ c2 c3 c6 c286 : ℕ, c2 ^ 88 * c3 ^ 646 * c6 ^ 44 * c286 ^ 34 = (c2 ^ 88) * (c3 ^ 646 * c6 ^ 44 * c286 ^ 34) := by
      intro c2 c3 c6 c286; ring
    exact h 2 3 6 286
  have hrest : 3 ^ 646 * 6 ^ 44 * 286 ^ 34 ≤ 15 ^ ((646 + 1) / 2 + 1 * 44 + 3 * 34) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 646) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 44 ≤ 15 ^ (1 * 44))) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b3_z3_e2_t
    {n q r₁ r₂ t z zp zpp z3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hKz3 : 2 * z3 < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 945) * P.p ^ 451 < (2 ^ 176 * 3 ^ 738 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 192 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224) ?_
    have hstep := (mul_lt_mul_pow_le_t 48 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) (le_of_lt hKz3) (lt_trans (Nat.mul_pos (by decide) hz3_pos) hKz3))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224) * ((c2 ^ 945) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 112 * (c2 * z3) ^ 48 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 kK : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * z3 ^ 2) ^ 112 * (c3 * kK ^ 4) ^ 48 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224) * ((c2 ^ 176 * c3 ^ 738 * c286 ^ 34) * n ^ 88 * kK ^ 192) := by
      intro c2 c3 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 738 * 286 ^ 34 = (2 ^ 176) * (3 ^ 738 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 738 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 738 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 738 * 286 ^ 34 ≤ 15 ^ ((738 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 738) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b3_z3_w1_t
    {n q r₁ r₂ t z zp zpp z3 z4 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3) (hz4_pos : 0 < z4)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hz3_z4 : 2 * z3 < 3 * z4 ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4 ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 945) * P.p ^ 451 < (2 ^ 176 * 3 ^ 738 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) ?_
    have hstep := (mul_lt_mul_pow_le_t 48 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) (le_of_lt hz3_z4) (Nat.mul_pos (by decide) (pow_pos hz4_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((c2 ^ 945) * P.p ^ 451) * (z4 ^ 80) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4 ^ 2)) ^ 88 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 112 * (c2 * z3) ^ 48 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c286 : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * z3 ^ 2) ^ 112 * (c3 * z4 ^ 2) ^ 48 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((c2 ^ 176 * c3 ^ 738 * c286 ^ 34) * n ^ 88) := by
      intro c2 c3 c286; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((2 ^ 945) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((2 ^ 945) * P.p ^ 451) * (z4 ^ 80) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz4_pos 80)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 286]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 176 * 3 ^ 738 * 286 ^ 34 = (2 ^ 176) * (3 ^ 738 * 286 ^ 34) := by
    have h : ∀ c2 c3 c286 : ℕ, c2 ^ 176 * c3 ^ 738 * c286 ^ 34 = (c2 ^ 176) * (c3 ^ 738 * c286 ^ 34) := by
      intro c2 c3 c286; ring
    exact h 2 3 286
  have hrest : 3 ^ 738 * 286 ^ 34 ≤ 15 ^ ((738 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 738) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b3_z3_s1_z3_t
    {n q r₁ r₂ t z zp zpp z3 z4 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3) (hz4_pos : 0 < z4)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hz3_z4 : 2 * z3 < 3 * z4 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 5 * z4 ^ 2 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 901) * P.p ^ 451 < (2 ^ 88 * 3 ^ 694 * 6 ^ 44 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 176 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 8) ?_
    have hstep := (mul_lt_mul_pow_le_t 4 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 44 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) (le_of_lt hz3_z4) (Nat.mul_pos (by decide) (pow_pos hz4_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 8) * ((c2 ^ 901) * P.p ^ 451) * (z4 ^ 80) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 5 * z4 ^ 2) ^ 44 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 112 * (c2 * z3) ^ 4 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 44 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * z3 ^ 2) ^ 112 * (c3 * z4 ^ 2) ^ 4 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 8) * ((c2 ^ 88 * c3 ^ 694 * c6 ^ 44 * c286 ^ 34) * n ^ 88 * kK ^ 176) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 8) * ((2 ^ 901) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 8) * ((2 ^ 901) * P.p ^ 451) * (z4 ^ 80) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz4_pos 80)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 694 * 6 ^ 44 * 286 ^ 34 = (2 ^ 88) * (3 ^ 694 * 6 ^ 44 * 286 ^ 34) := by
    have h : ∀ c2 c3 c6 c286 : ℕ, c2 ^ 88 * c3 ^ 694 * c6 ^ 44 * c286 ^ 34 = (c2 ^ 88) * (c3 ^ 694 * c6 ^ 44 * c286 ^ 34) := by
      intro c2 c3 c6 c286; ring
    exact h 2 3 6 286
  have hrest : 3 ^ 694 * 6 ^ 44 * 286 ^ 34 ≤ 15 ^ ((694 + 1) / 2 + 1 * 44 + 3 * 34) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 694) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 44 ≤ 15 ^ (1 * 44))) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e4_c3c3b3_z3_s1_z4_t
    {n q r₁ r₂ t z zp zpp z3 z4 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hz_pos : 0 < z) (hzp_pos : 0 < zp) (hzpp_pos : 0 < zpp) (hz3_pos : 0 < z3) (hz4_pos : 0 < z4)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_2r2 : q < 2 * r₂)
    (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7)
    (hr1_z : 2 * r₁ < 3 * z ^ 2)
    (hz_zp : 2 * z < 3 * zp ^ 2)
    (hzp_zpp : 2 * zp < 3 * zpp ^ 2)
    (hzpp_z3 : 2 * zpp < 3 * z3 ^ 2)
    (hz3_z4 : 2 * z3 < 3 * z4 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 4 * z4 ^ 3 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 945) * P.p ^ 451 < (2 ^ 88 * 3 ^ 738 * 6 ^ 44 * 286 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 176 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) ?_
    have hstep := (mul_lt_mul_pow_le_t 48 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 160 (mul_lt_mul_pow_le_t 124 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 150 (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 207 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 44 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) (le_of_lt hqt_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) (le_of_lt hRes6) (Nat.mul_pos (by decide) (pow_pos ht_pos 7))) (le_of_lt hr1_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) (le_of_lt hzp_zpp) (Nat.mul_pos (by decide) (pow_pos hzpp_pos 2))) (le_of_lt hzpp_z3) (Nat.mul_pos (by decide) (pow_pos hz3_pos 2))) (le_of_lt hz3_z4) (Nat.mul_pos (by decide) (pow_pos hz4_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((c2 ^ 945) * P.p ^ 451) * (z4 ^ 36) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 4 * z4 ^ 3) ^ 44 * (c2 * P.p) ^ 207 * (q) ^ 88 * (c2 * (q * t)) ^ 150 * (P.p ^ 2) ^ 34 * (c2 * r₁) ^ 124 * (c2 * z) ^ 160 * (c2 * zp) ^ 144 * (c2 * zpp) ^ 112 * (c2 * z3) ^ 48 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c286 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 44 * (q ^ 2) ^ 207 * (c2 * r₂) ^ 88 * (c3 * r₁ ^ 2) ^ 150 * (c286 * t ^ 7) ^ 34 * (c3 * z ^ 2) ^ 124 * (c3 * zp ^ 2) ^ 160 * (c3 * zpp ^ 2) ^ 144 * (c3 * z3 ^ 2) ^ 112 * (c3 * z4 ^ 2) ^ 48 =
        (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((c2 ^ 88 * c3 ^ 738 * c6 ^ 44 * c286 ^ 34) * n ^ 88 * kK ^ 176) := by
      intro c2 c3 c6 c286 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((2 ^ 945) * P.p ^ 451) ≤ (q ^ 414 * r₁ ^ 300 * r₂ ^ 88 * t ^ 238 * z ^ 248 * zp ^ 320 * zpp ^ 288 * z3 ^ 224 * z4 ^ 96) * ((2 ^ 945) * P.p ^ 451) * (z4 ^ 36) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz4_pos 36)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 286 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 738 * 6 ^ 44 * 286 ^ 34 = (2 ^ 88) * (3 ^ 738 * 6 ^ 44 * 286 ^ 34) := by
    have h : ∀ c2 c3 c6 c286 : ℕ, c2 ^ 88 * c3 ^ 738 * c6 ^ 44 * c286 ^ 34 = (c2 ^ 88) * (c3 ^ 738 * c6 ^ 44 * c286 ^ 34) := by
      intro c2 c3 c6 c286; ring
    exact h 2 3 6 286
  have hrest : 3 ^ 738 * 6 ^ 44 * 286 ^ 34 ≤ 15 ^ ((738 + 1) / 2 + 1 * 44 + 3 * 34) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 738) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 44 ≤ 15 ^ (1 * 44))) (pow_le_pow15₀_t (k := 3) (by decide) : 286 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

/-- Structural helper for `L2 Exit 4` Case 2: `r₁ ∣ z^2+z+1`, `z ∈ W₁`. -/
private theorem l2_e4_case2_z_W1_t {n q r₁ r₂ t z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hz : z.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (hz_mem : z ∈ P.m.primeFactors) (hfz1 : P.m.factorization z = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hz_not0 : z ∉ ({q, r₁, r₂, t} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hz_nh : ¬ (z ∣ P.s * P.v ^ 2))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_r1 : t ∣ r₁ ^ 2 + r₁ + 1) (hr₁_dvd_z : r₁ ∣ z ^ 2 + z + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_dvd_q : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
  set S₀ : Finset ℕ := {q, r₁, r₂, t}
  set S₁ : Finset ℕ := insert z S₀
  have hS₀_p : ∀ w ∈ S₀, w.Prime := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw <;> rw [hw] <;> assumption
  have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
    · rw [hw]; exact ⟨hz_mem, hfz1, fun h ↦ hz_nh (dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) h)⟩
    · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw0
      rcases hw0 with hw | hw | hw | hw <;> rw [hw]
      · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self r₁ (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
      · exact ⟨ht_mem, hft1, ht_sq_nh⟩
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 := by
    rw [dB_insert_w1_t hz hz_not0 hz_nh hS₀_p,
      dB_S0_l2_e4_t P hq hr₁ hr₂ ht hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
        hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh]
    ring
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2) < 2 * n := by
    rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
  have hz_ner2 : z ≠ r₂ := fun h ↦ hz_not0 (by simp [S₀, h])
  obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
  obtain ⟨_, _, ⟨x, hx_mem, zp, hzpA, hxzp⟩, _, _⟩ := master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
  have hxz : x = z := by
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxzp
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzpA hxzp
    · exact hx
    · exfalso; rw [hx] at hxzp
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzpA hxzp
    · exfalso; rw [hx] at hxzp
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : z ∈ S₁) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzpA hxzp
    · exfalso; rw [hx] at hxzp
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzpA hxzp
    · exfalso; rw [hx] at hxzp
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : r₁ ∈ S₁) ht_dvd_r1
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzpA hxzp
  rw [hxz] at hxzp
  obtain ⟨hzp_m, hzp_not1, hzp_notV1⟩ := hA1_mem zp hzpA
  have hzp_p : zp.Prime := Nat.prime_of_mem_primeFactors hzp_m
  have hzp_odd : Odd zp := odd_of_mem_m_primeFactors_oc hodd P hzp_m
  have hzp_ge1 : 1 ≤ P.m.factorization zp :=
    (hzp_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzp_m)
  by_cases hzp1 : P.m.factorization zp = 1
  · have hz_dvd_zp : z ∣ zp ^ 2 + zp + 1 := by
      rwa [hzp1, mul_one, sigma_one_prime_sq_t hzp_p] at hxzp
    have hz_zp : 2 * z < 3 * zp ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzp_p hzp_odd hz_dvd_zp
    set S₂ : Finset ℕ := insert zp S₁
    have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw1
      · rw [hw]; exact ⟨hzp_m, hzp1, hzp_notV1 hzp1⟩
      · exact hS₁ w hw1
    by_cases hzp_h : zp ∣ P.s * P.v ^ 2
    · -- Case 2c: `zp ∈ S_{s₁}` ⇒ escape on `S₂` has `x'' ∈ {z, zp}`!
      have hS₂_p : ∀ w ∈ S₂, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₂ w hw).1
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp := by
        rw [dB_insert_s1_t hzp_p hzp_not1 hzp_h (hzp_notV1 hzp1) hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, _, _, _, _, hA2_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, hdB2_eq, ⟨x2, hx2_mem, z2, hz2A, hx2z2⟩, hbound2, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₂ hS₂
      have hx2_or : x2 = z ∨ x2 = zp := by
        simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx2_mem
        rcases hx2_mem with hx | hx | hx | hx | hx | hx | hx
        · exfalso; rw [hx] at hx2z2
          exact escape_prime_not_p_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : q ∈ S₂) hp_dvd_q hz2A hx2z2
        · exact Or.inr hx
        · exact Or.inl hx
        · exfalso; rw [hx] at hx2z2
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₁ ∈ S₂) (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (ne_of_lt hlt) hd1 hd2
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hq_nh hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (by simp [S₂, S₁] : z ∈ S₂) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₁_nh hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : t ∈ S₂) hr₂_dvd_t
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₂_h hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : r₁ ∈ S₂) ht_dvd_r1
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) ht_h hsat hz2A hx2z2
      have hraw := (hbound2 x2 z2 hz2A hx2z2).1
      rw [hdB2_eq, hdB2_val] at hraw
      have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
      rcases hx2_or with hx2 | hx2
      · rw [hx2] at hraw
        have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2 <
            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2
              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp)) ^ 2 * z := by ring
            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp)) ^ 2 * z :=
                Nat.mul_le_mul_right z (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
        exact l2_e4_c2c1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
          h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hesc
      · rw [hx2] at hx2z2
        obtain ⟨hz2_m, hz2_not2, hz2_notV1⟩ := hA2_mem z2 hz2A
        have hz2_p : z2.Prime := Nat.prime_of_mem_primeFactors hz2_m
        have hz2_odd : Odd z2 := odd_of_mem_m_primeFactors_oc hodd P hz2_m
        have hz2_ge1 : 1 ≤ P.m.factorization z2 :=
          (hz2_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz2_m)
        by_cases hz2_1 : P.m.factorization z2 = 1
        · have hzp_dvd_z2 : zp ∣ z2 ^ 2 + z2 + 1 := by
            rwa [hz2_1, mul_one, sigma_one_prime_sq_t hz2_p] at hx2z2
          have hzp_z2 : 2 * zp < 3 * z2 ^ 2 :=
            two_mul_lt_three_sq_of_dvd_quad_t hz2_p hz2_odd hzp_dvd_z2
          set S₃ : Finset ℕ := insert z2 S₂
          have hS₃ : ∀ w ∈ S₃, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
              ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
            intro w hw; rcases Finset.mem_insert.mp hw with hw | hw2
            · rw [hw]; exact ⟨hz2_m, hz2_1, hz2_notV1 hz2_1⟩
            · exact hS₂ w hw2
          by_cases hz2_h : z2 ∣ P.s * P.v ^ 2
          · have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
                q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2 := by
              rw [dB_insert_s1_t hz2_p hz2_not2 hz2_h (hz2_notV1 hz2_1) hS₂_p, hdB2_val]; ring
            obtain ⟨_, hdB3_eq, ⟨x3, hx3_mem, z3, hz3A, hx3z3⟩, hbound3, _⟩ :=
              master_unitary_v1_escape_bound hodd hperf P hα1 S₃ hS₃
            have hx3_or : x3 = z ∨ x3 = z2 := by
              simp only [S₃, S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx3_mem
              rcases hx3_mem with hx | hx | hx | hx | hx | hx | hx | hx
              · exfalso; rw [hx] at hx3z3
                exact escape_prime_not_p_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : q ∈ S₃) hp_dvd_q hz3A hx3z3
              · exact Or.inr hx
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃] : z2 ∈ S₃) hzp_dvd_z2
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂]) hzp_h hsat hz3A hx3z3
              · exact Or.inl hx
              · exfalso; rw [hx] at hx3z3
                have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                  (by simp [S₃, S₂, S₁, S₀] : r₁ ∈ S₃) (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (ne_of_lt hlt) hd1 hd2
                exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hq_nh hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                  (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (by simp [S₃, S₂, S₁] : z ∈ S₃) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
                exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₁_nh hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : t ∈ S₃) hr₂_dvd_t
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₂_h hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : r₁ ∈ S₃) ht_dvd_r1
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) ht_h hsat hz3A hx3z3
            have hraw3 := (hbound3 x3 z3 hz3A hx3z3).1
            rw [hdB3_eq, hdB3_val] at hraw3
            rcases hx3_or with hx3 | hx3
            · rw [hx3] at hraw3
              have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2 <
                  6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2
                    ≤ (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 5 * zp ^ 2) * z2 ^ 2 :=
                      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_p.pos 2)
                  _ = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2)) ^ 2 * z := by ring
                  _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2)) ^ 2 * z :=
                      Nat.mul_le_mul_right z (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw3
              exact l2_e4_c2c1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hesc
            · rw [hx3] at hraw3
              have hesc3 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 4 * zp ^ 2 * z2 ^ 3 <
                  6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 4 * zp ^ 2 * z2 ^ 3
                    = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2)) ^ 2 * z2 := by ring
                  _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2)) ^ 2 * z2 :=
                      Nat.mul_le_mul_right z2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw3
              exact l2_e4_c2c2_s1_z2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos hz2_p.pos
                h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_z2 hesc3
          · have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
                q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2 ^ 2 := by
              rw [dB_insert_w1_t hz2_p hz2_not2 hz2_h hS₂_p, hdB2_val]; ring
            have hbase3 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp * z2 ^ 2) < 2 * n := by
              rw [← hdB3_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₃ hS₃
            exact l2_e4_c2c2_w1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos hz2_p.pos
              h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_z2 hbase3
        · exact l2_e4_c2c2_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
            h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp (e_ge_two_K_bound_t hodd P hz2_m (by omega) hx2z2) hbase2
    · -- Case 2b: `zp ∈ W₁`
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp ^ 2 := by
        rw [dB_insert_w1_t hzp_p hzp_not1 hzp_h hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z ^ 2 * zp ^ 2) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      exact l2_e4_c2b_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
        h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hbase2
  · exact l2_e4_c2a_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos
      h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hbase1 (e_ge_two_K_bound_t hodd P hzp_m (by omega) hxzp)

/-- Structural helper for `L2 Exit 4` Case 3: `r₁ ∣ z^2+z+1`, `z ∈ S_{s₁}`. -/
private theorem l2_e4_case3_z_S1_t {n q r₁ r₂ t z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hz : z.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (hz_mem : z ∈ P.m.primeFactors) (hfz1 : P.m.factorization z = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hz_not0 : z ∉ ({q, r₁, r₂, t} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hz_h : z ∣ P.s * P.v ^ 2) (hz_sq_nh : ¬ (z ^ 2 ∣ P.s * P.v ^ 2))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_r1 : t ∣ r₁ ^ 2 + r₁ + 1) (hr₁_dvd_z : r₁ ∣ z ^ 2 + z + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2)
    (hRes6 : P.p ^ 2 < 286 * t ^ 7) (hr1_z : 2 * r₁ < 3 * z ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_dvd_q : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
  set S₀ : Finset ℕ := {q, r₁, r₂, t}
  set S₁ : Finset ℕ := insert z S₀
  have hz_ner2 : z ≠ r₂ := fun h ↦ hz_not0 (by simp [S₀, h])
  have hz_net : z ≠ t := fun h ↦ hz_not0 (by simp [S₀, h])
  have hr2tz_dvd_h : r₂ * t * z ∣ P.s * P.v ^ 2 := by
    have hc1 : Nat.Coprime r₂ t := (Nat.coprime_primes hr₂ ht).mpr ht_ner2.symm
    have hc2 : Nat.Coprime (r₂ * t) z :=
      ((Nat.coprime_primes hr₂ hz).mpr hz_ner2.symm).mul_left
        ((Nat.coprime_primes ht hz).mpr hz_net.symm)
    exact hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hr₂_h ht_h) hz_h
  have hS₀_p : ∀ w ∈ S₀, w.Prime := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw <;> rw [hw] <;> assumption
  have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
    · rw [hw]; exact ⟨hz_mem, hfz1, hz_sq_nh⟩
    · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw0
      rcases hw0 with hw | hw | hw | hw <;> rw [hw]
      · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self r₁ (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
      · exact ⟨ht_mem, hft1, ht_sq_nh⟩
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * z := by
    rw [dB_insert_s1_t hz hz_not0 hz_h hz_sq_nh hS₀_p,
      dB_S0_l2_e4_t P hq hr₁ hr₂ ht hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
        hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh]
    ring
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z) < 2 * n := by
    rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
  obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
  obtain ⟨_, _, ⟨x1, hx1_mem, zp, hzpA, hx1zp⟩, _, _⟩ := master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
  have hx1z : x1 = z := by
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx1_mem
    rcases hx1_mem with hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hx1zp
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzpA hx1zp
    · exact hx
    · exfalso; rw [hx] at hx1zp
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzpA hx1zp
    · exfalso; rw [hx] at hx1zp
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : z ∈ S₁) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzpA hx1zp
    · exfalso; rw [hx] at hx1zp
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzpA hx1zp
    · exfalso; rw [hx] at hx1zp
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : r₁ ∈ S₁) ht_dvd_r1
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzpA hx1zp
  rw [hx1z] at hx1zp
  obtain ⟨hzp_m, hzp_not1, hzp_notV1⟩ := hA1_mem zp hzpA
  have hzp_p : zp.Prime := Nat.prime_of_mem_primeFactors hzp_m
  have hzp_odd : Odd zp := odd_of_mem_m_primeFactors_oc hodd P hzp_m
  have hzp_ge1 : 1 ≤ P.m.factorization zp :=
    (hzp_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzp_m)
  by_cases hzp1 : P.m.factorization zp = 1
  · have hz_dvd_zp : z ∣ zp ^ 2 + zp + 1 := by
      rwa [hzp1, mul_one, sigma_one_prime_sq_t hzp_p] at hx1zp
    have hz_zp : 2 * z < 3 * zp ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzp_p hzp_odd hz_dvd_zp
    set S₂ : Finset ℕ := insert zp S₁
    have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw1
      · rw [hw]; exact ⟨hzp_m, hzp1, hzp_notV1 hzp1⟩
      · exact hS₁ w hw1
    have hS₂_p : ∀ w ∈ S₂, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₂ w hw).1
    by_cases hzp_h : zp ∣ P.s * P.v ^ 2
    · -- Case 3b: `zp ∈ S_{s₁}`
      have hcop : Nat.Coprime (r₂ * t * z) zp :=
        (((Nat.coprime_primes hr₂ hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, S₀, h.symm]))).mul_left
          ((Nat.coprime_primes ht hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, S₀, h.symm])))).mul_left
          ((Nat.coprime_primes hz hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, h.symm])))
      have hh : 448 * (r₂ * t * z * zp) ≤ 225 * P.p :=
        h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tz_dvd_h hzp_h)
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp := by
        rw [dB_insert_s1_t hzp_p hzp_not1 hzp_h (hzp_notV1 hzp1) hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      exact l2_e4_c3b_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
        h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hh hbase2
    · -- Case 3c: `zp ∈ W₁` ⇒ `S₂` has `P.p, q, r₁, r₂, t, z` saturated ⇒ escape `x2 = zp`!
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 := by
        rw [dB_insert_w1_t hzp_p hzp_not1 hzp_h hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, _, _, _, _, hA2_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, _, ⟨x2, hx2_mem, zpp, hzppA, hx2zpp⟩, _, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₂ hS₂
      have hx2_zp : x2 = zp := by
        simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx2_mem
        rcases hx2_mem with hx | hx | hx | hx | hx | hx | hx
        · exfalso; rw [hx] at hx2zpp
          exact escape_prime_not_p_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : q ∈ S₂) hp_dvd_q hzppA hx2zpp
        · exact hx
        · exfalso; rw [hx] at hx2zpp
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂] : zp ∈ S₂) hz_dvd_zp
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁]) hz_h hsat hzppA hx2zpp
        · exfalso; rw [hx] at hx2zpp
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₁ ∈ S₂) (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (ne_of_lt hlt) hd1 hd2
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hq_nh hsat hzppA hx2zpp
        · exfalso; rw [hx] at hx2zpp
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (by simp [S₂, S₁] : z ∈ S₂) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₁_nh hsat hzppA hx2zpp
        · exfalso; rw [hx] at hx2zpp
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : t ∈ S₂) hr₂_dvd_t
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₂_h hsat hzppA hx2zpp
        · exfalso; rw [hx] at hx2zpp
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : r₁ ∈ S₂) ht_dvd_r1
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) ht_h hsat hzppA hx2zpp
      rw [hx2_zp] at hx2zpp
      obtain ⟨hzpp_m, hzpp_not2, hzpp_notV1⟩ := hA2_mem zpp hzppA
      have hzpp_p : zpp.Prime := Nat.prime_of_mem_primeFactors hzpp_m
      have hzpp_odd : Odd zpp := odd_of_mem_m_primeFactors_oc hodd P hzpp_m
      have hzpp_ge1 : 1 ≤ P.m.factorization zpp :=
        (hzpp_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzpp_m)
      by_cases hzpp1 : P.m.factorization zpp = 1
      · have hzp_dvd_zpp : zp ∣ zpp ^ 2 + zpp + 1 := by
          rwa [hzpp1, mul_one, sigma_one_prime_sq_t hzpp_p] at hx2zpp
        have hzp_zpp : 2 * zp < 3 * zpp ^ 2 :=
          two_mul_lt_three_sq_of_dvd_quad_t hzpp_p hzpp_odd hzp_dvd_zpp
        set S₃ : Finset ℕ := insert zpp S₂
        have hS₃ : ∀ w ∈ S₃, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
            ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
          intro w hw; rcases Finset.mem_insert.mp hw with hw | hw2
          · rw [hw]; exact ⟨hzpp_m, hzpp1, hzpp_notV1 hzpp1⟩
          · exact hS₂ w hw2
        have hS₃_p : ∀ w ∈ S₃, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₃ w hw).1
        by_cases hzpp_h : zpp ∣ P.s * P.v ^ 2
        · -- Case 3c2: `zpp ∈ S_{s₁}`
          have hcop : Nat.Coprime (r₂ * t * z) zpp :=
            (((Nat.coprime_primes hr₂ hzpp_p).mpr (fun h ↦ hzpp_not2 (by simp [S₂, S₁, S₀, h.symm]))).mul_left
              ((Nat.coprime_primes ht hzpp_p).mpr (fun h ↦ hzpp_not2 (by simp [S₂, S₁, S₀, h.symm])))).mul_left
              ((Nat.coprime_primes hz hzpp_p).mpr (fun h ↦ hzpp_not2 (by simp [S₂, S₁, h.symm])))
          have hh : 448 * (r₂ * t * z * zpp) ≤ 225 * P.p :=
            h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tz_dvd_h hzpp_h)
          have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
              q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp := by
            rw [dB_insert_s1_t hzpp_p hzpp_not2 hzpp_h (hzpp_notV1 hzpp1) hS₂_p, hdB2_val]; ring
          have hbase3 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp) < 2 * n := by
            rw [← hdB3_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₃ hS₃
          exact l2_e4_c3c2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos hzpp_p.pos
            h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hh hbase3
        · -- Case 3c3: `zpp ∈ W₁` ⇒ escape on `S₃` has `x3 ∈ {zp, zpp}`!
          have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
              q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 := by
            rw [dB_insert_w1_t hzpp_p hzpp_not2 hzpp_h hS₂_p, hdB2_val]; ring
          have hbase3 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2) < 2 * n := by
            rw [← hdB3_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₃ hS₃
          obtain ⟨_, _, _, _, _, hA3_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₃ hS₃
          obtain ⟨_, _, ⟨x3, hx3_mem, z3, hz3A, hx3z3⟩, _, _⟩ :=
            master_unitary_v1_escape_bound hodd hperf P hα1 S₃ hS₃
          have hx3_or : x3 = zp ∨ x3 = zpp := by
            simp only [S₃, S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx3_mem
            rcases hx3_mem with hx | hx | hx | hx | hx | hx | hx | hx
            · exfalso; rw [hx] at hx3z3
              exact escape_prime_not_p_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : q ∈ S₃) hp_dvd_q hz3A hx3z3
            · exact Or.inr hx
            · exact Or.inl hx
            · exfalso; rw [hx] at hx3z3
              have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂] : zp ∈ S₃) hz_dvd_zp
              exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁]) hz_h hsat hz3A hx3z3
            · exfalso; rw [hx] at hx3z3
              have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                (by simp [S₃, S₂, S₁, S₀] : r₁ ∈ S₃) (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (ne_of_lt hlt) hd1 hd2
              exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hq_nh hsat hz3A hx3z3
            · exfalso; rw [hx] at hx3z3
              have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (by simp [S₃, S₂, S₁] : z ∈ S₃) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
              exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₁_nh hsat hz3A hx3z3
            · exfalso; rw [hx] at hx3z3
              have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : t ∈ S₃) hr₂_dvd_t
              exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₂_h hsat hz3A hx3z3
            · exfalso; rw [hx] at hx3z3
              have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : r₁ ∈ S₃) ht_dvd_r1
              exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) ht_h hsat hz3A hx3z3
          rcases hx3_or with hx3 | hx3
          · rw [hx3] at hx3z3
            obtain ⟨hz3_m, hz3_not3, hz3_notV1⟩ := hA3_mem z3 hz3A
            have hz3_p : z3.Prime := Nat.prime_of_mem_primeFactors hz3_m
            have hz3_odd : Odd z3 := odd_of_mem_m_primeFactors_oc hodd P hz3_m
            have hz3_ge1 : 1 ≤ P.m.factorization z3 :=
              (hz3_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz3_m)
            by_cases hz3_1 : P.m.factorization z3 = 1
            · have hzp_dvd_z3 : zp ∣ z3 ^ 2 + z3 + 1 := by
                rwa [hz3_1, mul_one, sigma_one_prime_sq_t hz3_p] at hx3z3
              have hzp_z3 : 2 * zp < 3 * z3 ^ 2 :=
                two_mul_lt_three_sq_of_dvd_quad_t hz3_p hz3_odd hzp_dvd_z3
              set S₄ : Finset ℕ := insert z3 S₃
              have hS₄ : ∀ w ∈ S₄, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                  ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                intro w hw; rcases Finset.mem_insert.mp hw with hw | hw3
                · rw [hw]; exact ⟨hz3_m, hz3_1, hz3_notV1 hz3_1⟩
                · exact hS₃ w hw3
              by_cases hz3_h : z3 ∣ P.s * P.v ^ 2
              · have hcop : Nat.Coprime (r₂ * t * z) z3 :=
                  (((Nat.coprime_primes hr₂ hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, S₀, h.symm]))).mul_left
                    ((Nat.coprime_primes ht hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, S₀, h.symm])))).mul_left
                    ((Nat.coprime_primes hz hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, h.symm])))
                have hh : 448 * (r₂ * t * z * z3) ≤ 225 * P.p :=
                  h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tz_dvd_h hz3_h)
                have hdB4_val : (∏ w ∈ S₄, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₄, w) ^ 2) =
                    q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 := by
                  rw [dB_insert_s1_t hz3_p hz3_not3 hz3_h (hz3_notV1 hz3_1) hS₃_p, hdB3_val]; ring
                have hbase4 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3) < 2 * n := by
                  rw [← hdB4_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₄ hS₄
                exact l2_e4_c3c3a_s1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                  hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzp_z3 hh hbase4
              · have hdB4_val : (∏ w ∈ S₄, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₄, w) ^ 2) =
                    q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 := by
                  rw [dB_insert_w1_t hz3_p hz3_not3 hz3_h hS₃_p, hdB3_val]; ring
                have hbase4 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2) < 2 * n := by
                  rw [← hdB4_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₄ hS₄
                exact l2_e4_c3c3a_w1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                  hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzp_z3 hbase4
            · exact l2_e4_c3c3a_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos hzpp_p.pos
                h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp
                (e_ge_two_K_bound_t hodd P hz3_m (by omega) hx3z3) hbase3
          · rw [hx3] at hx3z3
            obtain ⟨hz3_m, hz3_not3, hz3_notV1⟩ := hA3_mem z3 hz3A
            have hz3_p : z3.Prime := Nat.prime_of_mem_primeFactors hz3_m
            have hz3_odd : Odd z3 := odd_of_mem_m_primeFactors_oc hodd P hz3_m
            have hz3_ge1 : 1 ≤ P.m.factorization z3 :=
              (hz3_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz3_m)
            by_cases hz3_1 : P.m.factorization z3 = 1
            · have hzpp_dvd_z3 : zpp ∣ z3 ^ 2 + z3 + 1 := by
                rwa [hz3_1, mul_one, sigma_one_prime_sq_t hz3_p] at hx3z3
              have hzpp_z3 : 2 * zpp < 3 * z3 ^ 2 :=
                two_mul_lt_three_sq_of_dvd_quad_t hz3_p hz3_odd hzpp_dvd_z3
              set S₄ : Finset ℕ := insert z3 S₃
              have hS₄ : ∀ w ∈ S₄, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                  ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                intro w hw; rcases Finset.mem_insert.mp hw with hw | hw3
                · rw [hw]; exact ⟨hz3_m, hz3_1, hz3_notV1 hz3_1⟩
                · exact hS₃ w hw3
              by_cases hz3_h : z3 ∣ P.s * P.v ^ 2
              · have hcop : Nat.Coprime (r₂ * t * z) z3 :=
                  (((Nat.coprime_primes hr₂ hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, S₀, h.symm]))).mul_left
                    ((Nat.coprime_primes ht hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, S₀, h.symm])))).mul_left
                    ((Nat.coprime_primes hz hz3_p).mpr (fun h ↦ hz3_not3 (by simp [S₃, S₂, S₁, h.symm])))
                have hh : 448 * (r₂ * t * z * z3) ≤ 225 * P.p :=
                  h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tz_dvd_h hz3_h)
                have hdB4_val : (∏ w ∈ S₄, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₄, w) ^ 2) =
                    q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 := by
                  rw [dB_insert_s1_t hz3_p hz3_not3 hz3_h (hz3_notV1 hz3_1) hS₃_p, hdB3_val]; ring
                have hbase4 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3) < 2 * n := by
                  rw [← hdB4_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₄ hS₄
                exact l2_e4_c3c3b2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                  hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hh hbase4
              · have hS₄_p : ∀ w ∈ S₄, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₄ w hw).1
                have hdB4_val : (∏ w ∈ S₄, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₄, w) ^ 2) =
                    q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 := by
                  rw [dB_insert_w1_t hz3_p hz3_not3 hz3_h hS₃_p, hdB3_val]; ring
                have hbase4 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2) < 2 * n := by
                  rw [← hdB4_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₄ hS₄
                obtain ⟨_, _, _, _, _, hA4_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₄ hS₄
                obtain ⟨_, hdB4_eq, ⟨x4, hx4_mem, z4, hz4A, hx4z4⟩, hbound4, _⟩ :=
                  master_unitary_v1_escape_bound hodd hperf P hα1 S₄ hS₄
                have hx4_tri : x4 = zp ∨ x4 = zpp ∨ x4 = z3 := by
                  simp only [S₄, S₃, S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx4_mem
                  rcases hx4_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx
                  · exfalso; rw [hx] at hx4z4
                    exact escape_prime_not_p_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀] : q ∈ S₄) hp_dvd_q hz4A hx4z4
                  · exact Or.inr (Or.inr hx)
                  · exact Or.inr (Or.inl hx)
                  · exact Or.inl hx
                  · exfalso; rw [hx] at hx4z4
                    have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂] : zp ∈ S₄) hz_dvd_zp
                    exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁]) hz_h hsat hz4A hx4z4
                  · exfalso; rw [hx] at hx4z4
                    have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₄ hS₄
                      (by simp [S₄, S₃, S₂, S₁, S₀] : r₁ ∈ S₄) (by simp [S₄, S₃, S₂, S₁, S₀] : r₂ ∈ S₄) (ne_of_lt hlt) hd1 hd2
                    exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀]) hq_nh hsat hz4A hx4z4
                  · exfalso; rw [hx] at hx4z4
                    have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₄ hS₄
                      (by simp [S₄, S₃, S₂, S₁, S₀] : r₂ ∈ S₄) (by simp [S₄, S₃, S₂, S₁] : z ∈ S₄) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
                    exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀]) hr₁_nh hsat hz4A hx4z4
                  · exfalso; rw [hx] at hx4z4
                    have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀] : t ∈ S₄) hr₂_dvd_t
                    exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀]) hr₂_h hsat hz4A hx4z4
                  · exfalso; rw [hx] at hx4z4
                    have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀] : r₁ ∈ S₄) ht_dvd_r1
                    exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₄ hS₄ (by simp [S₄, S₃, S₂, S₁, S₀]) ht_h hsat hz4A hx4z4
                have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
                rcases hx4_tri with hx4 | hx4 | hx4
                · have hraw4 := (hbound4 x4 z4 hz4A hx4z4).1
                  rw [hx4, hdB4_eq, hdB4_val] at hraw4
                  have hesc4 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4 <
                      6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                    calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4
                        = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 2 * zp := by ring
                      _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 2 * zp :=
                          Nat.mul_le_mul_right zp (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw4
                  exact l2_e4_c3c3b3_zp_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                    hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hesc4
                · have hraw4 := (hbound4 x4 z4 hz4A hx4z4).1
                  rw [hx4, hdB4_eq, hdB4_val] at hraw4
                  have hesc4 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4 <
                      6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                    calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4
                        = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 2 * zpp := by ring
                      _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2)) ^ 2 * zpp :=
                          Nat.mul_le_mul_right zpp (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw4
                  exact l2_e4_c3c3b3_zpp_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                    hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hesc4
                · rw [hx4] at hx4z4
                  obtain ⟨hz4_m, hz4_not4, hz4_notV1⟩ := hA4_mem z4 hz4A
                  have hz4_p : z4.Prime := Nat.prime_of_mem_primeFactors hz4_m
                  have hz4_odd : Odd z4 := odd_of_mem_m_primeFactors_oc hodd P hz4_m
                  have hz4_ge1 : 1 ≤ P.m.factorization z4 :=
                    (hz4_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz4_m)
                  by_cases hz4_1 : P.m.factorization z4 = 1
                  · have hz3_dvd_z4 : z3 ∣ z4 ^ 2 + z4 + 1 := by
                      rwa [hz4_1, mul_one, sigma_one_prime_sq_t hz4_p] at hx4z4
                    have hz3_z4 : 2 * z3 < 3 * z4 ^ 2 :=
                      two_mul_lt_three_sq_of_dvd_quad_t hz4_p hz4_odd hz3_dvd_z4
                    set S₅ : Finset ℕ := insert z4 S₄
                    have hS₅ : ∀ w ∈ S₅, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
                        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw4
                      · rw [hw]; exact ⟨hz4_m, hz4_1, hz4_notV1 hz4_1⟩
                      · exact hS₄ w hw4
                    by_cases hz4_h : z4 ∣ P.s * P.v ^ 2
                    · have hdB5_val : (∏ w ∈ S₅, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₅, w) ^ 2) =
                          q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4 := by
                        rw [dB_insert_s1_t hz4_p hz4_not4 hz4_h (hz4_notV1 hz4_1) hS₄_p, hdB4_val]; ring
                      obtain ⟨_, hdB5_eq, ⟨x5, hx5_mem, z5, hz5A, hx5z5⟩, hbound5, _⟩ :=
                        master_unitary_v1_escape_bound hodd hperf P hα1 S₅ hS₅
                      have hx5_quad : x5 = zp ∨ x5 = zpp ∨ x5 = z3 ∨ x5 = z4 := by
                        simp only [S₅, S₄, S₃, S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx5_mem
                        rcases hx5_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
                        · exfalso; rw [hx] at hx5z5
                          exact escape_prime_not_p_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : q ∈ S₅) hp_dvd_q hz5A hx5z5
                        · exact Or.inr (Or.inr (Or.inr hx))
                        · exact Or.inr (Or.inr (Or.inl hx))
                        · exact Or.inr (Or.inl hx)
                        · exact Or.inl hx
                        · exfalso; rw [hx] at hx5z5
                          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂] : zp ∈ S₅) hz_dvd_zp
                          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁]) hz_h hsat hz5A hx5z5
                        · exfalso; rw [hx] at hx5z5
                          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₅ hS₅
                            (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : r₁ ∈ S₅) (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : r₂ ∈ S₅) (ne_of_lt hlt) hd1 hd2
                          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) hq_nh hsat hz5A hx5z5
                        · exfalso; rw [hx] at hx5z5
                          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₅ hS₅
                            (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : r₂ ∈ S₅) (by simp [S₅, S₄, S₃, S₂, S₁] : z ∈ S₅) hz_ner2.symm hr₁_dvd_r2 hr₁_dvd_z
                          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) hr₁_nh hsat hz5A hx5z5
                        · exfalso; rw [hx] at hx5z5
                          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : t ∈ S₅) hr₂_dvd_t
                          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) hr₂_h hsat hz5A hx5z5
                        · exfalso; rw [hx] at hx5z5
                          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀] : r₁ ∈ S₅) ht_dvd_r1
                          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₅ hS₅ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) ht_h hsat hz5A hx5z5
                      have hraw5 := (hbound5 x5 z5 hz5A hx5z5).1
                      rw [hdB5_eq, hdB5_val] at hraw5
                      rcases hx5_quad with hx5 | hx5 | hx5 | hx5
                      · rw [hx5] at hraw5
                        have hesc4 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4 <
                            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4
                              ≤ (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 5 * zpp ^ 4 * z3 ^ 4) * z4 ^ 2 :=
                                le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz4_p.pos 2)
                            _ = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * zp := by ring
                            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * zp :=
                                Nat.mul_le_mul_right zp (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw5
                        exact l2_e4_c3c3b3_zp_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                          hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hesc4
                      · rw [hx5] at hraw5
                        have hesc4 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4 <
                            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4
                              ≤ (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 5 * z3 ^ 4) * z4 ^ 2 :=
                                le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz4_p.pos 2)
                            _ = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * zpp := by ring
                            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * zpp :=
                                Nat.mul_le_mul_right zpp (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw5
                        exact l2_e4_c3c3b3_zpp_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                          hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hesc4
                      · rw [hx5] at hraw5
                        have hesc5 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 5 * z4 ^ 2 <
                            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 5 * z4 ^ 2
                              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * z3 := by ring
                            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * z3 :=
                                Nat.mul_le_mul_right z3 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw5
                        exact l2_e4_c3c3b3_z3_s1_z3_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                          hzpp_p.pos hz3_p.pos hz4_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hz3_z4 hesc5
                      · rw [hx5] at hraw5
                        have hesc5 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 4 * z4 ^ 3 <
                            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * z ^ 2 * zp ^ 4 * zpp ^ 4 * z3 ^ 4 * z4 ^ 3
                              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * z4 := by ring
                            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4)) ^ 2 * z4 :=
                                Nat.mul_le_mul_right z4 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw5
                        exact l2_e4_c3c3b3_z3_s1_z4_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                          hzpp_p.pos hz3_p.pos hz4_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hz3_z4 hesc5
                    · have hdB5_val : (∏ w ∈ S₅, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₅, w) ^ 2) =
                          q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4 ^ 2 := by
                        rw [dB_insert_w1_t hz4_p hz4_not4 hz4_h hS₄_p, hdB4_val]; ring
                      have hbase5 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * z * zp ^ 2 * zpp ^ 2 * z3 ^ 2 * z4 ^ 2) < 2 * n := by
                        rw [← hdB5_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₅ hS₅
                      exact l2_e4_c3c3b3_z3_w1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                        hzpp_p.pos hz3_p.pos hz4_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3 hz3_z4 hbase5
                  · exact l2_e4_c3c3b3_z3_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
                      hzpp_p.pos hz3_p.pos h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp hzpp_z3
                      (e_ge_two_K_bound_t hodd P hz4_m (by omega) hx4z4) hbase4
            · exact l2_e4_c3c3b1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos hzpp_p.pos
                h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hzp_zpp
                (e_ge_two_K_bound_t hodd P hz3_m (by omega) hx3z3) hbase3
      · exact l2_e4_c3c1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos hzp_p.pos
          h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hz_zp hbase2 (e_ge_two_K_bound_t hodd P hzpp_m (by omega) hx2zpp)
  · exact l2_e4_c3a_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hz.pos
      h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z hbase1 (e_ge_two_K_bound_t hodd P hzp_m (by omega) hx1zp)

/-- Complete `L2 Exit 4` (`u = r₁`, `t ∣ r₁^2 + r₁ + 1`): `(radical n) ^ 82 < n ^ 49`. -/
private theorem l2_exit4_sub_55_92_t
    {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (ht_dvd_h : t ∣ P.s * P.v ^ 2) (ht_sq_ndvd : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1) (ht_dvd_r1 : t ∣ r₁ ^ 2 + r₁ + 1) :
    (radical n) ^ 82 < n ^ 49 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  obtain ⟨⟨_, hq_73, hr2_19⟩, ⟨k, hk3, _, _, hk_eq⟩, h29p, _, hq_2r2⟩ :=
    c2_base_facts_t hodd P hα1 hp224 hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hlt hd1 hd2
  have h2p_q2 : 2 * P.p ≤ q ^ 2 := by omega
  have ht5 : 5 ≤ t := by
    have hto := Nat.odd_iff.mp ht_odd; have ht2 := ht.two_le
    by_contra hlt5; have ht3 : t = 3 := by omega
    rw [ht3] at hr₂_dvd_t; have := Nat.le_of_dvd (by decide) hr₂_dvd_t; omega
  have ⟨c₀, hc₀⟩ := hr₂_dvd_t
  have hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂ := by rw [hc₀, mul_comm]
  have hc₀1 : 1 ≤ c₀ := by
    by_contra h0; have : c₀ = 0 := by omega
    rw [this, zero_mul] at hc₀_eq; nlinarith
  have ht_p1 : t ∣ P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right ht_dvd_h 2
  have hRes6 : P.p ^ 2 < 286 * t ^ 7 :=
    c2_resultant_Res6 hq (by omega) ht5 hlt hk3 hc₀1 hk_eq hd1 hd2 ht_dvd_r1 hc₀_eq ht_p1
  have hqt_r1 : 2 * (q * t) < 3 * r₁ ^ 2 := by
    have hcop : Nat.Coprime q t := (Nat.coprime_primes hq ht).mpr ht_neq.symm
    exact two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd (hcop.mul_dvd_of_dvd_of_dvd hd1 ht_dvd_r1)
  have hp_dvd_q : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := q_ndvd_h_t hodd P hα1 hq_mem he1 hp_dvd_σq
  set S₀ : Finset ℕ := {q, r₁, r₂, t}
  have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw <;> rw [hw]
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_ndvd_h (dvd_trans (dvd_pow_self r₁ (by decide : 2 ≠ 0)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_ndvd⟩
    · exact ⟨ht_mem, hft1, ht_sq_ndvd⟩
  have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t :=
    dB_S0_l2_e4_t P hq hr₁ hr₂ ht hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
      hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd
  have hbase0 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t) < 2 * n := by
    rw [← hdB0_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
  obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  obtain ⟨_, _, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ := master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hxr1 : x = r₁ := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : q ∈ S₀) hp_dvd_q hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
        (by simp [S₀] : r₁ ∈ S₀) (by simp [S₀] : r₂ ∈ S₀) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
    · exact hx
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : t ∈ S₀) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : r₁ ∈ S₀) ht_dvd_r1
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) ht_dvd_h hsat hzA hxz
  rw [hxr1] at hxz
  obtain ⟨hz_m, hz_not0, hz_notV1⟩ := hA0_mem z hzA
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
  by_cases hz1 : P.m.factorization z = 1
  · have hr₁_dvd_z : r₁ ∣ z ^ 2 + z + 1 := by
      rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
    have hr1_z : 2 * r₁ < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hr₁_dvd_z
    by_cases hz_h : z ∣ P.s * P.v ^ 2
    · exact l2_e4_case3_z_S1_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hz_p
        hq_mem he1 hp_dvd_σq hr₁_mem hf₁1 hr₂_mem hf₂1 ht_mem hft1 hz_m hz1
        hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2 hz_not0
        hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hz_h (hz_notV1 hz1)
        hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_r1 hr₁_dvd_z h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z
    · exact l2_e4_case2_z_W1_t hodd hperf P hα1 hq hr₁ hr₂ ht hz_p
        hq_mem he1 hp_dvd_σq hr₁_mem hf₁1 hr₂_mem hf₂1 ht_mem hft1 hz_m hz1
        hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2 hz_not0
        hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hz_h
        hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_r1 hr₁_dvd_z h2p_q2 hq_2r2 hqt_r1 hRes6 hr1_z
  · exact l2_e4_c1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos
      h2p_q2 hq_2r2 hqt_r1 hRes6 hbase0 (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz)

/-! ## Section 4: `L2` Exit 5 (`u ∈ w₁`, `t ∣ u^2 + u + 1`) & Main Theorem -/

/-- Exact `d_B` formula for `S₀ = {q, r₁, r₂, t, u}` in `L2 Exit 5`. -/
private theorem dB_S0_l2_e5_t {n q r₁ r₂ t u : ℕ} (P : OddPerfectParams n)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂) (hu_net : u ≠ t)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2)) :
    (∏ w ∈ ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2 /
        Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 := by
  have h1 : t ∉ ({u} : Finset ℕ) := by simp [hu_net.symm]
  have h2 : r₂ ∉ ({t, u} : Finset ℕ) := by simp [ht_ner2.symm, hu_ner2.symm]
  have h3 : r₁ ∉ ({r₂, t, u} : Finset ℕ) := by simp [ne_of_lt hlt, ht_ner1.symm, hu_ner1.symm]
  have h4 : q ∉ ({r₁, r₂, t, u} : Finset ℕ) := by
    simp [hr₁_neq.symm, hr₂_neq.symm, ht_neq.symm, hu_neq.symm]
  rw [dB_insert_w1_t hq h4 hq_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption),
    dB_insert_w1_t hr₁ h3 hr₁_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption),
    dB_insert_s1_t hr₂ h2 hr₂_h hr₂_sq_nh (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption),
    dB_insert_s1_t ht h1 ht_h ht_sq_nh (by intro w hw; simp at hw; rwa [hw]),
    dB_singleton_w1_t hu hu_nh]
  ring

private theorem l2_e5_tw3_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw3 : P.p * q ≤ 34 * r₂ ^ 2)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (hh : 448 * (r₂ * t) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 71 * 448 ^ 64) * P.p ^ 41 < (2 ^ 8 * 3 ^ 36 * 34 ^ 54 * 225 ^ 64) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 64 * q ^ 70 * r₂ ^ 108 * t ^ 72) ?_
    have hstep := (mul_lt_mul_pow_le_t 64 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 54 (mul_lt_mul_pow_le_t 35 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw3 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 64 * q ^ 70 * r₂ ^ 108 * t ^ 72) * ((c2 ^ 71 * c448 ^ 64) * P.p ^ 41) * (r₁ ^ 16 * u ^ 16) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 8 * (c2 * P.p) ^ 35 * (P.p * q) ^ 54 * (c2 * r₂) ^ 36 * (c448 * (r₂ * t)) ^ 64 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c34 c225 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 35 * (c34 * r₂ ^ 2) ^ 54 * (c3 * t ^ 2) ^ 36 * (c225 * P.p) ^ 64 =
        (P.p ^ 64 * q ^ 70 * r₂ ^ 108 * t ^ 72) * ((c2 ^ 8 * c3 ^ 36 * c34 ^ 54 * c225 ^ 64) * n ^ 8) := by
      intro c2 c3 c34 c225; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (P.p ^ 64 * q ^ 70 * r₂ ^ 108 * t ^ 72) * ((2 ^ 71 * 448 ^ 64) * P.p ^ 41) ≤ (P.p ^ 64 * q ^ 70 * r₂ ^ 108 * t ^ 72) * ((2 ^ 71 * 448 ^ 64) * P.p ^ 41) * (r₁ ^ 16 * u ^ 16) :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.mul_pos (pow_pos hr1_pos 16) (pow_pos hu_pos 16))
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2 448, ← hr 2 3 34 225]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have h1 : 34 ^ 54 * 3 ^ 4 ≤ 15 ^ (4 * 18 + 2) := by
    have h34 : 54 = 3 * 18 := by decide
    rw [h34, pow_mul, pow_add]
    exact Nat.mul_le_mul (pow_le_pow15₀_t (by decide : 34 ^ 3 ≤ 15 ^ 4)) (by decide)
  have h2 : 225 ^ 64 * 3 ^ 32 ≤ 448 ^ 64 := by
    have h64 : 64 = 2 * 32 := by decide
    rw [h64, pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.zero_le _) (by decide : 225 ^ 2 * 3 ≤ 448 ^ 2) 32
  have hre : 2 ^ 8 * 3 ^ 36 * 34 ^ 54 * 225 ^ 64 =
      (2 ^ 8 * (225 ^ 64 * 3 ^ 32)) * (34 ^ 54 * 3 ^ 4) := by
    have h : ∀ a b c d : ℕ, a ^ 8 * b ^ 36 * c ^ 54 * d ^ 64 =
        (a ^ 8 * (d ^ 64 * b ^ 32)) * (c ^ 54 * b ^ 4) := by intro a b c d; ring
    exact h 2 3 34 225
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) h2)
    (le_trans h1 (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw1_xr1_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hq_r1 : 2 * q < 3 * r₁ ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * t ^ 2 * u ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 43) * P.p ^ 41 < (3 ^ 18 * 6 ^ 4 * 32 ^ 16) * n ^ 8 * (P.m / radical P.m) ^ 16 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * t ^ 16 * u ^ 16) ?_
    have hstep := (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 2 (mul_lt_mul_pow_le_t 25 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 4 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) (le_of_lt hq_r1) (Nat.mul_pos (by decide) (pow_pos hr1_pos 2))) hTw1A (Nat.mul_pos (Nat.mul_pos (by decide) hr1_pos) hr2_pos)) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * t ^ 16 * u ^ 16) * ((c2 ^ 43) * P.p ^ 41) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * t ^ 2 * u ^ 4) ^ 4 * (c2 * P.p) ^ 25 * (c2 * q) ^ 2 * (q ^ 2) ^ 16 * (c2 * r₂) ^ 8 * (c2 * t) ^ 8 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c3 c6 c32 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 4 * (q ^ 2) ^ 25 * (c3 * r₁ ^ 2) ^ 2 * (c32 * r₁ * r₂) ^ 16 * (c3 * t ^ 2) ^ 8 * (c3 * u ^ 2) ^ 8 =
        (q ^ 50 * r₁ ^ 20 * r₂ ^ 16 * t ^ 16 * u ^ 16) * ((c3 ^ 18 * c6 ^ 4 * c32 ^ 16) * n ^ 8 * kK ^ 16) := by
      intro c3 c6 c32 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 3 6 32 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 3 ^ 18 * 6 ^ 4 * 32 ^ 16 = (2 ^ 43) * (2 ^ 37 * 3 ^ 18 * 6 ^ 4) := by
    have h : ∀ c2 c3 c6 : ℕ, c3 ^ 18 * c6 ^ 4 * (c2 ^ 5) ^ 16 = (c2 ^ 43) * (c2 ^ 37 * c3 ^ 18 * c6 ^ 4) := by
      intro c2 c3 c6; simp only [← pow_mul]; ring
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32]
    exact h 2 3 6
  have hrest : 2 ^ 37 * 3 ^ 18 * 6 ^ 4 ≤ 15 ^ ((37 + 2) / 3 + (18 + 1) / 2 + 1 * 4) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow2_le_pow15_third_t 37) (pow3_le_pow15_half_t 18)) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 4 ≤ 15 ^ (1 * 4)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw1_e2_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂)
    (hTw1B : q ^ 5 < 5037 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hKu : 2 * u < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 261) * P.p ^ 205 < (2 ^ 40 * 3 ^ 136 * 32 ^ 80 * 5037 ^ 2) * n ^ 40 * (P.m / radical P.m) ^ 128 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 250 * r₁ ^ 80 * r₂ ^ 88 * t ^ 96 * u ^ 112) ?_
    have hstep := (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 48 (mul_lt_mul_pow_le_t 2 (mul_lt_mul_pow_le_t 80 (mul_lt_mul_pow_le_t 125 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 40 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw1A (Nat.mul_pos (Nat.mul_pos (by decide) hr1_pos) hr2_pos)) (le_of_lt hTw1B) (Nat.mul_pos (by decide) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hKu) (lt_trans (Nat.mul_pos (by decide) hu_pos) hKu))
    have hl : ∀ c2 : ℕ, (q ^ 250 * r₁ ^ 80 * r₂ ^ 88 * t ^ 96 * u ^ 112) * ((c2 ^ 261) * P.p ^ 205) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 40 * (c2 * P.p) ^ 125 * (q ^ 2) ^ 80 * (q ^ 5) ^ 2 * (c2 * r₂) ^ 48 * (c2 * t) ^ 56 * (c2 * u) ^ 32 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c32 c5037 kK : ℕ, (c2 * n) ^ 40 * (q ^ 2) ^ 125 * (c32 * r₁ * r₂) ^ 80 * (c5037 * r₂ ^ 4) ^ 2 * (c3 * t ^ 2) ^ 48 * (c3 * u ^ 2) ^ 56 * (c3 * kK ^ 4) ^ 32 =
        (q ^ 250 * r₁ ^ 80 * r₂ ^ 88 * t ^ 96 * u ^ 112) * ((c2 ^ 40 * c3 ^ 136 * c32 ^ 80 * c5037 ^ 2) * n ^ 40 * kK ^ 128) := by
      intro c2 c3 c32 c5037 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 32 5037 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 40 * 3 ^ 136 * 32 ^ 80 * 5037 ^ 2 = (2 ^ 261) * (2 ^ 179 * 3 ^ 136 * 5037 ^ 2) := by
    have h : ∀ c2 c3 c5037 : ℕ, c2 ^ 40 * c3 ^ 136 * (c2 ^ 5) ^ 80 * c5037 ^ 2 = (c2 ^ 261) * (c2 ^ 179 * c3 ^ 136 * c5037 ^ 2) := by
      intro c2 c3 c5037; simp only [← pow_mul]; ring
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32]
    exact h 2 3 5037
  have hrest : 2 ^ 179 * 3 ^ 136 * 5037 ^ 2 ≤ 15 ^ ((179 + 2) / 3 + (136 + 1) / 2 + 4 * 2) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow2_le_pow15_third_t 179) (pow3_le_pow15_half_t 136)) (pow_le_pow15₀_t (k := 4) (by decide) : 5037 ^ 2 ≤ 15 ^ (4 * 2)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw1_zW1_t
    {n q r₁ r₂ t u z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂)
    (hTw1B : q ^ 5 < 5037 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1436) * P.p ^ 1072 < (2 ^ 208 * 3 ^ 780 * 32 ^ 416 * 5037 ^ 13) * n ^ 208 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 1312 * r₁ ^ 416 * r₂ ^ 468 * t ^ 520 * u ^ 624 * z ^ 416) ?_
    have hstep := (mul_lt_mul_pow_le_t 208 (mul_lt_mul_pow_le_t 312 (mul_lt_mul_pow_le_t 260 (mul_lt_mul_pow_le_t 13 (mul_lt_mul_pow_le_t 416 (mul_lt_mul_pow_le_t 656 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 208 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw1A (Nat.mul_pos (Nat.mul_pos (by decide) hr1_pos) hr2_pos)) (le_of_lt hTw1B) (Nat.mul_pos (by decide) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 1312 * r₁ ^ 416 * r₂ ^ 468 * t ^ 520 * u ^ 624 * z ^ 416) * ((c2 ^ 1436) * P.p ^ 1072) * (q) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2)) ^ 208 * (c2 * P.p) ^ 656 * (q ^ 2) ^ 416 * (q ^ 5) ^ 13 * (c2 * r₂) ^ 260 * (c2 * t) ^ 312 * (c2 * u) ^ 208 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c32 c5037 : ℕ, (c2 * n) ^ 208 * (q ^ 2) ^ 656 * (c32 * r₁ * r₂) ^ 416 * (c5037 * r₂ ^ 4) ^ 13 * (c3 * t ^ 2) ^ 260 * (c3 * u ^ 2) ^ 312 * (c3 * z ^ 2) ^ 208 =
        (q ^ 1312 * r₁ ^ 416 * r₂ ^ 468 * t ^ 520 * u ^ 624 * z ^ 416) * ((c2 ^ 208 * c3 ^ 780 * c32 ^ 416 * c5037 ^ 13) * n ^ 208) := by
      intro c2 c3 c32 c5037; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 1312 * r₁ ^ 416 * r₂ ^ 468 * t ^ 520 * u ^ 624 * z ^ 416) * ((2 ^ 1436) * P.p ^ 1072) ≤ (q ^ 1312 * r₁ ^ 416 * r₂ ^ 468 * t ^ 520 * u ^ 624 * z ^ 416) * ((2 ^ 1436) * P.p ^ 1072) * (q) :=
      le_mul_of_one_le_right (Nat.zero_le _) (hq_pos)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 32 5037]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 208 * 3 ^ 780 * 32 ^ 416 * 5037 ^ 13 = (2 ^ 1436) * (2 ^ 852 * 3 ^ 780 * 5037 ^ 13) := by
    have h : ∀ c2 c3 c5037 : ℕ, c2 ^ 208 * c3 ^ 780 * (c2 ^ 5) ^ 416 * c5037 ^ 13 = (c2 ^ 1436) * (c2 ^ 852 * c3 ^ 780 * c5037 ^ 13) := by
      intro c2 c3 c5037; simp only [← pow_mul]; ring
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32]
    exact h 2 3 5037
  have hrest : 2 ^ 852 * 3 ^ 780 * 5037 ^ 13 ≤ 15 ^ ((852 + 2) / 3 + (780 + 1) / 2 + 4 * 13) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow2_le_pow15_third_t 852) (pow3_le_pow15_half_t 780)) (pow_le_pow15₀_t (k := 4) (by decide) : 5037 ^ 13 ≤ 15 ^ (4 * 13)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw1_zS1_t
    {n q r₁ r₂ t u z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂)
    (hTw1B : q ^ 5 < 5037 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hh : 448 * (r₂ * t * z) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 105 * 448 ^ 24) * P.p ^ 41 < (2 ^ 8 * 3 ^ 56 * 32 ^ 16 * 225 ^ 24 * 5037 ^ 10) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 98 * r₁ ^ 16 * r₂ ^ 56 * t ^ 48 * u ^ 32 * z ^ 32) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 10 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 49 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw1A (Nat.mul_pos (Nat.mul_pos (by decide) hr1_pos) hr2_pos)) (le_of_lt hTw1B) (Nat.mul_pos (by decide) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 24 * q ^ 98 * r₁ ^ 16 * r₂ ^ 56 * t ^ 48 * u ^ 32 * z ^ 32) * ((c2 ^ 105 * c448 ^ 24) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z)) ^ 8 * (c2 * P.p) ^ 49 * (q ^ 2) ^ 16 * (q ^ 5) ^ 10 * (c2 * r₂) ^ 24 * (c2 * t) ^ 16 * (c2 * u) ^ 16 * (c448 * (r₂ * t * z)) ^ 24 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c32 c225 c5037 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 49 * (c32 * r₁ * r₂) ^ 16 * (c5037 * r₂ ^ 4) ^ 10 * (c3 * t ^ 2) ^ 24 * (c3 * u ^ 2) ^ 16 * (c3 * z ^ 2) ^ 16 * (c225 * P.p) ^ 24 =
        (P.p ^ 24 * q ^ 98 * r₁ ^ 16 * r₂ ^ 56 * t ^ 48 * u ^ 32 * z ^ 32) * ((c2 ^ 8 * c3 ^ 56 * c32 ^ 16 * c225 ^ 24 * c5037 ^ 10) * n ^ 8) := by
      intro c2 c3 c32 c225 c5037; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 32 225 5037]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 8 * 3 ^ 56 * 32 ^ 16 * 225 ^ 24 * 5037 ^ 10 = (2 ^ 88 * 225 ^ 24) * (3 ^ 56 * 5037 ^ 10) := by
    have h : ∀ c2 c3 c225 c5037 : ℕ, c2 ^ 8 * c3 ^ 56 * (c2 ^ 5) ^ 16 * c225 ^ 24 * c5037 ^ 10 = (c2 ^ 88 * c225 ^ 24) * (c3 ^ 56 * c5037 ^ 10) := by
      intro c2 c3 c225 c5037; simp only [← pow_mul]; ring
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32]
    exact h 2 3 225 5037
  have hrest : 3 ^ 56 * 5037 ^ 10 ≤ 15 ^ ((56 + 1) / 2 + 4 * 10) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 56) (pow_le_pow15₀_t (k := 4) (by decide) : 5037 ^ 10 ≤ 15 ^ (4 * 10)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 24)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_qr2_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hQR2 : q ^ 2 * r₁ ≤ 4 * r₂ ^ 2)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (hh : 448 * (r₂ * t) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 253 * 448 ^ 120) * P.p ^ 103 < (2 ^ 20 * 3 ^ 70 * 4 ^ 192 * 225 ^ 120) * n ^ 20 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 120 * q ^ 366 * r₁ ^ 174 * r₂ ^ 268 * t ^ 140) ?_
    have hstep := (mul_lt_mul_pow_le_t 120 (mul_lt_mul_pow_le_t 70 (mul_lt_mul_pow_le_t 134 (mul_lt_mul_pow_le_t 58 (mul_lt_mul_pow_le_t 183 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 20 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) hQR2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 120 * q ^ 366 * r₁ ^ 174 * r₂ ^ 268 * t ^ 140) * ((c2 ^ 253 * c448 ^ 120) * P.p ^ 103) * (u ^ 40) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 20 * (c2 * P.p) ^ 183 * (q * r₂) ^ 58 * (q ^ 2 * r₁) ^ 134 * (c2 * r₂) ^ 70 * (c448 * (r₂ * t)) ^ 120 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 c225 : ℕ, (c2 * n) ^ 20 * (q ^ 2) ^ 183 * (c4 * r₁ ^ 3) ^ 58 * (c4 * r₂ ^ 2) ^ 134 * (c3 * t ^ 2) ^ 70 * (c225 * P.p) ^ 120 =
        (P.p ^ 120 * q ^ 366 * r₁ ^ 174 * r₂ ^ 268 * t ^ 140) * ((c2 ^ 20 * c3 ^ 70 * c4 ^ 192 * c225 ^ 120) * n ^ 20) := by
      intro c2 c3 c4 c225; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (P.p ^ 120 * q ^ 366 * r₁ ^ 174 * r₂ ^ 268 * t ^ 140) * ((2 ^ 253 * 448 ^ 120) * P.p ^ 103) ≤ (P.p ^ 120 * q ^ 366 * r₁ ^ 174 * r₂ ^ 268 * t ^ 140) * ((2 ^ 253 * 448 ^ 120) * P.p ^ 103) * (u ^ 40) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hu_pos 40)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2 448, ← hr 2 3 4 225]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 20 * 3 ^ 70 * 4 ^ 192 * 225 ^ 120 = (2 ^ 253 * 225 ^ 120) * (2 ^ 151 * 3 ^ 70) := by
    have h : ∀ c2 c3 c225 : ℕ, c2 ^ 20 * c3 ^ 70 * (c2 ^ 2) ^ 192 * c225 ^ 120 = (c2 ^ 253 * c225 ^ 120) * (c2 ^ 151 * c3 ^ 70) := by
      intro c2 c3 c225; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3 225
  have hrest : 2 ^ 151 * 3 ^ 70 ≤ 15 ^ ((151 + 2) / 3 + (70 + 1) / 2) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow2_le_pow15_third_t 151) (pow3_le_pow15_half_t 70))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 120)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1_k_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (hq_2r2 : q < 2 * r₂)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (h2pr1_q2 : 2 * P.p * r₁ < q ^ 2)
    (hh : 448 * (r₂ * t) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 205 * 448 ^ 8) * P.p ^ 193 < (2 ^ 175 * 3 ^ 68 * 4 ^ 67 * 225 ^ 8) * n ^ 32 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8 * q ^ 274 * r₁ ^ 201 * r₂ ^ 143 * t ^ 72 * u ^ 64) ?_
    have hstep := (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 137 (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 67 (mul_lt_mul_pow_le_t 143 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 32 ≠ 0)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt h2pr1_q2) (pow_pos hq_pos 2)) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 8 * q ^ 274 * r₁ ^ 201 * r₂ ^ 143 * t ^ 72 * u ^ 64) * ((c2 ^ 205 * c448 ^ 8) * P.p ^ 193) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 32 * (q) ^ 143 * (q * r₂) ^ 67 * (c2 * r₂) ^ 36 * (c2 * t) ^ 32 * (c2 * P.p * r₁) ^ 137 * (c448 * (r₂ * t)) ^ 8 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 c225 : ℕ, (c2 * n) ^ 32 * (c2 * r₂) ^ 143 * (c4 * r₁ ^ 3) ^ 67 * (c3 * t ^ 2) ^ 36 * (c3 * u ^ 2) ^ 32 * (q ^ 2) ^ 137 * (c225 * P.p) ^ 8 =
        (P.p ^ 8 * q ^ 274 * r₁ ^ 201 * r₂ ^ 143 * t ^ 72 * u ^ 64) * ((c2 ^ 175 * c3 ^ 68 * c4 ^ 67 * c225 ^ 8) * n ^ 32) := by
      intro c2 c3 c4 c225; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 4 225]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 175 * 3 ^ 68 * 4 ^ 67 * 225 ^ 8 = (2 ^ 205 * 225 ^ 8) * (2 ^ 104 * 3 ^ 68) := by
    have h : ∀ c2 c3 c225 : ℕ, c2 ^ 175 * c3 ^ 68 * (c2 ^ 2) ^ 67 * c225 ^ 8 = (c2 ^ 205 * c225 ^ 8) * (c2 ^ 104 * c3 ^ 68) := by
      intro c2 c3 c225; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3 225
  have hrest : 2 ^ 104 * 3 ^ 68 ≤ 15 ^ ((104 + 2) / 3 + (68 + 1) / 2) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow2_le_pow15_third_t 104) (pow3_le_pow15_half_t 68))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 8)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1_t_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1r2_t : 2 * (r₁ * r₂) < 3 * t ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 972) * P.p ^ 1505 < (2 ^ 81 * 3 ^ 684 * 6 ^ 144 * 2876 ^ 112) * n ^ 288 * (P.m / radical P.m) ^ 576 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720) ?_
    have hstep := (mul_lt_mul_pow_le_t 324 (mul_lt_mul_pow_le_t 360 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 81 (mul_lt_mul_pow_le_t 288 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 144 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1r2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720) * ((c2 ^ 972) * P.p ^ 1505) * (r₁ ^ 4 * r₂ ^ 2) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5) ^ 144 * (c2 * P.p) ^ 288 * (P.p) ^ 81 * (P.p ^ 5) ^ 112 * (c2 * t) ^ 360 * (c2 * (r₁ * r₂)) ^ 324 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 144 * (q ^ 2) ^ 288 * (c2 * r₂ ^ 2) ^ 81 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 112 * (c3 * u ^ 2) ^ 360 * (c3 * t ^ 2) ^ 324 =
        (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720) * ((c2 ^ 81 * c3 ^ 684 * c6 ^ 144 * c2876 ^ 112) * n ^ 288 * kK ^ 576) := by
      intro c2 c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720) * ((2 ^ 972) * P.p ^ 1505) ≤ (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720) * ((2 ^ 972) * P.p ^ 1505) * (r₁ ^ 4 * r₂ ^ 2) :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.mul_pos (pow_pos hr1_pos 4) (pow_pos hr2_pos 2))
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 81 * 3 ^ 684 * 6 ^ 144 * 2876 ^ 112 = (2 ^ 81) * (3 ^ 684 * 6 ^ 144 * 2876 ^ 112) := by
    have h : ∀ c2 c3 c6 c2876 : ℕ, c2 ^ 81 * c3 ^ 684 * c6 ^ 144 * c2876 ^ 112 = (c2 ^ 81) * (c3 ^ 684 * c6 ^ 144 * c2876 ^ 112) := by
      intro c2 c3 c6 c2876; ring
    exact h 2 3 6 2876
  have hrest : 3 ^ 684 * 6 ^ 144 * 2876 ^ 112 ≤ 15 ^ ((684 + 1) / 2 + 1 * 144 + 3 * 112) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 684) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 144 ≤ 15 ^ (1 * 144))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 112 ≤ 15 ^ (3 * 112)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1_u_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (hr1t_u : 2 * (r₁ * t) < 3 * u ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 108) * P.p ^ 169 < (2 ^ 8 * 3 ^ 76 * 6 ^ 16 * 2876 ^ 13) * n ^ 32 * (P.m / radical P.m) ^ 64 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 104 * r₂ ^ 68 * t ^ 72 * u ^ 80) ?_
    have hstep := (mul_lt_mul_pow_le_t 40 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 13 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 32 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 16 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt hr1t_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 64 * r₁ ^ 104 * r₂ ^ 68 * t ^ 72 * u ^ 80) * ((c2 ^ 108) * P.p ^ 169) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5) ^ 16 * (c2 * P.p) ^ 32 * (P.p) ^ 8 * (P.p ^ 5) ^ 13 * (c2 * r₂) ^ 36 * (c2 * (r₁ * t)) ^ 40 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 16 * (q ^ 2) ^ 32 * (c2 * r₂ ^ 2) ^ 8 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 13 * (c3 * t ^ 2) ^ 36 * (c3 * u ^ 2) ^ 40 =
        (q ^ 64 * r₁ ^ 104 * r₂ ^ 68 * t ^ 72 * u ^ 80) * ((c2 ^ 8 * c3 ^ 76 * c6 ^ 16 * c2876 ^ 13) * n ^ 32 * kK ^ 64) := by
      intro c2 c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 8 * 3 ^ 76 * 6 ^ 16 * 2876 ^ 13 = (2 ^ 8) * (3 ^ 76 * 6 ^ 16 * 2876 ^ 13) := by
    have h : ∀ c2 c3 c6 c2876 : ℕ, c2 ^ 8 * c3 ^ 76 * c6 ^ 16 * c2876 ^ 13 = (c2 ^ 8) * (c3 ^ 76 * c6 ^ 16 * c2876 ^ 13) := by
      intro c2 c3 c6 c2876; ring
    exact h 2 3 6 2876
  have hrest : 3 ^ 76 * 6 ^ 16 * 2876 ^ 13 ≤ 15 ^ ((76 + 1) / 2 + 1 * 16 + 3 * 13) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 76) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 16 ≤ 15 ^ (1 * 16))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 13 ≤ 15 ^ (3 * 13)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1_V1_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hv1 : r₂ * t * r₁ < P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 36) * P.p ^ 41 < (2 ^ 24 * 3 ^ 28 * 2876 ^ 5) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 20 (mul_lt_mul_pow_le_t 5 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 8 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hv1) (hp_pos))
    have hl : ∀ c2 : ℕ, (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16) * ((c2 ^ 36) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 8 * (c2 * P.p) ^ 8 * (P.p) ^ 16 * (P.p ^ 5) ^ 5 * (c2 * r₂) ^ 20 * (c2 * t) ^ 8 * (r₂ * t * r₁) ^ 24 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 8 * (c2 * r₂ ^ 2) ^ 16 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (c3 * t ^ 2) ^ 20 * (c3 * u ^ 2) ^ 8 * (P.p) ^ 24 =
        (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16) * ((c2 ^ 24 * c3 ^ 28 * c2876 ^ 5) * n ^ 8) := by
      intro c2 c3 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 24 * 3 ^ 28 * 2876 ^ 5 = (2 ^ 24) * (3 ^ 28 * 2876 ^ 5) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 24 * c3 ^ 28 * c2876 ^ 5 = (c2 ^ 24) * (c3 ^ 28 * c2876 ^ 5) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 28 * 2876 ^ 5 ≤ 15 ^ ((28 + 1) / 2 + 3 * 5) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 28) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 5 ≤ 15 ^ (3 * 5)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1sq_e2_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hqr1sq_r2 : 2 * (q * r₁ ^ 2) < 3 * r₂ ^ 2)
    (hKu : 2 * u < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 347) * P.p ^ 205 < (2 ^ 40 * 3 ^ 222 * 4 ^ 84) * n ^ 40 * (P.m / radical P.m) ^ 128 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 250 * r₁ ^ 252 * r₂ ^ 172 * t ^ 96 * u ^ 112) ?_
    have hstep := (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 86 (mul_lt_mul_pow_le_t 56 (mul_lt_mul_pow_le_t 48 (mul_lt_mul_pow_le_t 84 (mul_lt_mul_pow_le_t 125 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 40 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hqr1sq_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hKu) (lt_trans (Nat.mul_pos (by decide) hu_pos) hKu))
    have hl : ∀ c2 : ℕ, (q ^ 250 * r₁ ^ 252 * r₂ ^ 172 * t ^ 96 * u ^ 112) * ((c2 ^ 347) * P.p ^ 205) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 40 * (c2 * P.p) ^ 125 * (q * r₂) ^ 84 * (c2 * r₂) ^ 48 * (c2 * t) ^ 56 * (c2 * (q * r₁ ^ 2)) ^ 86 * (c2 * u) ^ 32 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 kK : ℕ, (c2 * n) ^ 40 * (q ^ 2) ^ 125 * (c4 * r₁ ^ 3) ^ 84 * (c3 * t ^ 2) ^ 48 * (c3 * u ^ 2) ^ 56 * (c3 * r₂ ^ 2) ^ 86 * (c3 * kK ^ 4) ^ 32 =
        (q ^ 250 * r₁ ^ 252 * r₂ ^ 172 * t ^ 96 * u ^ 112) * ((c2 ^ 40 * c3 ^ 222 * c4 ^ 84) * n ^ 40 * kK ^ 128) := by
      intro c2 c3 c4 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 4 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 40 * 3 ^ 222 * 4 ^ 84 = (2 ^ 208) * (3 ^ 222) := by
    have h : ∀ c2 c3 : ℕ, c2 ^ 40 * c3 ^ 222 * (c2 ^ 2) ^ 84 = (c2 ^ 208) * (c3 ^ 222) := by
      intro c2 c3; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3
  have hrest : 3 ^ 222 ≤ 15 ^ ((222 + 1) / 2) := by
    exact (pow3_le_pow15_half_t 222)
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1sq_zW1_t
    {n q r₁ r₂ t u z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hqr1sq_r2 : 2 * (q * r₁ ^ 2) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1891) * P.p ^ 1072 < (2 ^ 208 * 3 ^ 1235 * 4 ^ 442) * n ^ 208 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 1312 * r₁ ^ 1326 * r₂ ^ 910 * t ^ 520 * u ^ 624 * z ^ 416) ?_
    have hstep := (mul_lt_mul_pow_le_t 208 (mul_lt_mul_pow_le_t 455 (mul_lt_mul_pow_le_t 312 (mul_lt_mul_pow_le_t 260 (mul_lt_mul_pow_le_t 442 (mul_lt_mul_pow_le_t 656 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 208 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hqr1sq_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 1312 * r₁ ^ 1326 * r₂ ^ 910 * t ^ 520 * u ^ 624 * z ^ 416) * ((c2 ^ 1891) * P.p ^ 1072) * (q) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2)) ^ 208 * (c2 * P.p) ^ 656 * (q * r₂) ^ 442 * (c2 * r₂) ^ 260 * (c2 * t) ^ 312 * (c2 * (q * r₁ ^ 2)) ^ 455 * (c2 * u) ^ 208 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 : ℕ, (c2 * n) ^ 208 * (q ^ 2) ^ 656 * (c4 * r₁ ^ 3) ^ 442 * (c3 * t ^ 2) ^ 260 * (c3 * u ^ 2) ^ 312 * (c3 * r₂ ^ 2) ^ 455 * (c3 * z ^ 2) ^ 208 =
        (q ^ 1312 * r₁ ^ 1326 * r₂ ^ 910 * t ^ 520 * u ^ 624 * z ^ 416) * ((c2 ^ 208 * c3 ^ 1235 * c4 ^ 442) * n ^ 208) := by
      intro c2 c3 c4; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 1312 * r₁ ^ 1326 * r₂ ^ 910 * t ^ 520 * u ^ 624 * z ^ 416) * ((2 ^ 1891) * P.p ^ 1072) ≤ (q ^ 1312 * r₁ ^ 1326 * r₂ ^ 910 * t ^ 520 * u ^ 624 * z ^ 416) * ((2 ^ 1891) * P.p ^ 1072) * (q) :=
      le_mul_of_one_le_right (Nat.zero_le _) (hq_pos)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 4]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 208 * 3 ^ 1235 * 4 ^ 442 = (2 ^ 1092) * (3 ^ 1235) := by
    have h : ∀ c2 c3 : ℕ, c2 ^ 208 * c3 ^ 1235 * (c2 ^ 2) ^ 442 = (c2 ^ 1092) * (c3 ^ 1235) := by
      intro c2 c3; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3
  have hrest : 3 ^ 1235 ≤ 15 ^ ((1235 + 1) / 2) := by
    exact (pow3_le_pow15_half_t 1235)
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_r1sq_zS1_t
    {n q r₁ r₂ t u z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hqr1sq_r2 : 2 * (q * r₁ ^ 2) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hh : 448 * (r₂ * t * z) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 151 * 448 ^ 24) * P.p ^ 41 < (2 ^ 8 * 3 ^ 102 * 4 ^ 36 * 225 ^ 24) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 98 * r₁ ^ 108 * r₂ ^ 92 * t ^ 48 * u ^ 32 * z ^ 32) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 46 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 49 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hqr1sq_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 24 * q ^ 98 * r₁ ^ 108 * r₂ ^ 92 * t ^ 48 * u ^ 32 * z ^ 32) * ((c2 ^ 151 * c448 ^ 24) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z)) ^ 8 * (c2 * P.p) ^ 49 * (q * r₂) ^ 36 * (c2 * r₂) ^ 24 * (c2 * t) ^ 16 * (c2 * (q * r₁ ^ 2)) ^ 46 * (c2 * u) ^ 16 * (c448 * (r₂ * t * z)) ^ 24 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 c225 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 49 * (c4 * r₁ ^ 3) ^ 36 * (c3 * t ^ 2) ^ 24 * (c3 * u ^ 2) ^ 16 * (c3 * r₂ ^ 2) ^ 46 * (c3 * z ^ 2) ^ 16 * (c225 * P.p) ^ 24 =
        (P.p ^ 24 * q ^ 98 * r₁ ^ 108 * r₂ ^ 92 * t ^ 48 * u ^ 32 * z ^ 32) * ((c2 ^ 8 * c3 ^ 102 * c4 ^ 36 * c225 ^ 24) * n ^ 8) := by
      intro c2 c3 c4 c225; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 4 225]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 8 * 3 ^ 102 * 4 ^ 36 * 225 ^ 24 = (2 ^ 80 * 225 ^ 24) * (3 ^ 102) := by
    have h : ∀ c2 c3 c225 : ℕ, c2 ^ 8 * c3 ^ 102 * (c2 ^ 2) ^ 36 * c225 ^ 24 = (c2 ^ 80 * c225 ^ 24) * (c3 ^ 102) := by
      intro c2 c3 c225; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3 225
  have hrest : 3 ^ 102 ≤ 15 ^ ((102 + 1) / 2) := by
    exact (pow3_le_pow15_half_t 102)
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 24)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zr_e2_t
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hKr1 : 2 * r₁ < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 32) * P.p ^ 41 < (2 ^ 10 * 3 ^ 24 * 2876 ^ 3) * n ^ 8 * (P.m / radical P.m) ^ 32 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16) ?_
    have hstep := (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 3 (mul_lt_mul_pow_le_t 2 (mul_lt_mul_pow_le_t 8 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hKr1) (lt_trans (Nat.mul_pos (by decide) hr1_pos) hKr1))
    have hl : ∀ c2 : ℕ, (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16) * ((c2 ^ 32) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 8 * (c2 * P.p) ^ 8 * (P.p) ^ 2 * (P.p ^ 5) ^ 3 * (c2 * r₂) ^ 8 * (c2 * t) ^ 8 * (c2 * r₁) ^ 8 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 kK : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 8 * (c2 * r₂ ^ 2) ^ 2 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (c3 * t ^ 2) ^ 8 * (c3 * u ^ 2) ^ 8 * (c3 * kK ^ 4) ^ 8 =
        (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16) * ((c2 ^ 10 * c3 ^ 24 * c2876 ^ 3) * n ^ 8 * kK ^ 32) := by
      intro c2 c3 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 10 * 3 ^ 24 * 2876 ^ 3 = (2 ^ 10) * (3 ^ 24 * 2876 ^ 3) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 10 * c3 ^ 24 * c2876 ^ 3 = (c2 ^ 10) * (c3 ^ 24 * c2876 ^ 3) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 24 * 2876 ^ 3 ≤ 15 ^ ((24 + 1) / 2 + 3 * 3) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 24) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 3 ≤ 15 ^ (3 * 3)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zr_W1_u_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 70) * P.p ^ 83 < (2 ^ 5 * 3 ^ 54 * 6 ^ 8 * 2876 ^ 6) * n ^ 16 * (P.m / radical P.m) ^ 32 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 32 * r₁ ^ 48 * r₂ ^ 34 * t ^ 36 * u ^ 40 * zr ^ 32) ?_
    have hstep := (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 20 (mul_lt_mul_pow_le_t 18 (mul_lt_mul_pow_le_t 6 (mul_lt_mul_pow_le_t 5 (mul_lt_mul_pow_le_t 16 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 32 * r₁ ^ 48 * r₂ ^ 34 * t ^ 36 * u ^ 40 * zr ^ 32) * ((c2 ^ 70) * P.p ^ 83) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 4) ^ 8 * (c2 * P.p) ^ 16 * (P.p) ^ 5 * (P.p ^ 5) ^ 6 * (c2 * r₂) ^ 18 * (c2 * t) ^ 20 * (c2 * r₁) ^ 16 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 8 * (q ^ 2) ^ 16 * (c2 * r₂ ^ 2) ^ 5 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 6 * (c3 * t ^ 2) ^ 18 * (c3 * u ^ 2) ^ 20 * (c3 * zr ^ 2) ^ 16 =
        (q ^ 32 * r₁ ^ 48 * r₂ ^ 34 * t ^ 36 * u ^ 40 * zr ^ 32) * ((c2 ^ 5 * c3 ^ 54 * c6 ^ 8 * c2876 ^ 6) * n ^ 16 * kK ^ 32) := by
      intro c2 c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 5 * 3 ^ 54 * 6 ^ 8 * 2876 ^ 6 = (2 ^ 5) * (3 ^ 54 * 6 ^ 8 * 2876 ^ 6) := by
    have h : ∀ c2 c3 c6 c2876 : ℕ, c2 ^ 5 * c3 ^ 54 * c6 ^ 8 * c2876 ^ 6 = (c2 ^ 5) * (c3 ^ 54 * c6 ^ 8 * c2876 ^ 6) := by
      intro c2 c3 c6 c2876; ring
    exact h 2 3 6 2876
  have hrest : 3 ^ 54 * 6 ^ 8 * 2876 ^ 6 ≤ 15 ^ ((54 + 1) / 2 + 1 * 8 + 3 * 6) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 54) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 8 ≤ 15 ^ (1 * 8))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 6 ≤ 15 ^ (3 * 6)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zr_W1_zr_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 136) * P.p ^ 167 < (2 ^ 6 * 3 ^ 104 * 6 ^ 16 * 2876 ^ 13) * n ^ 32 * (P.m / radical P.m) ^ 64 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * t ^ 64 * u ^ 64 * zr ^ 80) ?_
    have hstep := (mul_lt_mul_pow_le_t 40 (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 13 (mul_lt_mul_pow_le_t 6 (mul_lt_mul_pow_le_t 32 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 16 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * t ^ 64 * u ^ 64 * zr ^ 80) * ((c2 ^ 136) * P.p ^ 167) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 5) ^ 16 * (c2 * P.p) ^ 32 * (P.p) ^ 6 * (P.p ^ 5) ^ 13 * (c2 * r₂) ^ 32 * (c2 * t) ^ 32 * (c2 * r₁) ^ 40 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 16 * (q ^ 2) ^ 32 * (c2 * r₂ ^ 2) ^ 6 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 13 * (c3 * t ^ 2) ^ 32 * (c3 * u ^ 2) ^ 32 * (c3 * zr ^ 2) ^ 40 =
        (q ^ 64 * r₁ ^ 104 * r₂ ^ 64 * t ^ 64 * u ^ 64 * zr ^ 80) * ((c2 ^ 6 * c3 ^ 104 * c6 ^ 16 * c2876 ^ 13) * n ^ 32 * kK ^ 64) := by
      intro c2 c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 6 * 3 ^ 104 * 6 ^ 16 * 2876 ^ 13 = (2 ^ 6) * (3 ^ 104 * 6 ^ 16 * 2876 ^ 13) := by
    have h : ∀ c2 c3 c6 c2876 : ℕ, c2 ^ 6 * c3 ^ 104 * c6 ^ 16 * c2876 ^ 13 = (c2 ^ 6) * (c3 ^ 104 * c6 ^ 16 * c2876 ^ 13) := by
      intro c2 c3 c6 c2876; ring
    exact h 2 3 6 2876
  have hrest : 3 ^ 104 * 6 ^ 16 * 2876 ^ 13 ≤ 15 ^ ((104 + 1) / 2 + 1 * 16 + 3 * 13) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 104) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 16 ≤ 15 ^ (1 * 16))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 13 ≤ 15 ^ (3 * 13)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_V1_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hv1 : r₂ * t * zr ^ 2 < P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 104) * P.p ^ 83 < (2 ^ 38 * 3 ^ 88 * 2876 ^ 9) * n ^ 16 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 32 * q ^ 32 * r₁ ^ 72 * r₂ ^ 80 * t ^ 64 * u ^ 32 * zr ^ 80) ?_
    have hstep := (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 40 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 9 (mul_lt_mul_pow_le_t 22 (mul_lt_mul_pow_le_t 16 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 16 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hv1) (hp_pos))
    have hl : ∀ c2 : ℕ, (P.p ^ 32 * q ^ 32 * r₁ ^ 72 * r₂ ^ 80 * t ^ 64 * u ^ 32 * zr ^ 80) * ((c2 ^ 104) * P.p ^ 83) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 16 * (c2 * P.p) ^ 16 * (P.p) ^ 22 * (P.p ^ 5) ^ 9 * (c2 * r₂) ^ 32 * (c2 * t) ^ 16 * (c2 * r₁) ^ 40 * (r₂ * t * zr ^ 2) ^ 32 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 : ℕ, (c2 * n) ^ 16 * (q ^ 2) ^ 16 * (c2 * r₂ ^ 2) ^ 22 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 9 * (c3 * t ^ 2) ^ 32 * (c3 * u ^ 2) ^ 16 * (c3 * zr ^ 2) ^ 40 * (P.p) ^ 32 =
        (P.p ^ 32 * q ^ 32 * r₁ ^ 72 * r₂ ^ 80 * t ^ 64 * u ^ 32 * zr ^ 80) * ((c2 ^ 38 * c3 ^ 88 * c2876 ^ 9) * n ^ 16) := by
      intro c2 c3 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 38 * 3 ^ 88 * 2876 ^ 9 = (2 ^ 38) * (3 ^ 88 * 2876 ^ 9) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 38 * c3 ^ 88 * c2876 ^ 9 = (c2 ^ 38) * (c3 ^ 88 * c2876 ^ 9) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 88 * 2876 ^ 9 ≤ 15 ^ ((88 + 1) / 2 + 3 * 9) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 88) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 9 ≤ 15 ^ (3 * 9)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_k_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (hq_2r2 : q < 2 * r₂)
    (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (h2pzr_q2 : 2 * P.p * zr < q ^ 2)
    (hh : 448 * (r₂ * t * zr) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 661 * 448 ^ 20) * P.p ^ 434 < (2 ^ 389 * 3 ^ 367 * 4 ^ 119 * 225 ^ 20) * n ^ 80 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 20 * q ^ 588 * r₁ ^ 357 * r₂ ^ 309 * t ^ 180 * u ^ 160 * zr ^ 394) ?_
    have hstep := (mul_lt_mul_pow_le_t 20 (mul_lt_mul_pow_le_t 294 (mul_lt_mul_pow_le_t 197 (mul_lt_mul_pow_le_t 80 (mul_lt_mul_pow_le_t 90 (mul_lt_mul_pow_le_t 119 (mul_lt_mul_pow_le_t 309 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 80 ≠ 0)) (le_of_lt hq_2r2) (Nat.mul_pos (by decide) hr2_pos)) hTw2 (Nat.mul_pos (by decide) (pow_pos hr1_pos 3))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt h2pzr_q2) (pow_pos hq_pos 2)) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 20 * q ^ 588 * r₁ ^ 357 * r₂ ^ 309 * t ^ 180 * u ^ 160 * zr ^ 394) * ((c2 ^ 661 * c448 ^ 20) * P.p ^ 434) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 80 * (q) ^ 309 * (q * r₂) ^ 119 * (c2 * r₂) ^ 90 * (c2 * t) ^ 80 * (c2 * r₁) ^ 197 * (c2 * P.p * zr) ^ 294 * (c448 * (r₂ * t * zr)) ^ 20 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c4 c225 : ℕ, (c2 * n) ^ 80 * (c2 * r₂) ^ 309 * (c4 * r₁ ^ 3) ^ 119 * (c3 * t ^ 2) ^ 90 * (c3 * u ^ 2) ^ 80 * (c3 * zr ^ 2) ^ 197 * (q ^ 2) ^ 294 * (c225 * P.p) ^ 20 =
        (P.p ^ 20 * q ^ 588 * r₁ ^ 357 * r₂ ^ 309 * t ^ 180 * u ^ 160 * zr ^ 394) * ((c2 ^ 389 * c3 ^ 367 * c4 ^ 119 * c225 ^ 20) * n ^ 80) := by
      intro c2 c3 c4 c225; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 4 225]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 389 * 3 ^ 367 * 4 ^ 119 * 225 ^ 20 = (2 ^ 627 * 225 ^ 20) * (3 ^ 367) := by
    have h : ∀ c2 c3 c225 : ℕ, c2 ^ 389 * c3 ^ 367 * (c2 ^ 2) ^ 119 * c225 ^ 20 = (c2 ^ 627 * c225 ^ 20) * (c3 ^ 367) := by
      intro c2 c3 c225; simp only [← pow_mul]; ring
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact h 2 3 225
  have hrest : 3 ^ 367 ≤ 15 ^ ((367 + 1) / 2) := by
    exact (pow3_le_pow15_half_t 367)
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 20)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_t_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hr2zr_t : 2 * (r₂ * zr) < 3 * t ^ 2)
    (hh : 448 * (r₂ * t * zr) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 552 * 448 ^ 32) * P.p ^ 657 < (2 ^ 178 * 3 ^ 424 * 225 ^ 32 * 2876 ^ 51) * n ^ 128 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 32 * q ^ 256 * r₁ ^ 408 * r₂ ^ 304 * t ^ 288 * u ^ 256 * zr ^ 304) ?_
    have hstep := (mul_lt_mul_pow_le_t 32 (mul_lt_mul_pow_le_t 144 (mul_lt_mul_pow_le_t 152 (mul_lt_mul_pow_le_t 128 (mul_lt_mul_pow_le_t 51 (mul_lt_mul_pow_le_t 50 (mul_lt_mul_pow_le_t 128 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 128 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hr2zr_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 32 * q ^ 256 * r₁ ^ 408 * r₂ ^ 304 * t ^ 288 * u ^ 256 * zr ^ 304) * ((c2 ^ 552 * c448 ^ 32) * P.p ^ 657) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 128 * (c2 * P.p) ^ 128 * (P.p) ^ 50 * (P.p ^ 5) ^ 51 * (c2 * t) ^ 128 * (c2 * r₁) ^ 152 * (c2 * (r₂ * zr)) ^ 144 * (c448 * (r₂ * t * zr)) ^ 32 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c2876 : ℕ, (c2 * n) ^ 128 * (q ^ 2) ^ 128 * (c2 * r₂ ^ 2) ^ 50 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 51 * (c3 * u ^ 2) ^ 128 * (c3 * zr ^ 2) ^ 152 * (c3 * t ^ 2) ^ 144 * (c225 * P.p) ^ 32 =
        (P.p ^ 32 * q ^ 256 * r₁ ^ 408 * r₂ ^ 304 * t ^ 288 * u ^ 256 * zr ^ 304) * ((c2 ^ 178 * c3 ^ 424 * c225 ^ 32 * c2876 ^ 51) * n ^ 128) := by
      intro c2 c3 c225 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 178 * 3 ^ 424 * 225 ^ 32 * 2876 ^ 51 = (2 ^ 178 * 225 ^ 32) * (3 ^ 424 * 2876 ^ 51) := by
    have h : ∀ c2 c3 c225 c2876 : ℕ, c2 ^ 178 * c3 ^ 424 * c225 ^ 32 * c2876 ^ 51 = (c2 ^ 178 * c225 ^ 32) * (c3 ^ 424 * c2876 ^ 51) := by
      intro c2 c3 c225 c2876; ring
    exact h 2 3 225 2876
  have hrest : 3 ^ 424 * 2876 ^ 51 ≤ 15 ^ ((424 + 1) / 2 + 3 * 51) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 424) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 51 ≤ 15 ^ (3 * 51)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 32)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_u_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (htzr_u : 2 * (t * zr) < 3 * u ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1296) * P.p ^ 1505 < (2 ^ 81 * 3 ^ 1008 * 6 ^ 144 * 2876 ^ 112) * n ^ 288 * (P.m / radical P.m) ^ 576 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720 * zr ^ 648) ?_
    have hstep := (mul_lt_mul_pow_le_t 360 (mul_lt_mul_pow_le_t 324 (mul_lt_mul_pow_le_t 324 (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 81 (mul_lt_mul_pow_le_t 288 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 144 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt htzr_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720 * zr ^ 648) * ((c2 ^ 1296) * P.p ^ 1505) * (r₁ ^ 4 * r₂ ^ 2) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2) ^ 144 * (c2 * P.p) ^ 288 * (P.p) ^ 81 * (P.p ^ 5) ^ 112 * (c2 * r₂) ^ 324 * (c2 * r₁) ^ 324 * (c2 * (t * zr)) ^ 360 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 144 * (q ^ 2) ^ 288 * (c2 * r₂ ^ 2) ^ 81 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 112 * (c3 * t ^ 2) ^ 324 * (c3 * zr ^ 2) ^ 324 * (c3 * u ^ 2) ^ 360 =
        (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720 * zr ^ 648) * ((c2 ^ 81 * c3 ^ 1008 * c6 ^ 144 * c2876 ^ 112) * n ^ 288 * kK ^ 576) := by
      intro c2 c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720 * zr ^ 648) * ((2 ^ 1296) * P.p ^ 1505) ≤ (q ^ 576 * r₁ ^ 896 * r₂ ^ 610 * t ^ 648 * u ^ 720 * zr ^ 648) * ((2 ^ 1296) * P.p ^ 1505) * (r₁ ^ 4 * r₂ ^ 2) :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.mul_pos (pow_pos hr1_pos 4) (pow_pos hr2_pos 2))
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 81 * 3 ^ 1008 * 6 ^ 144 * 2876 ^ 112 = (2 ^ 81) * (3 ^ 1008 * 6 ^ 144 * 2876 ^ 112) := by
    have h : ∀ c2 c3 c6 c2876 : ℕ, c2 ^ 81 * c3 ^ 1008 * c6 ^ 144 * c2876 ^ 112 = (c2 ^ 81) * (c3 ^ 1008 * c6 ^ 144 * c2876 ^ 112) := by
      intro c2 c3 c6 c2876; ring
    exact h 2 3 6 2876
  have hrest : 3 ^ 1008 * 6 ^ 144 * 2876 ^ 112 ≤ 15 ^ ((1008 + 1) / 2 + 1 * 144 + 3 * 112) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 1008) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 144 ≤ 15 ^ (1 * 144))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 112 ≤ 15 ^ (3 * 112)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_e2_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hKu : 2 * u < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1208) * P.p ^ 943 < (2 ^ 184 * 3 ^ 988 * 2876 ^ 71) * n ^ 184 * (P.m / radical P.m) ^ 960 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256) ?_
    have hstep := (mul_lt_mul_pow_le_t 240 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 128 (mul_lt_mul_pow_le_t 304 (mul_lt_mul_pow_le_t 244 (mul_lt_mul_pow_le_t 71 (mul_lt_mul_pow_le_t 220 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 184 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hKu) (lt_trans (Nat.mul_pos (by decide) hu_pos) hKu))
    have hl : ∀ c2 : ℕ, (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256) * ((c2 ^ 1208) * P.p ^ 943) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 184 * (c2 * P.p) ^ 220 * (P.p ^ 5) ^ 71 * (c2 * r₂) ^ 244 * (c2 * t) ^ 304 * (c2 * r₁) ^ 128 * (c2 * (q * r₁ * zr)) ^ 72 * (c2 * u) ^ 240 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 kK : ℕ, (c2 * n) ^ 184 * (q ^ 2) ^ 220 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 71 * (c3 * t ^ 2) ^ 244 * (c3 * u ^ 2) ^ 304 * (c3 * zr ^ 2) ^ 128 * (c3 * r₂ ^ 2) ^ 72 * (c3 * kK ^ 4) ^ 240 =
        (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256) * ((c2 ^ 184 * c3 ^ 988 * c2876 ^ 71) * n ^ 184 * kK ^ 960) := by
      intro c2 c3 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 184 * 3 ^ 988 * 2876 ^ 71 = (2 ^ 184) * (3 ^ 988 * 2876 ^ 71) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 184 * c3 ^ 988 * c2876 ^ 71 = (c2 ^ 184) * (c3 ^ 988 * c2876 ^ 71) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 988 * 2876 ^ 71 ≤ 15 ^ ((988 + 1) / 2 + 3 * 71) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 988) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 71 ≤ 15 ^ (3 * 71)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zW1_u_t
    {n q r₁ r₂ t u zr z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 5103) * P.p ^ 4078 < (3 ^ 4149 * 6 ^ 396 * 2876 ^ 308) * n ^ 792 * (P.m / radical P.m) ^ 1584 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 1908 * r₁ ^ 2464 * r₂ ^ 1880 * t ^ 2178 * u ^ 2772 * zr ^ 1116 * z ^ 1584) ?_
    have hstep := (mul_lt_mul_pow_le_t 792 (mul_lt_mul_pow_le_t 324 (mul_lt_mul_pow_le_t 558 (mul_lt_mul_pow_le_t 1386 (mul_lt_mul_pow_le_t 1089 (mul_lt_mul_pow_le_t 308 (mul_lt_mul_pow_le_t 954 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 396 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 1908 * r₁ ^ 2464 * r₂ ^ 1880 * t ^ 2178 * u ^ 2772 * zr ^ 1116 * z ^ 1584) * ((c2 ^ 5103) * P.p ^ 4078) * (r₁ ^ 2 * r₂) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4) ^ 396 * (c2 * P.p) ^ 954 * (P.p ^ 5) ^ 308 * (c2 * r₂) ^ 1089 * (c2 * t) ^ 1386 * (c2 * r₁) ^ 558 * (c2 * (q * r₁ * zr)) ^ 324 * (c2 * u) ^ 792 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 396 * (q ^ 2) ^ 954 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 308 * (c3 * t ^ 2) ^ 1089 * (c3 * u ^ 2) ^ 1386 * (c3 * zr ^ 2) ^ 558 * (c3 * r₂ ^ 2) ^ 324 * (c3 * z ^ 2) ^ 792 =
        (q ^ 1908 * r₁ ^ 2464 * r₂ ^ 1880 * t ^ 2178 * u ^ 2772 * zr ^ 1116 * z ^ 1584) * ((c3 ^ 4149 * c6 ^ 396 * c2876 ^ 308) * n ^ 792 * kK ^ 1584) := by
      intro c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 1908 * r₁ ^ 2464 * r₂ ^ 1880 * t ^ 2178 * u ^ 2772 * zr ^ 1116 * z ^ 1584) * ((2 ^ 5103) * P.p ^ 4078) ≤ (q ^ 1908 * r₁ ^ 2464 * r₂ ^ 1880 * t ^ 2178 * u ^ 2772 * zr ^ 1116 * z ^ 1584) * ((2 ^ 5103) * P.p ^ 4078) * (r₁ ^ 2 * r₂) :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.mul_pos (pow_pos hr1_pos 2) (hr2_pos))
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 3 ^ 4149 * 6 ^ 396 * 2876 ^ 308 = (1) * (3 ^ 4149 * 6 ^ 396 * 2876 ^ 308) := by
    have h : ∀ c3 c6 c2876 : ℕ, c3 ^ 4149 * c6 ^ 396 * c2876 ^ 308 = (1) * (c3 ^ 4149 * c6 ^ 396 * c2876 ^ 308) := by
      intro c3 c6 c2876; ring
    exact h 3 6 2876
  have hrest : 3 ^ 4149 * 6 ^ 396 * 2876 ^ 308 ≤ 15 ^ ((4149 + 1) / 2 + 1 * 396 + 3 * 308) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 4149) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 396 ≤ 15 ^ (1 * 396))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 308 ≤ 15 ^ (3 * 308)))
  rw [hre]
  exact Nat.mul_le_mul (one_le_pow₀ (by decide : 1 ≤ 2)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zW1_z_e2_t
    {n q r₁ r₂ t u zr z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hKz : 2 * z < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1320) * P.p ^ 943 < (2 ^ 184 * 3 ^ 1100 * 2876 ^ 71) * n ^ 184 * (P.m / radical P.m) ^ 448 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480) ?_
    have hstep := (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 240 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 128 (mul_lt_mul_pow_le_t 304 (mul_lt_mul_pow_le_t 244 (mul_lt_mul_pow_le_t 71 (mul_lt_mul_pow_le_t 220 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 184 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hKz) (lt_trans (Nat.mul_pos (by decide) hz_pos) hKz))
    have hl : ∀ c2 : ℕ, (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480) * ((c2 ^ 1320) * P.p ^ 943) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2)) ^ 184 * (c2 * P.p) ^ 220 * (P.p ^ 5) ^ 71 * (c2 * r₂) ^ 244 * (c2 * t) ^ 304 * (c2 * r₁) ^ 128 * (c2 * (q * r₁ * zr)) ^ 72 * (c2 * u) ^ 240 * (c2 * z) ^ 112 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 kK : ℕ, (c2 * n) ^ 184 * (q ^ 2) ^ 220 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 71 * (c3 * t ^ 2) ^ 244 * (c3 * u ^ 2) ^ 304 * (c3 * zr ^ 2) ^ 128 * (c3 * r₂ ^ 2) ^ 72 * (c3 * z ^ 2) ^ 240 * (c3 * kK ^ 4) ^ 112 =
        (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480) * ((c2 ^ 184 * c3 ^ 1100 * c2876 ^ 71) * n ^ 184 * kK ^ 448) := by
      intro c2 c3 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 184 * 3 ^ 1100 * 2876 ^ 71 = (2 ^ 184) * (3 ^ 1100 * 2876 ^ 71) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 184 * c3 ^ 1100 * c2876 ^ 71 = (c2 ^ 184) * (c3 ^ 1100 * c2876 ^ 71) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 1100 * 2876 ^ 71 ≤ 15 ^ ((1100 + 1) / 2 + 3 * 71) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 1100) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 71 ≤ 15 ^ (3 * 71)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zW1_z_w1_t
    {n q r₁ r₂ t u zr z z2 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z) (hz2_pos : 0 < z2)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hz_z2 : 2 * z < 3 * z2 ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2 ^ 2) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 695) * P.p ^ 451 < (2 ^ 88 * 3 ^ 590 * 2876 ^ 34) * n ^ 88 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 210 * r₁ ^ 272 * r₂ ^ 208 * t ^ 240 * u ^ 306 * zr ^ 124 * z ^ 262 * z2 ^ 176) ?_
    have hstep := (mul_lt_mul_pow_le_t 88 (mul_lt_mul_pow_le_t 131 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 62 (mul_lt_mul_pow_le_t 153 (mul_lt_mul_pow_le_t 120 (mul_lt_mul_pow_le_t 34 (mul_lt_mul_pow_le_t 105 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_z2) (Nat.mul_pos (by decide) (pow_pos hz2_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 210 * r₁ ^ 272 * r₂ ^ 208 * t ^ 240 * u ^ 306 * zr ^ 124 * z ^ 262 * z2 ^ 176) * ((c2 ^ 695) * P.p ^ 451) * (q ^ 2 * r₁ ^ 2 * t * u * z ^ 2) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2 ^ 2)) ^ 88 * (c2 * P.p) ^ 105 * (P.p ^ 5) ^ 34 * (c2 * r₂) ^ 120 * (c2 * t) ^ 153 * (c2 * r₁) ^ 62 * (c2 * (q * r₁ * zr)) ^ 36 * (c2 * u) ^ 131 * (c2 * z) ^ 88 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 105 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 34 * (c3 * t ^ 2) ^ 120 * (c3 * u ^ 2) ^ 153 * (c3 * zr ^ 2) ^ 62 * (c3 * r₂ ^ 2) ^ 36 * (c3 * z ^ 2) ^ 131 * (c3 * z2 ^ 2) ^ 88 =
        (q ^ 210 * r₁ ^ 272 * r₂ ^ 208 * t ^ 240 * u ^ 306 * zr ^ 124 * z ^ 262 * z2 ^ 176) * ((c2 ^ 88 * c3 ^ 590 * c2876 ^ 34) * n ^ 88) := by
      intro c2 c3 c2876; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 210 * r₁ ^ 272 * r₂ ^ 208 * t ^ 240 * u ^ 306 * zr ^ 124 * z ^ 262 * z2 ^ 176) * ((2 ^ 695) * P.p ^ 451) ≤ (q ^ 210 * r₁ ^ 272 * r₂ ^ 208 * t ^ 240 * u ^ 306 * zr ^ 124 * z ^ 262 * z2 ^ 176) * ((2 ^ 695) * P.p ^ 451) * (q ^ 2 * r₁ ^ 2 * t * u * z ^ 2) :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq_pos 2) (pow_pos hr1_pos 2)) ht_pos) hu_pos) (pow_pos hz_pos 2))
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 2 3 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 590 * 2876 ^ 34 = (2 ^ 88) * (3 ^ 590 * 2876 ^ 34) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 88 * c3 ^ 590 * c2876 ^ 34 = (c2 ^ 88) * (c3 ^ 590 * c2876 ^ 34) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 590 * 2876 ^ 34 ≤ 15 ^ ((590 + 1) / 2 + 3 * 34) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 590) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 34 ≤ 15 ^ (3 * 34)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zW1_z_s1_z_t
    {n q r₁ r₂ t u zr z z2 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z) (hz2_pos : 0 < z2)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hz_z2 : 2 * z < 3 * z2 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 5 * z2 ^ 2 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1228) * P.p ^ 943 < (3 ^ 1008 * 6 ^ 92 * 2876 ^ 71) * n ^ 184 * (P.m / radical P.m) ^ 368 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 40) ?_
    have hstep := (mul_lt_mul_pow_le_t 20 (mul_lt_mul_pow_le_t 240 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 128 (mul_lt_mul_pow_le_t 304 (mul_lt_mul_pow_le_t 244 (mul_lt_mul_pow_le_t 71 (mul_lt_mul_pow_le_t 220 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 92 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_z2) (Nat.mul_pos (by decide) (pow_pos hz2_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 40) * ((c2 ^ 1228) * P.p ^ 943) * (z2 ^ 144) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 5 * z2 ^ 2) ^ 92 * (c2 * P.p) ^ 220 * (P.p ^ 5) ^ 71 * (c2 * r₂) ^ 244 * (c2 * t) ^ 304 * (c2 * r₁) ^ 128 * (c2 * (q * r₁ * zr)) ^ 72 * (c2 * u) ^ 240 * (c2 * z) ^ 20 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 92 * (q ^ 2) ^ 220 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 71 * (c3 * t ^ 2) ^ 244 * (c3 * u ^ 2) ^ 304 * (c3 * zr ^ 2) ^ 128 * (c3 * r₂ ^ 2) ^ 72 * (c3 * z ^ 2) ^ 240 * (c3 * z2 ^ 2) ^ 20 =
        (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 40) * ((c3 ^ 1008 * c6 ^ 92 * c2876 ^ 71) * n ^ 184 * kK ^ 368) := by
      intro c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 40) * ((2 ^ 1228) * P.p ^ 943) ≤ (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 40) * ((2 ^ 1228) * P.p ^ 943) * (z2 ^ 144) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_pos 144)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 3 ^ 1008 * 6 ^ 92 * 2876 ^ 71 = (1) * (3 ^ 1008 * 6 ^ 92 * 2876 ^ 71) := by
    have h : ∀ c3 c6 c2876 : ℕ, c3 ^ 1008 * c6 ^ 92 * c2876 ^ 71 = (1) * (c3 ^ 1008 * c6 ^ 92 * c2876 ^ 71) := by
      intro c3 c6 c2876; ring
    exact h 3 6 2876
  have hrest : 3 ^ 1008 * 6 ^ 92 * 2876 ^ 71 ≤ 15 ^ ((1008 + 1) / 2 + 1 * 92 + 3 * 71) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 1008) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 92 ≤ 15 ^ (1 * 92))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 71 ≤ 15 ^ (3 * 71)))
  rw [hre]
  exact Nat.mul_le_mul (one_le_pow₀ (by decide : 1 ≤ 2)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zW1_z_s1_z2_t
    {n q r₁ r₂ t u zr z z2 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z) (hz2_pos : 0 < z2)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hz_z2 : 2 * z < 3 * z2 ^ 2)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 4 * z2 ^ 3 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4)
    : (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 1320) * P.p ^ 943 < (3 ^ 1100 * 6 ^ 92 * 2876 ^ 71) * n ^ 184 * (P.m / radical P.m) ^ 368 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 224) ?_
    have hstep := (mul_lt_mul_pow_le_t 112 (mul_lt_mul_pow_le_t 240 (mul_lt_mul_pow_le_t 72 (mul_lt_mul_pow_le_t 128 (mul_lt_mul_pow_le_t 304 (mul_lt_mul_pow_le_t 244 (mul_lt_mul_pow_le_t 71 (mul_lt_mul_pow_le_t 220 (pow_lt_pow_left₀ hesc (Nat.zero_le _) (by decide : 92 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) (le_of_lt hz_z2) (Nat.mul_pos (by decide) (pow_pos hz2_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 224) * ((c2 ^ 1320) * P.p ^ 943) * (z2 ^ 52) =
        (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 4 * z2 ^ 3) ^ 92 * (c2 * P.p) ^ 220 * (P.p ^ 5) ^ 71 * (c2 * r₂) ^ 244 * (c2 * t) ^ 304 * (c2 * r₁) ^ 128 * (c2 * (q * r₁ * zr)) ^ 72 * (c2 * u) ^ 240 * (c2 * z) ^ 112 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c3 c6 c2876 kK : ℕ, (c6 * n ^ 2 * kK ^ 4) ^ 92 * (q ^ 2) ^ 220 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 71 * (c3 * t ^ 2) ^ 244 * (c3 * u ^ 2) ^ 304 * (c3 * zr ^ 2) ^ 128 * (c3 * r₂ ^ 2) ^ 72 * (c3 * z ^ 2) ^ 240 * (c3 * z2 ^ 2) ^ 112 =
        (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 224) * ((c3 ^ 1100 * c6 ^ 92 * c2876 ^ 71) * n ^ 184 * kK ^ 368) := by
      intro c3 c6 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    have hdrop : (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 224) * ((2 ^ 1320) * P.p ^ 943) ≤ (q ^ 440 * r₁ ^ 568 * r₂ ^ 428 * t ^ 488 * u ^ 608 * zr ^ 256 * z ^ 480 * z2 ^ 224) * ((2 ^ 1320) * P.p ^ 943) * (z2 ^ 52) :=
      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_pos 52)
    refine lt_of_le_of_lt hdrop ?_
    rw [hl 2, ← hr 3 6 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 3 ^ 1100 * 6 ^ 92 * 2876 ^ 71 = (1) * (3 ^ 1100 * 6 ^ 92 * 2876 ^ 71) := by
    have h : ∀ c3 c6 c2876 : ℕ, c3 ^ 1100 * c6 ^ 92 * c2876 ^ 71 = (1) * (c3 ^ 1100 * c6 ^ 92 * c2876 ^ 71) := by
      intro c3 c6 c2876; ring
    exact h 3 6 2876
  have hrest : 3 ^ 1100 * 6 ^ 92 * 2876 ^ 71 ≤ 15 ^ ((1100 + 1) / 2 + 1 * 92 + 3 * 71) := by
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (pow3_le_pow15_half_t 1100) (pow_le_pow15₀_t (k := 1) (by decide) : 6 ^ 92 ≤ 15 ^ (1 * 92))) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 71 ≤ 15 ^ (3 * 71)))
  rw [hre]
  exact Nat.mul_le_mul (one_le_pow₀ (by decide : 1 ≤ 2)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r2_zS1_t
    {n q r₁ r₂ t u zr z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hh : 448 * (r₂ * t * zr * z) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z) < 2 * n)
    : (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 1292 * 448 ^ 296) * P.p ^ 451 < (2 ^ 88 * 3 ^ 1116 * 225 ^ 296 * 2876 ^ 79) * n ^ 88 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 296 * q ^ 352 * r₁ ^ 632 * r₂ ^ 668 * t ^ 568 * u ^ 368 * zr ^ 560 * z ^ 384) ?_
    have hstep := (mul_lt_mul_pow_le_t 296 (mul_lt_mul_pow_le_t 192 (mul_lt_mul_pow_le_t 176 (mul_lt_mul_pow_le_t 280 (mul_lt_mul_pow_le_t 184 (mul_lt_mul_pow_le_t 284 (mul_lt_mul_pow_le_t 79 (mul_lt_mul_pow_le_t 176 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 88 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hqr1zr_r2) (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 296 * q ^ 352 * r₁ ^ 632 * r₂ ^ 668 * t ^ 568 * u ^ 368 * zr ^ 560 * z ^ 384) * ((c2 ^ 1292 * c448 ^ 296) * P.p ^ 451) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z)) ^ 88 * (c2 * P.p) ^ 176 * (P.p ^ 5) ^ 79 * (c2 * r₂) ^ 284 * (c2 * t) ^ 184 * (c2 * r₁) ^ 280 * (c2 * (q * r₁ * zr)) ^ 176 * (c2 * u) ^ 192 * (c448 * (r₂ * t * zr * z)) ^ 296 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c2876 : ℕ, (c2 * n) ^ 88 * (q ^ 2) ^ 176 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 79 * (c3 * t ^ 2) ^ 284 * (c3 * u ^ 2) ^ 184 * (c3 * zr ^ 2) ^ 280 * (c3 * r₂ ^ 2) ^ 176 * (c3 * z ^ 2) ^ 192 * (c225 * P.p) ^ 296 =
        (P.p ^ 296 * q ^ 352 * r₁ ^ 632 * r₂ ^ 668 * t ^ 568 * u ^ 368 * zr ^ 560 * z ^ 384) * ((c2 ^ 88 * c3 ^ 1116 * c225 ^ 296 * c2876 ^ 79) * n ^ 88) := by
      intro c2 c3 c225 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 88 * 3 ^ 1116 * 225 ^ 296 * 2876 ^ 79 = (2 ^ 88 * 225 ^ 296) * (3 ^ 1116 * 2876 ^ 79) := by
    have h : ∀ c2 c3 c225 c2876 : ℕ, c2 ^ 88 * c3 ^ 1116 * c225 ^ 296 * c2876 ^ 79 = (c2 ^ 88 * c225 ^ 296) * (c3 ^ 1116 * c2876 ^ 79) := by
      intro c2 c3 c225 c2876; ring
    exact h 2 3 225 2876
  have hrest : 3 ^ 1116 * 2876 ^ 79 ≤ 15 ^ ((1116 + 1) / 2 + 3 * 79) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 1116) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 79 ≤ 15 ^ (3 * 79)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 296)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r1_e2_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hMR : r₁ ^ 2 < 3 * zr ^ 3)
    (hKu : 2 * u < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 114) * P.p ^ 123 < (2 ^ 35 * 3 ^ 98 * 2876 ^ 8) * n ^ 24 * (P.m / radical P.m) ^ 96 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 30 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 11 (mul_lt_mul_pow_le_t 24 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 24 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hMR) (Nat.mul_pos (by decide) (pow_pos hzr_pos 3))) (le_of_lt hKu) (lt_trans (Nat.mul_pos (by decide) hu_pos) hKu))
    have hl : ∀ c2 : ℕ, (q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24) * ((c2 ^ 114) * P.p ^ 123) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 24 * (c2 * P.p) ^ 24 * (P.p) ^ 11 * (P.p ^ 5) ^ 8 * (c2 * r₂) ^ 30 * (c2 * t) ^ 36 * (r₁ ^ 2) ^ 8 * (c2 * u) ^ 24 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 kK : ℕ, (c2 * n) ^ 24 * (q ^ 2) ^ 24 * (c2 * r₂ ^ 2) ^ 11 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 8 * (c3 * t ^ 2) ^ 30 * (c3 * u ^ 2) ^ 36 * (c3 * zr ^ 3) ^ 8 * (c3 * kK ^ 4) ^ 24 =
        (q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24) * ((c2 ^ 35 * c3 ^ 98 * c2876 ^ 8) * n ^ 24 * kK ^ 96) := by
      intro c2 c3 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 35 * 3 ^ 98 * 2876 ^ 8 = (2 ^ 35) * (3 ^ 98 * 2876 ^ 8) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 35 * c3 ^ 98 * c2876 ^ 8 = (c2 ^ 35) * (c3 ^ 98 * c2876 ^ 8) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 98 * 2876 ^ 8 ≤ 15 ^ ((98 + 1) / 2 + 3 * 8) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 98) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 8 ≤ 15 ^ (3 * 8)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r1_zW1_t
    {n q r₁ r₂ t u zr z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hMR : r₁ ^ 2 < 3 * zr ^ 3)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 114) * P.p ^ 123 < (2 ^ 35 * 3 ^ 98 * 2876 ^ 8) * n ^ 24 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24 * z ^ 48) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 30 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 11 (mul_lt_mul_pow_le_t 24 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 24 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hMR) (Nat.mul_pos (by decide) (pow_pos hzr_pos 3))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24 * z ^ 48) * ((c2 ^ 114) * P.p ^ 123) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2)) ^ 24 * (c2 * P.p) ^ 24 * (P.p) ^ 11 * (P.p ^ 5) ^ 8 * (c2 * r₂) ^ 30 * (c2 * t) ^ 36 * (r₁ ^ 2) ^ 8 * (c2 * u) ^ 24 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 : ℕ, (c2 * n) ^ 24 * (q ^ 2) ^ 24 * (c2 * r₂ ^ 2) ^ 11 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 8 * (c3 * t ^ 2) ^ 30 * (c3 * u ^ 2) ^ 36 * (c3 * zr ^ 3) ^ 8 * (c3 * z ^ 2) ^ 24 =
        (q ^ 48 * r₁ ^ 64 * r₂ ^ 54 * t ^ 60 * u ^ 72 * zr ^ 24 * z ^ 48) * ((c2 ^ 35 * c3 ^ 98 * c2876 ^ 8) * n ^ 24) := by
      intro c2 c3 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 35 * 3 ^ 98 * 2876 ^ 8 = (2 ^ 35) * (3 ^ 98 * 2876 ^ 8) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 35 * c3 ^ 98 * c2876 ^ 8 = (c2 ^ 35) * (c3 ^ 98 * c2876 ^ 8) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 98 * 2876 ^ 8 ≤ 15 ^ ((98 + 1) / 2 + 3 * 8) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 98) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 8 ≤ 15 ^ (3 * 8)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_r1_zS1_t
    {n q r₁ r₂ t u zr z : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hz_pos : 0 < z)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hMR : r₁ ^ 2 < 3 * zr ^ 3)
    (hu_z : 2 * u < 3 * z ^ 2)
    (hh : 448 * (r₂ * t * zr * z) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 126 * 448 ^ 24) * P.p ^ 123 < (2 ^ 49 * 3 ^ 118 * 225 ^ 24 * 2876 ^ 10) * n ^ 24 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 48 * r₁ ^ 80 * r₂ ^ 90 * t ^ 84 * u ^ 72 * zr ^ 48 * z ^ 48) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 36 (mul_lt_mul_pow_le_t 42 (mul_lt_mul_pow_le_t 10 (mul_lt_mul_pow_le_t 25 (mul_lt_mul_pow_le_t 24 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 24 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hMR) (Nat.mul_pos (by decide) (pow_pos hzr_pos 3))) (le_of_lt hu_z) (Nat.mul_pos (by decide) (pow_pos hz_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 24 * q ^ 48 * r₁ ^ 80 * r₂ ^ 90 * t ^ 84 * u ^ 72 * zr ^ 48 * z ^ 48) * ((c2 ^ 126 * c448 ^ 24) * P.p ^ 123) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z)) ^ 24 * (c2 * P.p) ^ 24 * (P.p) ^ 25 * (P.p ^ 5) ^ 10 * (c2 * r₂) ^ 42 * (c2 * t) ^ 36 * (r₁ ^ 2) ^ 16 * (c2 * u) ^ 24 * (c448 * (r₂ * t * zr * z)) ^ 24 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c2876 : ℕ, (c2 * n) ^ 24 * (q ^ 2) ^ 24 * (c2 * r₂ ^ 2) ^ 25 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 10 * (c3 * t ^ 2) ^ 42 * (c3 * u ^ 2) ^ 36 * (c3 * zr ^ 3) ^ 16 * (c3 * z ^ 2) ^ 24 * (c225 * P.p) ^ 24 =
        (P.p ^ 24 * q ^ 48 * r₁ ^ 80 * r₂ ^ 90 * t ^ 84 * u ^ 72 * zr ^ 48 * z ^ 48) * ((c2 ^ 49 * c3 ^ 118 * c225 ^ 24 * c2876 ^ 10) * n ^ 24) := by
      intro c2 c3 c225 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 49 * 3 ^ 118 * 225 ^ 24 * 2876 ^ 10 = (2 ^ 49 * 225 ^ 24) * (3 ^ 118 * 2876 ^ 10) := by
    have h : ∀ c2 c3 c225 c2876 : ℕ, c2 ^ 49 * c3 ^ 118 * c225 ^ 24 * c2876 ^ 10 = (c2 ^ 49 * c225 ^ 24) * (c3 ^ 118 * c2876 ^ 10) := by
      intro c2 c3 c225 c2876; ring
    exact h 2 3 225 2876
  have hrest : 3 ^ 118 * 2876 ^ 10 ≤ 15 ^ ((118 + 1) / 2 + 3 * 10) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 118) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 10 ≤ 15 ^ (3 * 10)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 24)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_e2_t
    {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hKzr : 2 * zr < 3 * (P.m / radical P.m) ^ 4)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 40) * P.p ^ 41 < (2 ^ 10 * 3 ^ 32 * 2876 ^ 3) * n ^ 8 * (P.m / radical P.m) ^ 32 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16) ?_
    have hstep := (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 3 (mul_lt_mul_pow_le_t 2 (mul_lt_mul_pow_le_t 8 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hKzr) (lt_trans (Nat.mul_pos (by decide) hzr_pos) hKzr))
    have hl : ∀ c2 : ℕ, (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16) * ((c2 ^ 40) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 8 * (c2 * P.p) ^ 8 * (P.p) ^ 2 * (P.p ^ 5) ^ 3 * (c2 * r₂) ^ 8 * (c2 * t) ^ 8 * (c2 * r₁) ^ 8 * (c2 * zr) ^ 8 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 kK : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 8 * (c2 * r₂ ^ 2) ^ 2 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (c3 * t ^ 2) ^ 8 * (c3 * u ^ 2) ^ 8 * (c3 * zr ^ 2) ^ 8 * (c3 * kK ^ 4) ^ 8 =
        (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16) * ((c2 ^ 10 * c3 ^ 32 * c2876 ^ 3) * n ^ 8 * kK ^ 32) := by
      intro c2 c3 c2876 kK; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876 (P.m / radical P.m)]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 10 * 3 ^ 32 * 2876 ^ 3 = (2 ^ 10) * (3 ^ 32 * 2876 ^ 3) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 10 * c3 ^ 32 * c2876 ^ 3 = (c2 ^ 10) * (c3 ^ 32 * c2876 ^ 3) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 32 * 2876 ^ 3 ≤ 15 ^ ((32 + 1) / 2 + 3 * 3) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 32) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 3 ≤ 15 ^ (3 * 3)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_zpW1_t
    {n q r₁ r₂ t u zr zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hzr_zp : 2 * zr < 3 * zp ^ 2)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp ^ 2) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hmain : (2 ^ 40) * P.p ^ 41 < (2 ^ 10 * 3 ^ 32 * 2876 ^ 3) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16 * zp ^ 16) ?_
    have hstep := (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 3 (mul_lt_mul_pow_le_t 2 (mul_lt_mul_pow_le_t 8 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hzr_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2)))
    have hl : ∀ c2 : ℕ, (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16 * zp ^ 16) * ((c2 ^ 40) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp ^ 2)) ^ 8 * (c2 * P.p) ^ 8 * (P.p) ^ 2 * (P.p ^ 5) ^ 3 * (c2 * r₂) ^ 8 * (c2 * t) ^ 8 * (c2 * r₁) ^ 8 * (c2 * zr) ^ 8 := by
      intro c2; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c2876 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 8 * (c2 * r₂ ^ 2) ^ 2 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 3 * (c3 * t ^ 2) ^ 8 * (c3 * u ^ 2) ^ 8 * (c3 * zr ^ 2) ^ 8 * (c3 * zp ^ 2) ^ 8 =
        (q ^ 16 * r₁ ^ 24 * r₂ ^ 16 * t ^ 16 * u ^ 16 * zr ^ 16 * zp ^ 16) * ((c2 ^ 10 * c3 ^ 32 * c2876 ^ 3) * n ^ 8) := by
      intro c2 c3 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2, ← hr 2 3 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 10 * 3 ^ 32 * 2876 ^ 3 = (2 ^ 10) * (3 ^ 32 * 2876 ^ 3) := by
    have h : ∀ c2 c3 c2876 : ℕ, c2 ^ 10 * c3 ^ 32 * c2876 ^ 3 = (c2 ^ 10) * (c3 ^ 32 * c2876 ^ 3) := by
      intro c2 c3 c2876; ring
    exact h 2 3 2876
  have hrest : 3 ^ 32 * 2876 ^ 3 ≤ 15 ^ ((32 + 1) / 2 + 3 * 3) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 32) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 3 ≤ 15 ^ (3 * 3)))
  rw [hre]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

private theorem l2_e5_tw2_zs_zpS1_t
    {n q r₁ r₂ t u zr zp : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr1_pos : 0 < r₁) (hr2_pos : 0 < r₂) (ht_pos : 0 < t) (hu_pos : 0 < u) (hzr_pos : 0 < zr) (hzp_pos : 0 < zp)
    (h2p_q2 : 2 * P.p ≤ q ^ 2)
    (hU2 : P.p ≤ 2 * r₂ ^ 2)
    (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2)
    (ht_u : 2 * t < 3 * u ^ 2)
    (hr1_zr : 2 * r₁ < 3 * zr ^ 2)
    (hzr_zp : 2 * zr < 3 * zp ^ 2)
    (hh : 448 * (r₂ * t * zr * zp) ≤ 225 * P.p)
    (hbase : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp) < 2 * n) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hmain : (2 ^ 76 * 448 ^ 24) * P.p ^ 41 < (2 ^ 24 * 3 ^ 68 * 225 ^ 24 * 2876 ^ 5) * n ^ 8 * (P.m / radical P.m) ^ 0 := by
    rw [pow_zero, mul_one]
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16 * zr ^ 48 * zp ^ 32) ?_
    have hstep := (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 24 (mul_lt_mul_pow_le_t 8 (mul_lt_mul_pow_le_t 20 (mul_lt_mul_pow_le_t 5 (mul_lt_mul_pow_le_t 16 (mul_lt_mul_pow_le_t 8 (pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide : 8 ≠ 0)) h2p_q2 (pow_pos hq_pos 2)) hU2 (Nat.mul_pos (by decide) (pow_pos hr2_pos 2))) hU3 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr1_pos 8)) (pow_pos hr2_pos 4))) (le_of_lt hr2_t) (Nat.mul_pos (by decide) (pow_pos ht_pos 2))) (le_of_lt ht_u) (Nat.mul_pos (by decide) (pow_pos hu_pos 2))) (le_of_lt hr1_zr) (Nat.mul_pos (by decide) (pow_pos hzr_pos 2))) (le_of_lt hzr_zp) (Nat.mul_pos (by decide) (pow_pos hzp_pos 2))) hh (Nat.mul_pos (by decide) hp_pos))
    have hl : ∀ c2 c448 : ℕ, (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16 * zr ^ 48 * zp ^ 32) * ((c2 ^ 76 * c448 ^ 24) * P.p ^ 41) =
        (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp)) ^ 8 * (c2 * P.p) ^ 8 * (P.p) ^ 16 * (P.p ^ 5) ^ 5 * (c2 * r₂) ^ 20 * (c2 * t) ^ 8 * (c2 * r₁) ^ 24 * (c2 * zr) ^ 16 * (c448 * (r₂ * t * zr * zp)) ^ 24 := by
      intro c2 c448; simp only [mul_pow, ← pow_mul]; ring
    have hr : ∀ c2 c3 c225 c2876 : ℕ, (c2 * n) ^ 8 * (q ^ 2) ^ 8 * (c2 * r₂ ^ 2) ^ 16 * (c2876 * r₁ ^ 8 * r₂ ^ 4) ^ 5 * (c3 * t ^ 2) ^ 20 * (c3 * u ^ 2) ^ 8 * (c3 * zr ^ 2) ^ 24 * (c3 * zp ^ 2) ^ 16 * (c225 * P.p) ^ 24 =
        (P.p ^ 24 * q ^ 16 * r₁ ^ 40 * r₂ ^ 52 * t ^ 40 * u ^ 16 * zr ^ 48 * zp ^ 32) * ((c2 ^ 24 * c3 ^ 68 * c225 ^ 24 * c2876 ^ 5) * n ^ 8) := by
      intro c2 c3 c225 c2876; simp only [mul_pow, ← pow_mul]; ring
    rw [hl 2 448, ← hr 2 3 225 2876]; exact hstep
  refine rad92_of_p_n_K_t hodd hperf P hα1 (by decide) (by decide) ?_ hmain
  have hre : 2 ^ 24 * 3 ^ 68 * 225 ^ 24 * 2876 ^ 5 = (2 ^ 24 * 225 ^ 24) * (3 ^ 68 * 2876 ^ 5) := by
    have h : ∀ c2 c3 c225 c2876 : ℕ, c2 ^ 24 * c3 ^ 68 * c225 ^ 24 * c2876 ^ 5 = (c2 ^ 24 * c225 ^ 24) * (c3 ^ 68 * c2876 ^ 5) := by
      intro c2 c3 c225 c2876; ring
    exact h 2 3 225 2876
  have hrest : 3 ^ 68 * 2876 ^ 5 ≤ 15 ^ ((68 + 1) / 2 + 3 * 5) := by
    rw [pow_add]
    exact (Nat.mul_le_mul (pow3_le_pow15_half_t 68) (pow_le_pow15₀_t (k := 3) (by decide) : 2876 ^ 5 ≤ 15 ^ (3 * 5)))
  rw [hre]
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) (by decide)) (pow_le_pow_left₀ (Nat.zero_le _) (by decide) 24)) (le_trans hrest (pow_le_pow_right₀ (by decide) (by decide)))

/-- Helper: if prime `x ∈ P.m.primeFactors`, `x ≠ 3`, and `x ∣ q^2 + q + 1 = k * P.p` with `3 ∣ k`,
then `2 * P.p * x < q ^ 2`. -/
private theorem two_mul_p_mul_lt_q_sq_t {n q x k : ℕ} (P : OddPerfectParams n)
    (hq : q.Prime) (hq_odd : Odd q) (hx : x.Prime) (hx_mem : x ∈ P.m.primeFactors)
    (hx_ne3 : x ≠ 3) (h3k : 3 ∣ k) (hk_eq : q ^ 2 + q + 1 = k * P.p) (hx_dvd_q : x ∣ q ^ 2 + q + 1) :
    2 * P.p * x < q ^ 2 := by
  have hx_ndvd_p : ¬ (x ∣ P.p) := fun h ↦
    hx.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hx_mem))
  have hx_dvd_k : x ∣ k := by
    rw [hk_eq] at hx_dvd_q
    exact (hx.coprime_iff_not_dvd.mpr hx_ndvd_p).dvd_of_dvd_mul_right hx_dvd_q
  have h3x_dvd_k : 3 * x ∣ k :=
    ((Nat.coprime_primes Nat.prime_three hx).mpr hx_ne3.symm).mul_dvd_of_dvd_of_dvd h3k hx_dvd_k
  have hk_pos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, zero_mul] at hk_eq; nlinarith
  have h3x_le_k : 3 * x ≤ k := Nat.le_of_dvd hk_pos h3x_dvd_k
  have h2q2 : 2 * (q ^ 2 + q + 1) < 3 * q ^ 2 := two_mul_quad_lt_three_sq_t hq hq_odd
  have h1 : 3 * (P.p * x) ≤ q ^ 2 + q + 1 := by
    calc 3 * (P.p * x) = (3 * x) * P.p := by ring
      _ ≤ k * P.p := Nat.mul_le_mul_right P.p h3x_le_k
      _ = q ^ 2 + q + 1 := hk_eq.symm
  have h2 : 2 * P.p * x = 2 * (P.p * x) := by ring
  omega

/-- Structural handler for `L2 Exit 5` under `Tw1` (`q^2 ≤ 32 * r₁ * r₂ ∧ q^5 < 5037 * r₂^4`). -/
private theorem l2_e5_tw1_case_t {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hf₂1 : P.m.factorization r₂ = 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (hu_mem : u ∈ P.m.primeFactors) (hfu1 : P.m.factorization u = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂) (hu_net : u ≠ t)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1) (ht_dvd_u : t ∣ u ^ 2 + u + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_r1 : 2 * q < 3 * r₁ ^ 2)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2)
    (hTw1A : q ^ 2 ≤ 32 * r₁ * r₂) (hTw1B : q ^ 5 < 5037 * r₂ ^ 4) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw <;> rw [hw]
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self r₁ (by decide : 2 ≠ 0)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, hr₂_sq_nh⟩
    · exact ⟨ht_mem, hft1, ht_sq_nh⟩
    · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self u (by decide : 2 ≠ 0)) h)⟩
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 :=
    dB_S0_l2_e5_t P hq hr₁ hr₂ ht hu hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
      hu_neq hu_ner1 hu_ner2 hu_net hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh hu_nh
  have hbase0 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n := by
    rw [← hdB0_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
  obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  obtain ⟨_, hdB0_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound0, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hx_or : x = r₁ ∨ x = u := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : q ∈ S₀) hp_dvd_q hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
        (by simp [S₀] : r₁ ∈ S₀) (by simp [S₀] : r₂ ∈ S₀) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
    · exact Or.inl hx
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : t ∈ S₀) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : u ∈ S₀) ht_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) ht_h hsat hzA hxz
    · exact Or.inr hx
  rcases hx_or with hxr | hxu
  · have hraw := (hbound0 x z hzA hxz).1
    rw [hxr, hdB0_eq, hdB0_val] at hraw
    have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
    have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * t ^ 2 * u ^ 4 <
        6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 5 * r₂ ^ 2 * t ^ 2 * u ^ 4
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 2 * r₁ := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 2 * r₁ :=
            Nat.mul_le_mul_right r₁ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
    exact l2_e5_tw1_xr1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
      h2p_q2 hq_r1 hTw1A hr2_t ht_u hesc
  · rw [hxu] at hxz
    obtain ⟨hz_m, hz_not0, hz_notV1⟩ := hA0_mem z hzA
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
    have hz_ge1 : 1 ≤ P.m.factorization z :=
      (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
    by_cases hz1 : P.m.factorization z = 1
    · have hu_dvd_z : u ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
      have hu_z : 2 * u < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hu_dvd_z
      set S₁ : Finset ℕ := insert z S₀
      have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
          ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
        intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
        · rw [hw]; exact ⟨hz_m, hz1, hz_notV1 hz1⟩
        · exact hS₀ w hw0
      by_cases hz_h : z ∣ P.s * P.v ^ 2
      · have hr2t_h : r₂ * t ∣ P.s * P.v ^ 2 :=
          ((Nat.coprime_primes hr₂ ht).mpr ht_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_h ht_h
        have hcop : Nat.Coprime (r₂ * t) z :=
          ((Nat.coprime_primes hr₂ hz_p).mpr (fun h ↦ hz_not0 (by simp [S₀, h.symm]))).mul_left
            ((Nat.coprime_primes ht hz_p).mpr (fun h ↦ hz_not0 (by simp [S₀, h.symm])))
        have hh : 448 * (r₂ * t * z) ≤ 225 * P.p :=
          h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2t_h hz_h)
        have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
            q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z := by
          rw [dB_insert_s1_t hz_p hz_not0 hz_h (hz_notV1 hz1) hS₀_p, hdB0_val]; ring
        have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z) < 2 * n := by
          rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
        exact l2_e5_tw1_zS1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hz_p.pos
          h2p_q2 hTw1A hTw1B hr2_t ht_u hu_z hh hbase1
      · have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
            q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2 := by
          rw [dB_insert_w1_t hz_p hz_not0 hz_h hS₀_p, hdB0_val]; ring
        have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2) < 2 * n := by
          rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
        exact l2_e5_tw1_zW1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hz_p.pos
          h2p_q2 hTw1A hTw1B hr2_t ht_u hu_z hbase1
    · exact l2_e5_tw1_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
        h2p_q2 hTw1A hTw1B hr2_t ht_u (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz) hbase0

/-- Structural handler for `L2 Exit 5` (`Tw2`) when `r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1`. -/
private theorem l2_e5_tw2_r1sq_case_t {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime)
    (hr₂_odd : Odd r₂) (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂) (hu_net : u ≠ t)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hS₀ : ∀ w ∈ ({q, r₁, r₂, t, u} : Finset ℕ),
      w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧ ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_sq_r2 : r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 :=
    dB_S0_l2_e5_t P hq hr₁ hr₂ ht hu hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
      hu_neq hu_ner1 hu_ner2 hu_net hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh hu_nh
  have hbase0 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n := by
    rw [← hdB0_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
  have hqr1sq_r2 : 2 * (q * r₁ ^ 2) < 3 * r₂ ^ 2 := by
    have hcop : Nat.Coprime q (r₁ ^ 2) := ((Nat.coprime_primes hq hr₁).mpr hr₁_neq.symm).pow_right 2
    exact two_mul_lt_three_sq_of_dvd_quad_t hr₂ hr₂_odd (hcop.mul_dvd_of_dvd_of_dvd hd2 hr₁_sq_r2)
  obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
  obtain ⟨_, _, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hxu : x = u := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : q ∈ S₀) hp_dvd_q hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
        (by simp [S₀] : r₁ ∈ S₀) (by simp [S₀] : r₂ ∈ S₀) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_sq_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : r₂ ∈ S₀) hr₁_sq_r2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : t ∈ S₀) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : u ∈ S₀) ht_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) ht_h hsat hzA hxz
    · exact hx
  rw [hxu] at hxz
  obtain ⟨hz_m, hz_not0, hz_notV1⟩ := hA0_mem z hzA
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
  by_cases hz1 : P.m.factorization z = 1
  · have hu_dvd_z : u ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
    have hu_z : 2 * u < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hu_dvd_z
    set S₁ : Finset ℕ := insert z S₀
    have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
      · rw [hw]; exact ⟨hz_m, hz1, hz_notV1 hz1⟩
      · exact hS₀ w hw0
    by_cases hz_h : z ∣ P.s * P.v ^ 2
    · have hr2t_h : r₂ * t ∣ P.s * P.v ^ 2 :=
        ((Nat.coprime_primes hr₂ ht).mpr ht_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_h ht_h
      have hcop : Nat.Coprime (r₂ * t) z :=
        ((Nat.coprime_primes hr₂ hz_p).mpr (fun h ↦ hz_not0 (by simp [S₀, h.symm]))).mul_left
          ((Nat.coprime_primes ht hz_p).mpr (fun h ↦ hz_not0 (by simp [S₀, h.symm])))
      have hh : 448 * (r₂ * t * z) ≤ 225 * P.p :=
        h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2t_h hz_h)
      have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z := by
        rw [dB_insert_s1_t hz_p hz_not0 hz_h (hz_notV1 hz1) hS₀_p, hdB0_val]; ring
      have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z) < 2 * n := by
        rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
      exact l2_e5_tw2_r1sq_zS1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hz_p.pos
        h2p_q2 hTw2 hr2_t ht_u hqr1sq_r2 hu_z hh hbase1
    · have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2 := by
        rw [dB_insert_w1_t hz_p hz_not0 hz_h hS₀_p, hdB0_val]; ring
      have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * z ^ 2) < 2 * n := by
        rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
      exact l2_e5_tw2_r1sq_zW1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hz_p.pos
        h2p_q2 hTw2 hr2_t ht_u hqr1sq_r2 hu_z hbase1
  · exact l2_e5_tw2_r1sq_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
      h2p_q2 hTw2 hr2_t ht_u hqr1sq_r2 (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz) hbase0

/-- Structural handler for `L2 Exit 5` (`Tw2 ∧ (SR1 ∨ SR2)`) when `r₁ ∣ zr^2+zr+1, zr ∈ W₁`. -/
private theorem l2_e5_tw2_zr_W1_case_t {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime) (hzr : zr.Prime)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂) (hu_net : u ≠ t)
    (hzr_m : zr ∈ P.m.primeFactors) (hzr1 : P.m.factorization zr = 1)
    (hzr_not0 : zr ∉ ({q, r₁, r₂, t, u} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2)) (hzr_nh : ¬ (zr ∣ P.s * P.v ^ 2))
    (hS₀ : ∀ w ∈ ({q, r₁, r₂, t, u} : Finset ℕ),
      w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧ ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1) (hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2) (hr1_zr : 2 * r₁ < 3 * zr ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  set S₁ : Finset ℕ := insert zr S₀
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
    · rw [hw]; exact ⟨hzr_m, hzr1, fun h ↦ hzr_nh (dvd_trans (dvd_pow_self zr (by decide : 2 ≠ 0)) h)⟩
    · exact hS₀ w hw0
  have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr ^ 2 := by
    rw [dB_insert_w1_t hzr hzr_not0 hzr_nh hS₀_p,
      dB_S0_l2_e5_t P hq hr₁ hr₂ ht hu hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
        hu_neq hu_ner1 hu_ner2 hu_net hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh hu_nh]
    ring
  have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not0 (by simp [S₀, h])
  obtain ⟨_, hdB1_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound1, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
  have hx_or : x = u ∨ x = zr := by
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzA hxz
    · exact Or.inr hx
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : zr ∈ S₁) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : u ∈ S₁) ht_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzA hxz
    · exact Or.inl hx
  have hraw := (hbound1 x z hzA hxz).1
  rw [hdB1_eq, hdB1_val] at hraw
  have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
  rcases hx_or with hxu | hxzr
  · rw [hxu] at hraw
    have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 4 <
        6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 4
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr ^ 2)) ^ 2 * u := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr ^ 2)) ^ 2 * u :=
            Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
    exact l2_e5_tw2_zr_W1_u_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
      h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr hesc
  · rw [hxzr] at hraw
    have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 5 <
        6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 5
          = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr ^ 2)) ^ 2 * zr := by ring
        _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr ^ 2)) ^ 2 * zr :=
            Nat.mul_le_mul_right zr (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
    exact l2_e5_tw2_zr_W1_zr_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
      h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr hesc

/-- Subcase of `zr ∈ S_{s₁}`: `zr ∣ r₂ ^ 2 + r₂ + 1`. -/
private theorem l2_e5_tw2_zr_S1_zr_r2_t {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime) (hzr : zr.Prime)
    (hr₂_odd : Odd r₂) (hr₁_neq : r₁ ≠ q) (hlt : r₁ < r₂)
    (hzr_not0 : zr ∉ ({q, r₁, r₂, t, u} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (ht_h : t ∣ P.s * P.v ^ 2) (hzr_h : zr ∣ P.s * P.v ^ 2)
    (hr2tzr_h : r₂ * t * zr ∣ P.s * P.v ^ 2)
    (hS₁ : ∀ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ),
      w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧ ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hdB1_val : (∏ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2 /
        Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)
    (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1) (hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1)
    (hzr_dvd_r2 : zr ∣ r₂ ^ 2 + r₂ + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2) (hr1_zr : 2 * r₁ < 3 * zr ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  set S₁ : Finset ℕ := insert zr S₀
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n := by
    rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
  have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not0 (by simp [S₀, h])
  have hqr1zr_r2 : 2 * (q * r₁ * zr) < 3 * r₂ ^ 2 := by
    have hc1 : Nat.Coprime q r₁ := (Nat.coprime_primes hq hr₁).mpr hr₁_neq.symm
    have hc2 : Nat.Coprime (q * r₁) zr :=
      ((Nat.coprime_primes hq hzr).mpr (fun h ↦ hzr_not0 (by simp [S₀, h.symm]))).mul_left
        ((Nat.coprime_primes hr₁ hzr).mpr (fun h ↦ hzr_not0 (by simp [S₀, h.symm])))
    exact two_mul_lt_three_sq_of_dvd_quad_t hr₂ hr₂_odd
      (hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hd2 hr₁_dvd_r2) hzr_dvd_r2)
  obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
  obtain ⟨_, _, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
  have hxu : x = u := by
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : r₂ ∈ S₁) hzr_dvd_r2
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁]) hzr_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : zr ∈ S₁) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : u ∈ S₁) ht_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzA hxz
    · exact hx
  rw [hxu] at hxz
  obtain ⟨hz_m, hz_not1, hz_notV1⟩ := hA1_mem z hzA
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
  by_cases hz1 : P.m.factorization z = 1
  · have hu_dvd_z : u ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
    have hu_z : 2 * u < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hu_dvd_z
    set S₂ : Finset ℕ := insert z S₁
    have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw1
      · rw [hw]; exact ⟨hz_m, hz1, hz_notV1 hz1⟩
      · exact hS₁ w hw1
    by_cases hz_h : z ∣ P.s * P.v ^ 2
    · have hcop : Nat.Coprime (r₂ * t * zr) z :=
        (((Nat.coprime_primes hr₂ hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, S₀, h.symm]))).mul_left
          ((Nat.coprime_primes ht hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, S₀, h.symm])))).mul_left
          ((Nat.coprime_primes hzr hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, h.symm])))
      have hh : 448 * (r₂ * t * zr * z) ≤ 225 * P.p :=
        h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tzr_h hz_h)
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z := by
        rw [dB_insert_s1_t hz_p hz_not1 hz_h (hz_notV1 hz1) hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      exact l2_e5_tw2_zs_r2_zS1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
        h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hh hbase2
    · have hS₂_p : ∀ w ∈ S₂, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₂ w hw).1
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 := by
        rw [dB_insert_w1_t hz_p hz_not1 hz_h hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, _, _, _, _, hA2_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₂ hS₂
      obtain ⟨_, hdB2_eq, ⟨x2, hx2_mem, z2, hz2A, hx2z2⟩, hbound2, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₂ hS₂
      have hx2_or : x2 = u ∨ x2 = z := by
        simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx2_mem
        rcases hx2_mem with hx | hx | hx | hx | hx | hx | hx | hx
        · exfalso; rw [hx] at hx2z2
          exact escape_prime_not_p_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : q ∈ S₂) hp_dvd_q hz2A hx2z2
        · exact Or.inr hx
        · exfalso; rw [hx] at hx2z2
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) hzr_dvd_r2
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁]) hzr_h hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₁ ∈ S₂) (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (ne_of_lt hlt) hd1 hd2
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hq_nh hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₂ hS₂
            (by simp [S₂, S₁, S₀] : r₂ ∈ S₂) (by simp [S₂, S₁] : zr ∈ S₂) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₁_nh hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : t ∈ S₂) hr₂_dvd_t
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) hr₂_h hsat hz2A hx2z2
        · exfalso; rw [hx] at hx2z2
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀] : u ∈ S₂) ht_dvd_u
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₂ hS₂ (by simp [S₂, S₁, S₀]) ht_h hsat hz2A hx2z2
        · exact Or.inl hx
      have hraw := (hbound2 x2 z2 hz2A hx2z2).1
      rw [hdB2_eq, hdB2_val] at hraw
      have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
      rcases hx2_or with hx2u | hx2z
      · rw [hx2u] at hraw
        have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4 <
            6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4
              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2)) ^ 2 * u := by ring
            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2)) ^ 2 * u :=
                Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
        exact l2_e5_tw2_zs_r2_zW1_u_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
          h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hesc
      · rw [hx2z] at hx2z2
        obtain ⟨hz2_m, hz2_not2, hz2_notV1⟩ := hA2_mem z2 hz2A
        have hz2_p : z2.Prime := Nat.prime_of_mem_primeFactors hz2_m
        have hz2_odd : Odd z2 := odd_of_mem_m_primeFactors_oc hodd P hz2_m
        have hz2_ge1 : 1 ≤ P.m.factorization z2 :=
          (hz2_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz2_m)
        by_cases hz2_1 : P.m.factorization z2 = 1
        · have hz_dvd_z2 : z ∣ z2 ^ 2 + z2 + 1 := by
            rwa [hz2_1, mul_one, sigma_one_prime_sq_t hz2_p] at hx2z2
          have hz_z2 : 2 * z < 3 * z2 ^ 2 :=
            two_mul_lt_three_sq_of_dvd_quad_t hz2_p hz2_odd hz_dvd_z2
          set S₃ : Finset ℕ := insert z2 S₂
          have hS₃ : ∀ w ∈ S₃, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
              ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
            intro w hw; rcases Finset.mem_insert.mp hw with hw | hw2
            · rw [hw]; exact ⟨hz2_m, hz2_1, hz2_notV1 hz2_1⟩
            · exact hS₂ w hw2
          by_cases hz2_h : z2 ∣ P.s * P.v ^ 2
          · have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
                q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2 := by
              rw [dB_insert_s1_t hz2_p hz2_not2 hz2_h (hz2_notV1 hz2_1) hS₂_p, hdB2_val]; ring
            obtain ⟨_, hdB3_eq, ⟨x3, hx3_mem, z3, hz3A, hx3z3⟩, hbound3, _⟩ :=
              master_unitary_v1_escape_bound hodd hperf P hα1 S₃ hS₃
            have hx3_tri : x3 = u ∨ x3 = z ∨ x3 = z2 := by
              simp only [S₃, S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx3_mem
              rcases hx3_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx
              · exfalso; rw [hx] at hx3z3
                exact escape_prime_not_p_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : q ∈ S₃) hp_dvd_q hz3A hx3z3
              · exact Or.inr (Or.inr hx)
              · exact Or.inr (Or.inl hx)
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) hzr_dvd_r2
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁]) hzr_h hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                  (by simp [S₃, S₂, S₁, S₀] : r₁ ∈ S₃) (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (ne_of_lt hlt) hd1 hd2
                exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hq_nh hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₃ hS₃
                  (by simp [S₃, S₂, S₁, S₀] : r₂ ∈ S₃) (by simp [S₃, S₂, S₁] : zr ∈ S₃) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
                exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₁_nh hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : t ∈ S₃) hr₂_dvd_t
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) hr₂_h hsat hz3A hx3z3
              · exfalso; rw [hx] at hx3z3
                have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀] : u ∈ S₃) ht_dvd_u
                exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₃ hS₃ (by simp [S₃, S₂, S₁, S₀]) ht_h hsat hz3A hx3z3
              · exact Or.inl hx
            have hraw3 := (hbound3 x3 z3 hz3A hx3z3).1
            rw [hdB3_eq, hdB3_val] at hraw3
            rcases hx3_tri with hx3 | hx3 | hx3
            · rw [hx3] at hraw3
              have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4 <
                  6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4
                    ≤ (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 * z ^ 4) * z2 ^ 2 :=
                      le_mul_of_one_le_right (Nat.zero_le _) (pow_pos hz2_p.pos 2)
                  _ = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * u := by ring
                  _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * u :=
                      Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw3
              exact l2_e5_tw2_zs_r2_zW1_u_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
                h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hesc
            · rw [hx3] at hraw3
              have hesc3 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 5 * z2 ^ 2 <
                  6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 5 * z2 ^ 2
                    = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * z := by ring
                  _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * z :=
                      Nat.mul_le_mul_right z (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw3
              exact l2_e5_tw2_zs_r2_zW1_z_s1_z_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos hz2_p.pos
                h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hz_z2 hesc3
            · rw [hx3] at hraw3
              have hesc3 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 4 * z2 ^ 3 <
                  6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
                calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 4 * zr ^ 2 * z ^ 4 * z2 ^ 3
                    = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * z2 := by ring
                  _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2)) ^ 2 * z2 :=
                      Nat.mul_le_mul_right z2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw3
              exact l2_e5_tw2_zs_r2_zW1_z_s1_z2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos hz2_p.pos
                h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hz_z2 hesc3
          · have hdB3_val : (∏ w ∈ S₃, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₃, w) ^ 2) =
                q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2 ^ 2 := by
              rw [dB_insert_w1_t hz2_p hz2_not2 hz2_h hS₂_p, hdB2_val]; ring
            have hbase3 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 * z2 ^ 2) < 2 * n := by
              rw [← hdB3_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₃ hS₃
            exact l2_e5_tw2_zs_r2_zW1_z_w1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos hz2_p.pos
              h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z hz_z2 hbase3
        · exact l2_e5_tw2_zs_r2_zW1_z_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
            h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 hu_z (e_ge_two_K_bound_t hodd P hz2_m (by omega) hx2z2) hbase2
  · exact l2_e5_tw2_zs_r2_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
      h2p_q2 hU3 hr2_t ht_u hr1_zr hqr1zr_r2 (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz) hbase1

/-- Subcase of `zr ∈ S_{s₁}`: `zr ∣ r₁ ^ 2 + r₁ + 1` (mutual reciprocity `r₁ ^ 2 < 3 * zr ^ 3`). -/
private theorem l2_e5_tw2_zr_S1_zr_r1_t {n q r₁ r₂ t u zr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime) (hzr : zr.Prime)
    (hzr_odd : Odd zr) (hr1_17 : 17 ≤ r₁) (hlt : r₁ < r₂)
    (hzr_not0 : zr ∉ ({q, r₁, r₂, t, u} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (ht_h : t ∣ P.s * P.v ^ 2) (hzr_h : zr ∣ P.s * P.v ^ 2)
    (hr2tzr_h : r₂ * t * zr ∣ P.s * P.v ^ 2)
    (hS₁ : ∀ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ),
      w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧ ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (hdB1_val : (∏ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2 /
        Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ insert zr ({q, r₁, r₂, t, u} : Finset ℕ), w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)
    (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1) (hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1)
    (hzr_dvd_r1 : zr ∣ r₁ ^ 2 + r₁ + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  set S₁ : Finset ℕ := insert zr S₀
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n := by
    rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
  have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not0 (by simp [S₀, h])
  have hzr5 : 5 ≤ zr := by
    have hzo := Nat.odd_iff.mp hzr_odd; have hz2 := hzr.two_le
    by_contra hlt5; have hzr3 : zr = 3 := by omega
    rw [hzr3] at hr₁_dvd_zr; have := Nat.le_of_dvd (by decide) hr₁_dvd_zr; omega
  have hMR : r₁ ^ 2 < 3 * zr ^ 3 :=
    phi3_mutual_reciprocity_bound_t hr₁ hzr hzr_odd hzr5 hr₁_dvd_zr hzr_dvd_r1
  obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
  obtain ⟨_, _, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
  have hxu : x = u := by
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hx | hx | hx | hx | hx | hx | hx
    · exfalso; rw [hx] at hxz
      exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : r₁ ∈ S₁) hzr_dvd_r1
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁]) hzr_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
        (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : zr ∈ S₁) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
      exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzA hxz
    · exfalso; rw [hx] at hxz
      have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : u ∈ S₁) ht_dvd_u
      exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzA hxz
    · exact hx
  rw [hxu] at hxz
  obtain ⟨hz_m, hz_not1, hz_notV1⟩ := hA1_mem z hzA
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_m
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_m
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hz_m)
  by_cases hz1 : P.m.factorization z = 1
  · have hu_dvd_z : u ∣ z ^ 2 + z + 1 := by rwa [hz1, mul_one, sigma_one_prime_sq_t hz_p] at hxz
    have hu_z : 2 * u < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hz_p hz_odd hu_dvd_z
    set S₂ : Finset ℕ := insert z S₁
    have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with hw | hw1
      · rw [hw]; exact ⟨hz_m, hz1, hz_notV1 hz1⟩
      · exact hS₁ w hw1
    by_cases hz_h : z ∣ P.s * P.v ^ 2
    · have hcop : Nat.Coprime (r₂ * t * zr) z :=
        (((Nat.coprime_primes hr₂ hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, S₀, h.symm]))).mul_left
          ((Nat.coprime_primes ht hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, S₀, h.symm])))).mul_left
          ((Nat.coprime_primes hzr hz_p).mpr (fun h ↦ hz_not1 (by simp [S₁, h.symm])))
      have hh : 448 * (r₂ * t * zr * z) ≤ 225 * P.p :=
        h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tzr_h hz_h)
      have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z := by
        rw [dB_insert_s1_t hz_p hz_not1 hz_h (hz_notV1 hz1) hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      exact l2_e5_tw2_zs_r1_zS1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
        h2p_q2 hU2 hU3 hr2_t ht_u hMR hu_z hh hbase2
    · have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
          q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2 := by
        rw [dB_insert_w1_t hz_p hz_not1 hz_h hS₁_p, hdB1_val]; ring
      have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * z ^ 2) < 2 * n := by
        rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
      exact l2_e5_tw2_zs_r1_zW1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hz_p.pos
        h2p_q2 hU2 hU3 hr2_t ht_u hMR hu_z hbase2
  · exact l2_e5_tw2_zs_r1_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
      h2p_q2 hU2 hU3 hr2_t ht_u hMR (e_ge_two_K_bound_t hodd P hz_m (by omega) hxz) hbase1

/-- Complete handler for `L2 Exit 5` (`Tw2 ∧ (SR1 ∨ SR2)`) when `r₁ ∣ zr^2+zr+1, zr ∈ S_{s₁}`. -/
private theorem l2_e5_tw2_zr_S1_case_t {n q r₁ r₂ t u zr k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht : t.Prime) (hu : u.Prime) (hzr : zr.Prime)
    (hq_odd : Odd q) (hr₂_odd : Odd r₂) (ht_odd : Odd t) (hu_odd : Odd u) (hzr_odd : Odd zr)
    (hr1_17 : 17 ≤ r₁) (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (hu_neq : u ≠ q) (hu_ner1 : u ≠ r₁) (hu_ner2 : u ≠ r₂) (hu_net : u ≠ t)
    (hzr_m : zr ∈ P.m.primeFactors) (hzr1 : P.m.factorization zr = 1)
    (hzr_not0 : zr ∉ ({q, r₁, r₂, t, u} : Finset ℕ))
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht_sq_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hu_nh : ¬ (u ∣ P.s * P.v ^ 2))
    (hzr_h : zr ∣ P.s * P.v ^ 2) (hzr_sq_nh : ¬ (zr ^ 2 ∣ P.s * P.v ^ 2))
    (hS₀ : ∀ w ∈ ({q, r₁, r₂, t, u} : Finset ℕ),
      w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧ ¬ (w ^ 2 ∣ P.s * P.v ^ 2))
    (h3k : 3 ∣ k) (hk_eq : q ^ 2 + q + 1 = k * P.p) (hp_dvd_q : P.p ∣ q ^ 2 + q + 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1) (hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1)
    (h2p_q2 : 2 * P.p ≤ q ^ 2) (hq_2r2 : q < 2 * r₂) (hTw2 : q * r₂ ≤ 4 * r₁ ^ 3)
    (hU2 : P.p ≤ 2 * r₂ ^ 2) (hU3 : P.p ^ 5 ≤ 2876 * r₁ ^ 8 * r₂ ^ 4)
    (hr2_t : 2 * r₂ < 3 * t ^ 2) (ht_u : 2 * t < 3 * u ^ 2) (hr1_zr : 2 * r₁ < 3 * zr ^ 2) :
    (radical n) ^ 82 < n ^ 49 := by
  set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
  set S₁ : Finset ℕ := insert zr S₀
  have hS₀_p : ∀ w ∈ S₀, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₀ w hw).1
  have hS₁ : ∀ w ∈ S₁, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
      ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
    intro w hw; rcases Finset.mem_insert.mp hw with hw | hw0
    · rw [hw]; exact ⟨hzr_m, hzr1, hzr_sq_nh⟩
    · exact hS₀ w hw0
  have hS₁_p : ∀ w ∈ S₁, w.Prime := fun w hw ↦ Nat.prime_of_mem_primeFactors (hS₁ w hw).1
  have hdB1_val : (∏ w ∈ S₁, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₁, w) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr := by
    rw [dB_insert_s1_t hzr hzr_not0 hzr_h hzr_sq_nh hS₀_p,
      dB_S0_l2_e5_t P hq hr₁ hr₂ ht hu hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
        hu_neq hu_ner1 hu_ner2 hu_net hq_nh hr₁_nh hr₂_h hr₂_sq_nh ht_h ht_sq_nh hu_nh]
    ring
  have hbase1 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr) < 2 * n := by
    rw [← hdB1_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₁ hS₁
  have hzr_ner2 : zr ≠ r₂ := fun h ↦ hzr_not0 (by simp [S₀, h])
  have hzr_net : zr ≠ t := fun h ↦ hzr_not0 (by simp [S₀, h])
  have hr2tzr_h : r₂ * t * zr ∣ P.s * P.v ^ 2 := by
    have hc1 : Nat.Coprime r₂ t := (Nat.coprime_primes hr₂ ht).mpr ht_ner2.symm
    have hc2 : Nat.Coprime (r₂ * t) zr :=
      ((Nat.coprime_primes hr₂ hzr).mpr hzr_ner2.symm).mul_left
        ((Nat.coprime_primes ht hzr).mpr hzr_net.symm)
    exact hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hr₂_h ht_h) hzr_h
  have hh_r2tzr : 448 * (r₂ * t * zr) ≤ 225 * P.p := h_prod_bound_t P hα1 hp224 hr2tzr_h
  obtain ⟨_, _, _, _, _, hA1_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₁ hS₁
  rcases prime_s1_dest_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁]) hzr_h with
    ⟨y, hyS, hzr_y⟩ | hzr_V1 | ⟨zp, hzpA, hzr_zp⟩
  · simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hyS
    rcases hyS with hy | hy | hy | hy | hy | hy
    · exfalso; rw [hy] at hzr_y
      exact hzr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_refl zr) (zr + 1))).mp
        (by rw [show zr * (zr + 1) + 1 = zr ^ 2 + zr + 1 by ring]; exact hzr_y))
    · rw [hy] at hzr_y
      have hzr_ne3 : zr ≠ 3 := by
        intro h3; rw [h3] at hr₁_dvd_zr; have := Nat.le_of_dvd (by decide) hr₁_dvd_zr; omega
      have h2pzr_q2 : 2 * P.p * zr < q ^ 2 :=
        two_mul_p_mul_lt_q_sq_t P hq hq_odd hzr hzr_m hzr_ne3 h3k hk_eq hzr_y
      exact l2_e5_tw2_zs_k_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
        hq_2r2 hTw2 hr2_t ht_u hr1_zr h2pzr_q2 hh_r2tzr hbase1
    · rw [hy] at hzr_y
      exact l2_e5_tw2_zr_S1_zr_r1_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hu hzr
        hzr_odd hr1_17 hlt hzr_not0 hq_nh hr₁_nh hr₂_h ht_h hzr_h hr2tzr_h
        hS₁ hdB1_val hp_dvd_q hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_u hr₁_dvd_zr hzr_y
        h2p_q2 hU2 hU3 hr2_t ht_u
    · rw [hy] at hzr_y
      exact l2_e5_tw2_zr_S1_zr_r2_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hu hzr
        hr₂_odd hr₁_neq hlt hzr_not0 hq_nh hr₁_nh hr₂_h ht_h hzr_h hr2tzr_h
        hS₁ hdB1_val hp_dvd_q hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_u hr₁_dvd_zr hzr_y
        h2p_q2 hU3 hr2_t ht_u hr1_zr
    · rw [hy] at hzr_y
      have hr2zr_t : 2 * (r₂ * zr) < 3 * t ^ 2 :=
        two_mul_lt_three_sq_of_dvd_quad_t ht ht_odd
          (((Nat.coprime_primes hr₂ hzr).mpr hzr_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_dvd_t hzr_y)
      exact l2_e5_tw2_zs_t_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
        h2p_q2 hU2 hU3 ht_u hr1_zr hr2zr_t hh_r2tzr hbase1
    · rw [hy] at hzr_y
      have htzr_u : 2 * (t * zr) < 3 * u ^ 2 :=
        two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd
          (((Nat.coprime_primes ht hzr).mpr hzr_net.symm).mul_dvd_of_dvd_of_dvd ht_dvd_u hzr_y)
      obtain ⟨_, hdB1_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound1, _⟩ :=
        master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
      have hxu : x = u := by
        simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with hx | hx | hx | hx | hx | hx | hx
        · exfalso; rw [hx] at hxz
          exact escape_prime_not_p_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : q ∈ S₁) hp_dvd_q hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : u ∈ S₁) hzr_y
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁]) hzr_h hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
            (by simp [S₁, S₀] : r₁ ∈ S₁) (by simp [S₁, S₀] : r₂ ∈ S₁) (ne_of_lt hlt) hd1 hd2
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hq_nh hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₁ hS₁
            (by simp [S₁, S₀] : r₂ ∈ S₁) (by simp [S₁] : zr ∈ S₁) hzr_ner2.symm hr₁_dvd_r2 hr₁_dvd_zr
          exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₁_nh hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : t ∈ S₁) hr₂_dvd_t
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) hr₂_h hsat hzA hxz
        · exfalso; rw [hx] at hxz
          have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀] : u ∈ S₁) ht_dvd_u
          exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₁ hS₁ (by simp [S₁, S₀]) ht_h hsat hzA hxz
        · exact hx
      have hraw := (hbound1 x z hzA hxz).1
      rw [hxu, hdB1_eq, hdB1_val] at hraw
      have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
      have hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2 <
          6 * n ^ 2 * (P.m / radical P.m) ^ 4 := lt_of_le_of_lt (by
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 * zr ^ 2
            = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 2 * u := by ring
          _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr)) ^ 2 * u :=
              Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)) hraw
      exact l2_e5_tw2_zs_u_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
        h2p_q2 hU2 hU3 hr2_t hr1_zr htzr_u hesc
  · -- `zr ∣ σ(V₁^2) ⇒ r₂ * t * zr ^ 2 < P.p`
    have hlt_v1 : (r₂ * t * zr) * σ 1 ((∏ w ∈ P.m.primeFactors.filter
        (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) < P.p := by
      refine v1_sigma_lt_p_t hodd hperf P hα1
        (Nat.mul_pos (Nat.mul_pos hr₂.pos ht.pos) hzr.pos) hr2tzr_h ?_
      intro w hw hwd
      have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
      have hw2 := (Finset.mem_filter.mp hw).2.2
      rcases hw_p.dvd_mul.mp hwd with h1 | h3
      · rcases hw_p.dvd_mul.mp h1 with h1a | h1b
        · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1a] at hw2; exact hr₂_sq_nh hw2
        · rw [(Nat.prime_dvd_prime_iff_eq hw_p ht).mp h1b] at hw2; exact ht_sq_nh hw2
      · rw [(Nat.prime_dvd_prime_iff_eq hw_p hzr).mp h3] at hw2; exact hzr_sq_nh hw2
    have hσ_pos : 0 < σ 1 ((∏ w ∈ P.m.primeFactors.filter
        (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
      rw [sigma_prod_sq_primes_t (fun w hw ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1)]
      exact Finset.prod_pos fun w _ ↦ by positivity
    have hv1 : r₂ * t * zr ^ 2 < P.p := by
      calc r₂ * t * zr ^ 2 = (r₂ * t * zr) * zr := by ring
        _ ≤ (r₂ * t * zr) * σ 1 ((∏ w ∈ P.m.primeFactors.filter
              (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.le_of_dvd hσ_pos hzr_V1)
        _ < P.p := hlt_v1
    exact l2_e5_tw2_zs_V1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
      h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr hv1 hbase1
  · -- `zr ∣ σ(zp ^ (2 e_{zp}))` with `zp ∈ A₁`
    obtain ⟨hzp_m, hzp_not1, hzp_notV1⟩ := hA1_mem zp hzpA
    have hzp_p : zp.Prime := Nat.prime_of_mem_primeFactors hzp_m
    have hzp_odd : Odd zp := odd_of_mem_m_primeFactors_oc hodd P hzp_m
    have hzp_ge1 : 1 ≤ P.m.factorization zp :=
      (hzp_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzp_m)
    by_cases hzp1 : P.m.factorization zp = 1
    · have hzr_dvd_zp : zr ∣ zp ^ 2 + zp + 1 := by
        rwa [hzp1, mul_one, sigma_one_prime_sq_t hzp_p] at hzr_zp
      have hzr_zp : 2 * zr < 3 * zp ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hzp_p hzp_odd hzr_dvd_zp
      set S₂ : Finset ℕ := insert zp S₁
      have hS₂ : ∀ w ∈ S₂, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
          ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
        intro w hw; rcases Finset.mem_insert.mp hw with hw | hw1
        · rw [hw]; exact ⟨hzp_m, hzp1, hzp_notV1 hzp1⟩
        · exact hS₁ w hw1
      by_cases hzp_h : zp ∣ P.s * P.v ^ 2
      · have hcop : Nat.Coprime (r₂ * t * zr) zp :=
          (((Nat.coprime_primes hr₂ hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, S₀, h.symm]))).mul_left
            ((Nat.coprime_primes ht hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, S₀, h.symm])))).mul_left
            ((Nat.coprime_primes hzr hzp_p).mpr (fun h ↦ hzp_not1 (by simp [S₁, h.symm])))
        have hh : 448 * (r₂ * t * zr * zp) ≤ 225 * P.p :=
          h_prod_bound_t P hα1 hp224 (hcop.mul_dvd_of_dvd_of_dvd hr2tzr_h hzp_h)
        have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
            q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp := by
          rw [dB_insert_s1_t hzp_p hzp_not1 hzp_h (hzp_notV1 hzp1) hS₁_p, hdB1_val]; ring
        have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp) < 2 * n := by
          rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
        exact l2_e5_tw2_zs_zpS1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hzp_p.pos
          h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr hzr_zp hh hbase2
      · have hdB2_val : (∏ w ∈ S₂, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₂, w) ^ 2) =
            q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp ^ 2 := by
          rw [dB_insert_w1_t hzp_p hzp_not1 hzp_h hS₁_p, hdB1_val]; ring
        have hbase2 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 * zr * zp ^ 2) < 2 * n := by
          rw [← hdB2_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₂ hS₂
        exact l2_e5_tw2_zs_zpW1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos hzp_p.pos
          h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr hzr_zp hbase2
    · exact l2_e5_tw2_zs_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos hzr.pos
        h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr (e_ge_two_K_bound_t hodd P hzp_m (by omega) hzr_zp) hbase1

/-- **Main Exported Theorem 2 (`|L| = 2`, `L = [r₂, t]`, `r₁ ∣ r₂^2 + r₂ + 1`, Exit 4 or Exit 5)**:
Unconditional world-record radical bound `(radical n) ^ 82 < n ^ 49`. -/
theorem odd_perfect_case_C2_C_tight_L2_sub_49_82
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (ht_dvd_h : t ∣ P.s * P.v ^ 2) (ht_sq_ndvd : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1)
    (hu_exit : u = r₁ ∨
      (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2))) :
    (radical n) ^ 82 < n ^ 49 := by
  rcases hu_exit with hu_eq | ⟨hu_mem, hfu1, hu_neq, hu_ner1, hu_ner2, hu_net, hu_nh⟩
  · -- Exit 4 (`u = r₁`)
    rw [hu_eq] at ht_dvd_u
    exact l2_exit4_sub_55_92_t hodd hperf P hα1 hp224 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
      hr₂_dvd_h hr₂_sq_ndvd hr₁_ndvd_h hr₁_dvd_r2
      ht_mem hft1 ht_neq ht_ner1 ht_ner2 ht_dvd_h ht_sq_ndvd hr₂_dvd_t ht_dvd_u
  · -- Exit 5 (`u ∈ w₁`, distinct from `q, r₁, r₂, t`)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hr₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
    have hr₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
    have ht : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have hu : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
    have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
    have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
    have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
    have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
    obtain ⟨⟨hr1_17, hq_73, _⟩, ⟨k, hk3, h3k, _, hk_eq⟩, h29p, hp_lt_2r2sq, hq_2r2⟩ :=
      c2_base_facts_t hodd P hα1 hp224 hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hlt hd1 hd2
    have h2p_q2 : 2 * P.p ≤ q ^ 2 := by omega
    have hq_r1 : 2 * q < 3 * r₁ ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hr₁ hr₁_odd hd1
    have hr2_t : 2 * r₂ < 3 * t ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t ht ht_odd hr₂_dvd_t
    have ht_u : 2 * t < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd ht_dvd_u
    have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := q_ndvd_h_t hodd P hα1 hq_mem he1 hp_dvd_σq
    have hp_dvd_q : P.p ∣ q ^ 2 + q + 1 := by
      rwa [he1, mul_one, sigma_one_prime_sq_t hq] at hp_dvd_σq
    have hr₂_p1 : r₂ ∣ P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_dvd_h 2
    have hr2t_h : r₂ * t ∣ P.s * P.v ^ 2 :=
      ((Nat.coprime_primes hr₂ ht).mpr ht_ner2.symm).mul_dvd_of_dvd_of_dvd hr₂_dvd_h ht_dvd_h
    have hh_r2t : 448 * (r₂ * t) ≤ 225 * P.p := h_prod_bound_t P hα1 hp224 hr2t_h
    set S₀ : Finset ℕ := {q, r₁, r₂, t, u}
    have hS₀ : ∀ w ∈ S₀, w ∈ P.m.primeFactors ∧ P.m.factorization w = 1 ∧
        ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
      intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw | hw | hw <;> rw [hw]
      · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_ndvd_h (dvd_trans (dvd_pow_self r₁ (by decide : 2 ≠ 0)) h)⟩
      · exact ⟨hr₂_mem, hf₂1, hr₂_sq_ndvd⟩
      · exact ⟨ht_mem, hft1, ht_sq_ndvd⟩
      · exact ⟨hu_mem, hfu1, fun h ↦ hu_nh (dvd_trans (dvd_pow_self u (by decide : 2 ≠ 0)) h)⟩
    have hdB0_val : (∏ w ∈ S₀, w) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ w ∈ S₀, w) ^ 2) =
        q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2 :=
      dB_S0_l2_e5_t P hq hr₁ hr₂ ht hu hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2
        hu_neq hu_ner1 hu_ner2 hu_net hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hu_nh
    have hbase0 : P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2) < 2 * n := by
      rw [← hdB0_val]; exact unitary_base_n_bound_t hodd hperf P hα1 S₀ hS₀
    -- Split via `twin_root_disjunction_combined_t`
    have ⟨a₁, ha1⟩ := hd1
    have ha1' : r₁ ^ 2 + r₁ + 1 = a₁ * q := by rw [ha1, mul_comm]
    rcases twin_root_disjunction_combined_t hq hq_odd hr₁_odd hr₂_odd (by omega) (by omega) hlt
        hk3 hk_eq ha1' hd2 hr₂_p1 with ⟨hTw1A, hTw1B⟩ | hTw2 | hTw3
    · exact l2_e5_tw1_case_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hu
        hq_mem he1 hp_dvd_q hr₁_mem hf₁1 hr₂_mem hf₂1 ht_mem hft1 hu_mem hfu1
        hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2 hu_neq hu_ner1 hu_ner2 hu_net
        hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hu_nh
        hd1 hd2 hr₂_dvd_t ht_dvd_u h2p_q2 hq_r1 hr2_t ht_u hTw1A hTw1B
    · -- `Tw2`: split via `c2_super_rigidity_clean_t`
      have hSR_or_QR2 : (q ^ 3 ≤ 33 * r₁ ^ 4 ∨ q ^ 3 * r₁ ^ 2 ≤ 48 * r₂ ^ 4) ∨
          q ^ 2 * r₁ ≤ 4 * r₂ ^ 2 := by
        rcases c2_super_rigidity_clean_t hq hr₁ hr₁_neq hr1_17 hlt hd1 hd2 hr₁_dvd_r2 with
          h1 | ⟨h2, _⟩ | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      rcases hSR_or_QR2 with hSR12 | hQR2
      · -- Unified `SR1 ∨ SR2`
        obtain ⟨_, hU2, hU3⟩ := tw2_sr12_unified_bounds_t P.hp_prime.pos hq.pos hr₁.pos hr₂.pos
          h29p hp_lt_2r2sq hTw2 hSR12
        have he_u_of_r1sat : r₁ ^ 2 ∣ σ 1 (((∏ w ∈ S₀, w) * ∏ w ∈ P.m.primeFactors.filter
            (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) →
            P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5 < 6 * n ^ 2 * (P.m / radical P.m) ^ 4 := by
          intro hr1_sat
          obtain ⟨_, hdB0_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound0, _⟩ :=
            master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
          have hxu : x = u := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
            rcases hx_mem with hx | hx | hx | hx | hx | hx
            · exfalso; rw [hx] at hxz
              exact escape_prime_not_p_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : q ∈ S₀) hp_dvd_q hzA hxz
            · exfalso; rw [hx] at hxz
              have hsat := sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
                (by simp [S₀] : r₁ ∈ S₀) (by simp [S₀] : r₂ ∈ S₀) (ne_of_lt hlt) hd1 hd2
              exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hq_nh hsat hzA hxz
            · exfalso; rw [hx] at hxz
              exact escape_prime_not_sat_w1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_ndvd_h hr1_sat hzA hxz
            · exfalso; rw [hx] at hxz
              have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : t ∈ S₀) hr₂_dvd_t
              exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₂_dvd_h hsat hzA hxz
            · exfalso; rw [hx] at hxz
              have hsat := dvd_sigma_B_of_mem_S0_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀] : u ∈ S₀) ht_dvd_u
              exact escape_prime_not_sat_s1_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) ht_dvd_h hsat hzA hxz
            · exact hx
          have hraw := (hbound0 x z hzA hxz).1
          rw [hxu, hdB0_eq, hdB0_val] at hraw
          have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := p_sq_le_p_mul_succ_t P.p
          refine lt_of_le_of_lt ?_ hraw
          calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 * u ^ 5
              = (P.p ^ 2 * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 2 * u := by ring
            _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ * t * u ^ 2)) ^ 2 * u :=
                Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
        obtain ⟨_, _, _, _, _, hA0_mem⟩ := unitary_v1_sigma_eq_t hodd hperf P hα1 S₀ hS₀
        rcases prime_second_factor_dest_t hodd hperf P hα1 S₀ hS₀ (by simp [S₀]) hr₁_ndvd_h
            (by simp [S₀] : r₂ ∈ S₀) with hr1_sq | ⟨y, hyS, hy_ner2, hr1_y⟩ | hr1_V1 | ⟨zr, hzrA, hr1_zr⟩
        · exact l2_e5_tw2_r1sq_case_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hu
            hr₂_odd hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2 hu_neq hu_ner1 hu_ner2 hu_net
            hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hu_nh
            hS₀ hp_dvd_q hd1 hd2 hr1_sq hr₂_dvd_t ht_dvd_u h2p_q2 hTw2 hr2_t ht_u
        · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hyS
          rcases hyS with hy | hy | hy | hy | hy
          · rw [hy] at hr1_y
            have h2pr1_q2 : 2 * P.p * r₁ < q ^ 2 :=
              two_mul_p_mul_lt_q_sq_t P hq hq_odd hr₁ hr₁_mem (by omega) h3k hk_eq hr1_y
            exact l2_e5_tw2_r1_k_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
              hq_2r2 hTw2 hr2_t ht_u h2pr1_q2 hh_r2t hbase0
          · exfalso; rw [hy] at hr1_y
            exact hr₁.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_refl r₁) (r₁ + 1))).mp
              (by rw [show r₁ * (r₁ + 1) + 1 = r₁ ^ 2 + r₁ + 1 by ring]; exact hr1_y))
          · exact (hy_ner2 hy).elim
          · rw [hy] at hr1_y
            have hr1r2_t : 2 * (r₁ * r₂) < 3 * t ^ 2 :=
              two_mul_lt_three_sq_of_dvd_quad_t ht ht_odd
                (((Nat.coprime_primes hr₁ hr₂).mpr (ne_of_lt hlt)).mul_dvd_of_dvd_of_dvd hr1_y hr₂_dvd_t)
            have he_u := he_u_of_r1sat (sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
              (by simp [S₀] : r₂ ∈ S₀) (by simp [S₀] : t ∈ S₀) ht_ner2.symm hr₁_dvd_r2 hr1_y)
            exact l2_e5_tw2_r1_t_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
              h2p_q2 hU2 hU3 ht_u hr1r2_t he_u
          · rw [hy] at hr1_y
            have hr1t_u : 2 * (r₁ * t) < 3 * u ^ 2 :=
              two_mul_lt_three_sq_of_dvd_quad_t hu hu_odd
                (((Nat.coprime_primes hr₁ ht).mpr ht_ner1.symm).mul_dvd_of_dvd_of_dvd hr1_y ht_dvd_u)
            have he_u := he_u_of_r1sat (sq_dvd_sigma_B_of_two_mem_S0_t hodd hperf P hα1 S₀ hS₀
              (by simp [S₀] : r₂ ∈ S₀) (by simp [S₀] : u ∈ S₀) hu_ner2.symm hr₁_dvd_r2 hr1_y)
            exact l2_e5_tw2_r1_u_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
              h2p_q2 hU2 hU3 hr2_t hr1t_u he_u
        · -- `r₁ ∣ σ(V₁^2) ⇒ r₂ * t * r₁ < P.p`
          have hlt_v1 : (r₂ * t) * σ 1 ((∏ w ∈ P.m.primeFactors.filter
              (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) < P.p := by
            refine v1_sigma_lt_p_t hodd hperf P hα1 (Nat.mul_pos hr₂.pos ht.pos) hr2t_h ?_
            intro w hw hwd
            have hw_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1
            have hw2 := (Finset.mem_filter.mp hw).2.2
            rcases hw_p.dvd_mul.mp hwd with h1a | h1b
            · rw [(Nat.prime_dvd_prime_iff_eq hw_p hr₂).mp h1a] at hw2; exact hr₂_sq_ndvd hw2
            · rw [(Nat.prime_dvd_prime_iff_eq hw_p ht).mp h1b] at hw2; exact ht_sq_ndvd hw2
          have hσ_pos : 0 < σ 1 ((∏ w ∈ P.m.primeFactors.filter
              (fun w ↦ P.m.factorization w = 1 ∧ w ^ 2 ∣ P.s * P.v ^ 2), w) ^ 2) := by
            rw [sigma_prod_sq_primes_t (fun w hw ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hw).1)]
            exact Finset.prod_pos fun w _ ↦ by positivity
          have hv1 : r₂ * t * r₁ < P.p :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hσ_pos hr1_V1)) hlt_v1
          exact l2_e5_tw2_r1_V1_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
            h2p_q2 hU2 hU3 hr2_t ht_u hv1 hbase0
        · -- `r₁ ∣ σ(zr^(2 e_zr))` with `zr ∈ A₀`
          obtain ⟨hzr_m, hzr_not0, hzr_notV1⟩ := hA0_mem zr hzrA
          have hzr_p : zr.Prime := Nat.prime_of_mem_primeFactors hzr_m
          have hzr_odd : Odd zr := odd_of_mem_m_primeFactors_oc hodd P hzr_m
          have hzr_ge1 : 1 ≤ P.m.factorization zr :=
            (hzr_p.dvd_iff_one_le_factorization (m_pos_oc P).ne').mp (Nat.dvd_of_mem_primeFactors hzr_m)
          by_cases hzr1 : P.m.factorization zr = 1
          · have hr₁_dvd_zr : r₁ ∣ zr ^ 2 + zr + 1 := by
              rwa [hzr1, mul_one, sigma_one_prime_sq_t hzr_p] at hr1_zr
            have hr1_zr_lt : 2 * r₁ < 3 * zr ^ 2 :=
              two_mul_lt_three_sq_of_dvd_quad_t hzr_p hzr_odd hr₁_dvd_zr
            by_cases hzr_h : zr ∣ P.s * P.v ^ 2
            · exact l2_e5_tw2_zr_S1_case_t hodd hperf P hα1 hp224 hq hr₁ hr₂ ht hu hzr_p
                hq_odd hr₂_odd ht_odd hu_odd hzr_odd hr1_17 hr₁_neq hr₂_neq hlt
                ht_neq ht_ner1 ht_ner2 hu_neq hu_ner1 hu_ner2 hu_net hzr_m hzr1 hzr_not0
                hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hu_nh hzr_h (hzr_notV1 hzr1)
                hS₀ h3k hk_eq hp_dvd_q hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_u hr₁_dvd_zr
                h2p_q2 hq_2r2 hTw2 hU2 hU3 hr2_t ht_u hr1_zr_lt
            · exact l2_e5_tw2_zr_W1_case_t hodd hperf P hα1 hq hr₁ hr₂ ht hu hzr_p
                hr₁_neq hr₂_neq hlt ht_neq ht_ner1 ht_ner2 hu_neq hu_ner1 hu_ner2 hu_net
                hzr_m hzr1 hzr_not0 hq_nh hr₁_ndvd_h hr₂_dvd_h hr₂_sq_ndvd ht_dvd_h ht_sq_ndvd hu_nh hzr_h
                hS₀ hp_dvd_q hd1 hd2 hr₁_dvd_r2 hr₂_dvd_t ht_dvd_u hr₁_dvd_zr
                h2p_q2 hU2 hU3 hr2_t ht_u hr1_zr_lt
          · exact l2_e5_tw2_zr_e2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
              h2p_q2 hU2 hU3 hr2_t ht_u (e_ge_two_K_bound_t hodd P hzr_m (by omega) hr1_zr) hbase0
      · exact l2_e5_tw2_qr2_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
          h2p_q2 hTw2 hQR2 hr2_t hh_r2t hbase0
    · exact l2_e5_tw3_t hodd hperf P hα1 hq.pos hr₁.pos hr₂.pos ht.pos hu.pos
        h2p_q2 hTw3 hr2_t hh_r2t hbase0

/-- **Main Exported Theorem 2 (`|L| = 2`, `L = [r₂, t]`, `r₁ ∣ r₂^2 + r₂ + 1`, Exit 4 or Exit 5)**:
Legacy `55/92` corollary of `odd_perfect_case_C2_C_tight_L2_sub_49_82`. -/
theorem odd_perfect_case_C2_C_tight_L2_sub_55_92
    {n q r₁ r₂ t u : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_ndvd : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₁_dvd_r2 : r₁ ∣ r₂ ^ 2 + r₂ + 1)
    (ht_mem : t ∈ P.m.primeFactors) (hft1 : P.m.factorization t = 1)
    (ht_neq : t ≠ q) (ht_ner1 : t ≠ r₁) (ht_ner2 : t ≠ r₂)
    (ht_dvd_h : t ∣ P.s * P.v ^ 2) (ht_sq_ndvd : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hr₂_dvd_t : r₂ ∣ t ^ 2 + t + 1)
    (ht_dvd_u : t ∣ u ^ 2 + u + 1)
    (hu_exit : u = r₁ ∨
      (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
        u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2))) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_t hperf (odd_perfect_case_C2_C_tight_L2_sub_49_82 hodd hperf P hα1 hp224
    hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
    hr₂_dvd_h hr₂_sq_ndvd hr₁_ndvd_h hr₁_dvd_r2 ht_mem hft1 ht_neq ht_ner1 ht_ner2
    ht_dvd_h ht_sq_ndvd hr₂_dvd_t ht_dvd_u hu_exit)

end Strategy.Proofs
