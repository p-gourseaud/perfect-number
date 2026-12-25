module

public import Strategy.Proofs.RadicalRegimeC2BAnnihilation
public import Strategy.Proofs.RadicalRegimeSub73Resultants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Inner Case `C2-A` (`¬ (r₂ ∣ h)`) — Unconditional `(radical n) ^ 92 < n ^ 55`

Proves `odd_perfect_case_C2_A_sub_55_92` unconditionally (zero `sorry`, zero `axiom`,
zero `native_decide`, zero `10 ^ 17 ≤ n` hypothesis needed — `K`-conservation with `15 ≤ K`
clears every constant by > 10 orders of magnitude):

For an odd perfect number `n = P.p * P.m ^ 2` (`P.α = 1`) with `P.p ∣ σ 1 (q ^ 2)` (`e_q = 1`),
`q ∣ r₁ ^ 2 + r₁ + 1`, `q ∣ r₂ ^ 2 + r₂ + 1` (`r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`), and
`¬ (r₂ ∣ P.s * P.v ^ 2)`, we have `(radical n) ^ 92 < n ^ 55`.

Architecture:
- **Block 1**: Master `rad92_of_p_n_K` & `rad92_of_p_le_small` converters, elementary arithmetic,
  `Finset` divisibility & `h`-coprimality helpers.
- **Block 2**: Common `r₂ ∣ k` exit and canonical `P.index` factorization over `U`.
- **Block 3 (`C2-A0`)**: `¬ (r₁ ∣ h) ∧ ¬ (r₂ ∣ h)` via `master_unitary_v1_escape_bound` and
  `c2_r2_sq_ndvd_sigma_v1_sq`.
- **Block 4 (`C2-A1`)**: `r₁ ∣ h ∧ ¬ (r₂ ∣ h)` via `lemma_A2_sq_not_dvd_h`,
  `modular_bridge_f1_mod3`, `c2_A1_resultant_key3`, `phi3_sq_mutual_reciprocity_exfalso`,
  and `master_unitary_v1_escape_bound`.
- **Block 5**: Master assembly `odd_perfect_case_C2_A_sub_55_92`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Master Converters & Elementary Arithmetic Helpers -/

/-- Master `K`-preserving converter: from `C₀ * P.p ^ a < D₀ * n ^ b * K ^ c` with
`31 * b ≤ 6 * a`, `c ≤ 2 * a`, and `D₀ ≤ C₀ * 15 ^ (2 * a - c)`, directly yields
`(radical n) ^ 62 < n ^ 37` without needing any `10 ^ 17 ≤ n` hypothesis. -/
private theorem rad92_of_p_n_K {n a b c C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hc_le : c ≤ 2 * a) (hexp : 31 * b ≤ 6 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - c))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ c) :
    (radical n) ^ 62 < n ^ 37 := by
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
  have hpow62 : ((radical n) ^ 62) ^ (2 * a) < (n ^ 37) ^ (2 * a) := by
    calc ((radical n) ^ 62) ^ (2 * a) = ((radical n) ^ (2 * a)) ^ 62 := by
          rw [← pow_mul, ← pow_mul, mul_comm 62 (2 * a)]
      _ < (n ^ (a + b)) ^ 62 := Nat.pow_lt_pow_left hrad_2a (by decide)
      _ = n ^ ((a + b) * 62) := by rw [← pow_mul]
      _ ≤ n ^ (37 * (2 * a)) := Nat.pow_le_pow_right hperf.2 (by omega)
      _ = (n ^ 37) ^ (2 * a) := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ (2 * a) (Nat.zero_le _) hpow62

/-- Direct small-`p` converter using `15 ≤ K` and an elementary lower bound `N₀ ≤ n`:
if `P.p ≤ B_p`, `N₀ ≤ n`, and `B_p ^ 31 < 225 ^ 31 * N₀ ^ 6`, then `(radical n) ^ 62 < n ^ 37`. -/
private theorem rad92_of_p_le_small {n B_p N₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp_le : P.p ≤ B_p) (hn_ge : N₀ ≤ n)
    (hconst : B_p ^ 31 < 225 ^ 31 * N₀ ^ 6) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ B_p * n := by
    have hK2 : 225 ≤ (P.m / radical P.m) ^ 2 := by
      have := Nat.pow_le_pow_left h15_K 2; omega
    calc 225 * (radical n) ^ 2 ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ hK2
      _ = P.p * n := hK2_eq
      _ ≤ B_p * n := Nat.mul_le_mul_right n hp_le
  have hpow : 225 ^ 31 * (radical n) ^ 62 ≤ B_p ^ 31 * n ^ 31 := by
    have h := Nat.pow_le_pow_left h225 31
    calc 225 ^ 31 * (radical n) ^ 62 = (225 * (radical n) ^ 2) ^ 31 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (B_p * n) ^ 31 := h
      _ = B_p ^ 31 * n ^ 31 := by rw [mul_pow]
  have hmul : 225 ^ 31 * (radical n) ^ 62 < 225 ^ 31 * n ^ 37 := by
    calc 225 ^ 31 * (radical n) ^ 62 ≤ B_p ^ 31 * n ^ 31 := hpow
      _ < (225 ^ 31 * N₀ ^ 6) * n ^ 31 :=
          Nat.mul_lt_mul_of_pos_right hconst (pow_pos hperf.2 31)
      _ ≤ (225 ^ 31 * n ^ 6) * n ^ 31 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_ge 6))
      _ = 225 ^ 31 * (n ^ 6 * n ^ 31) := by ring
      _ = 225 ^ 31 * n ^ 37 := by rw [← pow_add]
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_one_prime_sq_c2a {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_c2a {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_c2a {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_c2a {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem two_mul_quad_lt_three_sq_c2a {r : ℕ} (hr : r.Prime) (hodd : Odd r) :
    2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := by
  rw [← sigma_one_prime_sq_c2a hr]
  exact two_mul_sigma_prime_pow_lt_three_mul_c2a hr hodd 2

private theorem prime_mod3_eq_one_of_dvd_quad_c2a {a b : ℕ} (ha : a.Prime) (ha3 : a ≠ 3)
    (hdvd : a ∣ b ^ 2 + b + 1) : a % 3 = 1 := by
  have hne0 : a % 3 ≠ 0 := fun h0 ↦
    ha3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hne2 : a % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two_v4 ha h2 b hdvd
  omega

private theorem three_dvd_quad_of_mod3_eq_one_c2a {r : ℕ} (hr1 : r % 3 = 1) :
    3 ∣ r ^ 2 + r + 1 := by
  have hmod : (r ^ 2 + r + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq, Nat.mul_mod, hr1]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem prime_dvd_quad_pair_bounds_c2a {q r₁ r₂ : ℕ} (hq : q.Prime)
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
    · have := Nat.le_of_dvd hδ_pos hqδ; omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

private theorem prime_dvd_of_sq_dvd_mul_c2a {r A B : ℕ} (hr : r.Prime)
    (hdvd : r ^ 2 ∣ A * B) (hnot : ¬ (r ^ 2 ∣ A)) : r ∣ B := by
  by_cases hrA : r ∣ A
  · obtain ⟨w, hw⟩ := hrA
    have hnw : ¬ (r ∣ w) := fun h ↦ hnot (by rw [sq, hw]; exact mul_dvd_mul_left r h)
    have h1 : r * r ∣ r * (w * B) := by rw [← sq, ← mul_assoc, ← hw]; exact hdvd
    exact (hr.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hr.pos).mp h1)
  · have h2 : r ^ 2 ∣ B := ((hr.coprime_iff_not_dvd.mpr hrA).pow_left 2).dvd_of_dvd_mul_left hdvd
    exact dvd_trans (dvd_pow_self r (by decide)) h2

private theorem prime_sq_dvd_finset_prod_split_c2a {S : Finset ℕ} {f : ℕ → ℕ} {r : ℕ}
    (hr : r.Prime) (hdvd : r ^ 2 ∣ ∏ x ∈ S, f x) :
    (∃ x ∈ S, r ^ 2 ∣ f x) ∨ (∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ < x₂ ∧ r ∣ f x₁ ∧ r ∣ f x₂) := by
  classical
  have hr_dvd : r ∣ ∏ x ∈ S, f x := dvd_trans (dvd_pow_self r (by decide)) hdvd
  obtain ⟨x₁, hx₁, hr_x₁⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_dvd
  by_cases hsq : r ^ 2 ∣ f x₁
  · exact Or.inl ⟨x₁, hx₁, hsq⟩
  · right
    rw [← Finset.mul_prod_erase S f hx₁] at hdvd
    have hr_rest : r ∣ ∏ x ∈ S.erase x₁, f x := prime_dvd_of_sq_dvd_mul_c2a hr hdvd hsq
    obtain ⟨x₂, hx₂_er, hr_x₂⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_rest
    have hne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_er).1
    have hx₂ : x₂ ∈ S := (Finset.mem_erase.mp hx₂_er).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x₂, hx₂, x₁, hx₁, hlt, hr_x₂, hr_x₁⟩
    · exact ⟨x₁, hx₁, x₂, hx₂, hgt, hr_x₁, hr_x₂⟩

private theorem two_mul_sq_lt_sq_of_sq_dvd_phi3_c2a {r x : ℕ}
    (hr : r.Prime) (hx : x.Prime) (hx_odd : Odd x) (hdvd : r ^ 2 ∣ x ^ 2 + x + 1) :
    2 * r ^ 2 < x ^ 2 ∧ r < x := by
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
  have h2q := two_mul_quad_lt_three_sq_c2a hx hx_odd
  have h2r2 : 2 * r ^ 2 < x ^ 2 := by omega
  have hr_lt_x : r < x := by
    have : r ^ 2 < x ^ 2 := by nlinarith [hr.pos]
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le x) this
  exact ⟨h2r2, hr_lt_x⟩

private theorem gcd_mul_of_coprime_c2a {h a b : ℕ} (hcop : Nat.Coprime a b) :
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

private theorem gcd_prime_sq_of_par_c2a {h r : ℕ} (hr : r.Prime)
    (hr_h : r ∣ h) (hr2_nh : ¬ (r ^ 2 ∣ h)) : Nat.gcd h (r ^ 2) = r := by
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_right h (r ^ 2))
  have hr_dvd_g : r ∣ Nat.gcd h (r ^ 2) := Nat.dvd_gcd hr_h (dvd_pow_self r (by decide))
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hk_eq; exact hr.not_dvd_one (hk_eq ▸ hr_dvd_g)
  have hk_ne2 : k ≠ 2 := fun h2 ↦ hr2_nh (h2 ▸ hk_eq ▸ Nat.gcd_dvd_left h (r ^ 2))
  have hk1 : k = 1 := by omega
  rw [hk_eq, hk1, pow_one]

private theorem q_dvd_h_contra_c2a {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c2a hq_p] at hp_dvd_σq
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

private theorem exists_prime_dvd_sigma_of_dvd_index_c2a {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by
      rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]; exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * P.m.factorization r)) *
        ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_m_prod_c2a P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    (coprime_prime_sigma_one_prime_pow hr_prime _).dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := (hr_prime.prime.dvd_finsetProd_iff _).mp hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem pow_pred_mul_radical_le_c2a {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem brauer_three_mul_r_rad_le_c2a {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2) :
    3 * r * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set K : ℕ := P.m / radical P.m
  have hm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hrad_fact : ∀ t : ℕ, (radical P.m).factorization t = if t ∈ P.m.primeFactors then 1 else 0 := by
    intro t; unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization t =
        ∑ p ∈ P.m.primeFactors, if t = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ t ∈ P.m.primeFactors, P.m.factorization t = K.factorization t + 1 := fun t ht ↦ by
    rw [← hm_eq, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fact t]
    simp only [ht, ↓reduceIte]
  have hr_dvd_K : r ∣ K := by
    have hKr : K.factorization r = 1 := by have := hfact r hr_mem; omega
    exact (hr_p.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hr_dvd_K
  have hK_dvd_n : K ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := odd_of_dvd_odd_oc hodd (dvd_trans ⟨r, by rw [ht, mul_comm]⟩ hK_dvd_n)
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hK_eq_r : K = r := by rw [ht, h1, mul_one]
    have hrest : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := fun s hs hne ↦ by
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hKs : K.factorization s = 0 := by
        rw [hK_eq_r, Nat.factorization_eq_zero_iff]; right; left
        intro hdvd; exact hne ((Nat.prime_dvd_prime_iff_eq hs_p hr_p).mp hdvd)
      rw [hfact s hs, hKs, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hr_mem hf2 hrest
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3r_le : 3 * r ≤ K := by rw [ht, mul_comm r t]; exact Nat.mul_le_mul_right r ht3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc 3 * r * radical n = P.p * (3 * r * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (K * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3r_le)
    _ = P.p * P.m := by rw [hm_eq]

private theorem uniform_fiftyfour_lt_K_pow4_c2a {n r t : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ht_mem : t ∈ P.m.primeFactors) (het2 : 2 ≤ P.m.factorization t)
    (hr_dvd : r ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    54 * r < (P.m / radical P.m) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  have h2r : 2 * r < 3 * t ^ (2 * e) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_c2a ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_c2a ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_rad := brauer_three_mul_r_rad_le_c2a hodd hperf P ht_mem he2
      have h3t_K : 3 * t ≤ K := by
        have hmul : (P.p * radical P.m) * (3 * t) ≤ (P.p * radical P.m) * K := by
          calc (P.p * radical P.m) * (3 * t) = 3 * t * radical n := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := h3t_rad
            _ = P.p * (K * radical P.m) := by rw [hK_eq]
            _ = (P.p * radical P.m) * K := by ring
        exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
      calc 81 * t ^ (2 * e) = (3 * t) ^ 4 := by rw [he2]; ring
        _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t_K 4
    · by_cases he3 : e = 3
      · have h3t2_rad := (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem he3).2
        have h3t2_K : 3 * t ^ 2 ≤ K := by
          have hmul : (P.p * radical P.m) * (3 * t ^ 2) ≤ (P.p * radical P.m) * K := by
            calc (P.p * radical P.m) * (3 * t ^ 2) = 3 * t ^ 2 * radical n := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := h3t2_rad
              _ = P.p * (K * radical P.m) := by rw [hK_eq]
              _ = (P.p * radical P.m) * K := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
        calc 81 * t ^ (2 * e) = 81 * t ^ 6 := by rw [he3]
          _ ≤ 81 * t ^ 8 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right ht_p.pos (by decide))
          _ = (3 * t ^ 2) ^ 4 := by ring
          _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t2_K 4
      · have he4 : 4 ≤ e := by omega
        have ht_K : t ^ (e - 1) ≤ K := by
          have h1 : t ^ (e - 1) * radical P.m ≤ K * radical P.m := by
            rw [hK_eq]; exact pow_pred_mul_radical_le_c2a hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_c2a {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    rw [hh']
    exact mul_dvd_mul_left r
      ((hr.coprime_iff_not_dvd.mpr hnot').symm.dvd_of_dvd_mul_left hdvd')
  · exact dvd_mul_of_dvd_right
      (((hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2).dvd_of_dvd_mul_left hdvd) r

private theorem dvd_finset_prod_of_primes_c2a {S : Finset ℕ} {M : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ∣ M) : ∏ x ∈ S, x ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := (hS a (Finset.mem_insert_self a s)).1
    have hcop : Nat.Coprime a (∏ x ∈ s, x) := Nat.Coprime.prod_right fun x hx ↦
      (Nat.coprime_primes ha_p (hS x (Finset.mem_insert_of_mem hx)).1).mpr
        (fun heq ↦ ha (heq ▸ hx))
    exact hcop.mul_dvd_of_dvd_of_dvd (hS a (Finset.mem_insert_self a s)).2
      (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))

private theorem dvd_finset_prod_mul_of_dvd_sq_mul_c2a {S : Finset ℕ} {h A : ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ (x ^ 2 ∣ h)) (hdvd : h ∣ (∏ x ∈ S, x) ^ 2 * A) :
    h ∣ (∏ x ∈ S, x) * A := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => simpa using hdvd
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd ⊢
    have ha_info := hS a (Finset.mem_insert_self a s)
    have h1 : h ∣ a * ((∏ x ∈ s, x) ^ 2 * A) := by
      rw [mul_pow, mul_assoc] at hdvd
      exact dvd_prime_mul_of_dvd_prime_sq_mul_c2a ha_info.1 hdvd ha_info.2
    have h2 : h ∣ (∏ x ∈ s, x) * (a * A) :=
      ih (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
        (by rwa [show (∏ x ∈ s, x) ^ 2 * (a * A) = a * ((∏ x ∈ s, x) ^ 2 * A) by ring])
    rwa [show a * (∏ x ∈ s, x) * A = (∏ x ∈ s, x) * (a * A) by ring]

/-- Universal capacity inequality: for disjoint prime subsets `W₀, S₀ ⊆ P.m.primeFactors`
such that `∀ x ∈ W₀, ¬ (x ∣ h)` and `∀ x ∈ S₀, ¬ (x ^ 2 ∣ h)`, we have
`P.p ^ 2 * (∏ x ∈ W₀, x) ^ 2 * (∏ x ∈ S₀, x) < 2 * n`. -/
private theorem p_sq_mul_prod_lt_two_n_c2a {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (W₀ S₀ : Finset ℕ) (hdisj : Disjoint W₀ S₀)
    (hW : ∀ x ∈ W₀, x ∈ P.m.primeFactors ∧ ¬ (x ∣ P.s * P.v ^ 2))
    (hS : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    P.p ^ 2 * (∏ x ∈ W₀, x) ^ 2 * (∏ x ∈ S₀, x) < 2 * n := by
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  set B_W : ℕ := ∏ x ∈ W₀, x
  set B_S : ℕ := ∏ x ∈ S₀, x
  have hBW_pos : 0 < B_W := Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors (hW x hx).1).pos
  have hBS_pos : 0 < B_S := Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors (hS x hx).1).pos
  have hBWS_dvd : B_W * B_S ∣ P.m := by
    rw [← Finset.prod_union hdisj]
    refine dvd_finset_prod_of_primes_c2a fun x hx ↦ ?_
    rcases Finset.mem_union.mp hx with hxW | hxS
    · exact ⟨Nat.prime_of_mem_primeFactors (hW x hxW).1, Nat.dvd_of_mem_primeFactors (hW x hxW).1⟩
    · exact ⟨Nat.prime_of_mem_primeFactors (hS x hxS).1, Nat.dvd_of_mem_primeFactors (hS x hxS).1⟩
  obtain ⟨C, hC⟩ := hBWS_dvd
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hC; omega
  have hh_dvd_m2 : P.s * P.v ^ 2 ∣ B_W ^ 2 * (B_S ^ 2 * C ^ 2) := by
    have : B_W ^ 2 * (B_S ^ 2 * C ^ 2) = P.m ^ 2 := by rw [hC]; ring
    rw [this, hm2_eq]; exact dvd_mul_right _ _
  have hcop_BW : Nat.Coprime (P.s * P.v ^ 2) (B_W ^ 2) :=
    (Nat.Coprime.prod_right fun x hx ↦
      ((Nat.prime_of_mem_primeFactors (hW x hx).1).coprime_iff_not_dvd.mpr (hW x hx).2).symm).pow_right 2
  have hh_dvd_BS2 : P.s * P.v ^ 2 ∣ B_S ^ 2 * C ^ 2 :=
    hcop_BW.dvd_of_dvd_mul_left hh_dvd_m2
  have hh_dvd_BS : P.s * P.v ^ 2 ∣ B_S * C ^ 2 :=
    dvd_finset_prod_mul_of_dvd_sq_mul_c2a
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS x hx).1, (hS x hx).2⟩) hh_dvd_BS2
  have hh_le : P.s * P.v ^ 2 ≤ B_S * C ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd_BS
  calc P.p ^ 2 * B_W ^ 2 * B_S = P.p * (B_W ^ 2 * B_S) * P.p := by ring
    _ < P.p * (B_W ^ 2 * B_S) * (P.p + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p)
          (Nat.mul_pos P.hp_prime.pos (Nat.mul_pos (pow_pos hBW_pos 2) hBS_pos))
    _ = 2 * P.p * (B_W ^ 2 * B_S) * (P.s * P.v ^ 2) := by rw [hp1]; ring
    _ ≤ 2 * P.p * (B_W ^ 2 * B_S) * (B_S * C ^ 2) := Nat.mul_le_mul_left _ hh_le
    _ = 2 * (P.p * (B_W * B_S * C) ^ 2) := by ring
    _ = 2 * (P.p * P.m ^ 2) := by rw [← hC]
    _ = 2 * n := by rw [← hn1]

/-! ### Block 2 — Common `r₂ ∣ k` Exit & Canonical `P.index` Factorization over `U` -/

/-- Common exit for `r₂ ∣ k` (works identically in both `C2-A0` and `C2-A1`):
yields `361 ^ 4 * P.p ^ 6 < 8 * 762 ^ 4 * n`, hence `(radical n) ^ 92 < n ^ 55`. -/
private theorem c2a_r2_dvd_k_rad92
    {n q r₂ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors) (hr₂_neq : r₂ ≠ q)
    (hq19 : 19 ≤ q) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2))
    (hk_eq : q ^ 2 + q + 1 = k * P.p) (hr₂_k : r₂ ∣ k) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hk_pos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, zero_mul] at hk_eq; nlinarith
  have hr₂_le_k : r₂ ≤ k := Nat.le_of_dvd hk_pos hr₂_k
  have h361kp : 361 * (k * P.p) ≤ 381 * q ^ 2 := by rw [← hk_eq]; nlinarith only [hq19]
  have h361p_lt : 361 * P.p < 762 * q := by
    refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
    calc q * (361 * P.p) = 361 * P.p * q := by ring
      _ < 361 * P.p * (2 * r₂) :=
          Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (by decide) P.hp_prime.pos)
      _ = 2 * (361 * (r₂ * P.p)) := by ring
      _ ≤ 2 * (361 * (k * P.p)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 361 (Nat.mul_le_mul_right P.p hr₂_le_k))
      _ ≤ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left 2 h361kp
      _ = q * (762 * q) := by ring
  have hcap : P.p ^ 2 * q ^ 2 * r₂ ^ 2 < 2 * n := by
    have h := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₂} : Finset ℕ) ∅
      (Finset.disjoint_empty_right _)
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨hq_mem, hq_nh⟩
        · exact ⟨hr₂_mem, hr₂_nh⟩)
      (by simp)
    rw [Finset.prod_pair hr₂_neq.symm, Finset.prod_empty, mul_one, mul_pow] at h
    linarith
  have hp2q4 : P.p ^ 2 * q ^ 4 < 8 * n := by
    have hq2 : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    calc P.p ^ 2 * q ^ 4 = (P.p ^ 2 * q ^ 2) * q ^ 2 := by ring
      _ < (P.p ^ 2 * q ^ 2) * (4 * r₂ ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hq2 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hq_p.pos 2))
      _ = 4 * (P.p ^ 2 * q ^ 2 * r₂ ^ 2) := by ring
      _ < 4 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcap (by decide)
      _ = 8 * n := by ring
  have hp6 : 361 ^ 4 * P.p ^ 6 < 8 * 762 ^ 4 * n := by
    have h4 := Nat.pow_lt_pow_left h361p_lt (by decide : 4 ≠ 0)
    calc 361 ^ 4 * P.p ^ 6 = (361 * P.p) ^ 4 * P.p ^ 2 := by ring
      _ < (762 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
      _ = 762 ^ 4 * (P.p ^ 2 * q ^ 4) := by ring
      _ < 762 ^ 4 * (8 * n) := Nat.mul_lt_mul_of_pos_left hp2q4 (by positivity)
      _ = 8 * 762 ^ 4 * n := by ring
  exact rad92_of_p_n_K (a := 6) (b := 1) (c := 0) (C₀ := 361 ^ 4) (D₀ := 8 * 762 ^ 4)
    hodd hperf P hα1 (by decide) (by decide) (by norm_num)
    (by simpa only [pow_one, pow_zero, mul_one] using hp6)

/-- Canonical `P.index` divisibility split for `r₂ ^ 2`:
given `r₂ ∤ h`, either `r₂ ∣ k`, or `∃ t ∈ P.m.primeFactors, 2 ≤ e_t ∧ r₂ ∣ σ(t^(2*e_t))`,
or `r₂ ∣ r₁^2 + r₁ + 1`, or `r₂^2 ∣ ∏ x ∈ U, (x^2 + x + 1)` where
`U = ((P.m.primeFactors.erase q).erase r₁).erase r₂ |>.filter (P.m.factorization · = 1)`. -/
private theorem c2a_r2_sq_index_split
    {n q r₁ r₂ k : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hk_eq : q ^ 2 + q + 1 = k * P.p) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    let U := (((P.m.primeFactors.erase q).erase r₁).erase r₂).filter
      (fun x ↦ P.m.factorization x = 1)
    (r₂ ∣ k) ∨
    (∃ t ∈ P.m.primeFactors, 2 ≤ P.m.factorization t ∧ r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) ∨
    (r₂ ∣ r₁ ^ 2 + r₁ + 1) ∨
    (r₂ ^ 2 ∣ ∏ x ∈ U, (x ^ 2 + x + 1)) := by
  classical
  intro U
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hidx_eq : P.index =
      k * ∏ x ∈ P.m.primeFactors.erase q, σ 1 (x ^ (2 * P.m.factorization x)) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, sigma_m_prod_c2a P,
      ← Finset.mul_prod_erase P.m.primeFactors
        (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hq_mem,
      he1, mul_one, sigma_one_prime_sq_c2a hq_p, hk_eq]
    ring
  have hr2sq_idx : r₂ ^ 2 ∣ P.index :=
    ((hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2)
  have hr₁_in1 : r₁ ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr₁_neq, hr₁_mem⟩
  have hr₂_in2 : r₂ ∈ (P.m.primeFactors.erase q).erase r₁ :=
    Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_erase.mpr ⟨hr₂_neq, hr₂_mem⟩⟩
  set R := ((P.m.primeFactors.erase q).erase r₁).erase r₂
  have hprod_R : ∏ x ∈ P.m.primeFactors.erase q, σ 1 (x ^ (2 * P.m.factorization x)) =
      σ 1 (r₁ ^ 2) * (σ 1 (r₂ ^ 2) * ∏ x ∈ R, σ 1 (x ^ (2 * P.m.factorization x))) := by
    rw [← Finset.mul_prod_erase _ _ hr₁_in1, hf₁1, mul_one,
      ← Finset.mul_prod_erase _ _ hr₂_in2, hf₂1, mul_one]
  set M₂ := R.filter (fun x ↦ 2 ≤ P.m.factorization x)
  have hdisj_UM : Disjoint U M₂ := by
    rw [Finset.disjoint_left]
    intro x hxU hxM
    have h1 := (Finset.mem_filter.mp hxU).2
    have h2 := (Finset.mem_filter.mp hxM).2
    omega
  have hunion_UM : U ∪ M₂ = R := by
    ext x
    simp only [U, M₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hx_m : x ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
      have hge1 : 1 ≤ P.m.factorization x :=
        ((Nat.prime_of_mem_primeFactors hx_m).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors hx_m)
      by_cases h1 : P.m.factorization x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hprod_split : ∏ x ∈ R, σ 1 (x ^ (2 * P.m.factorization x)) =
      (∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))) * (∏ x ∈ U, (x ^ 2 + x + 1)) := by
    rw [← hunion_UM, Finset.prod_union hdisj_UM, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun x hxU ↦ ?_
    have hx_R : x ∈ R := (Finset.mem_filter.mp hxU).1
    have hx_m : x ∈ P.m.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).2).2
    rw [(Finset.mem_filter.mp hxU).2, mul_one,
      sigma_one_prime_sq_c2a (Nat.prime_of_mem_primeFactors hx_m)]
  have hr2sq_all : r₂ ^ 2 ∣
      k * (r₁ ^ 2 + r₁ + 1) * (∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))) *
        (∏ x ∈ U, (x ^ 2 + x + 1)) := by
    rw [hidx_eq, hprod_R, hprod_split, sigma_one_prime_sq_c2a hr₁_p] at hr2sq_idx
    have hrearr :
        k * ((r₁ ^ 2 + r₁ + 1) * (σ 1 (r₂ ^ 2) *
          ((∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))) * (∏ x ∈ U, (x ^ 2 + x + 1))))) =
        σ 1 (r₂ ^ 2) * (k * (r₁ ^ 2 + r₁ + 1) *
          (∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))) * (∏ x ∈ U, (x ^ 2 + x + 1))) := by
      ring
    rw [hrearr] at hr2sq_idx
    exact ((coprime_prime_sigma_one_prime_pow hr₂_p 2).pow_left 2).dvd_of_dvd_mul_left hr2sq_idx
  by_cases hk_d : r₂ ∣ k
  · exact Or.inl hk_d
  · by_cases hM_d : r₂ ∣ ∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))
    · right; left
      obtain ⟨t, htM, hrt⟩ := (hr₂_p.prime.dvd_finsetProd_iff _).mp hM_d
      have ht_R : t ∈ R := (Finset.mem_filter.mp htM).1
      have ht_m : t ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_R).2).2).2
      exact ⟨t, ht_m, (Finset.mem_filter.mp htM).2, hrt⟩
    · by_cases hr1_d : r₂ ∣ r₁ ^ 2 + r₁ + 1
      · right; right; left; exact hr1_d
      · right; right; right
        have hcop_all : Nat.Coprime (r₂ ^ 2)
            (k * (r₁ ^ 2 + r₁ + 1) * ∏ x ∈ M₂, σ 1 (x ^ (2 * P.m.factorization x))) :=
          (((hr₂_p.coprime_iff_not_dvd.mpr hk_d).mul_right
              (hr₂_p.coprime_iff_not_dvd.mpr hr1_d)).mul_right
            (hr₂_p.coprime_iff_not_dvd.mpr hM_d)).pow_left 2
        exact hcop_all.dvd_of_dvd_mul_left hr2sq_all

/-! ### Block 3 — Branch `C2-A0` (`¬ (r₁ ∣ h) ∧ ¬ (r₂ ∣ h)`) -/

private theorem c2_A0_m2_rad92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hcap : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < 2 * n)
    (h54r₂ : 54 * r₂ < (P.m / radical P.m) ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  set K : ℕ := P.m / radical P.m
  have hPpos := P.hp_prime.pos
  have h27q : 27 * q < K ^ 4 := by omega
  have h729q2 : 729 * q ^ 2 < K ^ 8 := by
    have hsq := Nat.pow_lt_pow_left h27q (by decide : 2 ≠ 0)
    calc 729 * q ^ 2 = (27 * q) ^ 2 := by ring
      _ < (K ^ 4) ^ 2 := hsq
      _ = K ^ 8 := by ring
  have h729p : 729 * 361 * P.p < 127 * K ^ 8 := by
    calc 729 * 361 * P.p = 729 * (361 * P.p) := by ring
      _ ≤ 729 * (127 * q ^ 2) := Nat.mul_le_mul_left 729 h361
      _ = 127 * (729 * q ^ 2) := by ring
      _ < 127 * K ^ 8 := Nat.mul_lt_mul_of_pos_left h729q2 (by decide)
  have hp2q5 : P.p ^ 2 * q ^ 5 < 12 * n := by
    have hq2 : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
    calc 2 * (P.p ^ 2 * q ^ 5) = (P.p ^ 2 * q ^ 2) * (2 * q) * q ^ 2 := by ring
      _ < (P.p ^ 2 * q ^ 2) * (3 * r₁ ^ 2) * (4 * r₂ ^ 2) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left h2q_3r1 (Nat.mul_pos (pow_pos hPpos 2) (pow_pos hq_pos 2)))
            hq2
      _ = 12 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by ring
      _ < 12 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcap (by decide)
      _ = 2 * (12 * n) := by ring
  have hp9 : 361 ^ 5 * P.p ^ 9 < 144 * 127 ^ 5 * n ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hp2q5 (by decide : 2 ≠ 0)
    have h5 := Nat.pow_le_pow_left h361 5
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10) ?_
    calc q ^ 10 * (361 ^ 5 * P.p ^ 9) = (361 * P.p) ^ 5 * (P.p ^ 2 * q ^ 5) ^ 2 := by ring
      _ ≤ (127 * q ^ 2) ^ 5 * (P.p ^ 2 * q ^ 5) ^ 2 := Nat.mul_le_mul_right _ h5
      _ < (127 * q ^ 2) ^ 5 * (12 * n) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = q ^ 10 * (144 * 127 ^ 5 * n ^ 2) := by ring
  have hp11 : 361 ^ 7 * 729 ^ 2 * P.p ^ 11 < 144 * 127 ^ 7 * n ^ 2 * K ^ 16 := by
    have h2 := Nat.pow_lt_pow_left h729p (by decide : 2 ≠ 0)
    calc 361 ^ 7 * 729 ^ 2 * P.p ^ 11 = (361 ^ 5 * P.p ^ 9) * (729 * 361 * P.p) ^ 2 := by ring
      _ < (144 * 127 ^ 5 * n ^ 2) * (127 * K ^ 8) ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hp9 h2
      _ = 144 * 127 ^ 7 * n ^ 2 * K ^ 16 := by ring
  have _ := hr₁_pos; have _ := hr₂_pos
  exact rad92_of_p_n_K (a := 11) (b := 2) (c := 16)
    (C₀ := 361 ^ 7 * 729 ^ 2) (D₀ := 144 * 127 ^ 7)
    hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp11

private theorem c2_A0_r2_dvd_r1_rad92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hr₂_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_p hr₂_p).mpr hr₂_neq.symm
  have hqr₂_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
    Nat.le_of_dvd (by positivity) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_r1)
  have hq_lt_r₁ : q < r₁ := by
    have hmul : q * r₂ < (r₁ + 1) * r₂ := by
      have h1 : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
        calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
          _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
      have hr₂_2 : 2 ≤ r₂ := hr₂_p.two_le
      calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr₂_le
        _ = r₁ * r₁ + r₁ + 1 := by ring
        _ < r₁ * r₂ + r₂ := by omega
        _ = (r₁ + 1) * r₂ := by ring
    have := Nat.lt_of_mul_lt_mul_right hmul; omega
  have hq_lt_r₂ : q < r₂ := lt_trans hq_lt_r₁ hlt
  set S₀ : Finset ℕ := {q, r₁, r₂}
  have hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, fun h ↦ hr₂_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hB₀_eq : ∏ x ∈ S₀, x = q * r₁ * r₂ := by
    have h1 : q ∉ ({r₁, r₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hr₁_neq.symm, hr₂_neq.symm⟩
    rw [show S₀ = insert q {r₁, r₂} from rfl, Finset.prod_insert h1, Finset.prod_pair hlt.ne, mul_assoc]
  have hcop_hB0 : Nat.Coprime (P.s * P.v ^ 2) ((q * r₁ * r₂) ^ 2) :=
    (((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.mul_right
        (hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm).mul_right
      (hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).symm).pow_right 2
  obtain ⟨_, hdB_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound_all, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
    rw [hB₀_eq, hcop_hB0.gcd_eq_one, Nat.div_one]; ring
  have hesc := (hbound_all x z hzA hxz).1
  rw [hdB_eq, hdB_val] at hesc
  set K : ℕ := P.m / radical P.m
  have hPpos := P.hp_prime.pos
  have hQpos := hq_p.pos
  have hesc_p4 : P.p ^ 4 * q ^ 12 * x < 6 * n ^ 2 * K ^ 4 := by
    have hlt_d : q ^ 12 ≤ q ^ 4 * r₁ ^ 4 * r₂ ^ 4 := by
      have h1 : q ^ 4 ≤ r₁ ^ 4 := Nat.pow_le_pow_left hq_lt_r₁.le 4
      have h2 : q ^ 4 ≤ r₂ ^ 4 := Nat.pow_le_pow_left hq_lt_r₂.le 4
      calc q ^ 12 = q ^ 4 * q ^ 4 * q ^ 4 := by ring
        _ ≤ q ^ 4 * r₁ ^ 4 * r₂ ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have hx_pos : 0 < x := by
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with rfl | rfl | rfl | rfl <;> [exact hPpos; exact hQpos; exact hr₁_p.pos; exact hr₂_p.pos]
    have hp_lt : P.p ^ 4 < (P.p * (P.p + 1)) ^ 2 := by
      have : P.p ^ 2 < P.p * (P.p + 1) := by nlinarith only [hPpos]
      calc P.p ^ 4 = (P.p ^ 2) ^ 2 := by ring
        _ < (P.p * (P.p + 1)) ^ 2 := Nat.pow_lt_pow_left this (by decide)
    calc P.p ^ 4 * q ^ 12 * x ≤ P.p ^ 4 * (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * x :=
          Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ hlt_d)
      _ < (P.p * (P.p + 1)) ^ 2 * (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * x :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right hp_lt
              (Nat.mul_pos (Nat.mul_pos (pow_pos hQpos 4) (pow_pos hr₁_p.pos 4))
                (pow_pos hr₂_p.pos 4))) hx_pos
      _ = (P.p * (P.p + 1) * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2)) ^ 2 * x := by ring
      _ < 6 * n ^ 2 * K ^ 4 := hesc
  simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | hx_rest
  · -- `x = P.p`
    have hp11 : 361 ^ 6 * P.p ^ 11 < 6 * 127 ^ 6 * n ^ 2 * K ^ 4 := by
      have h6 := Nat.pow_le_pow_left h361 6
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12) ?_
      calc q ^ 12 * (361 ^ 6 * P.p ^ 11) = (361 * P.p) ^ 6 * (P.p ^ 4 * q ^ 12 * P.p) := by ring
        _ ≤ (127 * q ^ 2) ^ 6 * (P.p ^ 4 * q ^ 12 * P.p) := Nat.mul_le_mul_right _ h6
        _ < (127 * q ^ 2) ^ 6 * (6 * n ^ 2 * K ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hesc_p4 (by positivity)
        _ = q ^ 12 * (6 * 127 ^ 6 * n ^ 2 * K ^ 4) := by ring
    exact rad92_of_p_n_K (a := 11) (b := 2) (c := 4)
      (C₀ := 361 ^ 6) (D₀ := 6 * 127 ^ 6)
      hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp11
  · -- `x ∈ {q, r₁, r₂}` ⇒ `q ≤ x`
    have hq_le_x : q ≤ x := by
      rcases hx_rest with rfl | rfl | rfl
      · exact le_rfl
      · exact hq_lt_r₁.le
      · exact hq_lt_r₂.le
    have hp4q13 : P.p ^ 4 * q ^ 13 < 6 * n ^ 2 * K ^ 4 := by
      calc P.p ^ 4 * q ^ 13 = P.p ^ 4 * q ^ 12 * q := by ring
        _ ≤ P.p ^ 4 * q ^ 12 * x := Nat.mul_le_mul_left _ hq_le_x
        _ < 6 * n ^ 2 * K ^ 4 := hesc_p4
    have hp21 : 361 ^ 13 * P.p ^ 21 < 36 * 127 ^ 13 * n ^ 4 * K ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hp4q13 (by decide : 2 ≠ 0)
      have h13 := Nat.pow_le_pow_left h361 13
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26) ?_
      calc q ^ 26 * (361 ^ 13 * P.p ^ 21) = (361 * P.p) ^ 13 * (P.p ^ 4 * q ^ 13) ^ 2 := by ring
        _ ≤ (127 * q ^ 2) ^ 13 * (P.p ^ 4 * q ^ 13) ^ 2 := Nat.mul_le_mul_right _ h13
        _ < (127 * q ^ 2) ^ 13 * (6 * n ^ 2 * K ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = q ^ 26 * (36 * 127 ^ 13 * n ^ 4 * K ^ 8) := by ring
    exact rad92_of_p_n_K (a := 21) (b := 4) (c := 8)
      (C₀ := 361 ^ 13) (D₀ := 36 * 127 ^ 13)
      hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp21

/-- Helper: `P.p ^ 2 * d_B < 2 * n` directly from the unitary factorization `B * A = P.m`. -/
private theorem p_sq_mul_dB_lt_two_n_c2a
    {n B A : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hBA_eq : B * A = P.m) :
    P.p ^ 2 * (B ^ 2 / Nat.gcd (P.s * P.v ^ 2) (B ^ 2)) < 2 * n := by
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hBA_eq; omega
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hBA_eq; omega
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  set g := Nat.gcd h (B ^ 2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hh_pos
  set d_B := B ^ 2 / g
  have hdB_pos : 0 < d_B :=
    Nat.div_pos (Nat.le_of_dvd (pow_pos hB_pos 2) (Nat.gcd_dvd_right _ _)) hg_pos
  have hg_dB : g * d_B = B ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hg_h : g * (h / g) = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h (B ^ 2))
  have hcop : Nat.Coprime (h / g) d_B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
    have : B ^ 2 * A ^ 2 = P.m ^ 2 := by rw [← hBA_eq]; ring
    rw [this, hm2_eq]; exact dvd_mul_right _ _
  have hhg_dvd : h / g ∣ A ^ 2 := by
    have h1 : g * (h / g) ∣ g * (d_B * A ^ 2) := by
      rw [hg_h, ← mul_assoc, hg_dB]; exact hh_dvd
    have h2 : h / g ∣ d_B * A ^ 2 := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  have hhg_le : h / g ≤ A ^ 2 := Nat.le_of_dvd (pow_pos hA_pos 2) hhg_dvd
  have hhdB_le : h * d_B ≤ P.m ^ 2 := by
    calc h * d_B = (h / g) * (g * d_B) := by rw [← mul_assoc, mul_comm (h / g) g, hg_h]
      _ = (h / g) * B ^ 2 := by rw [hg_dB]
      _ ≤ A ^ 2 * B ^ 2 := Nat.mul_le_mul_right _ hhg_le
      _ = (B * A) ^ 2 := by ring
      _ = P.m ^ 2 := by rw [hBA_eq]
  calc P.p ^ 2 * d_B = (P.p * d_B) * P.p := by ring
    _ < (P.p * d_B) * (P.p + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (Nat.mul_pos P.hp_prime.pos hdB_pos)
    _ = 2 * P.p * (h * d_B) := by rw [hp1]; ring
    _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hhdB_le
    _ = 2 * n := by rw [mul_assoc, ← hn1]

/-- Unified `43/72` escape finisher for `x = P.p`: `a = 11, b = 2, c = 4` (`13/22 < 43/72`). -/
private theorem c2_A0_escape_xp_rad72
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hesc : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p < 24 * n ^ 2 * (P.m / radical P.m) ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  set K : ℕ := P.m / radical P.m
  have hPpos := P.hp_prime.pos
  have h4p5q12 : 4 * P.p ^ 5 * q ^ 12 < 13824 * n ^ 2 * K ^ 4 := by
    have h1 : 4 * q ^ 2 < 9 * r₁ ^ 4 := by
      calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
        _ < (3 * r₁ ^ 2) ^ 2 := Nat.pow_lt_pow_left h2q_3r1 (by decide)
        _ = 9 * r₁ ^ 4 := by ring
    have h2 : q ^ 6 < 64 * r₂ ^ 6 := by
      calc q ^ 6 < (2 * r₂) ^ 6 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 64 * r₂ ^ 6 := by ring
    calc 4 * P.p ^ 5 * q ^ 12 = (P.p ^ 5 * q ^ 4) * (4 * q ^ 2) * q ^ 6 := by ring
      _ < (P.p ^ 5 * q ^ 4) * (9 * r₁ ^ 4) * (64 * r₂ ^ 6) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (pow_pos hPpos 5) (pow_pos hq_pos 4))) h2
      _ = 576 * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p) := by ring
      _ < 576 * (24 * n ^ 2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hesc (by decide)
      _ = 13824 * n ^ 2 * K ^ 4 := by ring
  have hp11 : 4 * 361 ^ 6 * P.p ^ 11 < 13824 * 127 ^ 6 * n ^ 2 * K ^ 4 := by
    have h6 := Nat.pow_le_pow_left h361 6
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12) ?_
    calc q ^ 12 * (4 * 361 ^ 6 * P.p ^ 11) = (361 * P.p) ^ 6 * (4 * P.p ^ 5 * q ^ 12) := by ring
      _ ≤ (127 * q ^ 2) ^ 6 * (4 * P.p ^ 5 * q ^ 12) := Nat.mul_le_mul_right _ h6
      _ < (127 * q ^ 2) ^ 6 * (13824 * n ^ 2 * K ^ 4) :=
          Nat.mul_lt_mul_of_pos_left h4p5q12 (by positivity)
      _ = q ^ 12 * (13824 * 127 ^ 6 * n ^ 2 * K ^ 4) := by ring
  exact rad92_of_p_n_K (a := 11) (b := 2) (c := 4)
    (C₀ := 4 * 361 ^ 6) (D₀ := 13824 * 127 ^ 6)
    hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp11

/-- Unified `43/72` 1-step `z`-chase escape finisher for BOTH `C2-A0.W1` and `C2-A0.S1`
(Oracle 1 airtight fix: zero `twin_root_disjunction`!).
Given `S₀` with `q^4 * r₁^4 * r₂^6 < 4 * d_B₀^2` and every `u ∈ S₀` satisfying
`q < 4 * u ∨ q < 3 * u^2`, splits on `x ∈ insert P.p S₀`:
- `x = P.p`: `13/22 < 43/72`
- `q < 4 * x` (`q, r₂, y`): `25/42 < 43/72` (no chase!)
- `q < 3 * x^2` (`r₁, a`): chases `z ∈ A.primeFactors` (`x ∣ σ(z^(2 e_z))`) one step:
  - `2 ≤ e_z`: `13/22 < 43/72` (`a = 11, b = 2, c = 16`)
  - `e_z = 1, z ∤ h`: `25/42 < 43/72` (`a = 21, b = 4, c = 0`)
  - `e_z = 1, z ∥ h`: invokes `master_unitary_v1_escape_bound` on `S₁ = insert z S₀`, closing
    `x₂ = P.p` at `13/22` and ALL `x₂ ∈ S₁` uniformly via `4 * q < 27 * x₂^4` at
    `99/166 < 43/72` (`a = 83, b = 16, c = 32`, margin `+147.45` decades)! -/
private theorem c2_A0_S0_escape_rad72
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ u ∈ S₀, u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
      ¬ (u ^ 2 ∣ P.s * P.v ^ 2))
    (hS₀_ub : ∀ u ∈ S₀, q < 4 * u ∨ q < 3 * u ^ 2)
    (hdB_rel : q ^ 4 * r₁ ^ 4 * r₂ ^ 6 <
      4 * ((∏ u ∈ S₀, u) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ u ∈ S₀, u) ^ 2)) ^ 2) :
    (radical n) ^ 62 < n ^ 37 := by
  classical
  set K : ℕ := P.m / radical P.m
  set h : ℕ := P.s * P.v ^ 2
  set B₀ : ℕ := ∏ u ∈ S₀, u
  set d_B₀ : ℕ := B₀ ^ 2 / Nat.gcd h (B₀ ^ 2)
  have hPpos := P.hp_prime.pos
  have hp_le : P.p ^ 4 ≤ (P.p * (P.p + 1)) ^ 2 := by
    have : P.p ^ 2 ≤ P.p * (P.p + 1) := by nlinarith only [hPpos]
    calc P.p ^ 4 = (P.p ^ 2) ^ 2 := by ring
      _ ≤ (P.p * (P.p + 1)) ^ 2 := Nat.pow_le_pow_left this 2
  obtain ⟨⟨hcop_BA, hBA_eq, _⟩, hdB_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound_all, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hbase_dB₀ : P.p ^ 2 * d_B₀ < 2 * n := by
    have h1 := p_sq_mul_dB_lt_two_n_c2a P hα1 hBA_eq
    simpa only [hdB_eq] using h1
  have hbase16 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 < 16 * n ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hbase_dB₀ (by decide : 2 ≠ 0)
    calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6
        = P.p ^ 4 * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
      _ < P.p ^ 4 * (4 * d_B₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hdB_rel (pow_pos hPpos 4)
      _ = 4 * (P.p ^ 2 * d_B₀) ^ 2 := by ring
      _ < 4 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 16 * n ^ 2 := by ring
  have hesc_raw := (hbound_all x z hzA hxz).1
  rw [hdB_eq] at hesc_raw
  rcases Finset.mem_insert.mp hx_mem with rfl | hx_S₀
  · -- `x = P.p`: `13/22 < 43/72`
    have hesc24 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p < 24 * n ^ 2 * K ^ 4 := by
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p
          = (P.p ^ 4 * P.p) * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
        _ < (P.p ^ 4 * P.p) * (4 * d_B₀ ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hdB_rel (Nat.mul_pos (pow_pos hPpos 4) hPpos)
        _ = 4 * (P.p ^ 4 * d_B₀ ^ 2 * P.p) := by ring
        _ ≤ 4 * ((P.p * (P.p + 1)) ^ 2 * d_B₀ ^ 2 * P.p) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right P.p (Nat.mul_le_mul_right _ hp_le))
        _ = 4 * ((P.p * (P.p + 1) * d_B₀) ^ 2 * P.p) := by ring
        _ < 4 * (6 * n ^ 2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hesc_raw (by decide)
        _ = 24 * n ^ 2 * K ^ 4 := by ring
    exact c2_A0_escape_xp_rad72 hodd hperf P hα1 hq_pos h361 h2q_3r1 hq_lt_2r₂ hesc24
  · -- `x ∈ S₀`
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS₀ x hx_S₀).1
    rcases hS₀_ub x hx_S₀ with hq_4x | hq_3x2
    · -- `q < 4 * x` (`x ∈ {q, r₂, y}`): direct `25/42 < 43/72` (`a = 21, b = 4, c = 8`), zero chase!
      have hesc24 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * x < 24 * n ^ 2 * K ^ 4 := by
        calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * x
            = (P.p ^ 4 * x) * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
          _ < (P.p ^ 4 * x) * (4 * d_B₀ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hdB_rel (Nat.mul_pos (pow_pos hPpos 4) hx_p.pos)
          _ = 4 * (P.p ^ 4 * d_B₀ ^ 2 * x) := by ring
          _ ≤ 4 * ((P.p * (P.p + 1)) ^ 2 * d_B₀ ^ 2 * x) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right x (Nat.mul_le_mul_right _ hp_le))
          _ = 4 * ((P.p * (P.p + 1) * d_B₀) ^ 2 * x) := by ring
          _ < 4 * (6 * n ^ 2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hesc_raw (by decide)
          _ = 24 * n ^ 2 * K ^ 4 := by ring
      have hsq := Nat.pow_lt_pow_left hesc24 (by decide : 2 ≠ 0)
      have h1 : 16 * q ^ 4 < 81 * r₁ ^ 8 := by
        calc 16 * q ^ 4 = (2 * q) ^ 4 := by ring
          _ < (3 * r₁ ^ 2) ^ 4 := Nat.pow_lt_pow_left h2q_3r1 (by decide)
          _ = 81 * r₁ ^ 8 := by ring
      have h2 : q ^ 12 < 4096 * r₂ ^ 12 := by
        calc q ^ 12 < (2 * r₂) ^ 12 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
          _ = 4096 * r₂ ^ 12 := by ring
      have h3 : q ^ 2 < 16 * x ^ 2 := by
        calc q ^ 2 < (4 * x) ^ 2 := Nat.pow_lt_pow_left hq_4x (by decide)
          _ = 16 * x ^ 2 := by ring
      have h16 : 16 * P.p ^ 8 * q ^ 26 < 24 ^ 2 * 81 * 4096 * 16 * n ^ 4 * K ^ 8 := by
        calc 16 * P.p ^ 8 * q ^ 26
            = (P.p ^ 8 * q ^ 8) * (16 * q ^ 4) * q ^ 12 * q ^ 2 := by ring
          _ < (P.p ^ 8 * q ^ 8) * (81 * r₁ ^ 8) * (4096 * r₂ ^ 12) * (16 * x ^ 2) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (pow_pos hPpos 8) (pow_pos hq_pos 8)))
                  h2)
                h3
          _ = (81 * 4096 * 16) * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * x) ^ 2 := by ring
          _ < (81 * 4096 * 16) * (24 * n ^ 2 * K ^ 4) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 24 ^ 2 * 81 * 4096 * 16 * n ^ 4 * K ^ 8 := by ring
      have hp21 : 16 * 361 ^ 13 * P.p ^ 21 <
          24 ^ 2 * 81 * 4096 * 16 * 127 ^ 13 * n ^ 4 * K ^ 8 := by
        have h13 := Nat.pow_le_pow_left h361 13
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26) ?_
        calc q ^ 26 * (16 * 361 ^ 13 * P.p ^ 21)
            = (361 * P.p) ^ 13 * (16 * P.p ^ 8 * q ^ 26) := by ring
          _ ≤ (127 * q ^ 2) ^ 13 * (16 * P.p ^ 8 * q ^ 26) := Nat.mul_le_mul_right _ h13
          _ < (127 * q ^ 2) ^ 13 * (24 ^ 2 * 81 * 4096 * 16 * n ^ 4 * K ^ 8) :=
              Nat.mul_lt_mul_of_pos_left h16 (by positivity)
          _ = q ^ 26 * (24 ^ 2 * 81 * 4096 * 16 * 127 ^ 13 * n ^ 4 * K ^ 8) := by ring
      exact rad92_of_p_n_K (a := 21) (b := 4) (c := 8)
        (C₀ := 16 * 361 ^ 13) (D₀ := 24 ^ 2 * 81 * 4096 * 16 * 127 ^ 13)
        hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp21
    · -- `q < 3 * x ^ 2` (`x ∈ {r₁, a}`): 1-step `z`-chase!
      have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hzA
      have hz_dvd_A : z ∣ P.m / (B₀ * ∏ u ∈ P.m.primeFactors.filter
          (fun u ↦ P.m.factorization u = 1 ∧ u ^ 2 ∣ h), u) := Nat.dvd_of_mem_primeFactors hzA
      have hz_dvd_m : z ∣ P.m := dvd_trans hz_dvd_A ⟨_, by rw [mul_comm]; exact hBA_eq.symm⟩
      have hm_pos : 0 < P.m := m_pos_oc P
      have hz_mem : z ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_p, hz_dvd_m, hm_pos.ne'⟩
      have hz_ge1 : 1 ≤ P.m.factorization z :=
        (hz_p.dvd_iff_one_le_factorization hm_pos.ne').mp hz_dvd_m
      by_cases hez2 : 2 ≤ P.m.factorization z
      · -- Subcase 3a: `2 ≤ e_z` ⇒ `54 * x < K^4`, `54^2 * q < 3 * K^8`, `a = 11, b = 2, c = 16`
        have h54x : 54 * x < K ^ 4 := uniform_fiftyfour_lt_K_pow4_c2a hodd hperf P hz_mem hez2 hxz
        have hK_pos : 0 < K := by
          obtain ⟨h15_K, _⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1; omega
        have hqK8 : 54 ^ 2 * q < 3 * K ^ 8 := by
          have hsq := Nat.pow_lt_pow_left h54x (by decide : 2 ≠ 0)
          calc 54 ^ 2 * q < 54 ^ 2 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left hq_3x2 (by decide)
            _ = 3 * (54 * x) ^ 2 := by ring
            _ < 3 * (K ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 3 * K ^ 8 := by ring
        have h1 : 4 * q ^ 2 < 9 * r₁ ^ 4 := by
          calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
            _ < (3 * r₁ ^ 2) ^ 2 := Nat.pow_lt_pow_left h2q_3r1 (by decide)
            _ = 9 * r₁ ^ 4 := by ring
        have h2 : q ^ 6 < 64 * r₂ ^ 6 := by
          calc q ^ 6 < (2 * r₂) ^ 6 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
            _ = 64 * r₂ ^ 6 := by ring
        have h3 : 54 ^ 4 * q ^ 2 < 9 * K ^ 16 := by
          calc 54 ^ 4 * q ^ 2 = (54 ^ 2 * q) ^ 2 := by ring
            _ < (3 * K ^ 8) ^ 2 := Nat.pow_lt_pow_left hqK8 (by decide)
            _ = 9 * K ^ 16 := by ring
        have h4p4 : 4 * 54 ^ 4 * P.p ^ 4 * q ^ 14 < 16 * 9 * 64 * 9 * n ^ 2 * K ^ 16 := by
          calc 4 * 54 ^ 4 * P.p ^ 4 * q ^ 14
              = (P.p ^ 4 * q ^ 4) * (4 * q ^ 2) * q ^ 6 * (54 ^ 4 * q ^ 2) := by ring
            _ < (P.p ^ 4 * q ^ 4) * (9 * r₁ ^ 4) * (64 * r₂ ^ 6) * (9 * K ^ 16) :=
                Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (pow_pos hPpos 4) (pow_pos hq_pos 4)))
                    h2)
                  h3
            _ = (9 * 64 * 9) * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6) * K ^ 16 := by ring
            _ < (9 * 64 * 9) * (16 * n ^ 2) * K ^ 16 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbase16 (by decide))
                  (by positivity)
            _ = 16 * 9 * 64 * 9 * n ^ 2 * K ^ 16 := by ring
        have hp11 : 4 * 54 ^ 4 * 361 ^ 7 * P.p ^ 11 <
            16 * 9 * 64 * 9 * 127 ^ 7 * n ^ 2 * K ^ 16 := by
          have h7 := Nat.pow_le_pow_left h361 7
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14) ?_
          calc q ^ 14 * (4 * 54 ^ 4 * 361 ^ 7 * P.p ^ 11)
              = (361 * P.p) ^ 7 * (4 * 54 ^ 4 * P.p ^ 4 * q ^ 14) := by ring
            _ ≤ (127 * q ^ 2) ^ 7 * (4 * 54 ^ 4 * P.p ^ 4 * q ^ 14) := Nat.mul_le_mul_right _ h7
            _ < (127 * q ^ 2) ^ 7 * (16 * 9 * 64 * 9 * n ^ 2 * K ^ 16) :=
                Nat.mul_lt_mul_of_pos_left h4p4 (by positivity)
            _ = q ^ 14 * (16 * 9 * 64 * 9 * 127 ^ 7 * n ^ 2 * K ^ 16) := by ring
        exact rad92_of_p_n_K (a := 11) (b := 2) (c := 16)
          (C₀ := 4 * 54 ^ 4 * 361 ^ 7) (D₀ := 16 * 9 * 64 * 9 * 127 ^ 7)
          hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp11
      · -- `e_z = 1`: `z ∉ S₀`, `¬ (z ^ 2 ∣ h)`, and `4 * q < 27 * z ^ 4`!
        have hez1 : P.m.factorization z = 1 := by omega
        have hz_not_S₀ : z ∉ S₀ := by
          intro hzS
          have hz_dvd_B : z ∣ B₀ * ∏ u ∈ P.m.primeFactors.filter
              (fun u ↦ P.m.factorization u = 1 ∧ u ^ 2 ∣ h), u :=
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun u ↦ u) hzS) _
          exact hz_p.not_dvd_one (hcop_BA.gcd_eq_one ▸ Nat.dvd_gcd hz_dvd_B hz_dvd_A)
        have hz2_nh : ¬ (z ^ 2 ∣ h) := by
          intro hz2
          have hz_V1 : z ∈ P.m.primeFactors.filter
              (fun u ↦ P.m.factorization u = 1 ∧ u ^ 2 ∣ h) :=
            Finset.mem_filter.mpr ⟨hz_mem, hez1, hz2⟩
          have hz_dvd_B : z ∣ B₀ * ∏ u ∈ P.m.primeFactors.filter
              (fun u ↦ P.m.factorization u = 1 ∧ u ^ 2 ∣ h), u :=
            dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun u ↦ u) hz_V1) _
          exact hz_p.not_dvd_one (hcop_BA.gcd_eq_one ▸ Nat.dvd_gcd hz_dvd_B hz_dvd_A)
        have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hz_mem
        have hxz_quad : x ∣ z ^ 2 + z + 1 := by
          rwa [hez1, mul_one, sigma_one_prime_sq_c2a hz_p] at hxz
        have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hxz_quad))
            (two_mul_quad_lt_three_sq_c2a hz_p hz_odd)
        have h4q_27z4 : 4 * q < 27 * z ^ 4 := by
          have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
          calc 4 * q < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left hq_3x2 (by decide)
            _ = 3 * (2 * x) ^ 2 := by ring
            _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 27 * z ^ 4 := by ring
        set S₁ : Finset ℕ := insert z S₀
        have hS₁ : ∀ u ∈ S₁, u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
            ¬ (u ^ 2 ∣ h) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu₀
          · exact ⟨hz_mem, hez1, hz2_nh⟩
          · exact hS₀ u hu₀
        have hB₁_eq : ∏ u ∈ S₁, u = z * B₀ := Finset.prod_insert hz_not_S₀
        have hcop_zB₀ : Nat.Coprime (z ^ 2) (B₀ ^ 2) := by
          refine (Nat.Coprime.prod_right fun u hu ↦ ?_).pow 2 2
          exact (Nat.coprime_primes hz_p (Nat.prime_of_mem_primeFactors (hS₀ u hu).1)).mpr
            (fun hzu ↦ hz_not_S₀ (hzu ▸ hu))
        have hgcd_S₁ : Nat.gcd h ((z * B₀) ^ 2) = Nat.gcd h (z ^ 2) * Nat.gcd h (B₀ ^ 2) := by
          rw [mul_pow, gcd_mul_of_coprime_c2a hcop_zB₀]
        obtain ⟨⟨_, hBA₁_eq, _⟩, hdB₁_eq, ⟨x₂, hx₂_mem, z₂, hz₂A, hx₂z₂⟩, hbound₁_all, _⟩ :=
          master_unitary_v1_escape_bound hodd hperf P hα1 S₁ hS₁
        by_cases hzh : z ∣ h
        · -- Subcase 3c: `z ∥ h` (`z ∈ S₁`): `d_B₁ = z * d_B₀`, escape on `S₁`!
          have hgcd_z : Nat.gcd h (z ^ 2) = z := gcd_prime_sq_of_par_c2a hz_p hzh hz2_nh
          have hdB₁_val : (∏ u ∈ S₁, u) ^ 2 / Nat.gcd h ((∏ u ∈ S₁, u) ^ 2) = z * d_B₀ := by
            rw [hB₁_eq, hgcd_S₁, hgcd_z]
            have h1 : (z * B₀) ^ 2 = (z * B₀ ^ 2) * z := by ring
            have h2 : z * Nat.gcd h (B₀ ^ 2) = Nat.gcd h (B₀ ^ 2) * z := mul_comm _ _
            rw [h1, h2, Nat.mul_div_mul_right _ _ hz_p.pos]
            exact Nat.mul_div_assoc z (Nat.gcd_dvd_right h (B₀ ^ 2))
          have hesc₁_raw := (hbound₁_all x₂ z₂ hz₂A hx₂z₂).1
          rw [hdB₁_eq, hdB₁_val] at hesc₁_raw
          rcases Finset.mem_insert.mp hx₂_mem with rfl | hx₂_S₁
          · -- `x₂ = P.p`: drop `z^2 ≥ 1`, reuse `c2_A0_escape_xp_rad72` (`13/22`)!
            have hesc24 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p < 24 * n ^ 2 * K ^ 4 := by
              have hz2_ge1 : 1 ≤ z ^ 2 := Nat.one_le_pow 2 z hz_p.pos
              calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * P.p
                  = (P.p ^ 4 * P.p) * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
                _ < (P.p ^ 4 * P.p) * (4 * d_B₀ ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hdB_rel (Nat.mul_pos (pow_pos hPpos 4) hPpos)
                _ = 4 * (P.p ^ 4 * 1 * d_B₀ ^ 2 * P.p) := by ring
                _ ≤ 4 * ((P.p * (P.p + 1)) ^ 2 * z ^ 2 * d_B₀ ^ 2 * P.p) :=
                    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right P.p (Nat.mul_le_mul_right _
                      (Nat.mul_le_mul hp_le hz2_ge1)))
                _ = 4 * ((P.p * (P.p + 1) * (z * d_B₀)) ^ 2 * P.p) := by ring
                _ < 4 * (6 * n ^ 2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hesc₁_raw (by decide)
                _ = 24 * n ^ 2 * K ^ 4 := by ring
            exact c2_A0_escape_xp_rad72 hodd hperf P hα1 hq_pos h361 h2q_3r1 hq_lt_2r₂ hesc24
          · -- `x₂ ∈ S₁ = insert z S₀`: ALL `x₂` satisfy `4 * q < 27 * x₂ ^ 4` → `99/166 < 43/72`!
            have hx₂_p : x₂.Prime := Nat.prime_of_mem_primeFactors (hS₁ x₂ hx₂_S₁).1
            have h4q_27x2 : 4 * q < 27 * x₂ ^ 4 := by
              rcases Finset.mem_insert.mp hx₂_S₁ with rfl | hx₂_S₀
              · exact h4q_27z4
              · have hx₂_ge1 : 1 ≤ x₂ := hx₂_p.pos
                have hx₂_le_sq : x₂ ≤ x₂ ^ 2 := by nlinarith only [hx₂_ge1]
                have hx₂_sq_le_4 : x₂ ^ 2 ≤ x₂ ^ 4 := by
                  calc x₂ ^ 2 = x₂ ^ 2 * 1 := by ring
                    _ ≤ x₂ ^ 2 * x₂ ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 x₂ hx₂_ge1)
                    _ = x₂ ^ 4 := by ring
                rcases hS₀_ub x₂ hx₂_S₀ with h4 | h3
                · calc 4 * q < 4 * (4 * x₂) := Nat.mul_lt_mul_of_pos_left h4 (by decide)
                    _ = 16 * x₂ := by ring
                    _ ≤ 27 * x₂ ^ 4 := by nlinarith only [hx₂_le_sq, hx₂_sq_le_4]
                · calc 4 * q < 4 * (3 * x₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h3 (by decide)
                    _ = 12 * x₂ ^ 2 := by ring
                    _ ≤ 27 * x₂ ^ 4 := by nlinarith only [hx₂_sq_le_4]
            have hesc24 : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 2 * x₂ < 24 * n ^ 2 * K ^ 4 := by
              calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 2 * x₂
                  = (P.p ^ 4 * z ^ 2 * x₂) * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
                _ < (P.p ^ 4 * z ^ 2 * x₂) * (4 * d_B₀ ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hdB_rel
                      (Nat.mul_pos (Nat.mul_pos (pow_pos hPpos 4) (pow_pos hz_p.pos 2)) hx₂_p.pos)
                _ = 4 * (P.p ^ 4 * z ^ 2 * d_B₀ ^ 2 * x₂) := by ring
                _ ≤ 4 * ((P.p * (P.p + 1)) ^ 2 * z ^ 2 * d_B₀ ^ 2 * x₂) :=
                    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right x₂ (Nat.mul_le_mul_right _
                      (Nat.mul_le_mul_right _ hp_le)))
                _ = 4 * ((P.p * (P.p + 1) * (z * d_B₀)) ^ 2 * x₂) := by ring
                _ < 4 * (6 * n ^ 2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hesc₁_raw (by decide)
                _ = 24 * n ^ 2 * K ^ 4 := by ring
            have h8th := Nat.pow_lt_pow_left hesc24 (by decide : 8 ≠ 0)
            have h1 : 2 ^ 16 * q ^ 16 < 3 ^ 16 * r₁ ^ 32 := by
              calc 2 ^ 16 * q ^ 16 = (2 * q) ^ 16 := by ring
                _ < (3 * r₁ ^ 2) ^ 16 := Nat.pow_lt_pow_left h2q_3r1 (by decide)
                _ = 3 ^ 16 * r₁ ^ 32 := by ring
            have h2 : q ^ 48 < 2 ^ 48 * r₂ ^ 48 := by
              calc q ^ 48 < (2 * r₂) ^ 48 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
                _ = 2 ^ 48 * r₂ ^ 48 := by ring
            have h3 : 4 ^ 4 * q ^ 4 < 27 ^ 4 * z ^ 16 := by
              calc 4 ^ 4 * q ^ 4 = (4 * q) ^ 4 := by ring
                _ < (27 * z ^ 4) ^ 4 := Nat.pow_lt_pow_left h4q_27z4 (by decide)
                _ = 27 ^ 4 * z ^ 16 := by ring
            have h4 : 4 ^ 2 * q ^ 2 < 27 ^ 2 * x₂ ^ 8 := by
              calc 4 ^ 2 * q ^ 2 = (4 * q) ^ 2 := by ring
                _ < (27 * x₂ ^ 4) ^ 2 := Nat.pow_lt_pow_left h4q_27x2 (by decide)
                _ = 27 ^ 2 * x₂ ^ 8 := by ring
            have hmid : 2 ^ 16 * 4 ^ 4 * 4 ^ 2 * P.p ^ 32 * q ^ 102 <
                24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * n ^ 16 * K ^ 32 := by
              calc 2 ^ 16 * 4 ^ 4 * 4 ^ 2 * P.p ^ 32 * q ^ 102
                  = (P.p ^ 32 * q ^ 32) * (2 ^ 16 * q ^ 16) * q ^ 48 *
                      (4 ^ 4 * q ^ 4) * (4 ^ 2 * q ^ 2) := by ring
                _ < (P.p ^ 32 * q ^ 32) * (3 ^ 16 * r₁ ^ 32) * (2 ^ 48 * r₂ ^ 48) *
                      (27 ^ 4 * z ^ 16) * (27 ^ 2 * x₂ ^ 8) :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt
                          (Nat.mul_lt_mul_of_pos_left h1
                            (Nat.mul_pos (pow_pos hPpos 32) (pow_pos hq_pos 32)))
                          h2)
                        h3)
                      h4
                _ = (3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2) *
                      (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 2 * x₂) ^ 8 := by ring
                _ < (3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2) * (24 * n ^ 2 * K ^ 4) ^ 8 :=
                    Nat.mul_lt_mul_of_pos_left h8th (by positivity)
                _ = 24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * n ^ 16 * K ^ 32 := by ring
            have hp83 : 2 ^ 16 * 4 ^ 4 * 4 ^ 2 * 361 ^ 51 * P.p ^ 83 <
                24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * 127 ^ 51 * n ^ 16 * K ^ 32 := by
              have h51 := Nat.pow_le_pow_left h361 51
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 102) ?_
              calc q ^ 102 * (2 ^ 16 * 4 ^ 4 * 4 ^ 2 * 361 ^ 51 * P.p ^ 83)
                  = (361 * P.p) ^ 51 * (2 ^ 16 * 4 ^ 4 * 4 ^ 2 * P.p ^ 32 * q ^ 102) := by ring
                _ ≤ (127 * q ^ 2) ^ 51 * (2 ^ 16 * 4 ^ 4 * 4 ^ 2 * P.p ^ 32 * q ^ 102) :=
                    Nat.mul_le_mul_right _ h51
                _ < (127 * q ^ 2) ^ 51 *
                      (24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * n ^ 16 * K ^ 32) :=
                    Nat.mul_lt_mul_of_pos_left hmid (by positivity)
                _ = q ^ 102 *
                      (24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * 127 ^ 51 * n ^ 16 * K ^ 32) := by
                    ring
            exact rad92_of_p_n_K (a := 83) (b := 16) (c := 32)
              (C₀ := 2 ^ 16 * 4 ^ 4 * 4 ^ 2 * 361 ^ 51)
              (D₀ := 24 ^ 8 * 3 ^ 16 * 2 ^ 48 * 27 ^ 4 * 27 ^ 2 * 127 ^ 51)
              hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp83
        · -- Subcase 3b: `z ∤ h` (`z ∈ W₁`): `d_B₁ = z^2 * d_B₀`, direct `25/42 < 43/72` (`c = 0`)!
          have hgcd_z1 : Nat.gcd h (z ^ 2) = 1 :=
            ((hz_p.coprime_iff_not_dvd.mpr hzh).symm.pow_right 2).gcd_eq_one
          have hdB₁_val : (∏ u ∈ S₁, u) ^ 2 / Nat.gcd h ((∏ u ∈ S₁, u) ^ 2) = z ^ 2 * d_B₀ := by
            rw [hB₁_eq, hgcd_S₁, hgcd_z1, one_mul, mul_pow]
            exact Nat.mul_div_assoc (z ^ 2) (Nat.gcd_dvd_right h (B₀ ^ 2))
          have hbase_S₁ : P.p ^ 2 * (z ^ 2 * d_B₀) < 2 * n := by
            have h1 := p_sq_mul_dB_lt_two_n_c2a P hα1 hBA₁_eq
            rw [hdB₁_eq, hdB₁_val] at h1
            exact h1
          have hbase_z : P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 4 < 16 * n ^ 2 := by
            have hsq := Nat.pow_lt_pow_left hbase_S₁ (by decide : 2 ≠ 0)
            calc P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 4
                = (P.p ^ 4 * z ^ 4) * (q ^ 4 * r₁ ^ 4 * r₂ ^ 6) := by ring
              _ < (P.p ^ 4 * z ^ 4) * (4 * d_B₀ ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hdB_rel (Nat.mul_pos (pow_pos hPpos 4) (pow_pos hz_p.pos 4))
              _ = 4 * (P.p ^ 2 * (z ^ 2 * d_B₀)) ^ 2 := by ring
              _ < 4 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 16 * n ^ 2 := by ring
          have hsq := Nat.pow_lt_pow_left hbase_z (by decide : 2 ≠ 0)
          have h1 : 16 * q ^ 4 < 81 * r₁ ^ 8 := by
            calc 16 * q ^ 4 = (2 * q) ^ 4 := by ring
              _ < (3 * r₁ ^ 2) ^ 4 := Nat.pow_lt_pow_left h2q_3r1 (by decide)
              _ = 81 * r₁ ^ 8 := by ring
          have h2 : q ^ 12 < 4096 * r₂ ^ 12 := by
            calc q ^ 12 < (2 * r₂) ^ 12 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
              _ = 4096 * r₂ ^ 12 := by ring
          have h3 : 16 * q ^ 2 < 729 * z ^ 8 := by
            calc 16 * q ^ 2 = (4 * q) ^ 2 := by ring
              _ < (27 * z ^ 4) ^ 2 := Nat.pow_lt_pow_left h4q_27z4 (by decide)
              _ = 729 * z ^ 8 := by ring
          have h256 : 16 * 16 * P.p ^ 8 * q ^ 26 < 16 ^ 2 * 81 * 4096 * 729 * n ^ 4 := by
            calc 16 * 16 * P.p ^ 8 * q ^ 26
                = (P.p ^ 8 * q ^ 8) * (16 * q ^ 4) * q ^ 12 * (16 * q ^ 2) := by ring
              _ < (P.p ^ 8 * q ^ 8) * (81 * r₁ ^ 8) * (4096 * r₂ ^ 12) * (729 * z ^ 8) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (pow_pos hPpos 8) (pow_pos hq_pos 8)))
                      h2)
                    h3
              _ = (81 * 4096 * 729) * (P.p ^ 4 * q ^ 4 * r₁ ^ 4 * r₂ ^ 6 * z ^ 4) ^ 2 := by ring
              _ < (81 * 4096 * 729) * (16 * n ^ 2) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 16 ^ 2 * 81 * 4096 * 729 * n ^ 4 := by ring
          have hp21 : 16 * 16 * 361 ^ 13 * P.p ^ 21 <
              16 ^ 2 * 81 * 4096 * 729 * 127 ^ 13 * n ^ 4 := by
            have h13 := Nat.pow_le_pow_left h361 13
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26) ?_
            calc q ^ 26 * (16 * 16 * 361 ^ 13 * P.p ^ 21)
                = (361 * P.p) ^ 13 * (16 * 16 * P.p ^ 8 * q ^ 26) := by ring
              _ ≤ (127 * q ^ 2) ^ 13 * (16 * 16 * P.p ^ 8 * q ^ 26) := Nat.mul_le_mul_right _ h13
              _ < (127 * q ^ 2) ^ 13 * (16 ^ 2 * 81 * 4096 * 729 * n ^ 4) :=
                  Nat.mul_lt_mul_of_pos_left h256 (by positivity)
              _ = q ^ 26 * (16 ^ 2 * 81 * 4096 * 729 * 127 ^ 13 * n ^ 4) := by ring
          have _ := hr₁_pos; have _ := hr₂_pos
          exact rad92_of_p_n_K (a := 21) (b := 4) (c := 0)
            (C₀ := 16 * 16 * 361 ^ 13) (D₀ := 16 ^ 2 * 81 * 4096 * 729 * 127 ^ 13)
            hodd hperf P hα1 (by decide) (by decide) (by norm_num)
            (by simpa only [pow_zero, mul_one] using hp21)

private theorem c2_A0_W1_rad92
    {n q r₁ r₂ a : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ha_mem : a ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1)
    (hf₂1 : P.m.factorization r₂ = 1) (hfa1 : P.m.factorization a = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ha_neq : a ≠ q) (ha_ner1 : a ≠ r₁) (ha_ner2 : a ≠ r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) (ha_nh : ¬ (a ∣ P.s * P.v ^ 2))
    (hr₂_a : r₂ ∣ a ^ 2 + a + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have ha_odd : Odd a := odd_of_mem_m_primeFactors_oc hodd P ha_mem
  have h2r2_3a2 : 2 * r₂ < 3 * a ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hr₂_a))
      (two_mul_quad_lt_three_sq_c2a ha_p ha_odd)
  set S₀ : Finset ℕ := {q, r₁, r₂, a}
  have hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, fun h ↦ hr₂_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨ha_mem, hfa1, fun h ↦ ha_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hB₀_eq : ∏ x ∈ S₀, x = q * r₁ * r₂ * a := by
    have hq_not : q ∉ ({r₁, r₂, a} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hr₁_neq.symm, hr₂_neq.symm, ha_neq.symm⟩
    have hr1_not : r₁ ∉ ({r₂, a} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hlt.ne, ha_ner1.symm⟩
    rw [show S₀ = insert q (insert r₁ {r₂, a}) from rfl,
      Finset.prod_insert hq_not, Finset.prod_insert hr1_not, Finset.prod_pair ha_ner2.symm]
    ring
  have hcop_hB0 : Nat.Coprime (P.s * P.v ^ 2) ((q * r₁ * r₂ * a) ^ 2) :=
    ((((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.mul_right
        (hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm).mul_right
      (hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).symm).mul_right
      (ha_p.coprime_iff_not_dvd.mpr ha_nh).symm).pow_right 2
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * a ^ 2 := by
    rw [hB₀_eq, hcop_hB0.gcd_eq_one, Nat.div_one]; ring
  have hr2_sq_lt : r₂ ^ 2 < 4 * a ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h2r2_3a2 (by decide : 2 ≠ 0)
    have h4 : 4 * r₂ ^ 2 < 9 * a ^ 4 := by
      calc 4 * r₂ ^ 2 = (2 * r₂) ^ 2 := by ring
        _ < (3 * a ^ 2) ^ 2 := hsq
        _ = 9 * a ^ 4 := by ring
    omega
  have hdB_rel : q ^ 4 * r₁ ^ 4 * r₂ ^ 6 <
      4 * ((∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2)) ^ 2 := by
    rw [hdB_val]
    calc q ^ 4 * r₁ ^ 4 * r₂ ^ 6 = (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * r₂ ^ 2 := by ring
      _ < (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * (4 * a ^ 4) :=
          Nat.mul_lt_mul_of_pos_left hr2_sq_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hq_p.pos 4) (pow_pos hr₁_p.pos 4)) (pow_pos hr₂_p.pos 4))
      _ = 4 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * a ^ 2) ^ 2 := by ring
  have hS₀_ub : ∀ u ∈ S₀, q < 4 * u ∨ q < 3 * u ^ 2 := by
    intro u hu
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · left; have := hq_p.pos; omega
    · right; omega
    · left; omega
    · right; omega
  exact c2_A0_S0_escape_rad72 hodd hperf P hα1 hq_p.pos hr₁_p.pos hr₂_p.pos
    h361 h2q_3r1 hq_lt_2r₂ S₀ hS₀ hS₀_ub hdB_rel

private theorem c2_A0_S1_rad92
    {n q r₁ r₂ y : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hy_mem : y ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1)
    (hf₂1 : P.m.factorization r₂ = 1) (hfy1 : P.m.factorization y = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hy_neq : y ≠ q) (hy_ner1 : y ≠ r₁) (hy_ner2 : y ≠ r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2))
    (hy_h : y ∣ P.s * P.v ^ 2) (hy2_nh : ¬ (y ^ 2 ∣ P.s * P.v ^ 2))
    (hr₂_lt_2y : r₂ < 2 * y) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  set S₀ : Finset ℕ := {q, r₁, r₂, y}
  have hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, fun h ↦ hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₂_mem, hf₂1, fun h ↦ hr₂_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hy_mem, hfy1, hy2_nh⟩
  have hB₀_eq : ∏ x ∈ S₀, x = (q * r₁ * r₂) * y := by
    have hq_not : q ∉ ({r₁, r₂, y} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hr₁_neq.symm, hr₂_neq.symm, hy_neq.symm⟩
    have hr1_not : r₁ ∉ ({r₂, y} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hlt.ne, hy_ner1.symm⟩
    rw [show S₀ = insert q (insert r₁ {r₂, y}) from rfl,
      Finset.prod_insert hq_not, Finset.prod_insert hr1_not, Finset.prod_pair hy_ner2.symm]
    ring
  have hcop_qr_y : Nat.Coprime ((q * r₁ * r₂) ^ 2) (y ^ 2) :=
    ((((Nat.coprime_primes hq_p hy_p).mpr hy_neq.symm).mul_left
        ((Nat.coprime_primes hr₁_p hy_p).mpr hy_ner1.symm)).mul_left
      ((Nat.coprime_primes hr₂_p hy_p).mpr hy_ner2.symm)).pow 2 2
  have hcop_h_qr : Nat.Coprime (P.s * P.v ^ 2) ((q * r₁ * r₂) ^ 2) :=
    (((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.mul_right
        (hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm).mul_right
      (hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).symm).pow_right 2
  have hgcd_val : Nat.gcd (P.s * P.v ^ 2) (((q * r₁ * r₂) * y) ^ 2) = y := by
    rw [mul_pow, gcd_mul_of_coprime_c2a hcop_qr_y, hcop_h_qr.gcd_eq_one, one_mul,
      gcd_prime_sq_of_par_c2a hy_p hy_h hy2_nh]
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * y := by
    rw [hB₀_eq, hgcd_val]
    have hnum : ((q * r₁ * r₂) * y) ^ 2 = (q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * y) * y := by ring
    rw [hnum, Nat.mul_div_cancel _ hy_p.pos]
  have hr2_sq_lt : r₂ ^ 2 < 4 * y ^ 2 := by
    calc r₂ ^ 2 < (2 * y) ^ 2 := Nat.pow_lt_pow_left hr₂_lt_2y (by decide)
      _ = 4 * y ^ 2 := by ring
  have hdB_rel : q ^ 4 * r₁ ^ 4 * r₂ ^ 6 <
      4 * ((∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2)) ^ 2 := by
    rw [hdB_val]
    calc q ^ 4 * r₁ ^ 4 * r₂ ^ 6 = (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * r₂ ^ 2 := by ring
      _ < (q ^ 4 * r₁ ^ 4 * r₂ ^ 4) * (4 * y ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr2_sq_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hq_p.pos 4) (pow_pos hr₁_p.pos 4)) (pow_pos hr₂_p.pos 4))
      _ = 4 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * y) ^ 2 := by ring
  have hS₀_ub : ∀ u ∈ S₀, q < 4 * u ∨ q < 3 * u ^ 2 := by
    intro u hu
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · left; have := hq_p.pos; omega
    · right; omega
    · left; omega
    · left; omega
  exact c2_A0_S0_escape_rad72 hodd hperf P hα1 hq_p.pos hr₁_p.pos hr₂_p.pos
    h361 h2q_3r1 hq_lt_2r₂ S₀ hS₀ hS₀_ub hdB_rel

private theorem c2_A0_yv_exfalso
    {n r₂ x₁ x₂ : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp224 : 224 ≤ P.p) (hr₂_37 : 37 ≤ r₂) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (hx₁_mem : x₁ ∈ P.m.primeFactors) (hx₂_mem : x₂ ∈ P.m.primeFactors) (hx_lt : x₁ < x₂)
    (hx₁_h : x₁ ∣ P.s * P.v ^ 2) (hx₂_h : x₂ ^ 2 ∣ P.s * P.v ^ 2)
    (hr₂_x₁ : r₂ ∣ x₁ ^ 2 + x₁ + 1) (hr₂_lt_2x₂ : r₂ < 2 * x₂) : False := by
  have hx₁_p : x₁.Prime := Nat.prime_of_mem_primeFactors hx₁_mem
  have hx₂_p : x₂.Prime := Nat.prime_of_mem_primeFactors hx₂_mem
  have hx₁_odd : Odd x₁ := odd_of_mem_m_primeFactors_oc hodd P hx₁_mem
  have h2r2_3x1 : 2 * r₂ < 3 * x₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hr₂_x₁))
      (two_mul_quad_lt_three_sq_c2a hx₁_p hx₁_odd)
  have hcop : Nat.Coprime x₁ (x₂ ^ 2) := ((Nat.coprime_primes hx₁_p hx₂_p).mpr hx_lt.ne).pow_right 2
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have h2x1x2 : 2 * x₁ * x₂ ^ 2 ≤ P.p + 1 := by
    have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
    have hle := Nat.le_of_dvd hh_pos (hcop.mul_dvd_of_dvd_of_dvd hx₁_h hx₂_h)
    linarith
  have hr2_pow5 : r₂ ^ 5 < 6 * (P.p + 1) ^ 2 := by
    have h4 : r₂ ^ 4 < 16 * x₂ ^ 4 := by
      calc r₂ ^ 4 < (2 * x₂) ^ 4 := Nat.pow_lt_pow_left hr₂_lt_2x₂ (by decide)
        _ = 16 * x₂ ^ 4 := by ring
    refine Nat.lt_of_mul_lt_mul_left (a := 8) ?_
    calc 8 * r₂ ^ 5 = 4 * (2 * r₂) * r₂ ^ 4 := by ring
      _ < 4 * (3 * x₁ ^ 2) * (16 * x₂ ^ 4) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2r2_3x1 (by decide)) h4
      _ = 48 * (2 * x₁ * x₂ ^ 2) ^ 2 := by ring
      _ ≤ 48 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left h2x1x2 2)
      _ = 8 * (6 * (P.p + 1) ^ 2) := by ring
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have h224 : 224 * 361 * (P.p + 1) < 225 * 508 * r₂ ^ 2 := by
    calc 224 * 361 * (P.p + 1) = 361 * (224 * (P.p + 1)) := by ring
      _ ≤ 361 * (225 * P.p) := Nat.mul_le_mul_left 361 hp1_le
      _ = 225 * (361 * P.p) := by ring
      _ < 225 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by decide)
      _ = 225 * 508 * r₂ ^ 2 := by ring
  have hfinal : 224 ^ 2 * 361 ^ 2 * r₂ ^ 5 < 6 * 225 ^ 2 * 508 ^ 2 * r₂ ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h224 (by decide : 2 ≠ 0)
    calc 224 ^ 2 * 361 ^ 2 * r₂ ^ 5 < 224 ^ 2 * 361 ^ 2 * (6 * (P.p + 1) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr2_pow5 (by decide)
      _ = 6 * (224 * 361 * (P.p + 1)) ^ 2 := by ring
      _ < 6 * (225 * 508 * r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 6 * 225 ^ 2 * 508 ^ 2 * r₂ ^ 4 := by ring
  have hr2_lt : 224 ^ 2 * 361 ^ 2 * r₂ < 6 * 225 ^ 2 * 508 ^ 2 := by
    refine Nat.lt_of_mul_lt_mul_right (a := r₂ ^ 4) ?_
    calc (224 ^ 2 * 361 ^ 2 * r₂) * r₂ ^ 4 = 224 ^ 2 * 361 ^ 2 * r₂ ^ 5 := by ring
      _ < 6 * 225 ^ 2 * 508 ^ 2 * r₂ ^ 4 := hfinal
  have hcoef : 6 * 225 ^ 2 * 508 ^ 2 ≤ 224 ^ 2 * 361 ^ 2 * 37 := by norm_num
  have hge : 224 ^ 2 * 361 ^ 2 * 37 ≤ 224 ^ 2 * 361 ^ 2 * r₂ := Nat.mul_le_mul_left _ hr₂_37
  omega

/-- Complete proof of Branch `C2-A0` (`¬ (r₁ ∣ h) ∧ ¬ (r₂ ∣ h)`). -/
private theorem odd_perfect_case_C2_A0_sub_55_92
    {n q r₁ r₂ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hp224 : 224 ≤ P.p) (hq73 : 73 ≤ q) (hr₂_37 : 37 ≤ r₂)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hk_eq : q ^ 2 + q + 1 = k * P.p)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd : P.p ∣ q ^ 2 + q + 1 := ⟨k, by rw [hk_eq, mul_comm]⟩
  have hcap : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < 2 * n := by
    have h := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₁, r₂} : Finset ℕ) ∅
      (Finset.disjoint_empty_right _)
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hq_mem, hq_nh⟩
        · exact ⟨hr₁_mem, hr₁_nh⟩
        · exact ⟨hr₂_mem, hr₂_nh⟩)
      (by simp)
    have hq_not : q ∉ ({r₁, r₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hr₁_neq.symm, hr₂_neq.symm⟩
    rw [Finset.prod_insert hq_not, Finset.prod_pair hlt.ne, Finset.prod_empty, mul_one] at h
    calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 = P.p ^ 2 * (q * (r₁ * r₂)) ^ 2 := by ring
      _ < 2 * n := h
  rcases c2a_r2_sq_index_split P hα1 hq_mem he1 hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt
      hf₁1 hf₂1 hk_eq hr₂_nh with hr₂_k | ⟨t, ht_mem, het2, hr₂_t⟩ | hr₂_r1 | hr₂_U
  · exact c2a_r2_dvd_k_rad92 hodd hperf P hα1 hq_mem hr₂_mem hr₂_neq (by omega) hq_lt_2r₂
      hq_nh hr₂_nh hk_eq hr₂_k
  · exact c2_A0_m2_rad92 hodd hperf P hα1 hq_p.pos hr₁_p.pos hr₂_p.pos
      h361 h2q_3r1 hq_lt_2r₂ hcap (uniform_fiftyfour_lt_K_pow4_c2a hodd hperf P ht_mem het2 hr₂_t)
  · exact c2_A0_r2_dvd_r1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
      hr₁_neq hr₂_neq hlt h361 hq_nh hr₁_nh hr₂_nh hd1 hr₂_r1
  · rcases prime_sq_dvd_finset_prod_split_c2a hr₂_p hr₂_U with
        ⟨x, hxU, hr₂_sq_x⟩ | ⟨x₁, hx₁U, x₂, hx₂U, hx_lt, hr₂_x₁, hr₂_x₂⟩
    · have hx_R := (Finset.mem_filter.mp hxU).1
      have hfx1 : P.m.factorization x = 1 := (Finset.mem_filter.mp hxU).2
      have hx_ner2 : x ≠ r₂ := (Finset.mem_erase.mp hx_R).1
      have hx_ner1 : x ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).1
      have hx_neq : x ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).2).1
      have hx_mem : x ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).2).2
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
      have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc hodd P hx_mem
      by_cases hx_h : x ∣ P.s * P.v ^ 2
      · have hx2_nh : ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := fun hx2_h ↦
          c2_r2_sq_ndvd_sigma_v1_sq hodd hperf P hα1 hq_p hq_odd hp_dvd hr₁_p hr₁_odd
            hr₂_p hr₂_odd hlt hd1 hd2 hx_p.squarefree (Nat.dvd_of_mem_primeFactors hx_mem) hx2_h
            (by rwa [sigma_one_prime_sq_c2a hx_p])
        have hr2_lt_x : r₂ < x := (two_mul_sq_lt_sq_of_sq_dvd_phi3_c2a hr₂_p hx_p hx_odd hr₂_sq_x).2
        exact c2_A0_S1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx_mem
          he1 hf₁1 hf₂1 hfx1 hr₁_neq hr₂_neq hlt hx_neq hx_ner1 hx_ner2
          h361 h2q_3r1 hq_lt_2r₂ hq_nh hr₁_nh hr₂_nh hx_h hx2_nh (by omega)
      · exact c2_A0_W1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx_mem
          he1 hf₁1 hf₂1 hfx1 hr₁_neq hr₂_neq hlt hx_neq hx_ner1 hx_ner2
          h361 h2q_3r1 hq_lt_2r₂ hq_nh hr₁_nh hr₂_nh hx_h
          (dvd_trans (dvd_pow_self r₂ (by decide)) hr₂_sq_x)
    · have hx₁_R := (Finset.mem_filter.mp hx₁U).1
      have hfx₁1 : P.m.factorization x₁ = 1 := (Finset.mem_filter.mp hx₁U).2
      have hx₁_ner2 : x₁ ≠ r₂ := (Finset.mem_erase.mp hx₁_R).1
      have hx₁_ner1 : x₁ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).1
      have hx₁_neq : x₁ ≠ q :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).2).1
      have hx₁_mem : x₁ ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).2).2
      have hx₂_R := (Finset.mem_filter.mp hx₂U).1
      have hfx₂1 : P.m.factorization x₂ = 1 := (Finset.mem_filter.mp hx₂U).2
      have hx₂_ner2 : x₂ ≠ r₂ := (Finset.mem_erase.mp hx₂_R).1
      have hx₂_ner1 : x₂ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).1
      have hx₂_neq : x₂ ≠ q :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).2).1
      have hx₂_mem : x₂ ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).2).2
      by_cases hx₁_h : x₁ ∣ P.s * P.v ^ 2
      · by_cases hx₂_h : x₂ ∣ P.s * P.v ^ 2
        · have hr₂_lt_2x₂ : r₂ < 2 * x₂ :=
            (prime_dvd_quad_pair_bounds_c2a hr₂_p (odd_of_mem_m_primeFactors_oc hodd P hx₁_mem)
              (odd_of_mem_m_primeFactors_oc hodd P hx₂_mem) hx_lt hr₂_x₁ hr₂_x₂).2
          by_cases hx₂_sq : x₂ ^ 2 ∣ P.s * P.v ^ 2
          · exact (c2_A0_yv_exfalso hodd P hα1 hp224 hr₂_37 h361p_508r2
              hx₁_mem hx₂_mem hx_lt hx₁_h hx₂_sq hr₂_x₁ hr₂_lt_2x₂).elim
          · exact c2_A0_S1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx₂_mem
              he1 hf₁1 hf₂1 hfx₂1 hr₁_neq hr₂_neq hlt hx₂_neq hx₂_ner1 hx₂_ner2
              h361 h2q_3r1 hq_lt_2r₂ hq_nh hr₁_nh hr₂_nh hx₂_h hx₂_sq hr₂_lt_2x₂
        · exact c2_A0_W1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx₂_mem
            he1 hf₁1 hf₂1 hfx₂1 hr₁_neq hr₂_neq hlt hx₂_neq hx₂_ner1 hx₂_ner2
            h361 h2q_3r1 hq_lt_2r₂ hq_nh hr₁_nh hr₂_nh hx₂_h hr₂_x₂
      · exact c2_A0_W1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx₁_mem
          he1 hf₁1 hf₂1 hfx₁1 hr₁_neq hr₂_neq hlt hx₁_neq hx₁_ner1 hx₁_ner2
          h361 h2q_3r1 hq_lt_2r₂ hq_nh hr₁_nh hr₂_nh hx₁_h hr₂_x₁

/-! ### Block 4 — Branch `C2-A1` (`r₁ ∣ h ∧ ¬ (r₂ ∣ h)`) -/

private theorem c2_A1_m2_rad92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3) (hq_lt_2r₂ : q < 2 * r₂)
    (hcap : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 < 2 * n)
    (h54r₂ : 54 * r₂ < (P.m / radical P.m) ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  set K : ℕ := P.m / radical P.m
  have hPpos := P.hp_prime.pos
  have h27q : 27 * q < K ^ 4 := by omega
  have h729q2 : 729 * q ^ 2 < K ^ 8 := by
    have hsq := Nat.pow_lt_pow_left h27q (by decide : 2 ≠ 0)
    calc 729 * q ^ 2 = (27 * q) ^ 2 := by ring
      _ < (K ^ 4) ^ 2 := hsq
      _ = K ^ 8 := by ring
  have h729p : 729 * 361 * P.p < 127 * K ^ 8 := by
    calc 729 * 361 * P.p = 729 * (361 * P.p) := by ring
      _ ≤ 729 * (127 * q ^ 2) := Nat.mul_le_mul_left 729 h361
      _ = 127 * (729 * q ^ 2) := by ring
      _ < 127 * K ^ 8 := Nat.mul_lt_mul_of_pos_left h729q2 (by decide)
  have h4p7q12 : 4 * P.p ^ 7 * q ^ 12 < 6656 * n ^ 3 := by
    have hq6 : q ^ 6 < 64 * r₂ ^ 6 := by
      calc q ^ 6 < (2 * r₂) ^ 6 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 64 * r₂ ^ 6 := by ring
    have hcap3 := Nat.pow_lt_pow_left hcap (by decide : 3 ≠ 0)
    calc 4 * P.p ^ 7 * q ^ 12 = (P.p ^ 6 * q ^ 6) * (4 * P.p) * q ^ 6 := by ring
      _ < (P.p ^ 6 * q ^ 6) * (13 * r₁ ^ 3) * (64 * r₂ ^ 6) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left h4p_13r1
              (Nat.mul_pos (pow_pos hPpos 6) (pow_pos hq_pos 6))) hq6
      _ = 832 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) ^ 3 := by ring
      _ < 832 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left hcap3 (by decide)
      _ = 6656 * n ^ 3 := by ring
  have hp13 : 4 * 361 ^ 6 * P.p ^ 13 < 6656 * 127 ^ 6 * n ^ 3 := by
    have h6 := Nat.pow_le_pow_left h361 6
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12) ?_
    calc q ^ 12 * (4 * 361 ^ 6 * P.p ^ 13) = (361 * P.p) ^ 6 * (4 * P.p ^ 7 * q ^ 12) := by ring
      _ ≤ (127 * q ^ 2) ^ 6 * (4 * P.p ^ 7 * q ^ 12) := Nat.mul_le_mul_right _ h6
      _ < (127 * q ^ 2) ^ 6 * (6656 * n ^ 3) :=
          Nat.mul_lt_mul_of_pos_left h4p7q12 (by positivity)
      _ = q ^ 12 * (6656 * 127 ^ 6 * n ^ 3) := by ring
  have hp16 : 4 * 361 ^ 9 * 729 ^ 3 * P.p ^ 16 < 6656 * 127 ^ 9 * n ^ 3 * K ^ 24 := by
    have h3 := Nat.pow_lt_pow_left h729p (by decide : 3 ≠ 0)
    calc 4 * 361 ^ 9 * 729 ^ 3 * P.p ^ 16
        = (4 * 361 ^ 6 * P.p ^ 13) * (729 * 361 * P.p) ^ 3 := by ring
      _ < (6656 * 127 ^ 6 * n ^ 3) * (127 * K ^ 8) ^ 3 := Nat.mul_lt_mul_of_lt_of_lt hp13 h3
      _ = 6656 * 127 ^ 9 * n ^ 3 * K ^ 24 := by ring
  exact rad92_of_p_n_K (a := 16) (b := 3) (c := 24)
    (C₀ := 4 * 361 ^ 9 * 729 ^ 3) (D₀ := 6656 * 127 ^ 9)
    hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp16

private theorem c2_A1_r2_dvd_r1_rad92
    {n q r₁ r₂ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1)
    (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hq73 : 73 ≤ q) (hr₁_17 : 17 ≤ r₁) (hk3 : 3 ≤ k) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hk_eq : q ^ 2 + q + 1 = k * P.p)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr₂_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_h : r₁ ∣ P.s * P.v ^ 2)
    (hr₁_sq_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_p hr₂_p).mpr hr₂_neq.symm
  obtain ⟨B₁, hB₁⟩ := hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_r1
  have hB₁_eq : r₁ ^ 2 + r₁ + 1 = B₁ * q * r₂ := by rw [hB₁]; ring
  have hB₁_pos : 1 ≤ B₁ := by
    by_contra h0; have : B₁ = 0 := by omega
    rw [this, zero_mul, zero_mul] at hB₁_eq; nlinarith
  have hr₁_p1 : r₁ ∣ P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₁_h 2
  have hkey3 : P.p ^ 2 ≤ 24 * r₁ ^ 3 :=
    c2_A1_resultant_key3 hq_p (by omega) (by omega) hlt hk3 hB₁_pos hk_eq hB₁_eq hd2 hr₁_p1
  set S₀ : Finset ℕ := {q, r₁, r₂}
  have hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hq_mem, he1, fun h ↦ hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨hr₁_mem, hf₁1, hr₁_sq_nh⟩
    · exact ⟨hr₂_mem, hf₂1, fun h ↦ hr₂_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hB₀_eq : ∏ x ∈ S₀, x = (q * r₂) * r₁ := by
    have hq_not : q ∉ ({r₁, r₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hr₁_neq.symm, hr₂_neq.symm⟩
    rw [show S₀ = insert q {r₁, r₂} from rfl, Finset.prod_insert hq_not, Finset.prod_pair hlt.ne]
    ring
  have hcop_qr2_r1 : Nat.Coprime ((q * r₂) ^ 2) (r₁ ^ 2) :=
    (((Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm).mul_left
      ((Nat.coprime_primes hr₂_p hr₁_p).mpr hlt.ne')).pow 2 2
  have hcop_h_qr2 : Nat.Coprime (P.s * P.v ^ 2) ((q * r₂) ^ 2) :=
    ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.mul_right
      (hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).symm).pow_right 2
  have hgcd_val : Nat.gcd (P.s * P.v ^ 2) (((q * r₂) * r₁) ^ 2) = r₁ := by
    rw [mul_pow, gcd_mul_of_coprime_c2a hcop_qr2_r1, hcop_h_qr2.gcd_eq_one, one_mul,
      gcd_prime_sq_of_par_c2a hr₁_p hr₁_h hr₁_sq_nh]
  obtain ⟨_, hdB_eq, ⟨x, hx_mem, z, hzA, hxz⟩, hbound_all, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (P.s * P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      q ^ 2 * r₁ * r₂ ^ 2 := by
    rw [hB₀_eq, hgcd_val]
    have hnum : ((q * r₂) * r₁) ^ 2 = (q ^ 2 * r₁ * r₂ ^ 2) * r₁ := by ring
    rw [hnum, Nat.mul_div_cancel _ hr₁_p.pos]
  have hesc := (hbound_all x z hzA hxz).1
  rw [hdB_eq, hdB_val] at hesc
  set K : ℕ := P.m / radical P.m
  have hPpos := P.hp_prime.pos
  have hQpos := hq_p.pos
  have hx_pos : 0 < x := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl <;>
      [exact hPpos; exact hQpos; exact hr₁_p.pos; exact hr₂_p.pos]
  have hesc_r1 : P.p ^ 4 * q ^ 4 * r₁ ^ 6 * x < 6 * n ^ 2 * K ^ 4 := by
    have hr1_le : r₁ ^ 6 ≤ r₁ ^ 2 * r₂ ^ 4 := by
      have h4 : r₁ ^ 4 ≤ r₂ ^ 4 := Nat.pow_le_pow_left hlt.le 4
      calc r₁ ^ 6 = r₁ ^ 2 * r₁ ^ 4 := by ring
        _ ≤ r₁ ^ 2 * r₂ ^ 4 := Nat.mul_le_mul_left _ h4
    have hp_le : P.p ^ 4 ≤ (P.p * (P.p + 1)) ^ 2 := by
      have : P.p ^ 2 ≤ P.p * (P.p + 1) := by nlinarith only [hPpos]
      calc P.p ^ 4 = (P.p ^ 2) ^ 2 := by ring
        _ ≤ (P.p * (P.p + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    calc P.p ^ 4 * q ^ 4 * r₁ ^ 6 * x ≤ P.p ^ 4 * q ^ 4 * (r₁ ^ 2 * r₂ ^ 4) * x :=
          Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ hr1_le)
      _ ≤ (P.p * (P.p + 1)) ^ 2 * (q ^ 4 * (r₁ ^ 2 * r₂ ^ 4)) * x := by
          have h1 : P.p ^ 4 * (q ^ 4 * (r₁ ^ 2 * r₂ ^ 4)) ≤
              (P.p * (P.p + 1)) ^ 2 * (q ^ 4 * (r₁ ^ 2 * r₂ ^ 4)) :=
            Nat.mul_le_mul_right _ hp_le
          have h2 : P.p ^ 4 * q ^ 4 * (r₁ ^ 2 * r₂ ^ 4) * x =
              P.p ^ 4 * (q ^ 4 * (r₁ ^ 2 * r₂ ^ 4)) * x := by ring
          rw [h2]
          exact Nat.mul_le_mul_right x h1
      _ = (P.p * (P.p + 1) * (q ^ 2 * r₁ * r₂ ^ 2)) ^ 2 * x := by ring
      _ < 6 * n ^ 2 * K ^ 4 := hesc
  have hp4_576 : P.p ^ 4 ≤ 576 * r₁ ^ 6 := by
    have h2 := Nat.pow_le_pow_left hkey3 2
    calc P.p ^ 4 = (P.p ^ 2) ^ 2 := by ring
      _ ≤ (24 * r₁ ^ 3) ^ 2 := h2
      _ = 576 * r₁ ^ 6 := by ring
  simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with hx_p | hx_q | hx_r12
  · -- `x = P.p`
    rw [hx_p] at hesc_r1
    have hp11 : 361 ^ 2 * P.p ^ 11 < 6 * 576 * 127 ^ 2 * n ^ 2 * K ^ 4 := by
      have h2 := Nat.pow_le_pow_left h361 2
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 4 * r₁ ^ 6) ?_
      calc (q ^ 4 * r₁ ^ 6) * (361 ^ 2 * P.p ^ 11)
          = (361 * P.p) ^ 2 * P.p ^ 4 * (P.p ^ 4 * q ^ 4 * r₁ ^ 6 * P.p) := by ring
        _ ≤ (127 * q ^ 2) ^ 2 * (576 * r₁ ^ 6) * (P.p ^ 4 * q ^ 4 * r₁ ^ 6 * P.p) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 hp4_576)
        _ < (127 * q ^ 2) ^ 2 * (576 * r₁ ^ 6) * (6 * n ^ 2 * K ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hesc_r1
              (Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) (pow_pos hQpos 2)) 2)
                (Nat.mul_pos (by decide) (pow_pos hr₁_p.pos 6)))
        _ = (q ^ 4 * r₁ ^ 6) * (6 * 576 * 127 ^ 2 * n ^ 2 * K ^ 4) := by ring
    exact rad92_of_p_n_K (a := 11) (b := 2) (c := 4)
      (C₀ := 361 ^ 2) (D₀ := 6 * 576 * 127 ^ 2)
      hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp11
  · -- `x = q`
    rw [hx_q] at hesc_r1
    have hsq := Nat.pow_lt_pow_left hesc_r1 (by decide : 2 ≠ 0)
    have hp21 : 361 ^ 5 * P.p ^ 21 < 36 * 576 ^ 2 * 127 ^ 5 * n ^ 4 * K ^ 8 := by
      have h5 := Nat.pow_le_pow_left h361 5
      have hp8 := Nat.pow_le_pow_left hp4_576 2
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 12) ?_
      calc (q ^ 10 * r₁ ^ 12) * (361 ^ 5 * P.p ^ 21)
          = (361 * P.p) ^ 5 * (P.p ^ 4) ^ 2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 6 * q) ^ 2 := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * (576 * r₁ ^ 6) ^ 2 * (P.p ^ 4 * q ^ 4 * r₁ ^ 6 * q) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 hp8)
        _ < (127 * q ^ 2) ^ 5 * (576 * r₁ ^ 6) ^ 2 * (6 * n ^ 2 * K ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq
              (Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) (pow_pos hQpos 2)) 5)
                (pow_pos (Nat.mul_pos (by decide) (pow_pos hr₁_p.pos 6)) 2))
        _ = (q ^ 10 * r₁ ^ 12) * (36 * 576 ^ 2 * 127 ^ 5 * n ^ 4 * K ^ 8) := by ring
    exact rad92_of_p_n_K (a := 21) (b := 4) (c := 8)
      (C₀ := 361 ^ 5) (D₀ := 36 * 576 ^ 2 * 127 ^ 5)
      hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp21
  · -- `x ∈ {r₁, r₂}` ⇒ `r₁ ≤ x`
    have hr1_le_x : r₁ ≤ x := by
      rcases hx_r12 with rfl | rfl
      · exact le_rfl
      · exact hlt.le
    have h7 : P.p ^ 4 * q ^ 4 * r₁ ^ 7 < 6 * n ^ 2 * K ^ 4 := by
      calc P.p ^ 4 * q ^ 4 * r₁ ^ 7 = P.p ^ 4 * q ^ 4 * r₁ ^ 6 * r₁ := by ring
        _ ≤ P.p ^ 4 * q ^ 4 * r₁ ^ 6 * x := Nat.mul_le_mul_left _ hr1_le_x
        _ < 6 * n ^ 2 * K ^ 4 := hesc_r1
    have hcube := Nat.pow_lt_pow_left h7 (by decide : 3 ≠ 0)
    have hp14 : P.p ^ 14 ≤ 24 ^ 7 * r₁ ^ 21 := by
      have hpow := Nat.pow_le_pow_left hkey3 7
      calc P.p ^ 14 = (P.p ^ 2) ^ 7 := by ring
        _ ≤ (24 * r₁ ^ 3) ^ 7 := hpow
        _ = 24 ^ 7 * r₁ ^ 21 := by ring
    have hp32 : 361 ^ 6 * P.p ^ 32 < 216 * 24 ^ 7 * 127 ^ 6 * n ^ 6 * K ^ 12 := by
      have h6 := Nat.pow_le_pow_left h361 6
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12 * r₁ ^ 21) ?_
      calc (q ^ 12 * r₁ ^ 21) * (361 ^ 6 * P.p ^ 32)
          = (361 * P.p) ^ 6 * P.p ^ 14 * (P.p ^ 4 * q ^ 4 * r₁ ^ 7) ^ 3 := by ring
        _ ≤ (127 * q ^ 2) ^ 6 * (24 ^ 7 * r₁ ^ 21) * (P.p ^ 4 * q ^ 4 * r₁ ^ 7) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h6 hp14)
        _ < (127 * q ^ 2) ^ 6 * (24 ^ 7 * r₁ ^ 21) * (6 * n ^ 2 * K ^ 4) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hcube
              (Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) (pow_pos hQpos 2)) 6)
                (Nat.mul_pos (by decide) (pow_pos hr₁_p.pos 21)))
        _ = (q ^ 12 * r₁ ^ 21) * (216 * 24 ^ 7 * 127 ^ 6 * n ^ 6 * K ^ 12) := by ring
    exact rad92_of_p_n_K (a := 32) (b := 6) (c := 12)
      (C₀ := 361 ^ 6) (D₀ := 216 * 24 ^ 7 * 127 ^ 6)
      hodd hperf P hα1 (by decide) (by decide) (by norm_num) hp32

/-- Unified `C2-A1` finisher: from `P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 < 8 * n`,
proves `4 * 361 ^ 9 * P.p ^ 16 < 512 * 13 * 4096 * 127 ^ 9 * n ^ 3` and `(radical n) ^ 92 < n ^ 55`. -/
private theorem c2_A1_of_r2_pow4_rad92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_pos : 0 < q) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3) (hq_lt_2r₂ : q < 2 * r₂)
    (hbound : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 < 8 * n) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := P.hp_prime.pos
  have hq12 : q ^ 12 < 4096 * r₂ ^ 12 := by
    calc q ^ 12 < (2 * r₂) ^ 12 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
      _ = 4096 * r₂ ^ 12 := by ring
  have hcube := Nat.pow_lt_pow_left hbound (by decide : 3 ≠ 0)
  have h4p7 : 4 * P.p ^ 7 * q ^ 18 < 512 * 13 * 4096 * n ^ 3 := by
    calc 4 * P.p ^ 7 * q ^ 18 = (P.p ^ 6 * q ^ 6) * (4 * P.p) * q ^ 12 := by ring
      _ < (P.p ^ 6 * q ^ 6) * (13 * r₁ ^ 3) * (4096 * r₂ ^ 12) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left h4p_13r1
              (Nat.mul_pos (pow_pos hPpos 6) (pow_pos hq_pos 6))) hq12
      _ = (13 * 4096) * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4) ^ 3 := by ring
      _ < (13 * 4096) * (8 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ = 512 * 13 * 4096 * n ^ 3 := by ring
  have hp16 : 4 * 361 ^ 9 * P.p ^ 16 < 512 * 13 * 4096 * 127 ^ 9 * n ^ 3 := by
    have h9 := Nat.pow_le_pow_left h361 9
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 18) ?_
    calc q ^ 18 * (4 * 361 ^ 9 * P.p ^ 16) = (361 * P.p) ^ 9 * (4 * P.p ^ 7 * q ^ 18) := by ring
      _ ≤ (127 * q ^ 2) ^ 9 * (4 * P.p ^ 7 * q ^ 18) := Nat.mul_le_mul_right _ h9
      _ < (127 * q ^ 2) ^ 9 * (512 * 13 * 4096 * n ^ 3) :=
          Nat.mul_lt_mul_of_pos_left h4p7 (by positivity)
      _ = q ^ 18 * (512 * 13 * 4096 * 127 ^ 9 * n ^ 3) := by ring
  exact rad92_of_p_n_K (a := 16) (b := 3) (c := 0)
    (C₀ := 4 * 361 ^ 9) (D₀ := 512 * 13 * 4096 * 127 ^ 9)
    hodd hperf P hα1 (by decide) (by decide) (by norm_num)
    (by simpa only [pow_zero, mul_one] using hp16)

/-- Branch `C2-A1` single prime `y ∈ U` with `y ∥ h` and `r₂ ^ 2 ∣ y ^ 2 + y + 1`:
chases `y ∣ σ(u^(2*e_u))` — `M₂` reuses `c2_A1_m2_rad92`, `W₁'` uses `c2_A1_of_r2_pow4_rad92`,
and all 5 other exits (`q, r₁, r₂, V₁, S₁'`) collapse directly to `False`! -/
private theorem c2_A1_single_S1_rad92
    {n q r₁ r₂ y : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hy_mem : y ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1)
    (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hy_neq : y ≠ q) (hy_ner1 : y ≠ r₁) (hy_ner2 : y ≠ r₂)
    (hp224 : 224 ≤ P.p) (hr₁_17 : 17 ≤ r₁)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3) (hq_lt_2r₂ : q < 2 * r₂)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) (hd1 : q ∣ r₁ ^ 2 + r₁ + 1)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_h : r₁ ∣ P.s * P.v ^ 2)
    (hr₁_sq_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2))
    (hy_h : y ∣ P.s * P.v ^ 2) (hy_sq_nh : ¬ (y ^ 2 ∣ P.s * P.v ^ 2))
    (hr₂_sq_y : r₂ ^ 2 ∣ y ^ 2 + y + 1)
    (hcap : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 < 2 * n) :
    (radical n) ^ 62 < n ^ 37 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hy_odd : Odd y := odd_of_mem_m_primeFactors_oc hodd P hy_mem
  obtain ⟨h2r2_y2, hr2_lt_y⟩ := two_mul_sq_lt_sq_of_sq_dvd_phi3_c2a hr₂_p hy_p hy_odd hr₂_sq_y
  have hcop_r1y : Nat.Coprime r₁ y := (Nat.coprime_primes hr₁_p hy_p).mpr hy_ner1.symm
  have h2r1y : 2 * r₁ * y ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos (hcop_r1y.mul_dvd_of_dvd_of_dvd hr₁_h hy_h)
    linarith
  obtain ⟨u, hu_mem, hu_ney, hy_dvd_σu⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_c2a P hα1 hy_mem hy_h hy_sq_nh
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
  have heu_pos : 1 ≤ P.m.factorization u :=
    (hu_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hu_mem)
  by_cases heu2 : 2 ≤ P.m.factorization u
  · have h54y : 54 * y < (P.m / radical P.m) ^ 4 :=
      uniform_fiftyfour_lt_K_pow4_c2a hodd hperf P hu_mem heu2 hy_dvd_σu
    exact c2_A1_m2_rad92 hodd hperf P hα1 hq_p.pos h361 h4p_13r1 hq_lt_2r₂ hcap (by omega)
  · have heu1 : P.m.factorization u = 1 := by omega
    have hy_u2 : y ∣ u ^ 2 + u + 1 := by
      rwa [heu1, mul_one, sigma_one_prime_sq_c2a hu_p] at hy_dvd_σu
    by_cases hu_q : u = q
    · -- Exit `u = q`: `EXFALSO`
      exfalso
      rw [hu_q] at hy_u2
      have hy_nep : y ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hy_mem)
      have hpy_le : P.p * y ≤ q ^ 2 + q + 1 :=
        Nat.le_of_dvd (by positivity)
          (((Nat.coprime_primes P.hp_prime hy_p).mpr hy_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd hy_u2)
      have h2q2 := two_mul_quad_lt_three_sq_c2a hq_p hq_odd
      have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
        calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
          _ = 4 * r₂ ^ 2 := by ring
      have hlt_pq : 34 * P.p * q ^ 2 < 3 * (P.p + 1) * q ^ 2 := by
        calc 34 * P.p * q ^ 2 = 2 * 17 * P.p * q ^ 2 := by ring
          _ ≤ 2 * r₁ * P.p * q ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr₁_17))
          _ < 2 * r₁ * P.p * (4 * r₂ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_4r2
                (Nat.mul_pos (Nat.mul_pos (by decide) hr₁_p.pos) P.hp_prime.pos)
          _ = 4 * r₁ * P.p * (2 * r₂ ^ 2) := by ring
          _ < 4 * r₁ * P.p * y ^ 2 :=
              Nat.mul_lt_mul_of_pos_left h2r2_y2
                (Nat.mul_pos (Nat.mul_pos (by decide) hr₁_p.pos) P.hp_prime.pos)
          _ = 2 * (2 * r₁ * y) * (P.p * y) := by ring
          _ ≤ 2 * (P.p + 1) * (q ^ 2 + q + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2r1y) hpy_le
          _ = (P.p + 1) * (2 * (q ^ 2 + q + 1)) := by ring
          _ < (P.p + 1) * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2q2 (Nat.succ_pos P.p)
          _ = 3 * (P.p + 1) * q ^ 2 := by ring
      have hlt_p : 34 * P.p < 3 * (P.p + 1) :=
        Nat.lt_of_mul_lt_mul_right (a := q ^ 2) (by linarith)
      omega
    · by_cases hu_r1 : u = r₁
      · -- Exit `u = r₁`: `EXFALSO`
        exfalso
        rw [hu_r1] at hy_u2
        have hqy_le : q * y ≤ r₁ ^ 2 + r₁ + 1 :=
          Nat.le_of_dvd (by positivity)
            (((Nat.coprime_primes hq_p hy_p).mpr hy_neq.symm).mul_dvd_of_dvd_of_dvd hd1 hy_u2)
        have h2r1_quad := two_mul_quad_lt_three_sq_c2a hr₁_p hr₁_odd
        have h4q2_clean : 4 * q ^ 2 * r₁ < 3 * (P.p + 1) * r₁ := by
          have hmul : r₁ * (4 * q ^ 2 * r₁) < r₁ * (3 * (P.p + 1) * r₁) := by
            have h1 : q * r₁ < 2 * r₂ * r₂ := Nat.mul_lt_mul_of_lt_of_lt hq_lt_2r₂ hlt
            calc r₁ * (4 * q ^ 2 * r₁) = 4 * r₁ * q * (q * r₁) := by ring
              _ < 4 * r₁ * q * (2 * r₂ * r₂) :=
                  Nat.mul_lt_mul_of_pos_left h1
                    (Nat.mul_pos (Nat.mul_pos (by decide) hr₁_p.pos) hq_p.pos)
              _ = 4 * r₁ * q * (2 * r₂ ^ 2) := by ring
              _ < 4 * r₁ * q * y ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left h2r2_y2
                    (Nat.mul_pos (Nat.mul_pos (by decide) hr₁_p.pos) hq_p.pos)
              _ = 2 * (2 * r₁ * y) * (q * y) := by ring
              _ ≤ 2 * (P.p + 1) * (r₁ ^ 2 + r₁ + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2r1y) hqy_le
              _ = (P.p + 1) * (2 * (r₁ ^ 2 + r₁ + 1)) := by ring
              _ < (P.p + 1) * (3 * r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_quad (Nat.succ_pos P.p)
              _ = r₁ * (3 * (P.p + 1) * r₁) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h4q2_p1 : 4 * q ^ 2 < 3 * (P.p + 1) := Nat.lt_of_mul_lt_mul_right h4q2_clean
        have hcontra : 4 * 361 * 224 * P.p < 3 * 127 * 225 * P.p := by
          calc 4 * 361 * 224 * P.p = 4 * 224 * (361 * P.p) := by ring
            _ ≤ 4 * 224 * (127 * q ^ 2) := Nat.mul_le_mul_left _ h361
            _ = 127 * 224 * (4 * q ^ 2) := by ring
            _ < 127 * 224 * (3 * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left h4q2_p1 (by decide)
            _ = 3 * 127 * (224 * (P.p + 1)) := by ring
            _ ≤ 3 * 127 * (225 * P.p) := Nat.mul_le_mul_left _ hp1_le
            _ = 3 * 127 * 225 * P.p := by ring
        have : 0 < P.p := P.hp_prime.pos
        nlinarith only [hcontra, this]
      · by_cases hu_r2 : u = r₂
        · -- Exit `u = r₂`: `phi3_sq_mutual_reciprocity_exfalso`!
          rw [hu_r2] at hy_u2
          exact (phi3_sq_mutual_reciprocity_exfalso hr₂_p hr₂_odd hy_p hy_odd hy_u2 hr₂_sq_y).elim
        · -- Fresh `u ∉ {q, r₁, r₂, y}` with `y ∣ u^2 + u + 1`
          have h2y_3u2 : 2 * y < 3 * u ^ 2 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hy_u2))
              (two_mul_quad_lt_three_sq_c2a hu_p hu_odd)
          by_cases hu_h : u ∣ P.s * P.v ^ 2
          · by_cases hu2_h : u ^ 2 ∣ P.s * P.v ^ 2
            · -- Exit `u ∈ V₁`: `EXFALSO`
              exfalso
              have hcop_r1y_u2 : Nat.Coprime (r₁ * y) (u ^ 2) :=
                (((Nat.coprime_primes hr₁_p hu_p).mpr (Ne.symm hu_r1)).mul_left
                  ((Nat.coprime_primes hy_p hu_p).mpr hu_ney.symm)).pow_right 2
              have h2r1yu2 : 2 * r₁ * y * u ^ 2 ≤ P.p + 1 := by
                have hle := Nat.le_of_dvd hh_pos
                  (hcop_r1y_u2.mul_dvd_of_dvd_of_dvd
                    (hcop_r1y.mul_dvd_of_dvd_of_dvd hr₁_h hy_h) hu2_h)
                linarith
              have h8r1 : 8 * r₁ * r₂ ^ 2 < 3 * (P.p + 1) := by
                calc 8 * r₁ * r₂ ^ 2 = 4 * r₁ * (2 * r₂ ^ 2) := by ring
                  _ < 4 * r₁ * y ^ 2 :=
                      Nat.mul_lt_mul_of_pos_left h2r2_y2 (Nat.mul_pos (by decide) hr₁_p.pos)
                  _ = 2 * r₁ * y * (2 * y) := by ring
                  _ < 2 * r₁ * y * (3 * u ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left h2y_3u2
                        (Nat.mul_pos (Nat.mul_pos (by decide) hr₁_p.pos) hy_p.pos)
                  _ = 3 * (2 * r₁ * y * u ^ 2) := by ring
                  _ ≤ 3 * (P.p + 1) := Nat.mul_le_mul_left 3 h2r1yu2
              have hcontra : 8 * 17 * 361 * 224 * P.p < 3 * 508 * 225 * P.p := by
                calc 8 * 17 * 361 * 224 * P.p = 8 * 17 * 224 * (361 * P.p) := by ring
                  _ < 8 * 17 * 224 * (508 * r₂ ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left h361p_508r2 (by decide)
                  _ ≤ 8 * r₁ * 224 * (508 * r₂ ^ 2) :=
                      Nat.mul_le_mul_right _
                        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hr₁_17))
                  _ = 224 * 508 * (8 * r₁ * r₂ ^ 2) := by ring
                  _ < 224 * 508 * (3 * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left h8r1 (by decide)
                  _ = 3 * 508 * (224 * (P.p + 1)) := by ring
                  _ ≤ 3 * 508 * (225 * P.p) := Nat.mul_le_mul_left _ hp1_le
                  _ = 3 * 508 * 225 * P.p := by ring
              have : 0 < P.p := P.hp_prime.pos
              nlinarith only [hcontra, this]
            · -- Exit `u ∈ S₁ \ {r₁, y}`: `8 * r₁^2 * y^3 < 3 * (P.p + 1)^2` ⇒ `EXFALSO`!
              exfalso
              have hcop_r1y_u : Nat.Coprime (r₁ * y) u :=
                ((Nat.coprime_primes hr₁_p hu_p).mpr (Ne.symm hu_r1)).mul_left
                  ((Nat.coprime_primes hy_p hu_p).mpr hu_ney.symm)
              have h2r1yu : 2 * r₁ * y * u ≤ P.p + 1 := by
                have hle := Nat.le_of_dvd hh_pos
                  (hcop_r1y_u.mul_dvd_of_dvd_of_dvd
                    (hcop_r1y.mul_dvd_of_dvd_of_dvd hr₁_h hy_h) hu_h)
                linarith
              have h8y3 : 8 * r₁ ^ 2 * y ^ 3 < 3 * (P.p + 1) ^ 2 := by
                calc 8 * r₁ ^ 2 * y ^ 3 = 4 * r₁ ^ 2 * y ^ 2 * (2 * y) := by ring
                  _ < 4 * r₁ ^ 2 * y ^ 2 * (3 * u ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left h2y_3u2
                        (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr₁_p.pos 2))
                          (pow_pos hy_p.pos 2))
                  _ = 3 * (2 * r₁ * y * u) ^ 2 := by ring
                  _ ≤ 3 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2r1yu 2)
              have h361_254 : 361 * P.p < 254 * y ^ 2 := by
                have h2 : 2 * (361 * P.p) < 2 * (254 * y ^ 2) := by
                  calc 2 * (361 * P.p) < 2 * (508 * r₂ ^ 2) :=
                        Nat.mul_lt_mul_of_pos_left h361p_508r2 (by decide)
                    _ = 508 * (2 * r₂ ^ 2) := by ring
                    _ < 508 * y ^ 2 := Nat.mul_lt_mul_of_pos_left h2r2_y2 (by decide)
                    _ = 2 * (254 * y ^ 2) := by ring
                exact Nat.lt_of_mul_lt_mul_left h2
              have h6 := Nat.pow_lt_pow_left h8y3 (by decide : 6 ≠ 0)
              have h4_r1 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 4 ≠ 0)
              have h9_y := Nat.pow_lt_pow_left h361_254 (by decide : 9 ≠ 0)
              have h12_p1 : 224 ^ 12 * (P.p + 1) ^ 12 ≤ 225 ^ 12 * P.p ^ 12 := by
                calc 224 ^ 12 * (P.p + 1) ^ 12 = (224 * (P.p + 1)) ^ 12 := by ring
                  _ ≤ (225 * P.p) ^ 12 := Nat.pow_le_pow_left hp1_le 12
                  _ = 225 ^ 12 * P.p ^ 12 := by ring
              have hbig : (8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13 <
                  (3 ^ 6 * 13 ^ 4 * 254 ^ 9 * 225 ^ 12) * P.p ^ 12 := by
                refine Nat.lt_of_mul_lt_mul_left (a := r₁ ^ 12 * y ^ 18) ?_
                calc (r₁ ^ 12 * y ^ 18) * ((8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13)
                    = 224 ^ 12 * ((4 * P.p) ^ 4 * (361 * P.p) ^ 9 * (8 * r₁ ^ 2 * y ^ 3) ^ 6) := by ring
                  _ < 224 ^ 12 * ((13 * r₁ ^ 3) ^ 4 * (254 * y ^ 2) ^ 9 * (3 * (P.p + 1) ^ 2) ^ 6) :=
                      Nat.mul_lt_mul_of_pos_left
                        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h4_r1 h9_y) h6)
                        (by decide)
                  _ = (r₁ ^ 12 * y ^ 18) * (3 ^ 6 * 13 ^ 4 * 254 ^ 9 * (224 ^ 12 * (P.p + 1) ^ 12)) := by ring
                  _ ≤ (r₁ ^ 12 * y ^ 18) * (3 ^ 6 * 13 ^ 4 * 254 ^ 9 * (225 ^ 12 * P.p ^ 12)) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12_p1)
                  _ = (r₁ ^ 12 * y ^ 18) * ((3 ^ 6 * 13 ^ 4 * 254 ^ 9 * 225 ^ 12) * P.p ^ 12) := by ring
              have hP_lt : (8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12) * P.p <
                  3 ^ 6 * 13 ^ 4 * 254 ^ 9 * 225 ^ 12 := by
                refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ 12) ?_
                calc (8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12 * P.p) * P.p ^ 12
                    = (8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13 := by ring
                  _ < (3 ^ 6 * 13 ^ 4 * 254 ^ 9 * 225 ^ 12) * P.p ^ 12 := hbig
              have hcoef : 3 ^ 6 * 13 ^ 4 * 254 ^ 9 * 225 ^ 12 ≤
                  8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12 := by norm_num
              have hge : 8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12 ≤
                  (8 ^ 6 * 4 ^ 4 * 361 ^ 9 * 224 ^ 12) * P.p :=
                Nat.le_mul_of_pos_right _ P.hp_prime.pos
              omega
          · -- Exit `u ∈ W₁ \ {q, r₂}`: `P.p^2 * q^2 * r₁ * r₂^4 < 8 * n`!
            have hW_disj : Disjoint ({q, r₂, u} : Finset ℕ) ({r₁, y} : Finset ℕ) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h
              · exact hr₁_neq h.symm
              · exact hy_neq h.symm
              · exact hlt.ne' h
              · exact hy_ner2 h.symm
              · exact hu_r1 h
              · exact hu_ney h
            have hcap5 := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₂, u} : Finset ℕ)
              ({r₁, y} : Finset ℕ) hW_disj
              (fun w hw ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact ⟨hq_mem, hq_nh⟩
                · exact ⟨hr₂_mem, hr₂_nh⟩
                · exact ⟨hu_mem, hu_h⟩)
              (fun w hw ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact ⟨hr₁_mem, hr₁_sq_nh⟩
                · exact ⟨hy_mem, hy_sq_nh⟩)
            have hq_not : q ∉ ({r₂, u} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
              exact ⟨hr₂_neq.symm, Ne.symm hu_q⟩
            rw [Finset.prod_insert hq_not, Finset.prod_pair (Ne.symm hu_r2),
              Finset.prod_pair hy_ner1.symm] at hcap5
            have hcap5' : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * y * u ^ 2 < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * y * u ^ 2
                  = P.p ^ 2 * (q * (r₂ * u)) ^ 2 * (r₁ * y) := by ring
                _ < 2 * n := hcap5
            have h4r2_3yu2 : 4 * r₂ ^ 2 < 3 * y * u ^ 2 := by
              calc 4 * r₂ ^ 2 = 2 * (2 * r₂ ^ 2) := by ring
                _ < 2 * y ^ 2 := Nat.mul_lt_mul_of_pos_left h2r2_y2 (by decide)
                _ = y * (2 * y) := by ring
                _ < y * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2y_3u2 hy_p.pos
                _ = 3 * y * u ^ 2 := by ring
            have hr2_4 : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 < 8 * n := by
              refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
              calc 4 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4)
                  = (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * (4 * r₂ ^ 2) := by ring
                _ < (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * (3 * y * u ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left h4r2_3yu2
                      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2)
                        (pow_pos hq_p.pos 2)) hr₁_p.pos) (pow_pos hr₂_p.pos 2))
                _ = 3 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * y * u ^ 2) := by ring
                _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcap5' (by decide)
                _ ≤ 4 * (8 * n) := by omega
            exact c2_A1_of_r2_pow4_rad92 hodd hperf P hα1 hq_p.pos h361 h4p_13r1 hq_lt_2r₂ hr2_4

private theorem c2_A1_pair_x2_V1_exfalso
    {n r₁ r₂ x₂ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp224 : 224 ≤ P.p) (h5329p_7204r2 : 5329 * P.p < 7204 * r₂ ^ 2)
    (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3) (hr₂_lt_2x₂ : r₂ < 2 * x₂)
    (hr₁_p : r₁.Prime) (hx₂_p : x₂.Prime) (hx₂_ner1 : x₂ ≠ r₁)
    (hr₁_h : r₁ ∣ P.s * P.v ^ 2) (hx₂_sq_h : x₂ ^ 2 ∣ P.s * P.v ^ 2) : False := by
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have hcop : Nat.Coprime r₁ (x₂ ^ 2) :=
    ((Nat.coprime_primes hr₁_p hx₂_p).mpr hx₂_ner1.symm).pow_right 2
  have h2r1x2 : 2 * r₁ * x₂ ^ 2 ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos (hcop.mul_dvd_of_dvd_of_dvd hr₁_h hx₂_sq_h)
    linarith
  have h5329x2 : 5329 * P.p < 28816 * x₂ ^ 2 := by
    have hr2_sq : r₂ ^ 2 < 4 * x₂ ^ 2 := by
      calc r₂ ^ 2 < (2 * x₂) ^ 2 := Nat.pow_lt_pow_left hr₂_lt_2x₂ (by decide)
        _ = 4 * x₂ ^ 2 := by ring
    calc 5329 * P.p < 7204 * r₂ ^ 2 := h5329p_7204r2
      _ < 7204 * (4 * x₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_sq (by decide)
      _ = 28816 * x₂ ^ 2 := by ring
  have h3_p1 : 224 ^ 3 * (P.p + 1) ^ 3 ≤ 225 ^ 3 * P.p ^ 3 := by
    calc 224 ^ 3 * (P.p + 1) ^ 3 = (224 * (P.p + 1)) ^ 3 := by ring
      _ ≤ (225 * P.p) ^ 3 := Nat.pow_le_pow_left hp1_le 3
      _ = 225 ^ 3 * P.p ^ 3 := by ring
  have hbig : (224 ^ 3 * 32 * 5329 ^ 3) * P.p ^ 4 < (13 * 28816 ^ 3 * 225 ^ 3) * P.p ^ 3 := by
    have h3x := Nat.pow_lt_pow_left h5329x2 (by decide : 3 ≠ 0)
    have h3h := Nat.pow_le_pow_left h2r1x2 3
    refine Nat.lt_of_mul_lt_mul_left (a := r₁ ^ 3 * x₂ ^ 6) ?_
    calc (r₁ ^ 3 * x₂ ^ 6) * ((224 ^ 3 * 32 * 5329 ^ 3) * P.p ^ 4)
        = 224 ^ 3 * (2 * r₁ * x₂ ^ 2) ^ 3 * ((4 * P.p) * (5329 * P.p) ^ 3) := by ring
      _ ≤ 224 ^ 3 * (P.p + 1) ^ 3 * ((4 * P.p) * (5329 * P.p) ^ 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3h)
      _ < 224 ^ 3 * (P.p + 1) ^ 3 * ((13 * r₁ ^ 3) * (28816 * x₂ ^ 2) ^ 3) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4p_13r1 h3x) (by positivity)
      _ = (r₁ ^ 3 * x₂ ^ 6) * ((13 * 28816 ^ 3) * (224 ^ 3 * (P.p + 1) ^ 3)) := by ring
      _ ≤ (r₁ ^ 3 * x₂ ^ 6) * ((13 * 28816 ^ 3) * (225 ^ 3 * P.p ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3_p1)
      _ = (r₁ ^ 3 * x₂ ^ 6) * ((13 * 28816 ^ 3 * 225 ^ 3) * P.p ^ 3) := by ring
  have hP_lt : (224 ^ 3 * 32 * 5329 ^ 3) * P.p < 13 * 28816 ^ 3 * 225 ^ 3 := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ 3) ?_
    calc (224 ^ 3 * 32 * 5329 ^ 3 * P.p) * P.p ^ 3 = (224 ^ 3 * 32 * 5329 ^ 3) * P.p ^ 4 := by ring
      _ < (13 * 28816 ^ 3 * 225 ^ 3) * P.p ^ 3 := hbig
  have hcoef : 13 * 28816 ^ 3 * 225 ^ 3 ≤ (224 ^ 3 * 32 * 5329 ^ 3) * 224 := by norm_num
  have hge := Nat.mul_le_mul_left (224 ^ 3 * 32 * 5329 ^ 3) hp224
  omega

private theorem c2_A1_pair_x1_V1_exfalso
    {n r₁ r₂ x₁ x₂ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp224 : 224 ≤ P.p) (h5329p_7204r2 : 5329 * P.p < 7204 * r₂ ^ 2)
    (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3)
    (h2r2_3x1 : 2 * r₂ < 3 * x₁ ^ 2) (hr₂_lt_2x₂ : r₂ < 2 * x₂)
    (hr₁_p : r₁.Prime) (hx₁_p : x₁.Prime) (hx₂_p : x₂.Prime)
    (hx₁_ner1 : x₁ ≠ r₁) (hx₂_ner1 : x₂ ≠ r₁) (hx_lt : x₁ < x₂)
    (hr₁_h : r₁ ∣ P.s * P.v ^ 2) (hx₁_sq_h : x₁ ^ 2 ∣ P.s * P.v ^ 2)
    (hx₂_h : x₂ ∣ P.s * P.v ^ 2) : False := by
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have hcop_r1x2 : Nat.Coprime r₁ x₂ := (Nat.coprime_primes hr₁_p hx₂_p).mpr hx₂_ner1.symm
  have hcop_u : Nat.Coprime (r₁ * x₂) (x₁ ^ 2) :=
    (((Nat.coprime_primes hr₁_p hx₁_p).mpr hx₁_ner1.symm).mul_left
      ((Nat.coprime_primes hx₂_p hx₁_p).mpr hx_lt.ne')).pow_right 2
  have h2r1x12 : 2 * r₁ * x₂ * x₁ ^ 2 ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos
      (hcop_u.mul_dvd_of_dvd_of_dvd (hcop_r1x2.mul_dvd_of_dvd_of_dvd hr₁_h hx₂_h) hx₁_sq_h)
    linarith
  have h3_p1 : 224 ^ 3 * (P.p + 1) ^ 3 ≤ 225 ^ 3 * P.p ^ 3 := by
    calc 224 ^ 3 * (P.p + 1) ^ 3 = (224 * (P.p + 1)) ^ 3 := by ring
      _ ≤ (225 * P.p) ^ 3 := Nat.pow_le_pow_left hp1_le 3
      _ = 225 ^ 3 * P.p ^ 3 := by ring
  have h32pr6 : 32 * P.p * r₂ ^ 6 < 13 * 27 * (P.p + 1) ^ 3 := by
    have h1 := Nat.pow_lt_pow_left hr₂_lt_2x₂ (by decide : 3 ≠ 0)
    have h2 := Nat.pow_lt_pow_left h2r2_3x1 (by decide : 3 ≠ 0)
    calc 32 * P.p * r₂ ^ 6 = (4 * P.p) * r₂ ^ 3 * (2 * r₂) ^ 3 := by ring
      _ < (13 * r₁ ^ 3) * (2 * x₂) ^ 3 * (3 * x₁ ^ 2) ^ 3 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h4p_13r1 h1) h2
      _ = 13 * 27 * (2 * r₁ * x₂ * x₁ ^ 2) ^ 3 := by ring
      _ ≤ 13 * 27 * (P.p + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2r1x12 3)
  have hbig : (32 * 5329 ^ 3 * 224 ^ 3) * P.p ^ 4 < (13 * 27 * 7204 ^ 3 * 225 ^ 3) * P.p ^ 3 := by
    have h3p := Nat.pow_lt_pow_left h5329p_7204r2 (by decide : 3 ≠ 0)
    calc (32 * 5329 ^ 3 * 224 ^ 3) * P.p ^ 4 = 32 * 224 ^ 3 * P.p * (5329 * P.p) ^ 3 := by ring
      _ < 32 * 224 ^ 3 * P.p * (7204 * r₂ ^ 2) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left h3p (Nat.mul_pos (by decide) P.hp_prime.pos)
      _ = 224 ^ 3 * 7204 ^ 3 * (32 * P.p * r₂ ^ 6) := by ring
      _ < 224 ^ 3 * 7204 ^ 3 * (13 * 27 * (P.p + 1) ^ 3) :=
          Nat.mul_lt_mul_of_pos_left h32pr6 (by decide)
      _ = 13 * 27 * 7204 ^ 3 * (224 ^ 3 * (P.p + 1) ^ 3) := by ring
      _ ≤ 13 * 27 * 7204 ^ 3 * (225 ^ 3 * P.p ^ 3) := Nat.mul_le_mul_left _ h3_p1
      _ = (13 * 27 * 7204 ^ 3 * 225 ^ 3) * P.p ^ 3 := by ring
  have hP_lt : (32 * 5329 ^ 3 * 224 ^ 3) * P.p < 13 * 27 * 7204 ^ 3 * 225 ^ 3 := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ 3) ?_
    calc (32 * 5329 ^ 3 * 224 ^ 3 * P.p) * P.p ^ 3 = (32 * 5329 ^ 3 * 224 ^ 3) * P.p ^ 4 := by ring
      _ < (13 * 27 * 7204 ^ 3 * 225 ^ 3) * P.p ^ 3 := hbig
  have hcoef : 13 * 27 * 7204 ^ 3 * 225 ^ 3 ≤ (32 * 5329 ^ 3 * 224 ^ 3) * 224 := by norm_num
  have hge := Nat.mul_le_mul_left (32 * 5329 ^ 3 * 224 ^ 3) hp224
  omega

private theorem c2_A1_pair_S1_S1_rad92
    {n q r₁ r₂ x₁ x₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hp224 : 224 ≤ P.p) (hq73 : 73 ≤ q) (hr₁_17 : 17 ≤ r₁) (hr₂_37 : 37 ≤ r₂)
    (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2) (h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3)
    (h2r2_3x1 : 2 * r₂ < 3 * x₁ ^ 2) (hr₂_lt_2x₂ : r₂ < 2 * x₂)
    (hx₁_p : x₁.Prime) (hx₂_p : x₂.Prime)
    (hx₁_ner1 : x₁ ≠ r₁) (hx₂_ner1 : x₂ ≠ r₁) (hx_lt : x₁ < x₂)
    (hr₁_h : r₁ ∣ P.s * P.v ^ 2) (hx₁_h : x₁ ∣ P.s * P.v ^ 2) (hx₂_h : x₂ ∣ P.s * P.v ^ 2) :
    (radical n) ^ 62 < n ^ 37 := by
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hcop_r1x1 : Nat.Coprime r₁ x₁ := (Nat.coprime_primes hr₁_p hx₁_p).mpr hx₁_ner1.symm
  have hcop_u : Nat.Coprime (r₁ * x₁) x₂ :=
    ((Nat.coprime_primes hr₁_p hx₂_p).mpr hx₂_ner1.symm).mul_left
      ((Nat.coprime_primes hx₁_p hx₂_p).mpr hx_lt.ne)
  have h2r1x12 : 2 * r₁ * x₁ * x₂ ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos
      (hcop_u.mul_dvd_of_dvd_of_dvd (hcop_r1x1.mul_dvd_of_dvd_of_dvd hr₁_h hx₁_h) hx₂_h)
    linarith
  have h12_p1 : 224 ^ 12 * (P.p + 1) ^ 12 ≤ 225 ^ 12 * P.p ^ 12 := by
    calc 224 ^ 12 * (P.p + 1) ^ 12 = (224 * (P.p + 1)) ^ 12 := by ring
      _ ≤ (225 * P.p) ^ 12 := Nat.pow_le_pow_left hp1_le 12
      _ = 225 ^ 12 * P.p ^ 12 := by ring
  have hcore : 4 ^ 4 * 2 ^ 6 * P.p ^ 4 * r₂ ^ 18 < 13 ^ 4 * 3 ^ 6 * (P.p + 1) ^ 12 := by
    have h4 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 4 ≠ 0)
    have h6 := Nat.pow_lt_pow_left h2r2_3x1 (by decide : 6 ≠ 0)
    have h12 := Nat.pow_lt_pow_left hr₂_lt_2x₂ (by decide : 12 ≠ 0)
    calc 4 ^ 4 * 2 ^ 6 * P.p ^ 4 * r₂ ^ 18
        = (4 * P.p) ^ 4 * (2 * r₂) ^ 6 * r₂ ^ 12 := by ring
      _ < (13 * r₁ ^ 3) ^ 4 * (3 * x₁ ^ 2) ^ 6 * (2 * x₂) ^ 12 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h4 h6) h12
      _ = 13 ^ 4 * 3 ^ 6 * (2 * r₁ * x₁ * x₂) ^ 12 := by ring
      _ ≤ 13 ^ 4 * 3 ^ 6 * (P.p + 1) ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2r1x12 12)
  have hbig : (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13 <
      (13 ^ 4 * 3 ^ 6 * 508 ^ 9 * 225 ^ 12) * P.p ^ 12 := by
    have h9 := Nat.pow_lt_pow_left h361p_508r2 (by decide : 9 ≠ 0)
    calc (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13
        = 4 ^ 4 * 2 ^ 6 * 224 ^ 12 * P.p ^ 4 * (361 * P.p) ^ 9 := by ring
      _ < 4 ^ 4 * 2 ^ 6 * 224 ^ 12 * P.p ^ 4 * (508 * r₂ ^ 2) ^ 9 :=
          Nat.mul_lt_mul_of_pos_left h9 (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 4))
      _ = 224 ^ 12 * 508 ^ 9 * (4 ^ 4 * 2 ^ 6 * P.p ^ 4 * r₂ ^ 18) := by ring
      _ < 224 ^ 12 * 508 ^ 9 * (13 ^ 4 * 3 ^ 6 * (P.p + 1) ^ 12) :=
          Nat.mul_lt_mul_of_pos_left hcore (by decide)
      _ = 13 ^ 4 * 3 ^ 6 * 508 ^ 9 * (224 ^ 12 * (P.p + 1) ^ 12) := by ring
      _ ≤ 13 ^ 4 * 3 ^ 6 * 508 ^ 9 * (225 ^ 12 * P.p ^ 12) := Nat.mul_le_mul_left _ h12_p1
      _ = (13 ^ 4 * 3 ^ 6 * 508 ^ 9 * 225 ^ 12) * P.p ^ 12 := by ring
  have hP_lt : (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) * P.p <
      13 ^ 4 * 3 ^ 6 * 508 ^ 9 * 225 ^ 12 := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ 12) ?_
    calc (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12 * P.p) * P.p ^ 12
        = (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) * P.p ^ 13 := by ring
      _ < (13 ^ 4 * 3 ^ 6 * 508 ^ 9 * 225 ^ 12) * P.p ^ 12 := hbig
  have hp_le : P.p ≤ 29008 := by
    have hcoef : 13 ^ 4 * 3 ^ 6 * 508 ^ 9 * 225 ^ 12 ≤
        (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) * 29008 := by norm_num
    by_contra hgt
    have hge : 29008 ≤ P.p := by omega
    have := Nat.mul_le_mul_left (4 ^ 4 * 2 ^ 6 * 361 ^ 9 * 224 ^ 12) hge
    omega
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m := by
    have hcop_qr1 : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
    have hcop_qr2 : Nat.Coprime q r₂ := (Nat.coprime_primes hq_p hr₂_p).mpr hr₂_neq.symm
    have hcop_r12 : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_p hr₂_p).mpr hlt.ne
    exact (hcop_qr2.mul_left hcop_r12).mul_dvd_of_dvd_of_dvd
      (hcop_qr1.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem)
        (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  have hm_ge : 73 * 17 * 37 ≤ P.m :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq73 hr₁_17) hr₂_37)
      (Nat.le_of_dvd (m_pos_oc P) hqr12_dvd)
  have hn_ge : 224 * (73 * 17 * 37) ^ 2 ≤ n := by
    rw [(alpha_one_basic_eqs_oc P hα1).1]
    exact Nat.mul_le_mul hp224 (Nat.pow_le_pow_left hm_ge 2)
  exact rad92_of_p_le_small hodd hperf P hα1 hp_le hn_ge (by norm_num)

/-- Complete proof of Branch `C2-A1` (`r₁ ∣ h ∧ ¬ (r₂ ∣ h)`). -/
private theorem odd_perfect_case_C2_A1_sub_55_92
    {n q r₁ r₂ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hp224 : 224 ≤ P.p) (hr₁_17 : 17 ≤ r₁) (hq73 : 73 ≤ q) (hr₂_37 : 37 ≤ r₂) (hk3 : 3 ≤ k)
    (hq_mod3 : q % 3 = 1) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2) (h5329p_7204r2 : 5329 * P.p < 7204 * r₂ ^ 2)
    (hq_lt_2r₂ : q < 2 * r₂) (hk_eq : q ^ 2 + q + 1 = k * P.p)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_h : r₁ ∣ P.s * P.v ^ 2)
    (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd : P.p ∣ q ^ 2 + q + 1 := ⟨k, by rw [hk_eq, mul_comm]⟩
  have ⟨A₁, hA₁⟩ := hd1
  have hA₁_eq : r₁ ^ 2 + r₁ + 1 = A₁ * q := by rw [mul_comm]; exact hA₁
  have hr₁_p1 : r₁ ∣ P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₁_h 2
  have h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3 :=
    modular_bridge_f1_mod3 hr₁_p (by omega) (by omega) hk3 hk_eq hA₁_eq hr₁_p1
  have hr₁_sq_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2) := fun hr₁_sq ↦
    lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq_p hq_mod3 hr₁_p (by omega) hk_eq hA₁_eq
      (by rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact mul_dvd_mul_left 2 hr₁_sq)
  have hcap : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 < 2 * n := by
    have hdisj : Disjoint ({q, r₂} : Finset ℕ) ({r₁} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rw [hw2] at hw1
      rcases hw1 with h | h
      · exact hr₁_neq h
      · exact hlt.ne h
    have h := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₂} : Finset ℕ) ({r₁} : Finset ℕ) hdisj
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨hq_mem, hq_nh⟩
        · exact ⟨hr₂_mem, hr₂_nh⟩)
      (fun w hw ↦ by
        simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hr₁_mem, hr₁_sq_nh⟩)
    rw [Finset.prod_pair hr₂_neq.symm, Finset.prod_singleton] at h
    calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 = P.p ^ 2 * (q * r₂) ^ 2 * r₁ := by ring
      _ < 2 * n := h
  -- Shared helper for `a ∈ W₁ \ {q, r₁, r₂}` with `r₂ < 2 * a`
  have finish_W1_large : ∀ a, a ∈ P.m.primeFactors → a ≠ q → a ≠ r₁ → a ≠ r₂ →
      ¬ (a ∣ P.s * P.v ^ 2) → r₂ < 2 * a → (radical n) ^ 62 < n ^ 37 := by
    intro a ha_mem ha_neq ha_ner1 ha_ner2 ha_nh hr₂_2a
    have hdisj : Disjoint ({q, r₂, a} : Finset ℕ) ({r₁} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rw [hw2] at hw1
      rcases hw1 with h | h | h
      · exact hr₁_neq h
      · exact hlt.ne h
      · exact ha_ner1 h.symm
    have h := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₂, a} : Finset ℕ) ({r₁} : Finset ℕ) hdisj
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨hq_mem, hq_nh⟩
        · exact ⟨hr₂_mem, hr₂_nh⟩
        · exact ⟨ha_mem, ha_nh⟩)
      (fun w hw ↦ by
        simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hr₁_mem, hr₁_sq_nh⟩)
    have hq_not : q ∉ ({r₂, a} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hr₂_neq.symm, ha_neq.symm⟩
    rw [Finset.prod_insert hq_not, Finset.prod_pair ha_ner2.symm, Finset.prod_singleton] at h
    have hcap_a : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * a ^ 2 < 2 * n := by
      calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * a ^ 2 = P.p ^ 2 * (q * (r₂ * a)) ^ 2 * r₁ := by ring
        _ < 2 * n := h
    have hr2_sq : r₂ ^ 2 < 4 * a ^ 2 := by
      calc r₂ ^ 2 < (2 * a) ^ 2 := Nat.pow_lt_pow_left hr₂_2a (by decide)
        _ = 4 * a ^ 2 := by ring
    have hr2_4 : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 < 8 * n := by
      calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 = (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * r₂ ^ 2 := by ring
        _ < (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * (4 * a ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr2_sq
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2)
                (pow_pos hq_p.pos 2)) hr₁_p.pos) (pow_pos hr₂_p.pos 2))
        _ = 4 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * a ^ 2) := by ring
        _ < 4 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcap_a (by decide)
        _ = 8 * n := by ring
    exact c2_A1_of_r2_pow4_rad92 hodd hperf P hα1 hq_p.pos h361 h4p_13r1 hq_lt_2r₂ hr2_4
  rcases c2a_r2_sq_index_split P hα1 hq_mem he1 hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt
      hf₁1 hf₂1 hk_eq hr₂_nh with hr₂_k | ⟨t, ht_mem, het2, hr₂_t⟩ | hr₂_r1 | hr₂_U
  · exact c2a_r2_dvd_k_rad92 hodd hperf P hα1 hq_mem hr₂_mem hr₂_neq (by omega) hq_lt_2r₂
      hq_nh hr₂_nh hk_eq hr₂_k
  · exact c2_A1_m2_rad92 hodd hperf P hα1 hq_p.pos h361 h4p_13r1 hq_lt_2r₂ hcap
      (uniform_fiftyfour_lt_K_pow4_c2a hodd hperf P ht_mem het2 hr₂_t)
  · exact c2_A1_r2_dvd_r1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
      hr₁_neq hr₂_neq hlt hq73 hr₁_17 hk3 h361 hk_eq hd1 hd2 hr₂_r1
      hq_nh hr₁_h hr₁_sq_nh hr₂_nh
  · rcases prime_sq_dvd_finset_prod_split_c2a hr₂_p hr₂_U with
        ⟨x, hxU, hr₂_sq_x⟩ | ⟨x₁, hx₁U, x₂, hx₂U, hx_lt, hr₂_x₁, hr₂_x₂⟩
    · have hx_R := (Finset.mem_filter.mp hxU).1
      have hx_ner2 : x ≠ r₂ := (Finset.mem_erase.mp hx_R).1
      have hx_ner1 : x ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).1
      have hx_neq : x ≠ q :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).2).1
      have hx_mem : x ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_R).2).2).2
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
      have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc hodd P hx_mem
      have hr2_lt_x : r₂ < x := (two_mul_sq_lt_sq_of_sq_dvd_phi3_c2a hr₂_p hx_p hx_odd hr₂_sq_x).2
      by_cases hx_h : x ∣ P.s * P.v ^ 2
      · have hx2_nh : ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := fun hx2_h ↦
          c2_r2_sq_ndvd_sigma_v1_sq hodd hperf P hα1 hq_p hq_odd hp_dvd hr₁_p hr₁_odd
            hr₂_p hr₂_odd hlt hd1 hd2 hx_p.squarefree (Nat.dvd_of_mem_primeFactors hx_mem) hx2_h
            (by rwa [sigma_one_prime_sq_c2a hx_p])
        exact c2_A1_single_S1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem hx_mem
          he1 hf₁1 hf₂1 hr₁_neq hr₂_neq hlt hx_neq hx_ner1 hx_ner2
          hp224 hr₁_17 h361 h361p_508r2 h4p_13r1 hq_lt_2r₂ hp_dvd hd1
          hq_nh hr₁_h hr₁_sq_nh hr₂_nh hx_h hx2_nh hr₂_sq_x hcap
      · exact finish_W1_large x hx_mem hx_neq hx_ner1 hx_ner2 hx_h (by omega)
    · have hx₁_R := (Finset.mem_filter.mp hx₁U).1
      have hx₁_ner2 : x₁ ≠ r₂ := (Finset.mem_erase.mp hx₁_R).1
      have hx₁_ner1 : x₁ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).1
      have hx₁_neq : x₁ ≠ q :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).2).1
      have hx₁_mem : x₁ ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁_R).2).2).2
      have hx₂_R := (Finset.mem_filter.mp hx₂U).1
      have hx₂_ner2 : x₂ ≠ r₂ := (Finset.mem_erase.mp hx₂_R).1
      have hx₂_ner1 : x₂ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).1
      have hx₂_neq : x₂ ≠ q :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).2).1
      have hx₂_mem : x₂ ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_R).2).2).2
      have hx₁_p : x₁.Prime := Nat.prime_of_mem_primeFactors hx₁_mem
      have hx₂_p : x₂.Prime := Nat.prime_of_mem_primeFactors hx₂_mem
      have hx₁_odd : Odd x₁ := odd_of_mem_m_primeFactors_oc hodd P hx₁_mem
      have hx₂_odd : Odd x₂ := odd_of_mem_m_primeFactors_oc hodd P hx₂_mem
      have hr₂_lt_2x₂ : r₂ < 2 * x₂ :=
        (prime_dvd_quad_pair_bounds_c2a hr₂_p hx₁_odd hx₂_odd hx_lt hr₂_x₁ hr₂_x₂).2
      have h2r2_3x1 : 2 * r₂ < 3 * x₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hr₂_x₁))
          (two_mul_quad_lt_three_sq_c2a hx₁_p hx₁_odd)
      by_cases hx₂_h : x₂ ∣ P.s * P.v ^ 2
      · by_cases hx₂_sq : x₂ ^ 2 ∣ P.s * P.v ^ 2
        · exact (c2_A1_pair_x2_V1_exfalso P hα1 hp224 h5329p_7204r2 h4p_13r1 hr₂_lt_2x₂
            hr₁_p hx₂_p hx₂_ner1 hr₁_h hx₂_sq).elim
        · by_cases hx₁_h : x₁ ∣ P.s * P.v ^ 2
          · by_cases hx₁_sq : x₁ ^ 2 ∣ P.s * P.v ^ 2
            · exact (c2_A1_pair_x1_V1_exfalso P hα1 hp224 h5329p_7204r2 h4p_13r1
                h2r2_3x1 hr₂_lt_2x₂ hr₁_p hx₁_p hx₂_p hx₁_ner1 hx₂_ner1 hx_lt
                hr₁_h hx₁_sq hx₂_h).elim
            · exact c2_A1_pair_S1_S1_rad92 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem
                hr₁_neq hr₂_neq hlt hp224 hq73 hr₁_17 hr₂_37 h361p_508r2 h4p_13r1
                h2r2_3x1 hr₂_lt_2x₂ hx₁_p hx₂_p hx₁_ner1 hx₂_ner1 hx_lt hr₁_h hx₁_h hx₂_h
          · -- `x₁ ∈ W₁'`, `x₂ ∈ S₁'`
            have hdisj : Disjoint ({q, r₂, x₁} : Finset ℕ) ({r₁, x₂} : Finset ℕ) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h
              · exact hr₁_neq h.symm
              · exact hx₂_neq h.symm
              · exact hlt.ne' h
              · exact hx₂_ner2 h.symm
              · exact hx₁_ner1 h
              · exact hx_lt.ne h
            have h := p_sq_mul_prod_lt_two_n_c2a P hα1 ({q, r₂, x₁} : Finset ℕ)
              ({r₁, x₂} : Finset ℕ) hdisj
              (fun w hw ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact ⟨hq_mem, hq_nh⟩
                · exact ⟨hr₂_mem, hr₂_nh⟩
                · exact ⟨hx₁_mem, hx₁_h⟩)
              (fun w hw ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact ⟨hr₁_mem, hr₁_sq_nh⟩
                · exact ⟨hx₂_mem, hx₂_sq⟩)
            have hq_not : q ∉ ({r₂, x₁} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
              exact ⟨hr₂_neq.symm, hx₁_neq.symm⟩
            rw [Finset.prod_insert hq_not, Finset.prod_pair hx₁_ner2.symm,
              Finset.prod_pair hx₂_ner1.symm] at h
            have hcap5 : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * x₁ ^ 2 * x₂ < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * x₁ ^ 2 * x₂
                  = P.p ^ 2 * (q * (r₂ * x₁)) ^ 2 * (r₁ * x₂) := by ring
                _ < 2 * n := h
            have hr2_sq : r₂ ^ 2 < 3 * x₁ ^ 2 * x₂ := by
              have hmul : 2 * r₂ ^ 2 < 2 * (3 * x₁ ^ 2 * x₂) := by
                calc 2 * r₂ ^ 2 = (2 * r₂) * r₂ := by ring
                  _ < (3 * x₁ ^ 2) * (2 * x₂) := Nat.mul_lt_mul_of_lt_of_lt h2r2_3x1 hr₂_lt_2x₂
                  _ = 2 * (3 * x₁ ^ 2 * x₂) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hr2_4 : P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4 < 8 * n := by
              calc P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 4
                  = (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * r₂ ^ 2 := by ring
                _ < (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2) * (3 * x₁ ^ 2 * x₂) :=
                    Nat.mul_lt_mul_of_pos_left hr2_sq
                      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2)
                        (pow_pos hq_p.pos 2)) hr₁_p.pos) (pow_pos hr₂_p.pos 2))
                _ = 3 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ ^ 2 * x₁ ^ 2 * x₂) := by ring
                _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcap5 (by decide)
                _ ≤ 8 * n := by omega
            exact c2_A1_of_r2_pow4_rad92 hodd hperf P hα1 hq_p.pos h361 h4p_13r1 hq_lt_2r₂ hr2_4
      · exact finish_W1_large x₂ hx₂_mem hx₂_neq hx₂_ner1 hx₂_ner2 hx₂_h hr₂_lt_2x₂

/-! ### Block 5 — Master Exported Theorem `odd_perfect_case_C2_A_sub_55_92` -/

/-- **[Unconditional Inner Case `C2-A` — `(radical n) ^ 62 < n ^ 37`]**:
For an odd perfect number `n = P.p * P.m ^ 2` (`P.α = 1`) with `P.p ∣ σ 1 (q ^ 2)` (`e_q = 1`),
`q ∣ r₁ ^ 2 + r₁ + 1`, `q ∣ r₂ ^ 2 + r₂ + 1` (`r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`), and
`¬ (r₂ ∣ P.s * P.v ^ 2)`, we unconditionally have `(radical n) ^ 62 < n ^ 37`.
No `10 ^ 17 ≤ n` hypothesis is needed. -/
theorem odd_perfect_case_C2_A_sub_37_62
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_ndvd_h : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  by_cases hp_small : P.p ≤ 223
  · obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
    have hK2 : 225 ≤ (P.m / radical P.m) ^ 2 := by
      have := Nat.pow_le_pow_left h15_K 2; omega
    have hrad2 : (radical n) ^ 2 < n := by
      have hmul : 225 * (radical n) ^ 2 < 225 * n := by
        calc 225 * (radical n) ^ 2 ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
              Nat.mul_le_mul_right _ hK2
          _ = P.p * n := hK2_eq
          _ ≤ 223 * n := Nat.mul_le_mul_right n hp_small
          _ < 225 * n := Nat.mul_lt_mul_of_pos_right (by decide) hperf.2
      exact Nat.lt_of_mul_lt_mul_left hmul
    calc (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
      _ < n ^ 31 := Nat.pow_lt_pow_left hrad2 (by decide)
      _ ≤ n ^ 37 := Nat.pow_le_pow_right hperf.2 (by decide)
  · have hp224 : 224 ≤ P.p := by omega
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
    have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
    have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
    have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
    have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
      rwa [he1, mul_one, sigma_one_prime_sq_c2a hq_p] at hp_dvd_σq
    obtain ⟨hr₁_17, hq73⟩ := c2_r1_ge_17_of_p_ge_101 P.hp_prime P.hp4 (by omega)
      hq_p hq_odd hr₁_p hr₁_odd hr₁_neq hp_dvd hd1
    have hq_lt_2r₂ : q < 2 * r₂ :=
      (prime_dvd_quad_pair_bounds_c2a hq_p hr₁_odd hr₂_odd hlt hd1 hd2).2
    have hr₂_37 : 37 ≤ r₂ := by omega
    have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2a hq_p (by omega) hd1
    obtain ⟨k, hk⟩ := hp_dvd
    have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [hk, mul_comm]
    have h3_dvd_k : 3 ∣ k := by
      have h3q : 3 ∣ k * P.p := hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2a hq_mod3
      rcases Nat.prime_three.dvd_mul.mp h3q with h3k | h3p
      · exact h3k
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
        omega
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, zero_mul] at hk_eq; nlinarith
    have hk3 : 3 ≤ k := Nat.le_of_dvd hk_pos h3_dvd_k
    have h5329_p : 5329 * P.p ≤ 1801 * q ^ 2 := by
      have h1 : 5329 * (3 * P.p) ≤ 5329 * (q ^ 2 + q + 1) := by
        rw [hk_eq]
        exact Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right P.p hk3)
      have h2 : 5329 * (q ^ 2 + q + 1) ≤ 5403 * q ^ 2 := by nlinarith only [hq73]
      omega
    have h361 : 361 * P.p ≤ 127 * q ^ 2 := by nlinarith only [h5329_p]
    have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    have h5329p_7204r2 : 5329 * P.p < 7204 * r₂ ^ 2 := by
      calc 5329 * P.p ≤ 1801 * q ^ 2 := h5329_p
        _ < 1801 * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4r2 (by decide)
        _ = 7204 * r₂ ^ 2 := by ring
    have h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2 := by
      calc 361 * P.p ≤ 127 * q ^ 2 := h361
        _ < 127 * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4r2 (by decide)
        _ = 508 * r₂ ^ 2 := by ring
    have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) hd1))
        (two_mul_quad_lt_three_sq_c2a hr₁_p hr₁_odd)
    have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) :=
      q_dvd_h_contra_c2a hodd P hα1 hq_mem he1 hp_dvd_σq
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · exact odd_perfect_case_C2_A1_sub_55_92 hodd hperf P hα1 hq_mem he1 hr₁_mem hr₂_mem
        hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hp224 hr₁_17 hq73 hr₂_37 hk3 hq_mod3
        h361 h361p_508r2 h5329p_7204r2 hq_lt_2r₂ hk_eq hd1 hd2 hq_nh hr₁_h hr₂_ndvd_h
    · exact odd_perfect_case_C2_A0_sub_55_92 hodd hperf P hα1 hq_mem he1 hr₁_mem hr₂_mem
        hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hp224 hq73 hr₂_37 h361 h361p_508r2 h2q_3r1
        hq_lt_2r₂ hk_eq hd1 hd2 hq_nh hr₁_h hr₂_ndvd_h

/-- **[Unconditional Inner Case `C2-A` — `(radical n) ^ 72 < n ^ 43`]**:
Immediate corollary of `odd_perfect_case_C2_A_sub_37_62` (`37 / 62 < 43 / 72`). -/
theorem odd_perfect_case_C2_A_sub_43_72
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_ndvd_h : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have h62 := odd_perfect_case_C2_A_sub_37_62 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_ndvd_h
  have hpow : ((radical n) ^ 72) ^ 31 < (n ^ 43) ^ 31 := by
    calc ((radical n) ^ 72) ^ 31 = ((radical n) ^ 62) ^ 36 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 37) ^ 36 := Nat.pow_lt_pow_left h62 (by decide)
      _ = n ^ (37 * 36) := by rw [← pow_mul]
      _ ≤ n ^ (43 * 31) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 43) ^ 31 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 31 (Nat.zero_le _) hpow

/-- **[Unconditional Inner Case `C2-A` — `(radical n) ^ 82 < n ^ 49`]**:
Immediate corollary of `odd_perfect_case_C2_A_sub_43_72` (`43 / 72 < 49 / 82`). -/
theorem odd_perfect_case_C2_A_sub_49_82
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_ndvd_h : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 82 < n ^ 49 := by
  have h72 := odd_perfect_case_C2_A_sub_43_72 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_ndvd_h
  have hpow : ((radical n) ^ 82) ^ 36 < (n ^ 49) ^ 36 := by
    calc ((radical n) ^ 82) ^ 36 = ((radical n) ^ 72) ^ 41 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 43) ^ 41 := Nat.pow_lt_pow_left h72 (by decide)
      _ = n ^ (43 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 36) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 49) ^ 36 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 36 (Nat.zero_le _) hpow

/-- **[Unconditional Inner Case `C2-A` — `(radical n) ^ 92 < n ^ 55`]**:
Immediate corollary of `odd_perfect_case_C2_A_sub_49_82` (`49 / 82 < 55 / 92`). -/
theorem odd_perfect_case_C2_A_sub_55_92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_ndvd_h : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 92 < n ^ 55 := by
  have h82 := odd_perfect_case_C2_A_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_ndvd_h
  have hpow : ((radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
    calc ((radical n) ^ 92) ^ 41 = ((radical n) ^ 82) ^ 46 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 49) ^ 46 := Nat.pow_lt_pow_left h82 (by decide)
      _ = n ^ (49 * 46) := by rw [← pow_mul]
      _ ≤ n ^ (55 * 41) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow

end Strategy.Proofs
