module

public import Strategy.Proofs.TopPrimesEngine
public import Strategy.Proofs.ZelinskyAndRoberts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Upper Bound on the Product of the Three Largest Prime Factors

Proves unconditionally and purely over `ℕ` (completely elementary, without real numbers) the
world-record exponent `29 / 50 = 0.58000` for the product of the three largest prime factors
`P₁(n) * P₂(n) * P₃(n)` of any odd perfect number `n`, strictly improving the Bibby–Vyncke–Zelinsky
(2021) exponent `3 / 5 = 0.60000`:

1. `odd_perfect_top_three_primes_prod_lt`:
   `(P₁(n) * P₂(n) * P₃(n)) ^ 50 < 2 ^ 50 * n ^ 29` (`29 / 50 = 0.58000`).
2. `odd_perfect_top_three_primes_prod_lt_18_31`:
   `(P₁(n) * P₂(n) * P₃(n)) ^ 31 < 2 ^ 31 * n ^ 18` (`18 / 31 ≈ 0.58065`).
3. `odd_perfect_top_three_primes_prod_lt_7_12`:
   `(P₁(n) * P₂(n) * P₃(n)) ^ 12 < 2 ^ 12 * n ^ 7` (`7 / 12 ≈ 0.58333`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared private arithmetic and structural helpers (`_ttp`) -/

private theorem m_pos_ttp {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ttp {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_m_sq_eq_pow_mul_index_ttp {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_ttp {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_ttp P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem prime_pow_lt_sigma_ttp {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_two_eq_ttp {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem p_plus_one_mul_d_eq_two_m_sq_ttp {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    P.index * (P.p + 1) = 2 * P.m ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  rw [h]
  ring

private theorem two_mul_n_eq_index_ttp {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    2 * n = P.p * (P.p + 1) * P.index := by
  calc
    2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
    _ = P.p * (2 * P.m ^ 2) := by rw [hα1, pow_one]; ring
    _ = P.p * (P.index * (P.p + 1)) := by rw [← p_plus_one_mul_d_eq_two_m_sq_ttp P hα1]
    _ = P.p * (P.p + 1) * P.index := by ring

private theorem m_sq_eq_h_mul_index_ttp {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    2 * ((P.p + 1) / 2) = P.p + 1 ∧ P.m ^ 2 = ((P.p + 1) / 2) * P.index := by
  set h : ℕ := (P.p + 1) / 2
  have h2h : 2 * h = P.p + 1 := by
    have := P.hp4
    omega
  have hm2 : P.m ^ 2 = h * P.index := by
    have hmul : 2 * P.m ^ 2 = 2 * (h * P.index) := by
      calc
        2 * P.m ^ 2 = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_ttp P hα1).symm
        _ = P.index * (2 * h) := by rw [← h2h]
        _ = 2 * (h * P.index) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
  exact ⟨h2h, hm2⟩

private theorem mem_m_of_ne_p_ttp {n r : ℕ} (P : OddPerfectParams n)
    (hr_mem : r ∈ n.primeFactors) (hr_nep : r ≠ P.p) :
    r ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization r ∧
    r ^ (2 * P.m.factorization r) ∣ P.m ^ 2 ∧ r ^ 2 ∣ P.m ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_ttp P
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_m : r ∈ P.m.primeFactors := by
    have hpf := (omega_and_radical_eq_of_params n P).1
    rw [hpf, Finset.mem_insert] at hr_mem
    exact hr_mem.resolve_left hr_nep
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_m
  have he1 : 1 ≤ P.m.factorization r :=
    (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp hr_dvd_m
  have hr_pow_dvd : r ^ (2 * P.m.factorization r) ∣ P.m ^ 2 := by
    rw [mul_comm 2, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m r) 2
  have hr2_dvd : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd hr_dvd_m 2
  exact ⟨hr_m, he1, hr_pow_dvd, hr2_dvd⟩

private theorem sq_add_self_add_one_lt_sq_ttp {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a ^ 2 + a + 1 < b ^ 2 := by
  have h1 : a + 2 ≤ b := by
    have := Nat.odd_iff.mp ha
    have := Nat.odd_iff.mp hb
    omega
  have h2 : (a + 2) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
  omega

private theorem prime_coprime_sq_add_self_add_one_ttp {q : ℕ} (hq : q.Prime) :
    Nat.Coprime q (q ^ 2 + q + 1) := by
  refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hq_dvd : q ∣ q ^ 2 + q := by
    rw [sq]
    exact dvd_add (dvd_mul_left q q) dvd_rfl
  exact hq.not_dvd_one ((Nat.dvd_add_right hq_dvd).mp hdvd)

private theorem le_mul_of_dvd_mul_prime_sq_ttp {a q t : ℕ} (hq : q.Prime)
    (ha_pos : 0 < a) (ht_pos : 0 < t) (ha_lt : a < q ^ 2) (hdvd : a ∣ t * q ^ 2) :
    a ≤ t * q := by
  set g : ℕ := Nat.gcd a (q ^ 2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (q ^ 2) ha_pos
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a (q ^ 2)
  have hg_dvd_q2 : g ∣ q ^ 2 := Nat.gcd_dvd_right a (q ^ 2)
  have hg_le_a : g ≤ a := Nat.le_of_dvd ha_pos hg_dvd_a
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp hg_dvd_q2
  have hj_lt2 : j < 2 := by
    by_contra hge
    have hj2 : j = 2 := by omega
    rw [hj2] at hj_eq
    omega
  have hg_le_q : g ≤ q := by
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [hj_eq, pow_zero]; exact hq.one_le
    · rw [hj_eq, pow_one]
  have hcop : Nat.Coprime (a / g) (q ^ 2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_div : a / g ∣ t * (q ^ 2 / g) := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    have hmul : g * (t * (q ^ 2 / g)) = g * (a / g * c) := by
      calc
        g * (t * (q ^ 2 / g)) = t * (q ^ 2 / g * g) := by ring
        _ = t * q ^ 2 := by rw [Nat.div_mul_cancel hg_dvd_q2]
        _ = a * c := hc
        _ = (a / g * g) * c := by rw [Nat.div_mul_cancel hg_dvd_a]
        _ = g * (a / g * c) := by ring
    exact Nat.mul_left_cancel hg_pos hmul
  have hdvd_t : a / g ∣ t := hcop.dvd_of_dvd_mul_right hdvd_div
  have hdiv_le_t : a / g ≤ t := Nat.le_of_dvd ht_pos hdvd_t
  calc
    a = a / g * g := (Nat.div_mul_cancel hg_dvd_a).symm
    _ ≤ t * q := Nat.mul_le_mul hdiv_le_t hg_le_q

private theorem sigma_comp_dvd_index_ttp {n r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_m : r ∈ P.m.primeFactors)
    (hndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.index := by
  have hprod : P.p * P.index = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    calc
      P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
      _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_ttp P).symm
      _ = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) :=
          sigma_m_sq_eq_prod_components_ttp P
  have hdvd_prod : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p * P.index := by
    rw [hprod]
    exact Finset.dvd_prod_of_mem _ hr_m
  have hcop : Nat.Coprime (σ 1 (r ^ (2 * P.m.factorization r))) P.p :=
    (P.hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

private theorem two_sigma_comp_dvd_index_ttp {n r₁ r₂ : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hr₁_m : r₁ ∈ P.m.primeFactors) (hr₂_m : r₂ ∈ P.m.primeFactors)
    (hne : r₁ ≠ r₂)
    (hndvd₁ : ¬ (P.p ∣ σ 1 (r₁ ^ (2 * P.m.factorization r₁))))
    (hndvd₂ : ¬ (P.p ∣ σ 1 (r₂ ^ (2 * P.m.factorization r₂)))) :
    σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) ∣ P.index := by
  classical
  have hsub : ({r₁, r₂} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr₁_m
    · exact hr₂_m
  have hprod : P.p * P.index = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    calc
      P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
      _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_ttp P).symm
      _ = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) :=
          sigma_m_sq_eq_prod_components_ttp P
  have hdvd_prod : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) ∣
      P.p * P.index := by
    rw [hprod]
    have hpair : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) =
        ∏ x ∈ ({r₁, r₂} : Finset ℕ), σ 1 (x ^ (2 * P.m.factorization x)) := by
      rw [Finset.prod_pair hne]
    rw [hpair]
    exact ⟨∏ x ∈ P.m.primeFactors \ {r₁, r₂}, σ 1 (x ^ (2 * P.m.factorization x)), by
      rw [mul_comm, Finset.prod_sdiff hsub]⟩
  have hndvd_mul : ¬ (P.p ∣ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) *
      σ 1 (r₂ ^ (2 * P.m.factorization r₂))) := fun hdiv ↦
    (P.hp_prime.dvd_mul.mp hdiv).elim hndvd₁ hndvd₂
  have hcop : Nat.Coprime (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) *
      σ 1 (r₂ ^ (2 * P.m.factorization r₂))) P.p :=
    (P.hp_prime.coprime_iff_not_dvd.mpr hndvd_mul).symm
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

private theorem sigma_sq_dvd_sigma_sq_of_fact_one_ttp {m' r : ℕ} (hm'_pos : 0 < m')
    (hr_m' : r ∈ m'.primeFactors) (hr_e1 : m'.factorization r = 1) :
    r ^ 2 + r + 1 ∣ σ 1 (m' ^ 2) := by
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
  have hr_dvd : r ∣ m' := Nat.dvd_of_mem_primeFactors hr_m'
  set M : ℕ := m' / r
  have hm'_eq : m' = r * M := (Nat.mul_div_cancel' hr_dvd).symm
  have hr_ndvd_M : ¬ (r ∣ M) := by
    intro hdiv
    have hr2 : r ^ 2 ∣ m' := by
      rw [hm'_eq, sq]
      exact mul_dvd_mul_left r hdiv
    have hle : 2 ≤ m'.factorization r := (hr_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mp hr2
    omega
  have hcop : Nat.Coprime r M := hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_M
  have hm'2 : m' ^ 2 = r ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
  rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2),
    sigma_prime_pow_two_eq_ttp hr_pr]
  exact dvd_mul_right _ _

private theorem mem_div_prime_of_ne_ttp {m q m' r : ℕ} (hm_pos : 0 < m) (hm'_pos : 0 < m')
    (hq_pr : q.Prime) (hm_eq : m = q * m') (hr_m : r ∈ m.primeFactors) (hne : r ≠ q) :
    r ∈ m'.primeFactors ∧ m'.factorization r = m.factorization r := by
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_dvd_m : r ∣ m := Nat.dvd_of_mem_primeFactors hr_m
  have hcop : Nat.Coprime r q := (Nat.coprime_primes hr_pr hq_pr).mpr hne
  have hr_dvd_m' : r ∣ m' := hcop.dvd_of_dvd_mul_left (hm_eq ▸ hr_dvd_m)
  have hr_m' : r ∈ m'.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_m', hm'_pos.ne'⟩
  have hq_fact : q.factorization r = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp hdvd)
  have hfact : m.factorization r = m'.factorization r := by
    rw [hm_eq, Nat.factorization_mul hq_pr.ne_zero hm'_pos.ne', add_apply, hq_fact, zero_add]
  have _ := hm_pos
  exact ⟨hr_m', hfact.symm⟩

private theorem lift_sq_two_mul_ttp {a n : ℕ} (hn : 1 ≤ n) (h : a ^ 2 < 2 * n) :
    a ^ 50 < 2 ^ 50 * n ^ 29 := by
  have h1 : a ^ 2 < 2 ^ 2 * n ^ 1 := by
    have : 2 ^ 2 * n ^ 1 = 4 * n := by ring
    omega
  exact pow_lift_two_bound hn (by decide) h1 (by decide)

/-! ### Block 1 — Cases 1–4 (`P.p ∉ {P₁, P₂, P₃}`, `5 ≤ P.α`, `P.p = P₃`, `P.p = P₂`) -/

/-- **Case 1**: `P.p ∉ {P₁, P₂, P₃}`. -/
private theorem case1_not_euler_ttp {n P₁ P₂ P₃ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (h1 : P.p ≠ P₁) (h2 : P.p ≠ P₂) (h3 : P.p ≠ P₃) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hP₁_pr : P₁.Prime := Nat.prime_of_mem_primeFactors hP₁_mem
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  have h1_d := (mem_m_of_ne_p_ttp P hP₁_mem h1.symm).2.2.2
  have h2_d := (mem_m_of_ne_p_ttp P hP₂_mem h2.symm).2.2.2
  have h3_d := (mem_m_of_ne_p_ttp P hP₃_mem h3.symm).2.2.2
  have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
    ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow 2 2
  have hcop12_3 : Nat.Coprime (P₁ ^ 2 * P₂ ^ 2) (P₃ ^ 2) :=
    (((Nat.coprime_primes hP₁_pr hP₃_pr).mpr (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne').pow 2 2).mul_left
      (((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow 2 2)
  have hprod_dvd : P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 ∣ P.m ^ 2 :=
    hcop12_3.mul_dvd_of_dvd_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd h1_d h2_d) h3_d
  have hprod_le : (P₁ * P₂ * P₃) ^ 2 ≤ P.m ^ 2 := by
    have hle := Nat.le_of_dvd (pow_pos (m_pos_ttp P) 2) hprod_dvd
    have heq : (P₁ * P₂ * P₃) ^ 2 = P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 := by ring
    rwa [heq]
  have hpα_gt1 : 1 < P.p ^ P.α := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    exact lt_of_lt_of_le P.hp_prime.one_lt
      (by simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1)
  have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
    have hn_gt : P.m ^ 2 < n := by
      conv_rhs => rw [P.hn_eq]
      exact lt_mul_of_one_lt_left (pow_pos (m_pos_ttp P) 2) hpα_gt1
    omega
  exact lift_sq_two_mul_ttp hperf.2 hsq_lt

/-- Helper for Case 2: if `5 ≤ P.α` and `r₁, r₂` are distinct non-Euler prime factors of `n`,
then `(P.p * r₁ * r₂) ^ 50 < 2 ^ 50 * n ^ 29`. -/
private theorem case2_step_ttp {n r₁ r₂ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hr₁_mem : r₁ ∈ n.primeFactors) (hr₂_mem : r₂ ∈ n.primeFactors)
    (hr₁_nep : r₁ ≠ P.p) (hr₂_nep : r₂ ≠ P.p) (hne : r₁ ≠ r₂) :
    (P.p * r₁ * r₂) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hr₁_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have h1_d := (mem_m_of_ne_p_ttp P hr₁_mem hr₁_nep).2.2.2
  have h2_d := (mem_m_of_ne_p_ttp P hr₂_mem hr₂_nep).2.2.2
  have hcop : Nat.Coprime (r₁ ^ 2) (r₂ ^ 2) :=
    ((Nat.coprime_primes hr₁_pr hr₂_pr).mpr hne).pow 2 2
  have hprod_le : r₁ ^ 2 * r₂ ^ 2 ≤ P.m ^ 2 :=
    Nat.le_of_dvd (pow_pos (m_pos_ttp P) 2) (hcop.mul_dvd_of_dvd_of_dvd h1_d h2_d)
  have hp2_lt : P.p ^ 2 < P.p ^ P.α := Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega)
  have hlt_n : (P.p * r₁ * r₂) ^ 2 < n := by
    calc
      (P.p * r₁ * r₂) ^ 2 = P.p ^ 2 * (r₁ ^ 2 * r₂ ^ 2) := by ring
      _ < P.p ^ P.α * (r₁ ^ 2 * r₂ ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hp2_lt (Nat.mul_pos (pow_pos hr₁_pr.pos 2) (pow_pos hr₂_pr.pos 2))
      _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_left _ hprod_le
      _ = n := P.hn_eq.symm
  exact lift_sq_two_mul_ttp hperf.2 (by omega)

/-- **Case 2**: `5 ≤ P.α` and `P.p ∈ {P₁, P₂, P₃}`. -/
private theorem case2_alpha_ge_five_ttp {n P₁ P₂ P₃ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (hmem : P.p = P₁ ∨ P.p = P₂ ∨ P.p = P₃) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  rcases hmem with hp1 | hp2 | hp3
  · rw [← hp1]
    exact case2_step_ttp hperf P hα5 hP₂_mem hP₃_mem (by omega) (by omega) hP₃_lt_P₂.ne'
  · have heq : P₁ * P₂ * P₃ = P.p * P₁ * P₃ := by rw [hp2]; ring
    rw [heq]
    exact case2_step_ttp hperf P hα5 hP₁_mem hP₃_mem (by omega) (by omega)
      (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne'
  · have heq : P₁ * P₂ * P₃ = P.p * P₁ * P₂ := by rw [hp3]; ring
    rw [heq]
    exact case2_step_ttp hperf P hα5 hP₁_mem hP₂_mem (by omega) (by omega) hP₂_lt_P₁.ne'

/-- **Case 3**: `P.α = 1` and `P.p = P₃`. -/
private theorem case3_p_eq_P3_ttp {n P₁ P₂ P₃ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp3 : P.p = P₃) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hP₁_pr : P₁.Prime := Nat.prime_of_mem_primeFactors hP₁_mem
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have h1_d := (mem_m_of_ne_p_ttp P hP₁_mem (by omega)).2.2.2
  have h2_d := (mem_m_of_ne_p_ttp P hP₂_mem (by omega)).2.2.2
  set h : ℕ := (P.p + 1) / 2
  obtain ⟨h2h, hm2_hd⟩ := m_sq_eq_h_mul_index_ttp P hα1
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hh_lt_p : h < P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hcop1h : Nat.Coprime (P₁ ^ 2) h :=
    (hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hh_pos hd; omega).pow_left 2
  have hcop2h : Nat.Coprime (P₂ ^ 2) h :=
    (hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hh_pos hd; omega).pow_left 2
  have h1_ind : P₁ ^ 2 ∣ P.index := hcop1h.dvd_of_dvd_mul_left (hm2_hd ▸ h1_d)
  have h2_ind : P₂ ^ 2 ∣ P.index := hcop2h.dvd_of_dvd_mul_left (hm2_hd ▸ h2_d)
  have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
    ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow 2 2
  have hind_ge : P₁ ^ 2 * P₂ ^ 2 ≤ P.index :=
    Nat.le_of_dvd (index_pos_ttp P) (hcop12.mul_dvd_of_dvd_of_dvd h1_ind h2_ind)
  have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
    rw [two_mul_n_eq_index_ttp P hα1, ← hp3]
    calc
      (P₁ * P₂ * P.p) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₂ ^ 2) := by ring
      _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₂ ^ 2) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
            (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
      _ ≤ (P.p * (P.p + 1)) * P.index := Nat.mul_le_mul_left _ hind_ge
  exact lift_sq_two_mul_ttp hperf.2 hsq_lt

/-- **Case 4**: `P.α = 1` and `P.p = P₂`. -/
private theorem case4_p_eq_P2_ttp {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₁_odd : Odd P₁) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp2 : P.p = P₂) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hm_pos : 0 < P.m := m_pos_ttp P
  have hP₁_pr : P₁.Prime := Nat.prime_of_mem_primeFactors hP₁_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  obtain ⟨hP₁_m, hP₁_e1, hP₁_pow_dvd, hP₁_sq_dvd⟩ := mem_m_of_ne_p_ttp P hP₁_mem (by omega)
  obtain ⟨hP₃_m, _, _, _⟩ := mem_m_of_ne_p_ttp P hP₃_mem (by omega)
  set h : ℕ := (P.p + 1) / 2
  obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_ttp P hα1
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hh_lt_p : h < P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hcop1h : Nat.Coprime P₁ h :=
    hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hh_pos hd; omega
  have hP₃_sq_lt_P₁_sq : P₃ ^ 2 < P₁ ^ 2 :=
    Nat.pow_lt_pow_left (lt_trans hP₃_lt_P₂ hP₂_lt_P₁) (by decide)
  by_cases he1_2 : 2 ≤ P.m.factorization P₁
  · -- Subcase 4a: 2 ≤ e₁
    have hP₁4_dvd_ind : P₁ ^ 4 ∣ P.index := by
      have h1 : P₁ ^ 4 ∣ P.m ^ 2 :=
        dvd_trans (Nat.pow_dvd_pow P₁ (by omega : 4 ≤ 2 * P.m.factorization P₁)) hP₁_pow_dvd
      exact (hcop1h.pow_left 4).dvd_of_dvd_mul_left (hm2_hd ▸ h1)
    have hind_ge : P₁ ^ 4 ≤ P.index := Nat.le_of_dvd (index_pos_ttp P) hP₁4_dvd_ind
    have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
      rw [two_mul_n_eq_index_ttp P hα1, ← hp2]
      calc
        (P₁ * P.p * P₃) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₃ ^ 2) := by ring
        _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₁ ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
              (Nat.mul_lt_mul_of_pos_left hP₃_sq_lt_P₁_sq (pow_pos hP₁_pr.pos 2))
        _ = (P.p * (P.p + 1)) * P₁ ^ 4 := by ring
        _ ≤ (P.p * (P.p + 1)) * P.index := Nat.mul_le_mul_left _ hind_ge
    exact lift_sq_two_mul_ttp hperf.2 hsq_lt
  · have he1_1 : P.m.factorization P₁ = 1 := by omega
    by_cases hp_dvd : P.p ∣ P₁ ^ 2 + P₁ + 1
    · -- Subcase 4c: e₁ = 1 and P.p ∣ P₁ ^ 2 + P₁ + 1
      obtain ⟨hm_eq, hm'_pos, _, _, _, _, _, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
        alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₁_m he1_1 hp_dvd
      set m' : ℕ := P.m / P₁
      set t : ℕ := σ 1 (m' ^ 2) / P₁ ^ 2
      obtain ⟨hP₃_m', _⟩ :=
        mem_div_prime_of_ne_ttp hm_pos hm'_pos hP₁_pr hm_eq hP₃_m (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne
      by_cases he3_2 : 2 ≤ m'.factorization P₃
      · -- Subcase 4c-i: 2 ≤ e₃
        have hP₃2_dvd_m' : P₃ ^ 2 ∣ m' :=
          (hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mpr he3_2
        have hP₃4_dvd_m'2 : P₃ ^ 4 ∣ m' ^ 2 := by
          have h := pow_dvd_pow_of_dvd hP₃2_dvd_m' 2
          rwa [← pow_mul] at h
        have hn_ge : P.p * P₁ ^ 2 * P₃ ^ 4 ≤ n := by
          have hdvd : P.p * P₁ ^ 2 * P₃ ^ 4 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            change P.p * P₁ ^ 2 * P₃ ^ 4 ∣ P.p ^ P.α * P.m ^ 2
            rw [hα1, pow_one, hm_eq, mul_pow, mul_assoc]
            exact mul_dvd_mul_left P.p (mul_dvd_mul_left (P₁ ^ 2) hP₃4_dvd_m'2)
          exact Nat.le_of_dvd hperf.2 hdvd
        have h2n_gt : P.p * P₁ ^ 4 < 2 * n := by
          rw [h2n]
          have h1 : P₁ ^ 2 * P₁ ^ 2 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
          have h2 : P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * 1 * P.p <
              P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * t * (P.p + 1) :=
            Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : 1 ≤ t))
              (Nat.lt_succ_self _)
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (by omega)) (by omega))
          have h3 : P.p * P₁ ^ 4 = (P₁ ^ 2 * P₁ ^ 2) * P.p := by ring
          have h4 : P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * 1 * P.p = (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) * P.p := by
            ring
          exact lt_trans (by rw [h3, h4]; exact Nat.mul_lt_mul_of_pos_right h1 P.hp_prime.pos) h2
        have hpow4_lt : (P₁ * P₂ * P₃) ^ 4 < 2 ^ 4 * n ^ 2 := by
          have hp2_lt : P.p ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left (by omega : P.p < P₁) (by decide)
          have hpos_fac : 0 < P.p ^ 2 * P₁ ^ 4 * P₃ ^ 4 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₁_pr.pos 4))
              (pow_pos hP₃_pr.pos 4)
          have hpos_rhs : 0 < P.p * P₁ ^ 2 * P₃ ^ 4 :=
            Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (pow_pos hP₁_pr.pos 2)) (pow_pos hP₃_pr.pos 4)
          have h2n2 : (P₁ * P₂ * P₃) ^ 4 < 2 * n ^ 2 := by
            calc
              (P₁ * P₂ * P₃) ^ 4 = (P.p ^ 2 * P₁ ^ 4 * P₃ ^ 4) * P.p ^ 2 := by rw [← hp2]; ring
              _ < (P.p ^ 2 * P₁ ^ 4 * P₃ ^ 4) * P₁ ^ 2 := Nat.mul_lt_mul_of_pos_left hp2_lt hpos_fac
              _ = (P.p * P₁ ^ 4) * (P.p * P₁ ^ 2 * P₃ ^ 4) := by ring
              _ < (2 * n) * (P.p * P₁ ^ 2 * P₃ ^ 4) := Nat.mul_lt_mul_of_pos_right h2n_gt hpos_rhs
              _ ≤ (2 * n) * n := Nat.mul_le_mul_left _ hn_ge
              _ = 2 * n ^ 2 := by ring
          have h2lt16 : 2 * n ^ 2 < 2 ^ 4 * n ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2 ^ 4) (pow_pos hperf.2 2)
          exact lt_trans h2n2 h2lt16
        exact pow_lift_two_bound hperf.2 (by decide) hpow4_lt (by decide)
      · -- Subcase 4c-ii: e₃ = 1
        have he3_1 : m'.factorization P₃ = 1 := by
          have h1 : 1 ≤ m'.factorization P₃ :=
            (hP₃_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₃_m')
          omega
        have hσ3_dvd : P₃ ^ 2 + P₃ + 1 ∣ t * P₁ ^ 2 := by
          rw [← hσm'_eq]
          exact sigma_sq_dvd_sigma_sq_of_fact_one_ttp hm'_pos hP₃_m' he3_1
        have hP₃_sum_lt : P₃ ^ 2 + P₃ + 1 < P₁ ^ 2 :=
          sq_add_self_add_one_lt_sq_ttp hP₃_odd hP₁_odd (lt_trans hP₃_lt_P₂ hP₂_lt_P₁)
        have hP₃_sq_lt : P₃ ^ 2 < t * P₁ := by
          have hle := le_mul_of_dvd_mul_prime_sq_ttp hP₁_pr (by omega) (by omega) hP₃_sum_lt hσ3_dvd
          omega
        have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
          rw [h2n, ← hp2]
          have hp_lt_P₁ : P.p < P₁ := by omega
          have h1 : P.p ^ 2 < P.p * P₁ := by
            rw [sq]
            exact Nat.mul_lt_mul_of_pos_left hp_lt_P₁ P.hp_prime.pos
          have h2 : P₁ ^ 2 * P₁ ^ 2 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
          calc
            (P₁ * P.p * P₃) ^ 2 = P₁ ^ 2 * (P.p ^ 2 * P₃ ^ 2) := by ring
            _ < P₁ ^ 2 * ((P.p * P₁) * (t * P₁)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 hP₃_sq_lt)
                  (pow_pos hP₁_pr.pos 2)
            _ = (P₁ ^ 2 * P₁ ^ 2) * (t * P.p) := by ring
            _ < (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) * (t * (P.p + 1)) :=
                Nat.mul_lt_mul_of_lt_of_lt h2
                  (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega))
            _ = P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * t * (P.p + 1) := by ring
        exact lift_sq_two_mul_ttp hperf.2 hsq_lt
    · -- Subcase 4b: e₁ = 1 and ¬ (P.p ∣ P₁ ^ 2 + P₁ + 1)
      have hσ1_eq : σ 1 (P₁ ^ (2 * P.m.factorization P₁)) = P₁ ^ 2 + P₁ + 1 := by
        rw [he1_1, mul_one]
        exact sigma_prime_pow_two_eq_ttp hP₁_pr
      have hσ1_dvd_ind : P₁ ^ 2 + P₁ + 1 ∣ P.index := by
        rw [← hσ1_eq]
        exact sigma_comp_dvd_index_ttp P hα1 hP₁_m (by rwa [hσ1_eq])
      have hP₁2_dvd_ind : P₁ ^ 2 ∣ P.index :=
        (hcop1h.pow_left 2).dvd_of_dvd_mul_left (hm2_hd ▸ hP₁_sq_dvd)
      have hcop_1 : Nat.Coprime (P₁ ^ 2) (P₁ ^ 2 + P₁ + 1) :=
        (prime_coprime_sq_add_self_add_one_ttp hP₁_pr).pow_left 2
      have hind_gt : P₁ ^ 4 < P.index := by
        have hle := Nat.le_of_dvd (index_pos_ttp P)
          (hcop_1.mul_dvd_of_dvd_of_dvd hP₁2_dvd_ind hσ1_dvd_ind)
        have hlt : P₁ ^ 4 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
          calc
            P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
            _ < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
        exact lt_of_lt_of_le hlt hle
      have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
        rw [two_mul_n_eq_index_ttp P hα1, ← hp2]
        calc
          (P₁ * P.p * P₃) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₃ ^ 2) := by ring
          _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₁ ^ 2) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
                (Nat.mul_lt_mul_of_pos_left hP₃_sq_lt_P₁_sq (pow_pos hP₁_pr.pos 2))
          _ = (P.p * (P.p + 1)) * P₁ ^ 4 := by ring
          _ < (P.p * (P.p + 1)) * P.index :=
              Nat.mul_lt_mul_of_pos_left hind_gt (Nat.mul_pos P.hp_prime.pos (Nat.succ_pos _))
      exact lift_sq_two_mul_ttp hperf.2 hsq_lt

/-! ### Block 2 — Cases 5–6 (`P.α = 1`, `P.p = P₁`, `¬ (P.p ∣ σ(P₂ ^ (2 * e₂)))`) -/

/-- **Case 5**: `P.α = 1`, `P.p = P₁`, and `P.p` divides neither `σ(P₂^(2*e₂))` nor `σ(P₃^(2*e₃))`. -/
private theorem case5_p_eq_P1_neither_ttp {n P₁ P₂ P₃ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hndvd₂ : ¬ (P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))))
    (hndvd₃ : ¬ (P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  obtain ⟨hP₂_m, hP₂_e1, _, _⟩ := mem_m_of_ne_p_ttp P hP₂_mem (by omega)
  obtain ⟨hP₃_m, hP₃_e1, _, _⟩ := mem_m_of_ne_p_ttp P hP₃_mem (by omega)
  have hdvd_ind := two_sigma_comp_dvd_index_ttp P hα1 hP₂_m hP₃_m hP₃_lt_P₂.ne' hndvd₂ hndvd₃
  have h2_lt : P₂ ^ 2 < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by omega))
      (prime_pow_lt_sigma_ttp hP₂_pr (by omega))
  have h3_lt : P₃ ^ 2 < σ 1 (P₃ ^ (2 * P.m.factorization P₃)) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hP₃_pr.pos (by omega))
      (prime_pow_lt_sigma_ttp hP₃_pr (by omega))
  have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h2_lt h3_lt)
      (Nat.le_of_dvd (index_pos_ttp P) hdvd_ind)
  have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
    rw [two_mul_n_eq_index_ttp P hα1, ← hp1]
    calc
      (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
      _ < (P.p * (P.p + 1)) * P.index :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
  exact lift_sq_two_mul_ttp hperf.2 hsq_lt

/-- **Subcase 6c** (`a₂ = 1`, so `P₂ ∣ P.index` and `P₂ ^ 2 + P₂ + 1 ∣ P.index`). -/
private theorem case6c_a2_eq_one_ttp {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₂_odd : Odd P₂) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1)
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))
    (hP₂_dvd_ind : P₂ ∣ P.index) (hσ2_dvd_ind : P₂ ^ 2 + P₂ + 1 ∣ P.index) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hm_pos : 0 < P.m := m_pos_ttp P
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  by_cases he3_2 : 2 ≤ P.m.factorization P₃
  · -- Subcase 6c-i: 2 ≤ e₃
    have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) :=
      prime_coprime_sq_add_self_add_one_ttp hP₂_pr
    have hind_gt : P₂ ^ 3 < P.index := by
      have hle := Nat.le_of_dvd (index_pos_ttp P)
        (hcop2.mul_dvd_of_dvd_of_dvd hP₂_dvd_ind hσ2_dvd_ind)
      have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
        calc
          P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
          _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
      exact lt_of_lt_of_le hlt hle
    have h2n_gt : P.p ^ 2 * P₂ ^ 3 < 2 * n := by
      rw [two_mul_n_eq_index_ttp P hα1]
      calc
        P.p ^ 2 * P₂ ^ 3 = (P.p * P.p) * P₂ ^ 3 := by ring
        _ < (P.p * (P.p + 1)) * P.index :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
    have hp3_lt : P.p ^ 3 < 3 * n := by
      rw [hp1]
      exact prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
    have hn_ge : P.p * P₂ ^ 2 * P₃ ^ 4 ≤ n := by
      have h2_d := (mem_m_of_ne_p_ttp P hP₂_mem (by omega)).2.2.2
      have h3_d : P₃ ^ 4 ∣ P.m ^ 2 :=
        dvd_trans (Nat.pow_dvd_pow P₃ (by omega : 4 ≤ 2 * P.m.factorization P₃))
          (mem_m_of_ne_p_ttp P hP₃_mem (by omega)).2.2.1
      have hcop23 : Nat.Coprime (P₂ ^ 2) (P₃ ^ 4) :=
        ((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow 2 4
      have hdvd : P.p * P₂ ^ 2 * P₃ ^ 4 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        rw [hα1, pow_one, mul_assoc]
        exact mul_dvd_mul_left P.p (hcop23.mul_dvd_of_dvd_of_dvd h2_d h3_d)
      exact Nat.le_of_dvd hperf.2 hdvd
    have hpow9 : 1 * (P₁ * P₂ * P₃) ^ 9 < 12 * n ^ 5 := by
      have hsq : P.p ^ 4 * P₂ ^ 6 < 4 * n ^ 2 := by
        have h := Nat.pow_lt_pow_left h2n_gt (by decide : 2 ≠ 0)
        have hlhs : (P.p ^ 2 * P₂ ^ 3) ^ 2 = P.p ^ 4 * P₂ ^ 6 := by ring
        have hrhs : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
        rwa [hlhs, hrhs] at h
      have hsq_n : P.p ^ 2 * P₂ ^ 4 * P₃ ^ 8 ≤ n ^ 2 := by
        have h := Nat.pow_le_pow_left hn_ge 2
        have hlhs : (P.p * P₂ ^ 2 * P₃ ^ 4) ^ 2 = P.p ^ 2 * P₂ ^ 4 * P₃ ^ 8 := by ring
        rwa [hlhs] at h
      have hpos1 : 0 < P.p ^ 9 * P₂ ^ 9 * P₃ ^ 8 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 9) (pow_pos hP₂_pr.pos 9))
          (pow_pos hP₃_pr.pos 8)
      have hpos2 : 0 < P.p ^ 2 * P₂ ^ 4 * P₃ ^ 8 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 4))
          (pow_pos hP₃_pr.pos 8)
      calc
        1 * (P₁ * P₂ * P₃) ^ 9 = (P.p ^ 9 * P₂ ^ 9 * P₃ ^ 8) * P₃ := by rw [← hp1]; ring
        _ < (P.p ^ 9 * P₂ ^ 9 * P₃ ^ 8) * P₂ := Nat.mul_lt_mul_of_pos_left hP₃_lt_P₂ hpos1
        _ = (P.p ^ 4 * P₂ ^ 6 * P.p ^ 3) * (P.p ^ 2 * P₂ ^ 4 * P₃ ^ 8) := by ring
        _ < ((4 * n ^ 2) * (3 * n)) * (P.p ^ 2 * P₂ ^ 4 * P₃ ^ 8) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hsq hp3_lt) hpos2
        _ ≤ ((4 * n ^ 2) * (3 * n)) * n ^ 2 := Nat.mul_le_mul_left _ hsq_n
        _ = 12 * n ^ 5 := by ring
    exact pow_lift_two_bound_mul hperf.2 (by decide) hpow9 (by norm_num) (by decide)
  · -- Subcase 6c-ii: e₃ = 1
    have hP₃_e1 : 1 ≤ P.m.factorization P₃ := (mem_m_of_ne_p_ttp P hP₃_mem (by omega)).2.1
    have he3_1 : P.m.factorization P₃ = 1 := by omega
    have hp_dvd_sum : P.p ∣ P₃ ^ 2 + P₃ + 1 := by
      rwa [he3_1, mul_one, sigma_prime_pow_two_eq_ttp hP₃_pr] at hp_dvd_P₃
    obtain ⟨hm_eq, hm'_pos, _, _, _, hpk, hk1, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
      alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₃_m he3_1 hp_dvd_sum
    set m' : ℕ := P.m / P₃
    set k : ℕ := (P₃ ^ 2 + P₃ + 1) / P.p
    set t : ℕ := σ 1 (m' ^ 2) / P₃ ^ 2
    have hind_eq : P.index = k * (t * P₃ ^ 2) := by
      have hmul : P.p * P.index = P.p * (k * (t * P₃ ^ 2)) := by
        have hcop3m' : Nat.Coprime P₃ m' := by
          have h1 := (alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₃_m he3_1 hp_dvd_sum).2.2.1
          exact h1
        have hm2_eq : P.m ^ 2 = P₃ ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
        calc
          P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
          _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_ttp P).symm
          _ = σ 1 (P₃ ^ 2) * σ 1 (m' ^ 2) := by
              rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop3m'.pow 2 2)]
          _ = (P₃ ^ 2 + P₃ + 1) * (t * P₃ ^ 2) := by
              rw [sigma_prime_pow_two_eq_ttp hP₃_pr, hσm'_eq]
          _ = (P.p * k) * (t * P₃ ^ 2) := by rw [← hpk]
          _ = P.p * (k * (t * P₃ ^ 2)) := by ring
      exact Nat.mul_left_cancel P.hp_prime.pos hmul
    have hk_lt_P₂ : k < P₂ := by
      have h1 : P.p * k < P.p * P₂ := by
        calc
          P.p * k = P₃ ^ 2 + P₃ + 1 := hpk
          _ < P₂ ^ 2 := sq_add_self_add_one_lt_sq_ttp hP₃_odd hP₂_odd hP₃_lt_P₂
          _ = P₂ * P₂ := by ring
          _ < P.p * P₂ := Nat.mul_lt_mul_of_pos_right (by omega) hP₂_pr.pos
      exact Nat.lt_of_mul_lt_mul_left h1
    have hP₂_ndvd_k : ¬ (P₂ ∣ k) := fun hdiv ↦ by
      have := Nat.le_of_dvd hk1 hdiv; omega
    have hP₂_dvd_tP3 : P₂ ∣ t * P₃ ^ 2 := by
      rw [hind_eq] at hP₂_dvd_ind
      exact (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_k).dvd_of_dvd_mul_left hP₂_dvd_ind
    obtain ⟨hP₂_m', hP₂_fact_m'⟩ :=
      mem_div_prime_of_ne_ttp hm_pos hm'_pos hP₃_pr hm_eq hP₂_m hP₃_lt_P₂.ne'
    have hσ2_dvd_tP3 : P₂ ^ 2 + P₂ + 1 ∣ t * P₃ ^ 2 := by
      rw [← hσm'_eq]
      exact sigma_sq_dvd_sigma_sq_of_fact_one_ttp hm'_pos hP₂_m' (by omega)
    have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) :=
      prime_coprime_sq_add_self_add_one_ttp hP₂_pr
    have htP3_gt : P₂ ^ 3 < t * P₃ ^ 2 := by
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (pow_pos hP₃_pr.pos 2))
        (hcop2.mul_dvd_of_dvd_of_dvd hP₂_dvd_tP3 hσ2_dvd_tP3)
      have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
        calc
          P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
          _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
      exact lt_of_lt_of_le hlt hle
    have h2n_gt : k * P.p ^ 2 * P₂ ^ 3 < 2 * n := by
      rw [h2n, ← hpk]
      calc
        k * P.p ^ 2 * P₂ ^ 3 = (P.p * k) * (P₂ ^ 3 * P.p) := by ring
        _ < (P.p * k) * ((t * P₃ ^ 2) * (P.p + 1)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt htP3_gt (Nat.lt_succ_self _))
              (Nat.mul_pos P.hp_prime.pos hk1)
        _ = P₃ ^ 2 * (P.p * k) * t * (P.p + 1) := by ring
    have hpow7 : 1 * (P₁ * P₂ * P₃) ^ 7 < 16 * n ^ 4 := by
      have h4 : k ^ 4 * P.p ^ 8 * P₂ ^ 12 < 16 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
        have hlhs : (k * P.p ^ 2 * P₂ ^ 3) ^ 4 = k ^ 4 * P.p ^ 8 * P₂ ^ 12 := by ring
        have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hP₃5_lt : P₃ ^ 5 < P₂ ^ 5 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
      have hP₃2_lt : P₃ ^ 2 < P.p * k := by rw [hpk]; omega
      have hk3_ge1 : 1 ≤ k ^ 3 := one_le_pow₀ hk1
      have hpos1 : 0 < P.p ^ 7 * P₂ ^ 7 * P₃ ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 7) (pow_pos hP₂_pr.pos 7))
          (pow_pos hP₃_pr.pos 2)
      have hpos2 : 0 < P.p ^ 7 * P₂ ^ 12 :=
        Nat.mul_pos (pow_pos P.hp_prime.pos 7) (pow_pos hP₂_pr.pos 12)
      calc
        1 * (P₁ * P₂ * P₃) ^ 7 = (P.p ^ 7 * P₂ ^ 7 * P₃ ^ 2) * P₃ ^ 5 := by rw [← hp1]; ring
        _ < (P.p ^ 7 * P₂ ^ 7 * P₃ ^ 2) * P₂ ^ 5 := Nat.mul_lt_mul_of_pos_left hP₃5_lt hpos1
        _ = (P.p ^ 7 * P₂ ^ 12) * P₃ ^ 2 := by ring
        _ < (P.p ^ 7 * P₂ ^ 12) * (P.p * k) := Nat.mul_lt_mul_of_pos_left hP₃2_lt hpos2
        _ = 1 * (k * P.p ^ 8 * P₂ ^ 12) := by ring
        _ ≤ k ^ 3 * (k * P.p ^ 8 * P₂ ^ 12) := Nat.mul_le_mul_right _ hk3_ge1
        _ = k ^ 4 * P.p ^ 8 * P₂ ^ 12 := by ring
        _ < 16 * n ^ 4 := h4
    exact pow_lift_two_bound_mul hperf.2 (by decide) hpow7 (by norm_num) (by decide)

/-- **Subcase 6d-ii** (`P₂ ^ 2 ∣ h`, `e₂ = 1`, `¬ (P₃ ∣ P₂ ^ 2 + P₂ + 1)`). -/
private theorem case6d_not_dvd_ttp {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1)
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))
    (hP₂_sq_dvd_h : P₂ ^ 2 ∣ (P.p + 1) / 2)
    (hP₃_ndvd : ¬ (P₃ ∣ P₂ ^ 2 + P₂ + 1)) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hm_pos : 0 < P.m := m_pos_ttp P
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  obtain ⟨_, _, _, _, hm_eq, hm'_pos, _, _, hk1, _, _, _, _, hd_eq, hm2_hd, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hP₃_m hp_dvd_P₃
  set e₃ : ℕ := P.m.factorization P₃
  set m' : ℕ := P.m / P₃ ^ e₃
  set k : ℕ := σ 1 (P₃ ^ (2 * e₃)) / P.p
  set h : ℕ := (P.p + 1) / 2
  have hcop23 : Nat.Coprime P₂ P₃ := (Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne'
  have hP₂_dvd_m' : P₂ ∣ m' :=
    (hcop23.pow_right e₃).dvd_of_dvd_mul_left (hm_eq ▸ Nat.dvd_of_mem_primeFactors hP₂_m)
  set M : ℕ := m' / P₂
  have hm'_eq : m' = P₂ * M := (Nat.mul_div_cancel' hP₂_dvd_m').symm
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hm'_pos hP₂_dvd_m') hP₂_pr.pos
  have hP₂_ndvd_M : ¬ (P₂ ∣ M) := by
    intro hdiv
    have hP₂2_m : P₂ ^ 2 ∣ P.m := by
      rw [hm_eq, hm'_eq]
      refine ⟨P₃ ^ e₃ * (M / P₂), ?_⟩
      have hM_div : P₂ * (M / P₂) = M := Nat.mul_div_cancel' hdiv
      calc
        P₃ ^ e₃ * (P₂ * M) = P₃ ^ e₃ * (P₂ * (P₂ * (M / P₂))) := by rw [hM_div]
        _ = P₂ ^ 2 * (P₃ ^ e₃ * (M / P₂)) := by ring
    have h2le : 2 ≤ P.m.factorization P₂ :=
      (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hP₂2_m
    omega
  have hcop_P₂M : Nat.Coprime P₂ M := hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_M
  have hσm'_eq : σ 1 (m' ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := by
    have hm'2 : m' ^ 2 = P₂ ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
    rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_P₂M.pow 2 2),
      sigma_prime_pow_two_eq_ttp hP₂_pr]
  set w₀ : ℕ := h / P₂ ^ 2
  have hh_eq : h = w₀ * P₂ ^ 2 := (Nat.div_mul_cancel hP₂_sq_dvd_h).symm
  have hbal : P₃ ^ (2 * e₃) * M ^ 2 = w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := by
    have hmul : P₂ ^ 2 * (P₃ ^ (2 * e₃) * M ^ 2) =
        P₂ ^ 2 * (w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := by
      calc
        P₂ ^ 2 * (P₃ ^ (2 * e₃) * M ^ 2) = P.m ^ 2 := by rw [hm_eq, hm'_eq]; ring
        _ = h * P.index := hm2_hd
        _ = (w₀ * P₂ ^ 2) * (k * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2))) := by
            rw [hh_eq, hd_eq, hσm'_eq]
        _ = P₂ ^ 2 * (w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := by ring
    exact Nat.mul_left_cancel (pow_pos hP₂_pr.pos 2) hmul
  have hcop_sum : Nat.Coprime (P₂ ^ 2 + P₂ + 1) (P₃ ^ (2 * e₃)) :=
    (hP₃_pr.coprime_iff_not_dvd.mpr hP₃_ndvd).symm.pow_right (2 * e₃)
  have hsum_dvd_M2 : P₂ ^ 2 + P₂ + 1 ∣ M ^ 2 :=
    hcop_sum.dvd_of_dvd_mul_left ⟨w₀ * k * σ 1 (M ^ 2), by rw [hbal]; ring⟩
  have hM2_gt : P₂ ^ 2 < M ^ 2 := by
    have hle := Nat.le_of_dvd (pow_pos hM_pos 2) hsum_dvd_M2
    omega
  have hM2_le_σ : M ^ 2 ≤ σ 1 (M ^ 2) := by
    rw [sigma_one_apply]
    have hmem : M ^ 2 ∈ (M ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hM_pos 2).ne'⟩
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hmem
  have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
    have hP₃2_lt : P₃ ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
    rw [hd_eq, hσm'_eq]
    calc
      P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hP₃2_lt (pow_pos hP₂_pr.pos 2)
      _ < (P₂ ^ 2 + P₂ + 1) * M ^ 2 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hM2_gt
      _ ≤ (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := Nat.mul_le_mul_left _ hM2_le_σ
      _ = 1 * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := (one_mul _).symm
      _ ≤ k * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := Nat.mul_le_mul_right _ hk1
  have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
    rw [two_mul_n_eq_index_ttp P hα1, ← hp1]
    calc
      (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
      _ < (P.p * (P.p + 1)) * P.index :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
  exact lift_sq_two_mul_ttp hperf.2 hsq_lt

/-- **Case 6**: `P.α = 1`, `P.p = P₁`, `¬ (P.p ∣ σ(P₂ ^ (2 * e₂)))`, and `P.p ∣ σ(P₃ ^ (2 * e₃))`. -/
private theorem case6_p_eq_P1_gen_P3_ttp {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₂_odd : Odd P₂) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hndvd₂ : ¬ (P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))))
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃))) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  obtain ⟨hP₂_m, hP₂_e1, _, _⟩ := mem_m_of_ne_p_ttp P hP₂_mem (by omega)
  obtain ⟨hP₃_m, _, _, _⟩ := mem_m_of_ne_p_ttp P hP₃_mem (by omega)
  have hσ2_dvd_ind : σ 1 (P₂ ^ (2 * P.m.factorization P₂)) ∣ P.index :=
    sigma_comp_dvd_index_ttp P hα1 hP₂_m hndvd₂
  by_cases he2_2 : 2 ≤ P.m.factorization P₂
  · -- Subcase 6a: 2 ≤ e₂
    have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
      have hP₃2_lt : P₃ ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
      have hP₂4_lt : P₂ ^ 4 < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by omega))
          (prime_pow_lt_sigma_ttp hP₂_pr (by omega))
      calc
        P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hP₃2_lt (pow_pos hP₂_pr.pos 2)
        _ = P₂ ^ 4 := by ring
        _ < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) := hP₂4_lt
        _ ≤ P.index := Nat.le_of_dvd (index_pos_ttp P) hσ2_dvd_ind
    have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
      rw [two_mul_n_eq_index_ttp P hα1, ← hp1]
      calc
        (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
        _ < (P.p * (P.p + 1)) * P.index :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
    exact lift_sq_two_mul_ttp hperf.2 hsq_lt
  · have he2_1 : P.m.factorization P₂ = 1 := by omega
    have hσ2_sum : P₂ ^ 2 + P₂ + 1 ∣ P.index := by
      rwa [he2_1, mul_one, sigma_prime_pow_two_eq_ttp hP₂_pr] at hσ2_dvd_ind
    set h : ℕ := (P.p + 1) / 2
    obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_ttp P hα1
    have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
    have hfact_sum : h.factorization P₂ + P.index.factorization P₂ = 2 := by
      have hm2_fact : (P.m ^ 2).factorization P₂ = 2 := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he2_1, mul_one]
      rw [← hm2_fact, hm2_hd, Nat.factorization_mul hh_pos.ne' (index_pos_ttp P).ne', add_apply]
    set a₂ : ℕ := h.factorization P₂
    have ha₂_cases : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    rcases ha₂_cases with ha0 | ha1 | ha2
    · -- Subcase 6b: a₂ = 0 ⇒ P₂ ^ 2 ∣ P.index
      have hP₂2_dvd_ind : P₂ ^ 2 ∣ P.index :=
        (hP₂_pr.pow_dvd_iff_le_factorization (index_pos_ttp P).ne').mpr (by omega)
      have hcop2 : Nat.Coprime (P₂ ^ 2) (P₂ ^ 2 + P₂ + 1) :=
        (prime_coprime_sq_add_self_add_one_ttp hP₂_pr).pow_left 2
      have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
        have hP₃2_lt : P₃ ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
        have hle := Nat.le_of_dvd (index_pos_ttp P)
          (hcop2.mul_dvd_of_dvd_of_dvd hP₂2_dvd_ind hσ2_sum)
        calc
          P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hP₃2_lt (pow_pos hP₂_pr.pos 2)
          _ < P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₂_pr.pos 2)
          _ ≤ P.index := hle
      have hsq_lt : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
        rw [two_mul_n_eq_index_ttp P hα1, ← hp1]
        calc
          (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
          _ < (P.p * (P.p + 1)) * P.index :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
      exact lift_sq_two_mul_ttp hperf.2 hsq_lt
    · -- Subcase 6c: a₂ = 1 ⇒ P₂ ∣ P.index
      have hP₂_dvd_ind : P₂ ∣ P.index :=
        (hP₂_pr.dvd_iff_one_le_factorization (index_pos_ttp P).ne').mpr (by omega)
      exact case6c_a2_eq_one_ttp hodd hperf P hα1 hP₁_mem hP₂_mem hP₃_mem hP₂_odd hP₃_odd
        hP₃_lt_P₂ hP₂_lt_P₁ hp1 hP₂_m hP₃_m he2_1 hp_dvd_P₃ hP₂_dvd_ind hσ2_sum
    · -- Subcase 6d: a₂ = 2 ⇒ P₂ ^ 2 ∣ h
      have hP₂_sq_dvd_h : P₂ ^ 2 ∣ h :=
        (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
      by_cases hP₃_dvd : P₃ ∣ P₂ ^ 2 + P₂ + 1
      · -- Subcase 6d-i: direct call to subcase_4b_bounds!
        have h4b := (subcase_4b_bounds hodd hperf P hα1 hP₃_m hP₂_m hP₃_lt_P₂
          hp_dvd_P₃ he2_1 hP₂_sq_dvd_h hP₃_dvd).2.2.2.2
        rwa [hp1] at h4b
      · -- Subcase 6d-ii: ¬ (P₃ ∣ P₂ ^ 2 + P₂ + 1)
        exact case6d_not_dvd_ttp hodd hperf P hα1 hP₂_mem hP₃_mem hP₃_lt_P₂ hp1
          hP₂_m hP₃_m he2_1 hp_dvd_P₃ hP₂_sq_dvd_h hP₃_dvd

/-! ### Block 3 — Case 7 (`P.α = 1`, `P.p = P₁`, `P.p ∣ σ(P₂ ^ (2 * e₂))`) -/

/-- **Subcase 7b-i** (`e₂ = 1`, `2 ≤ e₃`). -/
private theorem case7b_e3_ge_two_ttp {n P₁ P₂ P₃ k : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_pr : P₂.Prime) (hP₃_pr : P₃.Prime) (hP₂_ge3 : 3 ≤ P₂) (hp1 : P.p = P₁)
    (hm_eq : P.m = P₂ * (P.m / P₂)) (hm'_pos : 0 < P.m / P₂)
    (hpk : P.p * k = P₂ ^ 2 + P₂ + 1) (hk1 : 1 ≤ k)
    (h4_bound : k ^ 4 * P.p ^ 8 * P₂ ^ 9 < 32 * n ^ 4)
    (he3_2 : 2 ≤ (P.m / P₂).factorization P₃) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  set m' : ℕ := P.m / P₂
  have hP₃2_dvd_m' : P₃ ^ 2 ∣ m' :=
    (hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mpr he3_2
  have hP₃4_dvd_m'2 : P₃ ^ 4 ∣ m' ^ 2 := by
    have h := pow_dvd_pow_of_dvd hP₃2_dvd_m' 2
    rwa [← pow_mul] at h
  have hn_ge : P.p * P₂ ^ 2 * P₃ ^ 4 ≤ n := by
    have hdvd : P.p * P₂ ^ 2 * P₃ ^ 4 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      change P.p * P₂ ^ 2 * P₃ ^ 4 ∣ P.p ^ P.α * P.m ^ 2
      rw [hα1, pow_one, hm_eq, mul_pow, mul_assoc]
      exact mul_dvd_mul_left P.p (mul_dvd_mul_left (P₂ ^ 2) hP₃4_dvd_m'2)
    exact Nat.le_of_dvd hperf.2 hdvd
  have hpow4 : k ^ 16 * P.p ^ 32 * P₂ ^ 36 < 2 ^ 20 * n ^ 16 := by
    have h := Nat.pow_lt_pow_left h4_bound (by decide : 4 ≠ 0)
    have hlhs : (k ^ 4 * P.p ^ 8 * P₂ ^ 9) ^ 4 = k ^ 16 * P.p ^ 32 * P₂ ^ 36 := by ring
    have hrhs : (32 * n ^ 4) ^ 4 = 2 ^ 20 * n ^ 16 := by ring
    rwa [hlhs, hrhs] at h
  have hpow13 : P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 ≤ n ^ 13 := by
    have h := Nat.pow_le_pow_left hn_ge 13
    have hlhs : (P.p * P₂ ^ 2 * P₃ ^ 4) ^ 13 = P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 := by ring
    rwa [hlhs] at h
  have hprod_lt : k ^ 16 * P.p ^ 45 * P₂ ^ 62 * P₃ ^ 52 < 2 ^ 20 * n ^ 29 := by
    have hpos13 : 0 < P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 13) (pow_pos hP₂_pr.pos 26))
        (pow_pos hP₃_pr.pos 52)
    calc
      k ^ 16 * P.p ^ 45 * P₂ ^ 62 * P₃ ^ 52
        = (k ^ 16 * P.p ^ 32 * P₂ ^ 36) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52) := by ring
      _ < (2 ^ 20 * n ^ 16) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52) :=
          Nat.mul_lt_mul_of_pos_right hpow4 hpos13
      _ ≤ (2 ^ 20 * n ^ 16) * n ^ 13 := Nat.mul_le_mul_left _ hpow13
      _ = 2 ^ 20 * n ^ 29 := by ring
  have h9p_le : 9 * P.p ≤ 13 * P₂ ^ 2 := by
    have hp_le : P.p ≤ P₂ ^ 2 + P₂ + 1 := by
      rw [← hpk]
      simpa only [mul_one] using Nat.mul_le_mul_left P.p hk1
    have h9q : 9 * (P₂ ^ 2 + P₂ + 1) ≤ 13 * P₂ ^ 2 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hP₂_ge3
      have hid : 9 * ((3 + x) ^ 2 + (3 + x) + 1) + (4 * x ^ 2 + 15 * x) =
          13 * (3 + x) ^ 2 := by ring
      omega
    exact le_trans (Nat.mul_le_mul_left 9 hp_le) h9q
  have h9p5 : 9 ^ 5 * P.p ^ 5 ≤ 13 ^ 5 * P₂ ^ 10 := by
    have h := Nat.pow_le_pow_left h9p_le 5
    have hlhs : (9 * P.p) ^ 5 = 9 ^ 5 * P.p ^ 5 := by ring
    have hrhs : (13 * P₂ ^ 2) ^ 5 = 13 ^ 5 * P₂ ^ 10 := by ring
    rwa [hlhs, hrhs] at h
  have hmain : 9 ^ 5 * (P₁ * P₂ * P₃) ^ 50 < 13 ^ 5 * 2 ^ 20 * n ^ 29 := by
    have hk16 : 1 ≤ k ^ 16 := one_le_pow₀ hk1
    have hP23_sq : 1 ≤ P₂ ^ 2 * P₃ ^ 2 :=
      Nat.mul_pos (pow_pos hP₂_pr.pos 2) (pow_pos hP₃_pr.pos 2)
    calc
      9 ^ 5 * (P₁ * P₂ * P₃) ^ 50
        = (9 ^ 5 * P.p ^ 5) * (P.p ^ 45 * P₂ ^ 50 * P₃ ^ 50) * 1 := by rw [← hp1]; ring
      _ ≤ (13 ^ 5 * P₂ ^ 10) * (P.p ^ 45 * P₂ ^ 50 * P₃ ^ 50) * (P₂ ^ 2 * P₃ ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h9p5) hP23_sq
      _ = 13 ^ 5 * (1 * (P.p ^ 45 * P₂ ^ 62 * P₃ ^ 52)) := by ring
      _ ≤ 13 ^ 5 * (k ^ 16 * (P.p ^ 45 * P₂ ^ 62 * P₃ ^ 52)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk16)
      _ = 13 ^ 5 * (k ^ 16 * P.p ^ 45 * P₂ ^ 62 * P₃ ^ 52) := by ring
      _ < 13 ^ 5 * (2 ^ 20 * n ^ 29) := Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
      _ = 13 ^ 5 * 2 ^ 20 * n ^ 29 := by ring
  exact pow_lift_two_bound_mul hperf.2 (by decide) hmain (by norm_num) (by decide)

/-- **Subcase 7b-ii** (`e₂ = 1`, `e₃ = 1`). -/
private theorem case7b_e3_eq_one_ttp {n P₁ P₂ P₃ k t : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n)
    (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hp1 : P.p = P₁)
    (hm'_pos : 0 < P.m / P₂) (hP₃_m' : P₃ ∈ (P.m / P₂).primeFactors)
    (he3_1 : (P.m / P₂).factorization P₃ = 1)
    (hpk : P.p * k = P₂ ^ 2 + P₂ + 1) (hk1 : 1 ≤ k)
    (hσm'_eq : σ 1 ((P.m / P₂) ^ 2) = t * P₂ ^ 2) (ht3 : 3 ≤ t)
    (h2n : 2 * n = P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) * t * (P.p + 1))
    (hP₂_lt_2t4 : P₂ < 2 * t ^ 4) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hσ3_dvd : P₃ ^ 2 + P₃ + 1 ∣ t * P₂ ^ 2 := by
    rw [← hσm'_eq]
    exact sigma_sq_dvd_sigma_sq_of_fact_one_ttp hm'_pos hP₃_m' he3_1
  have hP₃_sum_lt : P₃ ^ 2 + P₃ + 1 < P₂ ^ 2 :=
    sq_add_self_add_one_lt_sq_ttp hP₃_odd hP₂_odd hP₃_lt_P₂
  have hP₃_sq_lt : P₃ ^ 2 < t * P₂ := by
    have hle := le_mul_of_dvd_mul_prime_sq_ttp hP₂_pr (by omega) (by omega) hP₃_sum_lt hσ3_dvd
    omega
  have h2n_gt : k * P.p ^ 2 * P₂ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpk]
    have hpos : 0 < P₂ ^ 2 * (P.p * k) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega)
    calc
      k * P.p ^ 2 * P₂ ^ 2 * t = (P₂ ^ 2 * (P.p * k) * t) * P.p := by ring
      _ < (P₂ ^ 2 * (P.p * k) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
  have hpow29 : k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 29 < 2 ^ 29 * n ^ 29 := by
    have h := Nat.pow_lt_pow_left h2n_gt (by decide : 29 ≠ 0)
    have hlhs : (k * P.p ^ 2 * P₂ ^ 2 * t) ^ 29 = k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 29 := by ring
    have hrhs : (2 * n) ^ 29 = 2 ^ 29 * n ^ 29 := by ring
    rwa [hlhs, hrhs] at h
  have hP₃50 : P₃ ^ 50 < t ^ 25 * P₂ ^ 25 := by
    have h := Nat.pow_lt_pow_left hP₃_sq_lt (by decide : 25 ≠ 0)
    have hlhs : (P₃ ^ 2) ^ 25 = P₃ ^ 50 := by ring
    have hrhs : (t * P₂) ^ 25 = t ^ 25 * P₂ ^ 25 := by ring
    rwa [hlhs, hrhs] at h
  have hP₂16 : P₂ ^ 16 < k ^ 8 * P.p ^ 8 := by
    have hP₂2_lt : P₂ ^ 2 < k * P.p := by rw [mul_comm, hpk]; omega
    have h := Nat.pow_lt_pow_left hP₂2_lt (by decide : 8 ≠ 0)
    have hlhs : (P₂ ^ 2) ^ 8 = P₂ ^ 16 := by ring
    have hrhs : (k * P.p) ^ 8 = k ^ 8 * P.p ^ 8 := by ring
    rwa [hlhs, hrhs] at h
  have hk21 : 1 ≤ k ^ 21 := one_le_pow₀ hk1
  have hpos1 : 0 < k ^ 21 * P.p ^ 50 * P₂ ^ 34 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hk1 21) (pow_pos P.hp_prime.pos 50)) (pow_pos hP₂_pr.pos 34)
  have hpos2 : 0 < k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 25 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hk1 29) (pow_pos P.hp_prime.pos 58))
      (pow_pos hP₂_pr.pos 58)) (pow_pos (by omega) 25)
  have h30_lt_50 : 2 ^ 30 < 2 ^ 50 := by norm_num
  calc
    (P₁ * P₂ * P₃) ^ 50 = 1 * (P.p ^ 50 * P₂ ^ 34 * (P₂ ^ 16 * P₃ ^ 50)) := by rw [← hp1]; ring
    _ ≤ k ^ 21 * (P.p ^ 50 * P₂ ^ 34 * (P₂ ^ 16 * P₃ ^ 50)) := Nat.mul_le_mul_right _ hk21
    _ = (k ^ 21 * P.p ^ 50 * P₂ ^ 34) * (P₂ ^ 16 * P₃ ^ 50) := by ring
    _ < (k ^ 21 * P.p ^ 50 * P₂ ^ 34) * ((k ^ 8 * P.p ^ 8) * (t ^ 25 * P₂ ^ 25)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hP₂16 hP₃50) hpos1
    _ = (k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 25) * P₂ := by ring
    _ < (k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 25) * (2 * t ^ 4) :=
        Nat.mul_lt_mul_of_pos_left hP₂_lt_2t4 hpos2
    _ = 2 * (k ^ 29 * P.p ^ 58 * P₂ ^ 58 * t ^ 29) := by ring
    _ < 2 * (2 ^ 29 * n ^ 29) := Nat.mul_lt_mul_of_pos_left hpow29 (by decide)
    _ = 2 ^ 30 * n ^ 29 := by ring
    _ < 2 ^ 50 * n ^ 29 := Nat.mul_lt_mul_of_pos_right h30_lt_50 (pow_pos hperf.2 29)

/-- **Case 7**: `P.α = 1`, `P.p = P₁`, and `P.p ∣ σ(P₂ ^ (2 * e₂))`. -/
private theorem case7_p_eq_P1_gen_P2_ttp {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors)
    (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₂_odd : Odd P₂) (hP₃_odd : Odd P₃) (hP₂_ge3 : 3 ≤ P₂)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hp_dvd_P₂ : P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))) :
    (P₁ * P₂ * P₃) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hm_pos : 0 < P.m := m_pos_ttp P
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  obtain ⟨hP₂_m, hP₂_e1, hP₂_pow_dvd, _⟩ := mem_m_of_ne_p_ttp P hP₂_mem (by omega)
  obtain ⟨hP₃_m, _, _, hP₃_sq_dvd⟩ := mem_m_of_ne_p_ttp P hP₃_mem (by omega)
  by_cases he2_2 : 2 ≤ P.m.factorization P₂
  · -- Subcase 7a: 2 ≤ e₂
    have hp3_lt : P.p ^ 3 < 3 * n := by
      rw [hp1]
      exact prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
    have hn_ge : P.p * P₂ ^ 4 * P₃ ^ 2 ≤ n := by
      have h2_d : P₂ ^ 4 ∣ P.m ^ 2 :=
        dvd_trans (Nat.pow_dvd_pow P₂ (by omega : 4 ≤ 2 * P.m.factorization P₂)) hP₂_pow_dvd
      have hcop23 : Nat.Coprime (P₂ ^ 4) (P₃ ^ 2) :=
        ((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow 4 2
      have hdvd : P.p * P₂ ^ 4 * P₃ ^ 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        rw [hα1, pow_one, mul_assoc]
        exact mul_dvd_mul_left P.p (hcop23.mul_dvd_of_dvd_of_dvd h2_d hP₃_sq_dvd)
      exact Nat.le_of_dvd hperf.2 hdvd
    have hpow9 : 1 * (P₁ * P₂ * P₃) ^ 9 < 9 * n ^ 5 := by
      have hp6 : P.p ^ 6 < 9 * n ^ 2 := by
        have h := Nat.pow_lt_pow_left hp3_lt (by decide : 2 ≠ 0)
        have hlhs : (P.p ^ 3) ^ 2 = P.p ^ 6 := by ring
        have hrhs : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
        rwa [hlhs, hrhs] at h
      have hcube : P.p ^ 3 * P₂ ^ 12 * P₃ ^ 6 ≤ n ^ 3 := by
        have h := Nat.pow_le_pow_left hn_ge 3
        have hlhs : (P.p * P₂ ^ 4 * P₃ ^ 2) ^ 3 = P.p ^ 3 * P₂ ^ 12 * P₃ ^ 6 := by ring
        rwa [hlhs] at h
      have hP₃3_lt : P₃ ^ 3 < P₂ ^ 3 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
      have hpos1 : 0 < P.p ^ 9 * P₂ ^ 9 * P₃ ^ 6 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 9) (pow_pos hP₂_pr.pos 9))
          (pow_pos hP₃_pr.pos 6)
      have hpos2 : 0 < P.p ^ 3 * P₂ ^ 12 * P₃ ^ 6 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 3) (pow_pos hP₂_pr.pos 12))
          (pow_pos hP₃_pr.pos 6)
      calc
        1 * (P₁ * P₂ * P₃) ^ 9 = (P.p ^ 9 * P₂ ^ 9 * P₃ ^ 6) * P₃ ^ 3 := by rw [← hp1]; ring
        _ < (P.p ^ 9 * P₂ ^ 9 * P₃ ^ 6) * P₂ ^ 3 := Nat.mul_lt_mul_of_pos_left hP₃3_lt hpos1
        _ = P.p ^ 6 * (P.p ^ 3 * P₂ ^ 12 * P₃ ^ 6) := by ring
        _ < (9 * n ^ 2) * (P.p ^ 3 * P₂ ^ 12 * P₃ ^ 6) := Nat.mul_lt_mul_of_pos_right hp6 hpos2
        _ ≤ (9 * n ^ 2) * n ^ 3 := Nat.mul_le_mul_left _ hcube
        _ = 9 * n ^ 5 := by ring
    exact pow_lift_two_bound_mul hperf.2 (by decide) hpow9 (by norm_num) (by decide)
  · -- Subcase 7b: e₂ = 1
    have he2_1 : P.m.factorization P₂ = 1 := by omega
    have hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1 := by
      rwa [he2_1, mul_one, sigma_prime_pow_two_eq_ttp hP₂_pr] at hp_dvd_P₂
    have hP₂_lt_p : P₂ < P.p := by omega
    obtain ⟨hm_eq, hm'_pos, _, _, _, hpk, hk1, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
      alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum
    have hP₂_lt_2t4 : P₂ < 2 * (σ 1 ((P.m / P₂) ^ 2) / P₂ ^ 2) ^ 4 :=
      parity_elimination_q_lt_two_t_pow_four hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum hP₂_lt_p
    have h4_bound : ((P₂ ^ 2 + P₂ + 1) / P.p) ^ 4 * P.p ^ 8 * P₂ ^ 9 < 32 * n ^ 4 :=
      (alpha_one_sqfree_gen_bounds hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum hP₂_lt_p).1
    obtain ⟨hP₃_m', _⟩ :=
      mem_div_prime_of_ne_ttp hm_pos hm'_pos hP₂_pr hm_eq hP₃_m hP₃_lt_P₂.ne
    by_cases he3_2 : 2 ≤ (P.m / P₂).factorization P₃
    · exact case7b_e3_ge_two_ttp hperf P hα1 hP₂_pr hP₃_pr hP₂_ge3 hp1 hm_eq hm'_pos
        hpk hk1 h4_bound he3_2
    · have he3_1 : (P.m / P₂).factorization P₃ = 1 := by
        have h1 : 1 ≤ (P.m / P₂).factorization P₃ :=
          (hP₃_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₃_m')
        omega
      exact case7b_e3_eq_one_ttp hperf P hP₂_pr hP₂_odd hP₃_odd hP₃_lt_P₂ hp1 hm'_pos
        hP₃_m' he3_1 hpk hk1 hσm'_eq ht3 h2n hP₂_lt_2t4

/-! ### Block 4 — Exported unconditional world-record theorems -/

/-- **Unconditional World-Record Top-Three-Primes Product Bound (`29 / 50 = 0.58000`)**:
for every odd perfect number `n`, the three largest prime factors satisfy
`(P₁(n) * P₂(n) * P₃(n)) ^ 50 < 2 ^ 50 * n ^ 29`, strictly improving the
Bibby–Vyncke–Zelinsky (2021) exponent `3 / 5 = 0.60000`. -/
theorem odd_perfect_top_three_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 50 <
      2 ^ 50 * n ^ 29 := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ : ℕ := nthLargestPrimeFactor n 1
  set P₂ : ℕ := nthLargestPrimeFactor n 2
  set P₃ : ℕ := nthLargestPrimeFactor n 3
  obtain ⟨hP₁_mem, _, hP₁_odd, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, _, hP₂_odd, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨hP₃_mem, _, hP₃_odd, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₃_lt_P₂ : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases hmem : P.p = P₁ ∨ P.p = P₂ ∨ P.p = P₃
  · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · rcases hmem with hp1 | hp2 | hp3
      · by_cases hdiv2 : P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))
        · exact case7_p_eq_P1_gen_P2_ttp hodd hperf P hα1 hP₁_mem hP₂_mem hP₃_mem
            hP₂_odd hP₃_odd hP₂_ge3 hP₃_lt_P₂ hP₂_lt_P₁ hp1 hdiv2
        · by_cases hdiv3 : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃))
          · exact case6_p_eq_P1_gen_P3_ttp hodd hperf P hα1 hP₁_mem hP₂_mem hP₃_mem
              hP₂_odd hP₃_odd hP₃_lt_P₂ hP₂_lt_P₁ hp1 hdiv2 hdiv3
          · exact case5_p_eq_P1_neither_ttp hperf P hα1 hP₂_mem hP₃_mem
              hP₃_lt_P₂ hP₂_lt_P₁ hp1 hdiv2 hdiv3
      · exact case4_p_eq_P2_ttp hodd hperf P hα1 hP₁_mem hP₃_mem
          hP₁_odd hP₃_odd hP₃_lt_P₂ hP₂_lt_P₁ hp2
      · exact case3_p_eq_P3_ttp hperf P hα1 hP₁_mem hP₂_mem hP₃_lt_P₂ hP₂_lt_P₁ hp3
    · exact case2_alpha_ge_five_ttp hperf P hα5 hP₁_mem hP₂_mem hP₃_mem
        hP₃_lt_P₂ hP₂_lt_P₁ hmem
  · exact case1_not_euler_ttp hperf P hP₁_mem hP₂_mem hP₃_mem
      hP₃_lt_P₂ hP₂_lt_P₁ (fun h ↦ hmem (Or.inl h)) (fun h ↦ hmem (Or.inr (Or.inl h)))
      (fun h ↦ hmem (Or.inr (Or.inr h)))

/-- **Clean `18 / 31` Corollary (`18 / 31 ≈ 0.58065 < 3 / 5`)**:
for every odd perfect number `n`,
`(P₁(n) * P₂(n) * P₃(n)) ^ 31 < 2 ^ 31 * n ^ 18`. -/
theorem odd_perfect_top_three_primes_prod_lt_18_31 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 31 <
      2 ^ 31 * n ^ 18 :=
  pow_lift_two_bound hperf.2 (by decide)
    (odd_perfect_top_three_primes_prod_lt n hodd hperf) (by decide)

/-- **Clean `7 / 12` Corollary (`7 / 12 ≈ 0.58333 < 3 / 5`)**:
for every odd perfect number `n`,
`(P₁(n) * P₂(n) * P₃(n)) ^ 12 < 2 ^ 12 * n ^ 7`. -/
theorem odd_perfect_top_three_primes_prod_lt_7_12 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 12 <
      2 ^ 12 * n ^ 7 :=
  pow_lift_two_bound hperf.2 (by decide)
    (odd_perfect_top_three_primes_prod_lt n hodd hperf) (by decide)

end Strategy.Proofs
