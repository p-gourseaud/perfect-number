module

public import Assumptions.Proofs.AcquaahKonyagin
public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Top-Primes Engine (`α = 1`, Pure `ℕ`)

Purely natural-number (`ℕ`, completely elementary, unconditional, and fully proved)
core engine for unconditional upper bounds on the largest prime factors of an odd perfect number
with Euler exponent `α = 1`:

1. **Block 0 (`pow_lift_two_bound`, `pow_lift_two_bound_mul`)**:
   exponent-lifting helpers for bounds of the shape `c_num * a ^ r < c_den * n ^ s`.
2. **Block 1 (`alpha_one_euler_gen_of_prime`, `alpha_one_euler_gen_decomp`,
   `alpha_one_e_eq_one_decomp`)**:
   exact structural decomposition of a prime generator `q ∣ m` with `p ∣ σ(q ^ (2 * e))`,
   including the squarefree-component specialization `e = 1`.
3. **Block 2 (`subcase_4b_bounds`)**:
   both `g = 0` and `g ≥ 1` branches when `r ^ 2 ∣ (p + 1) / 2`, `v_r(m) = 1`,
   `q ∣ r ^ 2 + r + 1`, and `q < r`, yielding both sharp rational-exponent inequalities and
   unified corollaries `(p * r) ^ 25 < 2 ^ 25 * n ^ 12` and `(p * r * q) ^ 50 < 2 ^ 50 * n ^ 29`.
4. **Block 3 (`parity_elimination_q_lt_two_t_pow_four`)**:
   complete 5-subcase parity elimination proving `q < 2 * t ^ 4` whenever `v_q(m) = 1`,
   `p ∣ q ^ 2 + q + 1`, and `q < p`.
5. **Block 4 (`alpha_one_sqfree_gen_bounds`)**:
   exact bounds `k ^ 4 * p ^ 8 * q ^ 9 < 32 * n ^ 4`,
   `9 * (p * q) ^ 25 < 13 * 2 ^ 15 * n ^ 12`, `(p * q) ^ 25 < 2 ^ 25 * n ^ 12`,
   `p ^ 25 < 2 * 3 ^ 9 * n ^ 8`, and `p ^ 25 < 2 ^ 25 * n ^ 8`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Pure-`ℕ` exponent-lifting helpers and shared private utilities -/

/-- Pure-`ℕ` exponent lifting: from `a ^ r < 2 ^ r * n ^ s` and `s * E ≤ F * r` (with `1 ≤ n`,
`1 ≤ E`), deduce `a ^ E < 2 ^ E * n ^ F`. -/
theorem pow_lift_two_bound {a n r s E F : ℕ} (hn : 1 ≤ n) (hE : 1 ≤ E)
    (hbound : a ^ r < 2 ^ r * n ^ s) (hexp : s * E ≤ F * r) :
    a ^ E < 2 ^ E * n ^ F := by
  have h1 : (a ^ r) ^ E < (2 ^ r * n ^ s) ^ E := Nat.pow_lt_pow_left hbound (by omega)
  have h2 : (2 ^ r * n ^ s) ^ E ≤ (2 ^ E * n ^ F) ^ r := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r E]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hexp)
  have h3 : (a ^ E) ^ r < (2 ^ E * n ^ F) ^ r := by
    rw [← pow_mul, mul_comm E r, pow_mul]
    exact lt_of_lt_of_le h1 h2
  by_contra hle
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) r) h3

/-- Constant-absorbed version of `pow_lift_two_bound`: if `c_num * a ^ r < c_den * n ^ s` with
`c_den ≤ 2 ^ r * c_num` and `s * E ≤ F * r`, then `a ^ E < 2 ^ E * n ^ F`. -/
theorem pow_lift_two_bound_mul {a n c_num c_den r s E F : ℕ} (hn : 1 ≤ n) (hE : 1 ≤ E)
    (hbound : c_num * a ^ r < c_den * n ^ s) (hconst : c_den ≤ 2 ^ r * c_num)
    (hexp : s * E ≤ F * r) :
    a ^ E < 2 ^ E * n ^ F := by
  have hmul : c_num * a ^ r < c_num * (2 ^ r * n ^ s) := by
    calc
      c_num * a ^ r < c_den * n ^ s := hbound
      _ ≤ (2 ^ r * c_num) * n ^ s := Nat.mul_le_mul_right _ hconst
      _ = c_num * (2 ^ r * n ^ s) := by ring
  exact pow_lift_two_bound hn hE (Nat.lt_of_mul_lt_mul_left hmul) hexp

private theorem m_pos_tpe {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_tpe {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_tpe {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_tpe {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_tpe hodd hd_dvd_n

private theorem sigma_m_sq_eq_pow_mul_index_tpe {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_tpe {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_tpe P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem prime_pow_lt_sigma_tpe {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_two_eq_tpe {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem two_mul_sigma_lt_three_mul_tpe {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := sigma_one_prime_pow_geom_eq hq k
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [pow_succ'] at hgeom
    omega
  have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : q * (2 * σ 1 (q ^ k)) < q * (3 * q ^ k) := by
    calc
      q * (2 * σ 1 (q ^ k)) = (2 * q) * σ 1 (q ^ k) := by ring
      _ ≤ 3 * (q - 1) * σ 1 (q ^ k) := Nat.mul_le_mul_right _ hq_le
      _ = 3 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 3 * (q * q ^ k) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = q * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_lt_two_mul_tpe {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h := two_mul_sigma_lt_three_mul_tpe hq hq3 k
  omega

private theorem p_plus_one_mul_d_eq_two_m_sq_tpe {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    P.index * (P.p + 1) = 2 * P.m ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  rw [h]
  ring

private theorem sigma_mul_eq_two_mul_tpe {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_lt_two_m_sq_tpe {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_tpe P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_pow_mul_index_tpe P]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (index_pos_tpe P)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      P.p ^ P.α * σ 1 (P.m ^ 2) < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = 2 * n := sigma_mul_eq_two_mul_tpe P
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          dsimp only [OddPerfectParams.m]
          ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem prime_dvd_finset_prod_tpe {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-! ### Block 1 — General `α = 1` Euler generator decompositions -/

/-- **[Block 1 — Theorem 1a]** Given any prime factor `q ∈ P.m.primeFactors` satisfying
`P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))` in the regime `P.α = 1`, exposes the complete
exact arithmetic decomposition of `P.m`, `σ 1 (q ^ (2 * e))`, `P.index`, `P.m ^ 2`, and `2 * n`. -/
theorem alpha_one_euler_gen_of_prime {n q : ℕ} (hodd : Odd n) (_hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let m' := P.m / q ^ e
    let k := σ 1 (q ^ (2 * e)) / P.p
    let h := (P.p + 1) / 2
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ 1 ≤ e ∧
    P.m = q ^ e * m' ∧ 0 < m' ∧ Nat.Coprime q m' ∧
    σ 1 (q ^ (2 * e)) = k * P.p ∧ 1 ≤ k ∧ Odd k ∧ Nat.Coprime q k ∧
    2 * h = P.p + 1 ∧ h ∣ P.m ^ 2 ∧
    P.index = k * σ 1 (m' ^ 2) ∧ P.m ^ 2 = h * P.index ∧
    2 * n = P.p * (P.p + 1) * k * σ 1 (m' ^ 2) := by
  intro e m' k h
  have hm_pos : 0 < P.m := m_pos_tpe P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_m : q ∣ P.m := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_m (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_tpe hodd hq_dvd_n
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp hq_dvd_m
  have hqe_dvd_m : q ^ e ∣ P.m := Nat.ordProj_dvd P.m q
  have hm_eq : P.m = q ^ e * m' := (Nat.mul_div_cancel' hqe_dvd_m).symm
  have hm'_pos : 0 < m' :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hqe_dvd_m) (pow_pos hq_prime.pos e)
  have hq_ndvd_m' : ¬ (q ∣ m') := by
    intro hdiv
    have hqe1 : q ^ (e + 1) ∣ P.m := by
      rw [hm_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ e) hdiv
    have hle : e + 1 ≤ P.m.factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hqe1
    omega
  have hcop_qm' : Nat.Coprime q m' := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m'
  have hσq_eq : σ 1 (q ^ (2 * e)) = k * P.p := (Nat.div_mul_cancel hp_dvd).symm
  have hm2_eq : P.m ^ 2 = q ^ (2 * e) * m' ^ 2 := by rw [hm_eq]; ring
  have hσm2_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * e)) * σ 1 (m' ^ 2) := by
    rw [hm2_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_qm'.pow_left (2 * e)).pow_right 2)
  have hd_eq : P.index = k * σ 1 (m' ^ 2) := by
    have h1 : P.p * P.index = P.p * (k * σ 1 (m' ^ 2)) := by
      calc
        P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
        _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_tpe P).symm
        _ = σ 1 (q ^ (2 * e)) * σ 1 (m' ^ 2) := hσm2_split
        _ = (k * P.p) * σ 1 (m' ^ 2) := by rw [hσq_eq]
        _ = P.p * (k * σ 1 (m' ^ 2)) := by ring
    exact Nat.mul_left_cancel P.hp_prime.pos h1
  have hk_odd : Odd k := odd_of_dvd_odd_tpe (index_odd_tpe hodd P) ⟨σ 1 (m' ^ 2), hd_eq⟩
  have hk1 : 1 ≤ k := by
    rcases hk_odd with ⟨u, hu⟩
    omega
  have hcop_qk : Nat.Coprime q k :=
    (prime_coprime_sigma_one_prime_pow hq_prime (2 * e)).coprime_dvd_right
      ⟨P.p, hσq_eq⟩
  have h2h : 2 * h = P.p + 1 := by
    have := P.hp4
    omega
  have hm2_hd : P.m ^ 2 = h * P.index := by
    have h1 : 2 * P.m ^ 2 = 2 * (h * P.index) := by
      calc
        2 * P.m ^ 2 = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_tpe P hα1).symm
        _ = P.index * (2 * h) := by rw [← h2h]
        _ = 2 * (h * P.index) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) h1
  have hh_dvd : h ∣ P.m ^ 2 := ⟨P.index, hm2_hd⟩
  have h2n : 2 * n = P.p * (P.p + 1) * k * σ 1 (m' ^ 2) := by
    calc
      2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
      _ = P.p * (2 * P.m ^ 2) := by rw [hα1, pow_one]; ring
      _ = P.p * (P.index * (P.p + 1)) := by rw [← p_plus_one_mul_d_eq_two_m_sq_tpe P hα1]
      _ = P.p * ((k * σ 1 (m' ^ 2)) * (P.p + 1)) := by rw [hd_eq]
      _ = P.p * (P.p + 1) * k * σ 1 (m' ^ 2) := by ring
  exact ⟨hq_prime, hq_odd, hq3, he1, hm_eq, hm'_pos, hcop_qm',
    hσq_eq, hk1, hk_odd, hcop_qk, h2h, hh_dvd, hd_eq, hm2_hd, h2n⟩

/-- **[Block 1 — Theorem 1b]** Existential Euler generator decomposition for every odd perfect
number with `P.α = 1`: extracts a prime `q ∈ P.m.primeFactors` with `P.p ∣ σ 1 (q ^ (2 * e))`
and returns the full arithmetic decomposition. -/
theorem alpha_one_euler_gen_decomp {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    ∃ q e m' k h : ℕ,
      q ∈ P.m.primeFactors ∧ q.Prime ∧ Odd q ∧ 3 ≤ q ∧
      1 ≤ e ∧ e = P.m.factorization q ∧
      P.m = q ^ e * m' ∧ 0 < m' ∧ Nat.Coprime q m' ∧
      σ 1 (q ^ (2 * e)) = k * P.p ∧ 1 ≤ k ∧ Odd k ∧ Nat.Coprime q k ∧
      2 * h = P.p + 1 ∧ h ∣ P.m ^ 2 ∧
      P.index = k * σ 1 (m' ^ 2) ∧ P.m ^ 2 = h * P.index ∧
      2 * n = P.p * (P.p + 1) * k * σ 1 (m' ^ 2) := by
  have hp_dvd_prod : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← sigma_m_sq_eq_prod_components_tpe P, sigma_m_sq_eq_pow_mul_index_tpe P, hα1, pow_one]
    exact dvd_mul_right P.p P.index
  obtain ⟨q, hq_mem, hp_dvd⟩ :=
    prime_dvd_finset_prod_tpe P.m.primeFactors _ P.hp_prime hp_dvd_prod
  obtain ⟨hq_pr, hq_od, hq3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, hk_od, hcop_qk,
    h2h, hh_dvd, hd_eq, hm2_hd, h2n⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd
  exact ⟨q, P.m.factorization q, P.m / q ^ P.m.factorization q,
    σ 1 (q ^ (2 * P.m.factorization q)) / P.p, (P.p + 1) / 2,
    hq_mem, hq_pr, hq_od, hq3, he1, rfl, hm_eq, hm'_pos, hcop_qm',
    hσq_eq, hk1, hk_od, hcop_qk, h2h, hh_dvd, hd_eq, hm2_hd, h2n⟩

/-- **[Block 1 — Theorem 2]** Complete decomposition of a squarefree-component Euler generator
(`P.α = 1`, `P.m.factorization q = 1`, `P.p ∣ q ^ 2 + q + 1`). -/
theorem alpha_one_e_eq_one_decomp {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) :
    let m' := P.m / q
    let k := (q ^ 2 + q + 1) / P.p
    let t := σ 1 (m' ^ 2) / q ^ 2
    P.m = q * m' ∧ 0 < m' ∧ Nat.Coprime q m' ∧ q ∉ m'.primeFactors ∧ 3 ≤ omega m' ∧
    P.p * k = q ^ 2 + q + 1 ∧ 1 ≤ k ∧ Odd k ∧ Nat.Coprime q k ∧ ¬ (q ∣ P.p + 1) ∧
    σ 1 (m' ^ 2) = t * q ^ 2 ∧ 3 ≤ t ∧ Odd t ∧
    σ 1 (m' ^ 2) < 2 * m' ^ 2 ∧
    2 * m' ^ 2 = k * t * (P.p + 1) ∧
    2 * n = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by
  intro m' k t
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hσq2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := sigma_prime_pow_two_eq_tpe hq_prime
  have hp_dvd_σ : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [he1, mul_one, hσq2]
    exact hp_dvd
  obtain ⟨_, hq_odd, hq3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hk1_raw, hk_odd_raw,
    hcop_qk_raw, _, _, hd_eq_raw, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd_σ
  have hm_eq : P.m = q * m' := by
    simpa only [he1, pow_one] using hm_eq_raw
  have hm'_pos : 0 < m' := by
    simpa only [he1, pow_one] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q m' := by
    simpa only [he1, pow_one] using hcop_qm'_raw
  have hpk : P.p * k = q ^ 2 + q + 1 := Nat.mul_div_cancel' hp_dvd
  have hk_eq : σ 1 (q ^ (2 * P.m.factorization q)) / P.p = k := by
    rw [he1, mul_one, hσq2]
  have hk1 : 1 ≤ k := by rwa [hk_eq] at hk1_raw
  have hk_odd : Odd k := by rwa [hk_eq] at hk_odd_raw
  have hcop_qk : Nat.Coprime q k := by rwa [hk_eq] at hcop_qk_raw
  have hd_eq : P.index = k * σ 1 (m' ^ 2) := by
    simpa only [he1, pow_one, mul_one, hσq2] using hd_eq_raw
  have hq_not_m' : q ∉ m'.primeFactors := fun hmem ↦
    (hq_prime.coprime_iff_not_dvd.mp hcop_qm') (Nat.dvd_of_mem_primeFactors hmem)
  have hω_m' : 3 ≤ omega m' := by
    have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hmpf : P.m.primeFactors = insert q m'.primeFactors := by
      conv_lhs => rw [hm_eq]
      rw [Nat.primeFactors_mul hq_prime.ne_zero hm'_pos.ne', hq_prime.primeFactors,
        Finset.singleton_union]
    have hωm : omega P.m = omega m' + 1 := by
      unfold omega
      rw [hmpf, Finset.card_insert_of_notMem hq_not_m']
    omega
  have h2m2 : 2 * q ^ 2 * m' ^ 2 = k * (P.p + 1) * σ 1 (m' ^ 2) := by
    calc
      2 * q ^ 2 * m' ^ 2 = 2 * P.m ^ 2 := by rw [hm_eq]; ring
      _ = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_tpe P hα1).symm
      _ = (k * σ 1 (m' ^ 2)) * (P.p + 1) := by rw [hd_eq]
      _ = k * (P.p + 1) * σ 1 (m' ^ 2) := by ring
  have hq_ndvd_p1 : ¬ (q ∣ P.p + 1) := by
    intro hq_p1
    have hp_neq : P.p ≠ q := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq_mem)
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    rcases lt_trichotomy P.p q with hlt | heq | hgt
    · have hle : P.p + 1 < q := by
        have := Nat.odd_iff.mp hp_odd
        have := Nat.odd_iff.mp hq_odd
        omega
      have := Nat.le_of_dvd (Nat.succ_pos P.p) hq_p1
      omega
    · exact hp_neq heq
    · have hq_dvd_k1 : q ∣ k + 1 := by
        have hid : (P.p + 1) * k = (q ^ 2 + q) + (k + 1) := by
          calc
            (P.p + 1) * k = P.p * k + k := by ring
            _ = (q ^ 2 + q + 1) + k := by rw [hpk]
            _ = (q ^ 2 + q) + (k + 1) := by ring
        have hq_lhs : q ∣ (P.p + 1) * k := dvd_mul_of_dvd_left hq_p1 k
        have hq_q2q : q ∣ q ^ 2 + q := by rw [sq]; exact dvd_add (dvd_mul_left q q) dvd_rfl
        rw [hid] at hq_lhs
        exact (Nat.dvd_add_right hq_q2q).mp hq_lhs
      have h2_dvd_k1 : 2 ∣ k + 1 := by
        have := Nat.odd_iff.mp hk_odd
        omega
      have h2q_dvd : 2 * q ∣ k + 1 :=
        hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1
      have h2q_le : 2 * q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h2q_dvd
      have hprod_le : (q + 1) * (2 * q - 1) ≤ P.p * k :=
        Nat.mul_le_mul (by omega : q + 1 ≤ P.p) (by omega : 2 * q - 1 ≤ k)
      have hmul_eq : (q + 1) * (2 * q - 1) + (q + 1) = (q + 1) * (2 * q) := by
        have hsub : (2 * q - 1) + 1 = 2 * q := by omega
        calc
          (q + 1) * (2 * q - 1) + (q + 1) = (q + 1) * ((2 * q - 1) + 1) := by ring
          _ = (q + 1) * (2 * q) := by rw [hsub]
      have h1 : (q + 1) * (2 * q) = 2 * q ^ 2 + 2 * q := by ring
      have hq2_ge9 : 9 ≤ q ^ 2 := by
        calc
          9 = 3 ^ 2 := by decide
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      omega
  have hcop_q2_kp1 : Nat.Coprime (q ^ 2) (k * (P.p + 1)) :=
    (hcop_qk.mul_right (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_p1)).pow_left 2
  have hq2_dvd_σm' : q ^ 2 ∣ σ 1 (m' ^ 2) :=
    hcop_q2_kp1.dvd_of_dvd_mul_left ⟨2 * m' ^ 2, by rw [← h2m2]; ring⟩
  have hσm'_eq : σ 1 (m' ^ 2) = t * q ^ 2 := (Nat.div_mul_cancel hq2_dvd_σm').symm
  have ht_odd : Odd t := by
    have hd_eq' : P.index = t * (k * q ^ 2) := by rw [hd_eq, hσm'_eq]; ring
    exact odd_of_dvd_odd_tpe (index_odd_tpe hodd P) ⟨k * q ^ 2, hd_eq'⟩
  have ht_ne1 : t ≠ 1 := by
    intro ht1
    rw [ht1, one_mul] at hσm'_eq
    have hm'20 : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'_pos.ne'
    have hprod_eq : ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) = q ^ 2 := by
      rw [← hσm'_eq, sigma_one_eq_prod_primeFactors hm'20, Nat.primeFactors_pow m' (by decide)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_dvd_comp : ∀ r ∈ m'.primeFactors, q ∣ σ 1 (r ^ (2 * m'.factorization r)) := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_e : 1 ≤ m'.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have hgt1 : 1 < σ 1 (r ^ (2 * m'.factorization r)) := by
        have hlt := prime_pow_lt_sigma_tpe hr_prime (by omega : 1 ≤ 2 * m'.factorization r)
        have hge1 := Nat.one_le_pow (2 * m'.factorization r) r hr_prime.pos
        omega
      have hdvd_q2 : σ 1 (r ^ (2 * m'.factorization r)) ∣ q ^ 2 := by
        rw [← hprod_eq]
        exact Finset.dvd_prod_of_mem _ hr
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd_q2
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        rw [hjz, pow_zero] at hj_eq
        omega
      rw [hj_eq]
      simpa only [pow_one] using pow_dvd_pow q hj1
    have hqpow_dvd : (∏ _r ∈ m'.primeFactors, q) ∣ q ^ 2 := by
      rw [← hprod_eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ hq_dvd_comp
    rw [Finset.prod_const] at hqpow_dvd
    have hcard_le : m'.primeFactors.card ≤ 2 :=
      (Nat.pow_dvd_pow_iff_le_right hq_prime.one_lt).mp hqpow_dvd
    change omega m' ≤ 2 at hcard_le
    omega
  have ht3 : 3 ≤ t := by
    rcases ht_odd with ⟨u, hu⟩
    rcases u with _ | u
    · exact absurd (by omega : t = 1) ht_ne1
    · omega
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_m_sq_lt_two_m_sq_tpe P
    have hσm_split : σ 1 (P.m ^ 2) = (q ^ 2 + q + 1) * σ 1 (m' ^ 2) := by
      have hm2_eq : P.m ^ 2 = q ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
      rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_qm'.pow 2 2), hσq2]
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
      rw [hσm'_eq]
      exact Nat.mul_pos (by omega) (pow_pos hq_prime.pos 2)
    have hmul : q ^ 2 * σ 1 (m' ^ 2) < q ^ 2 * (2 * m' ^ 2) := by
      calc
        q ^ 2 * σ 1 (m' ^ 2) < (q ^ 2 + q + 1) * σ 1 (m' ^ 2) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hσm'_pos
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = q ^ 2 * (2 * m' ^ 2) := by rw [hm_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2m'2 : 2 * m' ^ 2 = k * t * (P.p + 1) := by
    have hmul : q ^ 2 * (2 * m' ^ 2) = q ^ 2 * (k * t * (P.p + 1)) := by
      calc
        q ^ 2 * (2 * m' ^ 2) = 2 * q ^ 2 * m' ^ 2 := by ring
        _ = k * (P.p + 1) * σ 1 (m' ^ 2) := h2m2
        _ = k * (P.p + 1) * (t * q ^ 2) := by rw [hσm'_eq]
        _ = q ^ 2 * (k * t * (P.p + 1)) := by ring
    exact Nat.mul_left_cancel (pow_pos hq_prime.pos 2) hmul
  have h2n : 2 * n = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by
    calc
      2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
      _ = P.p * q ^ 2 * (2 * m' ^ 2) := by rw [hα1, pow_one, hm_eq]; ring
      _ = P.p * q ^ 2 * (k * t * (P.p + 1)) := by rw [h2m'2]
      _ = q ^ 2 * (P.p * k) * t * (P.p + 1) := by ring
      _ = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by rw [hpk]
  exact ⟨hm_eq, hm'_pos, hcop_qm', hq_not_m', hω_m', hpk, hk1, hk_odd, hcop_qk, hq_ndvd_p1,
    hσm'_eq, ht3, ht_odd, hσm'_lt, h2m'2, h2n⟩

/-! ### Block 2 — Subcase 4B (`subcase_4b_bounds`) -/

/-- Pure-`ℕ` Identity 3 for Subcase 4B (valid for both `g = 0` and `g ≥ 1`):
deduces `5 * r < 13 * M ^ 2 * (q - 1)`. -/
private theorem subcase_4b_five_r_lt_tpe {p q r e k w₀ w₁ f g A M : ℕ}
    (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k) (hw₁1 : 1 ≤ w₁) (hA1 : 1 ≤ A)
    (hp1_eq : 2 * w₀ * r ^ 2 = p + 1)
    (hw₀_eq : w₀ = q ^ g * w₁)
    (hr_eq : r ^ 2 + r + 1 = q ^ f * A)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hfg_le : f + g ≤ 2 * e)
    (hprod_le : w₁ * k * A ≤ M ^ 2) :
    5 * r < 13 * M ^ 2 * (q - 1) := by
  have hq_pos : 0 < q := by omega
  have hkq1 : 2 ≤ k * (q - 1) := Nat.mul_le_mul hk1 (by omega : 2 ≤ q - 1)
  have hw₀1 : 1 ≤ w₀ := by
    rw [hw₀_eq]
    exact Nat.mul_pos (pow_pos hq_pos g) hw₁1
  let rem : ℕ := 2 * w₀ * k * (q - 1) * (r + 1) + (k * (q - 1) - 1)
  have hid3 : 2 * w₀ * k * (q - 1) * (q ^ f * A) = q ^ (2 * e + 1) + rem := by
    have hplus1 : 2 * w₀ * k * (q - 1) * (r ^ 2 + r + 1) + 1 =
        (q ^ (2 * e + 1) + rem) + 1 := by
      have hsub : (k * (q - 1) - 1) + 1 = k * (q - 1) := by omega
      calc
        2 * w₀ * k * (q - 1) * (r ^ 2 + r + 1) + 1
          = (2 * w₀ * r ^ 2) * (k * (q - 1)) + 2 * w₀ * k * (q - 1) * (r + 1) + 1 := by ring
        _ = (p + 1) * (k * (q - 1)) + 2 * w₀ * k * (q - 1) * (r + 1) + 1 := by rw [hp1_eq]
        _ = (1 + (q - 1) * (k * p)) + 2 * w₀ * k * (q - 1) * (r + 1) + k * (q - 1) := by ring
        _ = q ^ (2 * e + 1) + 2 * w₀ * k * (q - 1) * (r + 1) + ((k * (q - 1) - 1) + 1) := by
            rw [hgeom, hsub]
        _ = (q ^ (2 * e + 1) + rem) + 1 := by dsimp only [rem]; ring
    rw [hr_eq] at hplus1
    omega
  have hqfg_dvd_lhs : q ^ (f + g) ∣ 2 * w₀ * k * (q - 1) * (q ^ f * A) := by
    refine ⟨2 * w₁ * k * (q - 1) * A, ?_⟩
    rw [hw₀_eq, pow_add]
    ring
  have hqfg_dvd_pow : q ^ (f + g) ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
  have hqfg_dvd_rem : q ^ (f + g) ∣ rem :=
    (Nat.dvd_add_right hqfg_dvd_pow).mp (hid3 ▸ hqfg_dvd_lhs)
  have hrem_pos : 0 < rem := by dsimp only [rem]; omega
  have hqfg_le_rem : q ^ (f + g) ≤ rem := Nat.le_of_dvd hrem_pos hqfg_dvd_rem
  have hrem_lt : rem < w₀ * k * (q - 1) * (2 * r + 3) := by
    have hsub : (k * (q - 1) - 1) + 1 = k * (q - 1) := by omega
    have hle1 : k * (q - 1) ≤ w₀ * k * (q - 1) := by
      have h1 : k * (q - 1) ≤ w₀ * (k * (q - 1)) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (k * (q - 1)) hw₀1
      linarith
    have hrem1 : rem + 1 = 2 * w₀ * k * (q - 1) * (r + 1) + k * (q - 1) := by
      dsimp only [rem]
      omega
    have hle2 : 2 * w₀ * k * (q - 1) * (r + 1) + k * (q - 1) ≤
        2 * w₀ * k * (q - 1) * (r + 1) + w₀ * k * (q - 1) := by omega
    have hrhs : 2 * w₀ * k * (q - 1) * (r + 1) + w₀ * k * (q - 1) =
        w₀ * k * (q - 1) * (2 * r + 3) := by ring
    omega
  have hqf_lt : q ^ f < w₁ * k * (q - 1) * (2 * r + 3) := by
    have hmul : q ^ g * q ^ f < q ^ g * (w₁ * k * (q - 1) * (2 * r + 3)) := by
      calc
        q ^ g * q ^ f = q ^ (f + g) := by rw [pow_add, mul_comm]
        _ ≤ rem := hqfg_le_rem
        _ < w₀ * k * (q - 1) * (2 * r + 3) := hrem_lt
        _ = q ^ g * (w₁ * k * (q - 1) * (2 * r + 3)) := by rw [hw₀_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hr2_lt : r ^ 2 < M ^ 2 * (q - 1) * (2 * r + 3) := by
    calc
      r ^ 2 < r ^ 2 + r + 1 := by omega
      _ = q ^ f * A := hr_eq
      _ < (w₁ * k * (q - 1) * (2 * r + 3)) * A := Nat.mul_lt_mul_of_pos_right hqf_lt hA1
      _ = (w₁ * k * A) * (q - 1) * (2 * r + 3) := by ring
      _ ≤ M ^ 2 * (q - 1) * (2 * r + 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprod_le)
  have h5_mul : r * (5 * r) < r * (13 * M ^ 2 * (q - 1)) := by
    have hlin : 5 * (2 * r + 3) ≤ 13 * r := by omega
    calc
      r * (5 * r) = 5 * r ^ 2 := by ring
      _ < 5 * (M ^ 2 * (q - 1) * (2 * r + 3)) := Nat.mul_lt_mul_of_pos_left hr2_lt (by decide)
      _ = M ^ 2 * (q - 1) * (5 * (2 * r + 3)) := by ring
      _ ≤ M ^ 2 * (q - 1) * (13 * r) := Nat.mul_le_mul_left _ hlin
      _ = r * (13 * M ^ 2 * (q - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5_mul

/-- Subcase 4B, Branch `g = 0`: proves both `5 ^ 12 * (p * r) ^ 36 < 72 * 13 ^ 12 * n ^ 17`
and `5 ^ 3 * (p * r * q) ^ 9 < 4 * 13 ^ 3 * n ^ 5`. -/
private theorem subcase_4b_g_zero_tpe {n p q r e k M : ℕ}
    (hp_pos : 0 < p) (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) (he2 : 2 ≤ e) (hk1 : 1 ≤ k)
    (hn_eq : n = p * r ^ 2 * q ^ (2 * e) * M ^ 2)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hp_lt : p < 2 * M ^ 2 * r ^ 2)
    (h5r_lt : 5 * r < 13 * M ^ 2 * (q - 1)) :
    5 ^ 12 * (p * r) ^ 36 < 72 * 13 ^ 12 * n ^ 17 ∧
    5 ^ 3 * (p * r * q) ^ 9 < 4 * 13 ^ 3 * n ^ 5 := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hq1_pos : 0 < q - 1 := by omega
  set Q : ℕ := q ^ (2 * e)
  have hq4_le_Q : q ^ 4 ≤ Q := Nat.pow_le_pow_right hq_pos (by omega)
  have hqp_lt_qQ : (q - 1) * p < q * Q := by
    have hpow : q ^ (2 * e + 1) = q * Q := pow_succ' q (2 * e)
    have h1 : (q - 1) * p ≤ (q - 1) * (k * p) := by
      have : p ≤ k * p := by simpa only [one_mul] using Nat.mul_le_mul_right p hk1
      exact Nat.mul_le_mul_left (q - 1) this
    omega
  have h4q2 : 4 * q ^ 2 ≤ 9 * (q - 1) ^ 2 := by
    have h23 : 2 * q ≤ 3 * (q - 1) := by omega
    have hsq : (2 * q) ^ 2 ≤ (3 * (q - 1)) ^ 2 := Nat.pow_le_pow_left h23 2
    linarith
  -- Part 1: 5 ^ 12 * (p * r) ^ 36 < 72 * 13 ^ 12 * n ^ 17
  have hA12 : 5 ^ 12 * r ^ 12 < 13 ^ 12 * (M ^ 2) ^ 12 * (q - 1) ^ 12 := by
    have h := Nat.pow_lt_pow_left h5r_lt (by decide : 12 ≠ 0)
    rw [mul_pow, mul_pow, mul_pow] at h
    exact h
  have hB5 : p ^ 5 < 32 * (M ^ 2) ^ 5 * r ^ 10 := by
    have h := Nat.pow_lt_pow_left hp_lt (by decide : 5 ≠ 0)
    have hrhs : (2 * M ^ 2 * r ^ 2) ^ 5 = 32 * (M ^ 2) ^ 5 * r ^ 10 := by ring
    rwa [hrhs] at h
  have hAB : 5 ^ 12 * p ^ 5 * r ^ 2 < 32 * 13 ^ 12 * (M ^ 2) ^ 17 * (q - 1) ^ 12 := by
    have hmul : r ^ 10 * (5 ^ 12 * p ^ 5 * r ^ 2) <
        r ^ 10 * (32 * 13 ^ 12 * (M ^ 2) ^ 17 * (q - 1) ^ 12) := by
      calc
        r ^ 10 * (5 ^ 12 * p ^ 5 * r ^ 2) = (5 ^ 12 * r ^ 12) * p ^ 5 := by ring
        _ < (13 ^ 12 * (M ^ 2) ^ 12 * (q - 1) ^ 12) * (32 * (M ^ 2) ^ 5 * r ^ 10) :=
            Nat.mul_lt_mul_of_lt_of_lt hA12 hB5
        _ = r ^ 10 * (32 * 13 ^ 12 * (M ^ 2) ^ 17 * (q - 1) ^ 12) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hQ17 : 4 * (q - 1) ^ 12 * p ^ 14 < 9 * Q ^ 17 := by
    have h14 : (q - 1) ^ 14 * p ^ 14 < q ^ 14 * Q ^ 14 := by
      have h := Nat.pow_lt_pow_left hqp_lt_qQ (by decide : 14 ≠ 0)
      rw [mul_pow, mul_pow] at h
      exact h
    have hq12 : q ^ 12 ≤ Q ^ 3 := by
      have h := Nat.pow_le_pow_left hq4_le_Q 3
      simpa only [← pow_mul] using h
    have hmul : (q - 1) ^ 2 * (4 * (q - 1) ^ 12 * p ^ 14) < (q - 1) ^ 2 * (9 * Q ^ 17) := by
      calc
        (q - 1) ^ 2 * (4 * (q - 1) ^ 12 * p ^ 14)
          = 4 * ((q - 1) ^ 14 * p ^ 14) := by ring
        _ < 4 * (q ^ 14 * Q ^ 14) := Nat.mul_lt_mul_of_pos_left h14 (by decide)
        _ = (4 * q ^ 2) * q ^ 12 * Q ^ 14 := by ring
        _ ≤ (9 * (q - 1) ^ 2) * Q ^ 3 * Q ^ 14 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h4q2 hq12)
        _ = (q - 1) ^ 2 * (9 * Q ^ 17) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpr36 : 5 ^ 12 * (p * r) ^ 36 < 72 * 13 ^ 12 * n ^ 17 := by
    have hM_pos : 0 < M ^ 2 := by
      rcases Nat.eq_zero_or_pos (M ^ 2) with h0 | hpos
      · rw [h0, mul_zero, zero_mul] at hp_lt
        omega
      · exact hpos
    have hmul : 4 * (5 ^ 12 * (p * r) ^ 36) < 4 * (72 * 13 ^ 12 * n ^ 17) := by
      have hpos_fac : 0 < 4 * p ^ 31 * r ^ 34 :=
        Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp_pos 31)) (pow_pos hr_pos 34)
      have hpos_r2 : 0 < 32 * 13 ^ 12 * (M ^ 2) ^ 17 * p ^ 17 * r ^ 34 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hM_pos 17))
          (pow_pos hp_pos 17)) (pow_pos hr_pos 34)
      calc
        4 * (5 ^ 12 * (p * r) ^ 36)
          = (5 ^ 12 * p ^ 5 * r ^ 2) * (4 * p ^ 31 * r ^ 34) := by ring
        _ < (32 * 13 ^ 12 * (M ^ 2) ^ 17 * (q - 1) ^ 12) * (4 * p ^ 31 * r ^ 34) :=
            Nat.mul_lt_mul_of_pos_right hAB hpos_fac
        _ = (32 * 13 ^ 12 * (M ^ 2) ^ 17 * p ^ 17 * r ^ 34) * (4 * (q - 1) ^ 12 * p ^ 14) := by
            ring
        _ < (32 * 13 ^ 12 * (M ^ 2) ^ 17 * p ^ 17 * r ^ 34) * (9 * Q ^ 17) :=
            Nat.mul_lt_mul_of_pos_left hQ17 hpos_r2
        _ = 4 * (72 * 13 ^ 12 * (p * r ^ 2 * Q * M ^ 2) ^ 17) := by ring
        _ = 4 * (72 * 13 ^ 12 * n ^ 17) := by rw [hn_eq]
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 2: 5 ^ 3 * (p * r * q) ^ 9 < 4 * 13 ^ 3 * n ^ 5
  have hA3 : 5 ^ 3 * r ^ 3 < 13 ^ 3 * (M ^ 2) ^ 3 * (q - 1) ^ 3 := by
    have h := Nat.pow_lt_pow_left h5r_lt (by decide : 3 ≠ 0)
    rw [mul_pow, mul_pow, mul_pow] at h
    exact h
  have hB2 : p ^ 2 < 4 * (M ^ 2) ^ 2 * r ^ 4 := by
    have h := Nat.pow_lt_pow_left hp_lt (by decide : 2 ≠ 0)
    have hrhs : (2 * M ^ 2 * r ^ 2) ^ 2 = 4 * (M ^ 2) ^ 2 * r ^ 4 := by ring
    rwa [hrhs] at h
  have hAB3 : 5 ^ 3 * p ^ 2 < 4 * 13 ^ 3 * (M ^ 2) ^ 5 * (q - 1) ^ 3 * r := by
    have hmul : r ^ 3 * (5 ^ 3 * p ^ 2) <
        r ^ 3 * (4 * 13 ^ 3 * (M ^ 2) ^ 5 * (q - 1) ^ 3 * r) := by
      calc
        r ^ 3 * (5 ^ 3 * p ^ 2) = (5 ^ 3 * r ^ 3) * p ^ 2 := by ring
        _ < (13 ^ 3 * (M ^ 2) ^ 3 * (q - 1) ^ 3) * (4 * (M ^ 2) ^ 2 * r ^ 4) :=
            Nat.mul_lt_mul_of_lt_of_lt hA3 hB2
        _ = r ^ 3 * (4 * 13 ^ 3 * (M ^ 2) ^ 5 * (q - 1) ^ 3 * r) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hQ5 : (q - 1) ^ 3 * p ^ 2 * q ^ 9 < Q ^ 5 := by
    have h2 : (q - 1) ^ 2 * p ^ 2 < q ^ 2 * Q ^ 2 := by
      have h := Nat.pow_lt_pow_left hqp_lt_qQ (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow] at h
      exact h
    have hq12 : q ^ 12 ≤ Q ^ 3 := by
      have h := Nat.pow_le_pow_left hq4_le_Q 3
      simpa only [← pow_mul] using h
    calc
      (q - 1) ^ 3 * p ^ 2 * q ^ 9
        = ((q - 1) ^ 2 * p ^ 2) * ((q - 1) * q ^ 9) := by ring
      _ < (q ^ 2 * Q ^ 2) * (q * q ^ 9) :=
          Nat.mul_lt_mul_of_lt_of_lt h2
            (Nat.mul_lt_mul_of_pos_right (by omega : q - 1 < q) (pow_pos hq_pos 9))
      _ = q ^ 12 * Q ^ 2 := by ring
      _ ≤ Q ^ 3 * Q ^ 2 := Nat.mul_le_mul_right _ hq12
      _ = Q ^ 5 := by ring
  have hprq9 : 5 ^ 3 * (p * r * q) ^ 9 < 4 * 13 ^ 3 * n ^ 5 := by
    have hM_pos : 0 < M ^ 2 := by
      rcases Nat.eq_zero_or_pos (M ^ 2) with h0 | hpos
      · rw [h0, mul_zero, zero_mul] at hp_lt
        omega
      · exact hpos
    have hpos1 : 0 < p ^ 7 * r ^ 9 * q ^ 9 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp_pos 7) (pow_pos hr_pos 9)) (pow_pos hq_pos 9)
    have hpos2 : 0 < 4 * 13 ^ 3 * (M ^ 2) ^ 5 * p ^ 5 * r ^ 10 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hM_pos 5))
        (pow_pos hp_pos 5)) (pow_pos hr_pos 10)
    calc
      5 ^ 3 * (p * r * q) ^ 9 = (5 ^ 3 * p ^ 2) * (p ^ 7 * r ^ 9 * q ^ 9) := by ring
      _ < (4 * 13 ^ 3 * (M ^ 2) ^ 5 * (q - 1) ^ 3 * r) * (p ^ 7 * r ^ 9 * q ^ 9) :=
          Nat.mul_lt_mul_of_pos_right hAB3 hpos1
      _ = (4 * 13 ^ 3 * (M ^ 2) ^ 5 * p ^ 5 * r ^ 10) * ((q - 1) ^ 3 * p ^ 2 * q ^ 9) := by ring
      _ < (4 * 13 ^ 3 * (M ^ 2) ^ 5 * p ^ 5 * r ^ 10) * Q ^ 5 :=
          Nat.mul_lt_mul_of_pos_left hQ5 hpos2
      _ = 4 * 13 ^ 3 * (p * r ^ 2 * Q * M ^ 2) ^ 5 := by ring
      _ = 4 * 13 ^ 3 * n ^ 5 := by rw [hn_eq]
  exact ⟨hpr36, hprq9⟩

/-- Subcase 4B, Branch `g ≥ 1`: proves both
`2 ^ 6 * 5 ^ 3 * (p * r) ^ 15 < 3 ^ 7 * 13 ^ 3 * n ^ 7` and `(p * r * q) ^ 9 < 4 * n ^ 5`. -/
private theorem subcase_4b_g_pos_tpe {n p q r e k w₀ w₁ g A M : ℕ}
    (hp_pos : 0 < p) (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) (hqr : q < r)
    (hk1 : 1 ≤ k) (hw₁1 : 1 ≤ w₁) (hA1 : 1 ≤ A) (hg1 : 1 ≤ g)
    (hn_eq : n = p * r ^ 2 * q ^ (2 * e) * M ^ 2)
    (hp1_eq : 2 * w₀ * r ^ 2 = p + 1)
    (hw₀_eq : w₀ = q ^ g * w₁)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hg_le : g ≤ 2 * e)
    (hprod_le : w₁ * k * A ≤ M ^ 2)
    (h5r_lt : 5 * r < 13 * M ^ 2 * (q - 1))
    (hp3_lt : p ^ 3 < 3 * n) :
    2 ^ 6 * 5 ^ 3 * (p * r) ^ 15 < 3 ^ 7 * 13 ^ 3 * n ^ 7 ∧
    (p * r * q) ^ 9 < 4 * n ^ 5 := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hM_pos : 1 ≤ M ^ 2 := le_trans (Nat.mul_pos (Nat.mul_pos hw₁1 hk1) hA1) hprod_le
  -- From q ^ g ∣ p + 1 and 1 + (q - 1) * k * p = q ^ (2 * e + 1): q ^ g ∣ (q - 1) * k - 1
  have h2_le : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk1
  have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (p + 1) := by
    have hsub : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ (2 * e + 1) + ((q - 1) * k - 1)
        = (1 + (q - 1) * (k * p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * p) + (q - 1) * k := by rw [hsub]
      _ = (q - 1) * k * (p + 1) := by ring
  have hqg_dvd_rhs : q ^ g ∣ (q - 1) * k * (p + 1) := by
    refine ⟨2 * (q - 1) * k * w₁ * r ^ 2, ?_⟩
    rw [← hp1_eq, hw₀_eq]
    ring
  have hqg_dvd_pow : q ^ g ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
  have hqg_dvd_sub : q ^ g ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right hqg_dvd_pow).mp (hadd.symm ▸ hqg_dvd_rhs)
  have hqg_lt : q ^ g < (q - 1) * k := by
    have hle : q ^ g ≤ (q - 1) * k - 1 := Nat.le_of_dvd (by omega) hqg_dvd_sub
    omega
  have hq_sub_le_k : q - 1 ≤ k := by
    have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
      dvd_trans (by simpa only [pow_one] using Nat.pow_dvd_pow q hg1) hqg_dvd_sub
    have hqk_eq : q * k = ((q - 1) * k - 1) + (k + 1) := by
      have h1 : q * k = (q - 1) * k + k := by
        have hq_eq : (q - 1) + 1 = q := by omega
        calc
          q * k = ((q - 1) + 1) * k := by rw [hq_eq]
          _ = (q - 1) * k + k := by ring
      omega
    have hq_dvd_k1 : q ∣ k + 1 :=
      (Nat.dvd_add_right hq_dvd_sub).mp (hqk_eq ▸ dvd_mul_right q k)
    have hle : q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hq_dvd_k1
    omega
  have hw₀_lt : w₀ < k * M ^ 2 := by
    have hw₁k_le : w₁ * k ≤ M ^ 2 := by
      calc
        w₁ * k = w₁ * k * 1 := (mul_one _).symm
        _ ≤ w₁ * k * A := Nat.mul_le_mul_left _ hA1
        _ ≤ M ^ 2 := hprod_le
    calc
      w₀ = q ^ g * w₁ := hw₀_eq
      _ < ((q - 1) * k) * w₁ := Nat.mul_lt_mul_of_pos_right hqg_lt hw₁1
      _ = (q - 1) * (w₁ * k) := by ring
      _ ≤ k * M ^ 2 := Nat.mul_le_mul hq_sub_le_k hw₁k_le
  have hp_lt : p < 2 * k * M ^ 2 * r ^ 2 := by
    have h1 : p + 1 < 2 * (k * M ^ 2) * r ^ 2 := by
      rw [← hp1_eq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hw₀_lt (by decide))
        (pow_pos hr_pos 2)
    linarith
  have h5r_k : 5 * r < 13 * k * M ^ 2 := by
    calc
      5 * r < 13 * M ^ 2 * (q - 1) := h5r_lt
      _ ≤ 13 * M ^ 2 * k := Nat.mul_le_mul_left _ hq_sub_le_k
      _ = 13 * k * M ^ 2 := by ring
  -- Part 1: 2 ^ 6 * 5 ^ 3 * (p * r) ^ 15 < 3 ^ 7 * 13 ^ 3 * n ^ 7
  have h2kp_lt : 2 * k * p < 3 * q ^ (2 * e) := by
    have h1 : (q - 1) * (k * p) < q * q ^ (2 * e) := by
      rw [pow_succ'] at hgeom
      omega
    have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
    have hmul : q * (2 * k * p) < q * (3 * q ^ (2 * e)) := by
      calc
        q * (2 * k * p) = (2 * q) * (k * p) := by ring
        _ ≤ 3 * (q - 1) * (k * p) := Nat.mul_le_mul_right _ hq_le
        _ = 3 * ((q - 1) * (k * p)) := by ring
        _ < 3 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = q * (3 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h3n_gt : 2 * p ^ 2 * r ^ 2 * k * M ^ 2 < 3 * n := by
    have hpos_fac : 0 < p * r ^ 2 * M ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hp_pos (pow_pos hr_pos 2)) hM_pos
    calc
      2 * p ^ 2 * r ^ 2 * k * M ^ 2 = (2 * k * p) * (p * r ^ 2 * M ^ 2) := by ring
      _ < (3 * q ^ (2 * e)) * (p * r ^ 2 * M ^ 2) := Nat.mul_lt_mul_of_pos_right h2kp_lt hpos_fac
      _ = 3 * (p * r ^ 2 * q ^ (2 * e) * M ^ 2) := by ring
      _ = 3 * n := by rw [hn_eq]
  have hpr_step : 5 ^ 3 * p * r < 2 * 13 ^ 3 * k ^ 4 * (M ^ 2) ^ 4 := by
    have h3 : 5 ^ 3 * r ^ 3 < 13 ^ 3 * k ^ 3 * (M ^ 2) ^ 3 := by
      have h := Nat.pow_lt_pow_left h5r_k (by decide : 3 ≠ 0)
      rw [mul_pow, mul_pow, mul_pow] at h
      exact h
    have hmul : r ^ 2 * (5 ^ 3 * p * r) < r ^ 2 * (2 * 13 ^ 3 * k ^ 4 * (M ^ 2) ^ 4) := by
      calc
        r ^ 2 * (5 ^ 3 * p * r) = p * (5 ^ 3 * r ^ 3) := by ring
        _ < (2 * k * M ^ 2 * r ^ 2) * (13 ^ 3 * k ^ 3 * (M ^ 2) ^ 3) :=
            Nat.mul_lt_mul_of_lt_of_lt hp_lt h3
        _ = r ^ 2 * (2 * 13 ^ 3 * k ^ 4 * (M ^ 2) ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpr15 : 2 ^ 6 * 5 ^ 3 * (p * r) ^ 15 < 3 ^ 7 * 13 ^ 3 * n ^ 7 := by
    have h7 : 2 ^ 7 * p ^ 14 * r ^ 14 * k ^ 7 * (M ^ 2) ^ 7 < 3 ^ 7 * n ^ 7 := by
      have h := Nat.pow_lt_pow_left h3n_gt (by decide : 7 ≠ 0)
      have hlhs : (2 * p ^ 2 * r ^ 2 * k * M ^ 2) ^ 7 =
          2 ^ 7 * p ^ 14 * r ^ 14 * k ^ 7 * (M ^ 2) ^ 7 := by ring
      have hrhs : (3 * n) ^ 7 = 3 ^ 7 * n ^ 7 := by ring
      rwa [hlhs, hrhs] at h
    have hkM_le : k ^ 4 * (M ^ 2) ^ 4 ≤ k ^ 7 * (M ^ 2) ^ 7 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hk1 (by decide))
        (Nat.pow_le_pow_right hM_pos (by decide))
    have hpos_fac : 0 < 2 ^ 6 * p ^ 14 * r ^ 14 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp_pos 14)) (pow_pos hr_pos 14)
    calc
      2 ^ 6 * 5 ^ 3 * (p * r) ^ 15
        = (5 ^ 3 * p * r) * (2 ^ 6 * p ^ 14 * r ^ 14) := by ring
      _ < (2 * 13 ^ 3 * k ^ 4 * (M ^ 2) ^ 4) * (2 ^ 6 * p ^ 14 * r ^ 14) :=
          Nat.mul_lt_mul_of_pos_right hpr_step hpos_fac
      _ = 13 ^ 3 * (2 ^ 7 * p ^ 14 * r ^ 14) * (k ^ 4 * (M ^ 2) ^ 4) := by ring
      _ ≤ 13 ^ 3 * (2 ^ 7 * p ^ 14 * r ^ 14) * (k ^ 7 * (M ^ 2) ^ 7) :=
          Nat.mul_le_mul_left _ hkM_le
      _ = 13 ^ 3 * (2 ^ 7 * p ^ 14 * r ^ 14 * k ^ 7 * (M ^ 2) ^ 7) := by ring
      _ < 13 ^ 3 * (3 ^ 7 * n ^ 7) := Nat.mul_lt_mul_of_pos_left h7 (by decide)
      _ = 3 ^ 7 * 13 ^ 3 * n ^ 7 := by ring
  -- Part 2: (p * r * q) ^ 9 < 4 * n ^ 5
  have hq_le_w₀ : q ≤ w₀ := by
    have hq_le_qg : q ≤ q ^ g := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq_pos hg1
    calc
      q ≤ q ^ g := hq_le_qg
      _ = q ^ g * 1 := (mul_one _).symm
      _ ≤ q ^ g * w₁ := Nat.mul_le_mul_left _ hw₁1
      _ = w₀ := hw₀_eq.symm
  have h2qr2_le : 2 * q * r ^ 2 ≤ p + 1 := by
    rw [← hp1_eq]
    exact Nat.mul_le_mul_right (r ^ 2) (Nat.mul_le_mul_left 2 hq_le_w₀)
  have hp149 : 149 ≤ p := by
    have h150 : 150 ≤ 2 * q * r ^ 2 := by
      have hr25 : 25 ≤ r ^ 2 := by
        calc
          25 = 5 ^ 2 := by decide
          _ ≤ r ^ 2 := Nat.pow_le_pow_left hr5 2
      have h6 : 6 ≤ 2 * q := by omega
      have := Nat.mul_le_mul h6 hr25
      omega
    omega
  have h149_le : 149 * (q * r ^ 2) ≤ 75 * p := by
    have h1 : 149 * (2 * q * r ^ 2) ≤ 149 * (p + 1) := Nat.mul_le_mul_left 149 h2qr2_le
    have h2 : 149 * (p + 1) ≤ 150 * p := by omega
    have h3 : 2 * (149 * (q * r ^ 2)) ≤ 2 * (75 * p) := by linarith
    exact Nat.le_of_mul_le_mul_left h3 (by decide)
  have hprq9 : (p * r * q) ^ 9 < 4 * n ^ 5 := by
    have h6 : 149 ^ 6 * q ^ 6 * r ^ 12 ≤ 75 ^ 6 * p ^ 6 := by
      have h := Nat.pow_le_pow_left h149_le 6
      have hlhs : (149 * (q * r ^ 2)) ^ 6 = 149 ^ 6 * q ^ 6 * r ^ 12 := by ring
      have hrhs : (75 * p) ^ 6 = 75 ^ 6 * p ^ 6 := by ring
      rwa [hlhs, hrhs] at h
    have hq3_le_r3 : q ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (le_of_lt hqr) 3
    have h15 : p ^ 15 < 243 * n ^ 5 := by
      have h := Nat.pow_lt_pow_left hp3_lt (by decide : 5 ≠ 0)
      have hlhs : (p ^ 3) ^ 5 = p ^ 15 := by ring
      have hrhs : (3 * n) ^ 5 = 243 * n ^ 5 := by ring
      rwa [hlhs, hrhs] at h
    have hn_pos : 0 < n := by
      rw [hn_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp_pos (pow_pos hr_pos 2))
        (pow_pos hq_pos (2 * e))) hM_pos
    have hconst : 243 * 75 ^ 6 < 4 * 149 ^ 6 := by norm_num
    have hmul : 149 ^ 6 * (p * r * q) ^ 9 < 149 ^ 6 * (4 * n ^ 5) := by
      calc
        149 ^ 6 * (p * r * q) ^ 9
          = (149 ^ 6 * p ^ 9 * q ^ 6 * r ^ 9) * q ^ 3 := by ring
        _ ≤ (149 ^ 6 * p ^ 9 * q ^ 6 * r ^ 9) * r ^ 3 := Nat.mul_le_mul_left _ hq3_le_r3
        _ = (149 ^ 6 * q ^ 6 * r ^ 12) * p ^ 9 := by ring
        _ ≤ (75 ^ 6 * p ^ 6) * p ^ 9 := Nat.mul_le_mul_right _ h6
        _ = 75 ^ 6 * p ^ 15 := by ring
        _ < 75 ^ 6 * (243 * n ^ 5) := Nat.mul_lt_mul_of_pos_left h15 (by decide)
        _ = (243 * 75 ^ 6) * n ^ 5 := by ring
        _ < (4 * 149 ^ 6) * n ^ 5 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos hn_pos 5)
        _ = 149 ^ 6 * (4 * n ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hpr15, hprq9⟩

/-- **[Block 2 — Theorem 3 (Subcase 4B, both `g = 0` and `g ≥ 1`)]**:
When `P.α = 1`, `q < r` are prime factors of `P.m` with `P.p ∣ σ 1 (q ^ (2 * e_q))`,
`P.m.factorization r = 1`, `r ^ 2 ∣ (P.p + 1) / 2`, and `q ∣ r ^ 2 + r + 1`, we have
`2 ≤ P.m.factorization q`, the sharp two-branch inequalities on `P.p * r` and `P.p * r * q`,
and the unified corollaries `(P.p * r) ^ 25 < 2 ^ 25 * n ^ 12` and
`(P.p * r * q) ^ 50 < 2 ^ 50 * n ^ 29`. -/
theorem subcase_4b_bounds {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr_mem : r ∈ P.m.primeFactors) (hqr : q < r)
    (hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_e1 : P.m.factorization r = 1)
    (hr2_dvd_h : r ^ 2 ∣ (P.p + 1) / 2)
    (hq_dvd_r : q ∣ r ^ 2 + r + 1) :
    2 ≤ P.m.factorization q ∧
    (5 ^ 12 * (P.p * r) ^ 36 < 72 * 13 ^ 12 * n ^ 17 ∨
      2 ^ 6 * 5 ^ 3 * (P.p * r) ^ 15 < 3 ^ 7 * 13 ^ 3 * n ^ 7) ∧
    (5 ^ 3 * (P.p * r * q) ^ 9 < 4 * 13 ^ 3 * n ^ 5 ∨
      (P.p * r * q) ^ 9 < 4 * n ^ 5) ∧
    (P.p * r) ^ 25 < 2 ^ 25 * n ^ 12 ∧
    (P.p * r * q) ^ 50 < 2 ^ 50 * n ^ 29 := by
  have hm_pos : 0 < P.m := m_pos_tpe P
  obtain ⟨hq_pr, hq_od, hq3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, hcop_qk,
    h2h, _, hd_eq, hm2_hd, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd_q
  set e : ℕ := P.m.factorization q
  set m' : ℕ := P.m / q ^ e
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  set h : ℕ := (P.p + 1) / 2
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_od : Odd r := by
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
    exact odd_of_dvd_odd_tpe hodd hr_dvd_n
  have hqr2 : q + 2 ≤ r := by
    have := Nat.odd_iff.mp hq_od
    have := Nat.odd_iff.mp hr_od
    omega
  have hr5 : 5 ≤ r := by omega
  set w₀ : ℕ := h / r ^ 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hh_eq : h = w₀ * r ^ 2 := (Nat.div_mul_cancel hr2_dvd_h).symm
  have hw₀1 : 1 ≤ w₀ :=
    Nat.div_pos (Nat.le_of_dvd hh_pos hr2_dvd_h) (pow_pos hr_pr.pos 2)
  have hp1_eq : 2 * w₀ * r ^ 2 = P.p + 1 := by
    calc
      2 * w₀ * r ^ 2 = 2 * (w₀ * r ^ 2) := by ring
      _ = 2 * h := by rw [hh_eq]
      _ = P.p + 1 := h2h
  -- Prove 2 ≤ e
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he_eq1 : e = 1 := by omega
    have hσ2 : σ 1 (q ^ (2 * e)) = q ^ 2 + q + 1 := by
      rw [he_eq1, mul_one]
      exact sigma_prime_pow_two_eq_tpe hq_pr
    have hp_le : P.p ≤ q ^ 2 + q + 1 := by
      rw [← hσ2]
      exact Nat.le_of_dvd (by rw [hσ2]; omega) hp_dvd_q
    have hq2_lt_r2 : q ^ 2 + q + 2 < r ^ 2 := by
      have h1 : (q + 2) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr2 2
      have h2 : (q + 2) ^ 2 = q ^ 2 + 4 * q + 4 := by ring
      omega
    have h2r2_le : 2 * r ^ 2 ≤ P.p + 1 := by
      rw [← hp1_eq]
      have h1 : 2 ≤ 2 * w₀ := by omega
      exact Nat.mul_le_mul_right (r ^ 2) h1
    omega
  -- Split m' = r * M
  have hcop_rq : Nat.Coprime r q := (Nat.coprime_primes hr_pr hq_pr).mpr hqr.ne'
  have hr_dvd_m' : r ∣ m' := (hcop_rq.pow_right e).dvd_of_dvd_mul_left (hm_eq ▸ hr_dvd_m)
  set M : ℕ := m' / r
  have hm'_eq : m' = r * M := (Nat.mul_div_cancel' hr_dvd_m').symm
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hm'_pos hr_dvd_m') hr_pr.pos
  have hr_ndvd_M : ¬ (r ∣ M) := by
    intro hrM
    have hr2_m : r ^ 2 ∣ P.m := by
      rw [hm_eq, hm'_eq]
      refine ⟨q ^ e * (M / r), ?_⟩
      have hM_div : r * (M / r) = M := Nat.mul_div_cancel' hrM
      calc
        q ^ e * (r * M) = q ^ e * (r * (r * (M / r))) := by rw [hM_div]
        _ = r ^ 2 * (q ^ e * (M / r)) := by ring
    have h2le : 2 ≤ P.m.factorization r :=
      (hr_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hr2_m
    omega
  have hcop_rM : Nat.Coprime r M := hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_M
  have hcop_qM : Nat.Coprime q M := hcop_qm'.coprime_dvd_right ⟨r, by rw [hm'_eq, mul_comm]⟩
  have hn_eq_M : n = P.p * r ^ 2 * q ^ (2 * e) * M ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * r ^ 2 * q ^ (2 * e) * M ^ 2
    rw [hα1, pow_one, hm_eq, hm'_eq]
    ring
  have hσm'_eq : σ 1 (m' ^ 2) = (r ^ 2 + r + 1) * σ 1 (M ^ 2) := by
    have hm'2 : m' ^ 2 = r ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
    rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_rM.pow 2 2),
      sigma_prime_pow_two_eq_tpe hr_pr]
  -- Extract q-parts from r^2 + r + 1 and w₀
  set f : ℕ := (r ^ 2 + r + 1).factorization q
  set A : ℕ := (r ^ 2 + r + 1) / q ^ f
  have hr_sum_pos : 0 < r ^ 2 + r + 1 := by omega
  have hqf_dvd : q ^ f ∣ r ^ 2 + r + 1 := Nat.ordProj_dvd (r ^ 2 + r + 1) q
  have hr_eq : r ^ 2 + r + 1 = q ^ f * A := (Nat.mul_div_cancel' hqf_dvd).symm
  have hA1 : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd hr_sum_pos hqf_dvd) (pow_pos hq_pr.pos f)
  have hcop_qA : Nat.Coprime q A := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqA ↦ ?_
    have hqf1 : q ^ (f + 1) ∣ r ^ 2 + r + 1 := by
      rw [hr_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ f) hqA
    have hle : f + 1 ≤ (r ^ 2 + r + 1).factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization hr_sum_pos.ne').mp hqf1
    omega
  set g : ℕ := w₀.factorization q
  set w₁ : ℕ := w₀ / q ^ g
  have hqg_dvd : q ^ g ∣ w₀ := Nat.ordProj_dvd w₀ q
  have hw₀_eq : w₀ = q ^ g * w₁ := (Nat.mul_div_cancel' hqg_dvd).symm
  have hw₁1 : 1 ≤ w₁ := Nat.div_pos (Nat.le_of_dvd hw₀1 hqg_dvd) (pow_pos hq_pr.pos g)
  have hcop_qw₁ : Nat.Coprime q w₁ := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqw₁ ↦ ?_
    have hqg1 : q ^ (g + 1) ∣ w₀ := by
      rw [hw₀_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ g) hqw₁
    have hle : g + 1 ≤ w₀.factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization (by omega)).mp hqg1
    omega
  -- Balance q-powers in P.m ^ 2 = h * P.index
  have hbal : q ^ (2 * e) * M ^ 2 = q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2)) := by
    have hmul : r ^ 2 * (q ^ (2 * e) * M ^ 2) =
        r ^ 2 * (q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2))) := by
      calc
        r ^ 2 * (q ^ (2 * e) * M ^ 2) = P.m ^ 2 := by rw [hm_eq, hm'_eq]; ring
        _ = h * P.index := hm2_hd
        _ = (w₀ * r ^ 2) * (k * ((r ^ 2 + r + 1) * σ 1 (M ^ 2))) := by
            rw [hh_eq, hd_eq, hσm'_eq]
        _ = (q ^ g * w₁ * r ^ 2) * (k * ((q ^ f * A) * σ 1 (M ^ 2))) := by
            rw [hw₀_eq, hr_eq]
        _ = r ^ 2 * ((q ^ f * q ^ g) * (w₁ * k * A * σ 1 (M ^ 2))) := by ring
        _ = r ^ 2 * (q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2))) := by rw [← pow_add]
    exact Nat.mul_left_cancel (pow_pos hr_pr.pos 2) hmul
  have hq_dvd_r_used : 1 ≤ f :=
    (hq_pr.dvd_iff_one_le_factorization hr_sum_pos.ne').mp hq_dvd_r
  have hfg_le : f + g ≤ 2 * e := by
    have hcop_qfg_M2 : Nat.Coprime (q ^ (f + g)) (M ^ 2) := (hcop_qM.pow_left (f + g)).pow_right 2
    have hqfg_dvd_q2e : q ^ (f + g) ∣ q ^ (2 * e) :=
      hcop_qfg_M2.dvd_of_dvd_mul_right ⟨w₁ * k * A * σ 1 (M ^ 2), hbal⟩
    have _ := hq_dvd_r_used
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp hqfg_dvd_q2e
  have hprod_le : w₁ * k * A ≤ M ^ 2 := by
    have hcop_q_prod : Nat.Coprime (w₁ * k * A) (q ^ (2 * e)) :=
      ((hcop_qw₁.mul_right hcop_qk).mul_right hcop_qA).symm.pow_right (2 * e)
    have hdvd_M2 : w₁ * k * A ∣ M ^ 2 :=
      hcop_q_prod.dvd_of_dvd_mul_left ⟨q ^ (f + g) * σ 1 (M ^ 2), by rw [hbal]; ring⟩
    exact Nat.le_of_dvd (pow_pos hM_pos 2) hdvd_M2
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [← hσq_eq]
    exact sigma_one_prime_pow_geom_eq hq_pr (2 * e)
  have h5r_lt : 5 * r < 13 * M ^ 2 * (q - 1) :=
    subcase_4b_five_r_lt_tpe hq3 hr5 hk1 hw₁1 hA1 hp1_eq hw₀_eq hr_eq hgeom hfg_le hprod_le
  -- Case split on g = 0 vs 1 ≤ g
  rcases Nat.eq_zero_or_pos g with hg0 | hg1
  · have hw₀_le_M2 : w₀ ≤ M ^ 2 := by
      have hw₀_eq_w₁ : w₀ = w₁ := by rw [hw₀_eq, hg0, pow_zero, one_mul]
      rw [hw₀_eq_w₁]
      calc
        w₁ = w₁ * 1 * 1 := by ring
        _ ≤ w₁ * k * A := Nat.mul_le_mul (Nat.mul_le_mul_left w₁ hk1) hA1
        _ ≤ M ^ 2 := hprod_le
    have hp_lt : P.p < 2 * M ^ 2 * r ^ 2 := by
      have h1 : P.p + 1 ≤ 2 * M ^ 2 * r ^ 2 := by
        rw [← hp1_eq]
        exact Nat.mul_le_mul_right (r ^ 2) (Nat.mul_le_mul_left 2 hw₀_le_M2)
      omega
    obtain ⟨hpr36, hprq9⟩ :=
      subcase_4b_g_zero_tpe P.hp_prime.pos hq3 hr5 he2 hk1 hn_eq_M hgeom hp_lt h5r_lt
    have hpr25 : (P.p * r) ^ 25 < 2 ^ 25 * n ^ 12 :=
      pow_lift_two_bound_mul hperf.2 (by decide) hpr36 (by norm_num) (by decide)
    have hprq50 : (P.p * r * q) ^ 50 < 2 ^ 50 * n ^ 29 :=
      pow_lift_two_bound_mul hperf.2 (by decide) hprq9 (by norm_num) (by decide)
    exact ⟨he2, Or.inl hpr36, Or.inl hprq9, hpr25, hprq50⟩
  · have hp_mem_n : P.p ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_self P.p P.m.primeFactors
    have hp3_lt : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem_n
    obtain ⟨hpr15, hprq9⟩ :=
      subcase_4b_g_pos_tpe P.hp_prime.pos hq3 hr5 hqr hk1 hw₁1 hA1 hg1 hn_eq_M hp1_eq hw₀_eq
        hgeom (by omega) hprod_le h5r_lt hp3_lt
    have hpr25 : (P.p * r) ^ 25 < 2 ^ 25 * n ^ 12 :=
      pow_lift_two_bound_mul hperf.2 (by decide) hpr15 (by norm_num) (by decide)
    have hprq50 : (P.p * r * q) ^ 50 < 2 ^ 50 * n ^ 29 := by
      have h1 : 1 * (P.p * r * q) ^ 9 < 4 * n ^ 5 := by simpa only [one_mul] using hprq9
      exact pow_lift_two_bound_mul hperf.2 (by decide) h1 (by norm_num) (by decide)
    exact ⟨he2, Or.inr hpr15, Or.inr hprq9, hpr25, hprq50⟩

/-! ### Block 3 — Complete 5-subcase parity elimination (`q < 2 * t ^ 4`) -/

private theorem coprime_prod_prime_pow_tpe (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_tpe (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ T, r.Prime) :
    σ 1 (∏ r ∈ T, r ^ f r) = ∏ r ∈ T, σ 1 (r ^ f r) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr hne).pow (f a) (f r)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem thirteen_le_sigma_sq_of_three_le_tpe {B : ℕ} (hB3 : 3 ≤ B) :
    13 ≤ σ 1 (B ^ 2) := by
  have hB2_ne0 : B ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have h1_lt_B : 1 < B := by omega
  have hB_lt_B2 : B < B ^ 2 := by nlinarith
  have hsub : ({1, B, B ^ 2} : Finset ℕ) ⊆ (B ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hB2_ne0⟩
    rcases hd with hd | hd | hd
    · rw [hd]; exact one_dvd _
    · rw [hd]; exact dvd_pow_self B (by decide)
    · rw [hd]
  have hsum_le : ∑ d ∈ ({1, B, B ^ 2} : Finset ℕ), d ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hne1 : (1 : ℕ) ∉ ({B, B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne2 : B ∉ ({B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hsum_le
  have hB2_9 : 9 ≤ B ^ 2 := by nlinarith
  omega

/-- Subcase 1 (`|S| = 1`, `a = 1`): proves `q < 2 * t ^ 4`. -/
private theorem parity_elim_case1_tpe {q r B t t_B t_C : ℕ}
    (_hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (htB13 : 13 ≤ t_B) (htC1 : 1 ≤ t_C) (ht_eq : t = t_B * t_C)
    (htB_lt : t_B < 2 * B ^ 2)
    (hσr : r ^ 2 + r + 1 = t_C * q ^ 2)
    (hmaster : 2 * B ^ 2 * r ^ 2 < t_B * (r ^ 2 + r + 1) + 2 * t * q) :
    q < 2 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  have hq2_lt_2r2 : q ^ 2 < 2 * r ^ 2 := by
    have hq2_le : q ^ 2 ≤ t_C * q ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (q ^ 2) htC1
    have hr1_lt : r + 1 < r ^ 2 := by nlinarith
    omega
  have hr2_lt : r ^ 2 < t_B * (r + 1) + 2 * t * q := by
    have hstep : (t_B + 1) * r ^ 2 ≤ 2 * B ^ 2 * r ^ 2 :=
      Nat.mul_le_mul_right (r ^ 2) (by omega)
    have h1 : t_B * r ^ 2 + r ^ 2 = (t_B + 1) * r ^ 2 := by ring
    have h2 : t_B * (r ^ 2 + r + 1) = t_B * r ^ 2 + t_B * (r + 1) := by ring
    omega
  by_cases hr_le : r ≤ 2 * t_B
  · have hq2_le : q ^ 2 < 8 * t ^ 2 := by
      have hr2_le : r ^ 2 ≤ 4 * t_B ^ 2 := by
        have h := Nat.pow_le_pow_left hr_le 2
        linarith
      have htB2_le : t_B ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left htB_le_t 2
      linarith
    have hsq_lt : q ^ 2 < (2 * t ^ 4) ^ 2 := by
      have ht6 : 2 < t ^ 6 := by
        have h13 : 13 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left ht13 6
        have hnum : 2 < 13 ^ 6 := by norm_num
        omega
      have hmul : 8 * t ^ 2 < (2 * t ^ 4) ^ 2 := by
        calc
          8 * t ^ 2 = 4 * t ^ 2 * 2 := by ring
          _ < 4 * t ^ 2 * t ^ 6 := Nat.mul_lt_mul_of_pos_left ht6 (by positivity)
          _ = (2 * t ^ 4) ^ 2 := by ring
      exact lt_trans hq2_le hmul
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hsq_lt
  · have h2tB_lt : 2 * t_B * (r + 1) < r ^ 2 := by
      have h1 : 2 * t_B + 1 ≤ r := by omega
      have h2 : (2 * t_B + 1) * (r + 1) ≤ r * (r + 1) := Nat.mul_le_mul_right (r + 1) h1
      have h3 : (2 * t_B + 1) * (r + 1) = 2 * t_B * (r + 1) + r + 1 := by ring
      have h4 : r * (r + 1) = r ^ 2 + r := by ring
      omega
    have hr2_lt_4tq : r ^ 2 < 4 * t * q := by linarith
    have hq_lt_8t : q < 8 * t := by
      have hmul : q * q < q * (8 * t) := by
        calc
          q * q = q ^ 2 := by ring
          _ < 2 * r ^ 2 := hq2_lt_2r2
          _ < 2 * (4 * t * q) := Nat.mul_lt_mul_of_pos_left hr2_lt_4tq (by decide)
          _ = q * (8 * t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h8t_lt : 8 * t < 2 * t ^ 4 := by
      have ht3 : 4 < t ^ 3 := by
        have h13 : 13 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht13 3
        have hnum : 4 < 13 ^ 3 := by norm_num
        omega
      calc
        8 * t = 2 * t * 4 := by ring
        _ < 2 * t * t ^ 3 := Nat.mul_lt_mul_of_pos_left ht3 (by omega)
        _ = 2 * t ^ 4 := by ring
    exact lt_trans hq_lt_8t h8t_lt

/-- Subcase 2 (`|S| = 1`, `a ≥ 2`, branches 2A and 2B): proves `q < 2 * t ^ 4`. -/
private theorem parity_elim_case2_tpe {q r a B t t_B t_C : ℕ}
    (hq3 : 3 ≤ q) (hr_pr : r.Prime) (hr_od : Odd r) (hr3 : 3 ≤ r) (ha2 : 2 ≤ a)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (htC1 : 1 ≤ t_C) (ht_eq : t = t_B * t_C)
    (hσr : σ 1 (r ^ (2 * a)) = t_C * q ^ 2)
    (hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a))
    (hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q) :
    q < 2 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  set R : ℕ := r ^ (2 * a)
  set sig : ℕ := σ 1 R
  set Δ : ℕ := 2 * B ^ 2 * R - t_B * sig
  have hΔ_eq : 2 * B ^ 2 * R = t_B * sig + Δ := by
    dsimp only [Δ]
    omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom : 1 + (r - 1) * sig = r * R := by
    have h := sigma_one_prime_pow_geom_eq hr_pr (2 * a)
    rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r - 1) * R + t_B = t_B * r * R + (r - 1) * Δ := by
    calc
      2 * B ^ 2 * (r - 1) * R + t_B = (r - 1) * (2 * B ^ 2 * R) + t_B := by ring
      _ = (r - 1) * (t_B * sig + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r - 1) * sig) + (r - 1) * Δ := by ring
      _ = t_B * (r * R) + (r - 1) * Δ := by rw [hgeom]
      _ = t_B * r * R + (r - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r - 1) ≠ t_B * r := by
    intro heq
    have hod : Odd (t_B * r) := htB_od.mul hr_od
    have hev : Even (2 * B ^ 2 * (r - 1)) := ⟨B ^ 2 * (r - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  have hq2_lt_2R : q ^ 2 < 2 * R := by
    have hq2_le : q ^ 2 ≤ sig := by
      rw [hσr]
      simpa only [one_mul] using Nat.mul_le_mul_right (q ^ 2) htC1
    exact lt_of_le_of_lt hq2_le (sigma_prime_pow_lt_two_mul_tpe hr_pr hr3 (2 * a))
  rcases lt_or_gt_of_ne hne with h2A | h2B
  · -- Branch 2A: 2 * B ^ 2 * (r - 1) < t_B * r ⇒ R < t_B
    have hR_lt_tB : R < t_B := by
      have h1 : (2 * B ^ 2 * (r - 1) + 1) * R ≤ t_B * r * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (2 * B ^ 2 * (r - 1) + 1) * R = 2 * B ^ 2 * (r - 1) * R + R := by ring
      have h3 : 0 < (r - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have hsq_lt : q ^ 2 < (2 * t ^ 4) ^ 2 := by
      have h2t : 2 * t < (2 * t ^ 4) ^ 2 := by
        have ht7 : 1 < 2 * t ^ 7 := by
          have : 1 ≤ t ^ 7 := Nat.one_le_pow 7 t (by omega)
          omega
        calc
          2 * t = 2 * t * 1 := (mul_one _).symm
          _ < 2 * t * (2 * t ^ 7) := Nat.mul_lt_mul_of_pos_left ht7 (by omega)
          _ = (2 * t ^ 4) ^ 2 := by ring
      exact lt_trans hq2_lt_2R (lt_trans (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hR_lt_tB htB_le_t) (by decide)) h2t)
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hsq_lt
  · -- Branch 2B: t_B * r < 2 * B ^ 2 * (r - 1) ⇒ R < 2 * r * t * q
    have hR_lt : R < 2 * r * t * q := by
      have h1 : (t_B * r + 1) * R ≤ 2 * B ^ 2 * (r - 1) * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (t_B * r + 1) * R = t_B * r * R + R := by ring
      have hR_le : R < (r - 1) * Δ := by omega
      calc
        R < (r - 1) * Δ := hR_le
        _ < (r - 1) * (2 * t * q) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by omega)
        _ < r * (2 * t * q) := Nat.mul_lt_mul_of_pos_right (by omega)
            (Nat.mul_pos (by omega) (by omega))
        _ = 2 * r * t * q := by ring
    have hr4_le_R : r ^ 4 ≤ R := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hR3_lt : R ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : R ^ 4 < 16 * r ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hR_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r * t * q) ^ 4 = 16 * r ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hmul : R * R ^ 3 < R * (16 * t ^ 4 * q ^ 4) := by
        calc
          R * R ^ 3 = R ^ 4 := by ring
          _ < 16 * r ^ 4 * t ^ 4 * q ^ 4 := h4
          _ = r ^ 4 * (16 * t ^ 4 * q ^ 4) := by ring
          _ ≤ R * (16 * t ^ 4 * q ^ 4) := Nat.mul_le_mul_right _ hr4_le_R
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_lt : q ^ 2 < 128 * t ^ 4 := by
      have h6 : q ^ 6 < 8 * R ^ 3 := by
        have h := Nat.pow_lt_pow_left hq2_lt_2R (by decide : 3 ≠ 0)
        have hlhs : (q ^ 2) ^ 3 = q ^ 6 := by ring
        have hrhs : (2 * R) ^ 3 = 8 * R ^ 3 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : q ^ 4 * q ^ 2 < q ^ 4 * (128 * t ^ 4) := by
        calc
          q ^ 4 * q ^ 2 = q ^ 6 := by ring
          _ < 8 * R ^ 3 := h6
          _ < 8 * (16 * t ^ 4 * q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
          _ = q ^ 4 * (128 * t ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq_lt : q ^ 2 < (2 * t ^ 4) ^ 2 := by
      have h128 : 128 < 4 * t ^ 4 := by
        have h13 : 13 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht13 4
        have hnum : 128 < 4 * 13 ^ 4 := by norm_num
        omega
      calc
        q ^ 2 < 128 * t ^ 4 := hq2_lt
        _ < (4 * t ^ 4) * t ^ 4 := Nat.mul_lt_mul_of_pos_right h128 (pow_pos (by omega) 4)
        _ = (2 * t ^ 4) ^ 2 := by ring
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hsq_lt

/-- Subcase 3 (`|S| = 2`, `a₁ = a₂ = 1`, ordered `r₁ < r₂`): proves `q < 2 * t ^ 4`. -/
private theorem parity_elim_case3_ordered_tpe {q r₁ r₂ B t t_B t₁ t₂ : ℕ}
    (_hq3 : 3 ≤ q) (hr1_3 : 3 ≤ r₁) (hr1_od : Odd r₁) (hr2_od : Odd r₂) (hr12 : r₁ < r₂)
    (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂) (ht_eq : t = t_B * t₁ * t₂)
    (htB_lt : t_B < 2 * B ^ 2)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = t₁ * q)
    (hσ2 : r₂ ^ 2 + r₂ + 1 = t₂ * q)
    (hmaster : 2 * B ^ 2 * r₁ ^ 2 * r₂ ^ 2 <
      t_B * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + 2 * t * q) :
    q < 2 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  have hr12_2 : r₁ + 2 ≤ r₂ := by
    have := Nat.odd_iff.mp hr1_od
    have := Nat.odd_iff.mp hr2_od
    omega
  have hr2_5 : 5 ≤ r₂ := by omega
  have hpoly : r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1) <
      3 * r₁ * r₂ ^ 2 := by
    have hpart1 : r₁ ^ 2 * (r₂ + 1) < r₁ * r₂ ^ 2 := by
      have h1 : r₁ * (r₂ + 1) < r₂ ^ 2 := by nlinarith
      calc
        r₁ ^ 2 * (r₂ + 1) = r₁ * (r₁ * (r₂ + 1)) := by ring
        _ < r₁ * r₂ ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have hpart2 : (r₁ + 1) * (r₂ + 1) < (r₁ - 1) * r₂ ^ 2 := by
      have h1 : r₁ + 1 ≤ 2 * (r₁ - 1) := by omega
      have h2 : 2 * (r₂ + 1) < r₂ ^ 2 := by nlinarith
      calc
        (r₁ + 1) * (r₂ + 1) ≤ (2 * (r₁ - 1)) * (r₂ + 1) := Nat.mul_le_mul_right _ h1
        _ = (r₁ - 1) * (2 * (r₂ + 1)) := by ring
        _ < (r₁ - 1) * r₂ ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have hsum : r₂ ^ 2 * (r₁ + 1) + (r₁ - 1) * r₂ ^ 2 = 2 * r₁ * r₂ ^ 2 := by
      have hr1_sub : (r₁ - 1) + (r₁ + 1) = 2 * r₁ := by omega
      calc
        r₂ ^ 2 * (r₁ + 1) + (r₁ - 1) * r₂ ^ 2 = ((r₁ - 1) + (r₁ + 1)) * r₂ ^ 2 := by ring
        _ = 2 * r₁ * r₂ ^ 2 := by rw [hr1_sub]
    linarith
  have hmain_lt : r₁ ^ 2 * r₂ ^ 2 < 3 * t_B * r₁ * r₂ ^ 2 + 2 * t * q := by
    have hstep : (t_B + 1) * (r₁ ^ 2 * r₂ ^ 2) ≤ 2 * B ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
      have h := Nat.mul_le_mul_right (r₁ ^ 2 * r₂ ^ 2) (by omega : t_B + 1 ≤ 2 * B ^ 2)
      linarith
    have hexp : t_B * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) =
        t_B * r₁ ^ 2 * r₂ ^ 2 +
          t_B * (r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1)) := by ring
    have hmul : t_B * (r₁ ^ 2 * (r₂ + 1) + r₂ ^ 2 * (r₁ + 1) + (r₁ + 1) * (r₂ + 1)) <
        t_B * (3 * r₁ * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
    have h1 : (t_B + 1) * (r₁ ^ 2 * r₂ ^ 2) = t_B * r₁ ^ 2 * r₂ ^ 2 + r₁ ^ 2 * r₂ ^ 2 := by ring
    have h2 : t_B * (3 * r₁ * r₂ ^ 2) = 3 * t_B * r₁ * r₂ ^ 2 := by ring
    omega
  by_cases hr1_le : r₁ ≤ 6 * t_B
  · have hq_le : q < 2 * r₁ ^ 2 := by
      have h1 : q ≤ t₁ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
      have h2 : r₁ + 1 < r₁ ^ 2 := by nlinarith
      omega
    have h72 : 2 * r₁ ^ 2 ≤ 72 * t ^ 2 := by
      have h1 : r₁ ^ 2 ≤ 36 * t_B ^ 2 := by
        have h := Nat.pow_le_pow_left hr1_le 2
        linarith
      have h2 : t_B ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left htB_le_t 2
      linarith
    have h72_lt : 72 * t ^ 2 < 2 * t ^ 4 := by
      have ht2 : 36 < t ^ 2 := by
        have h13 : 13 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht13 2
        omega
      calc
        72 * t ^ 2 = 2 * t ^ 2 * 36 := by ring
        _ < 2 * t ^ 2 * t ^ 2 := Nat.mul_lt_mul_of_pos_left ht2 (by positivity)
        _ = 2 * t ^ 4 := by ring
    exact lt_trans (lt_of_lt_of_le hq_le h72) h72_lt
  · have h6tB_lt : 6 * t_B * r₁ * r₂ ^ 2 < r₁ ^ 2 * r₂ ^ 2 := by
      have h1 : 6 * t_B < r₁ := by omega
      have h2 : (6 * t_B) * (r₁ * r₂ ^ 2) < r₁ * (r₁ * r₂ ^ 2) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by omega) (pow_pos (by omega) 2))
      linarith
    have hr12_lt : r₁ ^ 2 * r₂ ^ 2 < 4 * t * q := by linarith
    have hq_lt_16t : q < 16 * t := by
      have hq1_lt : q < 2 * r₁ ^ 2 := by
        have h1 : q ≤ t₁ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
        have h2 : r₁ + 1 < r₁ ^ 2 := by nlinarith
        omega
      have hq2_lt : q < 2 * r₂ ^ 2 := by
        have h1 : q ≤ t₂ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht2_1
        have h2 : r₂ + 1 < r₂ ^ 2 := by nlinarith
        omega
      have hmul : q * q < q * (16 * t) := by
        calc
          q * q < (2 * r₁ ^ 2) * (2 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq1_lt hq2_lt
          _ = 4 * (r₁ ^ 2 * r₂ ^ 2) := by ring
          _ < 4 * (4 * t * q) := Nat.mul_lt_mul_of_pos_left hr12_lt (by decide)
          _ = q * (16 * t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h16t_lt : 16 * t < 2 * t ^ 4 := by
      have ht3 : 8 < t ^ 3 := by
        have h13 : 13 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht13 3
        have hnum : 8 < 13 ^ 3 := by norm_num
        omega
      calc
        16 * t = 2 * t * 8 := by ring
        _ < 2 * t * t ^ 3 := Nat.mul_lt_mul_of_pos_left ht3 (by omega)
        _ = 2 * t ^ 4 := by ring
    exact lt_trans hq_lt_16t h16t_lt

/-- Pure-`ℕ` polynomial threshold for Subcase 4B (Catch #2):
for every `22 ≤ r₂`, `36 * (r₂ ^ 2 + r₂ + 1) * (r₂ + 3) ^ 2 < 49 * r₂ ^ 4`. -/
private theorem parity_elim_case4_poly_tpe {r₂ : ℕ} (hr2_22 : 22 ≤ r₂) :
    36 * (r₂ ^ 2 + r₂ + 1) * (r₂ + 3) ^ 2 < 49 * r₂ ^ 4 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hr2_22
  have hid : 36 * ((22 + x) ^ 2 + (22 + x) + 1) * (22 + x + 3) ^ 2 +
      (13 * x ^ 4 + 892 * x ^ 3 + 20544 * x ^ 2 + 161908 * x + 71044) =
      49 * (22 + x) ^ 4 := by ring
  omega

/-- Subcase 4 (`|S| = 2`, `a₁ ≥ 2`, `a₂ = 1`, branches 4A and 4B with Catch #2):
proves `q < 2 * t ^ 4`. -/
private theorem parity_elim_case4_tpe {q r₁ a₁ r₂ B t t_B t₁ t₂ : ℕ}
    (hq3 : 3 ≤ q) (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_3 : 3 ≤ r₂)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : r₂ ^ 2 + r₂ + 1 = t₂ * q)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2)
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2 <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) + 2 * t * q) :
    q < 2 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  by_cases hr2_le : r₂ ≤ 21
  · have hq_le : q ≤ 463 := by
      have h1 : q ≤ t₂ * q := by simpa only [one_mul] using Nat.mul_le_mul_right q ht2_1
      have h2 : r₂ ^ 2 ≤ 441 := by nlinarith
      omega
    have ht4 : 57122 ≤ 2 * t ^ 4 := by
      have h13 : 13 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht13 4
      have hnum : 57122 = 2 * 13 ^ 4 := by norm_num
      omega
    omega
  have hr2_22 : 22 ≤ r₂ := by omega
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set sig₁ : ℕ := σ 1 R₁
  have htB_sig1_lt : t_B * sig₁ < 2 * B ^ 2 * R₁ := by
    have hmul : r₂ ^ 2 * (t_B * sig₁) < r₂ ^ 2 * (2 * B ^ 2 * R₁) := by
      have hpos : 0 < t_B * sig₁ :=
        Nat.mul_pos (by omega) (by rw [hσ1]; exact Nat.mul_pos ht1_1 (by omega))
      calc
        r₂ ^ 2 * (t_B * sig₁) = (t_B * sig₁) * r₂ ^ 2 := by ring
        _ < (t_B * sig₁) * (r₂ ^ 2 + r₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        _ = t_B * sig₁ * (r₂ ^ 2 + r₂ + 1) := by ring
        _ < 2 * B ^ 2 * R₁ * r₂ ^ 2 := hmaster_gt
        _ = r₂ ^ 2 * (2 * B ^ 2 * R₁) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  set Δ : ℕ := 2 * B ^ 2 * R₁ - t_B * sig₁
  have hΔ_eq : 2 * B ^ 2 * R₁ = t_B * sig₁ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁)
    rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by
    calc
      2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = (r₁ - 1) * (2 * B ^ 2 * R₁) + t_B := by ring
      _ = (r₁ - 1) * (t_B * sig₁ + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r₁ - 1) * sig₁) + (r₁ - 1) * Δ := by ring
      _ = t_B * (r₁ * R₁) + (r₁ - 1) * Δ := by rw [hgeom]
      _ = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) ≠ t_B * r₁ := by
    intro heq
    have hod : Odd (t_B * r₁) := htB_od.mul hr1_od
    have hev : Even (2 * B ^ 2 * (r₁ - 1)) := ⟨B ^ 2 * (r₁ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with h4A | h4B
  · -- Branch 4A: 2 * B ^ 2 * (r₁ - 1) < t_B * r₁ ⇒ R₁ < t_B
    have hR1_lt_tB : R₁ < t_B := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ ≤ t_B * r₁ * R₁ :=
        Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ = 2 * B ^ 2 * (r₁ - 1) * R₁ + R₁ := by ring
      have h3 : 0 < (r₁ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have hq_le_sig1 : q ≤ sig₁ := by
      rw [hσ1]
      simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    have hq_lt_2t : q < 2 * t :=
      lt_of_le_of_lt hq_le_sig1
        (lt_trans (sigma_prime_pow_lt_two_mul_tpe hr1_pr hr1_3 (2 * a₁))
          (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hR1_lt_tB htB_le_t) (by decide)))
    have ht_le_t4 : t ≤ t ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 4)
    omega
  · -- Branch 4B: t_B * r₁ < 2 * B ^ 2 * (r₁ - 1)
    have hR1_lt_Δ : R₁ < (r₁ - 1) * Δ := by
      have h1 : (t_B * r₁ + 1) * R₁ ≤ 2 * B ^ 2 * (r₁ - 1) * R₁ :=
        Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (t_B * r₁ + 1) * R₁ = t_B * r₁ * R₁ + R₁ := by ring
      omega
    have hsig1_lt : sig₁ < r₁ * Δ := by
      have hmul : (r₁ - 1) * sig₁ < (r₁ - 1) * (r₁ * Δ) := by
        calc
          (r₁ - 1) * sig₁ < 1 + (r₁ - 1) * sig₁ := by omega
          _ = r₁ * R₁ := hgeom
          _ < r₁ * ((r₁ - 1) * Δ) := Nat.mul_lt_mul_of_pos_left hR1_lt_Δ hr1_pr.pos
          _ = (r₁ - 1) * (r₁ * Δ) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hΔr2_lt : Δ * r₂ ^ 2 < t * q * (r₂ + 3) := by
      have h1 : Δ * r₂ ^ 2 < t_B * sig₁ * (r₂ + 1) + 2 * t * q := by
        have hlhs : 2 * B ^ 2 * R₁ * r₂ ^ 2 = t_B * sig₁ * r₂ ^ 2 + Δ * r₂ ^ 2 := by
          calc
            2 * B ^ 2 * R₁ * r₂ ^ 2 = (t_B * sig₁ + Δ) * r₂ ^ 2 := by rw [← hΔ_eq]
            _ = t_B * sig₁ * r₂ ^ 2 + Δ * r₂ ^ 2 := by ring
        have hrhs : t_B * sig₁ * (r₂ ^ 2 + r₂ + 1) =
            t_B * sig₁ * r₂ ^ 2 + t_B * sig₁ * (r₂ + 1) := by ring
        omega
      have htB_sig1_le : t_B * sig₁ ≤ t * q := by
        rw [hσ1, ht_eq]
        have h : t_B * t₁ * 1 ≤ t_B * t₁ * t₂ := Nat.mul_le_mul_left (t_B * t₁) ht2_1
        have h' : (t_B * t₁ * 1) * q ≤ (t_B * t₁ * t₂) * q := Nat.mul_le_mul_right q h
        linarith
      have h2 : t_B * sig₁ * (r₂ + 1) ≤ t * q * (r₂ + 1) :=
        Nat.mul_le_mul_right (r₂ + 1) htB_sig1_le
      have h3 : t * q * (r₂ + 1) + 2 * t * q = t * q * (r₂ + 3) := by ring
      omega
    have hsig1_r2_lt : sig₁ * r₂ ^ 2 < r₁ * t * q * (r₂ + 3) := by
      calc
        sig₁ * r₂ ^ 2 < (r₁ * Δ) * r₂ ^ 2 := Nat.mul_lt_mul_of_pos_right hsig1_lt (pow_pos (by omega) 2)
        _ = r₁ * (Δ * r₂ ^ 2) := by ring
        _ < r₁ * (t * q * (r₂ + 3)) := Nat.mul_lt_mul_of_pos_left hΔr2_lt hr1_pr.pos
        _ = r₁ * t * q * (r₂ + 3) := by ring
    have hsig1_3 : sig₁ ^ 3 * r₂ ^ 8 < t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4 := by
      have h4 : sig₁ ^ 4 * r₂ ^ 8 < r₁ ^ 4 * t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig1_r2_lt (by decide : 4 ≠ 0)
        have hlhs : (sig₁ * r₂ ^ 2) ^ 4 = sig₁ ^ 4 * r₂ ^ 8 := by ring
        have hrhs : (r₁ * t * q * (r₂ + 3)) ^ 4 = r₁ ^ 4 * t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hr1_4_lt : r₁ ^ 4 < sig₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
          (prime_pow_lt_sigma_tpe hr1_pr (by omega))
      have hmul : sig₁ * (sig₁ ^ 3 * r₂ ^ 8) < sig₁ * (t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4) := by
        calc
          sig₁ * (sig₁ ^ 3 * r₂ ^ 8) = sig₁ ^ 4 * r₂ ^ 8 := by ring
          _ < r₁ ^ 4 * (t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4) := by linarith
          _ < sig₁ * (t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hr1_4_lt (by positivity)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hpoly_sq : 36 ^ 2 * q ^ 2 * (r₂ + 3) ^ 4 < 49 ^ 2 * r₂ ^ 8 := by
      have hp1 : 36 * q * (r₂ + 3) ^ 2 < 49 * r₂ ^ 4 := by
        have hq_le : q ≤ r₂ ^ 2 + r₂ + 1 := by
          rw [hσ2]
          simpa only [one_mul] using Nat.mul_le_mul_right q ht2_1
        have hle : 36 * q * (r₂ + 3) ^ 2 ≤ 36 * (r₂ ^ 2 + r₂ + 1) * (r₂ + 3) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hq_le)
        exact lt_of_le_of_lt hle (parity_elim_case4_poly_tpe hr2_22)
      have h := Nat.pow_lt_pow_left hp1 (by decide : 2 ≠ 0)
      have hlhs : (36 * q * (r₂ + 3) ^ 2) ^ 2 = 36 ^ 2 * q ^ 2 * (r₂ + 3) ^ 4 := by ring
      have hrhs : (49 * r₂ ^ 4) ^ 2 = 49 ^ 2 * r₂ ^ 8 := by ring
      rwa [hlhs, hrhs] at h
    have hq_le_sig1 : q ≤ sig₁ := by
      rw [hσ1]
      simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    have hq3_le : q ^ 3 ≤ sig₁ ^ 3 := Nat.pow_le_pow_left hq_le_sig1 3
    have hfinal_mul : (q ^ 4 * (r₂ + 3) ^ 4) * (36 ^ 2 * q) <
        (q ^ 4 * (r₂ + 3) ^ 4) * (49 ^ 2 * t ^ 4) := by
      calc
        (q ^ 4 * (r₂ + 3) ^ 4) * (36 ^ 2 * q)
          = q ^ 3 * (36 ^ 2 * q ^ 2 * (r₂ + 3) ^ 4) := by ring
        _ < q ^ 3 * (49 ^ 2 * r₂ ^ 8) := Nat.mul_lt_mul_of_pos_left hpoly_sq (pow_pos (by omega) 3)
        _ ≤ sig₁ ^ 3 * (49 ^ 2 * r₂ ^ 8) := Nat.mul_le_mul_right _ hq3_le
        _ = 49 ^ 2 * (sig₁ ^ 3 * r₂ ^ 8) := by ring
        _ < 49 ^ 2 * (t ^ 4 * q ^ 4 * (r₂ + 3) ^ 4) := Nat.mul_lt_mul_of_pos_left hsig1_3 (by decide)
        _ = (q ^ 4 * (r₂ + 3) ^ 4) * (49 ^ 2 * t ^ 4) := by ring
    have h36q : 36 ^ 2 * q < 49 ^ 2 * t ^ 4 := Nat.lt_of_mul_lt_mul_left hfinal_mul
    have hconst : 49 ^ 2 < 2 * 36 ^ 2 := by norm_num
    have hmul36 : 36 ^ 2 * q < 36 ^ 2 * (2 * t ^ 4) := by
      calc
        36 ^ 2 * q < 49 ^ 2 * t ^ 4 := h36q
        _ < (2 * 36 ^ 2) * t ^ 4 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos (by omega) 4)
        _ = 36 ^ 2 * (2 * t ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul36

/-- Helper for Subcase 5A (Catch #3): given `R₁ < 2 * t_B * r₂` and `a₂ ≥ 2`, deduces
`q < 2 * t ^ 4`. -/
private theorem parity_elim_case5A_step_tpe {q r₁ a₁ r₂ a₂ t t_B t₁ t₂ : ℕ}
    (_hq3 : 3 ≤ q) (hr1_pr : r₁.Prime) (hr1_3 : 3 ≤ r₁)
    (hr2_pr : r₂.Prime) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hR1_lt : r₁ ^ (2 * a₁) < 2 * t_B * r₂) :
    q < 2 * t ^ 4 := by
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set R₂ : ℕ := r₂ ^ (2 * a₂)
  have hR1_4 : R₁ ^ 4 < 16 * t_B ^ 4 * t₂ * q := by
    have h4 : R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left hR1_lt (by decide : 4 ≠ 0)
      have hrhs : (2 * t_B * r₂) ^ 4 = 16 * t_B ^ 4 * r₂ ^ 4 := by ring
      rwa [hrhs] at h
    have hr2_4_lt : r₂ ^ 4 < t₂ * q := by
      rw [← hσ2]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
        (prime_pow_lt_sigma_tpe hr2_pr (by omega))
    calc
      R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := h4
      _ < 16 * t_B ^ 4 * (t₂ * q) := Nat.mul_lt_mul_of_pos_left hr2_4_lt (by positivity)
      _ = 16 * t_B ^ 4 * t₂ * q := by ring
  have h2q_lt : 2 * q < 3 * R₁ := by
    have hq_le : q ≤ σ 1 R₁ := by
      rw [hσ1]
      simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le)
      (two_mul_sigma_lt_three_mul_tpe hr1_pr hr1_3 (2 * a₁))
  have hq3_lt : q ^ 3 < 81 * t_B ^ 4 * t₂ := by
    have h4 : 16 * q ^ 4 < 81 * R₁ ^ 4 := by
      have h := Nat.pow_lt_pow_left h2q_lt (by decide : 4 ≠ 0)
      have hlhs : (2 * q) ^ 4 = 16 * q ^ 4 := by ring
      have hrhs : (3 * R₁) ^ 4 = 81 * R₁ ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (16 * q) * q ^ 3 < (16 * q) * (81 * t_B ^ 4 * t₂) := by
      calc
        (16 * q) * q ^ 3 = 16 * q ^ 4 := by ring
        _ < 81 * R₁ ^ 4 := h4
        _ < 81 * (16 * t_B ^ 4 * t₂ * q) := Nat.mul_lt_mul_of_pos_left hR1_4 (by decide)
        _ = (16 * q) * (81 * t_B ^ 4 * t₂) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcube_lt : q ^ 3 < (2 * t ^ 4) ^ 3 := by
    have h81 : 81 < 8 * t_B ^ 8 := by
      have h13 : 13 ^ 8 ≤ t_B ^ 8 := Nat.pow_le_pow_left htB13 8
      have hnum : 81 < 8 * 13 ^ 8 := by norm_num
      omega
    have ht_pow : t_B ^ 12 * t₂ ≤ t ^ 12 := by
      rw [ht_eq]
      have h1 : 1 ≤ t₁ ^ 12 * t₂ ^ 11 :=
        Nat.mul_pos (pow_pos ht1_1 12) (pow_pos ht2_1 11)
      calc
        t_B ^ 12 * t₂ = (t_B ^ 12 * t₂) * 1 := (mul_one _).symm
        _ ≤ (t_B ^ 12 * t₂) * (t₁ ^ 12 * t₂ ^ 11) := Nat.mul_le_mul_left _ h1
        _ = (t_B * t₁ * t₂) ^ 12 := by ring
    calc
      q ^ 3 < 81 * (t_B ^ 4 * t₂) := by linarith
      _ < (8 * t_B ^ 8) * (t_B ^ 4 * t₂) :=
          Nat.mul_lt_mul_of_pos_right h81 (Nat.mul_pos (pow_pos (by omega) 4) ht2_1)
      _ = 8 * (t_B ^ 12 * t₂) := by ring
      _ ≤ 8 * t ^ 12 := Nat.mul_le_mul_left 8 ht_pow
      _ = (2 * t ^ 4) ^ 3 := by ring
  by_contra hge
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3) hcube_lt

/-- Subcase 5 (`|S| = 2`, `a₁ ≥ 2`, `a₂ ≥ 2`, branches 5A and 5B with Catch #3):
proves `q < 2 * t ^ 4`. -/
private theorem parity_elim_case5_tpe {q r₁ a₁ r₂ a₂ B t t_B t₁ t₂ : ℕ}
    (hq3 : 3 ≤ q)
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂))
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q) :
    q < 2 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set R₂ : ℕ := r₂ ^ (2 * a₂)
  set sig₁ : ℕ := σ 1 R₁
  set sig₂ : ℕ := σ 1 R₂
  set Δ : ℕ := 2 * B ^ 2 * R₁ * R₂ - t_B * sig₁ * sig₂
  have hΔ_eq : 2 * B ^ 2 * R₁ * R₂ = t_B * sig₁ * sig₂ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom1 : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁)
    rwa [pow_succ'] at h
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂)
    rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
      t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) =
      t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by
    calc
      2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
          t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1)
        = (r₁ - 1) * (r₂ - 1) * (2 * B ^ 2 * R₁ * R₂) +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by ring
      _ = (r₁ - 1) * (r₂ - 1) * (t_B * sig₁ * sig₂ + Δ) +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by rw [hΔ_eq]
      _ = t_B * ((1 + (r₁ - 1) * sig₁) * (1 + (r₂ - 1) * sig₂)) +
            (r₁ - 1) * (r₂ - 1) * Δ := by ring
      _ = t_B * ((r₁ * R₁) * (r₂ * R₂)) + (r₁ - 1) * (r₂ - 1) * Δ := by rw [hgeom1, hgeom2]
      _ = t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) ≠ t_B * r₁ * r₂ := by
    intro heq
    have hod : Odd (t_B * r₁ * r₂) := (htB_od.mul hr1_od).mul hr2_od
    have hev : Even (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) := ⟨B ^ 2 * (r₁ - 1) * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with h5A | h5B
  · -- Branch 5A: Catch #3 — R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂)
    have hR1R2_lt : R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) ≤
          (t_B * r₁ * r₂) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (t_B * r₁ * r₂) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ := by ring
      have h4 : 0 < (r₁ - 1) * (r₂ - 1) * Δ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hΔ_pos
      have hstep : R₁ * R₂ < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by omega
      have hsum_lt : (r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1 < r₁ * R₁ + r₂ * R₂ := by omega
      exact lt_trans hstep (Nat.mul_lt_mul_of_pos_left hsum_lt (by omega))
    rcases le_total (r₁ * R₁) (r₂ * R₂) with hle | hle
    · have hR1_lt : R₁ < 2 * t_B * r₂ := by
        have hmul : R₂ * R₁ < R₂ * (2 * t_B * r₂) := by
          calc
            R₂ * R₁ = R₁ * R₂ := by ring
            _ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₂ * R₂)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₂ * (2 * t_B * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_elim_case5A_step_tpe hq3 hr1_pr hr1_3 hr2_pr ha2_2 htB13 ht1_1 ht2_1
        ht_eq hσ1 hσ2 hR1_lt
    · have hR2_lt : R₂ < 2 * t_B * r₁ := by
        have hmul : R₁ * R₂ < R₁ * (2 * t_B * r₁) := by
          calc
            R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₁ * R₁)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₁ * (2 * t_B * r₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_elim_case5A_step_tpe hq3 hr2_pr hr2_3 hr1_pr ha1_2 htB13 ht2_1 ht1_1
        (by rw [ht_eq]; ring) hσ2 hσ1 hR2_lt
  · -- Branch 5B: t_B * r₁ * r₂ < 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)
    have hR1R2_lt : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * (2 * t * q) := by
      have h1 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) ≤
          (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) :=
        Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ := by ring
      have hpos : 0 < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) :=
        Nat.mul_pos (by omega) (by omega)
      have hstep : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * Δ := by omega
      exact lt_trans hstep
        (Nat.mul_lt_mul_of_pos_left hΔ_lt (Nat.mul_pos (by omega) (by omega)))
    have hsig_lt : sig₁ * sig₂ < 2 * r₁ * r₂ * t * q := by
      have hmul : ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂) <
          ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by
        calc
          ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂)
            = ((r₁ - 1) * sig₁) * ((r₂ - 1) * sig₂) := by ring
          _ < (r₁ * R₁) * (r₂ * R₂) :=
              Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          _ = (r₁ * r₂) * (R₁ * R₂) := by ring
          _ < (r₁ * r₂) * ((r₁ - 1) * (r₂ - 1) * (2 * t * q)) :=
              Nat.mul_lt_mul_of_pos_left hR1R2_lt (Nat.mul_pos hr1_pr.pos hr2_pr.pos)
          _ = ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsig3_lt : (sig₁ * sig₂) ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : (sig₁ * sig₂) ^ 4 < 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r₁ * r₂ * t * q) ^ 4 = 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hr1_4_lt : r₁ ^ 4 < sig₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
          (prime_pow_lt_sigma_tpe hr1_pr (by omega))
      have hr2_4_lt : r₂ ^ 4 < sig₂ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
          (prime_pow_lt_sigma_tpe hr2_pr (by omega))
      have hprod_lt : r₁ ^ 4 * r₂ ^ 4 < sig₁ * sig₂ :=
        Nat.mul_lt_mul_of_lt_of_lt hr1_4_lt hr2_4_lt
      have hmul : (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) := by
        calc
          (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 = (sig₁ * sig₂) ^ 4 := by ring
          _ < (r₁ ^ 4 * r₂ ^ 4) * (16 * t ^ 4 * q ^ 4) := by linarith
          _ < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hprod_lt (by positivity)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_le : q ^ 2 ≤ sig₁ * sig₂ := by
      rw [hσ1, hσ2]
      have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
      have h2 : 1 * q ^ 2 ≤ (t₁ * t₂) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h1
      linarith
    have hq2_lt : q ^ 2 < 16 * t ^ 4 := by
      have hmul : q ^ 4 * q ^ 2 < q ^ 4 * (16 * t ^ 4) := by
        calc
          q ^ 4 * q ^ 2 = (q ^ 2) ^ 3 := by ring
          _ ≤ (sig₁ * sig₂) ^ 3 := Nat.pow_le_pow_left hq2_le 3
          _ < 16 * t ^ 4 * q ^ 4 := hsig3_lt
          _ = q ^ 4 * (16 * t ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq_lt : q ^ 2 < (2 * t ^ 4) ^ 2 := by
      have h16 : 16 < 4 * t ^ 4 := by
        have h13 : 13 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht13 4
        have hnum : 16 < 4 * 13 ^ 4 := by norm_num
        omega
      calc
        q ^ 2 < 16 * t ^ 4 := hq2_lt
        _ < (4 * t ^ 4) * t ^ 4 := Nat.mul_lt_mul_of_pos_right h16 (pow_pos (by omega) 4)
        _ = (2 * t ^ 4) ^ 2 := by ring
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hsq_lt

/-- **[Block 3 — Theorem 4 (Complete 5-subcase parity elimination, pure `ℕ`)]**:
Whenever `P.α = 1`, `q ∈ P.m.primeFactors`, `P.m.factorization q = 1`, `P.p ∣ q ^ 2 + q + 1`,
and `q < P.p`, we have `q < 2 * (σ 1 ((P.m / q) ^ 2) / q ^ 2) ^ 4`. -/
theorem parity_elimination_q_lt_two_t_pow_four {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) (hqp : q < P.p) :
    q < 2 * (σ 1 ((P.m / q) ^ 2) / q ^ 2) ^ 4 := by
  classical
  obtain ⟨hm_eq, hm'_pos, _, _, hω_m', hpk, hk1, hk_od, _, _, hσm'_eq, ht3, ht_od,
    hσm'_lt, h2m'2, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq_mem he1 hp_dvd
  set m' : ℕ := P.m / q
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q ^ 2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_od : Odd q := by
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
    exact odd_of_dvd_odd_tpe hodd hq_dvd_n
  have hq3 : 3 ≤ q := by
    have := hq_pr.two_le
    have := Nat.odd_iff.mp hq_od
    omega
  -- Trivial case: q ∣ t
  by_cases hq_dvd_t : q ∣ t
  · have hq_le_t : q ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
    have ht_lt : t < 2 * t ^ 4 := by
      have ht4 : t ≤ t ^ 4 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 4)
      omega
    exact lt_of_le_of_lt hq_le_t ht_lt
  -- Main case: ¬ (q ∣ t)
  have hk_le : k ≤ q - 2 := by
    have hp_od : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hqp2 : q + 2 ≤ P.p := by
      have := Nat.odd_iff.mp hq_od
      have := Nat.odd_iff.mp hp_od
      omega
    have hk_lt_q : k < q := by
      by_contra hge
      have hq_le_k : q ≤ k := by omega
      have hprod : (q + 2) * q ≤ P.p * k := Nat.mul_le_mul hqp2 hq_le_k
      have h1 : (q + 2) * q = q ^ 2 + 2 * q := by ring
      omega
    have := Nat.odd_iff.mp hk_od
    have := Nat.odd_iff.mp hq_od
    omega
  have h2m'2_upper : 2 * m' ^ 2 < σ 1 (m' ^ 2) + 2 * t * q := by
    have h1 : 2 * m' ^ 2 = t * (q ^ 2 + q + 1 + k) := by
      calc
        2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
        _ = t * (P.p * k + k) := by ring
        _ = t * (q ^ 2 + q + 1 + k) := by rw [hpk]
    have h2 : q ^ 2 + q + 1 + k < q ^ 2 + 2 * q := by omega
    calc
      2 * m' ^ 2 = t * (q ^ 2 + q + 1 + k) := h1
      _ < t * (q ^ 2 + 2 * q) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = t * q ^ 2 + 2 * t * q := by ring
      _ = σ 1 (m' ^ 2) + 2 * t * q := by rw [hσm'_eq]
  -- Define the set S of prime factors of m' whose σ-component is divisible by q
  set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'2_prod : σ 1 (m' ^ 2) =
      ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm'_pos.ne'),
      Nat.primeFactors_pow m' (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hS_nonempty : S.Nonempty := by
    have hq_dvd_prod : q ∣ ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
      rw [← hm'2_prod, hσm'_eq]
      exact ⟨t * q, by ring⟩
    obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod_tpe m'.primeFactors _ hq_pr hq_dvd_prod
    exact ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hqr⟩⟩
  have hS_card_le2 : S.card ≤ 2 := by
    have hq_card_dvd : q ^ S.card ∣ σ 1 (m' ^ 2) := by
      have h1 : (∏ _r ∈ S, q) ∣ ∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r)) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
      have h2 : (∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r))) ∣
          ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
        ⟨∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)), by
          rw [mul_comm, Finset.prod_sdiff hS_sub]⟩
      rw [Finset.prod_const] at h1
      rw [hm'2_prod]
      exact dvd_trans h1 h2
    have hcop_qt : Nat.Coprime (q ^ S.card) t :=
      (hq_pr.coprime_iff_not_dvd.mpr hq_dvd_t).pow_left S.card
    have hq_dvd_q2 : q ^ S.card ∣ q ^ 2 :=
      hcop_qt.dvd_of_dvd_mul_left (hσm'_eq ▸ hq_card_dvd)
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp hq_dvd_q2
  -- Split m' = B * C along m'.primeFactors \ S and S
  set B : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
  set C : ℕ := ∏ r ∈ S, r ^ m'.factorization r
  have hm'_BC : m' = B * C := by
    dsimp only [B, C]
    rw [Finset.prod_sdiff hS_sub]
    have hself := Nat.prod_factorization_pow_eq_self hm'_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact hself.symm
  have hpr_all : ∀ r ∈ m'.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have h1 : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' q
      exact dvd_mul_of_dvd_right (dvd_pow h1 (by decide)) _
    have hr_od : Odd r := odd_of_dvd_odd_tpe hodd hr_dvd_n
    have hr3 : 3 ≤ r := by
      have := hr_pr.two_le
      have := Nat.odd_iff.mp hr_od
      omega
    have hfa : 1 ≤ m'.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
    exact ⟨hr_pr, hr_od, hr3, hfa⟩
  have hcop_BC : Nat.Coprime B C :=
    coprime_prod_prime_pow_tpe (m'.primeFactors \ S) S _ _ Finset.sdiff_disjoint
      (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
      (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
  have hB_pos : 0 < B :=
    Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (Finset.mem_sdiff.mp hr).1).1.pos _
  have hB3 : 3 ≤ B := by
    have hcard_sdiff : (m'.primeFactors \ S).card = omega m' - S.card := by
      unfold omega
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
    have hne_sdiff : (m'.primeFactors \ S).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨b, hb_mem⟩ := hne_sdiff
    have hb_in : b ∈ m'.primeFactors := (Finset.mem_sdiff.mp hb_mem).1
    obtain ⟨hb_pr, _, hb3, hb_e⟩ := hpr_all b hb_in
    have hb_dvd_B : b ∣ B := by
      have h1 : b ∣ b ^ m'.factorization b := dvd_pow_self b (by omega)
      exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hb_mem)
    exact le_trans hb3 (Nat.le_of_dvd hB_pos hb_dvd_B)
  set t_B : ℕ := σ 1 (B ^ 2)
  have htB13 : 13 ≤ t_B := thirteen_le_sigma_sq_of_three_le_tpe hB3
  have hσm'_BC : σ 1 (m' ^ 2) = t_B * σ 1 (C ^ 2) := by
    have hm'2_BC : m' ^ 2 = B ^ 2 * C ^ 2 := by rw [hm'_BC]; ring
    rw [hm'2_BC, isMultiplicative_sigma.map_mul_of_coprime (hcop_BC.pow 2 2)]
  have htB_od : Odd t_B := by
    have hσm'_od : Odd (σ 1 (m' ^ 2)) := by
      rw [hσm'_eq]
      exact ht_od.mul (hq_od.pow)
    exact odd_of_dvd_odd_tpe hσm'_od ⟨σ 1 (C ^ 2), hσm'_BC⟩
  have htB_lt : t_B < 2 * B ^ 2 := by
    have hC2_pos : 0 < C ^ 2 :=
      pow_pos (Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (hS_sub hr)).1.pos _) 2
    have hC2_le : C ^ 2 ≤ σ 1 (C ^ 2) := by
      rw [sigma_one_apply]
      have hmem : C ^ 2 ∈ (C ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hC2_pos.ne'⟩
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hmem
    have hmul : C ^ 2 * t_B < C ^ 2 * (2 * B ^ 2) := by
      calc
        C ^ 2 * t_B = t_B * C ^ 2 := by ring
        _ ≤ t_B * σ 1 (C ^ 2) := Nat.mul_le_mul_left t_B hC2_le
        _ = σ 1 (m' ^ 2) := hσm'_BC.symm
        _ < 2 * m' ^ 2 := hσm'_lt
        _ = C ^ 2 * (2 * B ^ 2) := by rw [hm'_BC]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcop_q_tB : Nat.Coprime q t_B := by
    have hB2_eq : B ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
      dsimp only [B]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, mul_comm]
    have htB_prod : t_B = ∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)) := by
      dsimp only [t_B]
      rw [hB2_eq]
      exact sigma_one_prod_prime_pow_tpe (m'.primeFactors \ S) _
        (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
    rw [htB_prod]
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_in : r ∈ m'.primeFactors := (Finset.mem_sdiff.mp hr).1
    have hr_notS : r ∉ S := (Finset.mem_sdiff.mp hr).2
    have hndvd : ¬ (q ∣ σ 1 (r ^ (2 * m'.factorization r))) := fun hdiv ↦
      hr_notS (Finset.mem_filter.mpr ⟨hr_in, hdiv⟩)
    exact hq_pr.coprime_iff_not_dvd.mpr hndvd
  -- Case split on S.card = 1 vs S.card = 2
  have hS_cases : S.card = 1 ∨ S.card = 2 := by
    have hpos : 0 < S.card := hS_nonempty.card_pos
    omega
  rcases hS_cases with hcard1 | hcard2
  · obtain ⟨r, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hr_S : r ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self r
    obtain ⟨hr_pr, hr_od, hr3, ha1⟩ := hpr_all r (hS_sub hr_S)
    set a : ℕ := m'.factorization r
    have hC_eq : C = r ^ a := by
      dsimp only [C, a]
      rw [hS_eq, Finset.prod_singleton]
    have hC2_eq : C ^ 2 = r ^ (2 * a) := by
      rw [hC_eq, ← pow_mul, mul_comm]
    have hq2_dvd_σC : q ^ 2 ∣ σ 1 (r ^ (2 * a)) := by
      have h1 : q ^ 2 ∣ t_B * σ 1 (r ^ (2 * a)) := ⟨t, by rw [← hC2_eq, ← hσm'_BC, hσm'_eq]; ring⟩
      exact (hcop_q_tB.pow_left 2).dvd_of_dvd_mul_left h1
    set t_C : ℕ := σ 1 (r ^ (2 * a)) / q ^ 2
    have hσr_eq : σ 1 (r ^ (2 * a)) = t_C * q ^ 2 := (Nat.div_mul_cancel hq2_dvd_σC).symm
    have ht_eq : t = t_B * t_C := by
      have hmul : q ^ 2 * t = q ^ 2 * (t_B * t_C) := by
        calc
          q ^ 2 * t = t * q ^ 2 := by ring
          _ = σ 1 (m' ^ 2) := hσm'_eq.symm
          _ = t_B * σ 1 (r ^ (2 * a)) := by rw [hσm'_BC, hC2_eq]
          _ = t_B * (t_C * q ^ 2) := by rw [hσr_eq]
          _ = q ^ 2 * (t_B * t_C) := by ring
      exact Nat.mul_left_cancel (pow_pos hq_pr.pos 2) hmul
    have htC1 : 1 ≤ t_C := by
      rcases Nat.eq_zero_or_pos t_C with h0 | hpos
      · rw [h0, mul_zero] at ht_eq; omega
      · exact hpos
    have hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a) := by
      have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [← h1, ← hC2_eq, ← hσm'_BC]
      exact hσm'_lt
    have hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q := by
      have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [← h1, ← hC2_eq, ← hσm'_BC]
      exact h2m'2_upper
    by_cases ha_ge2 : 2 ≤ a
    · exact parity_elim_case2_tpe hq3 hr_pr hr_od hr3 ha_ge2 htB13 htB_od htC1 ht_eq
        hσr_eq hmaster_gt hmaster_lt
    · have ha_eq1 : a = 1 := by omega
      have hσ2 : σ 1 (r ^ (2 * a)) = r ^ 2 + r + 1 := by
        rw [ha_eq1, mul_one]
        exact sigma_prime_pow_two_eq_tpe hr_pr
      rw [hσ2] at hσr_eq hmaster_lt
      rw [ha_eq1, mul_one] at hmaster_lt
      exact parity_elim_case1_tpe hq3 hr3 htB13 htC1 ht_eq htB_lt hσr_eq hmaster_lt
  · obtain ⟨r₁, r₂, hr_ne, hS_eq⟩ := Finset.card_eq_two.mp hcard2
    have hr1_S : r₁ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self r₁ {r₂}
    have hr2_S : r₂ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
    obtain ⟨hr1_pr, hr1_od, hr1_3, ha1_1⟩ := hpr_all r₁ (hS_sub hr1_S)
    obtain ⟨hr2_pr, hr2_od, hr2_3, ha2_1⟩ := hpr_all r₂ (hS_sub hr2_S)
    set a₁ : ℕ := m'.factorization r₁
    set a₂ : ℕ := m'.factorization r₂
    have hC_eq : C = r₁ ^ a₁ * r₂ ^ a₂ := by
      dsimp only [C, a₁, a₂]
      rw [hS_eq, Finset.prod_pair hr_ne]
    have hC2_eq : C ^ 2 = r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      rw [hC_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm a₁ 2, mul_comm a₂ 2]
    have hcop_r1r2 : Nat.Coprime (r₁ ^ (2 * a₁)) (r₂ ^ (2 * a₂)) :=
      ((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow (2 * a₁) (2 * a₂)
    have hσC_eq : σ 1 (C ^ 2) = σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by
      rw [hC2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_r1r2]
    have hq_dvd_σ1 : q ∣ σ 1 (r₁ ^ (2 * a₁)) := (Finset.mem_filter.mp hr1_S).2
    have hq_dvd_σ2 : q ∣ σ 1 (r₂ ^ (2 * a₂)) := (Finset.mem_filter.mp hr2_S).2
    set t₁ : ℕ := σ 1 (r₁ ^ (2 * a₁)) / q
    set t₂ : ℕ := σ 1 (r₂ ^ (2 * a₂)) / q
    have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q := (Nat.div_mul_cancel hq_dvd_σ1).symm
    have hσ2_eq : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q := (Nat.div_mul_cancel hq_dvd_σ2).symm
    have ht_eq : t = t_B * t₁ * t₂ := by
      have hmul : q ^ 2 * t = q ^ 2 * (t_B * t₁ * t₂) := by
        calc
          q ^ 2 * t = t * q ^ 2 := by ring
          _ = σ 1 (m' ^ 2) := hσm'_eq.symm
          _ = t_B * (σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) := by rw [hσm'_BC, hσC_eq]
          _ = t_B * ((t₁ * q) * (t₂ * q)) := by rw [hσ1_eq, hσ2_eq]
          _ = q ^ 2 * (t_B * t₁ * t₂) := by ring
      exact Nat.mul_left_cancel (pow_pos hq_pr.pos 2) hmul
    have ht1_1 : 1 ≤ t₁ := by
      rcases Nat.eq_zero_or_pos t₁ with h0 | hpos
      · rw [h0, mul_zero, zero_mul] at ht_eq; omega
      · exact hpos
    have ht2_1 : 1 ≤ t₂ := by
      rcases Nat.eq_zero_or_pos t₂ with h0 | hpos
      · rw [h0, mul_zero] at ht_eq; omega
      · exact hpos
    have hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
        2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      have hlhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
        rw [hσm'_BC, hσC_eq]; ring
      have hrhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
        rw [hm'_BC, mul_pow, hC2_eq]; ring
      rw [hlhs, hrhs]
      exact hσm'_lt
    have hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
        t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q := by
      have hlhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
        rw [hm'_BC, mul_pow, hC2_eq]; ring
      have hrhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
        rw [hσm'_BC, hσC_eq]; ring
      rw [hlhs, hrhs]
      exact h2m'2_upper
    by_cases ha1_ge2 : 2 ≤ a₁ <;> by_cases ha2_ge2 : 2 ≤ a₂
    · exact parity_elim_case5_tpe hq3 hr1_pr hr1_od hr1_3 ha1_ge2 hr2_pr hr2_od hr2_3 ha2_ge2
        htB13 htB_od ht1_1 ht2_1 ht_eq hσ1_eq hσ2_eq hmaster_gt hmaster_lt
    · have ha2_eq1 : a₂ = 1 := by omega
      have hσr2 : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]
        exact sigma_prime_pow_two_eq_tpe hr2_pr
      rw [hσr2] at hσ2_eq hmaster_gt hmaster_lt
      rw [ha2_eq1, mul_one] at hmaster_gt hmaster_lt
      exact parity_elim_case4_tpe hq3 hr1_pr hr1_od hr1_3 ha1_ge2 hr2_3 htB13 htB_od
        ht1_1 ht2_1 ht_eq hσ1_eq hσ2_eq hmaster_gt hmaster_lt
    · have ha1_eq1 : a₁ = 1 := by omega
      have hσr1 : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]
        exact sigma_prime_pow_two_eq_tpe hr1_pr
      rw [hσr1] at hσ1_eq hmaster_gt hmaster_lt
      rw [ha1_eq1, mul_one] at hmaster_gt hmaster_lt
      have hgt' : t_B * σ 1 (r₂ ^ (2 * a₂)) * (r₁ ^ 2 + r₁ + 1) <
          2 * B ^ 2 * r₂ ^ (2 * a₂) * r₁ ^ 2 := by linarith
      have hlt' : 2 * B ^ 2 * r₂ ^ (2 * a₂) * r₁ ^ 2 <
          t_B * σ 1 (r₂ ^ (2 * a₂)) * (r₁ ^ 2 + r₁ + 1) + 2 * t * q := by linarith
      exact parity_elim_case4_tpe hq3 hr2_pr hr2_od hr2_3 ha2_ge2 hr1_3 htB13 htB_od
        ht2_1 ht1_1 (by rw [ht_eq]; ring) hσ2_eq hσ1_eq hgt' hlt'
    · have ha1_eq1 : a₁ = 1 := by omega
      have ha2_eq1 : a₂ = 1 := by omega
      have hσr1 : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_tpe hr1_pr
      have hσr2 : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_tpe hr2_pr
      rw [hσr1] at hσ1_eq hmaster_lt
      rw [hσr2] at hσ2_eq hmaster_lt
      rw [ha1_eq1, ha2_eq1, mul_one] at hmaster_lt
      rcases lt_or_gt_of_ne hr_ne with hr12 | hr21
      · exact parity_elim_case3_ordered_tpe hq3 hr1_3 hr1_od hr2_od hr12 htB13 ht1_1 ht2_1
          ht_eq htB_lt hσ1_eq hσ2_eq hmaster_lt
      · have hlt' : 2 * B ^ 2 * r₂ ^ 2 * r₁ ^ 2 <
            t_B * (r₂ ^ 2 + r₂ + 1) * (r₁ ^ 2 + r₁ + 1) + 2 * t * q := by linarith
        exact parity_elim_case3_ordered_tpe hq3 hr2_3 hr2_od hr1_od hr21 htB13 ht2_1 ht1_1
          (by rw [ht_eq]; ring) htB_lt hσ2_eq hσ1_eq hlt'

/-! ### Block 4 — Squarefree generator bounds (`alpha_one_sqfree_gen_bounds`) -/

/-- **[Block 4 — Theorem 5 (Squarefree Euler generator bounds)]**:
Whenever `P.α = 1`, `q ∈ P.m.primeFactors`, `P.m.factorization q = 1`, `P.p ∣ q ^ 2 + q + 1`,
and `q < P.p`, setting `k := (q ^ 2 + q + 1) / P.p` we have:
- `k ^ 4 * P.p ^ 8 * q ^ 9 < 32 * n ^ 4`;
- `9 * (P.p * q) ^ 25 < 13 * 2 ^ 15 * n ^ 12` and `(P.p * q) ^ 25 < 2 ^ 25 * n ^ 12`;
- `P.p ^ 25 < 2 * 3 ^ 9 * n ^ 8` and `P.p ^ 25 < 2 ^ 25 * n ^ 8`. -/
theorem alpha_one_sqfree_gen_bounds {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) (hqp : q < P.p) :
    let k := (q ^ 2 + q + 1) / P.p
    k ^ 4 * P.p ^ 8 * q ^ 9 < 32 * n ^ 4 ∧
    9 * (P.p * q) ^ 25 < 13 * 2 ^ 15 * n ^ 12 ∧
    (P.p * q) ^ 25 < 2 ^ 25 * n ^ 12 ∧
    P.p ^ 25 < 2 * 3 ^ 9 * n ^ 8 ∧
    P.p ^ 25 < 2 ^ 25 * n ^ 8 := by
  intro k
  obtain ⟨_, _, _, _, _, hpk, hk1, _, _, _, _, ht3, _, _, _, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq_mem he1 hp_dvd
  set t : ℕ := σ 1 ((P.m / q) ^ 2) / q ^ 2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_od : Odd q := by
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
    exact odd_of_dvd_odd_tpe hodd hq_dvd_n
  have hq3 : 3 ≤ q := by
    have := hq_pr.two_le
    have := Nat.odd_iff.mp hq_od
    omega
  have hq_lt_2t4 : q < 2 * t ^ 4 :=
    parity_elimination_q_lt_two_t_pow_four hodd hperf P hα1 hq_mem he1 hp_dvd hqp
  -- 1. k ^ 4 * P.p ^ 8 * q ^ 9 < 32 * n ^ 4
  have h2n_gt : k * t * P.p ^ 2 * q ^ 2 < 2 * n := by
    rw [h2n, ← hpk]
    have hpos : 0 < q ^ 2 * (P.p * k) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega)
    calc
      k * t * P.p ^ 2 * q ^ 2 = (q ^ 2 * (P.p * k) * t) * P.p := by ring
      _ < (q ^ 2 * (P.p * k) * t) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
  have h4_bound : k ^ 4 * P.p ^ 8 * q ^ 9 < 32 * n ^ 4 := by
    have hpow4 : k ^ 4 * t ^ 4 * P.p ^ 8 * q ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (k * t * P.p ^ 2 * q ^ 2) ^ 4 = k ^ 4 * t ^ 4 * P.p ^ 8 * q ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hpos_fac : 0 < k ^ 4 * P.p ^ 8 * q ^ 8 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hk1 4) (pow_pos P.hp_prime.pos 8)) (pow_pos hq_pr.pos 8)
    calc
      k ^ 4 * P.p ^ 8 * q ^ 9 = (k ^ 4 * P.p ^ 8 * q ^ 8) * q := by ring
      _ < (k ^ 4 * P.p ^ 8 * q ^ 8) * (2 * t ^ 4) := Nat.mul_lt_mul_of_pos_left hq_lt_2t4 hpos_fac
      _ = 2 * (k ^ 4 * t ^ 4 * P.p ^ 8 * q ^ 8) := by ring
      _ < 2 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
      _ = 32 * n ^ 4 := by ring
  -- 2. 9 * (P.p * q) ^ 25 < 13 * 2 ^ 15 * n ^ 12 and (P.p * q) ^ 25 < 2 ^ 25 * n ^ 12
  have h9pq25 : 9 * (P.p * q) ^ 25 < 13 * 2 ^ 15 * n ^ 12 := by
    have hcube : k ^ 12 * P.p ^ 24 * q ^ 27 < 2 ^ 15 * n ^ 12 := by
      have h := Nat.pow_lt_pow_left h4_bound (by decide : 3 ≠ 0)
      have hlhs : (k ^ 4 * P.p ^ 8 * q ^ 9) ^ 3 = k ^ 12 * P.p ^ 24 * q ^ 27 := by ring
      have hrhs : (32 * n ^ 4) ^ 3 = 2 ^ 15 * n ^ 12 := by ring
      rwa [hlhs, hrhs] at h
    have h9p_le : 9 * P.p ≤ 13 * k ^ 12 * q ^ 2 := by
      have h9q : 9 * (q ^ 2 + q + 1) ≤ 13 * q ^ 2 := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hq3
        have hid : 9 * ((3 + x) ^ 2 + (3 + x) + 1) + (4 * x ^ 2 + 15 * x) =
            13 * (3 + x) ^ 2 := by ring
        omega
      have hp_le : P.p ≤ q ^ 2 + q + 1 := by
        rw [← hpk]
        simpa only [mul_one] using Nat.mul_le_mul_left P.p hk1
      have hk12 : 1 ≤ k ^ 12 := one_le_pow₀ hk1
      calc
        9 * P.p ≤ 9 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 9 hp_le
        _ ≤ 13 * q ^ 2 := h9q
        _ = 13 * 1 * q ^ 2 := by ring
        _ ≤ 13 * k ^ 12 * q ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13 hk12)
    calc
      9 * (P.p * q) ^ 25 = (9 * P.p) * (P.p ^ 24 * q ^ 25) := by ring
      _ ≤ (13 * k ^ 12 * q ^ 2) * (P.p ^ 24 * q ^ 25) := Nat.mul_le_mul_right _ h9p_le
      _ = 13 * (k ^ 12 * P.p ^ 24 * q ^ 27) := by ring
      _ < 13 * (2 ^ 15 * n ^ 12) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ = 13 * 2 ^ 15 * n ^ 12 := by ring
  have hpq25 : (P.p * q) ^ 25 < 2 ^ 25 * n ^ 12 :=
    pow_lift_two_bound_mul hperf.2 (by decide) h9pq25 (by norm_num) (by decide)
  -- 3. P.p ^ 25 < 2 * 3 ^ 9 * n ^ 8 and P.p ^ 25 < 2 ^ 25 * n ^ 8
  have hp25_sharp : P.p ^ 25 < 2 * 3 ^ 9 * n ^ 8 := by
    have hsq : k ^ 8 * P.p ^ 16 * q ^ 18 < 2 ^ 10 * n ^ 8 := by
      have h := Nat.pow_lt_pow_left h4_bound (by decide : 2 ≠ 0)
      have hlhs : (k ^ 4 * P.p ^ 8 * q ^ 9) ^ 2 = k ^ 8 * P.p ^ 16 * q ^ 18 := by ring
      have hrhs : (32 * n ^ 4) ^ 2 = 2 ^ 10 * n ^ 8 := by ring
      rwa [hlhs, hrhs] at h
    have h2pk_lt : 2 * (P.p * k) < 3 * q ^ 2 := by
      rw [hpk]
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hq3
      have hid : 2 * ((3 + x) ^ 2 + (3 + x) + 1) + (x ^ 2 + 4 * x + 1) =
          3 * (3 + x) ^ 2 := by ring
      omega
    have h9 : 2 ^ 9 * P.p ^ 9 * k ^ 9 < 3 ^ 9 * q ^ 18 := by
      have h := Nat.pow_lt_pow_left h2pk_lt (by decide : 9 ≠ 0)
      have hlhs : (2 * (P.p * k)) ^ 9 = 2 ^ 9 * P.p ^ 9 * k ^ 9 := by ring
      have hrhs : (3 * q ^ 2) ^ 9 = 3 ^ 9 * q ^ 18 := by ring
      rwa [hlhs, hrhs] at h
    have hk17 : 1 ≤ k ^ 17 := one_le_pow₀ hk1
    have hpos_fac : 0 < k ^ 8 * P.p ^ 16 :=
      Nat.mul_pos (pow_pos hk1 8) (pow_pos P.hp_prime.pos 16)
    have hmul : 2 ^ 9 * P.p ^ 25 < 2 ^ 9 * (2 * 3 ^ 9 * n ^ 8) := by
      calc
        2 ^ 9 * P.p ^ 25 = 1 * (2 ^ 9 * P.p ^ 25) := (one_mul _).symm
        _ ≤ k ^ 17 * (2 ^ 9 * P.p ^ 25) := Nat.mul_le_mul_right _ hk17
        _ = (k ^ 8 * P.p ^ 16) * (2 ^ 9 * P.p ^ 9 * k ^ 9) := by ring
        _ < (k ^ 8 * P.p ^ 16) * (3 ^ 9 * q ^ 18) := Nat.mul_lt_mul_of_pos_left h9 hpos_fac
        _ = 3 ^ 9 * (k ^ 8 * P.p ^ 16 * q ^ 18) := by ring
        _ < 3 ^ 9 * (2 ^ 10 * n ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 2 ^ 9 * (2 * 3 ^ 9 * n ^ 8) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp25 : P.p ^ 25 < 2 ^ 25 * n ^ 8 := by
    have hconst : 2 * 3 ^ 9 < 2 ^ 25 := by norm_num
    exact lt_trans hp25_sharp (Nat.mul_lt_mul_of_pos_right hconst (pow_pos hperf.2 8))
  exact ⟨h4_bound, h9pq25, hpq25, hp25_sharp, hp25⟩

end Strategy.Proofs
