module

public import Strategy.Proofs.TopTwoPrimes
public import Strategy.Proofs.TopThreePrimes
public import Strategy.Proofs.SecondPrimeFourTwentyFirsts
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Dawn World Records on `P₁ P₂` (`6/13`), `P₁ P₂ P₃` (`13/24`, `4/7`), & `P₃` Depth-1 (`4/27`)

Establishes unconditionally and purely over `ℕ` (zero `ℝ`, zero `sorry`, zero `axiom`,
zero `admit`, zero `unsafe`, zero `native_decide`, zero new global `instance` [`IMP-06`]):

1. **Block 1 — Global Unconditional `6/13` World Record on `P₁(n) * P₂(n)`**:
   - `subcase_4b_refined_bounds_dawn`: refined Subcase 4B (`g ≥ 1` gives `4/9`; `g = 0` proves
     `f ≤ 2 e - 1`, `q ^ (2 e - f) < 2 M ^ 2`, and `3 f ≤ 4 e + 2`, splitting `e = 2` (`6/13`),
     `e = 3` (`9/20`), and `4 ≤ e` (`11/24`), plus `(p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13`
     or `(p * r * q) ^ 2 < 4 * n`).
   - `odd_perfect_top_two_primes_prod_six_thirteenths_unconditional`:
     `(P₁(n) * P₂(n)) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12` and
     `(P₁(n) * P₂(n)) ^ 13 < 38095 * n ^ 6` (`6/13 ≈ 0.46154 < 12/25 = 0.48000`).
2. **Block 2A — Fast Zero-`S`-Splitting World Record on `P₁(n) * P₂(n) * P₃(n)` (`15/26`)**:
   - `odd_perfect_top_three_primes_prod_fifteen_twenty_sixths_unconditional`:
     `(P₁(n) * P₂(n) * P₃(n)) ^ 26 < 2 ^ 26 * n ^ 15` (pure `n ≥ 1`, `< 29/50 = 0.58000`).
3. **Block 3 — Bug-Free `P₃(n)` `4/27` Depth-1 Engine & Exact `q² ∣ σ(A)` Residual Isolation**:
   - `third_prime_four_twenty_sevenths_depth1_and_isolation`: proves
     `P₃(n) ^ 27 < 12500 * n ^ 4` (`4/27 ≈ 0.14815 < 2/13`) across ALL unconditional cases
     except the explicitly isolated `q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 (b₀ ^ 2))` pocket, together
     with the two elementary obstructions inside `q ^ 2 ∣ σ 1 A`.
4. **Block 2B — Deep `|S| = 2` Global World Records on `P₁(n) * P₂(n) * P₃(n)` (`13/24`, `6/11`, `5/9`, `4/7`)**:
   - `odd_perfect_top_three_primes_prod_thirteen_twenty_fourths_unconditional`:
     `(P₁ P₂ P₃) ^ 24 < 2 ^ 64 * n ^ 13` (and `< 2 ^ 69 * n ^ 13`),
     `(P₁ P₂ P₃) ^ 11 < 2 ^ 32 * n ^ 6`, `(P₁ P₂ P₃) ^ 9 < 2 ^ 26 * n ^ 5`, and
     `(P₁ P₂ P₃) ^ 7 < 2 ^ 7 * n ^ 4` (via `10 ^ 17 ≤ n`).
5. **Block 4 — Descartes' Spoof Anti-Spoof Filter & Master Synthesis**:
   - `descartesSpoof_top_primes_dawn_filter` and
     `odd_perfect_top_primes_unconditional_dawn_master`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Pure-`ℕ` Arithmetic & Structural Helpers (`_dawn`) -/

private theorem m_pos_dawn {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_dawn {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_dawn {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_prime_ge_of_gt_dawn {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a + 2 ≤ b := by
  have := Nat.odd_iff.mp ha
  have := Nat.odd_iff.mp hb
  omega

private theorem prime_pow_lt_sigma_dawn {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_one_eq_dawn {q : ℕ} (hq : q.Prime) :
    σ 1 q = q + 1 := by
  rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, add_comm]

private theorem sigma_prime_pow_two_eq_dawn {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem two_mul_quad_lt_three_sq_dawn {x : ℕ} (hx : 3 ≤ x) :
    2 * (x ^ 2 + x + 1) < 3 * x ^ 2 := by
  have h1 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  rw [sq]; omega

private theorem two_mul_sigma_lt_three_mul_dawn {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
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

private theorem sigma_m_sq_eq_pow_mul_index_dawn {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem p_plus_one_mul_d_eq_two_m_sq_dawn {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    P.index * (P.p + 1) = 2 * P.m ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  rw [h]
  ring

private theorem two_mul_n_eq_p_p1_index_dawn {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    2 * n = P.p * (P.p + 1) * P.index := by
  calc
    2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
    _ = P.p * (2 * P.m ^ 2) := by rw [hα1, pow_one]; ring
    _ = P.p * (P.index * (P.p + 1)) := by rw [← p_plus_one_mul_d_eq_two_m_sq_dawn P hα1]
    _ = P.p * (P.p + 1) * P.index := by ring

private theorem non_euler_mem_m_dawn {n r : ℕ} (P : OddPerfectParams n)
    (hr : r ∈ n.primeFactors) (hrp : r ≠ P.p) :
    r ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization r := by
  have hpf := (omega_and_radical_eq_of_params n P).1
  rw [hpf, Finset.mem_insert] at hr
  have hr_m : r ∈ P.m.primeFactors := hr.resolve_left hrp
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have he1 : 1 ≤ P.m.factorization r :=
    (hr_pr.dvd_iff_one_le_factorization (m_pos_dawn P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  exact ⟨hr_m, he1⟩

private theorem list_getD_eq_getElem_dawn :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_dawn t i d (Nat.lt_of_succ_lt_succ hi)

/-- Maximality of `P₁(n)` and `P₂(n)` among all prime factors of `n` whenever `2 ≤ omega n`. -/
private theorem primeFactors_le_top_two_dawn {n : ℕ} (hω2 : 2 ≤ omega n) :
    (∀ r ∈ n.primeFactors, r ≤ nthLargestPrimeFactor n 1) ∧
    (∀ r ∈ n.primeFactors, r ≠ nthLargestPrimeFactor n 1 → r ≤ nthLargestPrimeFactor n 2) := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact list_getD_eq_getElem_dawn L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact list_getD_eq_getElem_dawn L 1 0 h1
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  constructor
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hr)
    rw [hP1]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact hge 0 i h0 hi hipos
  · intro r hr hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hr)
    rw [hP2]
    rcases i with _ | i
    · rw [hP1] at hne; exact absurd rfl hne
    · rcases i with _ | j
      · exact le_rfl
      · exact hge 1 (j + 2) h1 hi (by omega)

/-- General pure-`ℕ` exponent lifting with explicit target constant `C`:
from `c_num * a ^ r < c_den * n ^ s`, `1 ≤ n`, `1 ≤ E`, `s * E ≤ F * r`, and
`c_den ^ E ≤ C ^ r * c_num ^ E`, deduce `a ^ E < C * n ^ F`. -/
private theorem pow_lift_general_dawn {a n c_num c_den r s E F C : ℕ}
    (hn : 1 ≤ n) (hE : 1 ≤ E)
    (hbound : c_num * a ^ r < c_den * n ^ s)
    (hconst : c_den ^ E ≤ C ^ r * c_num ^ E) (hexp : s * E ≤ F * r) :
    a ^ E < C * n ^ F := by
  have hpow : (c_num * a ^ r) ^ E < (c_den * n ^ s) ^ E :=
    Nat.pow_lt_pow_left hbound (by omega)
  have hmul : c_num ^ E * (a ^ E) ^ r < c_num ^ E * (C * n ^ F) ^ r := by
    calc
      c_num ^ E * (a ^ E) ^ r = (c_num * a ^ r) ^ E := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm E r]
      _ < (c_den * n ^ s) ^ E := hpow
      _ = c_den ^ E * n ^ (s * E) := by rw [mul_pow, ← pow_mul]
      _ ≤ (C ^ r * c_num ^ E) * n ^ (F * r) :=
          Nat.mul_le_mul hconst (Nat.pow_le_pow_right hn hexp)
      _ = c_num ^ E * (C * n ^ F) ^ r := by rw [mul_pow, ← pow_mul]; ring
  have hlt : (a ^ E) ^ r < (C * n ^ F) ^ r := Nat.lt_of_mul_lt_mul_left hmul
  by_contra hle
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) r) hlt

/-- Convert `a ^ 13 < 2 ^ 13 * n ^ 6` into the sharper `26`-th and `13`-th power forms
`a ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧ a ^ 13 < 38095 * n ^ 6`. -/
private theorem top_two_world_of_pow_13_two_dawn {a n : ℕ}
    (h13 : a ^ 13 < 2 ^ 13 * n ^ 6) :
    a ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧ a ^ 13 < 38095 * n ^ 6 := by
  have hsq : a ^ 26 < 2 ^ 26 * n ^ 12 := by
    have h := Nat.pow_lt_pow_left h13 (by decide : 2 ≠ 0)
    have hlhs : (a ^ 13) ^ 2 = a ^ 26 := by ring
    have hrhs : (2 ^ 13 * n ^ 6) ^ 2 = 2 ^ 26 * n ^ 12 := by ring
    rwa [hlhs, hrhs] at h
  have h26 : a ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 :=
    lt_of_lt_of_le hsq (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 26 ≤ 2 ^ 13 * 3 ^ 11))
  have h13' : a ^ 13 < 38095 * n ^ 6 :=
    lt_of_lt_of_le h13 (Nat.mul_le_mul_right _ (by decide : 2 ^ 13 ≤ 38095))
  exact ⟨h26, h13'⟩

private theorem lcm_bound_of_prime_pow_and_lt_dawn {a b : ℕ} (ha : a.Prime) (hb : b < a ^ 2)
    (hb_pos : 0 < b) :
    a * b ≤ Nat.lcm (a ^ 2) b := by
  set g := Nat.gcd (a ^ 2) b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (a ^ 2) hb_pos
  have hg_le_b : g ≤ b := Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right (a ^ 2) b)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow ha).mp (Nat.gcd_dvd_left (a ^ 2) b)
  have hj_lt2 : j < 2 := by
    by_contra hge2
    have hj2 : j = 2 := by omega
    rw [hj2] at hj_eq
    omega
  have hg_le_a : g ≤ a := by
    have hj1 : j = 0 ∨ j = 1 := by omega
    rcases hj1 with rfl | rfl
    · dsimp only [g]; rw [hj_eq, pow_zero]; exact ha.one_le
    · dsimp only [g]; rw [hj_eq, pow_one]
  have hmul : g * (a * b) ≤ g * Nat.lcm (a ^ 2) b := by
    calc
      g * (a * b) = (g * a) * b := by ring
      _ ≤ (a * a) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a hg_le_a)
      _ = a ^ 2 * b := by ring
      _ = Nat.gcd (a ^ 2) b * Nat.lcm (a ^ 2) b := (Nat.gcd_mul_lcm (a ^ 2) b).symm
      _ = g * Nat.lcm (a ^ 2) b := rfl
  exact Nat.le_of_mul_le_mul_left hmul hg_pos

private theorem coprime_pow_mul_div_dawn {n r : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hr_e : P.m.factorization r = 1) :
    let A := n / r ^ 2
    n = r ^ 2 * A ∧ 0 < A ∧ (r ^ 2 + r + 1) ∣ A ∧
    (∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A) := by
  intro A
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_nep : r ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr_mem)
  have hr2_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  have hr2_n : r ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right hr2_m2 _
  have hn_A : n = r ^ 2 * A := (Nat.mul_div_cancel' hr2_n).symm
  have hA_pos : 0 < A :=
    Nat.div_pos (Nat.le_of_dvd hperf.2 hr2_n) (pow_pos hr_pr.pos 2)
  have hm_pos : 0 < P.m := m_pos_dawn P
  have hnr : n.factorization r = 2 := by
    have hp_r : P.p.factorization r = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact hr_nep ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hdvd)
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      hp_r, smul_zero, zero_add, smul_eq_mul, hr_e]
  have hr_ndvd_A : ¬ (r ∣ A) := by
    intro hdiv
    have hr3 : r ^ 3 ∣ n := by
      rw [hn_A, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_dvd_mul_left (r ^ 2) hdiv
    have hle3 : 3 ≤ n.factorization r := (hr_pr.pow_dvd_iff_le_factorization hn0).mp hr3
    omega
  have hcop_r2_A : Nat.Coprime (r ^ 2) A :=
    (hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_A).pow_left 2
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_split : σ 1 (r ^ 2) * σ 1 A = (2 * r ^ 2) * A := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_r2_A, ← hn_A, hσ_n, hn_A]
    ring
  have hσ_eq : σ 1 (r ^ 2) = r ^ 2 + r + 1 := sigma_prime_pow_two_eq_dawn hr_pr
  have hσ_odd : Odd (r ^ 2 + r + 1) := by
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨2 * a ^ 2 + a, ?_⟩; rw [ha]; ring
    · refine ⟨2 * a ^ 2 + 3 * a + 1, ?_⟩; rw [ha]; ring
  have hcop_2r2 : Nat.Coprime (r ^ 2 + r + 1) (2 * r ^ 2) := by
    have hcop_r : Nat.Coprime (r ^ 2 + r + 1) r := by
      rw [Nat.coprime_comm]
      refine hr_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hdvd_r : r ∣ r ^ 2 + r := by rw [sq]; exact dvd_add (dvd_mul_left r r) dvd_rfl
      exact hr_pr.not_dvd_one ((Nat.dvd_add_right hdvd_r).mp hdvd)
    exact hσ_odd.coprime_two_right.mul_right (hcop_r.pow_right 2)
  have hσ_dvd_A : r ^ 2 + r + 1 ∣ A :=
    hcop_2r2.dvd_of_dvd_mul_left ⟨σ 1 A, by rw [← hσ_eq, hσ_split]⟩
  have hq_dvd_A : ∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A := by
    intro q hq hqr
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2e_m2 : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m q) 2
    have hq2e_n : q ^ (2 * P.m.factorization q) ∣ r ^ 2 * A := by
      rw [← hn_A]
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hq2e_m2 _
    have hcop_qr : Nat.Coprime (q ^ (2 * P.m.factorization q)) (r ^ 2) :=
      ((Nat.coprime_primes hq_pr hr_pr).mpr hqr).pow (2 * P.m.factorization q) 2
    exact hcop_qr.dvd_of_dvd_mul_left hq2e_n
  exact ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A⟩

/-- Universal `α = 1` Euler generator decomposition isolating `c := v_q(h)` and `t' := m'^2 / w`:
yields `P.p ^ 3 * t' < 6 * n` and `P.p ^ 2 * q ^ (2 * e) < 4 * n`. -/
private theorem alpha_one_euler_gen_tprime_bounds_dawn {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let m' := P.m / q ^ e
    let h := (P.p + 1) / 2
    let c := h.factorization q
    let w := h / q ^ c
    let t' := m' ^ 2 / w
    q.Prime ∧ 3 ≤ q ∧ 1 ≤ e ∧
    P.m = q ^ e * m' ∧ 0 < m' ∧ Nat.Coprime q m' ∧
    2 * h = P.p + 1 ∧ 0 < h ∧ h = q ^ c * w ∧ 0 < w ∧ Nat.Coprime q w ∧
    c ≤ 2 * e ∧ m' ^ 2 = w * t' ∧ 0 < t' ∧
    P.index = q ^ (2 * e - c) * t' ∧
    P.p ^ 3 * t' < 6 * n ∧
    P.p ^ 2 * q ^ (2 * e) < 4 * n := by
  intro e m' h c w t'
  obtain ⟨hq_pr, _, hq3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, hcop_qk,
    h2h, hh_dvd, hd_eq, hm2_hd, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hqc_dvd_h : q ^ c ∣ h := Nat.ordProj_dvd h q
  have hh_eq : h = q ^ c * w := (Nat.mul_div_cancel' hqc_dvd_h).symm
  have hw_pos : 0 < w := Nat.div_pos (Nat.le_of_dvd hh_pos hqc_dvd_h) (pow_pos hq_pr.pos c)
  have hcop_qw : Nat.Coprime q w := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqw ↦ ?_
    have hqc1 : q ^ (c + 1) ∣ h := by
      rw [hh_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ c) hqw
    have hle : c + 1 ≤ h.factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hqc1
    omega
  have hm2_eq : P.m ^ 2 = q ^ (2 * e) * m' ^ 2 := by rw [hm_eq]; ring
  have hc_le : c ≤ 2 * e := by
    have hqc_dvd_m2 : q ^ c ∣ q ^ (2 * e) * m' ^ 2 := by
      rw [← hm2_eq]; exact dvd_trans hqc_dvd_h hh_dvd
    have hcop_qc_m'2 : Nat.Coprime (q ^ c) (m' ^ 2) := (hcop_qm'.pow_left c).pow_right 2
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp (hcop_qc_m'2.dvd_of_dvd_mul_right hqc_dvd_m2)
  have hw_dvd_m'2 : w ∣ m' ^ 2 := by
    have hw_dvd_m2 : w ∣ q ^ (2 * e) * m' ^ 2 := by
      rw [← hm2_eq]
      exact dvd_trans ⟨q ^ c, by change h = w * q ^ c; rw [hh_eq, mul_comm]⟩ hh_dvd
    exact (hcop_qw.symm.pow_right (2 * e)).dvd_of_dvd_mul_left hw_dvd_m2
  have hm'2_wt' : m' ^ 2 = w * t' := (Nat.mul_div_cancel' hw_dvd_m'2).symm
  have ht'_pos : 0 < t' :=
    Nat.div_pos (Nat.le_of_dvd (pow_pos hm'_pos 2) hw_dvd_m'2) hw_pos
  have hd_qt' : P.index = q ^ (2 * e - c) * t' := by
    have hmul : h * P.index = h * (q ^ (2 * e - c) * t') := by
      calc
        h * P.index = P.m ^ 2 := hm2_hd.symm
        _ = q ^ (2 * e) * m' ^ 2 := hm2_eq
        _ = (q ^ c * q ^ (2 * e - c)) * (w * t') := by
            rw [← pow_add, Nat.add_sub_of_le hc_le, hm'2_wt']
        _ = (q ^ c * w) * (q ^ (2 * e - c) * t') := by ring
        _ = h * (q ^ (2 * e - c) * t') := by rw [hh_eq]
    exact Nat.mul_left_cancel hh_pos hmul
  have hk_le_t' : k ≤ t' := by
    have hk_dvd_t' : k ∣ t' :=
      (hcop_qk.symm.pow_right (2 * e - c)).dvd_of_dvd_mul_left
        ⟨σ 1 (m' ^ 2), by rw [← hd_eq, hd_qt']⟩
    exact Nat.le_of_dvd ht'_pos hk_dvd_t'
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [← hσq_eq]; exact sigma_one_prime_pow_geom_eq hq_pr (2 * e)
  have hkp_lt : (q - 1) * k * P.p < q * q ^ (2 * e) := by
    have hpow : q ^ (2 * e + 1) = q * q ^ (2 * e) := pow_succ' q (2 * e)
    have hassoc : (q - 1) * k * P.p = (q - 1) * (k * P.p) := by ring
    omega
  have hp_lt_3q : P.p < 3 * q ^ (2 * e - c) ∧ q ^ c < 2 * t' := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc1
    · rw [hc0, Nat.sub_zero, pow_zero]
      have hp_lt_q : P.p < 3 * q ^ (2 * e) := by
        have hq23 : 2 * q ≤ 3 * (q - 1) := by omega
        have hp_le_kp : P.p ≤ k * P.p := by
          simpa only [one_mul] using Nat.mul_le_mul_right P.p hk1
        have hmul : q * (2 * P.p) < q * (3 * q ^ (2 * e)) := by
          calc
            q * (2 * P.p) = (2 * q) * P.p := by ring
            _ ≤ (3 * (q - 1)) * (k * P.p) := Nat.mul_le_mul hq23 hp_le_kp
            _ = 3 * ((q - 1) * k * P.p) := by ring
            _ < 3 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hkp_lt (by decide)
            _ = q * (3 * q ^ (2 * e)) := by ring
        have h2p := Nat.lt_of_mul_lt_mul_left hmul
        omega
      exact ⟨hp_lt_q, by omega⟩
    · have h2_le : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk1
      have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (P.p + 1) := by
        have hsub : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
        calc
          q ^ (2 * e + 1) + ((q - 1) * k - 1)
            = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
          _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
          _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [hsub]
          _ = (q - 1) * k * (P.p + 1) := by ring
      have hqc_dvd_rhs : q ^ c ∣ (q - 1) * k * (P.p + 1) := by
        refine ⟨2 * (q - 1) * k * w, ?_⟩
        rw [← h2h]
        change (q - 1) * k * (2 * h) = q ^ c * (2 * (q - 1) * k * w)
        rw [hh_eq]; ring
      have hqc_dvd_pow : q ^ c ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
      have hqc_dvd_sub : q ^ c ∣ (q - 1) * k - 1 :=
        (Nat.dvd_add_right hqc_dvd_pow).mp (hadd.symm ▸ hqc_dvd_rhs)
      have hlb : (q - 2) * q ^ c + 1 ≤ (q - 1) * k :=
        (sub_one_mul_k_lower_bound hq3 hc1 hk1 hqc_dvd_sub).1
      have hlb_lt : (q - 2) * q ^ c < (q - 1) * k := by omega
      have hq_split : q ^ (2 * e) = q ^ c * q ^ (2 * e - c) := by
        rw [← pow_add, Nat.add_sub_of_le hc_le]
      have hp_lt_q : P.p < 3 * q ^ (2 * e - c) := by
        have h1 : (q - 2) * P.p < q * q ^ (2 * e - c) := by
          have hmul : q ^ c * ((q - 2) * P.p) < q ^ c * (q * q ^ (2 * e - c)) := by
            calc
              q ^ c * ((q - 2) * P.p) = ((q - 2) * q ^ c) * P.p := by ring
              _ < ((q - 1) * k) * P.p := Nat.mul_lt_mul_of_pos_right hlb_lt P.hp_prime.pos
              _ < q * q ^ (2 * e) := hkp_lt
              _ = q ^ c * (q * q ^ (2 * e - c)) := by rw [hq_split]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hq_le3 : q ≤ 3 * (q - 2) := by omega
        have hmul : q * P.p < q * (3 * q ^ (2 * e - c)) := by
          calc
            q * P.p ≤ 3 * (q - 2) * P.p := Nat.mul_le_mul_right P.p hq_le3
            _ = 3 * ((q - 2) * P.p) := by ring
            _ < 3 * (q * q ^ (2 * e - c)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
            _ = q * (3 * q ^ (2 * e - c)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hqc_lt_2t' : q ^ c < 2 * t' := by
        have hq12 : q - 1 ≤ 2 * (q - 2) := by omega
        have hmul : (q - 2) * q ^ c < (q - 2) * (2 * k) := by
          calc
            (q - 2) * q ^ c < (q - 1) * k := hlb_lt
            _ ≤ 2 * (q - 2) * k := Nat.mul_le_mul_right k hq12
            _ = (q - 2) * (2 * k) := by ring
        have hqc_lt_2k : q ^ c < 2 * k := Nat.lt_of_mul_lt_mul_left hmul
        omega
      exact ⟨hp_lt_q, hqc_lt_2t'⟩
  have hp3t'_lt : P.p ^ 3 * t' < 6 * n := by
    have h2n_eq : 2 * n = P.p * (P.p + 1) * (q ^ (2 * e - c) * t') := by
      rw [two_mul_n_eq_p_p1_index_dawn P hα1, hd_qt']
    have h2n_gt : P.p ^ 2 * q ^ (2 * e - c) * t' < 2 * n := by
      rw [h2n_eq]
      have hpos : 0 < P.p * (q ^ (2 * e - c) * t') :=
        Nat.mul_pos P.hp_prime.pos (Nat.mul_pos (pow_pos hq_pr.pos _) ht'_pos)
      calc
        P.p ^ 2 * q ^ (2 * e - c) * t' = P.p * (P.p * (q ^ (2 * e - c) * t')) := by ring
        _ < (P.p + 1) * (P.p * (q ^ (2 * e - c) * t')) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
        _ = P.p * (P.p + 1) * (q ^ (2 * e - c) * t') := by ring
    calc
      P.p ^ 3 * t' = P.p * (P.p ^ 2 * t') := by ring
      _ < (3 * q ^ (2 * e - c)) * (P.p ^ 2 * t') :=
          Nat.mul_lt_mul_of_pos_right hp_lt_3q.1 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) ht'_pos)
      _ = 3 * (P.p ^ 2 * q ^ (2 * e - c) * t') := by ring
      _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
      _ = 6 * n := by ring
  have hp2q2e_lt : P.p ^ 2 * q ^ (2 * e) < 4 * n := by
    have hn_wt' : n = P.p * q ^ (2 * e) * w * t' := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * w * t'
      rw [hα1, pow_one, hm2_eq, hm'2_wt']; ring
    have hp_lt_4wt' : P.p < 4 * w * t' := by
      have h1 : P.p + 1 < 4 * w * t' := by
        calc
          P.p + 1 = 2 * h := h2h.symm
          _ = (2 * w) * q ^ c := by rw [hh_eq]; ring
          _ < (2 * w) * (2 * t') := Nat.mul_lt_mul_of_pos_left hp_lt_3q.2 (by omega)
          _ = 4 * w * t' := by ring
      omega
    calc
      P.p ^ 2 * q ^ (2 * e) = P.p * (P.p * q ^ (2 * e)) := by ring
      _ < (4 * w * t') * (P.p * q ^ (2 * e)) :=
          Nat.mul_lt_mul_of_pos_right hp_lt_4wt' (Nat.mul_pos P.hp_prime.pos (pow_pos hq_pr.pos _))
      _ = 4 * (P.p * q ^ (2 * e) * w * t') := by ring
      _ = 4 * n := by conv_rhs => rw [hn_wt']
  exact ⟨hq_pr, hq3, he1, hm_eq, hm'_pos, hcop_qm', h2h, hh_pos, hh_eq, hw_pos, hcop_qw,
    hc_le, hm'2_wt', ht'_pos, hd_qt', hp3t'_lt, hp2q2e_lt⟩

/-! ### Block 1 — Refined Subcase 4B & Unconditional `6/13` World Record on `P₁(n) * P₂(n)` -/

/-- Pure-`ℕ` Identity 3 for Subcase 4B: returns BOTH `q ^ f < w₁ * k * (q - 1) * (2 * r + 3)`
and `5 * r < 13 * M ^ 2 * (q - 1)`. -/
private theorem subcase_4b_identity3_dawn {p q r e k w₀ w₁ f g A M : ℕ}
    (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k) (hw₁1 : 1 ≤ w₁) (hA1 : 1 ≤ A)
    (hp1_eq : 2 * w₀ * r ^ 2 = p + 1)
    (hw₀_eq : w₀ = q ^ g * w₁)
    (hr_eq : r ^ 2 + r + 1 = q ^ f * A)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hfg_le : f + g ≤ 2 * e)
    (hprod_le : w₁ * k * A ≤ M ^ 2) :
    q ^ f < w₁ * k * (q - 1) * (2 * r + 3) ∧
    5 * r < 13 * M ^ 2 * (q - 1) := by
  have hq_pos : 0 < q := by omega
  have hkq1 : 2 ≤ k * (q - 1) := Nat.mul_le_mul hk1 (by omega : 2 ≤ q - 1)
  have hw₀1 : 1 ≤ w₀ := by
    rw [hw₀_eq]; exact Nat.mul_pos (pow_pos hq_pos g) hw₁1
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
    rw [hw₀_eq, pow_add]; ring
  have hqfg_dvd_pow : q ^ (f + g) ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
  have hqfg_dvd_rem : q ^ (f + g) ∣ rem :=
    (Nat.dvd_add_right hqfg_dvd_pow).mp (hid3 ▸ hqfg_dvd_lhs)
  have hrem_pos : 0 < rem := by dsimp only [rem]; omega
  have hqfg_le_rem : q ^ (f + g) ≤ rem := Nat.le_of_dvd hrem_pos hqfg_dvd_rem
  have hrem_lt : rem < w₀ * k * (q - 1) * (2 * r + 3) := by
    have hle1 : k * (q - 1) ≤ w₀ * k * (q - 1) := by
      have h1 : k * (q - 1) ≤ w₀ * (k * (q - 1)) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (k * (q - 1)) hw₀1
      linarith
    have hrem1 : rem + 1 = 2 * w₀ * k * (q - 1) * (r + 1) + k * (q - 1) := by
      dsimp only [rem]; omega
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
  exact ⟨hqf_lt, Nat.lt_of_mul_lt_mul_left h5_mul⟩

/-- Subcase 4B, Branch `g ≥ 1` upgraded to `4/9` on `p * r` and `1/2` on `p * r * q`. -/
private theorem subcase_4b_g_pos_dawn {n p q r e k w₀ w₁ g A M : ℕ}
    (hn1 : 1 ≤ n) (hp_pos : 0 < p) (hq3 : 3 ≤ q) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hw₁1 : 1 ≤ w₁) (hA1 : 1 ≤ A) (hg1 : 1 ≤ g)
    (hn_eq : n = p * r ^ 2 * q ^ (2 * e) * M ^ 2)
    (hp1_eq : 2 * w₀ * r ^ 2 = p + 1)
    (hw₀_eq : w₀ = q ^ g * w₁)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hg_le : g ≤ 2 * e)
    (hprod_le : w₁ * k * A ≤ M ^ 2)
    (h5r_lt : 5 * r < 13 * M ^ 2 * (q - 1))
    (hp3_lt : p ^ 3 < 3 * n) :
    (p * r) ^ 13 < 2 ^ 13 * n ^ 6 ∧
    (p * r * q) ^ 2 < 4 * n := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hM_pos : 1 ≤ M ^ 2 := le_trans (Nat.mul_pos (Nat.mul_pos hw₁1 hk1) hA1) hprod_le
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
    rw [← hp1_eq, hw₀_eq]; ring
  have hqg_dvd_sub : q ^ g ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right (Nat.pow_dvd_pow q (by omega))).mp (hadd.symm ▸ hqg_dvd_rhs)
  have hq_sub_le_k : q - 1 ≤ k := by
    have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
      dvd_trans (by simpa only [pow_one] using Nat.pow_dvd_pow q hg1) hqg_dvd_sub
    have hqk_eq : q * k = ((q - 1) * k - 1) + (k + 1) := by
      have h1 : q * k = (q - 1) * k + k := by
        have hq_eq : (q - 1) + 1 = q := by omega
        calc q * k = ((q - 1) + 1) * k := by rw [hq_eq]
          _ = (q - 1) * k + k := by ring
      omega
    have hq_dvd_k1 : q ∣ k + 1 :=
      (Nat.dvd_add_right hq_dvd_sub).mp (hqk_eq ▸ dvd_mul_right q k)
    have hle : q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hq_dvd_k1
    omega
  have h5r_k : 5 * r < 13 * k * M ^ 2 := by
    calc 5 * r < 13 * M ^ 2 * (q - 1) := h5r_lt
      _ ≤ 13 * M ^ 2 * k := Nat.mul_le_mul_left _ hq_sub_le_k
      _ = 13 * k * M ^ 2 := by ring
  have h2kp_lt : 2 * k * p < 3 * q ^ (2 * e) := by
    have h1 : (q - 1) * (k * p) < q * q ^ (2 * e) := by rw [pow_succ'] at hgeom; omega
    have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
    have hmul : q * (2 * k * p) < q * (3 * q ^ (2 * e)) := by
      calc q * (2 * k * p) = (2 * q) * (k * p) := by ring
        _ ≤ 3 * (q - 1) * (k * p) := Nat.mul_le_mul_right _ hq_le
        _ = 3 * ((q - 1) * (k * p)) := by ring
        _ < 3 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = q * (3 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h3n_gt : 2 * p ^ 2 * r ^ 2 * k * M ^ 2 < 3 * n := by
    have hpos_fac : 0 < p * r ^ 2 * M ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hp_pos (pow_pos hr_pos 2)) hM_pos
    calc 2 * p ^ 2 * r ^ 2 * k * M ^ 2 = (2 * k * p) * (p * r ^ 2 * M ^ 2) := by ring
      _ < (3 * q ^ (2 * e)) * (p * r ^ 2 * M ^ 2) := Nat.mul_lt_mul_of_pos_right h2kp_lt hpos_fac
      _ = 3 * (p * r ^ 2 * q ^ (2 * e) * M ^ 2) := by ring
      _ = 3 * n := by rw [hn_eq]
  -- Part 1: 4/9 bound `5^3 * 2^3 * (p * r)^9 < 13^3 * 3^4 * n^4` ⇒ `(p * r)^13 < 2^13 * n^6`
  have hpr9 : 5 ^ 3 * 2 ^ 3 * (p * r) ^ 9 < 13 ^ 3 * 3 ^ 4 * n ^ 4 := by
    have hA : 5 ^ 3 * r ^ 3 < 13 ^ 3 * k ^ 3 * (M ^ 2) ^ 3 := by
      have h := Nat.pow_lt_pow_left h5r_k (by decide : 3 ≠ 0)
      rw [mul_pow, mul_pow, mul_pow] at h; exact h
    have hB : 2 ^ 3 * p ^ 6 * r ^ 6 * k ^ 3 * (M ^ 2) ^ 3 < 3 ^ 3 * n ^ 3 := by
      have h := Nat.pow_lt_pow_left h3n_gt (by decide : 3 ≠ 0)
      have hlhs : (2 * p ^ 2 * r ^ 2 * k * M ^ 2) ^ 3 =
          2 ^ 3 * p ^ 6 * r ^ 6 * k ^ 3 * (M ^ 2) ^ 3 := by ring
      have hrhs : (3 * n) ^ 3 = 3 ^ 3 * n ^ 3 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (k ^ 3 * (M ^ 2) ^ 3) * (5 ^ 3 * 2 ^ 3 * (p * r) ^ 9) <
        (k ^ 3 * (M ^ 2) ^ 3) * (13 ^ 3 * 3 ^ 4 * n ^ 4) := by
      calc (k ^ 3 * (M ^ 2) ^ 3) * (5 ^ 3 * 2 ^ 3 * (p * r) ^ 9)
            = (5 ^ 3 * r ^ 3) * ((2 ^ 3 * p ^ 6 * r ^ 6 * k ^ 3 * (M ^ 2) ^ 3) * p ^ 3) := by ring
        _ < (13 ^ 3 * k ^ 3 * (M ^ 2) ^ 3) * ((3 ^ 3 * n ^ 3) * (3 * n)) :=
            Nat.mul_lt_mul_of_lt_of_lt hA (Nat.mul_lt_mul_of_lt_of_lt hB hp3_lt)
        _ = (k ^ 3 * (M ^ 2) ^ 3) * (13 ^ 3 * 3 ^ 4 * n ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpr13 : (p * r) ^ 13 < 2 ^ 13 * n ^ 6 :=
    pow_lift_two_bound_mul hn1 (by decide) hpr9 (by norm_num) (by decide)
  -- Part 2: 1/2 bound `(p * r * q) ^ 2 < 4 * n`
  have hprq2 : (p * r * q) ^ 2 < 4 * n := by
    have h2q : 2 * q ≤ 3 * k := by omega
    have h4q2 : 4 * q ^ 2 ≤ 9 * k ^ 2 := by
      have h := Nat.pow_le_pow_left h2q 2
      have hlhs : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      have hrhs : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
      rwa [hlhs, hrhs] at h
    have hk_le_M2 : k ≤ M ^ 2 := by
      calc k = 1 * k * 1 := by ring
        _ ≤ w₁ * k * A := Nat.mul_le_mul (Nat.mul_le_mul_right k hw₁1) hA1
        _ ≤ M ^ 2 := hprod_le
    have h4q2_kM : 4 * q ^ 2 ≤ 9 * k * M ^ 2 := by
      calc 4 * q ^ 2 ≤ 9 * k ^ 2 := h4q2
        _ = (9 * k) * k := by ring
        _ ≤ (9 * k) * M ^ 2 := Nat.mul_le_mul_left _ hk_le_M2
        _ = 9 * k * M ^ 2 := by ring
    have h8 : 8 * (p * r * q) ^ 2 < 27 * n := by
      calc 8 * (p * r * q) ^ 2 = (4 * q ^ 2) * (2 * p ^ 2 * r ^ 2) := by ring
        _ ≤ (9 * k * M ^ 2) * (2 * p ^ 2 * r ^ 2) := Nat.mul_le_mul_right _ h4q2_kM
        _ = 9 * (2 * p ^ 2 * r ^ 2 * k * M ^ 2) := by ring
        _ < 9 * (3 * n) := Nat.mul_lt_mul_of_pos_left h3n_gt (by decide)
        _ = 27 * n := by ring
    omega
  exact ⟨hpr13, hprq2⟩

/-- Subcase 4B, Branch `g = 0` upgraded to `6/13` (`e = 2`), `9/20` (`e = 3`), `11/24` (`4 ≤ e`),
and `13/24` on `p * r * q` (`(p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13`). -/
private theorem subcase_4b_g_zero_dawn {n p q r e k w₁ f A M : ℕ}
    (hn1 : 1 ≤ n) (hp_pos : 0 < p) (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) (he2 : 2 ≤ e)
    (hk1 : 1 ≤ k) (hw₁1 : 1 ≤ w₁) (hA1 : 1 ≤ A) (hf_le : f ≤ 2 * e)
    (hn_eq : n = p * r ^ 2 * q ^ (2 * e) * M ^ 2)
    (hp1_eq : 2 * w₁ * r ^ 2 = p + 1)
    (hr_eq : r ^ 2 + r + 1 = q ^ f * A)
    (hgeom : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1))
    (hprod_le : w₁ * k * A ≤ M ^ 2)
    (hqf_lt : q ^ f < w₁ * k * (q - 1) * (2 * r + 3))
    (h5r_lt : 5 * r < 13 * M ^ 2 * (q - 1))
    (hp3_lt : p ^ 3 < 3 * n) :
    (p * r) ^ 13 < 2 ^ 13 * n ^ 6 ∧
    (p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13 := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hM_pos : 1 ≤ M ^ 2 := le_trans (Nat.mul_pos (Nat.mul_pos hw₁1 hk1) hA1) hprod_le
  set Q : ℕ := q ^ (2 * e)
  have h2kp_lt : 2 * k * p < 3 * Q := by
    have h1 : (q - 1) * (k * p) < q * Q := by
      have hpow : q ^ (2 * e + 1) = q * Q := pow_succ' q (2 * e)
      omega
    have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
    have hmul : q * (2 * k * p) < q * (3 * Q) := by
      calc q * (2 * k * p) = (2 * q) * (k * p) := by ring
        _ ≤ 3 * (q - 1) * (k * p) := Nat.mul_le_mul_right _ hq_le
        _ = 3 * ((q - 1) * (k * p)) := by ring
        _ < 3 * (q * Q) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = q * (3 * Q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2p_lt : 2 * p < 3 * Q := by
    have hle : 2 * p ≤ 2 * k * p := by
      have : p ≤ k * p := by simpa only [one_mul] using Nat.mul_le_mul_right p hk1
      linarith
    exact lt_of_le_of_lt hle h2kp_lt
  -- Step 1: `f ≤ 2 * e - 1` (since `f = 2 * e` implies `4 * r^2 < 3 * r^2 + 3 * r + 5`, contradicting `5 ≤ r`)
  have hf_lt : f ≤ 2 * e - 1 := by
    by_contra hge
    have hf_eq : f = 2 * e := by omega
    have hQ_le : Q ≤ r ^ 2 + r + 1 := by
      rw [hr_eq, hf_eq]
      simpa only [mul_one] using Nat.mul_le_mul_left (q ^ (2 * e)) hA1
    have h2r2_le : 2 * r ^ 2 ≤ p + 1 := by
      rw [← hp1_eq]; exact Nat.mul_le_mul_right (r ^ 2) (by omega : 2 ≤ 2 * w₁)
    have hr2_ge : 5 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr5
    omega
  -- Step 2: `q ^ (2 * e - f) < 2 * M ^ 2`
  have hq_diff_lt : q ^ (2 * e - f) < 2 * M ^ 2 := by
    have hQ_lt_kp : Q < k * p := by
      have h1 : (q - 1) * Q < (q - 1) * (k * p) := by
        have hpow : q ^ (2 * e + 1) = (q - 1) * Q + Q := by
          have : (q - 1) + 1 = q := by omega
          calc q ^ (2 * e + 1) = q * Q := pow_succ' q (2 * e)
            _ = ((q - 1) + 1) * Q := by rw [this]
            _ = (q - 1) * Q + Q := by ring
        have hQ_gt1 : 1 < Q := Nat.one_lt_pow (by omega) (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hmul : (r ^ 2 * q ^ f) * q ^ (2 * e - f) < (r ^ 2 * q ^ f) * (2 * M ^ 2) := by
      calc (r ^ 2 * q ^ f) * q ^ (2 * e - f) = r ^ 2 * (q ^ f * q ^ (2 * e - f)) := by ring
        _ = Q * r ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hf_le]; ring
        _ < (k * p) * r ^ 2 := Nat.mul_lt_mul_of_pos_right hQ_lt_kp (pow_pos hr_pos 2)
        _ < (k * (p + 1)) * (r ^ 2 + r + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hk1) (by omega)
        _ = k * (2 * w₁ * r ^ 2) * (q ^ f * A) := by rw [← hp1_eq, hr_eq]
        _ = (r ^ 2 * q ^ f) * (2 * (w₁ * k * A)) := by ring
        _ ≤ (r ^ 2 * q ^ f) * (2 * M ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hprod_le)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_lt_2M2 : q < 2 * M ^ 2 :=
    lt_of_le_of_lt (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pos (by omega : 1 ≤ 2 * e - f))
      hq_diff_lt
  -- Step 3: `3 * f ≤ 4 * e + 2`
  have h3f_le : 3 * f ≤ 4 * e + 2 := by
    have hp49 : 49 ≤ p := by
      have hr25 : 25 ≤ r ^ 2 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hr5 2)
      have h50 : 50 ≤ 2 * w₁ * r ^ 2 := by
        have := Nat.mul_le_mul (by omega : 2 ≤ 2 * w₁) hr25; omega
      omega
    have h49p : 49 * (p + 1) ≤ 50 * p := by omega
    have h5r13 : 5 * (2 * r + 3) ≤ 13 * r := by omega
    have hqkp : (q - 1) * (k * p) < q ^ (2 * e + 1) := by omega
    have h49r_qf : 49 * r * q ^ f < 65 * q ^ (2 * e + 1) := by
      have hmul : (10 * r) * (49 * r * q ^ f) < (10 * r) * (65 * q ^ (2 * e + 1)) := by
        calc (10 * r) * (49 * r * q ^ f) = 49 * 5 * (2 * r ^ 2) * q ^ f := by ring
          _ < 49 * 5 * (2 * r ^ 2) * (w₁ * k * (q - 1) * (2 * r + 3)) :=
              Nat.mul_lt_mul_of_pos_left hqf_lt (by positivity)
          _ = (49 * (2 * w₁ * r ^ 2)) * (5 * (2 * r + 3)) * (k * (q - 1)) := by ring
          _ = (49 * (p + 1)) * (5 * (2 * r + 3)) * (k * (q - 1)) := by rw [hp1_eq]
          _ ≤ (50 * p) * (13 * r) * (k * (q - 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h49p h5r13)
          _ = (650 * r) * ((q - 1) * (k * p)) := by ring
          _ < (650 * r) * q ^ (2 * e + 1) := Nat.mul_lt_mul_of_pos_left hqkp (by positivity)
          _ = (10 * r) * (65 * q ^ (2 * e + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h25qf : 25 * q ^ f ≤ 31 * r ^ 2 := by
      have hr2_ge : 5 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr5
      have h31 : 25 * (r ^ 2 + r + 1) ≤ 31 * r ^ 2 := by omega
      have hqf_le : q ^ f ≤ r ^ 2 + r + 1 := by
        rw [hr_eq]; simpa only [mul_one] using Nat.mul_le_mul_left (q ^ f) hA1
      exact le_trans (Nat.mul_le_mul_left 25 hqf_le) h31
    have h3f_ineq : 25 * 49 ^ 2 * q ^ (3 * f) < 31 * 65 ^ 2 * q ^ (4 * e + 2) := by
      have hsq : 49 ^ 2 * r ^ 2 * q ^ (2 * f) < 65 ^ 2 * q ^ (4 * e + 2) := by
        have h := Nat.pow_lt_pow_left h49r_qf (by decide : 2 ≠ 0)
        have hlhs : (49 * r * q ^ f) ^ 2 = 49 ^ 2 * r ^ 2 * q ^ (2 * f) := by ring
        have hrhs : (65 * q ^ (2 * e + 1)) ^ 2 = 65 ^ 2 * q ^ (4 * e + 2) := by
          rw [mul_pow, ← pow_mul, show (2 * e + 1) * 2 = 4 * e + 2 by ring]
        rwa [hlhs, hrhs] at h
      have hmul : r ^ 2 * (25 * 49 ^ 2 * q ^ (3 * f)) < r ^ 2 * (31 * 65 ^ 2 * q ^ (4 * e + 2)) := by
        calc r ^ 2 * (25 * 49 ^ 2 * q ^ (3 * f))
              = (25 * q ^ f) * (49 ^ 2 * r ^ 2 * q ^ (2 * f)) := by
                  rw [show 3 * f = f + 2 * f by ring, pow_add]; ring
          _ < (31 * r ^ 2) * (65 ^ 2 * q ^ (4 * e + 2)) :=
              Nat.mul_lt_mul_of_le_of_lt h25qf hsq (by positivity)
          _ = r ^ 2 * (31 * 65 ^ 2 * q ^ (4 * e + 2)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_contra hgt
    have hpow_ge : 3 * q ^ (4 * e + 2) ≤ q ^ (3 * f) := by
      calc 3 * q ^ (4 * e + 2) ≤ q * q ^ (4 * e + 2) := Nat.mul_le_mul_right _ hq3
        _ = q ^ (4 * e + 3) := (pow_succ' q (4 * e + 2)).symm
        _ ≤ q ^ (3 * f) := Nat.pow_le_pow_right hq_pos (by omega)
    have hconst : 31 * 65 ^ 2 < 3 * (25 * 49 ^ 2) := by norm_num
    have hbad : 3 * (25 * 49 ^ 2) * q ^ (4 * e + 2) < 3 * (25 * 49 ^ 2) * q ^ (4 * e + 2) := by
      calc 3 * (25 * 49 ^ 2) * q ^ (4 * e + 2) = (25 * 49 ^ 2) * (3 * q ^ (4 * e + 2)) := by ring
        _ ≤ 25 * 49 ^ 2 * q ^ (3 * f) := Nat.mul_le_mul_left _ hpow_ge
        _ < 31 * 65 ^ 2 * q ^ (4 * e + 2) := h3f_ineq
        _ < 3 * (25 * 49 ^ 2) * q ^ (4 * e + 2) :=
            Nat.mul_lt_mul_of_pos_right hconst (pow_pos hq_pos _)
    exact lt_irrefl _ hbad
  have h5r_q : 5 * r < 13 * M ^ 2 * q :=
    lt_trans h5r_lt (Nat.mul_lt_mul_of_pos_left (by omega : q - 1 < q) (by positivity))
  -- Part 1: `(p * r) ^ 13 < 2 ^ 13 * n ^ 6` by `e = 2`, `e = 3`, `4 ≤ e`
  have hpr13 : (p * r) ^ 13 < 2 ^ 13 * n ^ 6 := by
    by_cases he_eq2 : e = 2
    · -- `e = 2`: `2^7 * 5 * (p * r)^13 < 3^7 * 13 * 2^5 * n^6`
      have hQ_eq : Q = q ^ 4 := by dsimp only [Q]; rw [he_eq2]
      have hn_eq2 : n = p * r ^ 2 * q ^ 4 * M ^ 2 := by rw [hn_eq, hQ_eq]
      have h2p4 : 2 * p < 3 * q ^ 4 := by rwa [← hQ_eq]
      have hA : 2 ^ 7 * p ^ 7 < 3 ^ 7 * q ^ 28 := by
        have h := Nat.pow_lt_pow_left h2p4 (by decide : 7 ≠ 0)
        have hlhs : (2 * p) ^ 7 = 2 ^ 7 * p ^ 7 := by ring
        have hrhs : (3 * q ^ 4) ^ 7 = 3 ^ 7 * q ^ 28 := by ring
        rwa [hlhs, hrhs] at h
      have hC : q ^ 5 < 2 ^ 5 * (M ^ 2) ^ 5 := by
        have h := Nat.pow_lt_pow_left hq_lt_2M2 (by decide : 5 ≠ 0)
        have hrhs : (2 * M ^ 2) ^ 5 = 2 ^ 5 * (M ^ 2) ^ 5 := by ring
        rwa [hrhs] at h
      have hmain : 20 * (p * r) ^ 13 < 3 ^ 7 * 13 * n ^ 6 := by
        have hmul : (2 ^ 5 * q ^ 5) * (20 * (p * r) ^ 13) <
            (2 ^ 5 * q ^ 5) * (3 ^ 7 * 13 * n ^ 6) := by
          calc (2 ^ 5 * q ^ 5) * (20 * (p * r) ^ 13)
                = ((2 ^ 7 * p ^ 7) * (5 * r) * q ^ 5) * (p ^ 6 * r ^ 12) := by ring
            _ < ((3 ^ 7 * q ^ 28) * (13 * M ^ 2 * q) * (2 ^ 5 * (M ^ 2) ^ 5)) * (p ^ 6 * r ^ 12) :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA h5r_q) hC)
                  (Nat.mul_pos (pow_pos hp_pos 6) (pow_pos hr_pos 12))
            _ = (2 ^ 5 * q ^ 5) * (3 ^ 7 * 13 * (p * r ^ 2 * q ^ 4 * M ^ 2) ^ 6) := by ring
            _ = (2 ^ 5 * q ^ 5) * (3 ^ 7 * 13 * n ^ 6) := by rw [← hn_eq2]
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact pow_lift_two_bound_mul hn1 (by decide) hmain (by norm_num) (by decide)
    · by_cases he_eq3 : e = 3
      · -- `e = 3`: `3 * f ≤ 14 ⇒ f ≤ 4 ⇒ q ^ 2 < 2 * M ^ 2` ⇒ `400 * (p * r)^20 < 3^11 * 13^2 * n^9`
        have hQ_eq : Q = q ^ 6 := by dsimp only [Q]; rw [he_eq3]
        have hn_eq3 : n = p * r ^ 2 * q ^ 6 * M ^ 2 := by rw [hn_eq, hQ_eq]
        have h2p6 : 2 * p < 3 * q ^ 6 := by rwa [← hQ_eq]
        have hq2_lt : q ^ 2 < 2 * M ^ 2 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hq_pos (by omega : 2 ≤ 2 * e - f)) hq_diff_lt
        have hA : 2 ^ 11 * p ^ 11 < 3 ^ 11 * q ^ 66 := by
          have h := Nat.pow_lt_pow_left h2p6 (by decide : 11 ≠ 0)
          have hlhs : (2 * p) ^ 11 = 2 ^ 11 * p ^ 11 := by ring
          have hrhs : (3 * q ^ 6) ^ 11 = 3 ^ 11 * q ^ 66 := by ring
          rwa [hlhs, hrhs] at h
        have hB : 5 ^ 2 * r ^ 2 < 13 ^ 2 * (M ^ 2) ^ 2 * q ^ 2 := by
          have h := Nat.pow_lt_pow_left h5r_q (by decide : 2 ≠ 0)
          have hlhs : (5 * r) ^ 2 = 5 ^ 2 * r ^ 2 := by ring
          have hrhs : (13 * M ^ 2 * q) ^ 2 = 13 ^ 2 * (M ^ 2) ^ 2 * q ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        have hC : q ^ 14 < 2 ^ 7 * (M ^ 2) ^ 7 := by
          have h := Nat.pow_lt_pow_left hq2_lt (by decide : 7 ≠ 0)
          have hlhs : (q ^ 2) ^ 7 = q ^ 14 := by ring
          have hrhs : (2 * M ^ 2) ^ 7 = 2 ^ 7 * (M ^ 2) ^ 7 := by ring
          rwa [hlhs, hrhs] at h
        have hmain : 400 * (p * r) ^ 20 < 3 ^ 11 * 13 ^ 2 * n ^ 9 := by
          have hmul : (2 ^ 7 * q ^ 14) * (400 * (p * r) ^ 20) <
              (2 ^ 7 * q ^ 14) * (3 ^ 11 * 13 ^ 2 * n ^ 9) := by
            calc (2 ^ 7 * q ^ 14) * (400 * (p * r) ^ 20)
                  = ((2 ^ 11 * p ^ 11) * (5 ^ 2 * r ^ 2) * q ^ 14) * (p ^ 9 * r ^ 18) := by ring
              _ < ((3 ^ 11 * q ^ 66) * (13 ^ 2 * (M ^ 2) ^ 2 * q ^ 2) *
                    (2 ^ 7 * (M ^ 2) ^ 7)) * (p ^ 9 * r ^ 18) :=
                  Nat.mul_lt_mul_of_pos_right
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC)
                    (Nat.mul_pos (pow_pos hp_pos 9) (pow_pos hr_pos 18))
              _ = (2 ^ 7 * q ^ 14) * (3 ^ 11 * 13 ^ 2 * (p * r ^ 2 * q ^ 6 * M ^ 2) ^ 9) := by ring
              _ = (2 ^ 7 * q ^ 14) * (3 ^ 11 * 13 ^ 2 * n ^ 9) := by rw [← hn_eq3]
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact pow_lift_two_bound_mul hn1 (by decide) hmain (by norm_num) (by decide)
      · -- `4 ≤ e`: `q ^ 8 ≤ Q` ⇒ `2 ^ 7 * 5 ^ 8 * (p * r) ^ 24 < 3 ^ 10 * 13 ^ 8 * n ^ 11`
        have hq8_le : q ^ 8 ≤ Q := Nat.pow_le_pow_right hq_pos (by omega)
        have hA : 2 ^ 7 * p ^ 7 < 3 ^ 7 * Q ^ 7 := by
          have h := Nat.pow_lt_pow_left h2p_lt (by decide : 7 ≠ 0)
          rw [mul_pow, mul_pow] at h; exact h
        have hB : 5 ^ 8 * r ^ 8 < 13 ^ 8 * (M ^ 2) ^ 8 * q ^ 8 := by
          have h := Nat.pow_lt_pow_left h5r_q (by decide : 8 ≠ 0)
          have hlhs : (5 * r) ^ 8 = 5 ^ 8 * r ^ 8 := by ring
          have hrhs : (13 * M ^ 2 * q) ^ 8 = 13 ^ 8 * (M ^ 2) ^ 8 * q ^ 8 := by ring
          rwa [hlhs, hrhs] at h
        have hC : p ^ 9 < 3 ^ 3 * n ^ 3 := by
          have h := Nat.pow_lt_pow_left hp3_lt (by decide : 3 ≠ 0)
          have hlhs : (p ^ 3) ^ 3 = p ^ 9 := by ring
          have hrhs : (3 * n) ^ 3 = 3 ^ 3 * n ^ 3 := by ring
          rwa [hlhs, hrhs] at h
        have hmain : 2 ^ 7 * 5 ^ 8 * (p * r) ^ 24 < 3 ^ 10 * 13 ^ 8 * n ^ 11 := by
          calc 2 ^ 7 * 5 ^ 8 * (p * r) ^ 24
                = ((2 ^ 7 * p ^ 7) * (5 ^ 8 * r ^ 8) * p ^ 9) * (p ^ 8 * r ^ 16) := by ring
            _ < ((3 ^ 7 * Q ^ 7) * (13 ^ 8 * (M ^ 2) ^ 8 * q ^ 8) * (3 ^ 3 * n ^ 3)) *
                  (p ^ 8 * r ^ 16) :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC)
                  (Nat.mul_pos (pow_pos hp_pos 8) (pow_pos hr_pos 16))
            _ = (3 ^ 10 * 13 ^ 8 * n ^ 3 * p ^ 8 * r ^ 16 * Q ^ 7 * (M ^ 2) ^ 8) * q ^ 8 := by ring
            _ ≤ (3 ^ 10 * 13 ^ 8 * n ^ 3 * p ^ 8 * r ^ 16 * Q ^ 7 * (M ^ 2) ^ 8) * Q :=
                Nat.mul_le_mul_left _ hq8_le
            _ = 3 ^ 10 * 13 ^ 8 * (p * r ^ 2 * Q * M ^ 2) ^ 8 * n ^ 3 := by ring
            _ = 3 ^ 10 * 13 ^ 8 * n ^ 11 := by rw [← hn_eq]; ring
        exact pow_lift_two_bound_mul hn1 (by decide) hmain (by norm_num) (by decide)
  -- Part 2: `(p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13`
  have hprq24 : (p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13 := by
    have hq4_le : q ^ 4 ≤ Q := Nat.pow_le_pow_right hq_pos (by omega)
    have hq12_le : q ^ 12 ≤ Q ^ 3 := by
      have h := Nat.pow_le_pow_left hq4_le 3
      simpa only [← pow_mul] using h
    have hA : 2 ^ 9 * p ^ 9 < 3 ^ 9 * Q ^ 9 := by
      have h := Nat.pow_lt_pow_left h2p_lt (by decide : 9 ≠ 0)
      rw [mul_pow, mul_pow] at h; exact h
    have hB : q ^ 12 < 2 ^ 12 * (M ^ 2) ^ 12 := by
      have h := Nat.pow_lt_pow_left hq_lt_2M2 (by decide : 12 ≠ 0)
      rw [mul_pow] at h; exact h
    have hmul : 2 ^ 9 * (p * r * q) ^ 24 < 2 ^ 9 * (8 * 3 ^ 10 * n ^ 13) := by
      calc 2 ^ 9 * (p * r * q) ^ 24
            = ((2 ^ 9 * p ^ 9) * q ^ 12 * p ^ 3) * (p ^ 12 * r ^ 24 * q ^ 12) := by ring
        _ < ((3 ^ 9 * Q ^ 9) * (2 ^ 12 * (M ^ 2) ^ 12) * (3 * n)) * (p ^ 12 * r ^ 24 * q ^ 12) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hp3_lt)
              (Nat.mul_pos (Nat.mul_pos (pow_pos hp_pos 12) (pow_pos hr_pos 24)) (pow_pos hq_pos 12))
        _ = (2 ^ 12 * 3 ^ 10 * n * p ^ 12 * r ^ 24 * Q ^ 9 * (M ^ 2) ^ 12) * q ^ 12 := by ring
        _ ≤ (2 ^ 12 * 3 ^ 10 * n * p ^ 12 * r ^ 24 * Q ^ 9 * (M ^ 2) ^ 12) * Q ^ 3 :=
            Nat.mul_le_mul_left _ hq12_le
        _ = 2 ^ 9 * (8 * 3 ^ 10 * ((p * r ^ 2 * Q * M ^ 2) ^ 12 * n)) := by ring
        _ = 2 ^ 9 * (8 * 3 ^ 10 * n ^ 13) := by rw [← hn_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hpr13, hprq24⟩

/-- **[Block 1 — Theorem 1 (Refined Subcase 4B, `6/13` on `p * r` & `13/24` on `p * r * q`)]**:
When `P.α = 1`, `q < r` are prime factors of `P.m` with `P.p ∣ σ 1 (q ^ (2 * e_q))`,
`P.m.factorization r = 1`, `r ^ 2 ∣ (P.p + 1) / 2`, and `q ∣ r ^ 2 + r + 1`, proves:
- `2 ≤ P.m.factorization q`,
- `(P.p * r) ^ 13 < 2 ^ 13 * n ^ 6`,
- `(P.p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13 ∨ (P.p * r * q) ^ 2 < 4 * n`,
- `(P.p * r * q) ^ 24 < 2 ^ 24 * n ^ 13`. -/
theorem subcase_4b_refined_bounds_dawn {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr_mem : r ∈ P.m.primeFactors) (hqr : q < r)
    (hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_e1 : P.m.factorization r = 1)
    (hr2_dvd_h : r ^ 2 ∣ (P.p + 1) / 2)
    (hq_dvd_r : q ∣ r ^ 2 + r + 1) :
    2 ≤ P.m.factorization q ∧
    (P.p * r) ^ 13 < 2 ^ 13 * n ^ 6 ∧
    ((P.p * r * q) ^ 24 < 8 * 3 ^ 10 * n ^ 13 ∨ (P.p * r * q) ^ 2 < 4 * n) ∧
    (P.p * r * q) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hm_pos : 0 < P.m := m_pos_dawn P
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
    exact odd_of_dvd_odd_dawn hodd hr_dvd_n
  have hqr2 : q + 2 ≤ r := odd_prime_ge_of_gt_dawn hq_od hr_od hqr
  have hr5 : 5 ≤ r := by omega
  set w₀ : ℕ := h / r ^ 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hh_eq : h = w₀ * r ^ 2 := (Nat.div_mul_cancel hr2_dvd_h).symm
  have hw₀1 : 1 ≤ w₀ := Nat.div_pos (Nat.le_of_dvd hh_pos hr2_dvd_h) (pow_pos hr_pr.pos 2)
  have hp1_eq : 2 * w₀ * r ^ 2 = P.p + 1 := by
    calc 2 * w₀ * r ^ 2 = 2 * (w₀ * r ^ 2) := by ring
      _ = 2 * h := by rw [hh_eq]
      _ = P.p + 1 := h2h
  -- 2-line kill of `e = 1`
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he_eq1 : e = 1 := by omega
    have hσ2 : σ 1 (q ^ (2 * e)) = q ^ 2 + q + 1 := by
      rw [he_eq1, mul_one]; exact sigma_prime_pow_two_eq_dawn hq_pr
    have hp_le : P.p ≤ q ^ 2 + q + 1 := by
      rw [← hσ2]; exact Nat.le_of_dvd (by rw [hσ2]; omega) hp_dvd_q
    have hq2_lt_r2 : q ^ 2 + q + 2 < r ^ 2 := by
      have h1 : (q + 2) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr2 2
      have h2 : (q + 2) ^ 2 = q ^ 2 + 4 * q + 4 := by ring
      omega
    have h2r2_le : 2 * r ^ 2 ≤ P.p + 1 := by
      rw [← hp1_eq]; exact Nat.mul_le_mul_right (r ^ 2) (by omega : 2 ≤ 2 * w₀)
    omega
  -- Split `m' = r * M`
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
      calc q ^ e * (r * M) = q ^ e * (r * (r * (M / r))) := by rw [hM_div]
        _ = r ^ 2 * (q ^ e * (M / r)) := by ring
    have h2le : 2 ≤ P.m.factorization r :=
      (hr_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hr2_m
    omega
  have hcop_rM : Nat.Coprime r M := hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_M
  have hcop_qM : Nat.Coprime q M := hcop_qm'.coprime_dvd_right ⟨r, by rw [hm'_eq, mul_comm]⟩
  have hn_eq_M : n = P.p * r ^ 2 * q ^ (2 * e) * M ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * r ^ 2 * q ^ (2 * e) * M ^ 2
    rw [hα1, pow_one, hm_eq, hm'_eq]; ring
  have hσm'_eq : σ 1 (m' ^ 2) = (r ^ 2 + r + 1) * σ 1 (M ^ 2) := by
    have hm'2 : m' ^ 2 = r ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
    rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_rM.pow 2 2),
      sigma_prime_pow_two_eq_dawn hr_pr]
  set f : ℕ := (r ^ 2 + r + 1).factorization q
  set A : ℕ := (r ^ 2 + r + 1) / q ^ f
  have hr_sum_pos : 0 < r ^ 2 + r + 1 := by omega
  have hqf_dvd : q ^ f ∣ r ^ 2 + r + 1 := Nat.ordProj_dvd (r ^ 2 + r + 1) q
  have hr_eq : r ^ 2 + r + 1 = q ^ f * A := (Nat.mul_div_cancel' hqf_dvd).symm
  have hA1 : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd hr_sum_pos hqf_dvd) (pow_pos hq_pr.pos f)
  have hcop_qA : Nat.Coprime q A := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqA ↦ ?_
    have hqf1 : q ^ (f + 1) ∣ r ^ 2 + r + 1 := by
      rw [hr_eq, pow_succ]; exact mul_dvd_mul_left (q ^ f) hqA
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
      rw [hw₀_eq, pow_succ]; exact mul_dvd_mul_left (q ^ g) hqw₁
    have hle : g + 1 ≤ w₀.factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization (by omega)).mp hqg1
    omega
  have hbal : q ^ (2 * e) * M ^ 2 = q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2)) := by
    have hmul : r ^ 2 * (q ^ (2 * e) * M ^ 2) =
        r ^ 2 * (q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2))) := by
      calc r ^ 2 * (q ^ (2 * e) * M ^ 2) = P.m ^ 2 := by rw [hm_eq, hm'_eq]; ring
        _ = h * P.index := hm2_hd
        _ = (w₀ * r ^ 2) * (k * ((r ^ 2 + r + 1) * σ 1 (M ^ 2))) := by rw [hh_eq, hd_eq, hσm'_eq]
        _ = (q ^ g * w₁ * r ^ 2) * (k * ((q ^ f * A) * σ 1 (M ^ 2))) := by rw [hw₀_eq, hr_eq]
        _ = r ^ 2 * ((q ^ f * q ^ g) * (w₁ * k * A * σ 1 (M ^ 2))) := by ring
        _ = r ^ 2 * (q ^ (f + g) * (w₁ * k * A * σ 1 (M ^ 2))) := by rw [← pow_add]
    exact Nat.mul_left_cancel (pow_pos hr_pr.pos 2) hmul
  have hfg_le : f + g ≤ 2 * e := by
    have hcop_qfg_M2 : Nat.Coprime (q ^ (f + g)) (M ^ 2) := (hcop_qM.pow_left (f + g)).pow_right 2
    have hqfg_dvd_q2e : q ^ (f + g) ∣ q ^ (2 * e) :=
      hcop_qfg_M2.dvd_of_dvd_mul_right ⟨w₁ * k * A * σ 1 (M ^ 2), hbal⟩
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp hqfg_dvd_q2e
  have hprod_le : w₁ * k * A ≤ M ^ 2 := by
    have hcop_q_prod : Nat.Coprime (w₁ * k * A) (q ^ (2 * e)) :=
      ((hcop_qw₁.mul_right hcop_qk).mul_right hcop_qA).symm.pow_right (2 * e)
    have hdvd_M2 : w₁ * k * A ∣ M ^ 2 :=
      hcop_q_prod.dvd_of_dvd_mul_left ⟨q ^ (f + g) * σ 1 (M ^ 2), by rw [hbal]; ring⟩
    exact Nat.le_of_dvd (pow_pos hM_pos 2) hdvd_M2
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [← hσq_eq]; exact sigma_one_prime_pow_geom_eq hq_pr (2 * e)
  obtain ⟨hqf_lt, h5r_lt⟩ :=
    subcase_4b_identity3_dawn hq3 hr5 hk1 hw₁1 hA1 hp1_eq hw₀_eq hr_eq hgeom hfg_le hprod_le
  have hp_mem_n : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self P.p P.m.primeFactors
  have hp3_lt : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem_n
  have _ := hq_dvd_r
  rcases Nat.eq_zero_or_pos g with hg0 | hg1
  · have hw₀_eq_w₁ : w₀ = w₁ := by rw [hw₀_eq, hg0, pow_zero, one_mul]
    have hp1_w₁ : 2 * w₁ * r ^ 2 = P.p + 1 := by rwa [hw₀_eq_w₁] at hp1_eq
    obtain ⟨hpr13, hprq24⟩ :=
      subcase_4b_g_zero_dawn hperf.2 P.hp_prime.pos hq3 hr5 he2 hk1 hw₁1 hA1 (by omega)
        hn_eq_M hp1_w₁ hr_eq hgeom hprod_le hqf_lt h5r_lt hp3_lt
    have hprq24_2 : (P.p * r * q) ^ 24 < 2 ^ 24 * n ^ 13 :=
      lt_of_lt_of_le hprq24 (Nat.mul_le_mul_right _ (by norm_num : 8 * 3 ^ 10 ≤ 2 ^ 24))
    exact ⟨he2, hpr13, Or.inl hprq24, hprq24_2⟩
  · obtain ⟨hpr13, hprq2⟩ :=
      subcase_4b_g_pos_dawn hperf.2 P.hp_prime.pos hq3 hr5 hk1 hw₁1 hA1 hg1 hn_eq_M hp1_eq
        hw₀_eq hgeom (by omega) hprod_le h5r_lt hp3_lt
    have hprq24_2 : (P.p * r * q) ^ 24 < 2 ^ 24 * n ^ 13 := by
      have h2 : (P.p * r * q) ^ 2 < 2 ^ 2 * n ^ 1 := by
        simpa only [pow_one, show (2 : ℕ) ^ 2 = 4 by rfl] using hprq2
      exact pow_lift_two_bound hperf.2 (by decide) h2 (by decide)
    exact ⟨he2, hpr13, Or.inr hprq2, hprq24_2⟩

/-- Case 1 of `6/13` on `P₁ * P₂`: neither `P₁` nor `P₂` is the Euler prime `P.p`. -/
private theorem top_two_6_13_case1_dawn {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime) (hP₁_od : Odd P₁)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂)
    (hP₂_lt_P₁ : P₂ < P₁) (hP₁_nep : P₁ ≠ P.p) (hP₂_nep : P₂ ≠ P.p) :
    (P₁ * P₂) ^ 13 < 2 ^ 13 * n ^ 6 := by
  have hP₁_4 : P₁ ^ 4 < n :=
    non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_nep
  obtain ⟨hP₁_m, he1_1⟩ := non_euler_mem_m_dawn P hP₁_mem hP₁_nep
  obtain ⟨hP₂_m, he2_1⟩ := non_euler_mem_m_dawn P hP₂_mem hP₂_nep
  set e₁ := P.m.factorization P₁
  set e₂ := P.m.factorization P₂
  have hprod_le : P₁ ^ (2 * e₁) * P₂ ^ (2 * e₂) ≤ n := by
    have h1 : P₁ ^ (2 * e₁) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₁) 2
    have h2 : P₂ ^ (2 * e₂) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₂) 2
    have hcop : Nat.Coprime (P₁ ^ (2 * e₁)) (P₂ ^ (2 * e₂)) :=
      ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow (2 * e₁) (2 * e₂)
    exact Nat.le_of_dvd hperf.2 (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (hcop.mul_dvd_of_dvd_of_dvd h1 h2) _)
  by_cases he1_2 : 2 ≤ e₁
  · have h42 : P₁ ^ 4 * P₂ ^ 2 ≤ n :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
        (Nat.pow_le_pow_right hP₂_pr.pos (by omega))) hprod_le
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have hlt : (P₁ * P₂) ^ 3 < P₁ ^ 4 * P₂ ^ 2 := by
        calc (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ :=
              Nat.mul_lt_mul_of_pos_left hP₂_lt_P₁
                (Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2))
          _ = P₁ ^ 4 * P₂ ^ 2 := by ring
      have hn1 : n < 2 ^ 3 * n ^ 1 := by rw [pow_one]; have := hperf.2; omega
      exact lt_trans (lt_of_lt_of_le hlt h42) hn1
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  · by_cases he2_2 : 2 ≤ e₂
    · have h24 : P₁ ^ 2 * P₂ ^ 4 ≤ n :=
        le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
          (Nat.pow_le_pow_right hP₂_pr.pos (by omega))) hprod_le
      have h8 : (P₁ * P₂) ^ 8 < 2 ^ 8 * n ^ 3 := by
        have hlt : (P₁ * P₂) ^ 8 < n ^ 3 := by
          have hsq : (P₁ ^ 2 * P₂ ^ 4) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h24 2
          calc (P₁ * P₂) ^ 8 = (P₁ ^ 2 * P₂ ^ 4) ^ 2 * P₁ ^ 4 := by ring
            _ < (P₁ ^ 2 * P₂ ^ 4) ^ 2 * n :=
                Nat.mul_lt_mul_of_pos_left hP₁_4
                  (pow_pos (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 4)) 2)
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hsq
            _ = n ^ 3 := by ring
        exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (by decide))
      exact pow_lift_two_bound hperf.2 (by decide) h8 (by decide)
    · have he1_eq1 : e₁ = 1 := by omega
      have he2_eq1 : e₂ = 1 := by omega
      obtain ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A⟩ := coprime_pow_mul_div_dawn hperf P hP₂_m he2_eq1
      set A := n / P₂ ^ 2
      have hP₁_sq_dvd : P₁ ^ 2 ∣ A := by
        have h := hq_dvd_A P₁ hP₁_m hP₂_lt_P₁.ne'
        change P₁ ^ (2 * e₁) ∣ A at h
        rwa [he1_eq1, mul_one] at h
      have hsum_lt_P₁2 : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 := by
        have h2 : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_dawn hP₂_od hP₁_od hP₂_lt_P₁
        have hsq : (P₂ + 2) ^ 2 ≤ P₁ ^ 2 := Nat.pow_le_pow_left h2 2
        have hexp : (P₂ + 2) ^ 2 = P₂ ^ 2 + 4 * P₂ + 4 := by ring
        omega
      have hP₁_sum_le : P₁ * (P₂ ^ 2 + P₂ + 1) ≤ A :=
        le_trans (lcm_bound_of_prime_pow_and_lt_dawn hP₁_pr hsum_lt_P₁2 (by omega))
          (Nat.le_of_dvd hA_pos (Nat.lcm_dvd hP₁_sq_dvd hσ_dvd_A))
      have h14 : P₁ * P₂ ^ 4 < n := by
        calc P₁ * P₂ ^ 4 = P₂ ^ 2 * (P₁ * P₂ ^ 2) := by ring
          _ < P₂ ^ 2 * (P₁ * (P₂ ^ 2 + P₂ + 1)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left (by omega) hP₁_pr.pos) (pow_pos hP₂_pr.pos 2)
          _ ≤ P₂ ^ 2 * A := Nat.mul_le_mul_left (P₂ ^ 2) hP₁_sum_le
          _ = n := hn_A.symm
      have h16 : (P₁ * P₂) ^ 16 < 2 ^ 16 * n ^ 7 := by
        have hlt : (P₁ * P₂) ^ 16 < n ^ 7 := by
          calc (P₁ * P₂) ^ 16 = (P₁ * P₂ ^ 4) ^ 4 * (P₁ ^ 4) ^ 3 := by ring
            _ < n ^ 4 * n ^ 3 :=
                Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h14 (by decide))
                  (Nat.pow_lt_pow_left hP₁_4 (by decide))
            _ = n ^ 7 := by ring
        exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (by decide))
      exact pow_lift_two_bound hperf.2 (by decide) h16 (by decide)

/-- Case 2 of `6/13` on `P₁ * P₂`: `5 ≤ P.α` and `P.p ∈ {P₁, P₂}`. -/
private theorem top_two_6_13_case2_dawn {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime)
    (hP₂_lt_P₁ : P₂ < P₁) (hp_in : P.p = P₁ ∨ P.p = P₂) :
    (P₁ * P₂) ^ 13 < 2 ^ 13 * n ^ 6 := by
  rcases hp_in with hp1 | hp2
  · obtain ⟨hP₂_m, _⟩ := non_euler_mem_m_dawn P hP₂_mem (by omega)
    have hle : P₁ ^ 5 * P₂ ^ 2 ≤ n := Nat.le_of_dvd hperf.2 (by
      conv_rhs => rw [P.hn_eq]
      exact mul_dvd_mul (by rw [hp1]; exact Nat.pow_dvd_pow P₁ hα5)
        (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₂_m) 2))
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have hlt : (P₁ * P₂) ^ 3 < P₁ ^ 5 * P₂ ^ 2 := by
        have hP2_lt_P1_sq : P₂ < P₁ ^ 2 := by nlinarith [hP₁_pr.two_le]
        calc (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hP2_lt_P1_sq
                (Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2))
          _ = P₁ ^ 5 * P₂ ^ 2 := by ring
      have hn1 : n < 2 ^ 3 * n ^ 1 := by rw [pow_one]; have := hperf.2; omega
      exact lt_trans (lt_of_lt_of_le hlt hle) hn1
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  · obtain ⟨hP₁_m, _⟩ := non_euler_mem_m_dawn P hP₁_mem (by omega)
    have hP₁_4 : P₁ ^ 4 < n :=
      non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem (by omega)
    have hle : P₁ ^ 2 * P₂ ^ 5 ≤ n := Nat.le_of_dvd hperf.2 (by
      conv_rhs => rw [P.hn_eq]
      rw [mul_comm (P₁ ^ 2)]
      exact mul_dvd_mul (by rw [hp2]; exact Nat.pow_dvd_pow P₂ hα5)
        (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2))
    have h20 : (P₁ * P₂) ^ 20 < 2 ^ 20 * n ^ 7 := by
      have hlt : (P₁ * P₂) ^ 20 < n ^ 7 := by
        calc (P₁ * P₂) ^ 20 = (P₁ ^ 4) ^ 3 * (P₁ ^ 2 * P₂ ^ 5) ^ 4 := by ring
          _ < n ^ 3 * (P₁ ^ 2 * P₂ ^ 5) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hP₁_4 (by decide))
                (pow_pos (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 5)) 4)
          _ ≤ n ^ 3 * n ^ 4 := Nat.mul_le_mul_left (n ^ 3) (Nat.pow_le_pow_left hle 4)
          _ = n ^ 7 := by ring
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (by decide))
    exact pow_lift_two_bound hperf.2 (by decide) h20 (by decide)

/-- Case 3 of `6/13` on `P₁ * P₂`: `P.α = 1` and `P.p = P₂`. -/
private theorem top_two_6_13_case3_dawn {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime)
    (hP₂_pr : P₂.Prime) (hP₂_lt_P₁ : P₂ < P₁) (hp2 : P.p = P₂) :
    (P₁ * P₂) ^ 13 < 2 ^ 13 * n ^ 6 := by
  obtain ⟨hP₁_m, he1_1⟩ := non_euler_mem_m_dawn P hP₁_mem (by omega)
  set e₁ := P.m.factorization P₁
  set h := (P.p + 1) / 2
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hm2_hd : P.m ^ 2 = h * P.index := by
    have h1 : 2 * P.m ^ 2 = 2 * (h * P.index) := by
      calc 2 * P.m ^ 2 = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_dawn P hα1).symm
        _ = P.index * (2 * h) := by rw [← h2h]
        _ = 2 * (h * P.index) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) h1
  have hcop_P1_h : Nat.Coprime P₁ h :=
    hP₁_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd hh_pos hdvd; omega
  have hP1_dvd_d : P₁ ^ (2 * e₁) ∣ P.index := by
    have h1 : P₁ ^ (2 * e₁) ∣ h * P.index := by
      rw [← hm2_hd, mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₁) 2
    exact (hcop_P1_h.pow_left (2 * e₁)).dvd_of_dvd_mul_left h1
  have h2n_eq : 2 * n = P₂ * (P₂ + 1) * P.index := by
    rw [← hp2]; exact two_mul_n_eq_p_p1_index_dawn P hα1
  have h_from_P1_4_le_d : P₁ ^ 4 ≤ P.index → (P₁ * P₂) ^ 13 < 2 ^ 13 * n ^ 6 := by
    intro hle_d
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have h1 : P₁ ^ 4 * P₂ ^ 2 < 2 * n := by
        rw [h2n_eq]
        calc P₁ ^ 4 * P₂ ^ 2 ≤ P.index * P₂ ^ 2 := Nat.mul_le_mul_right (P₂ ^ 2) hle_d
          _ = P₂ * (P₂ * P.index) := by ring
          _ < (P₂ + 1) * (P₂ * P.index) :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                (Nat.mul_pos hP₂_pr.pos (index_pos_dawn P))
          _ = P₂ * (P₂ + 1) * P.index := by ring
      have h2 : (P₁ * P₂) ^ 3 < P₁ ^ 4 * P₂ ^ 2 := by
        calc (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ :=
              Nat.mul_lt_mul_of_pos_left hP₂_lt_P₁
                (Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2))
          _ = P₁ ^ 4 * P₂ ^ 2 := by ring
      rw [pow_one]; omega
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  by_cases he1_2 : 2 ≤ e₁
  · exact h_from_P1_4_le_d
      (le_trans (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
        (Nat.le_of_dvd (index_pos_dawn P) hP1_dvd_d))
  · have he1_eq1 : e₁ = 1 := by omega
    by_cases hp_dvd : P.p ∣ P₁ ^ 2 + P₁ + 1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
        alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₁_m he1_eq1 hp_dvd
      set t := σ 1 ((P.m / P₁) ^ 2) / P₁ ^ 2
      have h41_lt : P₁ ^ 4 * P₂ < n := by
        have hmul : 2 * (P₁ ^ 4 * P₂) < 2 * n := by
          rw [h2n, hp2]
          have h1 : P₁ ^ 4 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
            calc P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
              _ < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
                  Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
          have h2 : 2 * P₂ < t * (P₂ + 1) := by
            have h32 : 3 * P₂ ≤ t * P₂ := Nat.mul_le_mul_right P₂ ht3
            have h3lt : t * P₂ < t * (P₂ + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
            omega
          calc 2 * (P₁ ^ 4 * P₂) = P₁ ^ 4 * (2 * P₂) := by ring
            _ < (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) * (t * (P₂ + 1)) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
            _ = P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * t * (P₂ + 1) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h5 : (P₁ * P₂) ^ 5 < 2 ^ 5 * n ^ 2 := by
        have hlt : (P₁ * P₂) ^ 5 < n ^ 2 := by
          calc (P₁ * P₂) ^ 5 = (P₁ ^ 5 * P₂ ^ 2) * P₂ ^ 3 := by ring
            _ < (P₁ ^ 5 * P₂ ^ 2) * P₁ ^ 3 :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                  (Nat.mul_pos (pow_pos hP₁_pr.pos 5) (pow_pos hP₂_pr.pos 2))
            _ = (P₁ ^ 4 * P₂) ^ 2 := by ring
            _ < n ^ 2 := Nat.pow_lt_pow_left h41_lt (by decide)
        exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (by decide))
      exact pow_lift_two_bound hperf.2 (by decide) h5 (by decide)
    · have hσ_dvd_d : P₁ ^ 2 + P₁ + 1 ∣ P.index := by
        have hm_split : P.m = P₁ * (P.m / P₁) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
        have hcop_P1_div : Nat.Coprime P₁ (P.m / P₁) := by
          refine hP₁_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
          have h2dvd : P₁ ^ 2 ∣ P.m := by rw [hm_split, sq]; exact mul_dvd_mul_left P₁ hdiv
          have h2le : 2 ≤ P.m.factorization P₁ :=
            (hP₁_pr.pow_dvd_iff_le_factorization (m_pos_dawn P).ne').mp h2dvd
          omega
        have hσ_dvd_σm : P₁ ^ 2 + P₁ + 1 ∣ σ 1 (P.m ^ 2) := by
          have hm2_eq : P.m ^ 2 = P₁ ^ 2 * (P.m / P₁) ^ 2 := by
            conv_lhs => rw [hm_split]
            ring
          rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_P1_div.pow 2 2),
            sigma_prime_pow_two_eq_dawn hP₁_pr]
          exact dvd_mul_right _ _
        rw [sigma_m_sq_eq_pow_mul_index_dawn P, hα1, pow_one] at hσ_dvd_σm
        exact (P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd).symm.dvd_of_dvd_mul_left hσ_dvd_σm
      have hcop_P1_sum : Nat.Coprime (P₁ ^ 2) (P₁ ^ 2 + P₁ + 1) := by
        refine (hP₁_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left 2
        have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
        exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hdvd)
      have hP1_sq_dvd : P₁ ^ 2 ∣ P.index := by simpa only [he1_eq1, mul_one] using hP1_dvd_d
      have hprod_dvd : P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) ∣ P.index :=
        hcop_P1_sum.mul_dvd_of_dvd_of_dvd hP1_sq_dvd hσ_dvd_d
      have hle_d : P₁ ^ 4 ≤ P.index := by
        have h1 : P₁ ^ 4 ≤ P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
          calc P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
            _ ≤ P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := Nat.mul_le_mul_left (P₁ ^ 2) (by omega)
        exact le_trans h1 (Nat.le_of_dvd (index_pos_dawn P) hprod_dvd)
      exact h_from_P1_4_le_d hle_d

/-- Case 4 of `6/13` on `P₁ * P₂`: `P.α = 1` and `P.p = P₁`. -/
private theorem top_two_6_13_case4_dawn {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime)
    (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    (P₁ * P₂) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧ (P₁ * P₂) ^ 13 < 38095 * n ^ 6 := by
  obtain ⟨hP₂_m, he2_1⟩ := non_euler_mem_m_dawn P hP₂_mem (by omega)
  have hP₁_3 : P₁ ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
  have hP₂_4 : P₂ ^ 4 < n :=
    non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₂_mem (by omega)
  set e₂ := P.m.factorization P₂
  by_cases hp_dvd_P2 : P.p ∣ σ 1 (P₂ ^ (2 * e₂))
  · -- Subcase 4A: `P.p ∣ σ 1 (P₂ ^ (2 * e₂))`
    by_cases he2_2 : 2 ≤ e₂
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp2P2_lt⟩ :=
        alpha_one_euler_gen_tprime_bounds_dawn hodd hperf P hα1 hP₂_m hp_dvd_P2
      have h24 : P₁ ^ 2 * P₂ ^ 4 < 4 * n := by
        rw [← hp1]
        exact lt_of_le_of_lt
          (Nat.mul_le_mul_left (P.p ^ 2) (Nat.pow_le_pow_right hP₂_pr.pos (by omega))) hp2P2_lt
      have h12 : 1 * (P₁ * P₂) ^ 12 < 576 * n ^ 5 := by
        have ha : (P₁ ^ 3) ^ 2 < 9 * n ^ 2 := by
          have h := Nat.pow_lt_pow_left hP₁_3 (by decide : 2 ≠ 0)
          have hrhs : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
          rwa [hrhs] at h
        have hb : (P₁ ^ 2 * P₂ ^ 4) ^ 3 < 64 * n ^ 3 := by
          have h := Nat.pow_lt_pow_left h24 (by decide : 3 ≠ 0)
          have hrhs : (4 * n) ^ 3 = 64 * n ^ 3 := by ring
          rwa [hrhs] at h
        calc 1 * (P₁ * P₂) ^ 12 = (P₁ ^ 3) ^ 2 * (P₁ ^ 2 * P₂ ^ 4) ^ 3 := by ring
          _ < (9 * n ^ 2) * (64 * n ^ 3) := Nat.mul_lt_mul_of_lt_of_lt ha hb
          _ = 576 * n ^ 5 := by ring
      exact top_two_world_of_pow_13_two_dawn
        (pow_lift_two_bound_mul hperf.2 (by decide) h12 (by norm_num) (by decide))
    · have he2_eq1 : e₂ = 1 := by omega
      have hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1 := by
        rwa [he2_eq1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr] at hp_dvd_P2
      have htp := alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
        hodd hperf P hα1 hP₂_m he2_eq1 hp_dvd_sum
      rw [← hp1]
      exact ⟨htp.2.2.1, htp.2.2.2.1⟩
  · -- Subcase 4B: `¬ (P.p ∣ σ 1 (P₂ ^ (2 * e₂)))`, extract Euler generator `q < P₂`
    obtain ⟨q, _, _, k, _, hq_m, hq_pr, _, _, _, he_eq, _, _, _, hσq_eq, _, _, _,
      _, _, _, _, _⟩ := alpha_one_euler_gen_decomp hodd hperf P hα1
    have hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
      ⟨k, by rw [← he_eq, hσq_eq, mul_comm]⟩
    have hq_ne_P2 : q ≠ P₂ := fun heq ↦ hp_dvd_P2 (by dsimp only [e₂]; rwa [← heq])
    have hq_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hq_m
    have hq_ne_P1 : q ≠ P₁ :=
      fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 ((heq.trans hp1.symm) ▸ hq_m)
    have hq_lt_P2 : q < P₂ := lt_of_le_of_ne (hle_P₂ q hq_n hq_ne_P1) hq_ne_P2
    obtain ⟨_, _, _, hm_eq, hm'_pos, _, h2h, hh_pos, hh_eq, hw_pos, _,
      _, hm'2_wt', ht'_pos, hd_qt', hp3t'_lt, _⟩ :=
      alpha_one_euler_gen_tprime_bounds_dawn hodd hperf P hα1 hq_m hp_dvd_q
    set m' := P.m / q ^ P.m.factorization q
    set h := (P.p + 1) / 2
    set c := h.factorization q
    set w := h / q ^ c
    set t' := m' ^ 2 / w
    have h_of_P2_sq_le_t' : P₂ ^ 2 ≤ t' → (P₁ * P₂) ^ 13 < 2 ^ 13 * n ^ 6 := by
      intro hle
      have h32 : P₁ ^ 3 * P₂ ^ 2 < 6 * n := by
        rw [← hp1]; exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 3) hle) hp3t'_lt
      have h12 : 1 * (P₁ * P₂) ^ 12 < 1296 * n ^ 5 := by
        have ha : (P₁ ^ 3 * P₂ ^ 2) ^ 4 < 1296 * n ^ 4 := by
          have h' := Nat.pow_lt_pow_left h32 (by decide : 4 ≠ 0)
          have hrhs : (6 * n) ^ 4 = 1296 * n ^ 4 := by ring
          rwa [hrhs] at h'
        calc 1 * (P₁ * P₂) ^ 12 = (P₁ ^ 3 * P₂ ^ 2) ^ 4 * P₂ ^ 4 := by ring
          _ < (1296 * n ^ 4) * n := Nat.mul_lt_mul_of_lt_of_lt ha hP₂_4
          _ = 1296 * n ^ 5 := by ring
      exact pow_lift_two_bound_mul hperf.2 (by decide) h12 (by norm_num) (by decide)
    set a := h.factorization P₂
    have hq_fact_P2 : q.factorization P₂ = 0 := by
      rw [Nat.factorization_eq_zero_iff]; right; left
      intro hdvd; exact hq_ne_P2 ((Nat.prime_dvd_prime_iff_eq hP₂_pr hq_pr).mp hdvd).symm
    have hm'_fact_P2 : m'.factorization P₂ = e₂ := by
      have h1 : P.m.factorization P₂ = (q ^ P.m.factorization q * m').factorization P₂ := by rw [← hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero _ hq_pr.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fact_P2, smul_zero, zero_add] at h1
      exact h1.symm
    have hw_fact_P2 : w.factorization P₂ = a := by
      have h1 : h.factorization P₂ = (q ^ c * w).factorization P₂ := by rw [← hh_eq]
      rw [Nat.factorization_mul (pow_ne_zero c hq_pr.ne_zero) hw_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fact_P2, smul_zero, zero_add] at h1
      exact h1.symm
    have hval_bal : a + t'.factorization P₂ = 2 * e₂ := by
      have h1 : (m' ^ 2).factorization P₂ = (w * t').factorization P₂ := by rw [hm'2_wt']
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm'_fact_P2,
        Nat.factorization_mul hw_pos.ne' ht'_pos.ne', add_apply, hw_fact_P2] at h1
      exact h1.symm
    apply top_two_world_of_pow_13_two_dawn
    by_cases ha3 : 3 ≤ a
    · have h2P2_3_le : 2 * P₂ ^ 3 ≤ P₁ + 1 := by
        have hle := Nat.le_of_dvd hh_pos
          (dvd_trans (Nat.pow_dvd_pow P₂ ha3) (Nat.ordProj_dvd h P₂))
        omega
      have hP1_5 : 5 ≤ P₁ := by have := P.hp_prime.two_le; have := P.hp4; omega
      have h53 : 5 * P₂ ^ 3 ≤ 3 * P₁ := by
        have h1 : 5 * (2 * P₂ ^ 3) ≤ 5 * (P₁ + 1) := Nat.mul_le_mul_left 5 h2P2_3_le
        have h2 : 5 * (P₁ + 1) ≤ 6 * P₁ := by omega
        omega
      have h9 : 5 ^ 3 * (P₁ * P₂) ^ 9 < 3 ^ 7 * n ^ 4 := by
        have hc3 : 5 ^ 3 * P₂ ^ 9 ≤ 3 ^ 3 * P₁ ^ 3 := by
          have h' := Nat.pow_le_pow_left h53 3
          have hlhs : (5 * P₂ ^ 3) ^ 3 = 5 ^ 3 * P₂ ^ 9 := by ring
          have hrhs : (3 * P₁) ^ 3 = 3 ^ 3 * P₁ ^ 3 := by ring
          rwa [hlhs, hrhs] at h'
        have hp12 : P₁ ^ 12 < 3 ^ 4 * n ^ 4 := by
          have h' := Nat.pow_lt_pow_left hP₁_3 (by decide : 4 ≠ 0)
          have hlhs : (P₁ ^ 3) ^ 4 = P₁ ^ 12 := by ring
          have hrhs : (3 * n) ^ 4 = 3 ^ 4 * n ^ 4 := by ring
          rwa [hlhs, hrhs] at h'
        calc 5 ^ 3 * (P₁ * P₂) ^ 9 = (5 ^ 3 * P₂ ^ 9) * P₁ ^ 9 := by ring
          _ ≤ (3 ^ 3 * P₁ ^ 3) * P₁ ^ 9 := Nat.mul_le_mul_right (P₁ ^ 9) hc3
          _ = 3 ^ 3 * P₁ ^ 12 := by ring
          _ < 3 ^ 3 * (3 ^ 4 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hp12 (by decide)
          _ = 3 ^ 7 * n ^ 4 := by ring
      exact pow_lift_two_bound_mul hperf.2 (by decide) h9 (by norm_num) (by decide)
    · by_cases he2_2 : 2 ≤ e₂
      · exact h_of_P2_sq_le_t' (Nat.le_of_dvd ht'_pos
          ((hP₂_pr.pow_dvd_iff_le_factorization ht'_pos.ne').mpr (by omega)))
      · have he2_eq1 : e₂ = 1 := by omega
        have hσ_P2_dvd_d : P₂ ^ 2 + P₂ + 1 ∣ P.index := by
          have hm_split : P.m = P₂ * (P.m / P₂) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
          have hcop_P2_div : Nat.Coprime P₂ (P.m / P₂) := by
            refine hP₂_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
            have h2dvd : P₂ ^ 2 ∣ P.m := by rw [hm_split, sq]; exact mul_dvd_mul_left P₂ hdiv
            have h2le : 2 ≤ P.m.factorization P₂ :=
              (hP₂_pr.pow_dvd_iff_le_factorization (m_pos_dawn P).ne').mp h2dvd
            omega
          have hσ_dvd_σm : P₂ ^ 2 + P₂ + 1 ∣ σ 1 (P.m ^ 2) := by
            have hm2_eq : P.m ^ 2 = P₂ ^ 2 * (P.m / P₂) ^ 2 := by
              conv_lhs => rw [hm_split]
              ring
            rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_P2_div.pow 2 2),
              sigma_prime_pow_two_eq_dawn hP₂_pr]
            exact dvd_mul_right _ _
          rw [sigma_m_sq_eq_pow_mul_index_dawn P, hα1, pow_one] at hσ_dvd_σm
          have hp_ndvd_sum : ¬ (P.p ∣ P₂ ^ 2 + P₂ + 1) := fun hdvd ↦
            hp_dvd_P2 (by rwa [he2_eq1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr])
          exact (P.hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_sum).symm.dvd_of_dvd_mul_left hσ_dvd_σm
        have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases ha_cases with ha0 | ha1 | ha2
        · exact h_of_P2_sq_le_t' (Nat.le_of_dvd ht'_pos
            ((hP₂_pr.pow_dvd_iff_le_factorization ht'_pos.ne').mpr (by omega)))
        · have hP2_dvd_t' : P₂ ∣ t' :=
            (hP₂_pr.dvd_iff_one_le_factorization ht'_pos.ne').mpr (by omega)
          have h31 : P₁ ^ 3 * P₂ < 6 * n := by
            rw [← hp1]
            exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 3) (Nat.le_of_dvd ht'_pos hP2_dvd_t'))
              hp3t'_lt
          have hP2_dvd_d : P₂ ∣ P.index := by rw [hd_qt']; exact dvd_mul_of_dvd_right hP2_dvd_t' _
          have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
            refine hP₂_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
            have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
            exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hdvd)
          have hP2_3_lt_d : P₂ ^ 3 < P.index := by
            have hdvd := hcop_P2_sum.mul_dvd_of_dvd_of_dvd hP2_dvd_d hσ_P2_dvd_d
            have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
              calc P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
                _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
            exact lt_of_lt_of_le hlt (Nat.le_of_dvd (index_pos_dawn P) hdvd)
          have h23 : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
            rw [two_mul_n_eq_p_p1_index_dawn P hα1, hp1]
            calc P₁ ^ 2 * P₂ ^ 3 = P₁ * (P₁ * P₂ ^ 3) := by ring
              _ < (P₁ + 1) * (P₁ * P₂ ^ 3) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                    (Nat.mul_pos (by omega) (pow_pos hP₂_pr.pos 3))
              _ = P₁ * (P₁ + 1) * P₂ ^ 3 := by ring
              _ < P₁ * (P₁ + 1) * P.index :=
                  Nat.mul_lt_mul_of_pos_left hP2_3_lt_d (Nat.mul_pos (by omega) (by omega))
          have h7 : 1 * (P₁ * P₂) ^ 7 < 24 * n ^ 3 := by
            have hb : (P₁ ^ 2 * P₂ ^ 3) ^ 2 < 4 * n ^ 2 := by
              have h' := Nat.pow_lt_pow_left h23 (by decide : 2 ≠ 0)
              have hrhs : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
              rwa [hrhs] at h'
            calc 1 * (P₁ * P₂) ^ 7 = (P₁ ^ 3 * P₂) * (P₁ ^ 2 * P₂ ^ 3) ^ 2 := by ring
              _ < (6 * n) * (4 * n ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h31 hb
              _ = 24 * n ^ 3 := by ring
          exact pow_lift_two_bound_mul hperf.2 (by decide) h7 (by norm_num) (by decide)
        · have hP2_sq_dvd_h : P₂ ^ 2 ∣ h :=
            (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
          by_cases hq_dvd_P2 : q ∣ P₂ ^ 2 + P₂ + 1
          · have hsub := (subcase_4b_refined_bounds_dawn hodd hperf P hα1 hq_m hP₂_m hq_lt_P2
              hp_dvd_q he2_eq1 hP2_sq_dvd_h hq_dvd_P2).2.1
            rwa [hp1] at hsub
          · have hcop_q_sum : Nat.Coprime (q ^ (2 * P.m.factorization q - c)) (P₂ ^ 2 + P₂ + 1) :=
              (hq_pr.coprime_iff_not_dvd.mpr hq_dvd_P2).pow_left _
            have hsum_dvd_t' : P₂ ^ 2 + P₂ + 1 ∣ t' := by
              rw [hd_qt'] at hσ_P2_dvd_d
              exact hcop_q_sum.symm.dvd_of_dvd_mul_left hσ_P2_dvd_d
            exact h_of_P2_sq_le_t'
              (le_trans (by omega : P₂ ^ 2 ≤ P₂ ^ 2 + P₂ + 1) (Nat.le_of_dvd ht'_pos hsum_dvd_t'))

/-- **[Block 1 — Theorem 2 (GLOBAL UNCONDITIONAL `6/13` WORLD RECORD ON `P₁(n) * P₂(n)`)]**:
For every odd perfect number `n`, the product of its two largest prime factors satisfies BOTH:
- `(P₁(n) * P₂(n)) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12`
- `(P₁(n) * P₂(n)) ^ 13 < 38095 * n ^ 6` (`6/13 ≈ 0.46154 < 12/25 = 0.48000`). -/
theorem odd_perfect_top_two_primes_prod_six_thirteenths_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 26 <
      2 ^ 13 * 3 ^ 11 * n ^ 12 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 13 < 38095 * n ^ 6 := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_pr, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂ :=
    (primeFactors_le_top_two_dawn (by omega)).2
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases hP₁_eq : P₁ = P.p
  · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · exact top_two_6_13_case4_dawn hodd hperf P hα1 hP₁_mem hP₂_mem hP₂_pr
        hP₂_lt_P₁ hP₁_eq.symm hle_P₂
    · exact top_two_world_of_pow_13_two_dawn
        (top_two_6_13_case2_dawn hodd hperf P hα5 hP₁_mem hP₁_pr hP₂_mem hP₂_pr
          hP₂_lt_P₁ (Or.inl hP₁_eq.symm))
  · by_cases hP₂_eq : P₂ = P.p
    · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · exact top_two_world_of_pow_13_two_dawn
          (top_two_6_13_case3_dawn hodd hperf P hα1 hP₁_mem hP₁_pr hP₂_pr
            hP₂_lt_P₁ hP₂_eq.symm)
      · exact top_two_world_of_pow_13_two_dawn
          (top_two_6_13_case2_dawn hodd hperf P hα5 hP₁_mem hP₁_pr hP₂_mem hP₂_pr
            hP₂_lt_P₁ (Or.inr hP₂_eq.symm))
    · exact top_two_world_of_pow_13_two_dawn
        (top_two_6_13_case1_dawn hodd hperf P hP₁_mem hP₁_pr hP₁_od
          hP₂_mem hP₂_pr hP₂_od hP₂_lt_P₁ hP₁_eq hP₂_eq)

/-! ### Block 2A — Shared Top-Three Cases (`≤ 13/24`) & Fast Zero-`S`-Splitting `15/26` World Record -/

private theorem sigma_m_sq_eq_prod_components_dawn {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_dawn P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem m_sq_eq_h_mul_index_dawn {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    2 * ((P.p + 1) / 2) = P.p + 1 ∧ P.m ^ 2 = ((P.p + 1) / 2) * P.index := by
  set h : ℕ := (P.p + 1) / 2
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm2 : P.m ^ 2 = h * P.index := by
    have hmul : 2 * P.m ^ 2 = 2 * (h * P.index) := by
      calc 2 * P.m ^ 2 = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_dawn P hα1).symm
        _ = P.index * (2 * h) := by rw [← h2h]
        _ = 2 * (h * P.index) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
  exact ⟨h2h, hm2⟩

private theorem mem_m_of_ne_p_dawn {n r : ℕ} (P : OddPerfectParams n)
    (hr_mem : r ∈ n.primeFactors) (hr_nep : r ≠ P.p) :
    r ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization r ∧
    r ^ (2 * P.m.factorization r) ∣ P.m ^ 2 ∧ r ^ 2 ∣ P.m ^ 2 := by
  obtain ⟨hr_m, he1⟩ := non_euler_mem_m_dawn P hr_mem hr_nep
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_m
  have hr_pow_dvd : r ^ (2 * P.m.factorization r) ∣ P.m ^ 2 := by
    rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m r) 2
  exact ⟨hr_m, he1, hr_pow_dvd, pow_dvd_pow_of_dvd hr_dvd_m 2⟩

private theorem sq_add_self_add_one_lt_sq_dawn {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a ^ 2 + a + 1 < b ^ 2 := by
  have h1 : a + 2 ≤ b := odd_prime_ge_of_gt_dawn ha hb hab
  have h2 : (a + 2) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
  omega

private theorem prime_coprime_sq_add_self_add_one_dawn {q : ℕ} (hq : q.Prime) :
    Nat.Coprime q (q ^ 2 + q + 1) := by
  refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hq_dvd : q ∣ q ^ 2 + q := by rw [sq]; exact dvd_add (dvd_mul_left q q) dvd_rfl
  exact hq.not_dvd_one ((Nat.dvd_add_right hq_dvd).mp hdvd)

private theorem le_mul_of_dvd_mul_prime_sq_dawn {a q t : ℕ} (hq : q.Prime)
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
      calc g * (t * (q ^ 2 / g)) = t * (q ^ 2 / g * g) := by ring
        _ = t * q ^ 2 := by rw [Nat.div_mul_cancel hg_dvd_q2]
        _ = a * c := hc
        _ = (a / g * g) * c := by rw [Nat.div_mul_cancel hg_dvd_a]
        _ = g * (a / g * c) := by ring
    exact Nat.mul_left_cancel hg_pos hmul
  have hdiv_le_t : a / g ≤ t := Nat.le_of_dvd ht_pos (hcop.dvd_of_dvd_mul_right hdvd_div)
  calc a = a / g * g := (Nat.div_mul_cancel hg_dvd_a).symm
    _ ≤ t * q := Nat.mul_le_mul hdiv_le_t hg_le_q

private theorem sigma_comp_dvd_index_dawn {n r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_m : r ∈ P.m.primeFactors)
    (hndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.index := by
  have hprod : P.p * P.index = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    calc P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
      _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_dawn P).symm
      _ = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) :=
          sigma_m_sq_eq_prod_components_dawn P
  have hdvd_prod : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p * P.index := by
    rw [hprod]; exact Finset.dvd_prod_of_mem _ hr_m
  exact (P.hp_prime.coprime_iff_not_dvd.mpr hndvd).symm.dvd_of_dvd_mul_left hdvd_prod

private theorem two_sigma_comp_dvd_index_dawn {n r₁ r₂ : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hr₁_m : r₁ ∈ P.m.primeFactors) (hr₂_m : r₂ ∈ P.m.primeFactors)
    (hne : r₁ ≠ r₂)
    (hndvd₁ : ¬ (P.p ∣ σ 1 (r₁ ^ (2 * P.m.factorization r₁))))
    (hndvd₂ : ¬ (P.p ∣ σ 1 (r₂ ^ (2 * P.m.factorization r₂)))) :
    σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) ∣ P.index := by
  classical
  have hsub : ({r₁, r₂} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr₁_m
    · exact hr₂_m
  have hprod : P.p * P.index = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    calc P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
      _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_dawn P).symm
      _ = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) :=
          sigma_m_sq_eq_prod_components_dawn P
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
  exact (P.hp_prime.coprime_iff_not_dvd.mpr hndvd_mul).symm.dvd_of_dvd_mul_left hdvd_prod

private theorem sigma_sq_dvd_sigma_sq_of_fact_one_dawn {m' r : ℕ} (hm'_pos : 0 < m')
    (hr_m' : r ∈ m'.primeFactors) (hr_e1 : m'.factorization r = 1) :
    r ^ 2 + r + 1 ∣ σ 1 (m' ^ 2) := by
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
  set M : ℕ := m' / r
  have hm'_eq : m' = r * M := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr_m')).symm
  have hr_ndvd_M : ¬ (r ∣ M) := by
    intro hdiv
    have hr2 : r ^ 2 ∣ m' := by rw [hm'_eq, sq]; exact mul_dvd_mul_left r hdiv
    have hle : 2 ≤ m'.factorization r := (hr_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mp hr2
    omega
  have hcop : Nat.Coprime r M := hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_M
  have hm'2 : m' ^ 2 = r ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
  rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2),
    sigma_prime_pow_two_eq_dawn hr_pr]
  exact dvd_mul_right _ _

private theorem mem_div_prime_of_ne_dawn {m q m' r : ℕ} (hm'_pos : 0 < m')
    (hq_pr : q.Prime) (hm_eq : m = q * m') (hr_m : r ∈ m.primeFactors) (hne : r ≠ q) :
    r ∈ m'.primeFactors ∧ m'.factorization r = m.factorization r := by
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hcop : Nat.Coprime r q := (Nat.coprime_primes hr_pr hq_pr).mpr hne
  have hr_dvd_m' : r ∣ m' := hcop.dvd_of_dvd_mul_left (hm_eq ▸ Nat.dvd_of_mem_primeFactors hr_m)
  have hr_m' : r ∈ m'.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_m', hm'_pos.ne'⟩
  have hq_fact : q.factorization r = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left
    intro hdvd; exact hne ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp hdvd)
  have hfact : m.factorization r = m'.factorization r := by
    rw [hm_eq, Nat.factorization_mul hq_pr.ne_zero hm'_pos.ne', add_apply, hq_fact, zero_add]
  exact ⟨hr_m', hfact.symm⟩

private theorem lift_sq_four_mul_to_24_dawn {a n : ℕ} (hn : 1 ≤ n) (h : a ^ 2 < 4 * n) :
    a ^ 24 < 2 ^ 24 * n ^ 13 := by
  have h1 : a ^ 2 < 2 ^ 2 * n ^ 1 := by simpa only [pow_one, show (2 : ℕ) ^ 2 = 4 by rfl] using h
  exact pow_lift_two_bound hn (by decide) h1 (by decide)

/-- Shared Cases 1–4 (`P.p ∉ {P₁, P₂, P₃}`, `5 ≤ P.α`, `P.p = P₃`, `P.p = P₂`):
always yields `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13` (pure `n ≥ 1`). -/
private theorem top_three_cases1to4_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₁_odd : Odd P₁) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (hnot : ¬ (P.α = 1 ∧ P.p = P₁)) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hP₁_pr : P₁.Prime := Nat.prime_of_mem_primeFactors hP₁_mem
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  have hm_pos : 0 < P.m := m_pos_dawn P
  by_cases hmem : P.p = P₁ ∨ P.p = P₂ ∨ P.p = P₃
  · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · rcases hmem with hp1 | hp2 | hp3
      · exact absurd ⟨hα1, hp1⟩ hnot
      · -- Case 4: `P.α = 1`, `P.p = P₂`
        obtain ⟨hP₁_m, hP₁_e1, hP₁_pow_dvd, hP₁_sq_dvd⟩ := mem_m_of_ne_p_dawn P hP₁_mem (by omega)
        obtain ⟨hP₃_m, _, _, _⟩ := mem_m_of_ne_p_dawn P hP₃_mem (by omega)
        set h : ℕ := (P.p + 1) / 2
        obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_dawn P hα1
        have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
        have hh_lt_p : h < P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
        have hcop1h : Nat.Coprime P₁ h :=
          hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hh_pos hd; omega
        have hP₃_sq_lt_P₁_sq : P₃ ^ 2 < P₁ ^ 2 :=
          Nat.pow_lt_pow_left (lt_trans hP₃_lt_P₂ hP₂_lt_P₁) (by decide)
        by_cases he1_2 : 2 ≤ P.m.factorization P₁
        · have hind_ge : P₁ ^ 4 ≤ P.index := Nat.le_of_dvd (index_pos_dawn P)
            ((hcop1h.pow_left 4).dvd_of_dvd_mul_left (hm2_hd ▸
              dvd_trans (Nat.pow_dvd_pow P₁ (by omega : 4 ≤ 2 * P.m.factorization P₁)) hP₁_pow_dvd))
          have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
            have h2n : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
              rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp2]
              calc (P₁ * P.p * P₃) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₃ ^ 2) := by ring
                _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₁ ^ 2) :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
                      (Nat.mul_lt_mul_of_pos_left hP₃_sq_lt_P₁_sq (pow_pos hP₁_pr.pos 2))
                _ = (P.p * (P.p + 1)) * P₁ ^ 4 := by ring
                _ ≤ (P.p * (P.p + 1)) * P.index := Nat.mul_le_mul_left _ hind_ge
            omega
          exact lift_sq_four_mul_to_24_dawn hperf.2 hsq
        · have he1_1 : P.m.factorization P₁ = 1 := by omega
          by_cases hp_dvd : P.p ∣ P₁ ^ 2 + P₁ + 1
          · obtain ⟨hm_eq, hm'_pos, _, _, _, _, _, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
              alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₁_m he1_1 hp_dvd
            set m' : ℕ := P.m / P₁
            set t : ℕ := σ 1 (m' ^ 2) / P₁ ^ 2
            obtain ⟨hP₃_m', _⟩ :=
              mem_div_prime_of_ne_dawn hm'_pos hP₁_pr hm_eq hP₃_m (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne
            by_cases he3_2 : 2 ≤ m'.factorization P₃
            · have hP₃4_dvd_m'2 : P₃ ^ 4 ∣ m' ^ 2 := by
                have h := pow_dvd_pow_of_dvd
                  ((hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mpr he3_2) 2
                rwa [← pow_mul] at h
              have hn_ge : P.p * P₁ ^ 2 * P₃ ^ 4 ≤ n := Nat.le_of_dvd hperf.2 (by
                conv_rhs => rw [P.hn_eq]
                change P.p * P₁ ^ 2 * P₃ ^ 4 ∣ P.p ^ P.α * P.m ^ 2
                rw [hα1, pow_one, hm_eq, mul_pow, mul_assoc]
                exact mul_dvd_mul_left P.p (mul_dvd_mul_left (P₁ ^ 2) hP₃4_dvd_m'2))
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
              have hpow4 : (P₁ * P₂ * P₃) ^ 4 < 2 ^ 4 * n ^ 2 := by
                have hp2_lt : P.p ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left (by omega : P.p < P₁) (by decide)
                have h2n2 : (P₁ * P₂ * P₃) ^ 4 < 2 * n ^ 2 := by
                  calc (P₁ * P₂ * P₃) ^ 4 = (P.p ^ 2 * P₁ ^ 4 * P₃ ^ 4) * P.p ^ 2 := by rw [← hp2]; ring
                    _ < (P.p ^ 2 * P₁ ^ 4 * P₃ ^ 4) * P₁ ^ 2 :=
                        Nat.mul_lt_mul_of_pos_left hp2_lt
                          (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₁_pr.pos 4))
                            (pow_pos hP₃_pr.pos 4))
                    _ = (P.p * P₁ ^ 4) * (P.p * P₁ ^ 2 * P₃ ^ 4) := by ring
                    _ < (2 * n) * (P.p * P₁ ^ 2 * P₃ ^ 4) :=
                        Nat.mul_lt_mul_of_pos_right h2n_gt
                          (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (pow_pos hP₁_pr.pos 2))
                            (pow_pos hP₃_pr.pos 4))
                    _ ≤ (2 * n) * n := Nat.mul_le_mul_left _ hn_ge
                    _ = 2 * n ^ 2 := by ring
                exact lt_trans h2n2 (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2 ^ 4) (pow_pos hperf.2 2))
              exact pow_lift_two_bound hperf.2 (by decide) hpow4 (by decide)
            · have he3_1 : m'.factorization P₃ = 1 := by
                have h1 : 1 ≤ m'.factorization P₃ :=
                  (hP₃_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₃_m')
                omega
              have hσ3_dvd : P₃ ^ 2 + P₃ + 1 ∣ t * P₁ ^ 2 := by
                rw [← hσm'_eq]; exact sigma_sq_dvd_sigma_sq_of_fact_one_dawn hm'_pos hP₃_m' he3_1
              have hP₃_sq_lt : P₃ ^ 2 < t * P₁ := by
                have hle := le_mul_of_dvd_mul_prime_sq_dawn hP₁_pr (by omega) (by omega)
                  (sq_add_self_add_one_lt_sq_dawn hP₃_odd hP₁_odd (lt_trans hP₃_lt_P₂ hP₂_lt_P₁)) hσ3_dvd
                omega
              have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
                have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
                  rw [h2n, ← hp2]
                  have h1 : P.p ^ 2 < P.p * P₁ := by
                    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) P.hp_prime.pos
                  have h2 : P₁ ^ 2 * P₁ ^ 2 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
                    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
                  calc (P₁ * P.p * P₃) ^ 2 = P₁ ^ 2 * (P.p ^ 2 * P₃ ^ 2) := by ring
                    _ < P₁ ^ 2 * ((P.p * P₁) * (t * P₁)) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 hP₃_sq_lt)
                          (pow_pos hP₁_pr.pos 2)
                    _ = (P₁ ^ 2 * P₁ ^ 2) * (t * P.p) := by ring
                    _ < (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) * (t * (P.p + 1)) :=
                        Nat.mul_lt_mul_of_lt_of_lt h2
                          (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega))
                    _ = P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * t * (P.p + 1) := by ring
                omega
              exact lift_sq_four_mul_to_24_dawn hperf.2 hsq
          · have hσ1_eq : σ 1 (P₁ ^ (2 * P.m.factorization P₁)) = P₁ ^ 2 + P₁ + 1 := by
              rw [he1_1, mul_one]; exact sigma_prime_pow_two_eq_dawn hP₁_pr
            have hσ1_dvd_ind : P₁ ^ 2 + P₁ + 1 ∣ P.index := by
              rw [← hσ1_eq]; exact sigma_comp_dvd_index_dawn P hα1 hP₁_m (by rwa [hσ1_eq])
            have hP₁2_dvd_ind : P₁ ^ 2 ∣ P.index :=
              (hcop1h.pow_left 2).dvd_of_dvd_mul_left (hm2_hd ▸ hP₁_sq_dvd)
            have hcop_1 : Nat.Coprime (P₁ ^ 2) (P₁ ^ 2 + P₁ + 1) :=
              (prime_coprime_sq_add_self_add_one_dawn hP₁_pr).pow_left 2
            have hind_gt : P₁ ^ 4 < P.index := by
              have hle := Nat.le_of_dvd (index_pos_dawn P)
                (hcop_1.mul_dvd_of_dvd_of_dvd hP₁2_dvd_ind hσ1_dvd_ind)
              have hlt : P₁ ^ 4 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
                calc P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
                  _ < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
                      Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₁_pr.pos 2)
              exact lt_of_lt_of_le hlt hle
            have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
              have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
                rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp2]
                calc (P₁ * P.p * P₃) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₃ ^ 2) := by ring
                  _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₁ ^ 2) :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
                        (Nat.mul_lt_mul_of_pos_left hP₃_sq_lt_P₁_sq (pow_pos hP₁_pr.pos 2))
                  _ = (P.p * (P.p + 1)) * P₁ ^ 4 := by ring
                  _ < (P.p * (P.p + 1)) * P.index :=
                      Nat.mul_lt_mul_of_pos_left hind_gt (Nat.mul_pos P.hp_prime.pos (Nat.succ_pos _))
              omega
            exact lift_sq_four_mul_to_24_dawn hperf.2 hsq
      · -- Case 3: `P.α = 1`, `P.p = P₃`
        have h1_d := (mem_m_of_ne_p_dawn P hP₁_mem (by omega)).2.2.2
        have h2_d := (mem_m_of_ne_p_dawn P hP₂_mem (by omega)).2.2.2
        set h : ℕ := (P.p + 1) / 2
        obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_dawn P hα1
        have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
        have hh_lt_p : h < P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
        have h1_ind : P₁ ^ 2 ∣ P.index :=
          ((hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
            have := Nat.le_of_dvd hh_pos hd; omega).pow_left 2).dvd_of_dvd_mul_left (hm2_hd ▸ h1_d)
        have h2_ind : P₂ ^ 2 ∣ P.index :=
          ((hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
            have := Nat.le_of_dvd hh_pos hd; omega).pow_left 2).dvd_of_dvd_mul_left (hm2_hd ▸ h2_d)
        have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
          ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow 2 2
        have hind_ge : P₁ ^ 2 * P₂ ^ 2 ≤ P.index :=
          Nat.le_of_dvd (index_pos_dawn P) (hcop12.mul_dvd_of_dvd_of_dvd h1_ind h2_ind)
        have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
          have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
            rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp3]
            calc (P₁ * P₂ * P.p) ^ 2 = (P.p * P.p) * (P₁ ^ 2 * P₂ ^ 2) := by ring
              _ < (P.p * (P.p + 1)) * (P₁ ^ 2 * P₂ ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right
                    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos)
                    (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
              _ ≤ (P.p * (P.p + 1)) * P.index := Nat.mul_le_mul_left _ hind_ge
          omega
        exact lift_sq_four_mul_to_24_dawn hperf.2 hsq
    · -- Case 2: `5 ≤ P.α` and `P.p ∈ {P₁, P₂, P₃}`
      have hstep : ∀ r₁ r₂ : ℕ, r₁ ∈ n.primeFactors → r₂ ∈ n.primeFactors →
          r₁ ≠ P.p → r₂ ≠ P.p → r₁ ≠ r₂ → (P.p * r₁ * r₂) ^ 2 < 4 * n := by
        intro r₁ r₂ hr₁ hr₂ hr₁p hr₂p hne
        have hr₁_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁
        have hr₂_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂
        have hcop : Nat.Coprime (r₁ ^ 2) (r₂ ^ 2) :=
          ((Nat.coprime_primes hr₁_pr hr₂_pr).mpr hne).pow 2 2
        have hle : r₁ ^ 2 * r₂ ^ 2 ≤ P.m ^ 2 :=
          Nat.le_of_dvd (pow_pos hm_pos 2)
            (hcop.mul_dvd_of_dvd_of_dvd (mem_m_of_ne_p_dawn P hr₁ hr₁p).2.2.2
              (mem_m_of_ne_p_dawn P hr₂ hr₂p).2.2.2)
        have hlt_n : (P.p * r₁ * r₂) ^ 2 < n := by
          calc (P.p * r₁ * r₂) ^ 2 = P.p ^ 2 * (r₁ ^ 2 * r₂ ^ 2) := by ring
            _ < P.p ^ P.α * (r₁ ^ 2 * r₂ ^ 2) :=
                Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega))
                  (Nat.mul_pos (pow_pos hr₁_pr.pos 2) (pow_pos hr₂_pr.pos 2))
            _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_left _ hle
            _ = n := P.hn_eq.symm
        omega
      apply lift_sq_four_mul_to_24_dawn hperf.2
      rcases hmem with hp1 | hp2 | hp3
      · rw [← hp1]; exact hstep P₂ P₃ hP₂_mem hP₃_mem (by omega) (by omega) hP₃_lt_P₂.ne'
      · rw [show P₁ * P₂ * P₃ = P.p * P₁ * P₃ by rw [hp2]; ring]
        exact hstep P₁ P₃ hP₁_mem hP₃_mem (by omega) (by omega) (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne'
      · rw [show P₁ * P₂ * P₃ = P.p * P₁ * P₂ by rw [hp3]; ring]
        exact hstep P₁ P₂ hP₁_mem hP₂_mem (by omega) (by omega) hP₂_lt_P₁.ne'
  · -- Case 1: `P.p ∉ {P₁, P₂, P₃}`
    push Not at hmem
    have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
      ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow 2 2
    have hcop12_3 : Nat.Coprime (P₁ ^ 2 * P₂ ^ 2) (P₃ ^ 2) :=
      (((Nat.coprime_primes hP₁_pr hP₃_pr).mpr (lt_trans hP₃_lt_P₂ hP₂_lt_P₁).ne').pow 2 2).mul_left
        (((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow 2 2)
    have hprod_le : (P₁ * P₂ * P₃) ^ 2 ≤ P.m ^ 2 := by
      have hle := Nat.le_of_dvd (pow_pos hm_pos 2)
        (hcop12_3.mul_dvd_of_dvd_of_dvd
          (hcop12.mul_dvd_of_dvd_of_dvd (mem_m_of_ne_p_dawn P hP₁_mem hmem.1.symm).2.2.2
            (mem_m_of_ne_p_dawn P hP₂_mem hmem.2.1.symm).2.2.2)
          (mem_m_of_ne_p_dawn P hP₃_mem hmem.2.2.symm).2.2.2)
      have heq : (P₁ * P₂ * P₃) ^ 2 = P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 := by ring
      rwa [heq]
    have hpα_gt1 : 1 < P.p ^ P.α := by
      have hα1 : 1 ≤ P.α := by have := P.hα4; omega
      exact lt_of_lt_of_le P.hp_prime.one_lt
        (by simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1)
    have hn_gt : P.m ^ 2 < n := by
      conv_rhs => rw [P.hn_eq]
      exact lt_mul_of_one_lt_left (pow_pos hm_pos 2) hpα_gt1
    exact lift_sq_four_mul_to_24_dawn hperf.2 (by omega)

/-- Shared Case 5 (`P.α = 1, P.p = P₁`, neither `σ(P₂^(2e₂))` nor `σ(P₃^(2e₃))` divisible by `P.p`):
`(P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13`. -/
private theorem top_three_case5_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hndvd₂ : ¬ (P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))))
    (hndvd₃ : ¬ (P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  obtain ⟨hP₂_m, hP₂_e1, _, _⟩ := mem_m_of_ne_p_dawn P hP₂_mem (by omega)
  obtain ⟨hP₃_m, hP₃_e1, _, _⟩ := mem_m_of_ne_p_dawn P hP₃_mem (by omega)
  have hdvd_ind := two_sigma_comp_dvd_index_dawn P hα1 hP₂_m hP₃_m hP₃_lt_P₂.ne' hndvd₂ hndvd₃
  have h2_lt : P₂ ^ 2 < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by omega))
      (prime_pow_lt_sigma_dawn hP₂_pr (by omega))
  have h3_lt : P₃ ^ 2 < σ 1 (P₃ ^ (2 * P.m.factorization P₃)) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hP₃_pr.pos (by omega))
      (prime_pow_lt_sigma_dawn hP₃_pr (by omega))
  have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h2_lt h3_lt)
      (Nat.le_of_dvd (index_pos_dawn P) hdvd_ind)
  have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
    have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
      rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
      calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
        _ < (P.p * (P.p + 1)) * P.index :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
    omega
  exact lift_sq_four_mul_to_24_dawn hperf.2 hsq

/-- Shared Subcase 6c-i (`a₂ = 1, e₂ = 1, 2 ≤ e₃, P.p ∣ σ(P₃^(2e₃))`):
proves `(P₁ * P₂ * P₃) ^ 28 < 62208 * n ^ 15` ⇒ `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13`. -/
private theorem top_three_case6ci_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₃_m : P₃ ∈ P.m.primeFactors) (he2_1 : P.m.factorization P₂ = 1)
    (he3_2 : 2 ≤ P.m.factorization P₃)
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))
    (ha2_1 : ((P.p + 1) / 2).factorization P₂ = 1)
    (hP₂_dvd_ind : P₂ ∣ P.index) (hσ2_dvd_ind : P₂ ^ 2 + P₂ + 1 ∣ P.index) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  have hP₃_pr : P₃.Prime := Nat.prime_of_mem_primeFactors hP₃_mem
  -- (1) `P₁ ^ 2 * P₂ ^ 3 < 2 * n`
  have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := prime_coprime_sq_add_self_add_one_dawn hP₂_pr
  have hind_gt : P₂ ^ 3 < P.index := by
    have hle := Nat.le_of_dvd (index_pos_dawn P)
      (hcop2.mul_dvd_of_dvd_of_dvd hP₂_dvd_ind hσ2_dvd_ind)
    have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
      calc P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
        _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
    exact lt_of_lt_of_le hlt hle
  have h23 : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
    rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
    calc P.p ^ 2 * P₂ ^ 3 = (P.p * P.p) * P₂ ^ 3 := by ring
      _ < (P.p * (P.p + 1)) * P.index :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
  -- (2) `P₁ * P₂ ^ 2 * P₃ ^ 4 ≤ n`
  have hn_ge : P₁ * P₂ ^ 2 * P₃ ^ 4 ≤ n := by
    have h2_d := (mem_m_of_ne_p_dawn P hP₂_mem (by omega)).2.2.2
    have h3_d : P₃ ^ 4 ∣ P.m ^ 2 :=
      dvd_trans (Nat.pow_dvd_pow P₃ (by omega : 4 ≤ 2 * P.m.factorization P₃))
        (mem_m_of_ne_p_dawn P hP₃_mem (by omega)).2.2.1
    have hcop23 : Nat.Coprime (P₂ ^ 2) (P₃ ^ 4) :=
      ((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow 2 4
    exact Nat.le_of_dvd hperf.2 (by
      conv_rhs => rw [P.hn_eq]
      rw [hα1, pow_one, hp1, mul_assoc]
      exact mul_dvd_mul_left P₁ (hcop23.mul_dvd_of_dvd_of_dvd h2_d h3_d))
  -- (3) `P₁ ^ 3 * P₂ < 6 * n` from `alpha_one_euler_gen_tprime_bounds_dawn` on `P₃`
  obtain ⟨_, _, _, hm_eq, hm'_pos, _, _, hh_pos, hh_eq, hw_pos, _, _, hm'2_wt', ht'_pos, _, hp3t', _⟩ :=
    alpha_one_euler_gen_tprime_bounds_dawn hodd hperf P hα1 hP₃_m hp_dvd_P₃
  set m' := P.m / P₃ ^ P.m.factorization P₃
  set h := (P.p + 1) / 2
  set c := h.factorization P₃
  set w := h / P₃ ^ c
  set t' := m' ^ 2 / w
  have hP₃_fact_P₂ : P₃.factorization P₂ = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left
    intro hdvd; exact hP₃_lt_P₂.ne ((Nat.prime_dvd_prime_iff_eq hP₂_pr hP₃_pr).mp hdvd).symm
  have hm'_fact : m'.factorization P₂ = 1 := by
    have h1 : P.m.factorization P₂ = (P₃ ^ P.m.factorization P₃ * m').factorization P₂ := by rw [← hm_eq]
    rw [Nat.factorization_mul (pow_ne_zero _ hP₃_pr.ne_zero) hm'_pos.ne', add_apply,
      Nat.factorization_pow, smul_apply, hP₃_fact_P₂, smul_zero, zero_add] at h1
    omega
  have hw_fact : w.factorization P₂ = 1 := by
    have h1 : h.factorization P₂ = (P₃ ^ c * w).factorization P₂ := by rw [← hh_eq]
    rw [Nat.factorization_mul (pow_ne_zero c hP₃_pr.ne_zero) hw_pos.ne', add_apply,
      Nat.factorization_pow, smul_apply, hP₃_fact_P₂, smul_zero, zero_add] at h1
    omega
  have ht'_fact : t'.factorization P₂ = 1 := by
    have h1 : (m' ^ 2).factorization P₂ = (w * t').factorization P₂ := by rw [hm'2_wt']
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm'_fact,
      Nat.factorization_mul hw_pos.ne' ht'_pos.ne', add_apply, hw_fact] at h1
    omega
  have hP₂_le_t' : P₂ ≤ t' :=
    Nat.le_of_dvd ht'_pos ((hP₂_pr.dvd_iff_one_le_factorization ht'_pos.ne').mpr (by omega))
  have h31 : P₁ ^ 3 * P₂ < 6 * n := by
    rw [← hp1]; exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 3) hP₂_le_t') hp3t'
  -- Combine `(P₁^2 P₂^3)^3 * (P₁ P₂^2 P₃^4)^7 * (P₁^3 P₂)^5 < 2^3 * 6^5 * n^15`
  have h28 : 1 * (P₁ * P₂ * P₃) ^ 28 < 62208 * n ^ 15 := by
    have hA : (P₁ ^ 2 * P₂ ^ 3) ^ 3 < 8 * n ^ 3 := by
      have h := Nat.pow_lt_pow_left h23 (by decide : 3 ≠ 0)
      have hrhs : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
      rwa [hrhs] at h
    have hB : (P₁ * P₂ ^ 2 * P₃ ^ 4) ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left hn_ge 7
    have hC : (P₁ ^ 3 * P₂) ^ 5 < 7776 * n ^ 5 := by
      have h := Nat.pow_lt_pow_left h31 (by decide : 5 ≠ 0)
      have hrhs : (6 * n) ^ 5 = 7776 * n ^ 5 := by ring
      rwa [hrhs] at h
    calc 1 * (P₁ * P₂ * P₃) ^ 28
          = ((P₁ ^ 2 * P₂ ^ 3) ^ 3 * (P₁ ^ 3 * P₂) ^ 5) * (P₁ * P₂ ^ 2 * P₃ ^ 4) ^ 7 := by ring
      _ < ((8 * n ^ 3) * (7776 * n ^ 5)) * (P₁ * P₂ ^ 2 * P₃ ^ 4) ^ 7 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hA hC)
            (pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hP₂_pr.pos 2))
              (pow_pos hP₃_pr.pos 4)) 7)
      _ ≤ ((8 * n ^ 3) * (7776 * n ^ 5)) * n ^ 7 := Nat.mul_le_mul_left _ hB
      _ = 62208 * n ^ 15 := by ring
  exact pow_lift_two_bound_mul hperf.2 (by decide) h28 (by norm_num) (by decide)

/-- Shared Subcase 6d-ii (`P₂ ^ 2 ∣ h`, `e₂ = 1`, `¬ (P₃ ∣ P₂ ^ 2 + P₂ + 1)`):
`(P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13`. -/
private theorem top_three_case6dii_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_mem : P₃ ∈ n.primeFactors)
    (hP₃_lt_P₂ : P₃ < P₂) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1)
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))
    (hP₂_sq_dvd_h : P₂ ^ 2 ∣ (P.p + 1) / 2)
    (hP₃_ndvd : ¬ (P₃ ∣ P₂ ^ 2 + P₂ + 1)) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hm_pos : 0 < P.m := m_pos_dawn P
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
      calc P₃ ^ e₃ * (P₂ * M) = P₃ ^ e₃ * (P₂ * (P₂ * (M / P₂))) := by rw [hM_div]
        _ = P₂ ^ 2 * (P₃ ^ e₃ * (M / P₂)) := by ring
    have h2le : 2 ≤ P.m.factorization P₂ :=
      (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hP₂2_m
    omega
  have hcop_P₂M : Nat.Coprime P₂ M := hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_M
  have hσm'_eq : σ 1 (m' ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := by
    have hm'2 : m' ^ 2 = P₂ ^ 2 * M ^ 2 := by rw [hm'_eq]; ring
    rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_P₂M.pow 2 2),
      sigma_prime_pow_two_eq_dawn hP₂_pr]
  set w₀ : ℕ := h / P₂ ^ 2
  have hh_eq : h = w₀ * P₂ ^ 2 := (Nat.div_mul_cancel hP₂_sq_dvd_h).symm
  have hbal : P₃ ^ (2 * e₃) * M ^ 2 = w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := by
    have hmul : P₂ ^ 2 * (P₃ ^ (2 * e₃) * M ^ 2) =
        P₂ ^ 2 * (w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := by
      calc P₂ ^ 2 * (P₃ ^ (2 * e₃) * M ^ 2) = P.m ^ 2 := by rw [hm_eq, hm'_eq]; ring
        _ = h * P.index := hm2_hd
        _ = (w₀ * P₂ ^ 2) * (k * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2))) := by rw [hh_eq, hd_eq, hσm'_eq]
        _ = P₂ ^ 2 * (w₀ * k * (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := by ring
    exact Nat.mul_left_cancel (pow_pos hP₂_pr.pos 2) hmul
  have hcop_sum : Nat.Coprime (P₂ ^ 2 + P₂ + 1) (P₃ ^ (2 * e₃)) :=
    (hP₃_pr.coprime_iff_not_dvd.mpr hP₃_ndvd).symm.pow_right (2 * e₃)
  have hsum_dvd_M2 : P₂ ^ 2 + P₂ + 1 ∣ M ^ 2 :=
    hcop_sum.dvd_of_dvd_mul_left ⟨w₀ * k * σ 1 (M ^ 2), by rw [hbal]; ring⟩
  have hM2_gt : P₂ ^ 2 < M ^ 2 := by
    have hle := Nat.le_of_dvd (pow_pos hM_pos 2) hsum_dvd_M2; omega
  have hM2_le_σ : M ^ 2 ≤ σ 1 (M ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hM_pos 2).ne'⟩)
  have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
    rw [hd_eq, hσm'_eq]
    calc P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)) (pow_pos hP₂_pr.pos 2)
      _ < (P₂ ^ 2 + P₂ + 1) * M ^ 2 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hM2_gt
      _ ≤ (P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2) := Nat.mul_le_mul_left _ hM2_le_σ
      _ = 1 * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := (one_mul _).symm
      _ ≤ k * ((P₂ ^ 2 + P₂ + 1) * σ 1 (M ^ 2)) := Nat.mul_le_mul_right _ hk1
  have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
    have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
      rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
      calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
        _ < (P.p * (P.p + 1)) * P.index :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
    omega
  exact lift_sq_four_mul_to_24_dawn hperf.2 hsq

/-- Shared Subcase 7a (`P.α = 1, P.p = P₁, P.p ∣ σ(P₂^(2e₂)), 2 ≤ e₂`):
uses `P.p ^ 2 * P₂ ^ (2 * e₂) < 4 * n` to obtain `(P₁ * P₂ * P₃) ^ 2 < 4 * n` (`1/2`) directly! -/
private theorem top_three_case7a_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₃_lt_P₂ : P₃ < P₂) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (he2_2 : 2 ≤ P.m.factorization P₂)
    (hp_dvd_P₂ : P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 := by
  have hP₂_pr : P₂.Prime := Nat.prime_of_mem_primeFactors hP₂_mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp2P2_lt⟩ :=
    alpha_one_euler_gen_tprime_bounds_dawn hodd hperf P hα1 hP₂_m hp_dvd_P₂
  have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
    rw [← hp1]
    have hP₃2 : P₃ ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
    have h4 : P₂ ^ 4 ≤ P₂ ^ (2 * P.m.factorization P₂) :=
      Nat.pow_le_pow_right hP₂_pr.pos (by omega)
    calc (P.p * P₂ * P₃) ^ 2 = (P.p ^ 2 * P₂ ^ 2) * P₃ ^ 2 := by ring
      _ < (P.p ^ 2 * P₂ ^ 2) * P₂ ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hP₃2 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 2))
      _ = P.p ^ 2 * P₂ ^ 4 := by ring
      _ ≤ P.p ^ 2 * P₂ ^ (2 * P.m.factorization P₂) := Nat.mul_le_mul_left _ h4
      _ < 4 * n := hp2P2_lt
  exact lift_sq_four_mul_to_24_dawn hperf.2 hsq

/-- Core driver for Milestone 2A with plain parameters `P₁, P₂, P₃` (avoids `set`-binding saturation). -/
private theorem top_three_2a_core_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_odd : Odd P₁)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₂_ge3 : 3 ≤ P₂)
    (hP₃_mem : P₃ ∈ n.primeFactors) (hP₃_pr : P₃.Prime) (hP₃_odd : Odd P₃)
    (hP₂_lt_P₁ : P₂ < P₁) (hP₃_lt_P₂ : P₃ < P₂)
    (hP₃13 : P₃ ^ 13 < 28 * n ^ 2) :
    (P₁ * P₂ * P₃) ^ 26 < 2 ^ 26 * n ^ 15 := by
  have hlift24 : (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 → (P₁ * P₂ * P₃) ^ 26 < 2 ^ 26 * n ^ 15 :=
    fun h ↦ pow_lift_two_bound hperf.2 (by decide) h (by decide)
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases h11 : P.α = 1 ∧ P.p = P₁
  · obtain ⟨hα1, hp1⟩ := h11
    have hm_pos : 0 < P.m := m_pos_dawn P
    obtain ⟨hP₂_m, hP₂_e1, hP₂_pow_dvd, _⟩ := mem_m_of_ne_p_dawn P hP₂_mem (by omega)
    obtain ⟨hP₃_m, hP₃_e1, _, _⟩ := mem_m_of_ne_p_dawn P hP₃_mem (by omega)
    by_cases hdiv2 : P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))
    · -- Case 7
      by_cases he2_2 : 2 ≤ P.m.factorization P₂
      · exact hlift24 (top_three_case7a_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_lt_P₂ hp1
          hP₂_m he2_2 hdiv2)
      · have he2_1 : P.m.factorization P₂ = 1 := by omega
        have hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1 := by
          rwa [he2_1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr] at hdiv2
        have hP₂_lt_p : P₂ < P.p := by omega
        obtain ⟨hm_eq, hm'_pos, _, _, _, hpk, hk1, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
          alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum
        set k : ℕ := (P₂ ^ 2 + P₂ + 1) / P.p
        set t : ℕ := σ 1 ((P.m / P₂) ^ 2) / P₂ ^ 2
        obtain ⟨hP₃_m', _⟩ :=
          mem_div_prime_of_ne_dawn hm'_pos hP₂_pr hm_eq hP₃_m hP₃_lt_P₂.ne
        by_cases he3_2 : 2 ≤ (P.m / P₂).factorization P₃
        · -- Case 7b-i via public `TP-U2` (`k ^ 4 * P.p ^ 8 * P₂ ^ 10 < 864 * n ^ 4`)
          have h864 : k ^ 4 * P.p ^ 8 * P₂ ^ 10 < 864 * n ^ 4 :=
            (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
              hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum).2.2.2.2.1 hP₂_lt_p
          have hP₃4_dvd_m'2 : P₃ ^ 4 ∣ (P.m / P₂) ^ 2 := by
            have h := pow_dvd_pow_of_dvd
              ((hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mpr he3_2) 2
            rwa [← pow_mul] at h
          have hn_ge : P.p * P₂ ^ 2 * P₃ ^ 4 ≤ n := Nat.le_of_dvd hperf.2 (by
            conv_rhs => rw [P.hn_eq]
            change P.p * P₂ ^ 2 * P₃ ^ 4 ∣ P.p ^ P.α * P.m ^ 2
            rw [hα1, pow_one, hm_eq, mul_pow, mul_assoc]
            exact mul_dvd_mul_left P.p (mul_dvd_mul_left (P₂ ^ 2) hP₃4_dvd_m'2))
          have h9p : 9 * P.p ≤ 13 * P₂ ^ 2 := by
            have hp_le : P.p ≤ P₂ ^ 2 + P₂ + 1 := by
              rw [← hpk]; simpa only [mul_one] using Nat.mul_le_mul_left P.p hk1
            have h9q : 9 * (P₂ ^ 2 + P₂ + 1) ≤ 13 * P₂ ^ 2 := by
              have h1 : 3 * P₂ ≤ P₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right P₂ hP₂_ge3
              omega
            exact le_trans (Nat.mul_le_mul_left 9 hp_le) h9q
          have h9p7 : 9 ^ 7 * P.p ^ 7 ≤ 13 ^ 7 * P₂ ^ 14 := by
            have h := Nat.pow_le_pow_left h9p 7
            have hlhs : (9 * P.p) ^ 7 = 9 ^ 7 * P.p ^ 7 := by ring
            have hrhs : (13 * P₂ ^ 2) ^ 7 = 13 ^ 7 * P₂ ^ 14 := by ring
            rwa [hlhs, hrhs] at h
          have hpow4 : k ^ 16 * P.p ^ 32 * P₂ ^ 40 < 864 ^ 4 * n ^ 16 := by
            have h := Nat.pow_lt_pow_left h864 (by decide : 4 ≠ 0)
            have hlhs : (k ^ 4 * P.p ^ 8 * P₂ ^ 10) ^ 4 = k ^ 16 * P.p ^ 32 * P₂ ^ 40 := by ring
            have hrhs : (864 * n ^ 4) ^ 4 = 864 ^ 4 * n ^ 16 := by ring
            rwa [hlhs, hrhs] at h
          have hpow13 : P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 ≤ n ^ 13 := by
            have h := Nat.pow_le_pow_left hn_ge 13
            have hlhs : (P.p * P₂ ^ 2 * P₃ ^ 4) ^ 13 = P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 := by ring
            rwa [hlhs] at h
          have h52 : 9 ^ 7 * (P₁ * P₂ * P₃) ^ 52 < 13 ^ 7 * 864 ^ 4 * n ^ 29 := by
            have hpos13 : 0 < P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52 :=
              Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 13) (pow_pos hP₂_pr.pos 26))
                (pow_pos hP₃_pr.pos 52)
            calc 9 ^ 7 * (P₁ * P₂ * P₃) ^ 52
                  = (9 ^ 7 * P.p ^ 7) * (P.p ^ 45 * P₂ ^ 52 * P₃ ^ 52) := by rw [← hp1]; ring
              _ ≤ (13 ^ 7 * P₂ ^ 14) * (P.p ^ 45 * P₂ ^ 52 * P₃ ^ 52) :=
                  Nat.mul_le_mul_right _ h9p7
              _ = 13 ^ 7 * (1 * (P.p ^ 32 * P₂ ^ 40)) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52) := by ring
              _ ≤ 13 ^ 7 * (k ^ 16 * (P.p ^ 32 * P₂ ^ 40)) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_right _ (one_le_pow₀ hk1)))
              _ = 13 ^ 7 * ((k ^ 16 * P.p ^ 32 * P₂ ^ 40) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52)) := by
                  ring
              _ < 13 ^ 7 * ((864 ^ 4 * n ^ 16) * (P.p ^ 13 * P₂ ^ 26 * P₃ ^ 52)) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hpow4 hpos13) (by decide)
              _ ≤ 13 ^ 7 * ((864 ^ 4 * n ^ 16) * n ^ 13) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow13)
              _ = 13 ^ 7 * 864 ^ 4 * n ^ 29 := by ring
          exact pow_lift_two_bound_mul hperf.2 (by decide) h52 (by norm_num) (by decide)
        · -- Case 7b-ii via public `TP-U1` (`P₂ ^ 2 < 54 * t ^ 4`)
          have he3_1 : (P.m / P₂).factorization P₃ = 1 := by
            have h1 : 1 ≤ (P.m / P₂).factorization P₃ :=
              (hP₃_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₃_m')
            omega
          have hP₂_sq_lt : P₂ ^ 2 < 54 * t ^ 4 :=
            parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum hP₂_lt_p
          have hσ3_dvd : P₃ ^ 2 + P₃ + 1 ∣ t * P₂ ^ 2 := by
            rw [← hσm'_eq]; exact sigma_sq_dvd_sigma_sq_of_fact_one_dawn hm'_pos hP₃_m' he3_1
          have hP₃_sq_lt : P₃ ^ 2 < t * P₂ := by
            have hle := le_mul_of_dvd_mul_prime_sq_dawn hP₂_pr (by omega) (by omega)
              (sq_add_self_add_one_lt_sq_dawn hP₃_odd hP₂_odd hP₃_lt_P₂) hσ3_dvd
            omega
          have h2n_gt : k * P.p ^ 2 * P₂ ^ 2 * t < 2 * n := by
            rw [h2n, ← hpk]
            calc k * P.p ^ 2 * P₂ ^ 2 * t = (P₂ ^ 2 * (P.p * k) * t) * P.p := by ring
              _ < (P₂ ^ 2 * (P.p * k) * t) * (P.p + 1) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
                    (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pr.pos 2)
                      (Nat.mul_pos P.hp_prime.pos hk1)) (by omega))
          have hpow30 : k ^ 30 * P.p ^ 60 * P₂ ^ 60 * t ^ 30 < 2 ^ 30 * n ^ 30 := by
            have h := Nat.pow_lt_pow_left h2n_gt (by decide : 30 ≠ 0)
            have hlhs : (k * P.p ^ 2 * P₂ ^ 2 * t) ^ 30 =
                k ^ 30 * P.p ^ 60 * P₂ ^ 60 * t ^ 30 := by ring
            have hrhs : (2 * n) ^ 30 = 2 ^ 30 * n ^ 30 := by ring
            rwa [hlhs, hrhs] at h
          have hP₃52 : P₃ ^ 52 < t ^ 26 * P₂ ^ 26 := by
            have h := Nat.pow_lt_pow_left hP₃_sq_lt (by decide : 26 ≠ 0)
            have hlhs : (P₃ ^ 2) ^ 26 = P₃ ^ 52 := by ring
            have hrhs : (t * P₂) ^ 26 = t ^ 26 * P₂ ^ 26 := by ring
            rwa [hlhs, hrhs] at h
          have hP₂16 : P₂ ^ 16 < k ^ 8 * P.p ^ 8 := by
            have hP₂2_lt : P₂ ^ 2 < k * P.p := by rw [mul_comm, hpk]; omega
            have h := Nat.pow_lt_pow_left hP₂2_lt (by decide : 8 ≠ 0)
            have hlhs : (P₂ ^ 2) ^ 8 = P₂ ^ 16 := by ring
            have hrhs : (k * P.p) ^ 8 = k ^ 8 * P.p ^ 8 := by ring
            rwa [hlhs, hrhs] at h
          have h52 : 1 * (P₁ * P₂ * P₃) ^ 52 < 54 * 2 ^ 30 * n ^ 30 := by
            have hpos1 : 0 < k ^ 22 * P.p ^ 52 * P₂ ^ 34 :=
              Nat.mul_pos (Nat.mul_pos (pow_pos hk1 22) (pow_pos P.hp_prime.pos 52))
                (pow_pos hP₂_pr.pos 34)
            calc 1 * (P₁ * P₂ * P₃) ^ 52
                  = 1 * (P.p ^ 52 * P₂ ^ 34 * (P₂ ^ 16 * P₂ ^ 2 * P₃ ^ 52)) := by rw [← hp1]; ring
              _ ≤ k ^ 22 * (P.p ^ 52 * P₂ ^ 34 * (P₂ ^ 16 * P₂ ^ 2 * P₃ ^ 52)) :=
                  Nat.mul_le_mul_right _ (one_le_pow₀ hk1)
              _ = (k ^ 22 * P.p ^ 52 * P₂ ^ 34) * ((P₂ ^ 16 * P₂ ^ 2) * P₃ ^ 52) := by ring
              _ < (k ^ 22 * P.p ^ 52 * P₂ ^ 34) *
                    (((k ^ 8 * P.p ^ 8) * (54 * t ^ 4)) * (t ^ 26 * P₂ ^ 26)) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_lt_of_lt hP₂16 hP₂_sq_lt) hP₃52) hpos1
              _ = 54 * (k ^ 30 * P.p ^ 60 * P₂ ^ 60 * t ^ 30) := by ring
              _ < 54 * (2 ^ 30 * n ^ 30) := Nat.mul_lt_mul_of_pos_left hpow30 (by decide)
              _ = 54 * 2 ^ 30 * n ^ 30 := by ring
          exact pow_lift_two_bound_mul hperf.2 (by decide) h52 (by norm_num) (by decide)
    · by_cases hdiv3 : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃))
      · -- Case 6
        have hσ2_dvd_ind : σ 1 (P₂ ^ (2 * P.m.factorization P₂)) ∣ P.index :=
          sigma_comp_dvd_index_dawn P hα1 hP₂_m hdiv2
        by_cases he2_2 : 2 ≤ P.m.factorization P₂
        · -- Case 6a
          have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
            have hP₂4_lt : P₂ ^ 4 < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) :=
              lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by omega))
                (prime_pow_lt_sigma_dawn hP₂_pr (by omega))
            calc P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide))
                      (pow_pos hP₂_pr.pos 2)
              _ = P₂ ^ 4 := by ring
              _ < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) := hP₂4_lt
              _ ≤ P.index := Nat.le_of_dvd (index_pos_dawn P) hσ2_dvd_ind
          have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
            have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
              rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
              calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
                _ < (P.p * (P.p + 1)) * P.index :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
            omega
          exact hlift24 (lift_sq_four_mul_to_24_dawn hperf.2 hsq)
        · have he2_1 : P.m.factorization P₂ = 1 := by omega
          have hσ2_sum : P₂ ^ 2 + P₂ + 1 ∣ P.index := by
            rwa [he2_1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr] at hσ2_dvd_ind
          set h : ℕ := (P.p + 1) / 2
          obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_dawn P hα1
          have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
          have hfact_sum : h.factorization P₂ + P.index.factorization P₂ = 2 := by
            have hm2_fact : (P.m ^ 2).factorization P₂ = 2 := by
              rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he2_1, mul_one]
            rw [← hm2_fact, hm2_hd, Nat.factorization_mul hh_pos.ne' (index_pos_dawn P).ne', add_apply]
          set a₂ : ℕ := h.factorization P₂
          have ha₂_cases : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
          rcases ha₂_cases with ha0 | ha1 | ha2
          · -- Case 6b
            have hP₂2_dvd_ind : P₂ ^ 2 ∣ P.index :=
              (hP₂_pr.pow_dvd_iff_le_factorization (index_pos_dawn P).ne').mpr (by omega)
            have hcop2 : Nat.Coprime (P₂ ^ 2) (P₂ ^ 2 + P₂ + 1) :=
              (prime_coprime_sq_add_self_add_one_dawn hP₂_pr).pow_left 2
            have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
              have hle := Nat.le_of_dvd (index_pos_dawn P)
                (hcop2.mul_dvd_of_dvd_of_dvd hP₂2_dvd_ind hσ2_sum)
              calc P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
                      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide))
                        (pow_pos hP₂_pr.pos 2)
                _ < P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) :=
                    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₂_pr.pos 2)
                _ ≤ P.index := hle
            have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
              have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
                rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
                calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
                  _ < (P.p * (P.p + 1)) * P.index :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
              omega
            exact hlift24 (lift_sq_four_mul_to_24_dawn hperf.2 hsq)
          · -- Case 6c
            have hP₂_dvd_ind : P₂ ∣ P.index :=
              (hP₂_pr.dvd_iff_one_le_factorization (index_pos_dawn P).ne').mpr (by omega)
            by_cases he3_2 : 2 ≤ P.m.factorization P₃
            · exact hlift24 (top_three_case6ci_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_mem
                hP₃_lt_P₂ hP₂_lt_P₁ hp1 hP₃_m he2_1 he3_2 hdiv3 ha1 hP₂_dvd_ind hσ2_sum)
            · -- Case 6c-ii (fast 2A version via `P₁ ^ 2 * P₂ ^ 3 < 2 * n` and `P₃ ^ 13 < 28 * n ^ 2`)
              have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) :=
                prime_coprime_sq_add_self_add_one_dawn hP₂_pr
              have hind_gt : P₂ ^ 3 < P.index := by
                have hle := Nat.le_of_dvd (index_pos_dawn P)
                  (hcop2.mul_dvd_of_dvd_of_dvd hP₂_dvd_ind hσ2_sum)
                have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
                  calc P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
                    _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
                exact lt_of_lt_of_le hlt hle
              have h23 : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
                rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
                calc P.p ^ 2 * P₂ ^ 3 = (P.p * P.p) * P₂ ^ 3 := by ring
                  _ < (P.p * (P.p + 1)) * P.index :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
              have hA : P₁ ^ 26 * P₂ ^ 39 < 2 ^ 13 * n ^ 13 := by
                have h := Nat.pow_lt_pow_left h23 (by decide : 13 ≠ 0)
                have hlhs : (P₁ ^ 2 * P₂ ^ 3) ^ 13 = P₁ ^ 26 * P₂ ^ 39 := by ring
                have hrhs : (2 * n) ^ 13 = 2 ^ 13 * n ^ 13 := by ring
                rwa [hlhs, hrhs] at h
              have hP₃13_lt : P₃ ^ 13 < P₂ ^ 13 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
              calc (P₁ * P₂ * P₃) ^ 26 = (P₁ ^ 26 * P₂ ^ 26 * P₃ ^ 13) * P₃ ^ 13 := by ring
                _ < (P₁ ^ 26 * P₂ ^ 26 * P₃ ^ 13) * P₂ ^ 13 :=
                    Nat.mul_lt_mul_of_pos_left hP₃13_lt
                      (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 26) (pow_pos hP₂_pr.pos 26))
                        (pow_pos hP₃_pr.pos 13))
                _ = (P₁ ^ 26 * P₂ ^ 39) * P₃ ^ 13 := by ring
                _ < (2 ^ 13 * n ^ 13) * (28 * n ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hA hP₃13
                _ = (2 ^ 13 * 28) * n ^ 15 := by ring
                _ < 2 ^ 26 * n ^ 15 :=
                    Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hperf.2 15)
          · -- Case 6d
            have hP₂_sq_dvd_h : P₂ ^ 2 ∣ h :=
              (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
            by_cases hP₃_dvd : P₃ ∣ P₂ ^ 2 + P₂ + 1
            · have h4b := (subcase_4b_refined_bounds_dawn hodd hperf P hα1 hP₃_m hP₂_m hP₃_lt_P₂
                hdiv3 he2_1 hP₂_sq_dvd_h hP₃_dvd).2.2.2
              rw [hp1] at h4b
              exact hlift24 h4b
            · exact hlift24 (top_three_case6dii_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_mem
                hP₃_lt_P₂ hp1 hP₂_m hP₃_m he2_1 hdiv3 hP₂_sq_dvd_h hP₃_dvd)
      · exact hlift24 (top_three_case5_pow24_dawn hperf P hα1 hP₂_mem hP₃_mem
          hP₃_lt_P₂ hP₂_lt_P₁ hp1 hdiv2 hdiv3)
  · exact hlift24 (top_three_cases1to4_pow24_dawn hodd hperf P hP₁_mem hP₂_mem hP₃_mem
      hP₁_odd hP₃_odd hP₃_lt_P₂ hP₂_lt_P₁ h11)

/-- **[Block 2A — Milestone 2A (Fast Zero-`S`-Splitting World Record `15/26 < 29/50`)]**:
For every odd perfect number `n`, purely over `ℕ` (`n ≥ 1`, zero `S`-splitting, reusing only
public `TP-U1`, `TP-U2`, `odd_perfect_third_prime_pow_thirteen_lt`, and Block 1's refined 4B):
- `(P₁(n) * P₂(n) * P₃(n)) ^ 26 < 2 ^ 26 * n ^ 15` (`15/26 ≈ 0.57692 < 29/50 = 0.58000`)
- `(P₁(n) * P₂(n) * P₃(n)) ^ 26 < 2 ^ 41 * n ^ 15`. -/
theorem odd_perfect_top_three_primes_prod_fifteen_twenty_sixths_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 26 <
      2 ^ 26 * n ^ 15 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 26 <
      2 ^ 41 * n ^ 15 := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hP₁_mem, _, hP₁_odd, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_odd, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨hP₃_mem, hP₃_pr, hP₃_odd, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  have hP₂_lt_P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₃_lt_P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have hP₃13 := odd_perfect_third_prime_pow_thirteen_lt n hodd hperf
  have hmain26 := top_three_2a_core_dawn hodd hperf hP₁_mem hP₁_odd hP₂_mem hP₂_pr hP₂_odd hP₂_ge3
    hP₃_mem hP₃_pr hP₃_odd hP₂_lt_P₁ hP₃_lt_P₂ hP₃13
  exact ⟨hmain26, lt_of_lt_of_le hmain26 (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 26 ≤ 2 ^ 41))⟩

/-! ### Block 3 — Bug-Free `P₃(n)` `4/27` Depth-1 Engine & Exact `q² ∣ σ(A)` Residual Isolation -/

private theorem prime_dvd_finset_prod_dawn {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem sigma_one_sq_prod_dawn {b : ℕ} (hb : 0 < b) :
    σ 1 (b ^ 2) = ∏ r ∈ b.primeFactors, σ 1 (r ^ (2 * b.factorization r)) := by
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hb.ne'), Nat.primeFactors_pow b (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem odd_sigma_one_sq_of_odd_dawn {b : ℕ} (hb_odd : Odd b) : Odd (σ 1 (b ^ 2)) := by
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb_odd; omega
  rw [sigma_one_sq_prod_dawn hb_pos]
  have hodd_prod : ∀ S : Finset ℕ, (∀ r ∈ S, Odd (σ 1 (r ^ (2 * b.factorization r)))) →
      Odd (∏ r ∈ S, σ 1 (r ^ (2 * b.factorization r))) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty]; exact odd_one
    | insert a s ha ih =>
      intro h; rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
  refine hodd_prod b.primeFactors fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_od : Odd r := odd_of_dvd_odd_dawn hb_odd (Nat.dvd_of_mem_primeFactors hr)
  rw [sigma_one_prime_pow hr_pr]
  have hsum_odd : ∀ k : ℕ, Odd (∑ i ∈ Finset.range (2 * k + 1), r ^ i) := by
    intro k
    induction k with
    | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := (hr_od.pow : Odd (r ^ (2 * k + 1)))
      obtain ⟨w, hw⟩ := (hr_od.pow : Odd (r ^ (2 * k + 1 + 1)))
      refine ⟨u + v + w + 1, ?_⟩; rw [hu, hv, hw]; ring
  exact hsum_odd (b.factorization r)

private theorem thirteen_le_sigma_sq_of_three_le_dawn {B : ℕ} (hB3 : 3 ≤ B) :
    13 ≤ σ 1 (B ^ 2) := by
  have hB2_ne0 : B ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hB_lt_B2 : B < B ^ 2 := by nlinarith
  have hsub : ({1, B, B ^ 2} : Finset ℕ) ⊆ (B ^ 2).divisors := by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hB2_ne0⟩
    rcases hd with hd | hd | hd
    · rw [hd]; exact one_dvd _
    · rw [hd]; exact dvd_pow_self B (by decide)
    · rw [hd]
  have hsum_le : ∑ d ∈ ({1, B, B ^ 2} : Finset ℕ), d ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  have hne1 : (1 : ℕ) ∉ ({B, B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne2 : B ∉ ({B ^ 2} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hsum_le
  have hB2_9 : 9 ≤ B ^ 2 := by nlinarith
  omega

private theorem one_add_sq_le_sigma_sq_dawn {B : ℕ} (hB2 : 2 ≤ B) :
    1 + B ^ 2 ≤ σ 1 (B ^ 2) := by
  have hB2_ne0 : B ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have h1_lt : 1 < B ^ 2 := by nlinarith
  have hsub : ({1, B ^ 2} : Finset ℕ) ⊆ (B ^ 2).divisors := by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hB2_ne0⟩
    rcases hd with rfl | rfl
    · exact one_dvd _
    · exact dvd_rfl
  have hsum_le : ∑ d ∈ ({1, B ^ 2} : Finset ℕ), d ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair h1_lt.ne] at hsum_le
  exact hsum_le

private theorem sigma_one_prod_prime_sq_dawn (S : Finset ℕ) (hpr : ∀ s ∈ S, s.Prime) :
    σ 1 (∏ s ∈ S, s ^ 2) = ∏ s ∈ S, (s ^ 2 + s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ 2) (∏ r ∈ s, r ^ 2) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr hne).pow 2 2
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow_two_eq_dawn ha_pr, ih hs_pr]

/-- Unconditional lower bounds `6 ≤ omega n` and `13 ≤ P₃(n)` from Kühnel and Sylvester. -/
private theorem omega_six_and_P3_ge_13_dawn (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    6 ≤ omega n ∧ 13 ≤ nthLargestPrimeFactor n 3 := by
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have h105 : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨_, _, hP₃_od, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  obtain ⟨_, hP₄_pr, hP₄_od, _, hP₄_dvd⟩ := hspec.2.1 4 (by decide) (by omega)
  obtain ⟨_, _, hP₅_od, _, hP₅_dvd⟩ := hspec.2.1 5 (by decide) (by omega)
  obtain ⟨_, _, hP₆_od, hP₆_3, hP₆_dvd⟩ := hspec.2.1 6 (by decide) (by omega)
  have h34 := hspec.2.2 3 4 (by decide) (by decide) (by omega)
  have h45 := hspec.2.2 4 5 (by decide) (by decide) (by omega)
  have h56 := hspec.2.2 5 6 (by decide) (by decide) (by omega)
  have hP₅_5 : 5 ≤ nthLargestPrimeFactor n 5 := by
    have := odd_prime_ge_of_gt_dawn hP₆_od hP₅_od h56; omega
  have hP₄_7 : 7 ≤ nthLargestPrimeFactor n 4 := by
    have := odd_prime_ge_of_gt_dawn hP₅_od hP₄_od h45; omega
  have hP₄_ne7 : nthLargestPrimeFactor n 4 ≠ 7 := by
    intro h7
    have hP₆_eq3 : nthLargestPrimeFactor n 6 = 3 := by
      have := Nat.odd_iff.mp hP₆_od; have := Nat.odd_iff.mp hP₅_od; omega
    have hP₅_eq5 : nthLargestPrimeFactor n 5 = 5 := by
      have := Nat.odd_iff.mp hP₅_od; omega
    rw [hP₆_eq3] at hP₆_dvd; rw [hP₅_eq5] at hP₅_dvd; rw [h7] at hP₄_dvd
    have h15 : 3 * 5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hP₆_dvd hP₅_dvd
    exact h105 ((by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd h15 hP₄_dvd)
  have hP₄_ne9 : nthLargestPrimeFactor n 4 ≠ 9 :=
    fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hP₄_pr)
  have hP₄_11 : 11 ≤ nthLargestPrimeFactor n 4 := by have := Nat.odd_iff.mp hP₄_od; omega
  have hP₃_13 : 13 ≤ nthLargestPrimeFactor n 3 := by
    have := odd_prime_ge_of_gt_dawn hP₄_od hP₃_od h34; omega
  exact ⟨hω6, hP₃_13⟩

/-- Every prime factor of `n` outside the top-3 set `{P₁, P₂, P₃}` is strictly less than `P₃`. -/
private theorem lt_P3_of_not_mem_top3_dawn {n r : ℕ} (hω3 : 3 ≤ omega n)
    (hr : r ∈ n.primeFactors)
    (hnot : r ∉ (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i)) :
    r < nthLargestPrimeFactor n 3 := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have h2 : 2 < L.length := by omega
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact list_getD_eq_getElem_dawn L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact list_getD_eq_getElem_dawn L 1 0 h1
  have hP3 : nthLargestPrimeFactor n 3 = L[2]'h2 := by
    unfold nthLargestPrimeFactor; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact list_getD_eq_getElem_dawn L 2 0 h2
  have hnodup : L.Nodup := Finset.sort_nodup n.primeFactors (· ≥ ·)
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
  obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp hrL
  have hi_ne0 : i ≠ 0 := by
    intro h0'; subst h0'; apply hnot
    exact Finset.mem_image.mpr ⟨1, by decide, hP1.trans hLi⟩
  have hi_ne1 : i ≠ 1 := by
    intro h1'; subst h1'; apply hnot
    exact Finset.mem_image.mpr ⟨2, by decide, hP2.trans hLi⟩
  have hi_ne2 : i ≠ 2 := by
    intro h2'; subst h2'; apply hnot
    exact Finset.mem_image.mpr ⟨3, by decide, hP3.trans hLi⟩
  have h2_lt : 2 < i := by omega
  have hle : L[i] ≤ L[2]'h2 := hge 2 i h2 hi h2_lt
  have hne : L[i] ≠ L[2]'h2 := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  rw [← hLi, hP3]
  omega

/-- Exact 5-line `k = 3` Bernoulli bound: for `P.p, s₁, s₂` pairwise distinct primes all `≥ P₃ ≥ 4`,
`(P₃ - 3) * σ 1 (P.p * s₁ ^ 2 * s₂ ^ 2) < P₃ * (P.p * s₁ ^ 2 * s₂ ^ 2)`. -/
private theorem sigma_A_lt_bernoulli_three_dawn {p s₁ s₂ P₃ : ℕ}
    (hp_pr : p.Prime) (hs₁_pr : s₁.Prime) (hs₂_pr : s₂.Prime)
    (h12 : s₁ ≠ s₂) (hp1 : p ≠ s₁) (hp2 : p ≠ s₂)
    (hP₃_4 : 4 ≤ P₃) (hP₃_p : P₃ ≤ p) (hP₃_1 : P₃ ≤ s₁) (hP₃_2 : P₃ ≤ s₂) :
    (P₃ - 3) * σ 1 (p * (s₁ ^ 2 * s₂ ^ 2)) < P₃ * (p * (s₁ ^ 2 * s₂ ^ 2)) := by
  have hcop12 : Nat.Coprime (s₁ ^ 2) (s₂ ^ 2) := ((Nat.coprime_primes hs₁_pr hs₂_pr).mpr h12).pow 2 2
  have hcop_p : Nat.Coprime p (s₁ ^ 2 * s₂ ^ 2) :=
    (((Nat.coprime_primes hp_pr hs₁_pr).mpr hp1).pow_right 2).mul_right
      (((Nat.coprime_primes hp_pr hs₂_pr).mpr hp2).pow_right 2)
  have hσA : σ 1 (p * (s₁ ^ 2 * s₂ ^ 2)) = (p + 1) * ((s₁ ^ 2 + s₁ + 1) * (s₂ ^ 2 + s₂ + 1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_p,
      isMultiplicative_sigma.map_mul_of_coprime hcop12,
      sigma_prime_pow_one_eq_dawn hp_pr, sigma_prime_pow_two_eq_dawn hs₁_pr,
      sigma_prime_pow_two_eq_dawn hs₂_pr]
  rw [hσA]
  have h1 : P₃ * (p + 1) ≤ (P₃ + 1) * p := by nlinarith
  have h2 : P₃ ^ 2 * (s₁ ^ 2 + s₁ + 1) ≤ (P₃ ^ 2 + P₃ + 1) * s₁ ^ 2 := by
    have ha : P₃ ^ 2 * s₁ ≤ P₃ * s₁ ^ 2 := by
      calc P₃ ^ 2 * s₁ = (P₃ * s₁) * P₃ := by ring
        _ ≤ (P₃ * s₁) * s₁ := Nat.mul_le_mul_left _ hP₃_1
        _ = P₃ * s₁ ^ 2 := by ring
    have hb : P₃ ^ 2 ≤ s₁ ^ 2 := Nat.pow_le_pow_left hP₃_1 2
    nlinarith
  have h3 : P₃ ^ 2 * (s₂ ^ 2 + s₂ + 1) ≤ (P₃ ^ 2 + P₃ + 1) * s₂ ^ 2 := by
    have ha : P₃ ^ 2 * s₂ ≤ P₃ * s₂ ^ 2 := by
      calc P₃ ^ 2 * s₂ = (P₃ * s₂) * P₃ := by ring
        _ ≤ (P₃ * s₂) * s₂ := Nat.mul_le_mul_left _ hP₃_2
        _ = P₃ * s₂ ^ 2 := by ring
    have hb : P₃ ^ 2 ≤ s₂ ^ 2 := Nat.pow_le_pow_left hP₃_2 2
    nlinarith
  have hpoly : (P₃ - 3) * (P₃ + 1) * (P₃ ^ 2 + P₃ + 1) ^ 2 < P₃ ^ 6 := by
    have hsub : (P₃ - 3) + 3 = P₃ := by omega
    have hid : (P₃ - 3) * (P₃ + 1) * (P₃ ^ 2 + P₃ + 1) ^ 2 +
        (4 * P₃ ^ 4 + 10 * P₃ ^ 3 + 12 * P₃ ^ 2 + 8 * P₃ + 3) = P₃ ^ 6 := by
      zify [show 3 ≤ P₃ by omega]; ring
    omega
  have hmul : P₃ ^ 5 * ((P₃ - 3) * ((p + 1) * ((s₁ ^ 2 + s₁ + 1) * (s₂ ^ 2 + s₂ + 1)))) <
      P₃ ^ 5 * (P₃ * (p * (s₁ ^ 2 * s₂ ^ 2))) := by
    calc P₃ ^ 5 * ((P₃ - 3) * ((p + 1) * ((s₁ ^ 2 + s₁ + 1) * (s₂ ^ 2 + s₂ + 1))))
          = (P₃ - 3) * ((P₃ * (p + 1)) * ((P₃ ^ 2 * (s₁ ^ 2 + s₁ + 1)) * (P₃ ^ 2 * (s₂ ^ 2 + s₂ + 1)))) := by
              ring
      _ ≤ (P₃ - 3) * (((P₃ + 1) * p) * (((P₃ ^ 2 + P₃ + 1) * s₁ ^ 2) * ((P₃ ^ 2 + P₃ + 1) * s₂ ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3))
      _ = ((P₃ - 3) * (P₃ + 1) * (P₃ ^ 2 + P₃ + 1) ^ 2) * (p * (s₁ ^ 2 * s₂ ^ 2)) := by ring
      _ < P₃ ^ 6 * (p * (s₁ ^ 2 * s₂ ^ 2)) :=
          Nat.mul_lt_mul_of_pos_right hpoly
            (Nat.mul_pos hp_pr.pos (Nat.mul_pos (pow_pos hs₁_pr.pos 2) (pow_pos hs₂_pr.pos 2)))
      _ = P₃ ^ 5 * (P₃ * (p * (s₁ ^ 2 * s₂ ^ 2))) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Exact `K = 4` Bernoulli polynomial identity (all-positive remainder `9 * q ^ 2 + 10 * q + 8`)
and resulting Depth-1 defect inequality `(q - 4) * (2 * b₀ ^ 2 - c₀) < 4 * c₀` for all `5 ≤ q`. -/
private theorem k_four_depth1_defect_dawn {A P₃ q b₀ c₀ : ℕ}
    (hA_pos : 0 < A) (hq5 : 5 ≤ q) (hqp : q + 2 ≤ P₃)
    (hc₀_lt : c₀ < 2 * b₀ ^ 2)
    (hbern : (P₃ - 3) * σ 1 A < P₃ * A)
    (hσ_eq : σ 1 A * (c₀ * (q ^ 2 + q + 1)) = 2 * A * (b₀ ^ 2 * q ^ 2)) :
    (q - 4) * (q + 2) * (q ^ 2 + q + 1) + (9 * q ^ 2 + 10 * q + 8) = q ^ 3 * (q - 1) ∧
    (q - 4) * (2 * b₀ ^ 2 - c₀) < 4 * c₀ := by
  have hpoly : (q - 4) * (q + 2) * (q ^ 2 + q + 1) + (9 * q ^ 2 + 10 * q + 8) = q ^ 3 * (q - 1) := by
    zify [show 4 ≤ q by omega, show 1 ≤ q by omega]; ring
  have hq_bern : (q - 1) * σ 1 A < (q + 2) * A := by
    have hstep : (q - 1) * P₃ ≤ (q + 2) * (P₃ - 3) := by
      zify [show 1 ≤ q by omega, show 3 ≤ P₃ by omega]; nlinarith
    have hmul : (P₃ - 3) * ((q - 1) * σ 1 A) < (P₃ - 3) * ((q + 2) * A) := by
      calc (P₃ - 3) * ((q - 1) * σ 1 A) = (q - 1) * ((P₃ - 3) * σ 1 A) := by ring
        _ < (q - 1) * (P₃ * A) := Nat.mul_lt_mul_of_pos_left hbern (by omega)
        _ = ((q - 1) * P₃) * A := by ring
        _ ≤ ((q + 2) * (P₃ - 3)) * A := Nat.mul_le_mul_right A hstep
        _ = (P₃ - 3) * ((q + 2) * A) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with rfl | hp
    · rw [zero_mul, mul_zero] at hσ_eq
      have hpos : 0 < 2 * A * (b₀ ^ 2 * q ^ 2) := by
        have hb₀_pos : 0 < b₀ := by
          rcases Nat.eq_zero_or_pos b₀ with rfl | hbp
          · omega
          · exact hbp
        positivity
      omega
    · exact hp
  have h2b₀_lt : 2 * (q - 1) * q ^ 2 * b₀ ^ 2 < (q + 2) * (q ^ 2 + q + 1) * c₀ := by
    have hmul : A * (2 * (q - 1) * q ^ 2 * b₀ ^ 2) < A * ((q + 2) * (q ^ 2 + q + 1) * c₀) := by
      calc A * (2 * (q - 1) * q ^ 2 * b₀ ^ 2) = (q - 1) * (2 * A * (b₀ ^ 2 * q ^ 2)) := by ring
        _ = (q - 1) * (σ 1 A * (c₀ * (q ^ 2 + q + 1))) := by rw [← hσ_eq]
        _ = ((q - 1) * σ 1 A) * (c₀ * (q ^ 2 + q + 1)) := by ring
        _ < ((q + 2) * A) * (c₀ * (q ^ 2 + q + 1)) :=
            Nat.mul_lt_mul_of_pos_right hq_bern (by positivity)
        _ = A * ((q + 2) * (q ^ 2 + q + 1) * c₀) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq4_2b : (q - 4) * (2 * b₀ ^ 2) < q * c₀ := by
    have hmul : (q ^ 2 * (q - 1)) * ((q - 4) * (2 * b₀ ^ 2)) <
        (q ^ 2 * (q - 1)) * (q * c₀) := by
      calc (q ^ 2 * (q - 1)) * ((q - 4) * (2 * b₀ ^ 2))
            = (q - 4) * (2 * (q - 1) * q ^ 2 * b₀ ^ 2) := by ring
        _ < (q - 4) * ((q + 2) * (q ^ 2 + q + 1) * c₀) :=
            Nat.mul_lt_mul_of_pos_left h2b₀_lt (by omega)
        _ = ((q - 4) * (q + 2) * (q ^ 2 + q + 1)) * c₀ := by ring
        _ < (q ^ 3 * (q - 1)) * c₀ := Nat.mul_lt_mul_of_pos_right (by omega) hc₀_pos
        _ = (q ^ 2 * (q - 1)) * (q * c₀) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdef : (q - 4) * (2 * b₀ ^ 2 - c₀) < 4 * c₀ := by
    have hsub : (q - 4) * (2 * b₀ ^ 2 - c₀) + (q - 4) * c₀ = (q - 4) * (2 * b₀ ^ 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hc₀_lt.le]
    have hq_sp : (q - 4) * c₀ + 4 * c₀ = q * c₀ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 4 ≤ q)]
    omega
  exact ⟨hpoly, hdef⟩

/-- Depth-1 engine (Branch C-i): given `13 ≤ q`, `0 < b₀`, `Odd b₀`, `2 ≤ omega b₀`,
`c₀ = σ 1 (b₀ ^ 2) < 2 * b₀ ^ 2`, `(q - 4) * (2 * b₀ ^ 2 - c₀) < 4 * c₀`, and `q ∣ c₀`,
proves `q ^ 3 < 52 * b₀ ^ 4` across ALL 4 sub-branches (`D1-a`..`D1-d`). -/
private theorem depth1_q_cube_lt_52_b0_pow_four_dawn {q b₀ : ℕ}
    (hq_pr : q.Prime) (hq13 : 13 ≤ q) (hb₀_pos : 0 < b₀) (hb₀_od : Odd b₀)
    (hωb₀ : 2 ≤ omega b₀)
    (hc₀_lt : σ 1 (b₀ ^ 2) < 2 * b₀ ^ 2)
    (hdef : (q - 4) * (2 * b₀ ^ 2 - σ 1 (b₀ ^ 2)) < 4 * σ 1 (b₀ ^ 2))
    (hq_dvd : q ∣ σ 1 (b₀ ^ 2)) :
    q ^ 3 < 52 * b₀ ^ 4 := by
  have hc₀_od : Odd (σ 1 (b₀ ^ 2)) := odd_sigma_one_sq_of_odd_dawn hb₀_od
  have hq_prod : q ∣ ∏ s ∈ b₀.primeFactors, σ 1 (s ^ (2 * b₀.factorization s)) := by
    rwa [← sigma_one_sq_prod_dawn hb₀_pos]
  obtain ⟨s, hs_mem, hq_dvd_s⟩ := prime_dvd_finset_prod_dawn b₀.primeFactors _ hq_pr hq_prod
  have hs_pr : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
  have hs_od : Odd s := odd_of_dvd_odd_dawn hb₀_od (Nat.dvd_of_mem_primeFactors hs_mem)
  have hs3 : 3 ≤ s := by have := hs_pr.two_le; have := Nat.odd_iff.mp hs_od; omega
  set a' := b₀.factorization s
  have ha'1 : 1 ≤ a' :=
    (hs_pr.dvd_iff_one_le_factorization hb₀_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs_mem)
  have hsa'_dvd : s ^ a' ∣ b₀ := Nat.ordProj_dvd b₀ s
  set b₀₀ := b₀ / s ^ a'
  have hb₀_eq : b₀ = b₀₀ * s ^ a' := (Nat.div_mul_cancel hsa'_dvd).symm
  have hb₀₀_pos : 0 < b₀₀ := Nat.div_pos (Nat.le_of_dvd hb₀_pos hsa'_dvd) (pow_pos hs_pr.pos a')
  have hb₀₀_od : Odd b₀₀ := odd_of_dvd_odd_dawn hb₀_od ⟨s ^ a', hb₀_eq⟩
  have hcop_b₀₀s : Nat.Coprime b₀₀ s := by
    rw [Nat.coprime_comm]
    refine hs_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : s ^ (a' + 1) ∣ b₀ := by
      rw [hb₀_eq, pow_succ]; obtain ⟨u, hu⟩ := hd; exact ⟨u, by rw [hu]; ring⟩
    have hle : a' + 1 ≤ b₀.factorization s := (hs_pr.pow_dvd_iff_le_factorization hb₀_pos.ne').mp h
    omega
  set S := s ^ (2 * a')
  set sig := σ 1 S
  set c₀₀ := σ 1 (b₀₀ ^ 2)
  set c₁' := sig / q
  set t₀ := σ 1 (b₀ ^ 2) / q
  have hb₀2_eq : b₀ ^ 2 = b₀₀ ^ 2 * S := by
    dsimp only [S]; rw [hb₀_eq, mul_pow, ← pow_mul, mul_comm a' 2]
  have hc₀_split : σ 1 (b₀ ^ 2) = c₀₀ * sig := by
    rw [hb₀2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_b₀₀s.pow_left 2).pow_right (2 * a'))]
  have hsig_eq : sig = c₁' * q := (Nat.div_mul_cancel hq_dvd_s).symm
  have hc₀_qt₀ : σ 1 (b₀ ^ 2) = t₀ * q := (Nat.div_mul_cancel hq_dvd).symm
  have ht₀_eq : t₀ = c₀₀ * c₁' := by
    have hmul : q * t₀ = q * (c₀₀ * c₁') := by
      calc q * t₀ = t₀ * q := by ring
        _ = σ 1 (b₀ ^ 2) := hc₀_qt₀.symm
        _ = c₀₀ * (c₁' * q) := by rw [hc₀_split, hsig_eq]
        _ = q * (c₀₀ * c₁') := by ring
    exact Nat.mul_left_cancel hq_pr.pos hmul
  have hc₀₀_od : Odd c₀₀ := odd_of_dvd_odd_dawn hc₀_od ⟨sig, hc₀_split⟩
  have hc₀₀_1 : 1 ≤ c₀₀ := by obtain ⟨u, hu⟩ := hc₀₀_od; omega
  have hc₁'_1 : 1 ≤ c₁' := by
    rcases Nat.eq_zero_or_pos c₁' with h0 | hp
    · rw [h0, zero_mul] at hsig_eq
      have := prime_pow_lt_sigma_dawn hs_pr (by omega : 1 ≤ 2 * a')
      dsimp only [sig, S] at hsig_eq; omega
    · exact hp
  have hc₀₀_le_t₀ : c₀₀ ≤ t₀ := by
    rw [ht₀_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀₀ hc₁'_1
  have hc₀₀_lt : c₀₀ < 2 * b₀₀ ^ 2 := by
    have hS_lt : S < sig := prime_pow_lt_sigma_dawn hs_pr (by omega)
    have hmul : S * c₀₀ < S * (2 * b₀₀ ^ 2) := by
      calc S * c₀₀ = c₀₀ * S := by ring
        _ < c₀₀ * sig := Nat.mul_lt_mul_of_pos_left hS_lt hc₀₀_1
        _ = σ 1 (b₀ ^ 2) := hc₀_split.symm
        _ < 2 * b₀ ^ 2 := hc₀_lt
        _ = S * (2 * b₀₀ ^ 2) := by rw [hb₀2_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hqt₀_sq : q ^ 2 * t₀ ^ 2 < 4 * b₀ ^ 4 := by
    have h1 : q * t₀ < 2 * b₀ ^ 2 := by rw [mul_comm, ← hc₀_qt₀]; exact hc₀_lt
    have h := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    have hlhs : (q * t₀) ^ 2 = q ^ 2 * t₀ ^ 2 := by ring
    have hrhs : (2 * b₀ ^ 2) ^ 2 = 4 * b₀ ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  set Δ₀ := 2 * b₀ ^ 2 - σ 1 (b₀ ^ 2)
  have hΔ₀_pos : 1 ≤ Δ₀ := by dsimp only [Δ₀]; omega
  by_cases ha'2 : 2 ≤ a'
  · -- Subcases `D1-a` & `D1-b`: `2 ≤ a'`
    have hΔ₀_eq : 2 * b₀₀ ^ 2 * S = c₀₀ * sig + Δ₀ := by
      dsimp only [Δ₀]; rw [mul_assoc, ← hb₀2_eq, ← hc₀_split]; omega
    have hgeom : 1 + (s - 1) * sig = s * S := by
      have h := sigma_one_prime_pow_geom_eq hs_pr (2 * a'); rwa [pow_succ'] at h
    have hid : 2 * b₀₀ ^ 2 * (s - 1) * S + c₀₀ = c₀₀ * s * S + (s - 1) * Δ₀ := by
      calc 2 * b₀₀ ^ 2 * (s - 1) * S + c₀₀ = (s - 1) * (2 * b₀₀ ^ 2 * S) + c₀₀ := by ring
        _ = (s - 1) * (c₀₀ * sig + Δ₀) + c₀₀ := by rw [hΔ₀_eq]
        _ = c₀₀ * (1 + (s - 1) * sig) + (s - 1) * Δ₀ := by ring
        _ = c₀₀ * (s * S) + (s - 1) * Δ₀ := by rw [hgeom]
        _ = c₀₀ * s * S + (s - 1) * Δ₀ := by ring
    have hne : 2 * b₀₀ ^ 2 * (s - 1) ≠ c₀₀ * s := by
      intro heq
      have hod : Odd (c₀₀ * s) := hc₀₀_od.mul hs_od
      have hev : Even (2 * b₀₀ ^ 2 * (s - 1)) := ⟨b₀₀ ^ 2 * (s - 1), by ring⟩
      exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
    have h2q_lt : 2 * q < 3 * S := by
      have hle : q ≤ sig := by
        rw [hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right q hc₁'_1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
        (two_mul_sigma_lt_three_mul_dawn hs_pr hs3 (2 * a'))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `(D1-a)`: `S < c₀₀ ≤ t₀` ⇒ `4 * q ^ 4 < 36 * b₀ ^ 4` ⇒ `q ^ 3 < 52 * b₀ ^ 4`
      have hS_lt_c₀₀ : S < c₀₀ := by
        have h1 : (2 * b₀₀ ^ 2 * (s - 1) + 1) * S ≤ c₀₀ * s * S :=
          Nat.mul_le_mul_right S (by omega)
        have h2 : (2 * b₀₀ ^ 2 * (s - 1) + 1) * S = 2 * b₀₀ ^ 2 * (s - 1) * S + S := by ring
        have h3 : 0 < (s - 1) * Δ₀ := Nat.mul_pos (by omega) hΔ₀_pos
        omega
      have h2q_3t₀ : 2 * q < 3 * t₀ := by omega
      have h4q4 : 4 * q ^ 4 < 36 * b₀ ^ 4 := by
        have hsq : 4 * q ^ 2 < 9 * t₀ ^ 2 := by
          have h := Nat.pow_lt_pow_left h2q_3t₀ (by decide : 2 ≠ 0)
          have hlhs : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
          have hrhs : (3 * t₀) ^ 2 = 9 * t₀ ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        calc 4 * q ^ 4 = q ^ 2 * (4 * q ^ 2) := by ring
          _ < q ^ 2 * (9 * t₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hq_pr.pos 2)
          _ = 9 * (q ^ 2 * t₀ ^ 2) := by ring
          _ < 9 * (4 * b₀ ^ 4) := Nat.mul_lt_mul_of_pos_left hqt₀_sq (by decide)
          _ = 36 * b₀ ^ 4 := by ring
      have h13q : 13 * q ^ 3 ≤ q ^ 4 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hq13
      omega
    · -- `(D1-b)`: `S < s * Δ₀` ⇒ `q - 4 < 8 * s * b₀₀ ^ 2` ⇒ `1458 * q ^ 3 < 32448 * b₀ ^ 4`
      have hS_lt : S < s * Δ₀ := by
        have h1 : (c₀₀ * s + 1) * S ≤ 2 * b₀₀ ^ 2 * (s - 1) * S :=
          Nat.mul_le_mul_right S (by omega)
        have h2 : (c₀₀ * s + 1) * S = c₀₀ * s * S + S := by ring
        have hS1 : S < (s - 1) * Δ₀ := by omega
        exact lt_trans hS1 (Nat.mul_lt_mul_of_pos_right (by omega : s - 1 < s) hΔ₀_pos)
      have hq4_lt : q - 4 < 8 * s * b₀₀ ^ 2 := by
        have hmul : S * (q - 4) < S * (8 * s * b₀₀ ^ 2) := by
          calc S * (q - 4) = (q - 4) * S := by ring
            _ < (q - 4) * (s * Δ₀) := Nat.mul_lt_mul_of_pos_left hS_lt (by omega)
            _ = s * ((q - 4) * Δ₀) := by ring
            _ < s * (4 * σ 1 (b₀ ^ 2)) := Nat.mul_lt_mul_of_pos_left hdef hs_pr.pos
            _ < s * (4 * (2 * b₀ ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hc₀_lt (by decide)) hs_pr.pos
            _ = S * (8 * s * b₀₀ ^ 2) := by rw [hb₀2_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h9q : 9 * q < 104 * s * b₀₀ ^ 2 := by
        have h1 : 9 * q ≤ 13 * (q - 4) := by omega
        have h2 : 13 * (q - 4) < 13 * (8 * s * b₀₀ ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hq4_lt (by decide)
        linarith
      have h81q2 : 81 * q ^ 2 < 104 ^ 2 * s ^ 2 * b₀₀ ^ 4 := by
        have h := Nat.pow_lt_pow_left h9q (by decide : 2 ≠ 0)
        have hlhs : (9 * q) ^ 2 = 81 * q ^ 2 := by ring
        have hrhs : (104 * s * b₀₀ ^ 2) ^ 2 = 104 ^ 2 * s ^ 2 * b₀₀ ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have h9s2 : 9 * s ^ 2 ≤ S := by
        have h1 : 9 * s ^ 2 ≤ s ^ 4 := by
          have : 9 ≤ s ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hs3 2)
          calc 9 * s ^ 2 ≤ s ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ this
            _ = s ^ 4 := by ring
        exact le_trans h1 (Nat.pow_le_pow_right hs_pr.pos (by omega : 4 ≤ 2 * a'))
      have h1458 : 1458 * q ^ 3 < 3 * 104 ^ 2 * b₀ ^ 4 := by
        have hmul : s ^ 2 * (1458 * q ^ 3) < s ^ 2 * (3 * 104 ^ 2 * b₀ ^ 4) := by
          calc s ^ 2 * (1458 * q ^ 3) = (9 * s ^ 2) * ((81 * q ^ 2) * (2 * q)) := by ring
            _ ≤ S * ((81 * q ^ 2) * (2 * q)) := Nat.mul_le_mul_right _ h9s2
            _ < S * ((104 ^ 2 * s ^ 2 * b₀₀ ^ 4) * (3 * S)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h81q2 h2q_lt)
                  (pow_pos hs_pr.pos _)
            _ = s ^ 2 * (3 * 104 ^ 2 * (b₀₀ ^ 2 * S) ^ 2) := by ring
            _ = s ^ 2 * (3 * 104 ^ 2 * b₀ ^ 4) := by rw [← hb₀2_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      omega
  · -- Subcases `D1-c` & `D1-d`: `a' = 1`
    have ha'_eq1 : a' = 1 := by omega
    have hS_eq : S = s ^ 2 := by dsimp only [S]; rw [ha'_eq1, mul_one]
    have hsig_sq : sig = s ^ 2 + s + 1 := by
      dsimp only [sig]; rw [hS_eq]; exact sigma_prime_pow_two_eq_dawn hs_pr
    by_cases hsm : s < 2 * c₀₀
    · -- `(D1-c)`: `s < 2 * c₀₀` ⇒ `q < 4 * t₀ ^ 2` ⇒ `q ^ 3 < 16 * b₀ ^ 4`
      have hq_lt : q < 4 * t₀ ^ 2 := by
        have hle1 : q ≤ s ^ 2 + s + 1 := by
          rw [← hsig_sq, hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right q hc₁'_1
        have h1 : (s + 1) ^ 2 ≤ (2 * c₀₀) ^ 2 := Nat.pow_le_pow_left (by omega : s + 1 ≤ 2 * c₀₀) 2
        have h2 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
        have h3 : (2 * c₀₀) ^ 2 = 4 * c₀₀ ^ 2 := by ring
        have h4 : c₀₀ ^ 2 ≤ t₀ ^ 2 := Nat.pow_le_pow_left hc₀₀_le_t₀ 2
        omega
      have h16 : q ^ 3 < 16 * b₀ ^ 4 := by
        calc q ^ 3 = q ^ 2 * q := by ring
          _ < q ^ 2 * (4 * t₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hq_lt (pow_pos hq_pr.pos 2)
          _ = 4 * (q ^ 2 * t₀ ^ 2) := by ring
          _ < 4 * (4 * b₀ ^ 4) := Nat.mul_lt_mul_of_pos_left hqt₀_sq (by decide)
          _ = 16 * b₀ ^ 4 := by ring
      omega
    · -- `(D1-d)`: `2 * c₀₀ ≤ s`, `ω(b₀₀) ≥ 1` ⇒ `b₀₀ ≥ 3` ⇒ `c₀₀ ≥ 13` ⇒ `s ≥ 26` ⇒ `q < 13 * t₀` ⇒ `q^3 < 52 * b₀^4`
      have h2c₀₀_le : 2 * c₀₀ ≤ s := by omega
      have hωb₀₀ : 1 ≤ b₀₀.primeFactors.card := by
        have hs_not_b₀₀ : s ∉ b₀₀.primeFactors := fun hm ↦
          (hs_pr.coprime_iff_not_dvd.mp hcop_b₀₀s.symm) (Nat.dvd_of_mem_primeFactors hm)
        have hpf : b₀.primeFactors = b₀₀.primeFactors ∪ {s} := by
          conv_lhs => rw [hb₀_eq]
          rw [Nat.primeFactors_mul hb₀₀_pos.ne' (pow_ne_zero a' hs_pr.ne_zero),
            Nat.primeFactors_prime_pow (by omega : a' ≠ 0) hs_pr]
        unfold omega at hωb₀
        rw [hpf, Finset.union_singleton, Finset.card_insert_of_notMem hs_not_b₀₀] at hωb₀
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < b₀₀.primeFactors.card)
      have hu_pr : u.Prime := Nat.prime_of_mem_primeFactors hu
      have hu_od : Odd u := odd_of_dvd_odd_dawn hb₀₀_od (Nat.dvd_of_mem_primeFactors hu)
      have hb₀₀_3 : 3 ≤ b₀₀ :=
        le_trans (by have := hu_pr.two_le; have := Nat.odd_iff.mp hu_od; omega)
          (Nat.le_of_dvd hb₀₀_pos (Nat.dvd_of_mem_primeFactors hu))
      have hc₀₀_13 : 13 ≤ c₀₀ := thirteen_le_sigma_sq_of_three_le_dawn hb₀₀_3
      have hs26 : 26 ≤ s := by omega
      have h2Δ₀_ge : s ^ 2 - s ≤ 2 * Δ₀ := by
        have hstep : c₀₀ * s ^ 2 + s ^ 2 ≤ 2 * b₀ ^ 2 := by
          have h := Nat.mul_le_mul_right (s ^ 2) (by omega : c₀₀ + 1 ≤ 2 * b₀₀ ^ 2)
          have hL : (c₀₀ + 1) * s ^ 2 = c₀₀ * s ^ 2 + s ^ 2 := by ring
          have hR : 2 * b₀₀ ^ 2 * s ^ 2 = 2 * b₀ ^ 2 := by rw [hb₀2_eq, hS_eq]; ring
          rw [hL, hR] at h; exact h
        have hc₀_exp : σ 1 (b₀ ^ 2) = c₀₀ * s ^ 2 + c₀₀ * (s + 1) := by
          rw [hc₀_split, hsig_sq]; ring
        have h2c : 2 * (c₀₀ * (s + 1)) ≤ s ^ 2 + s := by
          have h := Nat.mul_le_mul_right (s + 1) h2c₀₀_le
          have hL : 2 * c₀₀ * (s + 1) = 2 * (c₀₀ * (s + 1)) := by ring
          have hR : s * (s + 1) = s ^ 2 + s := by ring
          rw [hL, hR] at h; exact h
        have hΔ₀_add : Δ₀ + σ 1 (b₀ ^ 2) = 2 * b₀ ^ 2 := Nat.sub_add_cancel hc₀_lt.le
        rw [hc₀_exp] at hΔ₀_add
        omega
      have h52Δ₀ : 25 * s ^ 2 ≤ 52 * Δ₀ := by
        have h1 : 26 * (s ^ 2 - s) ≤ 52 * Δ₀ := by omega
        have hs26' : 26 * s ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right s hs26
        have h2 : 25 * s ^ 2 ≤ 26 * (s ^ 2 - s) := by rw [Nat.mul_sub]; omega
        omega
      have h25s : 25 * (s ^ 2 + s + 1) < 26 * s ^ 2 := by
        have hs26' : 26 * s ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right s hs26
        omega
      have h625 : 625 * (q - 4) < 5408 * c₀₀ := by
        have hΔ₀_sig : (q - 4) * Δ₀ < 4 * c₀₀ * (s ^ 2 + s + 1) := by
          have h : 4 * σ 1 (b₀ ^ 2) = 4 * c₀₀ * (s ^ 2 + s + 1) := by rw [hc₀_split, hsig_sq]; ring
          rwa [h] at hdef
        have hmul : s ^ 2 * (625 * (q - 4)) < s ^ 2 * (5408 * c₀₀) := by
          calc s ^ 2 * (625 * (q - 4)) = 25 * (q - 4) * (25 * s ^ 2) := by ring
            _ ≤ 25 * (q - 4) * (52 * Δ₀) := Nat.mul_le_mul_left _ h52Δ₀
            _ = 1300 * ((q - 4) * Δ₀) := by ring
            _ < 1300 * (4 * c₀₀ * (s ^ 2 + s + 1)) := Nat.mul_lt_mul_of_pos_left hΔ₀_sig (by decide)
            _ = 208 * c₀₀ * (25 * (s ^ 2 + s + 1)) := by ring
            _ < 208 * c₀₀ * (26 * s ^ 2) := Nat.mul_lt_mul_of_pos_left h25s (by positivity)
            _ = s ^ 2 * (5408 * c₀₀) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hq_13t₀ : q < 13 * t₀ := by
        have h1 : 9 * q ≤ 13 * (q - 4) := by omega
        omega
      have hq4 : q ^ 4 < 676 * b₀ ^ 4 := by
        have hsq : q ^ 2 < 169 * t₀ ^ 2 := by
          have h := Nat.pow_lt_pow_left hq_13t₀ (by decide : 2 ≠ 0)
          have hrhs : (13 * t₀) ^ 2 = 169 * t₀ ^ 2 := by ring
          rwa [hrhs] at h
        calc q ^ 4 = q ^ 2 * q ^ 2 := by ring
          _ < q ^ 2 * (169 * t₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hq_pr.pos 2)
          _ = 169 * (q ^ 2 * t₀ ^ 2) := by ring
          _ < 169 * (4 * b₀ ^ 4) := Nat.mul_lt_mul_of_pos_left hqt₀_sq (by decide)
          _ = 676 * b₀ ^ 4 := by ring
      have h13q : 13 * q ^ 3 ≤ q ^ 4 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hq13
      omega

private theorem three_distinct_odd_ge_105_dawn {x y z : ℕ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hox : Odd x) (hoy : Odd y) (hoz : Odd z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    105 ≤ x * (y * z) := by
  have hord : ∀ u v w : ℕ, 3 ≤ u → Odd u → Odd v → Odd w →
      u < v → v < w → 105 ≤ u * (v * w) := by
    intro u v w hu3 hou hov how huv hvw
    have hv5 : 5 ≤ v := by have := odd_prime_ge_of_gt_dawn hou hov huv; omega
    have hw7 : 7 ≤ w := by have := odd_prime_ge_of_gt_dawn hov how hvw; omega
    exact Nat.mul_le_mul hu3 (Nat.mul_le_mul hv5 hw7)
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact hord x y z hx hox hoy hoz h1 h2
    · rcases lt_or_gt_of_ne hxz with h3 | h3
      · have := hord x z y hx hox hoz hoy h3 h2; linarith
      · have := hord z x y hz hoz hox hoy h3 h1; linarith
  · rcases lt_or_gt_of_ne hxz with h2 | h2
    · have := hord y x z hy hoy hox hoz h1 h2; linarith
    · rcases lt_or_gt_of_ne hyz with h3 | h3
      · have := hord y z x hy hoy hoz hox h3 h2; linarith
      · have := hord z y x hz hoz hoy hox h3 h1; linarith

/-- Unified Case-2 `k = 3` engine returning BOTH:
1. Unconditional `P₃ ^ 3 < 28 * b ^ 4` (used directly in Block 2B Case 6c-ii-B!), AND
2. `P₃ ^ 7 < 12500 * b ^ 8` OR the exact `q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))` residual
   (when `∀ q ∈ b.primeFactors, q < P₃`). -/
private theorem third_prime_case2_engine_dawn {A b P₃ r : ℕ}
    (hP₃_13 : 13 ≤ P₃) (hP₃_od : Odd P₃) (hA_pos : 0 < A) (hb_pos : 0 < b) (hb_od : Odd b)
    (hωb3 : 3 ≤ omega b) (hcop_Ab : Nat.Coprime A (b ^ 2))
    (hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2)
    (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hbern : (P₃ - 3) * σ 1 A < P₃ * A)
    (hr_pr : r.Prime) (hP₃_le_r : P₃ ≤ r) (hr_dvd : r ∣ σ 1 (b ^ 2)) :
    P₃ ^ 3 < 28 * b ^ 4 ∧
    ((∀ q ∈ b.primeFactors, q < P₃) →
      P₃ ^ 7 < 12500 * b ^ 8 ∨
      ∃ q ∈ b.primeFactors, b.factorization q = 1 ∧
        q < 2 * σ 1 ((b / q) ^ 2) ∧ q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))) := by
  have hP₃_pos : 0 < P₃ := by omega
  have hσb_od : Odd (σ 1 (b ^ 2)) := odd_sigma_one_sq_of_odd_dawn hb_od
  have hσb_pos : 0 < σ 1 (b ^ 2) := by obtain ⟨u, hu⟩ := hσb_od; omega
  have hσA_pos : 0 < σ 1 A := by
    rcases Nat.eq_zero_or_pos (σ 1 A) with h0 | hp
    · rw [h0, zero_mul] at hσ_eq
      have hpos : 0 < 2 * A * b ^ 2 := by positivity
      omega
    · exact hp
  have hΔ_bound : (P₃ - 3) * (2 * b ^ 2 - σ 1 (b ^ 2)) < 3 * σ 1 (b ^ 2) := by
    have hmul : A * ((P₃ - 3) * (2 * b ^ 2)) < A * (P₃ * σ 1 (b ^ 2)) := by
      calc A * ((P₃ - 3) * (2 * b ^ 2)) = (P₃ - 3) * (2 * A * b ^ 2) := by ring
        _ = (P₃ - 3) * (σ 1 A * σ 1 (b ^ 2)) := by rw [← hσ_eq]
        _ = ((P₃ - 3) * σ 1 A) * σ 1 (b ^ 2) := by ring
        _ < (P₃ * A) * σ 1 (b ^ 2) := Nat.mul_lt_mul_of_pos_right hbern hσb_pos
        _ = A * (P₃ * σ 1 (b ^ 2)) := by ring
    have h1 : (P₃ - 3) * (2 * b ^ 2) < P₃ * σ 1 (b ^ 2) := Nat.lt_of_mul_lt_mul_left hmul
    have hsub : (P₃ - 3) * (2 * b ^ 2 - σ 1 (b ^ 2)) + (P₃ - 3) * σ 1 (b ^ 2) =
        (P₃ - 3) * (2 * b ^ 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hσb_lt.le]
    have hP₃_sp : P₃ * σ 1 (b ^ 2) = (P₃ - 3) * σ 1 (b ^ 2) + 3 * σ 1 (b ^ 2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ P₃)]
    omega
  have hr_prod : r ∣ ∏ q ∈ b.primeFactors, σ 1 (q ^ (2 * b.factorization q)) := by
    rwa [← sigma_one_sq_prod_dawn hb_pos]
  obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_dawn b.primeFactors _ hr_pr hr_prod
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_od : Odd q := odd_of_dvd_odd_dawn hb_od (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_od; omega
  set a := b.factorization q
  have ha1 : 1 ≤ a :=
    (hq_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hqa_dvd : q ^ a ∣ b := Nat.ordProj_dvd b q
  set b₀ := b / q ^ a
  have hb_eq : b = b₀ * q ^ a := (Nat.div_mul_cancel hqa_dvd).symm
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos hqa_dvd) (pow_pos hq_pr.pos a)
  have hb₀_od : Odd b₀ := odd_of_dvd_odd_dawn hb_od ⟨q ^ a, hb_eq⟩
  have hcop_b₀q : Nat.Coprime b₀ q := by
    rw [Nat.coprime_comm]
    refine hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : q ^ (a + 1) ∣ b := by
      rw [hb_eq, pow_succ]; obtain ⟨u, hu⟩ := hd; exact ⟨u, by rw [hu]; ring⟩
    have hle : a + 1 ≤ b.factorization q := (hq_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
    omega
  set R := q ^ (2 * a)
  set sig := σ 1 R
  set c₀ := σ 1 (b₀ ^ 2)
  set c₁ := sig / r
  set t := σ 1 (b ^ 2) / r
  have hb2_eq : b ^ 2 = b₀ ^ 2 * R := by
    dsimp only [R]; rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  have hσb_split : σ 1 (b ^ 2) = c₀ * sig := by
    rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_b₀q.pow_left 2).pow_right (2 * a))]
  have hsig_eq : sig = c₁ * r := (Nat.div_mul_cancel hr_dvd_q).symm
  have hσb_rt : σ 1 (b ^ 2) = t * r := (Nat.div_mul_cancel hr_dvd).symm
  have ht_eq : t = c₀ * c₁ := by
    have hmul : r * t = r * (c₀ * c₁) := by
      calc r * t = t * r := by ring
        _ = σ 1 (b ^ 2) := hσb_rt.symm
        _ = c₀ * (c₁ * r) := by rw [hσb_split, hsig_eq]
        _ = r * (c₀ * c₁) := by ring
    exact Nat.mul_left_cancel hr_pr.pos hmul
  have hc₀_od : Odd c₀ := odd_of_dvd_odd_dawn hσb_od ⟨sig, hσb_split⟩
  have hc₀_1 : 1 ≤ c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
  have hc₁_1 : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | hp
    · rw [h0, zero_mul] at hsig_eq
      have := prime_pow_lt_sigma_dawn hq_pr (by omega : 1 ≤ 2 * a)
      dsimp only [sig, R] at hsig_eq; omega
    · exact hp
  have hc₀_le_t : c₀ ≤ t := by
    rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀ hc₁_1
  have hc₀_lt : c₀ < 2 * b₀ ^ 2 := by
    have hR_lt : R < sig := prime_pow_lt_sigma_dawn hq_pr (by omega)
    have hmul : R * c₀ < R * (2 * b₀ ^ 2) := by
      calc R * c₀ = c₀ * R := by ring
        _ < c₀ * sig := Nat.mul_lt_mul_of_pos_left hR_lt hc₀_1
        _ = σ 1 (b ^ 2) := hσb_split.symm
        _ < 2 * b ^ 2 := hσb_lt
        _ = R * (2 * b₀ ^ 2) := by rw [hb2_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hP₃t_sq : P₃ ^ 2 * t ^ 2 < 4 * b ^ 4 := by
    have h1 : P₃ * t < 2 * b ^ 2 := by
      calc P₃ * t ≤ r * t := Nat.mul_le_mul_right t hP₃_le_r
        _ = σ 1 (b ^ 2) := by rw [hσb_rt]; ring
        _ < 2 * b ^ 2 := hσb_lt
    have h := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    have hlhs : (P₃ * t) ^ 2 = P₃ ^ 2 * t ^ 2 := by ring
    have hrhs : (2 * b ^ 2) ^ 2 = 4 * b ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  set Δ := 2 * b ^ 2 - σ 1 (b ^ 2)
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hωb₀_ge2 : 2 ≤ omega b₀ := by
    have hq_not_b₀ : q ∉ b₀.primeFactors := fun hm ↦
      (hq_pr.coprime_iff_not_dvd.mp hcop_b₀q.symm) (Nat.dvd_of_mem_primeFactors hm)
    have hpf : b.primeFactors = b₀.primeFactors ∪ {q} := by
      conv_lhs => rw [hb_eq]
      rw [Nat.primeFactors_mul hb₀_pos.ne' (pow_ne_zero a hq_pr.ne_zero),
        Nat.primeFactors_prime_pow (by omega : a ≠ 0) hq_pr]
    unfold omega at hωb3 ⊢
    rw [hpf, Finset.union_singleton, Finset.card_insert_of_notMem hq_not_b₀] at hωb3
    omega
  by_cases ha2 : 2 ≤ a
  · -- Branch A (`2 ≤ a`): proves BOTH `P₃ ^ 3 < 28 * b ^ 4` AND `P₃ ^ 7 < 12500 * b ^ 8`!
    have hΔ_eq : 2 * b₀ ^ 2 * R = c₀ * sig + Δ := by
      dsimp only [Δ]; rw [mul_assoc, ← hb2_eq, ← hσb_split]; omega
    have hgeom : 1 + (q - 1) * sig = q * R := by
      have h := sigma_one_prime_pow_geom_eq hq_pr (2 * a); rwa [pow_succ'] at h
    have hid : 2 * b₀ ^ 2 * (q - 1) * R + c₀ = c₀ * q * R + (q - 1) * Δ := by
      calc 2 * b₀ ^ 2 * (q - 1) * R + c₀ = (q - 1) * (2 * b₀ ^ 2 * R) + c₀ := by ring
        _ = (q - 1) * (c₀ * sig + Δ) + c₀ := by rw [hΔ_eq]
        _ = c₀ * (1 + (q - 1) * sig) + (q - 1) * Δ := by ring
        _ = c₀ * (q * R) + (q - 1) * Δ := by rw [hgeom]
        _ = c₀ * q * R + (q - 1) * Δ := by ring
    have hne : 2 * b₀ ^ 2 * (q - 1) ≠ c₀ * q := by
      intro heq
      have hod : Odd (c₀ * q) := hc₀_od.mul hq_od
      have hev : Even (2 * b₀ ^ 2 * (q - 1)) := ⟨b₀ ^ 2 * (q - 1), by ring⟩
      exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
    have h2P₃_lt : 2 * P₃ < 3 * R := by
      have hle : P₃ ≤ sig :=
        le_trans hP₃_le_r (by rw [hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
        (two_mul_sigma_lt_three_mul_dawn hq_pr hq3 (2 * a))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Branch A1 (`R < c₀`): `P₃ ^ 4 < 9 * b ^ 4`
      have hR_lt_c₀ : R < c₀ := by
        have h1 : (2 * b₀ ^ 2 * (q - 1) + 1) * R ≤ c₀ * q * R := Nat.mul_le_mul_right R (by omega)
        have h2 : (2 * b₀ ^ 2 * (q - 1) + 1) * R = 2 * b₀ ^ 2 * (q - 1) * R + R := by ring
        have h3 : 0 < (q - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
        omega
      have hP₃4 : P₃ ^ 4 < 9 * b ^ 4 := by
        have h2P₃_3t : 2 * P₃ < 3 * t := by omega
        have hsq : 4 * P₃ ^ 2 < 9 * t ^ 2 := by
          have h := Nat.pow_lt_pow_left h2P₃_3t (by decide : 2 ≠ 0)
          have hlhs : (2 * P₃) ^ 2 = 4 * P₃ ^ 2 := by ring
          have hrhs : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        have h4 : 4 * P₃ ^ 4 < 36 * b ^ 4 := by
          calc 4 * P₃ ^ 4 = P₃ ^ 2 * (4 * P₃ ^ 2) := by ring
            _ < P₃ ^ 2 * (9 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hP₃_pos 2)
            _ = 9 * (P₃ ^ 2 * t ^ 2) := by ring
            _ < 9 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hP₃t_sq (by decide)
            _ = 36 * b ^ 4 := by ring
        omega
      have h3 : P₃ ^ 3 < 28 * b ^ 4 := by
        have hle : P₃ ^ 3 ≤ P₃ ^ 4 := Nat.pow_le_pow_right hP₃_pos (by decide)
        omega
      have h7 : P₃ ^ 7 < 12500 * b ^ 8 := by
        have h8 : P₃ ^ 8 < 81 * b ^ 8 := by
          have h := Nat.pow_lt_pow_left hP₃4 (by decide : 2 ≠ 0)
          have hlhs : (P₃ ^ 4) ^ 2 = P₃ ^ 8 := by ring
          have hrhs : (9 * b ^ 4) ^ 2 = 81 * b ^ 8 := by ring
          rwa [hlhs, hrhs] at h
        have hle : P₃ ^ 7 ≤ P₃ ^ 8 := Nat.pow_le_pow_right hP₃_pos (by decide)
        omega
      exact ⟨h3, fun _ ↦ Or.inl h7⟩
    · -- Branch A2 (`R < q * Δ`): `P₃ - 3 < 6 * q * b₀ ^ 2` ⇒ `P₃ ^ 3 < 28 * b ^ 4` AND `P₃ ^ 7 < 12500 * b ^ 8`!
      have hR_lt : R < q * Δ := by
        have h1 : (c₀ * q + 1) * R ≤ 2 * b₀ ^ 2 * (q - 1) * R := Nat.mul_le_mul_right R (by omega)
        have h2 : (c₀ * q + 1) * R = c₀ * q * R + R := by ring
        have hR1 : R < (q - 1) * Δ := by omega
        exact lt_trans hR1 (Nat.mul_lt_mul_of_pos_right (by omega : q - 1 < q) hΔ_pos)
      have hP₃_sub : P₃ - 3 < 6 * q * b₀ ^ 2 := by
        have hmul : R * (P₃ - 3) < R * (6 * q * b₀ ^ 2) := by
          calc R * (P₃ - 3) = (P₃ - 3) * R := by ring
            _ < (P₃ - 3) * (q * Δ) := Nat.mul_lt_mul_of_pos_left hR_lt (by omega)
            _ = q * ((P₃ - 3) * Δ) := by ring
            _ < q * (3 * σ 1 (b ^ 2)) := Nat.mul_lt_mul_of_pos_left hΔ_bound hq_pr.pos
            _ < q * (3 * (2 * b ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hσb_lt (by decide)) hq_pr.pos
            _ = R * (6 * q * b₀ ^ 2) := by rw [hb2_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h3 : P₃ ^ 3 < 28 * b ^ 4 := by
        have hsq : (P₃ - 3) ^ 2 < 36 * q ^ 2 * b₀ ^ 4 := by
          have h := Nat.pow_lt_pow_left hP₃_sub (by decide : 2 ≠ 0)
          have hrhs : (6 * q * b₀ ^ 2) ^ 2 = 36 * q ^ 2 * b₀ ^ 4 := by ring
          rwa [hrhs] at h
        have h9q2 : 9 * q ^ 2 ≤ R := by
          have h1 : 9 * q ^ 2 ≤ q ^ 4 := by
            have : 9 ≤ q ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2)
            calc 9 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ this
              _ = q ^ 4 := by ring
          exact le_trans h1 (Nat.pow_le_pow_right hq_pr.pos (by omega : 4 ≤ 2 * a))
        have h3P : 3 * P₃ * (P₃ - 3) ^ 2 < 18 * b ^ 4 := by
          have hmul : 6 * (3 * P₃ * (P₃ - 3) ^ 2) < 6 * (18 * b ^ 4) := by
            calc 6 * (3 * P₃ * (P₃ - 3) ^ 2) = 9 * ((2 * P₃) * (P₃ - 3) ^ 2) := by ring
              _ < 9 * ((3 * R) * (36 * q ^ 2 * b₀ ^ 4)) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2P₃_lt hsq) (by decide)
              _ = 108 * (9 * q ^ 2) * R * b₀ ^ 4 := by ring
              _ ≤ 108 * R * R * b₀ ^ 4 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9q2))
              _ = 6 * (18 * (b₀ ^ 2 * R) ^ 2) := by ring
              _ = 6 * (18 * b ^ 4) := by rw [← hb2_eq]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hP₃2 : P₃ ^ 2 ≤ 4 * (P₃ - 3) ^ 2 := by
          have h := Nat.pow_le_pow_left (by omega : P₃ ≤ 2 * (P₃ - 3)) 2
          have hrhs : (2 * (P₃ - 3)) ^ 2 = 4 * (P₃ - 3) ^ 2 := by ring
          rwa [hrhs] at h
        have h3P3 : 3 * P₃ ^ 3 < 72 * b ^ 4 := by
          calc 3 * P₃ ^ 3 = 3 * P₃ * P₃ ^ 2 := by ring
            _ ≤ 3 * P₃ * (4 * (P₃ - 3) ^ 2) := Nat.mul_le_mul_left _ hP₃2
            _ = 4 * (3 * P₃ * (P₃ - 3) ^ 2) := by ring
            _ < 4 * (18 * b ^ 4) := Nat.mul_lt_mul_of_pos_left h3P (by decide)
            _ = 72 * b ^ 4 := by ring
        omega
      have h7 : P₃ ^ 7 < 12500 * b ^ 8 := by
        have hq4_le : q ^ 4 ≤ R := Nat.pow_le_pow_right hq_pr.pos (by omega : 4 ≤ 2 * a)
        have h4 : (P₃ - 3) ^ 4 < 1296 * R * b₀ ^ 8 := by
          have h := Nat.pow_lt_pow_left hP₃_sub (by decide : 4 ≠ 0)
          have hrhs : (6 * q * b₀ ^ 2) ^ 4 = 1296 * q ^ 4 * b₀ ^ 8 := by ring
          rw [hrhs] at h
          calc (P₃ - 3) ^ 4 < 1296 * q ^ 4 * b₀ ^ 8 := h
            _ ≤ 1296 * R * b₀ ^ 8 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1296 hq4_le)
        have h3p : 8 * P₃ ^ 3 < 27 * R ^ 3 := by
          have h := Nat.pow_lt_pow_left h2P₃_lt (by decide : 3 ≠ 0)
          have hlhs : (2 * P₃) ^ 3 = 8 * P₃ ^ 3 := by ring
          have hrhs : (3 * R) ^ 3 = 27 * R ^ 3 := by ring
          rwa [hlhs, hrhs] at h
        have h834 : 8 * P₃ ^ 3 * (P₃ - 3) ^ 4 < 34992 * b ^ 8 := by
          calc 8 * P₃ ^ 3 * (P₃ - 3) ^ 4 < (27 * R ^ 3) * (1296 * R * b₀ ^ 8) :=
                Nat.mul_lt_mul_of_lt_of_lt h3p h4
            _ = 34992 * (b₀ ^ 2 * R) ^ 4 := by ring
            _ = 34992 * b ^ 8 := by rw [← hb2_eq]; ring
        have h10_13 : 10 ^ 4 * P₃ ^ 4 ≤ 13 ^ 4 * (P₃ - 3) ^ 4 := by
          have h := Nat.pow_le_pow_left (by omega : 10 * P₃ ≤ 13 * (P₃ - 3)) 4
          rw [mul_pow, mul_pow] at h; exact h
        have hconst : 13 ^ 4 * 34992 ≤ 12500 * (8 * 10 ^ 4) := by norm_num
        have hmul : (8 * 10 ^ 4) * P₃ ^ 7 < (8 * 10 ^ 4) * (12500 * b ^ 8) := by
          calc (8 * 10 ^ 4) * P₃ ^ 7 = 8 * P₃ ^ 3 * (10 ^ 4 * P₃ ^ 4) := by ring
            _ ≤ 8 * P₃ ^ 3 * (13 ^ 4 * (P₃ - 3) ^ 4) := Nat.mul_le_mul_left _ h10_13
            _ = 13 ^ 4 * (8 * P₃ ^ 3 * (P₃ - 3) ^ 4) := by ring
            _ < 13 ^ 4 * (34992 * b ^ 8) := Nat.mul_lt_mul_of_pos_left h834 (by decide)
            _ = (13 ^ 4 * 34992) * b ^ 8 := by ring
            _ ≤ (12500 * (8 * 10 ^ 4)) * b ^ 8 := Nat.mul_le_mul_right _ hconst
            _ = (8 * 10 ^ 4) * (12500 * b ^ 8) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact ⟨h3, fun _ ↦ Or.inl h7⟩
  · -- Branches B & C (`a = 1`)
    have ha_eq1 : a = 1 := by omega
    have hR_eq : R = q ^ 2 := by dsimp only [R]; rw [ha_eq1, mul_one]
    have hsig_sq : sig = q ^ 2 + q + 1 := by
      dsimp only [sig]; rw [hR_eq]; exact sigma_prime_pow_two_eq_dawn hq_pr
    have hb₀_div : b₀ = b / q := by dsimp only [b₀]; rw [ha_eq1, pow_one]
    by_cases hsm : q < 2 * c₀
    · -- Branch C (`a = 1`, `q < 2 * c₀`)
      have h3 : P₃ ^ 3 < 28 * b ^ 4 := by
        have hP₃_lt : P₃ < 4 * t ^ 2 := by
          have hle1 : P₃ ≤ q ^ 2 + q + 1 :=
            le_trans hP₃_le_r (by rw [← hsig_sq, hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1)
          have h1 : (q + 1) ^ 2 ≤ (2 * c₀) ^ 2 := Nat.pow_le_pow_left (by omega : q + 1 ≤ 2 * c₀) 2
          have h2 : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
          have h3' : (2 * c₀) ^ 2 = 4 * c₀ ^ 2 := by ring
          have h4 : c₀ ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hc₀_le_t 2
          omega
        have h16 : P₃ ^ 3 < 16 * b ^ 4 := by
          calc P₃ ^ 3 = P₃ ^ 2 * P₃ := by ring
            _ < P₃ ^ 2 * (4 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hP₃_lt (pow_pos hP₃_pos 2)
            _ = 4 * (P₃ ^ 2 * t ^ 2) := by ring
            _ < 4 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hP₃t_sq (by decide)
            _ = 16 * b ^ 4 := by ring
        omega
      refine ⟨h3, fun hall_lt ↦ ?_⟩
      by_cases hq13 : 13 ≤ q
      · -- Check `q ∣ σ 1 (b₀ ^ 2)` vs isolated residual `q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 (b₀ ^ 2))`
        by_cases hq_dvd_c₀ : q ∣ c₀
        · left
          have hq_lt_P₃ : q < P₃ := hall_lt q hq_mem
          have hqp2 : q + 2 ≤ P₃ := odd_prime_ge_of_gt_dawn hq_od hP₃_od hq_lt_P₃
          have hσ_eq' : σ 1 A * (c₀ * (q ^ 2 + q + 1)) = 2 * A * (b₀ ^ 2 * q ^ 2) := by
            rw [← hsig_sq, ← hσb_split, hσ_eq, hb2_eq, hR_eq]
          have hdef := (k_four_depth1_defect_dawn hA_pos (by omega) hqp2 hc₀_lt hbern hσ_eq').2
          have hq3_52 : q ^ 3 < 52 * b₀ ^ 4 :=
            depth1_q_cube_lt_52_b0_pow_four_dawn hq_pr hq13 hb₀_pos hb₀_od hωb₀_ge2 hc₀_lt hdef hq_dvd_c₀
          have h169P₃ : 169 * P₃ ≤ 183 * q ^ 2 := by
            have hle1 : P₃ ≤ q ^ 2 + q + 1 :=
              le_trans hP₃_le_r (by rw [← hsig_sq, hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1)
            have h14 : 169 * (q ^ 2 + q + 1) ≤ 183 * q ^ 2 := by
              have hq13sq : 13 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq13
              have h169_le : 169 ≤ 13 * q := by omega
              omega
            exact le_trans (Nat.mul_le_mul_left 169 hle1) h14
          have h169_7 : 169 ^ 7 * P₃ ^ 7 ≤ 183 ^ 7 * q ^ 14 := by
            have h := Nat.pow_le_pow_left h169P₃ 7
            have hlhs : (169 * P₃) ^ 7 = 169 ^ 7 * P₃ ^ 7 := by ring
            have hrhs : (183 * q ^ 2) ^ 7 = 183 ^ 7 * q ^ 14 := by ring
            rwa [hlhs, hrhs] at h
          have hq6_lt : q ^ 6 < 52 ^ 2 * b₀ ^ 8 := by
            have h := Nat.pow_lt_pow_left hq3_52 (by decide : 2 ≠ 0)
            have hlhs : (q ^ 3) ^ 2 = q ^ 6 := by ring
            have hrhs : (52 * b₀ ^ 4) ^ 2 = 52 ^ 2 * b₀ ^ 8 := by ring
            rwa [hlhs, hrhs] at h
          have hb_eq1 : b = b₀ * q := by rw [hb_eq, ha_eq1, pow_one]
          have hconst : 183 ^ 7 * 52 ^ 2 ≤ 12500 * 169 ^ 7 := by norm_num
          have h183_pos : 0 < 183 ^ 7 := by positivity
          have hmul : 169 ^ 7 * P₃ ^ 7 < 169 ^ 7 * (12500 * b ^ 8) := by
            calc 169 ^ 7 * P₃ ^ 7 ≤ 183 ^ 7 * q ^ 14 := h169_7
              _ = 183 ^ 7 * (q ^ 6 * q ^ 8) := by ring
              _ < 183 ^ 7 * ((52 ^ 2 * b₀ ^ 8) * q ^ 8) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_pos_right hq6_lt (pow_pos hq_pr.pos 8)) h183_pos
              _ = (183 ^ 7 * 52 ^ 2) * (b₀ * q) ^ 8 := by ring
              _ = (183 ^ 7 * 52 ^ 2) * b ^ 8 := by rw [← hb_eq1]
              _ ≤ (12500 * 169 ^ 7) * b ^ 8 := Nat.mul_le_mul_right _ hconst
              _ = 169 ^ 7 * (12500 * b ^ 8) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        · right
          -- Prove `q ^ 2 ∣ σ 1 A` since `q ^ 2 ∣ σ 1 A * (c₀ * (q ^ 2 + q + 1))` and `gcd(q, c₀ * (q^2+q+1)) = 1`
          have hcop_q_sig : Nat.Coprime q (q ^ 2 + q + 1) := prime_coprime_sq_add_self_add_one_dawn hq_pr
          have hcop_q_c₀ : Nat.Coprime q c₀ := hq_pr.coprime_iff_not_dvd.mpr hq_dvd_c₀
          have hcop_q2 : Nat.Coprime (q ^ 2) (c₀ * (q ^ 2 + q + 1)) :=
            (hcop_q_c₀.mul_right hcop_q_sig).pow_left 2
          have hq2_dvd_σA : q ^ 2 ∣ σ 1 A :=
            hcop_q2.dvd_of_dvd_mul_right
              ⟨2 * A * b₀ ^ 2, by rw [← hsig_sq, ← hσb_split, hσ_eq, hb2_eq, hR_eq]; ring⟩
          have _ := hcop_Ab
          refine ⟨q, hq_mem, ha_eq1, ?_, hq2_dvd_σA, ?_⟩
          · rwa [← hb₀_div]
          · rwa [← hb₀_div]
      · -- `q < 13` ⇒ `q ≤ 11` ⇒ `P₃ ≤ 133`, while `3 ≤ omega b` ⇒ `105 ≤ b` ⇒ `133 ^ 7 < 12500 * 105 ^ 8`!
        left
        have hq_le11 : q ≤ 11 := by have := Nat.odd_iff.mp hq_od; omega
        have hP₃_133 : P₃ ≤ 133 := by
          have hle1 : P₃ ≤ q ^ 2 + q + 1 :=
            le_trans hP₃_le_r (by rw [← hsig_sq, hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1)
          have hq2 : q ^ 2 ≤ 121 := le_trans (Nat.pow_le_pow_left hq_le11 2) (by decide)
          omega
        have hb_105 : 105 ≤ b := by
          have hcard2 : 2 ≤ b₀.primeFactors.card := hωb₀_ge2
          obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < b₀.primeFactors.card)
          have hp₁_pr : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
          have hp₂_pr : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
          have hp₁_od : Odd p₁ := odd_of_dvd_odd_dawn hb₀_od (Nat.dvd_of_mem_primeFactors hp₁)
          have hp₂_od : Odd p₂ := odd_of_dvd_odd_dawn hb₀_od (Nat.dvd_of_mem_primeFactors hp₂)
          have hp₁_3 : 3 ≤ p₁ := by have := hp₁_pr.two_le; have := Nat.odd_iff.mp hp₁_od; omega
          have hp₂_3 : 3 ≤ p₂ := by have := hp₂_pr.two_le; have := Nat.odd_iff.mp hp₂_od; omega
          have hq_ne1 : q ≠ p₁ := fun heq ↦
            (hq_pr.coprime_iff_not_dvd.mp hcop_b₀q.symm) (heq ▸ Nat.dvd_of_mem_primeFactors hp₁)
          have hq_ne2 : q ≠ p₂ := fun heq ↦
            (hq_pr.coprime_iff_not_dvd.mp hcop_b₀q.symm) (heq ▸ Nat.dvd_of_mem_primeFactors hp₂)
          have hcop_12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁_pr hp₂_pr).mpr hp12
          have hcop_q12 : Nat.Coprime q (p₁ * p₂) :=
            ((Nat.coprime_primes hq_pr hp₁_pr).mpr hq_ne1).mul_right
              ((Nat.coprime_primes hq_pr hp₂_pr).mpr hq_ne2)
          have hprod_dvd : q * (p₁ * p₂) ∣ b := by
            rw [hb_eq, ha_eq1, pow_one, mul_comm b₀ q]
            exact mul_dvd_mul_left q (hcop_12.mul_dvd_of_dvd_of_dvd
              (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂))
          have h105_le : 105 ≤ q * (p₁ * p₂) :=
            three_distinct_odd_ge_105_dawn hq3 hp₁_3 hp₂_3 hq_od hp₁_od hp₂_od hq_ne1 hq_ne2 hp12
          exact le_trans h105_le (Nat.le_of_dvd hb_pos hprod_dvd)
        calc P₃ ^ 7 ≤ 133 ^ 7 := Nat.pow_le_pow_left hP₃_133 7
          _ < 12500 * 105 ^ 8 := by norm_num
          _ ≤ 12500 * b ^ 8 := Nat.mul_le_mul_left 12500 (Nat.pow_le_pow_left hb_105 8)
    · -- Branch B (`a = 1`, `2 * c₀ ≤ q`): `150 ^ 2 * P₃ ^ 4 < 4 * 1313 ^ 2 * b ^ 4` ⇒ BOTH `P₃^3 < 28 b^4` & `P₃^7 < 12500 b^8`!
      have h2c₀_le : 2 * c₀ ≤ q := by omega
      have h2Δ_ge : q ^ 2 - q ≤ 2 * Δ := by
        have hstep : c₀ * q ^ 2 + q ^ 2 ≤ 2 * b ^ 2 := by
          have h := Nat.mul_le_mul_right (q ^ 2) (by omega : c₀ + 1 ≤ 2 * b₀ ^ 2)
          have hL : (c₀ + 1) * q ^ 2 = c₀ * q ^ 2 + q ^ 2 := by ring
          have hR : 2 * b₀ ^ 2 * q ^ 2 = 2 * b ^ 2 := by rw [hb2_eq, hR_eq]; ring
          rw [hL, hR] at h; exact h
        have hσ_exp : σ 1 (b ^ 2) = c₀ * q ^ 2 + c₀ * (q + 1) := by
          rw [hσb_split, hsig_sq]; ring
        have h2c : 2 * (c₀ * (q + 1)) ≤ q ^ 2 + q := by
          have h := Nat.mul_le_mul_right (q + 1) h2c₀_le
          have hL : 2 * c₀ * (q + 1) = 2 * (c₀ * (q + 1)) := by ring
          have hR : q * (q + 1) = q ^ 2 + q := by ring
          rw [hL, hR] at h; exact h
        have hΔ_add : Δ + σ 1 (b ^ 2) = 2 * b ^ 2 := Nat.sub_add_cancel hσb_lt.le
        rw [hσ_exp] at hΔ_add
        omega
      have hcard2 : 2 ≤ b₀.primeFactors.card := hωb₀_ge2
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < b₀.primeFactors.card)
      have hu_pr : u.Prime := Nat.prime_of_mem_primeFactors hu
      have hv_pr : v.Prime := Nat.prime_of_mem_primeFactors hv
      have hu_od : Odd u := odd_of_dvd_odd_dawn hb₀_od (Nat.dvd_of_mem_primeFactors hu)
      have hv_od : Odd v := odd_of_dvd_odd_dawn hb₀_od (Nat.dvd_of_mem_primeFactors hv)
      have hu3 : 3 ≤ u := by have := hu_pr.two_le; have := Nat.odd_iff.mp hu_od; omega
      have hv3 : 3 ≤ v := by have := hv_pr.two_le; have := Nat.odd_iff.mp hv_od; omega
      have huv15 : 15 ≤ u * v := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact Nat.mul_le_mul hu3 (by have := odd_prime_ge_of_gt_dawn hu_od hv_od hlt; omega : 5 ≤ v)
        · exact Nat.mul_le_mul (by have := odd_prime_ge_of_gt_dawn hv_od hu_od hgt; omega : 5 ≤ u) hv3
      have hb₀_15 : 15 ≤ b₀ :=
        le_trans huv15 (Nat.le_of_dvd hb₀_pos
          (((Nat.coprime_primes hu_pr hv_pr).mpr huv).mul_dvd_of_dvd_of_dvd
            (Nat.dvd_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hv)))
      have hc₀_226 : 226 ≤ c₀ := by
        have h1 := one_add_sq_le_sigma_sq_dawn (by omega : 2 ≤ b₀)
        have h2 : 225 ≤ b₀ ^ 2 := le_trans (by decide : 225 ≤ 15 ^ 2) (Nat.pow_le_pow_left hb₀_15 2)
        dsimp only [c₀]; omega
      have hq452 : 452 ≤ q := by omega
      have h20Δ : 9 * q ^ 2 ≤ 20 * Δ := by
        have h1 : 10 * (q ^ 2 - q) ≤ 20 * Δ := by omega
        have hq10 : 10 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
        have h2 : 9 * q ^ 2 ≤ 10 * (q ^ 2 - q) := by rw [Nat.mul_sub]; omega
        omega
      have h100q : 100 * (q ^ 2 + q + 1) < 101 * q ^ 2 := by
        have hq2 : 100 * q + 100 < q ^ 2 := by
          have : 452 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq452
          omega
        omega
      have hΔ_sig : (P₃ - 3) * Δ < 3 * c₀ * (q ^ 2 + q + 1) := by
        have h : 3 * σ 1 (b ^ 2) = 3 * c₀ * (q ^ 2 + q + 1) := by rw [hσb_split, hsig_sq]; ring
        rwa [h] at hΔ_bound
      have h15P₃ : 15 * (P₃ - 3) < 101 * c₀ := by
        have hmul : (60 * q ^ 2) * (15 * (P₃ - 3)) < (60 * q ^ 2) * (101 * c₀) := by
          calc (60 * q ^ 2) * (15 * (P₃ - 3)) = 100 * (P₃ - 3) * (9 * q ^ 2) := by ring
            _ ≤ 100 * (P₃ - 3) * (20 * Δ) := Nat.mul_le_mul_left _ h20Δ
            _ = 2000 * ((P₃ - 3) * Δ) := by ring
            _ < 2000 * (3 * c₀ * (q ^ 2 + q + 1)) := Nat.mul_lt_mul_of_pos_left hΔ_sig (by decide)
            _ = 60 * c₀ * (100 * (q ^ 2 + q + 1)) := by ring
            _ < 60 * c₀ * (101 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h100q (by positivity)
            _ = (60 * q ^ 2) * (101 * c₀) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h150P₃ : 150 * P₃ < 1313 * t := by
        have h1 : 10 * P₃ ≤ 13 * (P₃ - 3) := by omega
        omega
      have h150_sq : 150 ^ 2 * P₃ ^ 4 < 4 * 1313 ^ 2 * b ^ 4 := by
        have hsq : 150 ^ 2 * P₃ ^ 2 < 1313 ^ 2 * t ^ 2 := by
          have h := Nat.pow_lt_pow_left h150P₃ (by decide : 2 ≠ 0)
          have hlhs : (150 * P₃) ^ 2 = 150 ^ 2 * P₃ ^ 2 := by ring
          have hrhs : (1313 * t) ^ 2 = 1313 ^ 2 * t ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        calc 150 ^ 2 * P₃ ^ 4 = P₃ ^ 2 * (150 ^ 2 * P₃ ^ 2) := by ring
          _ < P₃ ^ 2 * (1313 ^ 2 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hP₃_pos 2)
          _ = 1313 ^ 2 * (P₃ ^ 2 * t ^ 2) := by ring
          _ < 1313 ^ 2 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hP₃t_sq (by decide)
          _ = 4 * 1313 ^ 2 * b ^ 4 := by ring
      have h3 : P₃ ^ 3 < 28 * b ^ 4 := by
        have h13_le : 13 * P₃ ^ 3 ≤ P₃ ^ 4 := by
          rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hP₃_13
        have hconst : 4 * 1313 ^ 2 ≤ 28 * (13 * 150 ^ 2) := by norm_num
        have hmul : (13 * 150 ^ 2) * P₃ ^ 3 < (13 * 150 ^ 2) * (28 * b ^ 4) := by
          calc (13 * 150 ^ 2) * P₃ ^ 3 = 150 ^ 2 * (13 * P₃ ^ 3) := by ring
            _ ≤ 150 ^ 2 * P₃ ^ 4 := Nat.mul_le_mul_left _ h13_le
            _ < 4 * 1313 ^ 2 * b ^ 4 := h150_sq
            _ ≤ (28 * (13 * 150 ^ 2)) * b ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = (13 * 150 ^ 2) * (28 * b ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h7 : P₃ ^ 7 < 12500 * b ^ 8 := by
        have hsq8 : 150 ^ 4 * P₃ ^ 8 < 16 * 1313 ^ 4 * b ^ 8 := by
          have h := Nat.pow_lt_pow_left h150_sq (by decide : 2 ≠ 0)
          have hlhs : (150 ^ 2 * P₃ ^ 4) ^ 2 = 150 ^ 4 * P₃ ^ 8 := by ring
          have hrhs : (4 * 1313 ^ 2 * b ^ 4) ^ 2 = 16 * 1313 ^ 4 * b ^ 8 := by ring
          rwa [hlhs, hrhs] at h
        have h13_le : 13 * P₃ ^ 7 ≤ P₃ ^ 8 := by
          rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hP₃_13
        have hconst : 16 * 1313 ^ 4 ≤ 12500 * (13 * 150 ^ 4) := by norm_num
        have hmul : (13 * 150 ^ 4) * P₃ ^ 7 < (13 * 150 ^ 4) * (12500 * b ^ 8) := by
          calc (13 * 150 ^ 4) * P₃ ^ 7 = 150 ^ 4 * (13 * P₃ ^ 7) := by ring
            _ ≤ 150 ^ 4 * P₃ ^ 8 := Nat.mul_le_mul_left _ h13_le
            _ < 16 * 1313 ^ 4 * b ^ 8 := hsq8
            _ ≤ (12500 * (13 * 150 ^ 4)) * b ^ 8 := Nat.mul_le_mul_right _ hconst
            _ = (13 * 150 ^ 4) * (12500 * b ^ 8) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact ⟨h3, fun _ ↦ Or.inl h7⟩

/-- **[Block 3 — Theorem 3 (Bug-Free `P₃(n)` `4/27` Depth-1 Engine & Exact `q² ∣ σ(A)` Residual Isolation)]**:
For every odd perfect number `n` with `P : OddPerfectParams n`, `P₃ := nthLargestPrimeFactor n 3`,
and `T := (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i)`:
1. **(K = 4 Bernoulli polynomial)**: `(q - 4) * (q + 2) * (q ^ 2 + q + 1) + (9 * q ^ 2 + 10 * q + 8) = q ^ 3 * (q - 1)` for all `5 ≤ q`.
2. **(`4/27` Depth-1 Engine + Exact Residual Isolation)**:
   EITHER **`P₃ ^ 27 < 12500 * n ^ 4`** (`4/27 ≈ 0.14815 < 2/13`),
   OR `P.α = 1`, `P.p ∈ T`, `∀ s ∈ T.erase P.p, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1`,
   `n = A * b ^ 2` with `A = P.p * ∏ s ∈ T.erase P.p, s ^ 2` and
   `b = ∏ s ∈ P.m.primeFactors \ T.erase P.p, s ^ P.m.factorization s`, AND
   `∃ q ∈ b.primeFactors, b.factorization q = 1 ∧ q < 2 * σ 1 ((b / q) ^ 2) ∧ q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))`.
3. **(Obstruction 1 inside `q ^ 2 ∣ σ 1 A`)**:
   `3 ≤ q → P.p < r → r ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ (P.p + 1) / 2)`.
4. **(Obstruction 2 inside `q ^ 2 ∣ σ 1 A`)**:
   `2 ≤ q → r₁ < x → x ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 * x ∣ r₁ ^ 2 + r₁ + 1)`. -/
theorem third_prime_four_twenty_sevenths_depth1_and_isolation
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (∀ q : ℕ, 5 ≤ q →
      (q - 4) * (q + 2) * (q ^ 2 + q + 1) + (9 * q ^ 2 + 10 * q + 8) = q ^ 3 * (q - 1)) ∧
    ((nthLargestPrimeFactor n 3) ^ 27 < 12500 * n ^ 4 ∨
      let T : Finset ℕ := (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i)
      let U : Finset ℕ := T.erase P.p
      let A : ℕ := P.p * ∏ s ∈ U, s ^ 2
      let b : ℕ := ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s
      P.α = 1 ∧ P.p ∈ T ∧
      (∀ s ∈ U, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1) ∧
      n = A * b ^ 2 ∧
      ∃ q ∈ b.primeFactors, b.factorization q = 1 ∧
        q < 2 * σ 1 ((b / q) ^ 2) ∧ q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))) ∧
    (∀ q r : ℕ, 3 ≤ q → P.p < r → r ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ (P.p + 1) / 2)) ∧
    (∀ q r₁ x : ℕ, 2 ≤ q → r₁ < x → x ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 * x ∣ r₁ ^ 2 + r₁ + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: exact `K = 4` polynomial identity
    intro q hq5; zify [show 4 ≤ q by omega, show 1 ≤ q by omega]; ring
  · -- Part 2: `P₃ ^ 27 < 12500 * n ^ 4` OR isolated `q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 (b₀ ^ 2))`
    obtain ⟨hω6, hP₃_13⟩ := omega_six_and_P3_ge_13_dawn n hodd hperf
    have hspec := nthLargestPrimeFactor_spec n hodd hperf
    set P₃ := nthLargestPrimeFactor n 3
    obtain ⟨_, hP₃_pr, hP₃_od, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
    set T : Finset ℕ := (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i)
    have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n i) (Finset.Icc 1 3 : Set ℕ) := by
      intro i hi j hj heq
      have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd heq (hspec.2.2 i j hi'.1 hij (by omega)).ne'
      · rfl
      · exact absurd heq (hspec.2.2 j i hj'.1 hji (by omega)).ne
    have hT_card : T.card = 3 := by
      dsimp only [T]; rw [Finset.card_image_of_injOn hinj]; decide
    have hT_sub : T ⊆ n.primeFactors := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have hi' := Finset.mem_Icc.mp hi
      exact (hspec.2.1 i hi'.1 (by omega)).1
    have hT_spec : ∀ r ∈ T, r.Prime ∧ Odd r ∧ P₃ ≤ r := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have hi' := Finset.mem_Icc.mp hi
      obtain ⟨_, hr_pr, hr_od, _, _⟩ := hspec.2.1 i hi'.1 (by omega)
      have hle : P₃ ≤ nthLargestPrimeFactor n i := by
        by_cases hi3 : i = 3
        · rw [hi3]
        · exact le_of_lt (hspec.2.2 i 3 hi'.1 (by omega) (by omega))
      exact ⟨hr_pr, hr_od, hle⟩
    have hT_dvd : (∏ r ∈ T, r ^ n.factorization r) ∣ n := by
      have hself := Nat.prod_factorization_pow_eq_self hperf.2.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hself
      exact ⟨∏ r ∈ n.primeFactors \ T, r ^ n.factorization r, by
        rw [mul_comm, Finset.prod_sdiff hT_sub, hself]⟩
    -- Case 0: `7 ≤ ∑ r ∈ T, n.factorization r`
    by_cases hsum_hi : 7 ≤ ∑ r ∈ T, n.factorization r
    · left
      have hle_n : P₃ ^ 7 ≤ n := by
        calc P₃ ^ 7 ≤ P₃ ^ (∑ r ∈ T, n.factorization r) := Nat.pow_le_pow_right hP₃_pr.pos hsum_hi
          _ = ∏ r ∈ T, P₃ ^ n.factorization r := (Finset.prod_pow_eq_pow_sum T _ P₃).symm
          _ ≤ ∏ r ∈ T, r ^ n.factorization r :=
              Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_left (hT_spec r hr).2.2 _
          _ ≤ n := Nat.le_of_dvd hperf.2 hT_dvd
      have h28 : P₃ ^ 28 ≤ n ^ 4 := by
        have h := Nat.pow_le_pow_left hle_n 4
        have hlhs : (P₃ ^ 7) ^ 4 = P₃ ^ 28 := by ring
        rwa [hlhs] at h
      have hlt : P₃ ^ 27 < P₃ ^ 28 := Nat.pow_lt_pow_right hP₃_pr.one_lt (by decide)
      have hn4 : n ^ 4 ≤ 12500 * n ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
      omega
    -- Now `∑ r ∈ T, n.factorization r ≤ 6`
    have hm_pos : 0 < P.m := m_pos_dawn P
    have hval_spec : ∀ r ∈ n.primeFactors,
        (r = P.p ∧ n.factorization r = P.α) ∨
        (r ≠ P.p ∧ r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧
          1 ≤ P.m.factorization r) := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      by_cases hrp : r = P.p
      · left; refine ⟨hrp, ?_⟩
        have hm_r : P.m.factorization r = 0 := by
          rw [Nat.factorization_eq_zero_iff]; right; left
          intro hd; exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (hrp ▸ hd)
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
          hrp, P.hp_prime.factorization_self, smul_eq_mul, mul_one, ← hrp, hm_r, smul_zero, add_zero]
      · right
        obtain ⟨hr_m, he1⟩ := non_euler_mem_m_dawn P hr hrp
        have hp_r : P.p.factorization r = 0 := by
          rw [Nat.factorization_eq_zero_iff]; right; left
          intro hd; exact hrp ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hd)
        have hn_r : n.factorization r = 2 * P.m.factorization r := by
          conv_lhs => rw [P.hn_eq]
          rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
            add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
            hp_r, smul_zero, zero_add, smul_eq_mul]
        exact ⟨hrp, hr_m, hn_r, he1⟩
    have hσ_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    by_cases hp_in : P.p ∈ T
    · -- Case 2 (`P.p ∈ T`): `P.α = 1`, `U = T.erase P.p` has card 2, all `e_s = 1`
      set U := T.erase P.p
      have hU_card : U.card = 2 := by dsimp only [U]; rw [Finset.card_erase_of_mem hp_in, hT_card]
      have hsum_split : ∑ r ∈ T, n.factorization r = P.α + ∑ s ∈ U, n.factorization s := by
        have hp_val : n.factorization P.p = P.α := by
          rcases hval_spec P.p (hT_sub hp_in) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        rw [← Finset.add_sum_erase T _ hp_in, hp_val]
      have hU_ge2 : ∀ s ∈ U, 2 ≤ n.factorization s := by
        intro s hs; have hne := (Finset.mem_erase.mp hs).1
        rcases hval_spec s (hT_sub (Finset.mem_of_mem_erase hs)) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
        · exact absurd h hne
        · omega
      have hsum_U_ge : 4 ≤ ∑ s ∈ U, n.factorization s := by
        calc 4 = ∑ _s ∈ U, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, hU_card]
          _ ≤ ∑ s ∈ U, n.factorization s := Finset.sum_le_sum hU_ge2
      have hα1 : P.α = 1 := by have := P.hα4; omega
      have hU_eq2 : ∀ s ∈ U, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1 := by
        intro s hs; have hne := (Finset.mem_erase.mp hs).1
        rcases hval_spec s (hT_sub (Finset.mem_of_mem_erase hs)) with ⟨h, _⟩ | ⟨_, hs_m, h2, he1⟩
        · exact absurd h hne
        · refine ⟨hs_m, ?_⟩
          by_contra hne1
          have hge4 : 4 ≤ n.factorization s := by omega
          have hcard : (U.erase s).card = 1 := by rw [Finset.card_erase_of_mem hs, hU_card]
          have hsum_er : 2 ≤ ∑ r ∈ U.erase s, n.factorization r := by
            calc 2 = ∑ _r ∈ U.erase s, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, hcard]
              _ ≤ ∑ r ∈ U.erase s, n.factorization r :=
                  Finset.sum_le_sum fun r hr ↦ hU_ge2 r (Finset.mem_of_mem_erase hr)
          have hU_sum : ∑ r ∈ U, n.factorization r =
              n.factorization s + ∑ r ∈ U.erase s, n.factorization r :=
            (Finset.add_sum_erase U _ hs).symm
          omega
      have hU_sub_m : U ⊆ P.m.primeFactors := fun s hs ↦ (hU_eq2 s hs).1
      set A := P.p * ∏ s ∈ U, s ^ 2
      set b := ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s
      have hb_pos : 0 < b :=
        Finset.prod_pos fun s hs ↦
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hs).1).pos _
      have hm_eq : P.m = (∏ s ∈ U, s) * b := by
        have hself := Nat.prod_factorization_pow_eq_self hm_pos.ne'
        rw [Finsupp.prod, Nat.support_factorization] at hself
        have hU_prod : ∏ s ∈ U, s ^ P.m.factorization s = ∏ s ∈ U, s :=
          Finset.prod_congr rfl fun s hs ↦ by rw [(hU_eq2 s hs).2, pow_one]
        calc P.m = ∏ s ∈ P.m.primeFactors, s ^ P.m.factorization s := hself.symm
          _ = (∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s) *
              ∏ s ∈ U, s ^ P.m.factorization s := (Finset.prod_sdiff hU_sub_m).symm
          _ = (∏ s ∈ U, s) * b := by rw [hU_prod, mul_comm]
      have hn_eq : n = A * b ^ 2 := by
        conv_lhs => rw [P.hn_eq]
        change P.p ^ P.α * P.m ^ 2 = A * b ^ 2
        dsimp only [A]; rw [hα1, pow_one, hm_eq, mul_pow, Finset.prod_pow]; ring
      have hb_od : Odd b := odd_of_dvd_odd_dawn hodd
        (by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) A)
      have hcop_Ab : Nat.Coprime A (b ^ 2) := by
        have hcop_pb : Nat.Coprime P.p b :=
          P.hcop.coprime_dvd_right ⟨∏ s ∈ U, s, by change P.m = b * ∏ s ∈ U, s; rw [hm_eq, mul_comm]⟩
        have hcop_Ub : Nat.Coprime (∏ s ∈ U, s ^ 2) b := by
          refine Nat.Coprime.prod_left fun s hs ↦ Nat.Coprime.prod_right fun t ht ↦ ?_
          have hs_pr := (hT_spec s (Finset.mem_of_mem_erase hs)).1
          have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1
          exact ((Nat.coprime_primes hs_pr ht_pr).mpr (fun heq ↦ (Finset.mem_sdiff.mp ht).2 (heq ▸ hs))).pow 2 _
        exact (hcop_pb.mul_left hcop_Ub).pow_right 2
      have hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2 := by
        rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_Ab, ← hn_eq, hσ_n, hn_eq]; ring
      have hA_pos : 0 < A :=
        Nat.mul_pos P.hp_prime.pos
          (Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s (Finset.mem_of_mem_erase hs)).1.pos 2)
      obtain ⟨s₁, s₂, hs12, hU_pair⟩ := Finset.card_eq_two.mp hU_card
      have hs₁_U : s₁ ∈ U := by rw [hU_pair]; exact Finset.mem_insert_self s₁ {s₂}
      have hs₂_U : s₂ ∈ U := by rw [hU_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
      have hA_eq_pair : A = P.p * (s₁ ^ 2 * s₂ ^ 2) := by
        dsimp only [A]; rw [hU_pair, Finset.prod_pair hs12]
      have hbern : (P₃ - 3) * σ 1 A < P₃ * A := by
        rw [hA_eq_pair]
        exact sigma_A_lt_bernoulli_three_dawn P.hp_prime
          (hT_spec s₁ (Finset.mem_of_mem_erase hs₁_U)).1
          (hT_spec s₂ (Finset.mem_of_mem_erase hs₂_U)).1
          hs12 (Finset.mem_erase.mp hs₁_U).1.symm (Finset.mem_erase.mp hs₂_U).1.symm
          (by omega) (hT_spec P.p hp_in).2.2
          (hT_spec s₁ (Finset.mem_of_mem_erase hs₁_U)).2.2
          (hT_spec s₂ (Finset.mem_of_mem_erase hs₂_U)).2.2
      have hA_lt_σA : A < σ 1 A := by
        have hcop_pU : Nat.Coprime P.p (∏ s ∈ U, s ^ 2) := by
          refine Nat.Coprime.prod_right fun s hs ↦ ?_
          exact ((Nat.coprime_primes P.hp_prime (hT_spec s (Finset.mem_of_mem_erase hs)).1).mpr
            (Finset.mem_erase.mp hs).1.symm).pow_right 2
        dsimp only [A]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pU,
          sigma_prime_pow_one_eq_dawn P.hp_prime,
          sigma_one_prod_prime_sq_dawn U (fun s hs ↦ (hT_spec s (Finset.mem_of_mem_erase hs)).1)]
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.prod_le_prod fun s _ ↦ by omega) (Finset.prod_pos fun _ _ ↦ by positivity)
      have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
        have hσb_pos : 0 < σ 1 (b ^ 2) := by
          obtain ⟨u, hu⟩ := odd_sigma_one_sq_of_odd_dawn hb_od; omega
        have hmul : A * σ 1 (b ^ 2) < A * (2 * b ^ 2) := by
          calc A * σ 1 (b ^ 2) < σ 1 A * σ 1 (b ^ 2) := Nat.mul_lt_mul_of_pos_right hA_lt_σA hσb_pos
            _ = 2 * A * b ^ 2 := hσ_eq
            _ = A * (2 * b ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hex_r : ∃ r ∈ T, r ∣ σ 1 (b ^ 2) := by
        by_contra hno; push Not at hno
        have hcop_A_σb : Nat.Coprime A (σ 1 (b ^ 2)) := by
          have hcop_p := P.hp_prime.coprime_iff_not_dvd.mpr (hno P.p hp_in)
          have hcop_U : Nat.Coprime (∏ s ∈ U, s ^ 2) (σ 1 (b ^ 2)) := by
            refine Nat.Coprime.prod_left fun s hs ↦ ?_
            have hs_in := Finset.mem_of_mem_erase hs
            exact ((hT_spec s hs_in).1.coprime_iff_not_dvd.mpr (hno s hs_in)).pow_left 2
          exact hcop_p.mul_left hcop_U
        have h2_dvd_σA : 2 ∣ σ 1 A := by
          have hcop_pU : Nat.Coprime P.p (∏ s ∈ U, s ^ 2) := by
            refine Nat.Coprime.prod_right fun s hs ↦ ?_
            exact ((Nat.coprime_primes P.hp_prime (hT_spec s (Finset.mem_of_mem_erase hs)).1).mpr
              (Finset.mem_erase.mp hs).1.symm).pow_right 2
          dsimp only [A]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pU, sigma_prime_pow_one_eq_dawn P.hp_prime]
          exact dvd_mul_of_dvd_left (by have := P.hp4; omega : 2 ∣ P.p + 1) _
        obtain ⟨σh, hσh⟩ := h2_dvd_σA
        have hA_dvd_σh : A ∣ σh := by
          have hbal' : σh * σ 1 (b ^ 2) = A * b ^ 2 := by
            have h1 : 2 * (σh * σ 1 (b ^ 2)) = 2 * (A * b ^ 2) := by
              calc 2 * (σh * σ 1 (b ^ 2)) = (2 * σh) * σ 1 (b ^ 2) := by ring
                _ = σ 1 A * σ 1 (b ^ 2) := by rw [← hσh]
                _ = 2 * A * b ^ 2 := hσ_eq
                _ = 2 * (A * b ^ 2) := by ring
            exact Nat.mul_left_cancel (by decide : 0 < 2) h1
          exact hcop_A_σb.dvd_of_dvd_mul_right ⟨b ^ 2, hbal'⟩
        have h2A_le : 2 * A ≤ σ 1 A := by
          have hσh_pos : 0 < σh := by
            rcases Nat.eq_zero_or_pos σh with rfl | hp
            · rw [mul_zero] at hσh; omega
            · exact hp
          have := Nat.le_of_dvd hσh_pos hA_dvd_σh; omega
        have hbad : (P₃ - 3) * (2 * A) < P₃ * A :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ h2A_le) hbern
        have hmul : A * (2 * (P₃ - 3)) < A * P₃ := by linarith
        have := Nat.lt_of_mul_lt_mul_left hmul
        omega
      obtain ⟨r, hr_T, hr_dvd⟩ := hex_r
      have hb_pf : b.primeFactors = P.m.primeFactors \ U := by
        dsimp only [b]; ext s; rw [Finset.mem_sdiff, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hs_pr, hs_dvd, _⟩
          obtain ⟨t, ht, hst⟩ := prime_dvd_finset_prod_dawn (P.m.primeFactors \ U) _ hs_pr hs_dvd
          have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1
          rw [(Nat.prime_dvd_prime_iff_eq hs_pr ht_pr).mp (hs_pr.dvd_of_dvd_pow hst)]
          exact Finset.mem_sdiff.mp ht
        · rintro ⟨hs_m, hs_notU⟩
          have hs_pr := Nat.prime_of_mem_primeFactors hs_m
          have hfa : 1 ≤ P.m.factorization s :=
            (hs_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs_m)
          exact ⟨hs_pr, dvd_trans (dvd_pow_self s (by omega))
            (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hs_m, hs_notU⟩)), hb_pos.ne'⟩
      have hωb3 : 3 ≤ omega b := by
        have hωn := (omega_and_radical_eq_of_params n P).2.2.1
        unfold omega at hω6 hωn ⊢
        rw [hb_pf, Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub_m]; omega
      have hall_lt : ∀ q ∈ b.primeFactors, q < P₃ := by
        intro q hq
        rw [hb_pf, Finset.mem_sdiff] at hq
        have hq_n : q ∈ n.primeFactors := by
          rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hq.1
        have hq_nep : q ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq.1)
        have hq_notT : q ∉ T := fun hqT ↦ hq.2 (Finset.mem_erase.mpr ⟨hq_nep, hqT⟩)
        exact lt_P3_of_not_mem_top3_dawn (by omega) hq_n hq_notT
      have heng := (third_prime_case2_engine_dawn hP₃_13 hP₃_od hA_pos hb_pos hb_od hωb3 hcop_Ab
        hσ_eq hσb_lt hbern (hT_spec r hr_T).1 (hT_spec r hr_T).2.2 hr_dvd).2 hall_lt
      rcases heng with hP₃7 | hres
      · left
        have hA_ge : P₃ ^ 5 ≤ A := by
          rw [hA_eq_pair]
          calc P₃ ^ 5 = P₃ * (P₃ ^ 2 * P₃ ^ 2) := by ring
            _ ≤ P.p * (s₁ ^ 2 * s₂ ^ 2) :=
                Nat.mul_le_mul (hT_spec P.p hp_in).2.2
                  (Nat.mul_le_mul (Nat.pow_le_pow_left (hT_spec s₁ (Finset.mem_of_mem_erase hs₁_U)).2.2 2)
                    (Nat.pow_le_pow_left (hT_spec s₂ (Finset.mem_of_mem_erase hs₂_U)).2.2 2))
        calc P₃ ^ 27 = P₃ ^ 7 * (P₃ ^ 5) ^ 4 := by ring
          _ < (12500 * b ^ 8) * A ^ 4 :=
              Nat.mul_lt_mul_of_lt_of_le hP₃7 (Nat.pow_le_pow_left hA_ge 4) (pow_pos hA_pos 4)
          _ = 12500 * (A * b ^ 2) ^ 4 := by ring
          _ = 12500 * n ^ 4 := by rw [← hn_eq]
      · right
        exact ⟨hα1, hp_in, hU_eq2, hn_eq, hres⟩
    · -- Case 1 (`P.p ∉ T`): `P₃ ^ 7 < 2 * n` ⇒ `P₃ ^ 27 < 12500 * n ^ 4`
      left
      have hT_ge2 : ∀ s ∈ T, 2 ≤ n.factorization s := by
        intro s hs; have hne : s ≠ P.p := fun heq ↦ hp_in (heq ▸ hs)
        rcases hval_spec s (hT_sub hs) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
        · exact absurd h hne
        · omega
      have hT_eq2 : ∀ s ∈ T, n.factorization s = 2 := by
        intro s hs
        by_contra hne2
        have hge4 : 4 ≤ n.factorization s := by
          have hne : s ≠ P.p := fun heq ↦ hp_in (heq ▸ hs)
          rcases hval_spec s (hT_sub hs) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
          · exact absurd h hne
          · omega
        have hcard : (T.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hT_card]
        have hsum_er : 4 ≤ ∑ r ∈ T.erase s, n.factorization r := by
          calc 4 = ∑ _r ∈ T.erase s, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, hcard]
            _ ≤ ∑ r ∈ T.erase s, n.factorization r :=
                Finset.sum_le_sum fun r hr ↦ hT_ge2 r (Finset.mem_of_mem_erase hr)
        have hT_sum : ∑ r ∈ T, n.factorization r =
            n.factorization s + ∑ r ∈ T.erase s, n.factorization r :=
          (Finset.add_sum_erase T _ hs).symm
        omega
      set A := ∏ s ∈ T, s ^ 2
      have hA_eq : ∏ s ∈ T, s ^ n.factorization s = A :=
        Finset.prod_congr rfl fun s hs ↦ by rw [hT_eq2 s hs]
      have hA_dvd : A ∣ n := hA_eq ▸ hT_dvd
      set B := n / A
      have hn_eq : n = A * B := (Nat.mul_div_cancel' hA_dvd).symm
      have hA_pos : 0 < A := Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s hs).1.pos 2
      have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd hperf.2 hA_dvd) hA_pos
      have hcop_AB : Nat.Coprime A B := by
        refine Nat.Coprime.prod_left fun s hs ↦ ?_
        have hs_pr := (hT_spec s hs).1
        refine (hs_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
        have hs3 : s ^ 3 ∣ n := by
          rw [hn_eq, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
          exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun x ↦ x ^ 2) hs) hd
        have := (hs_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp hs3
        have := hT_eq2 s hs; omega
      have hσ_eq : σ 1 A * σ 1 B = 2 * A * B := by
        rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_AB, ← hn_eq, hσ_n, hn_eq]; ring
      have hp_dvd_B : P.p ∣ B := by
        have hp_dvd_n : P.p ∣ A * B := by
          rw [← hn_eq]; conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
        have hcop_pA : Nat.Coprime P.p A := by
          refine Nat.Coprime.prod_right fun s hs ↦ ?_
          exact ((Nat.coprime_primes P.hp_prime (hT_spec s hs).1).mpr
            (fun heq ↦ hp_in (heq ▸ hs))).pow_right 2
        exact hcop_pA.dvd_of_dvd_mul_left hp_dvd_n
      have hB_gt1 : 1 < B := lt_of_lt_of_le P.hp_prime.one_lt (Nat.le_of_dvd hB_pos hp_dvd_B)
      have hB_lt_σB : B < σ 1 B := by
        have hsub : ({1, B} : Finset ℕ) ⊆ B.divisors := by
          intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          refine Nat.mem_divisors.mpr ⟨?_, hB_pos.ne'⟩
          rcases hd with rfl | rfl
          · exact one_dvd B
          · exact dvd_rfl
        have hle : ∑ d ∈ ({1, B} : Finset ℕ), d ≤ σ 1 B := by
          rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_pair hB_gt1.ne] at hle; omega
      have hσA_lt : σ 1 A < 2 * A := by
        have hσA_pos : 0 < σ 1 A := by
          rw [sigma_one_prod_prime_sq_dawn T (fun s hs ↦ (hT_spec s hs).1)]
          exact Finset.prod_pos fun _ _ ↦ by positivity
        have hmul : B * σ 1 A < B * (2 * A) := by
          calc B * σ 1 A = σ 1 A * B := by ring
            _ < σ 1 A * σ 1 B := Nat.mul_lt_mul_of_pos_left hB_lt_σB hσA_pos
            _ = 2 * A * B := hσ_eq
            _ = B * (2 * A) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hA_lt_σA : A < σ 1 A := by
        rw [sigma_one_prod_prime_sq_dawn T (fun s hs ↦ (hT_spec s hs).1)]
        obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        dsimp only [A]
        rw [← Finset.mul_prod_erase T (fun s ↦ s ^ 2) hs₀,
          ← Finset.mul_prod_erase T (fun s ↦ s ^ 2 + s + 1) hs₀]
        exact Nat.mul_lt_mul_of_lt_of_le (by omega)
          (Finset.prod_le_prod fun s _ ↦ by omega) (Finset.prod_pos fun _ _ ↦ by positivity)
      have hσB_lt : σ 1 B < 2 * B := by
        have hmul : A * σ 1 B < A * (2 * B) := by
          calc A * σ 1 B < σ 1 A * σ 1 B := Nat.mul_lt_mul_of_pos_right hA_lt_σA (by omega)
            _ = 2 * A * B := hσ_eq
            _ = A * (2 * B) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hex_q : ∃ q ∈ T, q ∣ σ 1 B := by
        by_contra hno; push Not at hno
        have hcop : Nat.Coprime A (σ 1 B) :=
          Nat.Coprime.prod_left fun s hs ↦ ((hT_spec s hs).1.coprime_iff_not_dvd.mpr (hno s hs)).pow_left 2
        have hA_dvd_σA : A ∣ σ 1 A := hcop.dvd_of_dvd_mul_right ⟨2 * B, by linarith⟩
        obtain ⟨c, hc⟩ := hA_dvd_σA
        have hc_eq1 : c = 1 := by
          rcases Nat.eq_zero_or_pos c with rfl | hp
          · rw [mul_zero] at hc; omega
          · by_contra hne1
            have : 2 * A ≤ A * c := by
              calc 2 * A = A * 2 := by ring
                _ ≤ A * c := Nat.mul_le_mul_left A (by omega)
            omega
        rw [hc_eq1, mul_one] at hc; omega
      obtain ⟨q, hq_T, hq_dvd_σB⟩ := hex_q
      have hP₃_lt_2B : P₃ < 2 * B :=
        lt_of_le_of_lt (le_trans (hT_spec q hq_T).2.2 (Nat.le_of_dvd (by omega) hq_dvd_σB)) hσB_lt
      have hP₃6_le_A : P₃ ^ 6 ≤ A := by
        calc P₃ ^ 6 = (P₃ ^ 2) ^ T.card := by rw [hT_card]; ring
          _ = ∏ _s ∈ T, P₃ ^ 2 := (Finset.prod_const _).symm
          _ ≤ ∏ s ∈ T, s ^ 2 := Finset.prod_le_prod fun s hs ↦ Nat.pow_le_pow_left (hT_spec s hs).2.2 2
      have hP₃7 : P₃ ^ 7 < 2 * n := by
        calc P₃ ^ 7 = P₃ ^ 6 * P₃ := by ring
          _ < A * (2 * B) := Nat.mul_lt_mul_of_le_of_lt hP₃6_le_A hP₃_lt_2B hA_pos
          _ = 2 * (A * B) := by ring
          _ = 2 * n := by rw [← hn_eq]
      have h28 : P₃ ^ 28 < 16 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left hP₃7 (by decide : 4 ≠ 0)
        have hlhs : (P₃ ^ 7) ^ 4 = P₃ ^ 28 := by ring
        have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hlt : P₃ ^ 27 < P₃ ^ 28 := Nat.pow_lt_pow_right hP₃_pr.one_lt (by decide)
      omega
  · -- Part 3: Obstruction 1 (`P.p < r ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ (P.p + 1) / 2)`)
    intro q r hq3 hpr hr_le hdvd
    have hh_pos : 0 < (P.p + 1) / 2 := by have := P.hp_prime.two_le; omega
    have hq2_le : q ^ 2 ≤ (P.p + 1) / 2 := Nat.le_of_dvd hh_pos hdvd
    have h2q2 : 2 * q ^ 2 ≤ P.p + 1 := by omega
    have hq3_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
    omega
  · -- Part 4: Obstruction 2 (`2 ≤ q → r₁ < x ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 * x ∣ r₁ ^ 2 + r₁ + 1)`)
    intro q r₁ x hq2 hr₁x hx_le hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · rw [mul_zero] at hm; omega
      · exact hp
    by_cases hm1 : m = 1
    · rw [hm1, mul_one] at hm
      have hq2_pos : 0 < q ^ 2 := pow_pos (by omega) 2
      have hq2_sub : q ^ 2 - 1 ≤ r₁ := by
        by_contra hlt
        have hr_le : r₁ + 2 ≤ q ^ 2 := by omega
        have h1 : r₁ * q ^ 2 < q ^ 2 * x := by
          rw [mul_comm r₁]; exact Nat.mul_lt_mul_of_pos_left hr₁x hq2_pos
        have h2 : r₁ ^ 2 + r₁ + 1 ≤ r₁ * q ^ 2 := by
          rcases Nat.eq_zero_or_pos r₁ with rfl | hr1p
          · simp only [zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul] at hm ⊢
            have : 4 ≤ q ^ 2 * x := by nlinarith
            omega
          · nlinarith
        omega
      have hr₁_le : r₁ ≤ q ^ 2 + q := by omega
      have hq2_dvd : q ^ 2 ∣ r₁ ^ 2 + r₁ + 1 := ⟨x, hm⟩
      by_cases hr_eq : r₁ = q ^ 2 - 1
      · have hid : r₁ ^ 2 + r₁ + 1 = q ^ 2 * (q ^ 2 - 1) + 1 := by
          zify [show 1 ≤ q ^ 2 by nlinarith] at hr_eq ⊢; rw [hr_eq]; ring
        rw [hid] at hq2_dvd
        have hd1 : q ^ 2 ∣ 1 := (Nat.dvd_add_right (dvd_mul_right (q ^ 2) _)).mp hq2_dvd
        have := Nat.le_of_dvd (by decide) hd1
        nlinarith
      · set d := r₁ - q ^ 2
        have hd_le : d ≤ q := by omega
        have hr_d : r₁ = q ^ 2 + d := by omega
        have hid : r₁ ^ 2 + r₁ + 1 = q ^ 2 * (q ^ 2 + 2 * d + 1) + (d ^ 2 + d + 1) := by
          rw [hr_d]; ring
        rw [hid] at hq2_dvd
        have hd_dvd : q ^ 2 ∣ d ^ 2 + d + 1 :=
          (Nat.dvd_add_right (dvd_mul_right (q ^ 2) _)).mp hq2_dvd
        by_cases hd_eq : d = q
        · rw [hd_eq] at hd_dvd
          have hd_q1 : q ^ 2 ∣ q + 1 :=
            (Nat.dvd_add_right dvd_rfl).mp (by rwa [add_assoc] at hd_dvd)
          have hle := Nat.le_of_dvd (by omega) hd_q1
          nlinarith
        · have hle := Nat.le_of_dvd (by positivity) hd_dvd
          have hd_lt : d + 1 ≤ q := by omega
          nlinarith
    · -- `2 ≤ m`: handle `x ≤ 1` directly, else `r₁ ^ 2 + r₁ + 1 < x ^ 2 ≤ (q ^ 2 + q + 1) * x < 2 * q ^ 2 * x`
      have h2m : 2 ≤ m := by omega
      by_cases hx2 : 2 ≤ x
      · have hstep1 : r₁ ^ 2 + r₁ + 1 < x ^ 2 := by
          have hr_le : r₁ + 1 ≤ x := hr₁x
          nlinarith
        have hstep2 : x ^ 2 ≤ (q ^ 2 + q + 1) * x := by
          rw [sq]; exact Nat.mul_le_mul_right x hx_le
        have hstep3 : q ^ 2 + q + 1 < 2 * q ^ 2 := by nlinarith
        have hstep4 : (q ^ 2 + q + 1) * x < 2 * q ^ 2 * x := by
          have := Nat.mul_lt_mul_of_pos_right hstep3 (by omega : 0 < x)
          linarith
        have hstep5 : 2 * q ^ 2 * x ≤ q ^ 2 * x * m := by
          calc 2 * q ^ 2 * x = (q ^ 2 * x) * 2 := by ring
            _ ≤ (q ^ 2 * x) * m := Nat.mul_le_mul_left _ h2m
        omega
      · have hx1 : x = 1 := by omega
        have hr0 : r₁ = 0 := by omega
        rw [hx1, hr0] at hm
        have hq4 : 4 ≤ q ^ 2 := by nlinarith
        nlinarith

/-! ### Block 2B — Deep `|S| = 2` Global World Records on `P₁ P₂ P₃` (`13/24`, `6/11`, `5/9`, `4/7`) -/

/-- Pure-`ℕ` power-of-two exponent lifting: from `a ^ r < 2 ^ K * n ^ s`, `1 ≤ n`, `1 ≤ E`,
`K * E ≤ L * r`, and `s * E ≤ F * r`, deduce `a ^ E < 2 ^ L * n ^ F` without giant `norm_num`. -/
private theorem pow_lift_pow2_dawn {a n r s K E F L : ℕ} (hn : 1 ≤ n) (hE : 1 ≤ E)
    (hbound : a ^ r < 2 ^ K * n ^ s) (hC : K * E ≤ L * r) (hexp : s * E ≤ F * r) :
    a ^ E < 2 ^ L * n ^ F := by
  have h1 : (a ^ r) ^ E < (2 ^ K * n ^ s) ^ E := Nat.pow_lt_pow_left hbound (by omega)
  have h2 : (2 ^ K * n ^ s) ^ E ≤ (2 ^ L * n ^ F) ^ r := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hC) (Nat.pow_le_pow_right hn hexp)
  have h3 : (a ^ E) ^ r < (2 ^ L * n ^ F) ^ r := by
    rw [← pow_mul, mul_comm E r, pow_mul]
    exact lt_of_lt_of_le h1 h2
  by_contra hle
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) r) h3

private theorem coprime_prod_prime_pow_dawn (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_dawn (T : Finset ℕ) (f : ℕ → ℕ)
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

/-- Upgraded Case 6c-ii (`P.α = 1, P.p = P₁, e₂ = 1, a₂ = 1, e₃ = 1, P.p ∣ P₃ ^ 2 + P₃ + 1`):
splits on `P₃ ^ 2 ∣ P₂ ^ 2 + P₂ + 1` (Branch A gives `1/2`; Branch B calls Block 3's
`P₃ ^ 3 < 28 * b ^ 4` to achieve `8/15 < 13/24`), proving `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`. -/
private theorem top_three_case6cii_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hω6 : 6 ≤ omega n) (hP₃_13 : 13 ≤ P₃)
    (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₃_pr : P₃.Prime) (hP₃_odd : Odd P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1) (he3_1 : P.m.factorization P₃ = 1)
    (hp_dvd_P₃ : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃)))
    (hP₂_dvd_ind : P₂ ∣ P.index) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  have hm_pos : 0 < P.m := m_pos_dawn P
  have hp_dvd_sum : P.p ∣ P₃ ^ 2 + P₃ + 1 := by
    rwa [he3_1, mul_one, sigma_prime_pow_two_eq_dawn hP₃_pr] at hp_dvd_P₃
  obtain ⟨hm_eq, hm'_pos, hcop3m', _, _, hpk, hk1, _, _, _, hσm'_eq, ht3, _, hσm'_lt, _, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₃_m he3_1 hp_dvd_sum
  set m' : ℕ := P.m / P₃
  set k : ℕ := (P₃ ^ 2 + P₃ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / P₃ ^ 2
  have hind_eq : P.index = k * (t * P₃ ^ 2) := by
    have hmul : P.p * P.index = P.p * (k * (t * P₃ ^ 2)) := by
      have hm2_eq : P.m ^ 2 = P₃ ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
      calc P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
        _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_dawn P).symm
        _ = σ 1 (P₃ ^ 2) * σ 1 (m' ^ 2) := by
            rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop3m'.pow 2 2)]
        _ = (P₃ ^ 2 + P₃ + 1) * (t * P₃ ^ 2) := by rw [sigma_prime_pow_two_eq_dawn hP₃_pr, hσm'_eq]
        _ = (P.p * k) * (t * P₃ ^ 2) := by rw [← hpk]
        _ = P.p * (k * (t * P₃ ^ 2)) := by ring
    exact Nat.mul_left_cancel P.hp_prime.pos hmul
  have hk_lt_P₂ : k < P₂ := by
    have h1 : P.p * k < P.p * P₂ := by
      calc P.p * k = P₃ ^ 2 + P₃ + 1 := hpk
        _ < P₂ ^ 2 := sq_add_self_add_one_lt_sq_dawn hP₃_odd hP₂_odd hP₃_lt_P₂
        _ = P₂ * P₂ := by ring
        _ < P.p * P₂ := Nat.mul_lt_mul_of_pos_right (by omega) hP₂_pr.pos
    exact Nat.lt_of_mul_lt_mul_left h1
  have hP₂_dvd_t : P₂ ∣ t := by
    have hP₂_ndvd_k : ¬ (P₂ ∣ k) := fun hdiv ↦ by have := Nat.le_of_dvd hk1 hdiv; omega
    have hP₂_dvd_tP3 : P₂ ∣ t * P₃ ^ 2 := by
      rw [hind_eq] at hP₂_dvd_ind
      exact (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_k).dvd_of_dvd_mul_left hP₂_dvd_ind
    exact (((Nat.coprime_primes hP₂_pr hP₃_pr).mpr hP₃_lt_P₂.ne').pow_right 2).dvd_of_dvd_mul_right
      hP₂_dvd_tP3
  obtain ⟨hP₂_m', hP₂_fact_m'⟩ :=
    mem_div_prime_of_ne_dawn hm'_pos hP₃_pr hm_eq hP₂_m hP₃_lt_P₂.ne'
  have hP₂_fact1 : m'.factorization P₂ = 1 := by omega
  have hσ2_dvd_tP3 : P₂ ^ 2 + P₂ + 1 ∣ t * P₃ ^ 2 := by
    rw [← hσm'_eq]; exact sigma_sq_dvd_sigma_sq_of_fact_one_dawn hm'_pos hP₂_m' hP₂_fact1
  by_cases hP₃2_dvd : P₃ ^ 2 ∣ P₂ ^ 2 + P₂ + 1
  · -- Branch 6c-ii-B (`P₃ ^ 2 ∣ P₂ ^ 2 + P₂ + 1`): apply Block 3's `P₃ ^ 3 < 28 * b ^ 4` ⇒ `8/15`!
    set b : ℕ := m' / P₂
    have hm'_eq : m' = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m')).symm
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm'_pos (Nat.dvd_of_mem_primeFactors hP₂_m')) hP₂_pr.pos
    have hcop_P₂b : Nat.Coprime P₂ b := by
      refine hP₂_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
      have h2 : P₂ ^ 2 ∣ m' := by rw [hm'_eq, sq]; exact mul_dvd_mul_left P₂ hdiv
      have := (hP₂_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mp h2; omega
    have hcop_P₃b : Nat.Coprime P₃ b := hcop3m'.coprime_dvd_right ⟨P₂, by rw [hm'_eq, mul_comm]⟩
    set A : ℕ := P.p * (P₂ ^ 2 * P₃ ^ 2)
    have hA_pos : 0 < A := Nat.mul_pos P.hp_prime.pos (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (pow_pos hP₃_pr.pos 2))
    have hn_Ab2 : n = A * b ^ 2 := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = A * b ^ 2
      dsimp only [A]; rw [hα1, pow_one, hm_eq, hm'_eq]; ring
    have hb_od : Odd b := odd_of_dvd_odd_dawn hodd
      (by rw [hn_Ab2]; exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) A)
    have hcop_Ab : Nat.Coprime A (b ^ 2) := by
      have hcop_pm : Nat.Coprime P.p P.m := P.hcop
      have hcop_pb : Nat.Coprime P.p b :=
        hcop_pm.coprime_dvd_right ⟨P₃ * P₂, by rw [hm_eq, hm'_eq]; ring⟩
      exact (hcop_pb.mul_left ((hcop_P₂b.pow_left 2).mul_left (hcop_P₃b.pow_left 2))).pow_right 2
    have hσ_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2 := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_Ab, ← hn_Ab2, hσ_n, hn_Ab2]; ring
    have hσm'_split : σ 1 (m' ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by
      have hm'2 : m' ^ 2 = P₂ ^ 2 * b ^ 2 := by rw [hm'_eq]; ring
      rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_P₂b.pow 2 2),
        sigma_prime_pow_two_eq_dawn hP₂_pr]
    have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
      have hmul : P₂ ^ 2 * σ 1 (b ^ 2) < P₂ ^ 2 * (2 * b ^ 2) := by
        have hpos : 0 < σ 1 (b ^ 2) := by obtain ⟨u, hu⟩ := odd_sigma_one_sq_of_odd_dawn hb_od; omega
        calc P₂ ^ 2 * σ 1 (b ^ 2) < (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) :=
              Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = σ 1 (m' ^ 2) := hσm'_split.symm
          _ < 2 * m' ^ 2 := hσm'_lt
          _ = P₂ ^ 2 * (2 * b ^ 2) := by rw [hm'_eq]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    set c₂ : ℕ := (P₂ ^ 2 + P₂ + 1) / P₃ ^ 2
    have hc₂_eq : P₂ ^ 2 + P₂ + 1 = c₂ * P₃ ^ 2 := (Nat.div_mul_cancel hP₃2_dvd).symm
    have ht_split : t = c₂ * σ 1 (b ^ 2) := by
      have hmul : P₃ ^ 2 * t = P₃ ^ 2 * (c₂ * σ 1 (b ^ 2)) := by
        calc P₃ ^ 2 * t = t * P₃ ^ 2 := by ring
          _ = σ 1 (m' ^ 2) := hσm'_eq.symm
          _ = (c₂ * P₃ ^ 2) * σ 1 (b ^ 2) := by rw [hσm'_split, hc₂_eq]
          _ = P₃ ^ 2 * (c₂ * σ 1 (b ^ 2)) := by ring
      exact Nat.mul_left_cancel (pow_pos hP₃_pr.pos 2) hmul
    have hP₂_dvd_σb : P₂ ∣ σ 1 (b ^ 2) := by
      have hcop_P₂c₂ : Nat.Coprime P₂ c₂ :=
        (prime_coprime_sq_add_self_add_one_dawn hP₂_pr).coprime_dvd_right ⟨P₃ ^ 2, hc₂_eq⟩
      exact hcop_P₂c₂.dvd_of_dvd_mul_left (ht_split ▸ hP₂_dvd_t)
    have hωb3 : 3 ≤ omega b := by
      have hωn := (omega_and_radical_eq_of_params n P).2.2.1
      have hmpf : P.m.primeFactors = insert P₃ (insert P₂ b.primeFactors) := by
        conv_lhs => rw [hm_eq, hm'_eq]
        rw [Nat.primeFactors_mul hP₃_pr.ne_zero (mul_ne_zero hP₂_pr.ne_zero hb_pos.ne'),
          Nat.primeFactors_mul hP₂_pr.ne_zero hb_pos.ne',
          hP₃_pr.primeFactors, hP₂_pr.primeFactors, Finset.singleton_union, Finset.singleton_union]
      have hP₂_notb : P₂ ∉ b.primeFactors := fun hm ↦
        (hP₂_pr.coprime_iff_not_dvd.mp hcop_P₂b) (Nat.dvd_of_mem_primeFactors hm)
      have hP₃_not2b : P₃ ∉ insert P₂ b.primeFactors := by
        simp only [Finset.mem_insert]; push Not
        exact ⟨hP₃_lt_P₂.ne, fun hm ↦ (hP₃_pr.coprime_iff_not_dvd.mp hcop_P₃b) (Nat.dvd_of_mem_primeFactors hm)⟩
      unfold omega at hω6 hωn ⊢
      rw [hmpf, Finset.card_insert_of_notMem hP₃_not2b, Finset.card_insert_of_notMem hP₂_notb] at hωn
      omega
    have hbern : (P₃ - 3) * σ 1 A < P₃ * A :=
      sigma_A_lt_bernoulli_three_dawn P.hp_prime hP₂_pr hP₃_pr hP₃_lt_P₂.ne' (by omega) (by omega)
        (by omega) (by omega) (by omega) le_rfl
    have hP₃3 : P₃ ^ 3 < 28 * b ^ 4 :=
      (third_prime_case2_engine_dawn hP₃_13 hP₃_odd hA_pos hb_pos hb_od hωb3 hcop_Ab
        hσ_eq hσb_lt hbern hP₂_pr (by omega) hP₂_dvd_σb).1
    have h2P₁ : 2 * P₁ < 3 * P₃ ^ 2 := by
      have hle : P₁ ≤ P₃ ^ 2 + P₃ + 1 := by
        rw [← hp1, ← hpk]; simpa only [mul_one] using Nat.mul_le_mul_left P.p hk1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_quad_lt_three_sq_dawn (by omega))
    have hA_p7 : 2 ^ 7 * P₁ ^ 7 < 3 ^ 7 * P₃ ^ 14 := by
      have h := Nat.pow_lt_pow_left h2P₁ (by decide : 7 ≠ 0)
      rw [mul_pow, mul_pow, ← pow_mul] at h; exact h
    have hB_p4 : P₃ ^ 12 < 28 ^ 4 * b ^ 16 := by
      have h := Nat.pow_lt_pow_left hP₃3 (by decide : 4 ≠ 0)
      have hlhs : (P₃ ^ 3) ^ 4 = P₃ ^ 12 := by ring
      have hrhs : (28 * b ^ 4) ^ 4 = 28 ^ 4 * b ^ 16 := by ring
      rwa [hlhs, hrhs] at h
    have hn8 : P₁ ^ 8 * P₂ ^ 16 * P₃ ^ 16 * b ^ 16 = n ^ 8 := by
      have hn1 : n = P₁ * P₂ ^ 2 * P₃ ^ 2 * b ^ 2 := by rw [hn_Ab2]; dsimp only [A]; rw [hp1]; ring
      rw [hn1]; ring
    have h15 : (P₁ * P₂ * P₃) ^ 15 < 2 ^ 24 * n ^ 8 := by
      have hP₁_pos : 0 < P₁ := by omega
      have hP₂_pos : 0 < P₂ := hP₂_pr.pos
      have hP₃_pos : 0 < P₃ := hP₃_pr.pos
      have hmul : (2 ^ 7 * b ^ 16 * P₃ ^ 14 * P₂) * (P₁ * P₂ * P₃) ^ 15 <
          (2 ^ 7 * b ^ 16 * P₃ ^ 14 * P₂) * (2 * 3 ^ 7 * 7 ^ 4 * n ^ 8) := by
        calc (2 ^ 7 * b ^ 16 * P₃ ^ 14 * P₂) * (P₁ * P₂ * P₃) ^ 15
              = ((2 ^ 7 * P₁ ^ 7) * P₃ ^ 12 * P₃) * (P₁ ^ 8 * P₂ ^ 16 * P₃ ^ 16 * b ^ 16) := by ring
          _ < ((3 ^ 7 * P₃ ^ 14) * (28 ^ 4 * b ^ 16) * P₂) * (P₁ ^ 8 * P₂ ^ 16 * P₃ ^ 16 * b ^ 16) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA_p7 hB_p4) hP₃_lt_P₂)
                (by positivity)
          _ = (2 ^ 7 * b ^ 16 * P₃ ^ 14 * P₂) * (2 * 3 ^ 7 * 7 ^ 4 * n ^ 8) := by rw [hn8]; ring
      have hstep : (P₁ * P₂ * P₃) ^ 15 < 2 * 3 ^ 7 * 7 ^ 4 * n ^ 8 := Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (by norm_num : 2 * 3 ^ 7 * 7 ^ 4 ≤ 2 ^ 24))
    exact pow_lift_pow2_dawn hperf.2 (by decide) h15 (by decide) (by decide)
  · -- Branch 6c-ii-A (`¬ (P₃ ^ 2 ∣ P₂ ^ 2 + P₂ + 1)`): `P₂ ^ 3 < t * P₃` ⇒ `(P₁ * P₂ * P₃) ^ 2 < 2 * n`!
    have hσ2_dvd_tP3 : P₂ ^ 2 + P₂ + 1 ∣ t * P₃ := by
      by_cases hP₃1 : P₃ ∣ P₂ ^ 2 + P₂ + 1
      · obtain ⟨u, hu⟩ := hP₃1
        have hP₃_ndvd_u : ¬ (P₃ ∣ u) := fun hd ↦ hP₃2_dvd (by rw [sq, hu]; exact mul_dvd_mul_left P₃ hd)
        have hu_dvd : u ∣ t * P₃ := (Nat.mul_dvd_mul_iff_left hP₃_pr.pos).mp
          (by rw [← hu]; convert hσ2_dvd_tP3 using 1; ring)
        have hu_t : u ∣ t := (hP₃_pr.coprime_iff_not_dvd.mpr hP₃_ndvd_u).symm.dvd_of_dvd_mul_right hu_dvd
        rw [hu, mul_comm P₃ u]; exact mul_dvd_mul_right hu_t P₃
      · have hd : P₂ ^ 2 + P₂ + 1 ∣ t :=
          ((hP₃_pr.coprime_iff_not_dvd.mpr hP₃1).symm.pow_right 2).dvd_of_dvd_mul_right hσ2_dvd_tP3
        exact dvd_mul_of_dvd_left hd P₃
    have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := prime_coprime_sq_add_self_add_one_dawn hP₂_pr
    have hprod_dvd : P₂ * (P₂ ^ 2 + P₂ + 1) ∣ t * P₃ :=
      hcop2.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hP₂_dvd_t P₃) hσ2_dvd_tP3
    have hP₂3_lt : P₂ ^ 3 < t * P₃ := by
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hP₃_pr.pos) hprod_dvd
      have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
        calc P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
          _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
      exact lt_of_lt_of_le hlt hle
    have h2n_gt : P₁ ^ 2 * P₃ ^ 2 * t < 2 * n := by
      rw [h2n, ← hpk, ← hp1]
      have h1 : P.p ≤ P.p * k := by simpa only [mul_one] using Nat.mul_le_mul_left P.p hk1
      calc P.p ^ 2 * P₃ ^ 2 * t = (P₃ ^ 2 * P.p * t) * P.p := by ring
        _ ≤ (P₃ ^ 2 * (P.p * k) * t) * P.p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
        _ < (P₃ ^ 2 * (P.p * k) * t) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₃_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega))
    have hsq : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
      have hmul : P₂ * (P₁ * P₂ * P₃) ^ 2 < P₂ * (2 * n) := by
        calc P₂ * (P₁ * P₂ * P₃) ^ 2 = (P₁ ^ 2 * P₃ ^ 2) * P₂ ^ 3 := by ring
          _ < (P₁ ^ 2 * P₃ ^ 2) * (t * P₃) :=
              Nat.mul_lt_mul_of_pos_left hP₂3_lt (Nat.mul_pos (pow_pos (by omega) 2) (pow_pos hP₃_pr.pos 2))
          _ = (P₁ ^ 2 * P₃ ^ 2 * t) * P₃ := by ring
          _ < (2 * n) * P₂ := Nat.mul_lt_mul_of_lt_of_lt h2n_gt hP₃_lt_P₂
          _ = P₂ * (2 * n) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq2 : (P₁ * P₂ * P₃) ^ 2 < 2 ^ 2 * n ^ 1 := by
      rw [pow_one]; calc (P₁ * P₂ * P₃) ^ 2 < 2 * n := hsq
        _ ≤ 2 ^ 2 * n := by omega
    exact pow_lift_pow2_dawn hperf.2 (by decide) hsq2 (by decide) (by decide)

/-- Helper for Case 7b-i-A: from `P₃ ^ 4 < t`, deduce `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`. -/
private theorem case7bi_of_P3_pow4_lt_t_dawn {n P₁ P₂ P₃ k t : ℕ}
    (hn1 : 1 ≤ n) (hP₁_pos : 0 < P₁) (hP₂_3 : 3 ≤ P₂) (hk1 : 1 ≤ k) (ht1 : 1 ≤ t)
    (hpk : P₁ * k = P₂ ^ 2 + P₂ + 1)
    (h2n : k * P₁ ^ 2 * P₂ ^ 2 * t < 2 * n)
    (hP₂2 : P₂ ^ 2 < 54 * t ^ 4)
    (hP₃4 : P₃ ^ 4 < t) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  have h2kP₁ : 2 * k * P₁ < 3 * P₂ ^ 2 := by
    rw [show 2 * k * P₁ = 2 * (P₁ * k) by ring, hpk]
    exact two_mul_quad_lt_three_sq_dawn hP₂_3
  have hA : k ^ 25 * P₁ ^ 50 * P₂ ^ 50 * t ^ 25 < 2 ^ 25 * n ^ 25 := by
    have h := Nat.pow_lt_pow_left h2n (by decide : 25 ≠ 0)
    have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 25 = k ^ 25 * P₁ ^ 50 * P₂ ^ 50 * t ^ 25 := by ring
    have hrhs : (2 * n) ^ 25 = 2 ^ 25 * n ^ 25 := by ring
    rwa [hlhs, hrhs] at h
  have hB : P₂ ^ 6 < 54 ^ 3 * t ^ 12 := by
    have h := Nat.pow_lt_pow_left hP₂2 (by decide : 3 ≠ 0)
    have hlhs : (P₂ ^ 2) ^ 3 = P₂ ^ 6 := by ring
    have hrhs : (54 * t ^ 4) ^ 3 = 54 ^ 3 * t ^ 12 := by ring
    rwa [hlhs, hrhs] at h
  have hC : P₃ ^ 52 < t ^ 13 := by
    have h := Nat.pow_lt_pow_left hP₃4 (by decide : 13 ≠ 0)
    have hlhs : (P₃ ^ 4) ^ 13 = P₃ ^ 52 := by ring
    rwa [hlhs] at h
  have hD : 4 * k ^ 2 * P₁ ^ 2 < 9 * P₂ ^ 4 := by
    have h := Nat.pow_lt_pow_left h2kP₁ (by decide : 2 ≠ 0)
    have hlhs : (2 * k * P₁) ^ 2 = 4 * k ^ 2 * P₁ ^ 2 := by ring
    have hrhs : (3 * P₂ ^ 2) ^ 2 = 9 * P₂ ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  have h52 : (P₁ * P₂ * P₃) ^ 52 < 2 ^ 44 * n ^ 25 := by
    have hmul : (4 * P₂ ^ 4 * t ^ 25) * (P₁ * P₂ * P₃) ^ 52 <
        (4 * P₂ ^ 4 * t ^ 25) * (2 ^ 23 * 54 ^ 3 * 9 * n ^ 25) := by
      have hk27 : 1 ≤ k ^ 27 := Nat.one_le_pow 27 k hk1
      calc (4 * P₂ ^ 4 * t ^ 25) * (P₁ * P₂ * P₃) ^ 52
            = 1 * (4 * P₁ ^ 52 * P₂ ^ 56 * P₃ ^ 52 * t ^ 25) := by ring
        _ ≤ k ^ 27 * (4 * P₁ ^ 52 * P₂ ^ 56 * P₃ ^ 52 * t ^ 25) := Nat.mul_le_mul_right _ hk27
        _ = (k ^ 25 * P₁ ^ 50 * P₂ ^ 50 * t ^ 25) * P₂ ^ 6 * P₃ ^ 52 * (4 * k ^ 2 * P₁ ^ 2) := by ring
        _ < (2 ^ 25 * n ^ 25) * (54 ^ 3 * t ^ 12) * t ^ 13 * (9 * P₂ ^ 4) :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC) hD
        _ = (4 * P₂ ^ 4 * t ^ 25) * (2 ^ 23 * 54 ^ 3 * 9 * n ^ 25) := by ring
    have hstep : (P₁ * P₂ * P₃) ^ 52 < 2 ^ 23 * 54 ^ 3 * 9 * n ^ 25 := Nat.lt_of_mul_lt_mul_left hmul
    have hconst : 2 ^ 23 * 54 ^ 3 * 9 ≤ 2 ^ 44 := by norm_num
    have _ := hP₁_pos; have _ := ht1
    exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
  exact pow_lift_pow2_dawn hn1 (by decide) h52 (by decide) (by decide)

/-- Upgraded Case 7b-i (`P.α = 1, P.p = P₁, e₂ = 1, P.p ∣ P₂^2+P₂+1, 2 ≤ e₃`):
proves `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13` via `P₂ ∣ t` (`15/28`), `P₂ ∤ σ` (`25/52`),
`P₂ ‖ σ` (`27/52`), and `P₂^2 ∣ σ` parity elimination (`7/13`). -/
private theorem top_three_case7bi_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₂_3 : 3 ≤ P₂)
    (hP₃_pr : P₃.Prime) (hP₃_odd : Odd P₃) (hP₃_3 : 3 ≤ P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1) (hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1)
    (he3_2 : 2 ≤ (P.m / P₂).factorization P₃) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  obtain ⟨hm_eq, hm'_pos, _, _, _, hpk, hk1, hk_od, _, _, hσm'_eq, ht3, ht_od, hσm'_lt, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum
  set m' : ℕ := P.m / P₂
  set k : ℕ := (P₂ ^ 2 + P₂ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / P₂ ^ 2
  have hP₂_lt_p : P₂ < P.p := by omega
  have hP₂2 : P₂ ^ 2 < 54 * t ^ 4 :=
    parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum hP₂_lt_p
  have hpk1 : P₁ * k = P₂ ^ 2 + P₂ + 1 := by rwa [← hp1]
  have h2n_gt : k * P₁ ^ 2 * P₂ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpk, ← hp1]
    calc k * P.p ^ 2 * P₂ ^ 2 * t = (P₂ ^ 2 * (P.p * k) * t) * P.p := by ring
      _ < (P₂ ^ 2 * (P.p * k) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega))
  obtain ⟨hP₃_m', _⟩ := mem_div_prime_of_ne_dawn hm'_pos hP₂_pr hm_eq hP₃_m hP₃_lt_P₂.ne
  by_cases hP₂_dvd_t : P₂ ∣ t
  · -- Subcase `P₂ ∣ t`: `P₁^2 P₂^3 < 2 n`, `P₁ P₂^2 P₃^4 ≤ n`, `2 P₁ < 3 P₂^2` ⇒ `(P₁ P₂ P₃)^28 < 1944 n^15`
    have hP₂_le_t : P₂ ≤ t := Nat.le_of_dvd (by omega) hP₂_dvd_t
    have h23 : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
      calc P₁ ^ 2 * P₂ ^ 3 = 1 * P₁ ^ 2 * P₂ ^ 2 * P₂ := by ring
        _ ≤ k * P₁ ^ 2 * P₂ ^ 2 * t :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1)) hP₂_le_t
        _ < 2 * n := h2n_gt
    have hn_ge : P₁ * P₂ ^ 2 * P₃ ^ 4 ≤ n := by
      have hP₃4 : P₃ ^ 4 ∣ m' ^ 2 := by
        have h := pow_dvd_pow_of_dvd ((hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mpr he3_2) 2
        rwa [← pow_mul] at h
      exact Nat.le_of_dvd hperf.2 (by
        conv_rhs => rw [P.hn_eq]
        change P₁ * P₂ ^ 2 * P₃ ^ 4 ∣ P.p ^ P.α * P.m ^ 2
        rw [hα1, pow_one, hp1, hm_eq, mul_pow, mul_assoc]
        exact mul_dvd_mul_left P₁ (mul_dvd_mul_left (P₂ ^ 2) hP₃4))
    have h2P₁ : 2 * P₁ < 3 * P₂ ^ 2 := by
      have hle : P₁ ≤ P₂ ^ 2 + P₂ + 1 := by
        rw [← hpk1]; simpa only [mul_one] using Nat.mul_le_mul_left P₁ hk1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_quad_lt_three_sq_dawn hP₂_3)
    have hA : P₁ ^ 16 * P₂ ^ 24 < 2 ^ 8 * n ^ 8 := by
      have h := Nat.pow_lt_pow_left h23 (by decide : 8 ≠ 0)
      have hlhs : (P₁ ^ 2 * P₂ ^ 3) ^ 8 = P₁ ^ 16 * P₂ ^ 24 := by ring
      have hrhs : (2 * n) ^ 8 = 2 ^ 8 * n ^ 8 := by ring
      rwa [hlhs, hrhs] at h
    have hB : P₁ ^ 7 * P₂ ^ 14 * P₃ ^ 28 ≤ n ^ 7 := by
      have h := Nat.pow_le_pow_left hn_ge 7
      have hlhs : (P₁ * P₂ ^ 2 * P₃ ^ 4) ^ 7 = P₁ ^ 7 * P₂ ^ 14 * P₃ ^ 28 := by ring
      rwa [hlhs] at h
    have hC : 2 ^ 5 * P₁ ^ 5 < 3 ^ 5 * P₂ ^ 10 := by
      have h := Nat.pow_lt_pow_left h2P₁ (by decide : 5 ≠ 0)
      have hlhs : (2 * P₁) ^ 5 = 2 ^ 5 * P₁ ^ 5 := by ring
      have hrhs : (3 * P₂ ^ 2) ^ 5 = 3 ^ 5 * P₂ ^ 10 := by ring
      rwa [hlhs, hrhs] at h
    have h28 : (P₁ * P₂ * P₃) ^ 28 < 2 ^ 11 * n ^ 15 := by
      have hP₁_pos : 0 < P₁ := by omega
      have hP₂_pos : 0 < P₂ := hP₂_pr.pos
      have hP₃_pos : 0 < P₃ := hP₃_pr.pos
      have hmul : (2 ^ 5 * P₂ ^ 10) * (P₁ * P₂ * P₃) ^ 28 <
          (2 ^ 5 * P₂ ^ 10) * (8 * 243 * n ^ 15) := by
        calc (2 ^ 5 * P₂ ^ 10) * (P₁ * P₂ * P₃) ^ 28
              = ((P₁ ^ 16 * P₂ ^ 24) * (2 ^ 5 * P₁ ^ 5)) * (P₁ ^ 7 * P₂ ^ 14 * P₃ ^ 28) := by ring
          _ < ((2 ^ 8 * n ^ 8) * (3 ^ 5 * P₂ ^ 10)) * (P₁ ^ 7 * P₂ ^ 14 * P₃ ^ 28) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hA hC)
                (by positivity)
          _ ≤ ((2 ^ 8 * n ^ 8) * (3 ^ 5 * P₂ ^ 10)) * n ^ 7 := Nat.mul_le_mul_left _ hB
          _ = (2 ^ 5 * P₂ ^ 10) * (8 * 243 * n ^ 15) := by ring
      have hstep : (P₁ * P₂ * P₃) ^ 28 < 8 * 243 * n ^ 15 := Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (by decide : 8 * 243 ≤ 2 ^ 11))
    exact pow_lift_pow2_dawn hperf.2 (by decide) h28 (by decide) (by decide)
  · -- Now `¬ (P₂ ∣ t)`: factor `m' = B * P₃ ^ e₃`
    set e₃ : ℕ := m'.factorization P₃
    set B : ℕ := m' / P₃ ^ e₃
    have hP₃e_dvd : P₃ ^ e₃ ∣ m' := Nat.ordProj_dvd m' P₃
    have hm'_B : m' = B * P₃ ^ e₃ := (Nat.div_mul_cancel hP₃e_dvd).symm
    have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd hm'_pos hP₃e_dvd) (pow_pos hP₃_pr.pos e₃)
    have hcop_BP₃ : Nat.Coprime B P₃ := by
      rw [Nat.coprime_comm]
      refine hP₃_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h1 : P₃ ^ (e₃ + 1) ∣ m' := by
        rw [hm'_B, pow_succ]; obtain ⟨u, hu⟩ := hd; exact ⟨u, by rw [hu]; ring⟩
      have := (hP₃_pr.pow_dvd_iff_le_factorization hm'_pos.ne').mp h1; omega
    set R : ℕ := P₃ ^ (2 * e₃)
    set sig : ℕ := σ 1 R
    set t_B : ℕ := σ 1 (B ^ 2)
    have hm'2_eq : m' ^ 2 = B ^ 2 * R := by
      dsimp only [R]; rw [hm'_B, mul_pow, ← pow_mul, mul_comm e₃ 2]
    have hσm'_split : σ 1 (m' ^ 2) = t_B * sig := by
      rw [hm'2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_BP₃.pow_left 2).pow_right (2 * e₃))]
    have hsig_dvd : sig ∣ t * P₂ ^ 2 := ⟨t_B, by rw [← hσm'_eq, hσm'_split, mul_comm]⟩
    have hP₃4_lt_sig : P₃ ^ 4 < sig :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hP₃_pr.pos (by omega : 4 ≤ 2 * e₃))
        (prime_pow_lt_sigma_dawn hP₃_pr (by omega))
    have hP₂2_lt_kP₁ : P₂ ^ 2 < k * P₁ := by rw [mul_comm, hpk1]; omega
    by_cases hP₂1 : P₂ ∣ sig
    · by_cases hP₂2_dvd : P₂ ^ 2 ∣ sig
      · -- Subcase 7b-i-C (`P₂ ^ 2 ∣ sig` and `¬ (P₂ ∣ t)`): exact Case 2 parity elimination!
        set t_C : ℕ := sig / P₂ ^ 2
        have hsig_eq : sig = t_C * P₂ ^ 2 := (Nat.div_mul_cancel hP₂2_dvd).symm
        have ht_eq : t = t_B * t_C := by
          have hmul : P₂ ^ 2 * t = P₂ ^ 2 * (t_B * t_C) := by
            calc P₂ ^ 2 * t = t * P₂ ^ 2 := by ring
              _ = σ 1 (m' ^ 2) := hσm'_eq.symm
              _ = t_B * (t_C * P₂ ^ 2) := by rw [hσm'_split, hsig_eq]
              _ = P₂ ^ 2 * (t_B * t_C) := by ring
          exact Nat.mul_left_cancel (pow_pos hP₂_pr.pos 2) hmul
        have htC1 : 1 ≤ t_C := by
          rcases Nat.eq_zero_or_pos t_C with h0 | hp
          · rw [h0, mul_zero] at ht_eq; omega
          · exact hp
        have htB_le_t : t_B ≤ t := by
          rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
        have htB_od : Odd t_B := odd_of_dvd_odd_dawn ht_od ⟨t_C, ht_eq⟩
        have hk_le : k ≤ P₂ - 2 := by
          have hp_od : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
          have hqp2 : P₂ + 2 ≤ P.p := odd_prime_ge_of_gt_dawn hP₂_odd hp_od hP₂_lt_p
          have hk_lt : k < P₂ := by
            by_contra hge
            have hprod : (P₂ + 2) * P₂ ≤ P.p * k := Nat.mul_le_mul hqp2 (by omega)
            have h1 : (P₂ + 2) * P₂ = P₂ ^ 2 + 2 * P₂ := by ring
            omega
          have := Nat.odd_iff.mp hk_od; have := Nat.odd_iff.mp hP₂_odd; omega
        have h2m'2_upper : 2 * B ^ 2 * R < t_B * sig + 2 * t * P₂ := by
          have h1 : 2 * m' ^ 2 = t * (P₂ ^ 2 + P₂ + 1 + k) := by
            calc 2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
              _ = t * (P.p * k + k) := by ring
              _ = t * (P₂ ^ 2 + P₂ + 1 + k) := by rw [hpk]
          have h2 : P₂ ^ 2 + P₂ + 1 + k < P₂ ^ 2 + 2 * P₂ := by omega
          calc 2 * B ^ 2 * R = 2 * m' ^ 2 := by rw [hm'2_eq]; ring
            _ = t * (P₂ ^ 2 + P₂ + 1 + k) := h1
            _ < t * (P₂ ^ 2 + 2 * P₂) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
            _ = t * P₂ ^ 2 + 2 * t * P₂ := by ring
            _ = t_B * sig + 2 * t * P₂ := by rw [← hσm'_eq, hσm'_split]
        set Δ : ℕ := 2 * B ^ 2 * R - t_B * sig
        have hmaster_gt : t_B * sig < 2 * B ^ 2 * R := by
          rw [← hσm'_split]
          calc σ 1 (m' ^ 2) < 2 * m' ^ 2 := hσm'_lt
            _ = 2 * B ^ 2 * R := by rw [hm'2_eq]; ring
        have hΔ_eq : 2 * B ^ 2 * R = t_B * sig + Δ := by dsimp only [Δ]; omega
        have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
        have hΔ_lt : Δ < 2 * t * P₂ := by dsimp only [Δ]; omega
        have hgeom : 1 + (P₃ - 1) * sig = P₃ * R := by
          have h := sigma_one_prime_pow_geom_eq hP₃_pr (2 * e₃); rwa [pow_succ'] at h
        have hid : 2 * B ^ 2 * (P₃ - 1) * R + t_B = t_B * P₃ * R + (P₃ - 1) * Δ := by
          calc 2 * B ^ 2 * (P₃ - 1) * R + t_B = (P₃ - 1) * (2 * B ^ 2 * R) + t_B := by ring
            _ = (P₃ - 1) * (t_B * sig + Δ) + t_B := by rw [hΔ_eq]
            _ = t_B * (1 + (P₃ - 1) * sig) + (P₃ - 1) * Δ := by ring
            _ = t_B * (P₃ * R) + (P₃ - 1) * Δ := by rw [hgeom]
            _ = t_B * P₃ * R + (P₃ - 1) * Δ := by ring
        have hne : 2 * B ^ 2 * (P₃ - 1) ≠ t_B * P₃ := by
          intro heq
          exact (Nat.not_even_iff_odd.mpr (htB_od.mul hP₃_odd)) (heq ▸ ⟨B ^ 2 * (P₃ - 1), by ring⟩)
        rcases lt_or_gt_of_ne hne with h2A | h2B
        · -- Branch 2A: `P₃ ^ 4 ≤ R < t_B ≤ t`
          have hR_lt : R < t_B := by
            have h1 : (2 * B ^ 2 * (P₃ - 1) + 1) * R ≤ t_B * P₃ * R := Nat.mul_le_mul_right R (by omega)
            have h2 : (2 * B ^ 2 * (P₃ - 1) + 1) * R = 2 * B ^ 2 * (P₃ - 1) * R + R := by ring
            have h3 : 0 < (P₃ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
            omega
          have hP₃4 : P₃ ^ 4 < t :=
            lt_of_le_of_lt (Nat.pow_le_pow_right hP₃_pr.pos (by omega : 4 ≤ 2 * e₃)) (lt_of_lt_of_le hR_lt htB_le_t)
          exact case7bi_of_P3_pow4_lt_t_dawn hperf.2 (by omega) hP₂_3 hk1 (by omega) hpk1 h2n_gt hP₂2 hP₃4
        · -- Branch 2B: `P₃ ^ 3 < 2 * t * P₂` ⇒ `(P₁ * P₂ * P₃) ^ 39 < 2 ^ 46 * n ^ 21` (`7/13`)
          have htB1 : 1 ≤ t_B := by obtain ⟨u, hu⟩ := htB_od; omega
          have hR_lt : R < 2 * P₃ * t * P₂ := by
            have h1 : (t_B * P₃ + 1) * R ≤ 2 * B ^ 2 * (P₃ - 1) * R := Nat.mul_le_mul_right R (by omega)
            have h2 : (t_B * P₃ + 1) * R = t_B * P₃ * R + R := by ring
            have hR1 : R < (P₃ - 1) * Δ := by omega
            calc R < (P₃ - 1) * Δ := hR1
              _ < (P₃ - 1) * (2 * t * P₂) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by omega)
              _ < P₃ * (2 * t * P₂) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
              _ = 2 * P₃ * t * P₂ := by ring
          have hP₃3_lt : P₃ ^ 3 < 2 * t * P₂ := by
            have hmul : P₃ * P₃ ^ 3 < P₃ * (2 * t * P₂) := by
              calc P₃ * P₃ ^ 3 = P₃ ^ 4 := by ring
                _ ≤ R := Nat.pow_le_pow_right hP₃_pr.pos (by omega)
                _ < 2 * P₃ * t * P₂ := hR_lt
                _ = P₃ * (2 * t * P₂) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hA : k ^ 21 * P₁ ^ 42 * P₂ ^ 42 * t ^ 21 < 2 ^ 21 * n ^ 21 := by
            have h := Nat.pow_lt_pow_left h2n_gt (by decide : 21 ≠ 0)
            have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 21 = k ^ 21 * P₁ ^ 42 * P₂ ^ 42 * t ^ 21 := by ring
            have hrhs : (2 * n) ^ 21 = 2 ^ 21 * n ^ 21 := by ring
            rwa [hlhs, hrhs] at h
          have hB : P₂ ^ 4 < 54 ^ 2 * t ^ 8 := by
            have h := Nat.pow_lt_pow_left hP₂2 (by decide : 2 ≠ 0)
            have hlhs : (P₂ ^ 2) ^ 2 = P₂ ^ 4 := by ring
            have hrhs : (54 * t ^ 4) ^ 2 = 54 ^ 2 * t ^ 8 := by ring
            rwa [hlhs, hrhs] at h
          have hC : P₃ ^ 39 < 2 ^ 13 * t ^ 13 * P₂ ^ 13 := by
            have h := Nat.pow_lt_pow_left hP₃3_lt (by decide : 13 ≠ 0)
            have hlhs : (P₃ ^ 3) ^ 13 = P₃ ^ 39 := by ring
            have hrhs : (2 * t * P₂) ^ 13 = 2 ^ 13 * t ^ 13 * P₂ ^ 13 := by ring
            rwa [hlhs, hrhs] at h
          have hD : P₂ ^ 6 < k ^ 3 * P₁ ^ 3 := by
            have h := Nat.pow_lt_pow_left hP₂2_lt_kP₁ (by decide : 3 ≠ 0)
            have hlhs : (P₂ ^ 2) ^ 3 = P₂ ^ 6 := by ring
            have hrhs : (k * P₁) ^ 3 = k ^ 3 * P₁ ^ 3 := by ring
            rwa [hlhs, hrhs] at h
          have h39 : (P₁ * P₂ * P₃) ^ 39 < 2 ^ 46 * n ^ 21 := by
            have hmul : (k ^ 3 * P₁ ^ 3 * P₂ ^ 13 * t ^ 21) * (P₁ * P₂ * P₃) ^ 39 <
                (k ^ 3 * P₁ ^ 3 * P₂ ^ 13 * t ^ 21) * (2 ^ 34 * 54 ^ 2 * n ^ 21) := by
              have hk18 : 1 ≤ k ^ 18 := Nat.one_le_pow 18 k hk1
              calc (k ^ 3 * P₁ ^ 3 * P₂ ^ 13 * t ^ 21) * (P₁ * P₂ * P₃) ^ 39
                    = 1 * (k ^ 3 * P₁ ^ 42 * P₂ ^ 52 * P₃ ^ 39 * t ^ 21) := by ring
                _ ≤ k ^ 18 * (k ^ 3 * P₁ ^ 42 * P₂ ^ 52 * P₃ ^ 39 * t ^ 21) := Nat.mul_le_mul_right _ hk18
                _ = (k ^ 21 * P₁ ^ 42 * P₂ ^ 42 * t ^ 21) * P₂ ^ 4 * P₃ ^ 39 * P₂ ^ 6 := by ring
                _ < (2 ^ 21 * n ^ 21) * (54 ^ 2 * t ^ 8) * (2 ^ 13 * t ^ 13 * P₂ ^ 13) * (k ^ 3 * P₁ ^ 3) :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC) hD
                _ = (k ^ 3 * P₁ ^ 3 * P₂ ^ 13 * t ^ 21) * (2 ^ 34 * 54 ^ 2 * n ^ 21) := by ring
            have hstep : (P₁ * P₂ * P₃) ^ 39 < 2 ^ 34 * 54 ^ 2 * n ^ 21 := Nat.lt_of_mul_lt_mul_left hmul
            have hconst : 2 ^ 34 * 54 ^ 2 ≤ 2 ^ 46 := by norm_num
            exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
          exact pow_lift_pow2_dawn hperf.2 (by decide) h39 (by decide) (by decide)
      · -- Subcase 7b-i-B (`P₂ ‖ sig`): `P₃ ^ 4 < t * P₂` ⇒ `(P₁ * P₂ * P₃) ^ 104 < 2 ^ 95 * n ^ 54` (`27/52`)
        obtain ⟨u, hu⟩ := hP₂1
        have hP₂_ndvd_u : ¬ (P₂ ∣ u) := fun hd ↦ hP₂2_dvd (by rw [sq, hu]; exact mul_dvd_mul_left P₂ hd)
        have hu_t : u ∣ t :=
          (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_u).symm.dvd_of_dvd_mul_right
            ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp (by rw [← hu]; convert hsig_dvd using 1; ring))
        have hP₃4_lt : P₃ ^ 4 < t * P₂ := by
          have hle : sig ≤ t * P₂ := by
            rw [hu, mul_comm P₂ u]; exact Nat.mul_le_mul_right P₂ (Nat.le_of_dvd (by omega) hu_t)
          exact lt_of_lt_of_le hP₃4_lt_sig hle
        have hA : k ^ 54 * P₁ ^ 108 * P₂ ^ 108 * t ^ 54 < 2 ^ 54 * n ^ 54 := by
          have h := Nat.pow_lt_pow_left h2n_gt (by decide : 54 ≠ 0)
          have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 54 = k ^ 54 * P₁ ^ 108 * P₂ ^ 108 * t ^ 54 := by ring
          have hrhs : (2 * n) ^ 54 = 2 ^ 54 * n ^ 54 := by ring
          rwa [hlhs, hrhs] at h
        have hB : P₂ ^ 14 < 54 ^ 7 * t ^ 28 := by
          have h := Nat.pow_lt_pow_left hP₂2 (by decide : 7 ≠ 0)
          have hlhs : (P₂ ^ 2) ^ 7 = P₂ ^ 14 := by ring
          have hrhs : (54 * t ^ 4) ^ 7 = 54 ^ 7 * t ^ 28 := by ring
          rwa [hlhs, hrhs] at h
        have hC : P₃ ^ 104 < t ^ 26 * P₂ ^ 26 := by
          have h := Nat.pow_lt_pow_left hP₃4_lt (by decide : 26 ≠ 0)
          have hlhs : (P₃ ^ 4) ^ 26 = P₃ ^ 104 := by ring
          have hrhs : (t * P₂) ^ 26 = t ^ 26 * P₂ ^ 26 := by ring
          rwa [hlhs, hrhs] at h
        have hD : P₂ ^ 8 < k ^ 4 * P₁ ^ 4 := by
          have h := Nat.pow_lt_pow_left hP₂2_lt_kP₁ (by decide : 4 ≠ 0)
          have hlhs : (P₂ ^ 2) ^ 4 = P₂ ^ 8 := by ring
          have hrhs : (k * P₁) ^ 4 = k ^ 4 * P₁ ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        have h104 : (P₁ * P₂ * P₃) ^ 104 < 2 ^ 95 * n ^ 54 := by
          have hmul : (k ^ 4 * P₁ ^ 4 * P₂ ^ 26 * t ^ 54) * (P₁ * P₂ * P₃) ^ 104 <
              (k ^ 4 * P₁ ^ 4 * P₂ ^ 26 * t ^ 54) * (2 ^ 54 * 54 ^ 7 * n ^ 54) := by
            have hk50 : 1 ≤ k ^ 50 := Nat.one_le_pow 50 k hk1
            calc (k ^ 4 * P₁ ^ 4 * P₂ ^ 26 * t ^ 54) * (P₁ * P₂ * P₃) ^ 104
                  = 1 * (k ^ 4 * P₁ ^ 108 * P₂ ^ 130 * P₃ ^ 104 * t ^ 54) := by ring
              _ ≤ k ^ 50 * (k ^ 4 * P₁ ^ 108 * P₂ ^ 130 * P₃ ^ 104 * t ^ 54) := Nat.mul_le_mul_right _ hk50
              _ = (k ^ 54 * P₁ ^ 108 * P₂ ^ 108 * t ^ 54) * P₂ ^ 14 * P₃ ^ 104 * P₂ ^ 8 := by ring
              _ < (2 ^ 54 * n ^ 54) * (54 ^ 7 * t ^ 28) * (t ^ 26 * P₂ ^ 26) * (k ^ 4 * P₁ ^ 4) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC) hD
              _ = (k ^ 4 * P₁ ^ 4 * P₂ ^ 26 * t ^ 54) * (2 ^ 54 * 54 ^ 7 * n ^ 54) := by ring
          have hstep : (P₁ * P₂ * P₃) ^ 104 < 2 ^ 54 * 54 ^ 7 * n ^ 54 := Nat.lt_of_mul_lt_mul_left hmul
          have h54_7 : 54 ^ 7 ≤ 2 ^ 41 := by norm_num
          have hconst : 2 ^ 54 * 54 ^ 7 ≤ 2 ^ 95 := by
            calc 2 ^ 54 * 54 ^ 7 ≤ 2 ^ 54 * 2 ^ 41 := Nat.mul_le_mul_left _ h54_7
              _ = 2 ^ 95 := by rw [← pow_add]
          exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
        exact pow_lift_pow2_dawn hperf.2 (by decide) h104 (by decide) (by decide)
    · -- Subcase 7b-i-A (`¬ (P₂ ∣ sig)`): `P₃ ^ 4 < t`
      have hsig_t : sig ∣ t :=
        ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂1).symm.pow_right 2).dvd_of_dvd_mul_right hsig_dvd
      have hP₃4 : P₃ ^ 4 < t := lt_of_lt_of_le hP₃4_lt_sig (Nat.le_of_dvd (by omega) hsig_t)
      exact case7bi_of_P3_pow4_lt_t_dawn hperf.2 (by omega) hP₂_3 hk1 (by omega) hpk1 h2n_gt hP₂2 hP₃4

/-- Mod-`r^2` quadratic elimination helper for Block 2B Case 4.1 (`P₃ ^ 2 ∣ h`, `13 ≤ P₃`):
proves `P₃ < 5 * t₂` (eliminating `t₂ = 1` via `P₃ ≤ 9` contradicting `13 ≤ P₃`). -/
private theorem mod_r_sq_dvd_h_lt_5_t2_dawn {p q r k t₂ w : ℕ}
    (hr13 : 13 ≤ r) (ht2_1 : 1 ≤ t₂) (ht2_od : Odd t₂) (hw1 : 1 ≤ w)
    (hp_eq : p + 1 = 2 * w * r ^ 2)
    (hpk : p * k = q ^ 2 + q + 1)
    (hσr : r ^ 2 + r + 1 = t₂ * q) :
    r < 5 * t₂ := by
  have hkt_eq : (2 * w * r ^ 2 - 1) * (k * t₂ ^ 2) =
      (r ^ 2 + r + 1) ^ 2 + t₂ * (r ^ 2 + r + 1) + t₂ ^ 2 := by
    have hp_sub : p = 2 * w * r ^ 2 - 1 := by omega
    rw [← hp_sub]
    calc p * (k * t₂ ^ 2) = (p * k) * t₂ ^ 2 := by ring
      _ = (q ^ 2 + q + 1) * t₂ ^ 2 := by rw [hpk]
      _ = (t₂ * q) ^ 2 + t₂ * (t₂ * q) + t₂ ^ 2 := by ring
      _ = (r ^ 2 + r + 1) ^ 2 + t₂ * (r ^ 2 + r + 1) + t₂ ^ 2 := by rw [← hσr]
  have h2wr2_ge1 : 1 ≤ 2 * w * r ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) hw1) (pow_pos (by omega) 2)
  have hr2_dvd : r ^ 2 ∣ k * t₂ ^ 2 + (t₂ + 2) * r + (t₂ ^ 2 + t₂ + 1) := by
    have hid : 2 * w * (k * t₂ ^ 2) * r ^ 2 =
        r ^ 2 * (r ^ 2 + 2 * r + t₂ + 3) + (k * t₂ ^ 2 + (t₂ + 2) * r + (t₂ ^ 2 + t₂ + 1)) := by
      zify [h2wr2_ge1] at hkt_eq ⊢; linarith
    exact (Nat.dvd_add_right (dvd_mul_right (r ^ 2) _)).mp
      ⟨2 * w * (k * t₂ ^ 2), by rw [← hid]; ring⟩
  obtain ⟨A, hA_eq⟩ := hr2_dvd
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hp
    · rw [mul_zero] at hA_eq; omega
    · exact hp
  have hquot : ((2 * (w : ℤ) * (A : ℤ) - 1) * (r : ℤ) ^ 2 - (A : ℤ)) =
      (2 * (w : ℤ) * ((t₂ : ℤ) + 2) + 2) * (r : ℤ) +
        2 * (w : ℤ) * ((t₂ : ℤ) ^ 2 + (t₂ : ℤ) + 1) + (t₂ : ℤ) + 3 := by
    have hktZ : (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) * ((k : ℤ) * (t₂ : ℤ) ^ 2) =
        ((r : ℤ) ^ 2 + (r : ℤ) + 1) ^ 2 + (t₂ : ℤ) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) + (t₂ : ℤ) ^ 2 := by
      zify [h2wr2_ge1] at hkt_eq; exact hkt_eq
    have hAZ : (k : ℤ) * (t₂ : ℤ) ^ 2 =
        (r : ℤ) ^ 2 * (A : ℤ) - ((t₂ : ℤ) + 2) * (r : ℤ) - ((t₂ : ℤ) ^ 2 + (t₂ : ℤ) + 1) := by
      have h := congrArg (Nat.cast (R := ℤ)) hA_eq
      push_cast at h; linarith
    have hmul : (r : ℤ) ^ 2 * (((2 * (w : ℤ) * (A : ℤ) - 1) * (r : ℤ) ^ 2 - (A : ℤ)) -
        ((2 * (w : ℤ) * ((t₂ : ℤ) + 2) + 2) * (r : ℤ) +
          2 * (w : ℤ) * ((t₂ : ℤ) ^ 2 + (t₂ : ℤ) + 1) + (t₂ : ℤ) + 3)) = 0 := by
      linear_combination hktZ - (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) * hAZ
    have h0 := (mul_eq_zero.mp hmul).resolve_left (by positivity : ((r : ℤ) ^ 2) ≠ 0)
    linarith
  have hmain_Z : (w : ℤ) * (2 * (r : ℤ) ^ 2 - 2 * ((t₂ : ℤ) + 2) * (r : ℤ) -
      2 * ((t₂ : ℤ) ^ 2 + (t₂ : ℤ) + 1)) ≤ (r : ℤ) ^ 2 + 2 * (r : ℤ) + (t₂ : ℤ) + 4 := by
    have hnonneg : (0 : ℤ) ≤ ((A : ℤ) - 1) * (2 * (w : ℤ) * (r : ℤ) ^ 2 - 1) :=
      mul_nonneg (by omega) (by nlinarith)
    linarith
  have hquad_Z : (r : ℤ) ^ 2 ≤ (2 * (t₂ : ℤ) + 6) * (r : ℤ) + 2 * (t₂ : ℤ) ^ 2 + 3 * (t₂ : ℤ) + 6 := by
    by_contra hgt; push Not at hgt
    have hw_ge : (1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw1
    have hpos2 : (0 : ℤ) < 2 * (r : ℤ) ^ 2 - 2 * ((t₂ : ℤ) + 2) * (r : ℤ) -
        2 * ((t₂ : ℤ) ^ 2 + (t₂ : ℤ) + 1) := by
      have : (0 : ℤ) ≤ (r : ℤ) ^ 2 + 2 * (r : ℤ) + (t₂ : ℤ) + 4 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right hw_ge hpos2.le
    linarith
  by_cases ht2_eq1 : t₂ = 1
  · subst ht2_eq1
    have hr13Z : (13 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr13
    push_cast at hquad_Z
    nlinarith
  · have ht2_3 : 3 ≤ t₂ := by have := Nat.odd_iff.mp ht2_od; omega
    by_contra hge
    have h5 : 5 * (t₂ : ℤ) ≤ (r : ℤ) := by omega
    have h3 : (3 : ℤ) ≤ (t₂ : ℤ) := by exact_mod_cast ht2_3
    nlinarith

/-- Case 3 of `7b-ii` (`|S| = 2`, `a₁ = 1`, `r₁ < P₃`): splits `r₁ ≤ 5 * t_B` (`7/13`) vs `5 * t_B < r₁` (`1/2`),
proving `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`. -/
private theorem case7bii_a1_eq1_pow24_dawn {n P₁ P₂ P₃ r₁ B k t t_B t₁ t₂ : ℕ}
    (hn1 : 1 ≤ n) (hP₁_pos : 0 < P₁) (hP₂_pr : P₂.Prime)
    (hr1_3 : 3 ≤ r₁) (hr1_od : Odd r₁) (hP₃_od : Odd P₃) (hr1_lt_P₃ : r₁ < P₃)
    (hk1 : 1 ≤ k) (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂) (htB_lt : t_B < 2 * B ^ 2)
    (hpk : P₁ * k = P₂ ^ 2 + P₂ + 1)
    (h2n : k * P₁ ^ 2 * P₂ ^ 2 * t < 2 * n)
    (hP₂2 : P₂ ^ 2 < 54 * t ^ 4)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = t₁ * P₂) (hσ2 : P₃ ^ 2 + P₃ + 1 = t₂ * P₂)
    (hmaster : 2 * B ^ 2 * r₁ ^ 2 * P₃ ^ 2 <
      t_B * (r₁ ^ 2 + r₁ + 1) * (P₃ ^ 2 + P₃ + 1) + 2 * t * P₂) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  have hr12_2 : r₁ + 2 ≤ P₃ := odd_prime_ge_of_gt_dawn hr1_od hP₃_od hr1_lt_P₃
  have hP₃_5 : 5 ≤ P₃ := by omega
  have hpoly : r₁ ^ 2 * (P₃ + 1) + P₃ ^ 2 * (r₁ + 1) + (r₁ + 1) * (P₃ + 1) < 3 * r₁ * P₃ ^ 2 := by
    have hpart1 : r₁ ^ 2 * (P₃ + 1) < r₁ * P₃ ^ 2 := by
      have h1 : r₁ * (P₃ + 1) < P₃ ^ 2 := by nlinarith
      calc r₁ ^ 2 * (P₃ + 1) = r₁ * (r₁ * (P₃ + 1)) := by ring
        _ < r₁ * P₃ ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have hpart2 : (r₁ + 1) * (P₃ + 1) < (r₁ - 1) * P₃ ^ 2 := by
      have h1 : r₁ + 1 ≤ 2 * (r₁ - 1) := by omega
      have h2 : 2 * (P₃ + 1) < P₃ ^ 2 := by nlinarith
      calc (r₁ + 1) * (P₃ + 1) ≤ (2 * (r₁ - 1)) * (P₃ + 1) := Nat.mul_le_mul_right _ h1
        _ = (r₁ - 1) * (2 * (P₃ + 1)) := by ring
        _ < (r₁ - 1) * P₃ ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have hsum : P₃ ^ 2 * (r₁ + 1) + (r₁ - 1) * P₃ ^ 2 = 2 * r₁ * P₃ ^ 2 := by
      have hr1_sub : (r₁ - 1) + (r₁ + 1) = 2 * r₁ := by omega
      calc P₃ ^ 2 * (r₁ + 1) + (r₁ - 1) * P₃ ^ 2 = ((r₁ - 1) + (r₁ + 1)) * P₃ ^ 2 := by ring
        _ = 2 * r₁ * P₃ ^ 2 := by rw [hr1_sub]
    linarith
  have hmain_lt : r₁ ^ 2 * P₃ ^ 2 < 3 * t_B * r₁ * P₃ ^ 2 + 2 * t * P₂ := by
    have hstep : (t_B + 1) * (r₁ ^ 2 * P₃ ^ 2) ≤ 2 * B ^ 2 * r₁ ^ 2 * P₃ ^ 2 := by
      have h := Nat.mul_le_mul_right (r₁ ^ 2 * P₃ ^ 2) (by omega : t_B + 1 ≤ 2 * B ^ 2); linarith
    have hexp : t_B * (r₁ ^ 2 + r₁ + 1) * (P₃ ^ 2 + P₃ + 1) =
        t_B * r₁ ^ 2 * P₃ ^ 2 +
          t_B * (r₁ ^ 2 * (P₃ + 1) + P₃ ^ 2 * (r₁ + 1) + (r₁ + 1) * (P₃ + 1)) := by ring
    have hmul : t_B * (r₁ ^ 2 * (P₃ + 1) + P₃ ^ 2 * (r₁ + 1) + (r₁ + 1) * (P₃ + 1)) <
        t_B * (3 * r₁ * P₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
    have h1 : (t_B + 1) * (r₁ ^ 2 * P₃ ^ 2) = t_B * r₁ ^ 2 * P₃ ^ 2 + r₁ ^ 2 * P₃ ^ 2 := by ring
    have h2 : t_B * (3 * r₁ * P₃ ^ 2) = 3 * t_B * r₁ * P₃ ^ 2 := by ring
    omega
  have h2P₂_lt : 2 * P₂ < 3 * r₁ ^ 2 := by
    have hle : P₂ ≤ r₁ ^ 2 + r₁ + 1 := by
      rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₂ ht1_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_quad_lt_three_sq_dawn hr1_3)
  by_cases hr1_le : r₁ ≤ 5 * t_B
  · -- `r₁ ≤ 5 * t_B` ⇒ `P₂ < 38 * t_B ^ 2` ⇒ `P₃ ^ 4 < 38 * t ^ 2 * P₂` ⇒ `(P₁ P₂ P₃)^104 < 2^199 * n^56`
    have hP₂_lt_38 : P₂ < 38 * t_B ^ 2 := by
      have hr2 : r₁ ^ 2 ≤ 25 * t_B ^ 2 := by
        have h := Nat.pow_le_pow_left hr1_le 2; linarith
      omega
    have hP₃4 : P₃ ^ 4 < 38 * t ^ 2 * P₂ := by
      have hP₃2 : P₃ ^ 2 < t₂ * P₂ := by rw [← hσ2]; omega
      have h4 : P₃ ^ 4 < t₂ ^ 2 * P₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hP₃2 (by decide : 2 ≠ 0)
        have hlhs : (P₃ ^ 2) ^ 2 = P₃ ^ 4 := by ring
        have hrhs : (t₂ * P₂) ^ 2 = t₂ ^ 2 * P₂ ^ 2 := by ring
        rwa [hlhs, hrhs] at h
      have htBt2 : t_B * t₂ ≤ t := by
        rw [ht_eq]
        have h1 : (t_B * t₂) * 1 ≤ (t_B * t₂) * t₁ := Nat.mul_le_mul_left _ ht1_1
        linarith
      calc P₃ ^ 4 < (t₂ ^ 2 * P₂) * P₂ := by linarith
        _ < (t₂ ^ 2 * P₂) * (38 * t_B ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hP₂_lt_38 (Nat.mul_pos (pow_pos ht2_1 2) hP₂_pr.pos)
        _ = 38 * (t_B * t₂) ^ 2 * P₂ := by ring
        _ ≤ 38 * t ^ 2 * P₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 38 (Nat.pow_le_pow_left htBt2 2))
    have hA : k ^ 56 * P₁ ^ 112 * P₂ ^ 112 * t ^ 56 < 2 ^ 56 * n ^ 56 := by
      have h := Nat.pow_lt_pow_left h2n (by decide : 56 ≠ 0)
      have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 56 = k ^ 56 * P₁ ^ 112 * P₂ ^ 112 * t ^ 56 := by ring
      have hrhs : (2 * n) ^ 56 = 2 ^ 56 * n ^ 56 := by ring
      rwa [hlhs, hrhs] at h
    have hC : P₃ ^ 104 < 38 ^ 26 * t ^ 52 * P₂ ^ 26 := by
      have h := Nat.pow_lt_pow_left hP₃4 (by decide : 26 ≠ 0)
      have hlhs : (P₃ ^ 4) ^ 26 = P₃ ^ 104 := by ring
      have hrhs : (38 * t ^ 2 * P₂) ^ 26 = 38 ^ 26 * t ^ 52 * P₂ ^ 26 := by ring
      rwa [hlhs, hrhs] at h
    have hD : P₂ ^ 16 < k ^ 8 * P₁ ^ 8 := by
      have hP₂2_lt : P₂ ^ 2 < k * P₁ := by rw [mul_comm, hpk]; omega
      have h := Nat.pow_lt_pow_left hP₂2_lt (by decide : 8 ≠ 0)
      have hlhs : (P₂ ^ 2) ^ 8 = P₂ ^ 16 := by ring
      have hrhs : (k * P₁) ^ 8 = k ^ 8 * P₁ ^ 8 := by ring
      rwa [hlhs, hrhs] at h
    have h104 : (P₁ * P₂ * P₃) ^ 104 < 2 ^ 199 * n ^ 56 := by
      have ht_pos : 0 < t := by rw [ht_eq]; positivity
      have hmul : (k ^ 8 * P₁ ^ 8 * P₂ ^ 26 * t ^ 56) * (P₁ * P₂ * P₃) ^ 104 <
          (k ^ 8 * P₁ ^ 8 * P₂ ^ 26 * t ^ 56) * (2 ^ 56 * 54 * 38 ^ 26 * n ^ 56) := by
        have hk48 : 1 ≤ k ^ 48 := Nat.one_le_pow 48 k hk1
        calc (k ^ 8 * P₁ ^ 8 * P₂ ^ 26 * t ^ 56) * (P₁ * P₂ * P₃) ^ 104
              = 1 * (k ^ 8 * P₁ ^ 112 * P₂ ^ 130 * P₃ ^ 104 * t ^ 56) := by ring
          _ ≤ k ^ 48 * (k ^ 8 * P₁ ^ 112 * P₂ ^ 130 * P₃ ^ 104 * t ^ 56) := Nat.mul_le_mul_right _ hk48
          _ = (k ^ 56 * P₁ ^ 112 * P₂ ^ 112 * t ^ 56) * P₂ ^ 2 * P₃ ^ 104 * P₂ ^ 16 := by ring
          _ < (2 ^ 56 * n ^ 56) * (54 * t ^ 4) * (38 ^ 26 * t ^ 52 * P₂ ^ 26) * (k ^ 8 * P₁ ^ 8) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hP₂2) hC) hD
          _ = (k ^ 8 * P₁ ^ 8 * P₂ ^ 26 * t ^ 56) * (2 ^ 56 * 54 * 38 ^ 26 * n ^ 56) := by ring
      have hstep : (P₁ * P₂ * P₃) ^ 104 < 2 ^ 56 * 54 * 38 ^ 26 * n ^ 56 := Nat.lt_of_mul_lt_mul_left hmul
      have h38_4 : 38 ^ 4 ≤ 2 ^ 21 := by norm_num
      have h38_2 : 38 ^ 2 ≤ 2 ^ 11 := by norm_num
      have h54 : 54 ≤ 2 ^ 6 := by decide
      have hconst : 2 ^ 56 * 54 * 38 ^ 26 ≤ 2 ^ 199 := by
        calc 2 ^ 56 * 54 * 38 ^ 26 = 2 ^ 56 * 54 * ((38 ^ 4) ^ 6 * 38 ^ 2) := by ring
          _ ≤ 2 ^ 56 * 2 ^ 6 * ((2 ^ 21) ^ 6 * 2 ^ 11) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h54) (Nat.mul_le_mul (Nat.pow_le_pow_left h38_4 6) h38_2)
          _ = 2 ^ 199 := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
    exact pow_lift_pow2_dawn hn1 (by decide) h104 (by decide) (by decide)
  · -- `5 * t_B < r₁` ⇒ `P₃ ^ 2 < 8 * t` ⇒ `(P₁ * P₂ * P₃) ^ 2 < 16 * n` (`1/2`)
    have h5tB_lt : 5 * t_B * (r₁ * P₃ ^ 2) < r₁ * (r₁ * P₃ ^ 2) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (pow_pos (by omega) 2))
    have hr1P₃ : r₁ ^ 2 * P₃ ^ 2 < 5 * t * P₂ := by linarith
    have hP₃2 : P₃ ^ 2 < 8 * t := by
      have hmul : P₂ * (2 * P₃ ^ 2) < P₂ * (15 * t) := by
        calc P₂ * (2 * P₃ ^ 2) = (2 * P₂) * P₃ ^ 2 := by ring
          _ < (3 * r₁ ^ 2) * P₃ ^ 2 := Nat.mul_lt_mul_of_pos_right h2P₂_lt (pow_pos (by omega) 2)
          _ = 3 * (r₁ ^ 2 * P₃ ^ 2) := by ring
          _ < 3 * (5 * t * P₂) := Nat.mul_lt_mul_of_pos_left hr1P₃ (by decide)
          _ = P₂ * (15 * t) := by ring
      have h2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hsq : (P₁ * P₂ * P₃) ^ 2 < 2 ^ 4 * n ^ 1 := by
      rw [pow_one]
      calc (P₁ * P₂ * P₃) ^ 2 = (1 * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 := by ring
        _ ≤ (k * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1))
        _ < (k * P₁ ^ 2 * P₂ ^ 2) * (8 * t) :=
            Nat.mul_lt_mul_of_pos_left hP₃2 (Nat.mul_pos (Nat.mul_pos hk1 (pow_pos hP₁_pos 2)) (pow_pos hP₂_pr.pos 2))
        _ = 8 * (k * P₁ ^ 2 * P₂ ^ 2 * t) := by ring
        _ < 8 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n (by decide)
        _ = 2 ^ 4 * n := by ring
    exact pow_lift_pow2_dawn hn1 (by decide) hsq (by decide) (by decide)

/-- Case 4 of `7b-ii` (`|S| = 2`, `2 ≤ a₁`, `a₂ = 1` at `P₃`):
handles 4.0 (`P₃ ∣ t` ⇒ `7/13`), universal Branch 4A (`1/2`), Branch 4B + 4.3 (`P₃ ∣ k` ⇒ `24/47`),
and Branch 4B + 4.1 (`P₃ ^ 2 ∣ h` ⇒ `P₃ < 5 * t₂`, split `P₃ < 2 * t₂` [`29/56`] vs `2 * t₂ ≤ P₃` [`16/31`]),
proving `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`. -/
private theorem case7bii_a1_ge2_pow24_dawn {n P₁ P₂ P₃ r₁ a₁ B k h t t_B t₁ t₂ : ℕ}
    (hn1 : 1 ≤ n) (hP₁_pos : 0 < P₁) (hP₂_3 : 3 ≤ P₂) (hP₃_pr : P₃.Prime) (hP₃_13 : 13 ≤ P₃)
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hk1 : 1 ≤ k) (h2h : 2 * h = P₁ + 1) (hpk : P₁ * k = P₂ ^ 2 + P₂ + 1)
    (hP₃2_dvd_kth : P₃ ^ 2 ∣ k * t * h)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂) (ht2_od : Odd t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (h2n : k * P₁ ^ 2 * P₂ ^ 2 * t < 2 * n)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * P₂)
    (hσ2 : P₃ ^ 2 + P₃ + 1 = t₂ * P₂)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2)
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2 <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) + 2 * t * P₂) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have hP₃2_lt_t2P2 : P₃ ^ 2 < t₂ * P₂ := by rw [← hσ2]; omega
  have hP₂2_lt_kP₁ : P₂ ^ 2 < k * P₁ := by rw [mul_comm, hpk]; omega
  -- Subcase 4.0: `P₃ ∣ t` ⇒ `P₃ ≤ t_B * t₁` ⇒ `(P₁ * P₂ * P₃) ^ 13 < 2 ^ 7 * n ^ 7` (`7/13`)
  by_cases hP₃_dvd_t : P₃ ∣ t
  · have hcop_P₃t₂ : Nat.Coprime P₃ t₂ :=
      (prime_coprime_sq_add_self_add_one_dawn hP₃_pr).coprime_dvd_right ⟨P₂, hσ2⟩
    have hP₃_le : P₃ ≤ t_B * t₁ :=
      Nat.le_of_dvd (by positivity) (hcop_P₃t₂.dvd_of_dvd_mul_right (ht_eq ▸ hP₃_dvd_t))
    have hA : k ^ 7 * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 7 < 2 ^ 7 * n ^ 7 := by
      have h := Nat.pow_lt_pow_left h2n (by decide : 7 ≠ 0)
      rw [ht_eq] at h
      have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * (t_B * t₁ * t₂)) ^ 7 =
          k ^ 7 * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 7 := by ring
      have hrhs : (2 * n) ^ 7 = 2 ^ 7 * n ^ 7 := by ring
      rwa [hlhs, hrhs] at h
    have hB : P₃ ^ 7 ≤ (t_B * t₁) ^ 7 := Nat.pow_le_pow_left hP₃_le 7
    have hC : P₃ ^ 6 < t₂ ^ 3 * P₂ ^ 3 := by
      have h := Nat.pow_lt_pow_left hP₃2_lt_t2P2 (by decide : 3 ≠ 0)
      have hlhs : (P₃ ^ 2) ^ 3 = P₃ ^ 6 := by ring
      have hrhs : (t₂ * P₂) ^ 3 = t₂ ^ 3 * P₂ ^ 3 := by ring
      rwa [hlhs, hrhs] at h
    have h13 : (P₁ * P₂ * P₃) ^ 13 < 2 ^ 7 * n ^ 7 := by
      have hmul : (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) * (P₁ * P₂ * P₃) ^ 13 <
          (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) * (2 ^ 7 * n ^ 7) := by
        have hk6 : 1 ≤ k ^ 6 * t₂ ^ 4 := Nat.mul_pos (pow_pos hk1 6) (pow_pos ht2_1 4)
        calc (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) * (P₁ * P₂ * P₃) ^ 13
              = (k * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 3) * (P₃ ^ 7 * (P₃ ^ 6 * P₂ ^ 2)) := by ring
          _ ≤ (k * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 3) * ((t_B * t₁) ^ 7 * (P₃ ^ 6 * P₂ ^ 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
          _ < (k * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 3) *
                ((t_B * t₁) ^ 7 * ((t₂ ^ 3 * P₂ ^ 3) * (k * P₁))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hC hP₂2_lt_kP₁) (by positivity))
                (by positivity)
          _ = (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) *
                (1 * (k * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 3)) := by ring
          _ ≤ (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) *
                ((k ^ 6 * t₂ ^ 4) * (k * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 3)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk6)
          _ = (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) *
                (k ^ 7 * P₁ ^ 14 * P₂ ^ 14 * (t_B * t₁) ^ 7 * t₂ ^ 7) := by ring
          _ < (k * P₁ * P₂ ^ 3 * (t_B * t₁) ^ 7 * t₂ ^ 3) * (2 ^ 7 * n ^ 7) :=
              Nat.mul_lt_mul_of_pos_left hA (by positivity)
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact pow_lift_pow2_dawn hn1 (by decide) h13 (by decide) (by decide)
  -- Now `¬ (P₃ ∣ t)`, so `P₃ ^ 2 ∣ k * h`. Run universal parity split on `r₁`!
  have hP₃2_kh : P₃ ^ 2 ∣ k * h := by
    have hcop : Nat.Coprime (P₃ ^ 2) t := (hP₃_pr.coprime_iff_not_dvd.mpr hP₃_dvd_t).pow_left 2
    exact hcop.dvd_of_dvd_mul_left (by convert hP₃2_dvd_kth using 1; ring)
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set sig₁ : ℕ := σ 1 R₁
  have htB_sig1_lt : t_B * sig₁ < 2 * B ^ 2 * R₁ := by
    have hmul : P₃ ^ 2 * (t_B * sig₁) < P₃ ^ 2 * (2 * B ^ 2 * R₁) := by
      have hpos : 0 < t_B * sig₁ := Nat.mul_pos (by omega) (by rw [hσ1]; positivity)
      calc P₃ ^ 2 * (t_B * sig₁) = (t_B * sig₁) * P₃ ^ 2 := by ring
        _ < (t_B * sig₁) * (P₃ ^ 2 + P₃ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        _ = t_B * sig₁ * (P₃ ^ 2 + P₃ + 1) := by ring
        _ < 2 * B ^ 2 * R₁ * P₃ ^ 2 := hmaster_gt
        _ = P₃ ^ 2 * (2 * B ^ 2 * R₁) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  set Δ : ℕ := 2 * B ^ 2 * R₁ - t_B * sig₁
  have hΔ_eq : 2 * B ^ 2 * R₁ = t_B * sig₁ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁); rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by
    calc 2 * B ^ 2 * (r₁ - 1) * R₁ + t_B = (r₁ - 1) * (2 * B ^ 2 * R₁) + t_B := by ring
      _ = (r₁ - 1) * (t_B * sig₁ + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r₁ - 1) * sig₁) + (r₁ - 1) * Δ := by ring
      _ = t_B * (r₁ * R₁) + (r₁ - 1) * Δ := by rw [hgeom]
      _ = t_B * r₁ * R₁ + (r₁ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) ≠ t_B * r₁ := by
    intro heq
    exact (Nat.not_even_iff_odd.mpr (htB_od.mul hr1_od)) (heq ▸ ⟨B ^ 2 * (r₁ - 1), by ring⟩)
  rcases lt_or_gt_of_ne hne with h4A | h4B
  · -- Universal Branch 4A: `R₁ < t_B ⇒ P₂ < 2 * t_B ⇒ P₃ ^ 2 < 2 * t ⇒ (P₁ * P₂ * P₃) ^ 2 < 4 * n`
    have hR1_lt : R₁ < t_B := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ ≤ t_B * r₁ * R₁ := Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) + 1) * R₁ = 2 * B ^ 2 * (r₁ - 1) * R₁ + R₁ := by ring
      have h3 : 0 < (r₁ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have hP₂_lt_2tB : P₂ < 2 * t_B := by
      have hle : P₂ ≤ sig₁ := by rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₂ ht1_1
      have h2sig : 2 * sig₁ < 3 * R₁ := two_mul_sigma_lt_three_mul_dawn hr1_pr hr1_3 (2 * a₁)
      omega
    have hP₃2_lt_2t : P₃ ^ 2 < 2 * t := by
      have htBt2 : t_B * t₂ ≤ t := by
        rw [ht_eq]; have := Nat.mul_le_mul_left (t_B * t₂) ht1_1; linarith
      calc P₃ ^ 2 < t₂ * P₂ := hP₃2_lt_t2P2
        _ < t₂ * (2 * t_B) := Nat.mul_lt_mul_of_pos_left hP₂_lt_2tB ht2_1
        _ = 2 * (t_B * t₂) := by ring
        _ ≤ 2 * t := Nat.mul_le_mul_left 2 htBt2
    have hsq : (P₁ * P₂ * P₃) ^ 2 < 2 ^ 2 * n ^ 1 := by
      rw [pow_one]
      calc (P₁ * P₂ * P₃) ^ 2 = (1 * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 := by ring
        _ ≤ (k * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1))
        _ < (k * P₁ ^ 2 * P₂ ^ 2) * (2 * t) := Nat.mul_lt_mul_of_pos_left hP₃2_lt_2t (by positivity)
        _ = 2 * (k * P₁ ^ 2 * P₂ ^ 2 * t) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n (by decide)
        _ = 2 ^ 2 * n := by ring
    exact pow_lift_pow2_dawn hn1 (by decide) hsq (by decide) (by decide)
  · -- Branch 4B (`t_B * r₁ < 2 * B ^ 2 * (r₁ - 1)`): derive `sig₁ < r₁ * Δ` and `Δ * P₃^2 < t_B*t₁*P₂*(P₃+1+2*t₂)`
    have hR1_lt_Δ : R₁ < (r₁ - 1) * Δ := by
      have h1 : (t_B * r₁ + 1) * R₁ ≤ 2 * B ^ 2 * (r₁ - 1) * R₁ := Nat.mul_le_mul_right R₁ (by omega)
      have h2 : (t_B * r₁ + 1) * R₁ = t_B * r₁ * R₁ + R₁ := by ring
      omega
    have hsig1_lt : sig₁ < r₁ * Δ := by
      have hmul : (r₁ - 1) * sig₁ < (r₁ - 1) * (r₁ * Δ) := by
        calc (r₁ - 1) * sig₁ < 1 + (r₁ - 1) * sig₁ := by omega
          _ = r₁ * R₁ := hgeom
          _ < r₁ * ((r₁ - 1) * Δ) := Nat.mul_lt_mul_of_pos_left hR1_lt_Δ hr1_pr.pos
          _ = (r₁ - 1) * (r₁ * Δ) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hΔP₃2 : Δ * P₃ ^ 2 < t_B * t₁ * P₂ * (P₃ + 1 + 2 * t₂) := by
      have h1 : Δ * P₃ ^ 2 < t_B * sig₁ * (P₃ + 1) + 2 * t * P₂ := by
        have hlhs : 2 * B ^ 2 * R₁ * P₃ ^ 2 = t_B * sig₁ * P₃ ^ 2 + Δ * P₃ ^ 2 := by
          calc 2 * B ^ 2 * R₁ * P₃ ^ 2 = (t_B * sig₁ + Δ) * P₃ ^ 2 := by rw [← hΔ_eq]
            _ = t_B * sig₁ * P₃ ^ 2 + Δ * P₃ ^ 2 := by ring
        have hrhs : t_B * sig₁ * (P₃ ^ 2 + P₃ + 1) =
            t_B * sig₁ * P₃ ^ 2 + t_B * sig₁ * (P₃ + 1) := by ring
        omega
      have h2 : t_B * sig₁ * (P₃ + 1) + 2 * t * P₂ = t_B * t₁ * P₂ * (P₃ + 1 + 2 * t₂) := by
        rw [hσ1, ht_eq]; ring
      rwa [← h2]
    have hr1_4_lt : r₁ ^ 4 < sig₁ :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
        (prime_pow_lt_sigma_dawn hr1_pr (by omega))
    -- Helper when `2 * t₂ ≤ P₃`: proves `P₃ ^ 4 < 81 * t_B ^ 4 * t₁ * P₂`!
    have hP₃4_81_of_ge : 2 * t₂ ≤ P₃ → P₃ ^ 4 < 81 * t_B ^ 4 * t₁ * P₂ := by
      intro h2t2_le
      have hΔP₃ : Δ * P₃ < 3 * t_B * t₁ * P₂ := by
        have hmul : P₃ * (Δ * P₃) < P₃ * (3 * t_B * t₁ * P₂) := by
          calc P₃ * (Δ * P₃) = Δ * P₃ ^ 2 := by ring
            _ < t_B * t₁ * P₂ * (P₃ + 1 + 2 * t₂) := hΔP₃2
            _ < t_B * t₁ * P₂ * (3 * P₃) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = P₃ * (3 * t_B * t₁ * P₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hsig1_P₃ : sig₁ * P₃ < 3 * r₁ * t_B * t₁ * P₂ := by
        calc sig₁ * P₃ < (r₁ * Δ) * P₃ := Nat.mul_lt_mul_of_pos_right hsig1_lt hP₃_pr.pos
          _ = r₁ * (Δ * P₃) := by ring
          _ < r₁ * (3 * t_B * t₁ * P₂) := Nat.mul_lt_mul_of_pos_left hΔP₃ hr1_pr.pos
          _ = 3 * r₁ * t_B * t₁ * P₂ := by ring
      have h4 : sig₁ ^ 4 * P₃ ^ 4 < 81 * r₁ ^ 4 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig1_P₃ (by decide : 4 ≠ 0)
        have hlhs : (sig₁ * P₃) ^ 4 = sig₁ ^ 4 * P₃ ^ 4 := by ring
        have hrhs : (3 * r₁ * t_B * t₁ * P₂) ^ 4 = 81 * r₁ ^ 4 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hsig3 : sig₁ ^ 3 * P₃ ^ 4 < 81 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4 := by
        have hmul : sig₁ * (sig₁ ^ 3 * P₃ ^ 4) < sig₁ * (81 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4) := by
          calc sig₁ * (sig₁ ^ 3 * P₃ ^ 4) = sig₁ ^ 4 * P₃ ^ 4 := by ring
            _ < r₁ ^ 4 * (81 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4) := by linarith
            _ < sig₁ * (81 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hr1_4_lt (by positivity)
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : (t₁ ^ 3 * P₂ ^ 3) * P₃ ^ 4 < (t₁ ^ 3 * P₂ ^ 3) * (81 * t_B ^ 4 * t₁ * P₂) := by
        calc (t₁ ^ 3 * P₂ ^ 3) * P₃ ^ 4 = (t₁ * P₂) ^ 3 * P₃ ^ 4 := by ring
          _ = sig₁ ^ 3 * P₃ ^ 4 := by rw [← hσ1]
          _ < 81 * t_B ^ 4 * t₁ ^ 4 * P₂ ^ 4 := hsig3
          _ = (t₁ ^ 3 * P₂ ^ 3) * (81 * t_B ^ 4 * t₁ * P₂) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Split `P₃ ∣ k` (Case 4.3, includes 4.2!) vs `¬ (P₃ ∣ k)` (Case 4.1: `P₃ ^ 2 ∣ h`!)
    by_cases hP₃_dvd_k : P₃ ∣ k
    · -- Subcase 4.3 (`P₃ ∣ k`): `16 * P₂ ^ 3 < 729 ^ 2 * t ^ 4` ⇒ `(P₁ * P₂ * P₃) ^ 47 < 2 ^ 70 * n ^ 24` (`24/47`)
      have hP₃_le_k : P₃ ≤ k := Nat.le_of_dvd hk1 hP₃_dvd_k
      have h16P₂3 : 16 * P₂ ^ 3 < 729 ^ 2 * t ^ 4 := by
        by_cases hsm : P₃ < 2 * t₂
        · have hP₂_lt_6t : P₂ < 6 * t := by
            have ht2_le_t : t₂ ≤ t := by
              rw [ht_eq]; have := Nat.mul_le_mul_right t₂ (Nat.mul_pos (by omega : 0 < t_B) ht1_1); linarith
            have hmul : t₂ * (2 * P₂) < t₂ * (12 * t₂) := by
              calc t₂ * (2 * P₂) = 2 * (P₃ ^ 2 + P₃ + 1) := by rw [hσ2]; ring
                _ < 3 * P₃ ^ 2 := two_mul_quad_lt_three_sq_dawn (by omega)
                _ < 3 * (2 * t₂) ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsm (by decide)) (by decide)
                _ = t₂ * (12 * t₂) := by ring
            have h2 := Nat.lt_of_mul_lt_mul_left hmul; omega
          have hcube : P₂ ^ 3 < 216 * t ^ 3 := by
            have h := Nat.pow_lt_pow_left hP₂_lt_6t (by decide : 3 ≠ 0)
            have hrhs : (6 * t) ^ 3 = 216 * t ^ 3 := by ring
            rwa [hrhs] at h
          have ht3_4 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right ht_pos (by decide)
          have hconst : 16 * 216 ≤ 729 ^ 2 := by norm_num
          calc 16 * P₂ ^ 3 < 16 * (216 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
            _ = (16 * 216) * t ^ 3 := by ring
            _ ≤ 729 ^ 2 * t ^ 4 := Nat.mul_le_mul hconst ht3_4
        · have hP₃4 : P₃ ^ 4 < 81 * t_B ^ 4 * t₁ * P₂ := hP₃4_81_of_ge (by omega)
          have hP₃_dvd_t2 : P₃ ∣ t₂ ^ 2 + t₂ + 1 := by
            have hd1 : P₃ ∣ t₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) := by
              rw [← hpk]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hP₃_dvd_k P₁) (t₂ ^ 2)
            have hid' : t₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) =
                P₃ * (P₃ ^ 3 + 2 * P₃ ^ 2 + (t₂ + 3) * P₃ + (t₂ + 2)) + (t₂ ^ 2 + t₂ + 1) := by
              calc t₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) = (t₂ * P₂) ^ 2 + t₂ * (t₂ * P₂) + t₂ ^ 2 := by ring
                _ = (P₃ ^ 2 + P₃ + 1) ^ 2 + t₂ * (P₃ ^ 2 + P₃ + 1) + t₂ ^ 2 := by rw [← hσ2]
                _ = P₃ * (P₃ ^ 3 + 2 * P₃ ^ 2 + (t₂ + 3) * P₃ + (t₂ + 2)) + (t₂ ^ 2 + t₂ + 1) := by ring
            rw [hid'] at hd1
            exact (Nat.dvd_add_right (dvd_mul_right P₃ _)).mp hd1
          have hP₃_le_3t2 : P₃ ≤ 3 * t₂ ^ 2 := by
            have h1 := Nat.le_of_dvd (by positivity) hP₃_dvd_t2
            have h2 : t₂ ≤ t₂ ^ 2 := Nat.le_self_pow (by decide) t₂
            have h3 : 1 ≤ t₂ ^ 2 := Nat.one_le_pow 2 t₂ ht2_1
            omega
          have h2P₂_27 : 2 * P₂ < 27 * t₂ ^ 3 := by
            have hmul : t₂ * (2 * P₂) < t₂ * (27 * t₂ ^ 3) := by
              calc t₂ * (2 * P₂) = 2 * (P₃ ^ 2 + P₃ + 1) := by rw [hσ2]; ring
                _ < 3 * P₃ ^ 2 := two_mul_quad_lt_three_sq_dawn (by omega)
                _ ≤ 3 * (3 * t₂ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hP₃_le_3t2 2)
                _ = t₂ * (27 * t₂ ^ 3) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h4B_sharp : 4 * t₂ ^ 2 * P₂ < 729 * t_B ^ 4 * t₁ := by
            have h2tP : 2 * t₂ * P₂ < 3 * P₃ ^ 2 := by
              rw [show 2 * t₂ * P₂ = 2 * (t₂ * P₂) by ring, ← hσ2]
              exact two_mul_quad_lt_three_sq_dawn (by omega)
            have hsq : 4 * t₂ ^ 2 * P₂ ^ 2 < 9 * P₃ ^ 4 := by
              have h := Nat.pow_lt_pow_left h2tP (by decide : 2 ≠ 0)
              have hlhs : (2 * t₂ * P₂) ^ 2 = 4 * t₂ ^ 2 * P₂ ^ 2 := by ring
              have hrhs : (3 * P₃ ^ 2) ^ 2 = 9 * P₃ ^ 4 := by ring
              rwa [hlhs, hrhs] at h
            have hmul : P₂ * (4 * t₂ ^ 2 * P₂) < P₂ * (729 * t_B ^ 4 * t₁) := by
              calc P₂ * (4 * t₂ ^ 2 * P₂) = 4 * t₂ ^ 2 * P₂ ^ 2 := by ring
                _ < 9 * P₃ ^ 4 := hsq
                _ < 9 * (81 * t_B ^ 4 * t₁ * P₂) := Nat.mul_lt_mul_of_pos_left hP₃4 (by decide)
                _ = P₂ * (729 * t_B ^ 4 * t₁) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hsq2 : 4 * P₂ ^ 2 < 729 * t₂ ^ 6 := by
            have h := Nat.pow_lt_pow_left h2P₂_27 (by decide : 2 ≠ 0)
            have hlhs : (2 * P₂) ^ 2 = 4 * P₂ ^ 2 := by ring
            have hrhs : (27 * t₂ ^ 3) ^ 2 = 729 * t₂ ^ 6 := by ring
            rwa [hlhs, hrhs] at h
          have hmul : t₂ ^ 2 * (16 * P₂ ^ 3) < t₂ ^ 2 * (729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4)) := by
            calc t₂ ^ 2 * (16 * P₂ ^ 3) = (4 * t₂ ^ 2 * P₂) * (4 * P₂ ^ 2) := by ring
              _ < (729 * t_B ^ 4 * t₁) * (729 * t₂ ^ 6) := Nat.mul_lt_mul_of_lt_of_lt h4B_sharp hsq2
              _ = t₂ ^ 2 * (729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4)) := by ring
          have hstep : 16 * P₂ ^ 3 < 729 ^ 2 * (t_B ^ 4 * t₁ * t₂ ^ 4) := Nat.lt_of_mul_lt_mul_left hmul
          have ht_le : t_B ^ 4 * t₁ * t₂ ^ 4 ≤ t ^ 4 := by
            rw [ht_eq]
            calc t_B ^ 4 * t₁ * t₂ ^ 4 = (t_B ^ 4 * t₁ * t₂ ^ 4) * 1 := (mul_one _).symm
              _ ≤ (t_B ^ 4 * t₁ * t₂ ^ 4) * t₁ ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow 3 t₁ ht1_1)
              _ = (t_B * t₁ * t₂) ^ 4 := by ring
          exact lt_of_lt_of_le hstep (Nat.mul_le_mul_left _ ht_le)
      have hP₃2_tP₂ : P₃ ^ 2 < t * P₂ := by
        have ht2_le_t : t₂ ≤ t := by
          rw [ht_eq]; have := Nat.mul_le_mul_right t₂ (Nat.mul_pos (by omega : 0 < t_B) ht1_1); linarith
        exact lt_of_lt_of_le hP₃2_lt_t2P2 (Nat.mul_le_mul_right P₂ ht2_le_t)
      have hA : k ^ 24 * P₁ ^ 48 * P₂ ^ 48 * t ^ 24 < 2 ^ 24 * n ^ 24 := by
        have h := Nat.pow_lt_pow_left h2n (by decide : 24 ≠ 0)
        have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 24 = k ^ 24 * P₁ ^ 48 * P₂ ^ 48 * t ^ 24 := by ring
        have hrhs : (2 * n) ^ 24 = 2 ^ 24 * n ^ 24 := by ring
        rwa [hlhs, hrhs] at h
      have hB : P₃ ^ 23 ≤ k ^ 23 := Nat.pow_le_pow_left hP₃_le_k 23
      have hC : 16 ^ 3 * P₂ ^ 9 < 729 ^ 6 * t ^ 12 := by
        have h := Nat.pow_lt_pow_left h16P₂3 (by decide : 3 ≠ 0)
        have hlhs : (16 * P₂ ^ 3) ^ 3 = 16 ^ 3 * P₂ ^ 9 := by ring
        have hrhs : (729 ^ 2 * t ^ 4) ^ 3 = 729 ^ 6 * t ^ 12 := by ring
        rwa [hlhs, hrhs] at h
      have hD : P₃ ^ 24 < t ^ 12 * P₂ ^ 12 := by
        have h := Nat.pow_lt_pow_left hP₃2_tP₂ (by decide : 12 ≠ 0)
        have hlhs : (P₃ ^ 2) ^ 12 = P₃ ^ 24 := by ring
        have hrhs : (t * P₂) ^ 12 = t ^ 12 * P₂ ^ 12 := by ring
        rwa [hlhs, hrhs] at h
      have h47 : (P₁ * P₂ * P₃) ^ 47 < 2 ^ 70 * n ^ 24 := by
        have hmul : (16 ^ 3 * k ^ 24 * P₁ * P₂ ^ 12 * t ^ 24) * (P₁ * P₂ * P₃) ^ 47 <
            (16 ^ 3 * k ^ 24 * P₁ * P₂ ^ 12 * t ^ 24) * (2 ^ 12 * 729 ^ 6 * n ^ 24) := by
          calc (16 ^ 3 * k ^ 24 * P₁ * P₂ ^ 12 * t ^ 24) * (P₁ * P₂ * P₃) ^ 47
                = (k ^ 24 * P₁ ^ 48 * P₂ ^ 48 * t ^ 24) * P₃ ^ 23 * (16 ^ 3 * P₂ ^ 9) * P₃ ^ 24 * P₂ ^ 2 := by
                    ring
            _ < (2 ^ 24 * n ^ 24) * k ^ 23 * (729 ^ 6 * t ^ 12) * (t ^ 12 * P₂ ^ 12) * (k * P₁) :=
                Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_le hA hB (by positivity)) hC) hD)
                  hP₂2_lt_kP₁
            _ = (16 ^ 3 * k ^ 24 * P₁ * P₂ ^ 12 * t ^ 24) * (2 ^ 12 * 729 ^ 6 * n ^ 24) := by ring
        have hstep : (P₁ * P₂ * P₃) ^ 47 < 2 ^ 12 * 729 ^ 6 * n ^ 24 := Nat.lt_of_mul_lt_mul_left hmul
        have h729 : 729 ^ 6 ≤ 2 ^ 58 := by norm_num
        have hconst : 2 ^ 12 * 729 ^ 6 ≤ 2 ^ 70 := by
          calc 2 ^ 12 * 729 ^ 6 ≤ 2 ^ 12 * 2 ^ 58 := Nat.mul_le_mul_left _ h729
            _ = 2 ^ 70 := by rw [← pow_add]
        exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
      exact pow_lift_pow2_dawn hn1 (by decide) h47 (by decide) (by decide)
    · -- Subcase 4.1 (`¬ (P₃ ∣ k)` ⇒ `P₃ ^ 2 ∣ h` ⇒ `P₃ < 5 * t₂`)
      have hP₃2_h : P₃ ^ 2 ∣ h :=
        ((hP₃_pr.coprime_iff_not_dvd.mpr hP₃_dvd_k).pow_left 2).dvd_of_dvd_mul_left hP₃2_kh
      obtain ⟨w, hw⟩ := hP₃2_h
      have hw1 : 1 ≤ w := by
        rcases Nat.eq_zero_or_pos w with rfl | hp
        · rw [mul_zero] at hw; omega
        · exact hp
      have hP₃_lt_5t₂ : P₃ < 5 * t₂ :=
        mod_r_sq_dvd_h_lt_5_t2_dawn hP₃_13 ht2_1 ht2_od hw1 (by rw [← h2h, hw]; ring) hpk hσ2
      by_cases hsm : P₃ < 2 * t₂
      · -- `P₃ < 2 * t₂`: `P₃ ^ 8 < 256 * t ^ 4 * P₂` and `P₂ < 6 * t` ⇒ `(P₁ P₂ P₃) ^ 56 < 2 ^ 88 * n ^ 29`
        have hΔP₃2' : Δ * P₃ ^ 2 < 4 * t * P₂ := by
          calc Δ * P₃ ^ 2 < t_B * t₁ * P₂ * (P₃ + 1 + 2 * t₂) := hΔP₃2
            _ ≤ t_B * t₁ * P₂ * (4 * t₂) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * (t_B * t₁ * t₂) * P₂ := by ring
            _ = 4 * t * P₂ := by rw [← ht_eq]
        have hsig1_P₃2 : sig₁ * P₃ ^ 2 < 4 * r₁ * t * P₂ := by
          calc sig₁ * P₃ ^ 2 < (r₁ * Δ) * P₃ ^ 2 := Nat.mul_lt_mul_of_pos_right hsig1_lt (pow_pos hP₃_pr.pos 2)
            _ = r₁ * (Δ * P₃ ^ 2) := by ring
            _ < r₁ * (4 * t * P₂) := Nat.mul_lt_mul_of_pos_left hΔP₃2' hr1_pr.pos
            _ = 4 * r₁ * t * P₂ := by ring
        have hP₃8 : P₃ ^ 8 < 256 * t ^ 4 * P₂ := by
          have h4 : sig₁ ^ 4 * P₃ ^ 8 < 256 * r₁ ^ 4 * t ^ 4 * P₂ ^ 4 := by
            have h := Nat.pow_lt_pow_left hsig1_P₃2 (by decide : 4 ≠ 0)
            have hlhs : (sig₁ * P₃ ^ 2) ^ 4 = sig₁ ^ 4 * P₃ ^ 8 := by ring
            have hrhs : (4 * r₁ * t * P₂) ^ 4 = 256 * r₁ ^ 4 * t ^ 4 * P₂ ^ 4 := by ring
            rwa [hlhs, hrhs] at h
          have hsig3 : sig₁ ^ 3 * P₃ ^ 8 < 256 * t ^ 4 * P₂ ^ 4 := by
            have hmul : sig₁ * (sig₁ ^ 3 * P₃ ^ 8) < sig₁ * (256 * t ^ 4 * P₂ ^ 4) := by
              calc sig₁ * (sig₁ ^ 3 * P₃ ^ 8) = sig₁ ^ 4 * P₃ ^ 8 := by ring
                _ < r₁ ^ 4 * (256 * t ^ 4 * P₂ ^ 4) := by linarith
                _ < sig₁ * (256 * t ^ 4 * P₂ ^ 4) := Nat.mul_lt_mul_of_pos_right hr1_4_lt (by positivity)
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hmul : P₂ ^ 3 * P₃ ^ 8 < P₂ ^ 3 * (256 * t ^ 4 * P₂) := by
            calc P₂ ^ 3 * P₃ ^ 8 = (1 * P₂ ^ 3) * P₃ ^ 8 := by ring
              _ ≤ (t₁ ^ 3 * P₂ ^ 3) * P₃ ^ 8 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.one_le_pow 3 t₁ ht1_1))
              _ = sig₁ ^ 3 * P₃ ^ 8 := by rw [hσ1]; ring
              _ < 256 * t ^ 4 * P₂ ^ 4 := hsig3
              _ = P₂ ^ 3 * (256 * t ^ 4 * P₂) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hP₂_lt_6t : P₂ < 6 * t := by
          have ht2_le_t : t₂ ≤ t := by
            rw [ht_eq]; have := Nat.mul_le_mul_right t₂ (Nat.mul_pos (by omega : 0 < t_B) ht1_1); linarith
          have hmul : t₂ * (2 * P₂) < t₂ * (12 * t₂) := by
            calc t₂ * (2 * P₂) = 2 * (P₃ ^ 2 + P₃ + 1) := by rw [hσ2]; ring
              _ < 3 * P₃ ^ 2 := two_mul_quad_lt_three_sq_dawn (by omega)
              _ < 3 * (2 * t₂) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsm (by decide)) (by decide)
              _ = t₂ * (12 * t₂) := by ring
          have h2 := Nat.lt_of_mul_lt_mul_left hmul; omega
        have hA : k ^ 29 * P₁ ^ 58 * P₂ ^ 58 * t ^ 29 < 2 ^ 29 * n ^ 29 := by
          have h := Nat.pow_lt_pow_left h2n (by decide : 29 ≠ 0)
          have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * t) ^ 29 = k ^ 29 * P₁ ^ 58 * P₂ ^ 58 * t ^ 29 := by ring
          have hrhs : (2 * n) ^ 29 = 2 ^ 29 * n ^ 29 := by ring
          rwa [hlhs, hrhs] at h
        have hB : P₃ ^ 56 < 256 ^ 7 * t ^ 28 * P₂ ^ 7 := by
          have h := Nat.pow_lt_pow_left hP₃8 (by decide : 7 ≠ 0)
          have hlhs : (P₃ ^ 8) ^ 7 = P₃ ^ 56 := by ring
          have hrhs : (256 * t ^ 4 * P₂) ^ 7 = 256 ^ 7 * t ^ 28 * P₂ ^ 7 := by ring
          rwa [hlhs, hrhs] at h
        have hC : P₂ ^ 4 < k ^ 2 * P₁ ^ 2 := by
          have h := Nat.pow_lt_pow_left hP₂2_lt_kP₁ (by decide : 2 ≠ 0)
          have hlhs : (P₂ ^ 2) ^ 2 = P₂ ^ 4 := by ring
          have hrhs : (k * P₁) ^ 2 = k ^ 2 * P₁ ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        have h56 : (P₁ * P₂ * P₃) ^ 56 < 2 ^ 88 * n ^ 29 := by
          have hmul : (k ^ 2 * P₁ ^ 2 * P₂ ^ 7 * t ^ 29) * (P₁ * P₂ * P₃) ^ 56 <
              (k ^ 2 * P₁ ^ 2 * P₂ ^ 7 * t ^ 29) * (2 ^ 29 * 256 ^ 7 * 6 * n ^ 29) := by
            have hk27 : 1 ≤ k ^ 27 := Nat.one_le_pow 27 k hk1
            calc (k ^ 2 * P₁ ^ 2 * P₂ ^ 7 * t ^ 29) * (P₁ * P₂ * P₃) ^ 56
                  = 1 * (k ^ 2 * P₁ ^ 58 * P₂ ^ 63 * P₃ ^ 56 * t ^ 29) := by ring
              _ ≤ k ^ 27 * (k ^ 2 * P₁ ^ 58 * P₂ ^ 63 * P₃ ^ 56 * t ^ 29) := Nat.mul_le_mul_right _ hk27
              _ = (k ^ 29 * P₁ ^ 58 * P₂ ^ 58 * t ^ 29) * P₃ ^ 56 * P₂ ^ 4 * P₂ := by ring
              _ < (2 ^ 29 * n ^ 29) * (256 ^ 7 * t ^ 28 * P₂ ^ 7) * (k ^ 2 * P₁ ^ 2) * (6 * t) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC) hP₂_lt_6t
              _ = (k ^ 2 * P₁ ^ 2 * P₂ ^ 7 * t ^ 29) * (2 ^ 29 * 256 ^ 7 * 6 * n ^ 29) := by ring
          have hstep : (P₁ * P₂ * P₃) ^ 56 < 2 ^ 29 * 256 ^ 7 * 6 * n ^ 29 := Nat.lt_of_mul_lt_mul_left hmul
          have hconst : 2 ^ 29 * 256 ^ 7 * 6 ≤ 2 ^ 88 := by
            have h6 : 6 ≤ 2 ^ 3 := by decide
            have h256 : 256 ^ 7 = 2 ^ 56 := by norm_num
            calc 2 ^ 29 * 256 ^ 7 * 6 = 2 ^ 29 * 2 ^ 56 * 6 := by rw [h256]
              _ ≤ 2 ^ 29 * 2 ^ 56 * 2 ^ 3 := Nat.mul_le_mul_left _ h6
              _ = 2 ^ 88 := by rw [← pow_add, ← pow_add]
          exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
        exact pow_lift_pow2_dawn hn1 (by decide) h56 (by decide) (by decide)
      · -- `2 * t₂ ≤ P₃ < 5 * t₂`: `P₃ ^ 4 < 81 * t_B ^ 4 * t₁ * P₂` ⇒ `(P₁ * P₂ * P₃) ^ 31 < 2 ^ 82 * n ^ 16` (`16/31`)
        have hP₃4 : P₃ ^ 4 < 81 * t_B ^ 4 * t₁ * P₂ := hP₃4_81_of_ge (by omega)
        have h2tP : 2 * t₂ * P₂ < 3 * P₃ ^ 2 := by
          rw [show 2 * t₂ * P₂ = 2 * (t₂ * P₂) by ring, ← hσ2]
          exact two_mul_quad_lt_three_sq_dawn (by omega)
        have hA : k ^ 16 * P₁ ^ 32 * P₂ ^ 32 * t_B ^ 16 * t₁ ^ 16 * t₂ ^ 16 < 2 ^ 16 * n ^ 16 := by
          have h := Nat.pow_lt_pow_left h2n (by decide : 16 ≠ 0)
          rw [ht_eq] at h
          have hlhs : (k * P₁ ^ 2 * P₂ ^ 2 * (t_B * t₁ * t₂)) ^ 16 =
              k ^ 16 * P₁ ^ 32 * P₂ ^ 32 * t_B ^ 16 * t₁ ^ 16 * t₂ ^ 16 := by ring
          have hrhs : (2 * n) ^ 16 = 2 ^ 16 * n ^ 16 := by ring
          rwa [hlhs, hrhs] at h
        have hB : P₃ ^ 16 < 81 ^ 4 * t_B ^ 16 * t₁ ^ 4 * P₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hP₃4 (by decide : 4 ≠ 0)
          have hlhs : (P₃ ^ 4) ^ 4 = P₃ ^ 16 := by ring
          have hrhs : (81 * t_B ^ 4 * t₁ * P₂) ^ 4 = 81 ^ 4 * t_B ^ 16 * t₁ ^ 4 * P₂ ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        have hC : P₃ ^ 17 < 5 ^ 17 * t₂ ^ 17 := by
          have h := Nat.pow_lt_pow_left hP₃_lt_5t₂ (by decide : 17 ≠ 0)
          rw [mul_pow] at h; exact h
        have h31 : (P₁ * P₂ * P₃) ^ 31 < 2 ^ 82 * n ^ 16 := by
          have hmul : (2 * k * P₁ * P₂ ^ 4 * P₃ ^ 2 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) * (P₁ * P₂ * P₃) ^ 31 <
              (2 * k * P₁ * P₂ ^ 4 * P₃ ^ 2 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) * (2 ^ 15 * 15 ^ 17 * n ^ 16) := by
            have hk15 : 1 ≤ k ^ 15 * t₁ ^ 12 := Nat.mul_pos (pow_pos hk1 15) (pow_pos ht1_1 12)
            calc (2 * k * P₁ * P₂ ^ 4 * P₃ ^ 2 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) * (P₁ * P₂ * P₃) ^ 31
                  = 1 * (2 * k * P₁ ^ 32 * P₂ ^ 35 * P₃ ^ 33 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) := by ring
              _ ≤ (k ^ 15 * t₁ ^ 12) * (2 * k * P₁ ^ 32 * P₂ ^ 35 * P₃ ^ 33 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) :=
                  Nat.mul_le_mul_right _ hk15
              _ = (k ^ 16 * P₁ ^ 32 * P₂ ^ 32 * t_B ^ 16 * t₁ ^ 16 * t₂ ^ 16) * P₃ ^ 16 * P₃ ^ 17 *
                    P₂ ^ 2 * (2 * t₂ * P₂) := by ring
              _ < (2 ^ 16 * n ^ 16) * (81 ^ 4 * t_B ^ 16 * t₁ ^ 4 * P₂ ^ 4) * (5 ^ 17 * t₂ ^ 17) *
                    (k * P₁) * (3 * P₃ ^ 2) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) hC) hP₂2_lt_kP₁) h2tP
              _ = (2 * k * P₁ * P₂ ^ 4 * P₃ ^ 2 * t_B ^ 16 * t₁ ^ 4 * t₂ ^ 17) *
                    (2 ^ 15 * 15 ^ 17 * n ^ 16) := by ring
          have hstep : (P₁ * P₂ * P₃) ^ 31 < 2 ^ 15 * 15 ^ 17 * n ^ 16 := Nat.lt_of_mul_lt_mul_left hmul
          have h15_17 : 15 ^ 17 ≤ 2 ^ 67 := by norm_num
          have hconst : 2 ^ 15 * 15 ^ 17 ≤ 2 ^ 82 := by
            calc 2 ^ 15 * 15 ^ 17 ≤ 2 ^ 15 * 2 ^ 67 := Nat.mul_le_mul_left _ h15_17
              _ = 2 ^ 82 := by rw [← pow_add]
          exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ hconst)
        exact pow_lift_pow2_dawn hn1 (by decide) h31 (by decide) (by decide)

/-- Upgraded Case 7b-ii (`P.α = 1, P.p = P₁, e₂ = 1, P.p ∣ P₂^2+P₂+1, e₃ = 1`):
performs the `|S| = 2` split on `P₂ ∣ P₃^2+P₃+1` and `P₂ ∣ t`, proving
`(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`. -/
private theorem top_three_case7bii_pow24_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hω6 : 6 ≤ omega n)
    (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₂_3 : 3 ≤ P₂)
    (hP₃_pr : P₃.Prime) (hP₃_odd : Odd P₃) (hP₃_13 : 13 ≤ P₃)
    (hP₃_lt_P₂ : P₃ < P₂) (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₁_eq : P₁ = nthLargestPrimeFactor n 1)
    (hP₂_eq : P₂ = nthLargestPrimeFactor n 2)
    (hP₃_eq : P₃ = nthLargestPrimeFactor n 3)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (he2_1 : P.m.factorization P₂ = 1) (hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1)
    (he3_1 : (P.m / P₂).factorization P₃ = 1) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  classical
  obtain ⟨hm_eq, hm'_pos, _, hP₂_not_m', hω_m', hpk, hk1, hk_od, _, _, hσm'_eq, ht3, ht_od, hσm'_lt, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum
  set m' : ℕ := P.m / P₂
  have hP₁_pos : 0 < P₁ := by omega
  have hP₂_pos : 0 < P₂ := hP₂_pr.pos
  set k : ℕ := (P₂ ^ 2 + P₂ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / P₂ ^ 2
  set h : ℕ := (P.p + 1) / 2
  have h2h : 2 * h = P₁ + 1 := by rw [← hp1]; have := P.hp4; omega
  have hpk1 : P₁ * k = P₂ ^ 2 + P₂ + 1 := by rwa [← hp1]
  have hP₂_lt_p : P₂ < P.p := by omega
  have h2n_gt : k * P₁ ^ 2 * P₂ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpk, ← hp1]
    calc k * P.p ^ 2 * P₂ ^ 2 * t = (P₂ ^ 2 * (P.p * k) * t) * P.p := by ring
      _ < (P₂ ^ 2 * (P.p * k) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega))
  obtain ⟨hP₃_m', _⟩ := mem_div_prime_of_ne_dawn hm'_pos hP₂_pr hm_eq hP₃_m hP₃_lt_P₂.ne
  have hσ3_dvd : P₃ ^ 2 + P₃ + 1 ∣ t * P₂ ^ 2 := by
    rw [← hσm'_eq]; exact sigma_sq_dvd_sigma_sq_of_fact_one_dawn hm'_pos hP₃_m' he3_1
  have hP₃_sum_lt : P₃ ^ 2 + P₃ + 1 < P₂ ^ 2 := sq_add_self_add_one_lt_sq_dawn hP₃_odd hP₂_odd hP₃_lt_P₂
  have h_of_P₃_sq_lt_t : P₃ ^ 2 < t → (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
    intro hlt
    have hsq : (P₁ * P₂ * P₃) ^ 2 < 2 ^ 2 * n ^ 1 := by
      rw [pow_one]
      calc (P₁ * P₂ * P₃) ^ 2 = (1 * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 := by ring
        _ ≤ (k * P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1))
        _ < (k * P₁ ^ 2 * P₂ ^ 2) * t := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        _ < 2 * n := h2n_gt
        _ < 2 ^ 2 * n := by have := hperf.2; omega
    exact pow_lift_pow2_dawn hperf.2 (by decide) hsq (by decide) (by decide)
  by_cases hP₂_dvd_sum : P₂ ∣ P₃ ^ 2 + P₃ + 1
  · by_cases hP₂_dvd_t : P₂ ∣ t
    · -- `P₂ ∣ P₃^2+P₃+1` and `P₂ ∣ t`: since `P₃^2+P₃+1 < P₂^2`, `c := (P₃^2+P₃+1)/P₂` is coprime to `P₂`, so `P₃^2+P₃+1 ∣ t`!
      obtain ⟨c, hc⟩ := hP₂_dvd_sum
      have hc_lt : c < P₂ := by
        have hmul : P₂ * c < P₂ * P₂ := by rw [← hc, ← sq]; exact hP₃_sum_lt
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hP₂_ndvd_c : ¬ (P₂ ∣ c) := fun hd ↦ by
        rcases Nat.eq_zero_or_pos c with rfl | hcp
        · rw [mul_zero] at hc; omega
        · have := Nat.le_of_dvd hcp hd; omega
      have hc_t : c ∣ t :=
        (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_c).symm.dvd_of_dvd_mul_right
          ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp (by rw [← hc]; convert hσ3_dvd using 1; ring))
      have hsum_t : P₃ ^ 2 + P₃ + 1 ∣ t := by
        rw [hc]; exact (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_c).mul_dvd_of_dvd_of_dvd hP₂_dvd_t hc_t
      exact h_of_P₃_sq_lt_t (by have := Nat.le_of_dvd (by omega) hsum_t; omega)
    · -- `P₂ ∣ P₃^2+P₃+1` and `¬ (P₂ ∣ t)` ⇒ `S = {r₁, P₃}` with `|S| = 2` and `r₁ < P₃`!
      have hP₂2 : P₂ ^ 2 < 54 * t ^ 4 :=
        parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum hP₂_lt_p
      have hm'2_kth : m' ^ 2 = k * t * h := by
        have hmul : 2 * m' ^ 2 = 2 * (k * t * h) := by
          calc 2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
            _ = k * t * (2 * h) := by rw [hp1, ← h2h]
            _ = 2 * (k * t * h) := by ring
        exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
      have hk_le : k ≤ P₂ - 2 := by
        have hp_od : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
        have hqp2 : P₂ + 2 ≤ P.p := odd_prime_ge_of_gt_dawn hP₂_odd hp_od hP₂_lt_p
        have hk_lt : k < P₂ := by
          by_contra hge
          have hprod : (P₂ + 2) * P₂ ≤ P.p * k := Nat.mul_le_mul hqp2 (by omega)
          have h1 : (P₂ + 2) * P₂ = P₂ ^ 2 + 2 * P₂ := by ring
          omega
        have := Nat.odd_iff.mp hk_od; have := Nat.odd_iff.mp hP₂_odd; omega
      have h2m'2_upper : 2 * m' ^ 2 < σ 1 (m' ^ 2) + 2 * t * P₂ := by
        have h1 : 2 * m' ^ 2 = t * (P₂ ^ 2 + P₂ + 1 + k) := by
          calc 2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
            _ = t * (P.p * k + k) := by ring
            _ = t * (P₂ ^ 2 + P₂ + 1 + k) := by rw [hpk]
        have h2 : P₂ ^ 2 + P₂ + 1 + k < P₂ ^ 2 + 2 * P₂ := by omega
        calc 2 * m' ^ 2 = t * (P₂ ^ 2 + P₂ + 1 + k) := h1
          _ < t * (P₂ ^ 2 + 2 * P₂) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
          _ = t * P₂ ^ 2 + 2 * t * P₂ := by ring
          _ = σ 1 (m' ^ 2) + 2 * t * P₂ := by rw [hσm'_eq]
      set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ P₂ ∣ σ 1 (r ^ (2 * m'.factorization r)))
      have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
      have hm'2_prod : σ 1 (m' ^ 2) = ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
        sigma_one_sq_prod_dawn hm'_pos
      have hP₃_S : P₃ ∈ S := by
        refine Finset.mem_filter.mpr ⟨hP₃_m', ?_⟩
        rwa [he3_1, mul_one, sigma_prime_pow_two_eq_dawn hP₃_pr]
      have hS_le2 : S.card ≤ 2 := by
        have hP₂_card : P₂ ^ S.card ∣ σ 1 (m' ^ 2) := by
          have h1 : (∏ _r ∈ S, P₂) ∣ ∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r)) :=
            Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
          have h2 : (∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r))) ∣
              ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
            ⟨∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)), by
              rw [mul_comm, Finset.prod_sdiff hS_sub]⟩
          rw [Finset.prod_const] at h1; rw [hm'2_prod]; exact dvd_trans h1 h2
        have hcop : Nat.Coprime (P₂ ^ S.card) t := (hP₂_pr.coprime_iff_not_dvd.mpr hP₂_dvd_t).pow_left S.card
        exact (Nat.pow_dvd_pow_iff_le_right hP₂_pr.one_lt).mp (hcop.dvd_of_dvd_mul_left (hσm'_eq ▸ hP₂_card))
      have hpr_all : ∀ r ∈ m'.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ m'.factorization r := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd_n : r ∣ n := by
          conv_rhs => rw [P.hn_eq]
          have h1 : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) P₂
          exact dvd_mul_of_dvd_right (dvd_pow h1 (by decide)) _
        have hr_od : Odd r := odd_of_dvd_odd_dawn hodd hr_dvd_n
        have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
        have hfa : 1 ≤ m'.factorization r :=
          (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
        exact ⟨hr_pr, hr_od, hr3, hfa⟩
      set B : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
      set C : ℕ := ∏ r ∈ S, r ^ m'.factorization r
      have hm'_BC : m' = B * C := by
        dsimp only [B, C]; rw [Finset.prod_sdiff hS_sub]
        have hself := Nat.prod_factorization_pow_eq_self hm'_pos.ne'
        rw [Finsupp.prod, Nat.support_factorization] at hself; exact hself.symm
      have hcop_BC : Nat.Coprime B C :=
        coprime_prod_prime_pow_dawn (m'.primeFactors \ S) S _ _ Finset.sdiff_disjoint
          (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
          (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
      have hB_pos : 0 < B :=
        Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (Finset.mem_sdiff.mp hr).1).1.pos _
      have hB3 : 3 ≤ B := by
        have hcard_sdiff : (m'.primeFactors \ S).card = omega m' - S.card := by
          unfold omega; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
        obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (m'.primeFactors \ S).card)
        obtain ⟨_, _, hb3, hb_e⟩ := hpr_all b (Finset.mem_sdiff.mp hb_mem).1
        exact le_trans hb3 (Nat.le_of_dvd hB_pos
          (dvd_trans (dvd_pow_self b (by omega)) (Finset.dvd_prod_of_mem _ hb_mem)))
      set t_B : ℕ := σ 1 (B ^ 2)
      have htB13 : 13 ≤ t_B := thirteen_le_sigma_sq_of_three_le_dawn hB3
      have hσm'_BC : σ 1 (m' ^ 2) = t_B * σ 1 (C ^ 2) := by
        have hm'2_BC : m' ^ 2 = B ^ 2 * C ^ 2 := by rw [hm'_BC]; ring
        rw [hm'2_BC, isMultiplicative_sigma.map_mul_of_coprime (hcop_BC.pow 2 2)]
      have htB_od : Odd t_B :=
        odd_of_dvd_odd_dawn (by rw [hσm'_eq]; exact ht_od.mul hP₂_odd.pow) ⟨σ 1 (C ^ 2), hσm'_BC⟩
      have htB_lt : t_B < 2 * B ^ 2 := by
        have hC2_pos : 0 < C ^ 2 :=
          pow_pos (Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (hS_sub hr)).1.pos _) 2
        have hC2_le : C ^ 2 ≤ σ 1 (C ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
            (Nat.mem_divisors.mpr ⟨dvd_rfl, hC2_pos.ne'⟩)
        have hmul : C ^ 2 * t_B < C ^ 2 * (2 * B ^ 2) := by
          calc C ^ 2 * t_B = t_B * C ^ 2 := by ring
            _ ≤ t_B * σ 1 (C ^ 2) := Nat.mul_le_mul_left t_B hC2_le
            _ = σ 1 (m' ^ 2) := hσm'_BC.symm
            _ < 2 * m' ^ 2 := hσm'_lt
            _ = C ^ 2 * (2 * B ^ 2) := by rw [hm'_BC]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hcop_P₂_tB : Nat.Coprime P₂ t_B := by
        have hB2_eq : B ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
          dsimp only [B]; rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
        have htB_prod : t_B = ∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)) := by
          dsimp only [t_B]; rw [hB2_eq]
          exact sigma_one_prod_prime_pow_dawn (m'.primeFactors \ S) _
            (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
        rw [htB_prod]
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        exact hP₂_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
          (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
      -- Eliminate `S.card = 1` (since `S = {P₃}` gives `P₂^2 ∣ P₃^2 + P₃ + 1 < P₂^2`, impossible!)
      have hS_card2 : S.card = 2 := by
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨P₃, hP₃_S⟩
        by_contra hne2
        have hcard1 : S.card = 1 := by omega
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
        have hP₃_eq_r : P₃ = r := Finset.mem_singleton.mp (hr_eq ▸ hP₃_S)
        have hC_eq : C = P₃ := by
          dsimp only [C]; rw [hr_eq, Finset.prod_singleton, ← hP₃_eq_r, he3_1, pow_one]
        have hP₂2_dvd_σC : P₂ ^ 2 ∣ P₃ ^ 2 + P₃ + 1 := by
          have h1 : P₂ ^ 2 ∣ t_B * σ 1 (C ^ 2) := ⟨t, by rw [← hσm'_BC, hσm'_eq]; ring⟩
          have h2 := (hcop_P₂_tB.pow_left 2).dvd_of_dvd_mul_left h1
          rwa [hC_eq, sigma_prime_pow_two_eq_dawn hP₃_pr] at h2
        have := Nat.le_of_dvd (by positivity) hP₂2_dvd_σC
        omega
      -- Extract `r₁ ∈ S.erase P₃`, so `S = {r₁, P₃}` and `r₁ < P₃`!
      have hcard_er : (S.erase P₃).card = 1 := by rw [Finset.card_erase_of_mem hP₃_S, hS_card2]
      obtain ⟨r₁, hr₁_er⟩ := Finset.card_eq_one.mp hcard_er
      have hr₁_S : r₁ ∈ S := Finset.mem_of_mem_erase (hr₁_er ▸ Finset.mem_singleton_self r₁)
      have hr₁_ne_P₃ : r₁ ≠ P₃ := (Finset.mem_erase.mp (hr₁_er ▸ Finset.mem_singleton_self r₁)).1
      have hS_pair : S = {r₁, P₃} := by
        ext x; constructor
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hx3 : x = P₃
          · exact Or.inr hx3
          · exact Or.inl (Finset.mem_singleton.mp (hr₁_er ▸ Finset.mem_erase.mpr ⟨hx3, hx⟩))
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hr₁_S
          · exact hP₃_S
      obtain ⟨hr1_pr, hr1_od, hr1_3, ha1_1⟩ := hpr_all r₁ (hS_sub hr₁_S)
      have hr1_lt_P₃ : r₁ < P₃ := by
        have hr1_m : r₁ ∈ P.m.primeFactors := by
          rw [hm_eq, Nat.primeFactors_mul hP₂_pr.ne_zero hm'_pos.ne']
          exact Finset.mem_union_right _ (hS_sub hr₁_S)
        have hr1_n : r₁ ∈ n.primeFactors := by
          rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hr1_m
        have hr1_ne_P₁ : r₁ ≠ P₁ := fun heq ↦
          (omega_and_radical_eq_of_params n P).2.1 ((heq.trans hp1.symm) ▸ hr1_m)
        have hr1_ne_P₂ : r₁ ≠ P₂ := fun heq ↦ by
          have hr1_m' : r₁ ∈ m'.primeFactors := hS_sub hr₁_S
          rw [heq] at hr1_m'
          exact hP₂_not_m' hr1_m'
        have hr1_notT : r₁ ∉ (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i) := by
          intro hmem; obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
          have hi' := Finset.mem_Icc.mp hi
          have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hi_cases with rfl | rfl | rfl
          · exact hr1_ne_P₁ (hi_eq.symm.trans hP₁_eq.symm)
          · exact hr1_ne_P₂ (hi_eq.symm.trans hP₂_eq.symm)
          · exact hr₁_ne_P₃ (hi_eq.symm.trans hP₃_eq.symm)
        rw [hP₃_eq]; exact lt_P3_of_not_mem_top3_dawn (by omega) hr1_n hr1_notT
      set a₁ : ℕ := m'.factorization r₁
      have hC_eq : C = r₁ ^ a₁ * P₃ := by
        dsimp only [C, a₁]; rw [hS_pair, Finset.prod_pair hr₁_ne_P₃, he3_1, pow_one]
      have hC2_eq : C ^ 2 = r₁ ^ (2 * a₁) * P₃ ^ 2 := by
        rw [hC_eq, mul_pow, ← pow_mul, mul_comm a₁ 2]
      have hcop_r1P₃ : Nat.Coprime (r₁ ^ (2 * a₁)) (P₃ ^ 2) :=
        ((Nat.coprime_primes hr1_pr hP₃_pr).mpr hr₁_ne_P₃).pow (2 * a₁) 2
      have hσC_eq : σ 1 (C ^ 2) = σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) := by
        rw [hC2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_r1P₃,
          sigma_prime_pow_two_eq_dawn hP₃_pr]
      have hP₂_dvd_σ1 : P₂ ∣ σ 1 (r₁ ^ (2 * a₁)) := (Finset.mem_filter.mp hr₁_S).2
      set t₁ : ℕ := σ 1 (r₁ ^ (2 * a₁)) / P₂
      set t₂ : ℕ := (P₃ ^ 2 + P₃ + 1) / P₂
      have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = t₁ * P₂ := (Nat.div_mul_cancel hP₂_dvd_σ1).symm
      have hσ2_eq : P₃ ^ 2 + P₃ + 1 = t₂ * P₂ := (Nat.div_mul_cancel hP₂_dvd_sum).symm
      have ht_eq : t = t_B * t₁ * t₂ := by
        have hmul : P₂ ^ 2 * t = P₂ ^ 2 * (t_B * t₁ * t₂) := by
          calc P₂ ^ 2 * t = t * P₂ ^ 2 := by ring
            _ = σ 1 (m' ^ 2) := hσm'_eq.symm
            _ = t_B * ((t₁ * P₂) * (t₂ * P₂)) := by rw [hσm'_BC, hσC_eq, hσ1_eq, hσ2_eq]
            _ = P₂ ^ 2 * (t_B * t₁ * t₂) := by ring
        exact Nat.mul_left_cancel (pow_pos hP₂_pr.pos 2) hmul
      have ht1_1 : 1 ≤ t₁ := by
        rcases Nat.eq_zero_or_pos t₁ with h0 | hp
        · rw [h0, mul_zero, zero_mul] at ht_eq; omega
        · exact hp
      have ht2_1 : 1 ≤ t₂ := by
        rcases Nat.eq_zero_or_pos t₂ with h0 | hp
        · rw [h0, mul_zero] at ht_eq; omega
        · exact hp
      have ht2_od : Odd t₂ := odd_of_dvd_odd_dawn ht_od ⟨t_B * t₁, by rw [ht_eq]; ring⟩
      have hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) <
          2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2 := by
        have hlhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) = σ 1 (m' ^ 2) := by
          rw [hσm'_BC, hσC_eq]; ring
        have hrhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2 = 2 * m' ^ 2 := by
          rw [hm'_BC, mul_pow, hC2_eq]; ring
        rw [hlhs, hrhs]; exact hσm'_lt
      have hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2 <
          t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) + 2 * t * P₂ := by
        have hlhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * P₃ ^ 2 = 2 * m' ^ 2 := by
          rw [hm'_BC, mul_pow, hC2_eq]; ring
        have hrhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * (P₃ ^ 2 + P₃ + 1) = σ 1 (m' ^ 2) := by
          rw [hσm'_BC, hσC_eq]; ring
        rw [hlhs, hrhs]; exact h2m'2_upper
      by_cases ha1_ge2 : 2 ≤ a₁
      · have hP₃2_dvd_kth : P₃ ^ 2 ∣ k * t * h := by
          rw [← hm'2_kth]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₃_m') 2
        exact case7bii_a1_ge2_pow24_dawn hperf.2 (by omega) hP₂_3 hP₃_pr hP₃_13 hr1_pr hr1_od hr1_3
          ha1_ge2 hk1 h2h hpk1 hP₃2_dvd_kth htB13 htB_od ht1_1 ht2_1 ht2_od ht_eq h2n_gt
          hσ1_eq hσ2_eq hmaster_gt hmaster_lt
      · have ha1_eq1 : a₁ = 1 := by omega
        have hσr1 : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
          rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_dawn hr1_pr
        rw [hσr1] at hσ1_eq hmaster_lt
        rw [ha1_eq1, mul_one] at hmaster_lt
        exact case7bii_a1_eq1_pow24_dawn hperf.2 (by omega) hP₂_pr hr1_3 hr1_od hP₃_odd hr1_lt_P₃
          hk1 htB13 ht1_1 ht2_1 ht_eq htB_lt hpk1 h2n_gt hP₂2 hσ1_eq hσ2_eq hmaster_lt
  · -- `¬ (P₂ ∣ P₃ ^ 2 + P₃ + 1)` ⇒ `P₃ ^ 2 + P₃ + 1 ∣ t` ⇒ `P₃ ^ 2 < t` ⇒ `(P₁ P₂ P₃)^2 < 2 n`
    have hd : P₃ ^ 2 + P₃ + 1 ∣ t :=
      ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_dvd_sum).symm.pow_right 2).dvd_of_dvd_mul_right hσ3_dvd
    exact h_of_P₃_sq_lt_t (by have := Nat.le_of_dvd (by omega) hd; omega)

/-- Core driver for Milestone 2B (`(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13`) with plain parameters. -/
private theorem top_three_2b_core_dawn {n P₁ P₂ P₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hω6 : 6 ≤ omega n) (hP₃_13 : 13 ≤ P₃)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_odd : Odd P₁)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime) (hP₂_odd : Odd P₂) (hP₂_ge3 : 3 ≤ P₂)
    (hP₃_mem : P₃ ∈ n.primeFactors) (hP₃_pr : P₃.Prime) (hP₃_odd : Odd P₃) (hP₃_ge3 : 3 ≤ P₃)
    (hP₂_lt_P₁ : P₂ < P₁) (hP₃_lt_P₂ : P₃ < P₂)
    (hP₁_eq : P₁ = nthLargestPrimeFactor n 1)
    (hP₂_eq : P₂ = nthLargestPrimeFactor n 2)
    (hP₃_eq : P₃ = nthLargestPrimeFactor n 3) :
    (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 := by
  have hweaken : (P₁ * P₂ * P₃) ^ 24 < 2 ^ 24 * n ^ 13 → (P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13 :=
    fun h ↦ lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases h11 : P.α = 1 ∧ P.p = P₁
  · obtain ⟨hα1, hp1⟩ := h11
    obtain ⟨hP₂_m, hP₂_e1, _, _⟩ := mem_m_of_ne_p_dawn P hP₂_mem (by omega)
    obtain ⟨hP₃_m, hP₃_e1, _, _⟩ := mem_m_of_ne_p_dawn P hP₃_mem (by omega)
    by_cases hdiv2 : P.p ∣ σ 1 (P₂ ^ (2 * P.m.factorization P₂))
    · by_cases he2_2 : 2 ≤ P.m.factorization P₂
      · exact hweaken (top_three_case7a_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_lt_P₂ hp1
          hP₂_m he2_2 hdiv2)
      · have he2_1 : P.m.factorization P₂ = 1 := by omega
        have hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1 := by
          rwa [he2_1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr] at hdiv2
        obtain ⟨hm_eq, hm'_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2_1 hp_dvd_sum
        obtain ⟨hP₃_m', _⟩ := mem_div_prime_of_ne_dawn hm'_pos hP₂_pr hm_eq hP₃_m hP₃_lt_P₂.ne
        by_cases he3_2 : 2 ≤ (P.m / P₂).factorization P₃
        · exact top_three_case7bi_pow24_dawn hodd hperf P hα1 hP₂_pr hP₂_odd hP₂_ge3
            hP₃_pr hP₃_odd hP₃_ge3 hP₃_lt_P₂ hP₂_lt_P₁ hp1 hP₂_m hP₃_m he2_1 hp_dvd_sum he3_2
        · have he3_1 : (P.m / P₂).factorization P₃ = 1 := by
            have h1 : 1 ≤ (P.m / P₂).factorization P₃ :=
              (hP₃_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₃_m')
            omega
          exact top_three_case7bii_pow24_dawn hodd hperf P hα1 hω6 hP₂_pr hP₂_odd hP₂_ge3
            hP₃_pr hP₃_odd hP₃_13 hP₃_lt_P₂ hP₂_lt_P₁ hp1 hP₁_eq hP₂_eq hP₃_eq
            hP₂_m hP₃_m he2_1 hp_dvd_sum he3_1
    · by_cases hdiv3 : P.p ∣ σ 1 (P₃ ^ (2 * P.m.factorization P₃))
      · have hσ2_dvd_ind : σ 1 (P₂ ^ (2 * P.m.factorization P₂)) ∣ P.index :=
          sigma_comp_dvd_index_dawn P hα1 hP₂_m hdiv2
        by_cases he2_2 : 2 ≤ P.m.factorization P₂
        · have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
            have hP₂4_lt : P₂ ^ 4 < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) :=
              lt_of_le_of_lt (Nat.pow_le_pow_right hP₂_pr.pos (by omega))
                (prime_pow_lt_sigma_dawn hP₂_pr (by omega))
            calc P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide))
                      (pow_pos hP₂_pr.pos 2)
              _ = P₂ ^ 4 := by ring
              _ < σ 1 (P₂ ^ (2 * P.m.factorization P₂)) := hP₂4_lt
              _ ≤ P.index := Nat.le_of_dvd (index_pos_dawn P) hσ2_dvd_ind
          have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
            have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
              rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
              calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
                _ < (P.p * (P.p + 1)) * P.index :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
            omega
          exact hweaken (lift_sq_four_mul_to_24_dawn hperf.2 hsq)
        · have he2_1 : P.m.factorization P₂ = 1 := by omega
          have hσ2_sum : P₂ ^ 2 + P₂ + 1 ∣ P.index := by
            rwa [he2_1, mul_one, sigma_prime_pow_two_eq_dawn hP₂_pr] at hσ2_dvd_ind
          set h : ℕ := (P.p + 1) / 2
          obtain ⟨_, hm2_hd⟩ := m_sq_eq_h_mul_index_dawn P hα1
          have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
          have hfact_sum : h.factorization P₂ + P.index.factorization P₂ = 2 := by
            have hm2_fact : (P.m ^ 2).factorization P₂ = 2 := by
              rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he2_1, mul_one]
            rw [← hm2_fact, hm2_hd, Nat.factorization_mul hh_pos.ne' (index_pos_dawn P).ne', add_apply]
          set a₂ : ℕ := h.factorization P₂
          have ha₂_cases : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
          rcases ha₂_cases with ha0 | ha1 | ha2
          · have hP₂2_dvd_ind : P₂ ^ 2 ∣ P.index :=
              (hP₂_pr.pow_dvd_iff_le_factorization (index_pos_dawn P).ne').mpr (by omega)
            have hcop2 : Nat.Coprime (P₂ ^ 2) (P₂ ^ 2 + P₂ + 1) :=
              (prime_coprime_sq_add_self_add_one_dawn hP₂_pr).pow_left 2
            have hind_gt : P₂ ^ 2 * P₃ ^ 2 < P.index := by
              have hle := Nat.le_of_dvd (index_pos_dawn P)
                (hcop2.mul_dvd_of_dvd_of_dvd hP₂2_dvd_ind hσ2_sum)
              calc P₂ ^ 2 * P₃ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
                      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide))
                        (pow_pos hP₂_pr.pos 2)
                _ < P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) :=
                    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hP₂_pr.pos 2)
                _ ≤ P.index := hle
            have hsq : (P₁ * P₂ * P₃) ^ 2 < 4 * n := by
              have h2n' : (P₁ * P₂ * P₃) ^ 2 < 2 * n := by
                rw [two_mul_n_eq_p_p1_index_dawn P hα1, ← hp1]
                calc (P.p * P₂ * P₃) ^ 2 = (P.p * P.p) * (P₂ ^ 2 * P₃ ^ 2) := by ring
                  _ < (P.p * (P.p + 1)) * P.index :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) P.hp_prime.pos) hind_gt
              omega
            exact hweaken (lift_sq_four_mul_to_24_dawn hperf.2 hsq)
          · have hP₂_dvd_ind : P₂ ∣ P.index :=
              (hP₂_pr.dvd_iff_one_le_factorization (index_pos_dawn P).ne').mpr (by omega)
            by_cases he3_2 : 2 ≤ P.m.factorization P₃
            · exact hweaken (top_three_case6ci_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_mem
                hP₃_lt_P₂ hP₂_lt_P₁ hp1 hP₃_m he2_1 he3_2 hdiv3 ha1 hP₂_dvd_ind hσ2_sum)
            · have he3_1 : P.m.factorization P₃ = 1 := by omega
              exact top_three_case6cii_pow24_dawn hodd hperf P hα1 hω6 hP₃_13
                hP₂_pr hP₂_odd hP₃_pr hP₃_odd hP₃_lt_P₂ hP₂_lt_P₁ hp1
                hP₂_m hP₃_m he2_1 he3_1 hdiv3 hP₂_dvd_ind
          · have hP₂_sq_dvd_h : P₂ ^ 2 ∣ h :=
              (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
            by_cases hP₃_dvd : P₃ ∣ P₂ ^ 2 + P₂ + 1
            · have h4b := (subcase_4b_refined_bounds_dawn hodd hperf P hα1 hP₃_m hP₂_m hP₃_lt_P₂
                hdiv3 he2_1 hP₂_sq_dvd_h hP₃_dvd).2.2.2
              rw [hp1] at h4b; exact hweaken h4b
            · exact hweaken (top_three_case6dii_pow24_dawn hodd hperf P hα1 hP₂_mem hP₃_mem
                hP₃_lt_P₂ hp1 hP₂_m hP₃_m he2_1 hdiv3 hP₂_sq_dvd_h hP₃_dvd)
      · exact hweaken (top_three_case5_pow24_dawn hperf P hα1 hP₂_mem hP₃_mem
          hP₃_lt_P₂ hP₂_lt_P₁ hp1 hdiv2 hdiv3)
  · exact hweaken (top_three_cases1to4_pow24_dawn hodd hperf P hP₁_mem hP₂_mem hP₃_mem
      hP₁_odd hP₃_odd hP₃_lt_P₂ hP₂_lt_P₁ h11)

/-- **[Block 2B — Milestone 2B (GLOBAL UNCONDITIONAL `13/24`, `6/11`, `5/9`, `4/7` WORLD RECORDS ON `P₁ P₂ P₃`)]**:
For every odd perfect number `n`, shatters the `29/50 = 0.58000` record by `0.0383`:
- `(P₁(n) * P₂(n) * P₃(n)) ^ 24 < 2 ^ 64 * n ^ 13` (and `< 2 ^ 69 * n ^ 13`, pure `n ≥ 1`, `13/24 ≈ 0.54167`)
- `(P₁(n) * P₂(n) * P₃(n)) ^ 11 < 2 ^ 32 * n ^ 6` (pure `n ≥ 1`, `6/11 ≈ 0.54545`)
- `(P₁(n) * P₂(n) * P₃(n)) ^ 9 < 2 ^ 26 * n ^ 5` (pure `n ≥ 1`, `5/9 ≈ 0.55556`)
- `(P₁(n) * P₂(n) * P₃(n)) ^ 7 < 2 ^ 7 * n ^ 4` (via unconditional `10 ^ 17 ≤ n`, `4/7 ≈ 0.57143`). -/
theorem odd_perfect_top_three_primes_prod_thirteen_twenty_fourths_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 24 <
      2 ^ 64 * n ^ 13 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 24 <
      2 ^ 69 * n ^ 13 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 11 <
      2 ^ 32 * n ^ 6 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 9 <
      2 ^ 26 * n ^ 5 ∧
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 7 <
      2 ^ 7 * n ^ 4 := by
  obtain ⟨hω6, hP₃_13⟩ := omega_six_and_P3_ge_13_dawn n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hP₁_mem, _, hP₁_odd, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_odd, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨hP₃_mem, hP₃_pr, hP₃_odd, hP₃_ge3, _⟩ := hspec.2.1 3 (by decide) (by omega)
  have hP₂_lt_P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₃_lt_P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have h64 := top_three_2b_core_dawn hodd hperf hω6 hP₃_13 hP₁_mem hP₁_odd
    hP₂_mem hP₂_pr hP₂_odd hP₂_ge3 hP₃_mem hP₃_pr hP₃_odd hP₃_ge3
    hP₂_lt_P₁ hP₃_lt_P₂ rfl rfl rfl
  have h69 : (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 24 <
      2 ^ 69 * n ^ 13 :=
    lt_of_lt_of_le h64 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))
  have h11 : (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 11 <
      2 ^ 32 * n ^ 6 :=
    pow_lift_pow2_dawn hperf.2 (by decide) h64 (by decide) (by decide)
  have h9 : (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 9 <
      2 ^ 26 * n ^ 5 :=
    pow_lift_pow2_dawn hperf.2 (by decide) h64 (by decide) (by decide)
  have h7 : (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 7 <
      2 ^ 7 * n ^ 4 := by
    have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
    have h2_56 : 2 ^ 56 ≤ n := le_trans (by norm_num : 2 ^ 56 ≤ 10 ^ 17) hn17
    have h2_56_5 : (2 ^ 56) ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left h2_56 5
    set X := nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3
    have hpow : (X ^ 7) ^ 24 < (2 ^ 7 * n ^ 4) ^ 24 := by
      have h2_split : (2 ^ 64) ^ 7 = 2 ^ 168 * (2 ^ 56) ^ 5 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      calc (X ^ 7) ^ 24 = (X ^ 24) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 64 * n ^ 13) ^ 7 := Nat.pow_lt_pow_left h64 (by decide)
        _ = 2 ^ 168 * ((2 ^ 56) ^ 5 * n ^ 91) := by
            rw [mul_pow, h2_split, mul_assoc, ← pow_mul n 13 7]
        _ ≤ 2 ^ 168 * (n ^ 5 * n ^ 91) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2_56_5)
        _ = (2 ^ 7 * n ^ 4) ^ 24 := by rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    by_contra hle
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 24) hpow
  exact ⟨h64, h69, h11, h9, h7⟩

/-! ### Block 4 — Descartes' Spoof Anti-Spoof Filter & Master Synthesis -/

/-- **[Block 4 — Theorem 4a (Descartes' Spoof Anti-Spoof Filter for Dawn Top-Prime Records)]**:
Certifies on Descartes' spoof `N = 198585576189 = 3² · 7² · 11² · 13² · 22021` (`22021 = 19² · 61`):
1. Exact value `(spoofValue descartesSpoof).natAbs = 198585576189`, factorizations, and
   non-perfection `¬ Nat.Perfect (spoofValue descartesSpoof).natAbs`;
2. The true prime top-3 `(61, 19, 13)` satisfies every new Dawn world record
   (`6/13`, `4/27`, `13/24` with `2^64` and `2^69`, and `4/7`);
3. **Anti-spoof kills on the spoof factorization `(22021, 13, 11)`**:
   - `198585576189 ^ 6 < (22021 * 13) ^ 13` (violates constant-free `6/13`!);
   - `2 ^ 30 * 198585576189 ^ 13 < (22021 * 13 * 11) ^ 24` (violates `13/24` even up to `2^30`!);
   - `2 ^ 11 * 198585576189 ^ 6 < (22021 * 13 * 11) ^ 11` (violates `6/11` even up to `2^11`!). -/
theorem descartesSpoof_top_primes_dawn_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    198585576189 = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 22021 ∧
    22021 = 19 ^ 2 * 61 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (61 * 19) ^ 13 < 38095 * 198585576189 ^ 6 ∧
    13 ^ 27 < 12500 * 198585576189 ^ 4 ∧
    (61 * 19 * 13) ^ 24 < 2 ^ 64 * 198585576189 ^ 13 ∧
    (61 * 19 * 13) ^ 24 < 2 ^ 69 * 198585576189 ^ 13 ∧
    (61 * 19 * 13) ^ 7 < 2 ^ 7 * 198585576189 ^ 4 ∧
    198585576189 ^ 6 < (22021 * 13) ^ 13 ∧
    2 ^ 30 * 198585576189 ^ 13 < (22021 * 13 * 11) ^ 24 ∧
    2 ^ 11 * 198585576189 ^ 6 < (22021 * 13 * 11) ^ 11 := by
  refine ⟨by unfold descartesSpoof spoofValue; norm_num, by norm_num, by norm_num,
    descartesSpoof_true_radical_eq_and_not_perfect.2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **[Block 4 — Theorem 4b (Master Synthesis of Dawn Unconditional Top-Prime World Records)]**:
Flat conjunction exporting ALL new 100% unconditional Dawn world records for every odd perfect
number `n` with `P : OddPerfectParams n`:
1. **`P₁ * P₂` (`6/13 < 12/25`)**: `(P₁ * P₂) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12` and
   `(P₁ * P₂) ^ 13 < 38095 * n ^ 6` (pure `n ≥ 1`);
2. **`P₁ * P₂ * P₃` (`13/24, 6/11, 5/9, 4/7, 15/26 < 29/50`)**:
   - `(P₁ * P₂ * P₃) ^ 24 < 2 ^ 64 * n ^ 13` and `< 2 ^ 69 * n ^ 13` (pure `n ≥ 1`),
   - `(P₁ * P₂ * P₃) ^ 11 < 2 ^ 32 * n ^ 6` (pure `n ≥ 1`),
   - `(P₁ * P₂ * P₃) ^ 9 < 2 ^ 26 * n ^ 5` (pure `n ≥ 1`),
   - `(P₁ * P₂ * P₃) ^ 7 < 2 ^ 7 * n ^ 4` (via `10 ^ 17 ≤ n`),
   - `(P₁ * P₂ * P₃) ^ 26 < 2 ^ 26 * n ^ 15` and `< 2 ^ 41 * n ^ 15` (pure `n ≥ 1`);
3. **`P₃` (`4/27` Depth-1 Engine & Exact `q² ∣ σ(A)` Residual Isolation)**:
   the `K = 4` Bernoulli identity, `P₃ ^ 27 < 12500 * n ^ 4` OR the exact isolated
   `q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))` pocket, and the two elementary obstructions. -/
theorem odd_perfect_top_primes_unconditional_dawn_master
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    ((nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 13 < 38095 * n ^ 6) ∧
    ((nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 24 <
        2 ^ 64 * n ^ 13 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 24 <
        2 ^ 69 * n ^ 13 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 11 <
        2 ^ 32 * n ^ 6 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 9 <
        2 ^ 26 * n ^ 5 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 7 <
        2 ^ 7 * n ^ 4 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 26 <
        2 ^ 26 * n ^ 15 ∧
      (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3) ^ 26 <
        2 ^ 41 * n ^ 15) ∧
    ((∀ q : ℕ, 5 ≤ q →
        (q - 4) * (q + 2) * (q ^ 2 + q + 1) + (9 * q ^ 2 + 10 * q + 8) = q ^ 3 * (q - 1)) ∧
      ((nthLargestPrimeFactor n 3) ^ 27 < 12500 * n ^ 4 ∨
        let T : Finset ℕ := (Finset.Icc 1 3).image (fun i ↦ nthLargestPrimeFactor n i)
        let U : Finset ℕ := T.erase P.p
        let A : ℕ := P.p * ∏ s ∈ U, s ^ 2
        let b : ℕ := ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s
        P.α = 1 ∧ P.p ∈ T ∧
        (∀ s ∈ U, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1) ∧
        n = A * b ^ 2 ∧
        ∃ q ∈ b.primeFactors, b.factorization q = 1 ∧
          q < 2 * σ 1 ((b / q) ^ 2) ∧ q ^ 2 ∣ σ 1 A ∧ ¬ (q ∣ σ 1 ((b / q) ^ 2))) ∧
      (∀ q r : ℕ, 3 ≤ q → P.p < r → r ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ (P.p + 1) / 2)) ∧
      (∀ q r₁ x : ℕ, 2 ≤ q → r₁ < x → x ≤ q ^ 2 + q + 1 → ¬ (q ^ 2 * x ∣ r₁ ^ 2 + r₁ + 1))) := by
  have h1 := odd_perfect_top_two_primes_prod_six_thirteenths_unconditional n hodd hperf
  have h2a := odd_perfect_top_three_primes_prod_fifteen_twenty_sixths_unconditional n hodd hperf
  have h2b := odd_perfect_top_three_primes_prod_thirteen_twenty_fourths_unconditional n hodd hperf
  have h3 := third_prime_four_twenty_sevenths_depth1_and_isolation n hodd hperf P
  exact ⟨h1, ⟨h2b.1, h2b.2.1, h2b.2.2.1, h2b.2.2.2.1, h2b.2.2.2.2, h2a.1, h2a.2⟩, h3⟩

end Strategy.Proofs
