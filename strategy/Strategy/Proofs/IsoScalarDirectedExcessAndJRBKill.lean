module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Assumptions.Helpers
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AsymmetricScaleBipartiteJRBKill
public import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Front 1 (Conditional Core) — Directed In-Degree Excess, Arbitrary-Valuation `ABC` + Rank-2 `JRB`, & Scale-Free 2-Core Kill

Conditional formalization under `Assumptions.ABCConjectureStmt` and fixed-rank
`Assumptions.JointRadicalBoundStmt` (zero `sorry`, zero `axiom`, zero new global `instance`):

1. **Block 1 — Exact Directed & Bipartite Radical Compression (Pure `ℕ`)**:
   `directed_indegree_radical_compression` and internal `bipartite_excess_radical_compression`.
2. **Block 2 — Zero-`Poly` Arbitrary-Valuation Cap (`ABCConjectureStmt` only)**:
   `iso_scalar_sigma_valuation_le_two_of_abc` (`b < 2 * a`, `r ^ 3 ∣ σ 1 (q ^ (2 * e_A))`).
3. **Block 3 — Weighted Bipartite Excess & Rank-2 Shared-Square Kill (`JointRadicalBoundStmt`)**:
   `isoscalar_bipartite_excess_kill_of_jrb` (allowing iso-scalar `b ≥ a`, e.g. `K_{2,3}`) and
   `iso_scalar_shared_square_kill_of_jrb_rank2` (`k = 2, d 0 = 4, W_ex = 3, 2 * b < 3 * a`).
4. **Block 4 — Full Arbitrary-Valuation Kill of the Canonical `(6, 10)` Monster**:
   `opn_isoscalar_asymmetric_exp_bipartite_kill_of_abc_jrb` (all `e_A < e_B`,
   `|A_leak| + 2 * e_A + 1 < 2 * e_B`, uniformly in `ω(n) → ∞`).
5. **Block 5 — Scale-Free Directed 2-Core & Wide-Band Directed Excess Kill**:
   `directed_two_core_scale_free_kill_of_jrb` (zero scale band) and
   `directed_excess_wide_band_kill_of_jrb` (wide band `q i ≤ q j₀ ^ M`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Block 1 — Exact Directed & Bipartite Radical Compression (Pure `ℕ`) -/

private theorem nat_prod_dvd_of_pairwise_coprime_is {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ S, f i ∣ M) : (∏ i ∈ S, f i) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (Nat.Coprime.prod_right fun i hi ↦ hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

private theorem radical_dvd_of_prime_dvd_is {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M := by
  have hself : radical M ∣ M := nat_prod_dvd_of_pairwise_coprime_is M.primeFactors id M
    (fun _ hp _ hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    (fun _ hp ↦ Nat.dvd_of_mem_primeFactors hp)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans hself

private theorem prod_b_lt_prod_c_is {k : ℕ} (hk : 0 < k) (r e : Fin k → ℕ)
    (hr : ∀ i, (r i).Prime) :
    0 < (∏ i : Fin k, (r i - 1) * σ 1 ((r i) ^ (2 * e i))) ∧
    (∏ i : Fin k, (r i - 1) * σ 1 ((r i) ^ (2 * e i))) < ∏ i : Fin k, (r i) ^ (2 * e i + 1) := by
  let b : Fin k → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
  let c : Fin k → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
  have hb_pos : ∀ i, 0 < b i := fun i ↦ (sigma_triple_valid (hr i) (e i)).2.1
  have hbc : ∀ i, b i < c i := fun i ↦ by
    have h := (sigma_triple_valid (hr i) (e i)).2.2.1; change 1 + b i = c i at h; omega
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨Finset.prod_pos fun i _ ↦ hb_pos i, ?_⟩
  calc
    ∏ i : Fin k, b i = b i₀ * ∏ j ∈ Finset.univ.erase i₀, b j :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀)).symm
    _ < c i₀ * ∏ j ∈ Finset.univ.erase i₀, b j :=
      Nat.mul_lt_mul_of_pos_right (hbc i₀) (Finset.prod_pos fun j _ ↦ hb_pos j)
    _ ≤ c i₀ * ∏ j ∈ Finset.univ.erase i₀, c j :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod fun j _ ↦ (hbc j).le)
    _ = ∏ i : Fin k, c i := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)

/-- **Exact Directed In-Degree Radical Compression (Pure `ℕ`)**:
for `0 < k`, injective primes `q : Fin k → ℕ`, and `∀ j, (q j) ^ (d j) ∣ ∏ i, b i`
(valid even when `d j = 0`), we have
`radical (∏ i, 1 * b i * c i) * (∏ j, (q j) ^ (d j)) < (∏ j, q j) * (∏ i, c i)`. -/
theorem directed_indegree_radical_compression {k : ℕ} (hk : 0 < k)
    (q e d : Fin k → ℕ) (hq_inj : Function.Injective q) (hq_prime : ∀ j, (q j).Prime)
    (hdvd : ∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) :
    let b : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
    radical (∏ i : Fin k, 1 * b i * c i) * (∏ j : Fin k, (q j) ^ (d j)) <
      (∏ j : Fin k, q j) * (∏ i : Fin k, c i) := by
  intro b c
  let Q₁ := ∏ j : Fin k, q j; let Qd := ∏ j : Fin k, (q j) ^ (d j)
  let B := ∏ i : Fin k, b i; let C := ∏ i : Fin k, c i
  have ⟨hB_pos, hB_lt_C⟩ := prod_b_lt_prod_c_is hk q e hq_prime
  have hQ₁_pos : 0 < Q₁ := Finset.prod_pos fun j _ ↦ (hq_prime j).pos
  have hQd_dvd_B : Qd ∣ B := nat_prod_dvd_of_pairwise_coprime_is Finset.univ
    (fun j ↦ (q j) ^ (d j)) B
    (fun j₁ _ j₂ _ hne ↦
      ((Nat.coprime_primes (hq_prime j₁) (hq_prime j₂)).mpr (fun h ↦ hne (hq_inj h))).pow _ _)
    (fun j _ ↦ hdvd j)
  obtain ⟨T, hT⟩ := hQd_dvd_B
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_left (by rw [← hT]; exact hB_pos)
  have hrad_dvd : radical (∏ i : Fin k, 1 * b i * c i) ∣ Q₁ * T := by
    refine radical_dvd_of_prime_dvd_is (Nat.mul_pos hQ₁_pos hT_pos) fun p hp hpM ↦ ?_
    rw [show (∏ i : Fin k, 1 * b i * c i) = B * C by
      simp only [one_mul, Finset.prod_mul_distrib, B, C]] at hpM
    rcases hp.dvd_mul.mp hpM with hpB | hpC
    · rw [hT] at hpB
      rcases hp.dvd_mul.mp hpB with hpQd | hpT
      · obtain ⟨j, _, hpj⟩ := hp.prime.exists_mem_finset_dvd hpQd
        exact dvd_mul_of_dvd_left
          ((hp.dvd_of_dvd_pow hpj).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ j))) T
      · exact dvd_mul_of_dvd_right hpT Q₁
    · obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpC
      exact dvd_mul_of_dvd_left
        ((hp.dvd_of_dvd_pow hpi).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i))) T
  calc
    radical (∏ i : Fin k, 1 * b i * c i) * Qd
        ≤ (Q₁ * T) * Qd := Nat.mul_le_mul_right Qd (Nat.le_of_dvd (Nat.mul_pos hQ₁_pos hT_pos) hrad_dvd)
    _ = Q₁ * B := by rw [hT]; ring
    _ < Q₁ * C := Nat.mul_lt_mul_of_pos_left hB_lt_C hQ₁_pos

private theorem bipartite_excess_radical_compression {k s : ℕ} (hk : 0 < k)
    (r e : Fin k → ℕ) (hr : ∀ i, (r i).Prime)
    (q d : Fin s → ℕ) (hq_inj : Function.Injective q) (hq_prime : ∀ j, (q j).Prime)
    (hd : ∀ j, 1 ≤ d j)
    (hdvd : ∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (r i - 1) * σ 1 ((r i) ^ (2 * e i))) :
    let b : Fin k → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
    radical (∏ i : Fin k, 1 * b i * c i) * (∏ j : Fin s, (q j) ^ (d j - 1)) <
      (∏ i : Fin k, r i) * (∏ i : Fin k, c i) := by
  intro b c
  let R := ∏ i : Fin k, r i; let Q₁ := ∏ j : Fin s, q j
  let Qex := ∏ j : Fin s, (q j) ^ (d j - 1); let Qd := ∏ j : Fin s, (q j) ^ (d j)
  let B := ∏ i : Fin k, b i; let C := ∏ i : Fin k, c i
  have ⟨hB_pos, hB_lt_C⟩ := prod_b_lt_prod_c_is hk r e hr
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ (hr i).pos
  have hQ₁_pos : 0 < Q₁ := Finset.prod_pos fun j _ ↦ (hq_prime j).pos
  have hQ_split : Q₁ * Qex = Qd := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← pow_succ', Nat.sub_add_cancel (hd j)]
  have hQd_dvd_B : Qd ∣ B := nat_prod_dvd_of_pairwise_coprime_is Finset.univ
    (fun j ↦ (q j) ^ (d j)) B
    (fun j₁ _ j₂ _ hne ↦
      ((Nat.coprime_primes (hq_prime j₁) (hq_prime j₂)).mpr (fun h ↦ hne (hq_inj h))).pow _ _)
    (fun j _ ↦ hdvd j)
  obtain ⟨T, hT⟩ := hQd_dvd_B
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_left (by rw [← hT]; exact hB_pos)
  have hM_pos : 0 < R * Q₁ * T := Nat.mul_pos (Nat.mul_pos hR_pos hQ₁_pos) hT_pos
  have hrad_dvd : radical (∏ i : Fin k, 1 * b i * c i) ∣ R * Q₁ * T := by
    refine radical_dvd_of_prime_dvd_is hM_pos fun p hp hpM ↦ ?_
    rw [show (∏ i : Fin k, 1 * b i * c i) = B * C by
      simp only [one_mul, Finset.prod_mul_distrib, B, C]] at hpM
    rcases hp.dvd_mul.mp hpM with hpB | hpC
    · rw [hT] at hpB
      rcases hp.dvd_mul.mp hpB with hpQd | hpT
      · obtain ⟨j, _, hpj⟩ := hp.prime.exists_mem_finset_dvd hpQd
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          ((hp.dvd_of_dvd_pow hpj).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ j))) R) T
      · exact dvd_mul_of_dvd_right hpT (R * Q₁)
    · obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpC
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((hp.dvd_of_dvd_pow hpi).trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i))) Q₁) T
  have hmul_lt : Q₁ * (radical (∏ i : Fin k, 1 * b i * c i) * Qex) < Q₁ * (R * C) := calc
    Q₁ * (radical (∏ i : Fin k, 1 * b i * c i) * Qex)
        = radical (∏ i : Fin k, 1 * b i * c i) * Qd := by rw [← hQ_split]; ring
    _ ≤ (R * Q₁ * T) * Qd := Nat.mul_le_mul_right Qd (Nat.le_of_dvd hM_pos hrad_dvd)
    _ = Q₁ * (R * B) := by rw [hT]; ring
    _ < Q₁ * (R * C) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hB_lt_C hR_pos) hQ₁_pos
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem le_pow_two_mul_of_rpow_half_le {x C : ℝ} {Δ m : ℕ}
    (hx1 : 1 ≤ x) (hΔ : 1 ≤ Δ) (hle : x ^ ((Δ : ℝ) / 2) ≤ C ^ m) : x ≤ C ^ (2 * m) := by
  have hx0 : 0 ≤ x := by linarith
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) hle 2
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0,
    show ((Δ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (Δ : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← pow_mul, show m * 2 = 2 * m by ring] at hsq
  exact (le_self_pow₀ hx1 (Nat.one_le_iff_ne_zero.mp hΔ)).trans hsq

/-! ### Block 2 — Zero-`Poly` Arbitrary-Valuation Cap (`ABCConjectureStmt` Only) -/

/-- **Theorem 2A (Zero-`Poly` Cubic Valuation Kill under `ABCConjectureStmt`)**:
for `1 ≤ e_A`, `1 ≤ a`, `1 ≤ b`, `b < 2 * a`, there exists `M > 0` such that for all primes
`q, r` with `q ^ a ≤ r ^ b` and `r ^ 3 ∣ σ 1 (q ^ (2 * e_A))`, we have `(r : ℝ) ≤ M`. -/
theorem iso_scalar_sigma_valuation_le_two_of_abc (hABC : ABCConjectureStmt)
    (e_A a b : ℕ) (_heA : 1 ≤ e_A) (_ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b < 2 * a) :
    ∃ M : ℝ, 0 < M ∧
      ∀ q r : ℕ, q.Prime → r.Prime → q ^ a ≤ r ^ b → r ^ 3 ∣ σ 1 (q ^ (2 * e_A)) →
        (r : ℝ) ≤ M := by
  let Δ := 2 * a - b; have hΔ : 1 ≤ Δ := by omega
  let ε : ℝ := (Δ : ℝ) / (2 * (b : ℝ) * ((2 * e_A + 2 : ℕ) : ℝ))
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨K, hK_pos, hK⟩ := hABC ε hε_pos
  refine ⟨K ^ (2 * a), pow_pos hK_pos _, fun q r hq hr hscale hdvd ↦ ?_⟩
  let y := (q - 1) * σ 1 (q ^ (2 * e_A)); let z := q ^ (2 * e_A + 1)
  have hval := sigma_triple_valid hq e_A
  have habc : (z : ℝ) < K * (radical (1 * y * z) : ℝ) ^ (1 + ε) :=
    hK 1 y z hval.1 hval.2.1 hval.2.2.1 hval.2.2.2
  have hcomp_nat : radical (1 * y * z) * r ^ 2 < q ^ (2 * e_A + 2) := by
    have hc := bipartite_excess_radical_compression (k := 1) (s := 1) Nat.one_pos
      (fun _ ↦ q) (fun _ ↦ e_A) (fun _ ↦ hq) (fun _ ↦ r) (fun _ ↦ 3)
      (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hr) (fun _ ↦ by decide)
      (fun _ ↦ by simpa only [Fin.prod_univ_one] using dvd_mul_of_dvd_right hdvd (q - 1))
    simpa only [Fin.prod_univ_one, y, z, show q * q ^ (2 * e_A + 1) = q ^ (2 * e_A + 2) by
      rw [← pow_succ']] using hc
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.one_le
  have hr2_le : (r : ℝ) ^ 2 ≤ ((r : ℝ) ^ 2) ^ (1 + ε) := by
    calc (r : ℝ) ^ 2 = ((r : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((r : ℝ) ^ 2) ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  have hcomp_r : (radical (1 * y * z) : ℝ) * (r : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * e_A + 2) := by
    exact_mod_cast hcomp_nat.le
  have hstep1 : (r : ℝ) ^ 2 * (q : ℝ) ^ (2 * e_A + 1) ≤
      K * (q : ℝ) ^ (((2 * e_A + 2 : ℕ) : ℝ) * (1 + ε)) := by
    calc
      (r : ℝ) ^ 2 * (q : ℝ) ^ (2 * e_A + 1)
          ≤ ((r : ℝ) ^ 2) ^ (1 + ε) * (z : ℝ) := by
            simpa only [z, Nat.cast_pow] using
              mul_le_mul_of_nonneg_right hr2_le (pow_nonneg hq_rpos.le _)
      _ ≤ ((r : ℝ) ^ 2) ^ (1 + ε) * (K * (radical (1 * y * z) : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left habc.le (Real.rpow_nonneg (sq_nonneg _) _)
      _ = K * ((radical (1 * y * z) : ℝ) * (r : ℝ) ^ 2) ^ (1 + ε) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _)]; ring
      _ ≤ K * ((q : ℝ) ^ (2 * e_A + 2)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcomp_r (by linarith)) hK_pos.le
      _ = K * (q : ℝ) ^ (((2 * e_A + 2 : ℕ) : ℝ) * (1 + ε)) := by
            rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_rpos.le]
  have hstep2 : (r : ℝ) ^ 2 ≤ K * (q : ℝ) ^ (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε) := by
    have hsplit : (q : ℝ) ^ (((2 * e_A + 2 : ℕ) : ℝ) * (1 + ε)) =
        (q : ℝ) ^ (2 * e_A + 1) * (q : ℝ) ^ (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_add hq_rpos]; congr 1; push_cast; ring
    rw [hsplit] at hstep1
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hq_rpos (2 * e_A + 1))
  have hpow_a : (r : ℝ) ^ (2 * a) ≤
      K ^ a * (r : ℝ) ^ (b : ℝ) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ (sq_nonneg (r : ℝ)) hstep2 a
    have hq_sc : (q : ℝ) ^ a ≤ (r : ℝ) ^ b := by exact_mod_cast hscale
    have hexp_eq : (b : ℝ) * (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε) = (b : ℝ) + (Δ : ℝ) / 2 := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he0 : ((2 * e_A + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [ε]; field_simp [hb0, he0]
    calc
      (r : ℝ) ^ (2 * a) = ((r : ℝ) ^ 2) ^ a := by rw [← pow_mul]
      _ ≤ K ^ a * ((q : ℝ) ^ (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε)) ^ a := by
            simpa only [mul_pow] using h1
      _ = K ^ a * ((q : ℝ) ^ a) ^ (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε) := by
            congr 1
            rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_rpos.le,
              ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_rpos.le, mul_comm]
      _ ≤ K ^ a * ((r : ℝ) ^ b) ^ (1 + ((2 * e_A + 2 : ℕ) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (pow_nonneg hq_rpos.le _) hq_sc (by positivity))
              (pow_nonneg hK_pos.le _)
      _ = K ^ a * (r : ℝ) ^ ((b : ℝ) + (Δ : ℝ) / 2) := by
            rw [← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul hr_rpos.le, hexp_eq]
      _ = K ^ a * (r : ℝ) ^ (b : ℝ) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
            rw [Real.rpow_add hr_rpos]; ring
  have hhalf : (r : ℝ) ^ ((Δ : ℝ) / 2) ≤ K ^ a := by
    have hsplit : (r : ℝ) ^ (2 * a) =
        ((r : ℝ) ^ (b : ℝ) * (r : ℝ) ^ ((Δ : ℝ) / 2)) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
      rw [show 2 * a = b + Δ by omega, pow_add, ← Real.rpow_natCast (r : ℝ) b,
        mul_assoc, ← Real.rpow_add hr_rpos, add_halves, Real.rpow_natCast, Real.rpow_natCast]
    exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
  exact le_pow_two_mul_of_rpow_half_le hr1 hΔ hhalf

/-! ### Block 3 — Weighted Bipartite Excess & Rank-2 Shared-Square Kill (`JointRadicalBoundStmt`) -/

private theorem weighted_scale_prod_pow_le {k s a b : ℕ} (r : Fin k → ℕ) (q d : Fin s → ℕ)
    (hscale : ∀ i j, (r i) ^ a ≤ (q j) ^ b) :
    (∏ i : Fin k, r i) ^ ((∑ j : Fin s, (d j - 1)) * a) ≤
      (∏ j : Fin s, (q j) ^ (d j - 1)) ^ (k * b) := by
  calc
    (∏ i : Fin k, r i) ^ ((∑ j : Fin s, (d j - 1)) * a)
        = ∏ i : Fin k, (r i) ^ ((∑ j : Fin s, (d j - 1)) * a) := by rw [Finset.prod_pow]
    _ = ∏ i : Fin k, ∏ j : Fin s, ((r i) ^ a) ^ (d j - 1) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    _ ≤ ∏ i : Fin k, ∏ j : Fin s, ((q j) ^ b) ^ (d j - 1) :=
        Finset.prod_le_prod fun i _ ↦ Finset.prod_le_prod fun j _ ↦
          Nat.pow_le_pow_left (hscale i j) _
    _ = ∏ j : Fin s, ∏ _i : Fin k, ((q j) ^ (d j - 1)) ^ b := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
          rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (∏ j : Fin s, (q j) ^ (d j - 1)) ^ (k * b) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Weighted Bipartite Excess Kill (`JointRadicalBoundStmt`)**:
with excess weight `W_ex := ∑ j, (d j - 1)` and `k * b < W_ex * a` (explicitly allowing
iso-scalar `b ≥ a`, e.g. `K_{2,3}` with `k = 3, s = 2, d j = 3, W_ex = 4`), off `P = 0` we have
`∏ i, (r i : ℝ) ≤ C ^ (2 * k * b)`. -/
theorem isoscalar_bipartite_excess_kill_of_jrb (hJ : JointRadicalBoundStmt)
    (k s E_B a b : ℕ) (d : Fin s → ℕ)
    (hk : 1 ≤ k) (hEB : 1 ≤ E_B) (hb : 1 ≤ b) (hd : ∀ j, 1 ≤ d j)
    (hexcess : k * b < (∑ j : Fin s, (d j - 1)) * a) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (r e : Fin k → ℕ) (q : Fin s → ℕ),
        (∀ i, (r i).Prime) → (∀ i, e i ≤ E_B) →
        Function.Injective q → (∀ j, (q j).Prime) →
        (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (r i - 1) * σ 1 ((r i) ^ (2 * e i))) →
        (∀ i j, (r i) ^ a ≤ (q j) ^ b) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
        (∏ i : Fin k, (r i : ℝ)) ≤ C ^ (2 * k * b) := by
  let W := ∑ j : Fin s, (d j - 1); let Δ := W * a - k * b
  have hΔ : 1 ≤ Δ := by dsimp only [Δ, W]; omega
  let D := k * b * (2 * E_B + 1); let η : ℝ := (Δ : ℝ) / (2 * (D : ℝ))
  have hη_pos : 0 < η := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ k η hη_pos
  refine ⟨P, C, hP_ne, hC_pos, fun r e q hr he hq_inj hq_prime hdvd hscale hne ↦ ?_⟩
  let a' : Fin k → ℕ := fun _ ↦ 1
  let b' : Fin k → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
  let c' : Fin k → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
  let R := ∏ i : Fin k, r i; let Qex := ∏ j : Fin s, (q j) ^ (d j - 1)
  let Cprod := ∏ i : Fin k, c' i
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ (hr i).pos
  have hR_rpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hC_rpos : (0 : ℝ) < (Cprod : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hr i).pos _)
  have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) := by
    simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.2.1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.2.2)
      (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hne)
  have hcomp_r : (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) * (Qex : ℝ) ≤
      (R : ℝ) * (Cprod : ℝ) := by
    exact_mod_cast (bipartite_excess_radical_compression hk r e hr q d hq_inj hq_prime hd hdvd).le
  have hQ_le_Cprod : (Qex : ℝ) ≤ C * (R : ℝ) * (Cprod : ℝ) ^ η :=
    le_of_mul_le_mul_left (calc
      (Cprod : ℝ) ^ (1 - η) * (Qex : ℝ)
          ≤ C * ((radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) * (Qex : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hjrb (Nat.cast_nonneg Qex); linarith
      _ ≤ C * ((R : ℝ) * (Cprod : ℝ)) := mul_le_mul_of_nonneg_left hcomp_r hC_pos.le
      _ = (Cprod : ℝ) ^ (1 - η) * (C * (R : ℝ) * (Cprod : ℝ) ^ η) := by
            conv_lhs => rw [← Real.rpow_one (Cprod : ℝ), ← sub_add_cancel (1 : ℝ) η,
              Real.rpow_add hC_rpos]
            ring) (Real.rpow_pos_of_pos hC_rpos (1 - η))
  have hCprod_le : (Cprod : ℝ) ≤ (R : ℝ) ^ (2 * E_B + 1) := by
    exact_mod_cast (show Cprod ≤ R ^ (2 * E_B + 1) by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (hr i).pos (by have := he i; omega))
  have hQ_le_R : (Qex : ℝ) ≤ C * (R : ℝ) * (R : ℝ) ^ (((2 * E_B + 1 : ℕ) : ℝ) * η) :=
    hQ_le_Cprod.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Nat.cast_nonneg Cprod) hCprod_le hη_pos.le).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)])) (by positivity))
  have hexp_half : ((2 * E_B + 1 : ℕ) : ℝ) * η * ((k * b : ℕ) : ℝ) = (Δ : ℝ) / 2 := by
    have h1 : ((k * b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hk hb).ne'
    have h2 : ((2 * E_B + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [η, D]; push_cast; field_simp [h1, h2]
  have hpow_le : (R : ℝ) ^ (W * a) ≤ C ^ (k * b) * (R : ℝ) ^ (k * b) * (R : ℝ) ^ ((Δ : ℝ) / 2) :=
    (show (R : ℝ) ^ (W * a) ≤ (Qex : ℝ) ^ (k * b) by
      exact_mod_cast weighted_scale_prod_pow_le r q d hscale).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg Qex) hQ_le_R (k * b)).trans_eq (by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _),
          ← Real.rpow_mul (Nat.cast_nonneg R), hexp_half]))
  have hhalf : (R : ℝ) ^ ((Δ : ℝ) / 2) ≤ C ^ (k * b) := by
    have hsplit : (R : ℝ) ^ (W * a) =
        ((R : ℝ) ^ (k * b) * (R : ℝ) ^ ((Δ : ℝ) / 2)) * (R : ℝ) ^ ((Δ : ℝ) / 2) := by
      rw [show W * a = k * b + Δ by omega, pow_add, mul_assoc,
        ← Real.rpow_add hR_rpos, add_halves, Real.rpow_natCast]
    exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
  simpa only [R, Nat.cast_prod, mul_assoc] using
    le_pow_two_mul_of_rpow_half_le (by exact_mod_cast hR_pos) hΔ hhalf

/-- **Theorem 2B (Rank-2 Shared-Square Kill under `JointRadicalBoundStmt`)**:
for `1 ≤ e_A`, `1 ≤ a`, `1 ≤ b`, `2 * b < 3 * a`, rank-2 `JRB` (`k = 2, s = 1, d 0 = 4, W_ex = 3`)
produces `P₂ ≠ 0` and `C > 0` such that any distinct primes `q₁ ≠ q₂` and prime `r` with
`q₁ ^ a ≤ r ^ b`, `q₂ ^ a ≤ r ^ b`, `r ^ 2 ∣ σ 1 (q₁ ^ (2 * e_A))`, `r ^ 2 ∣ σ 1 (q₂ ^ (2 * e_A))`
either lie on `P₂ = 0` or satisfy `(r : ℝ) ≤ C ^ (2 * a)`. -/
theorem iso_scalar_shared_square_kill_of_jrb_rank2 (hJ : JointRadicalBoundStmt)
    (e_A a b : ℕ) (_heA : 1 ≤ e_A) (_ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (C : ℝ), P₂ ≠ 0 ∧ 0 < C ∧
      ∀ q₁ q₂ r : ℕ, q₁.Prime → q₂.Prime → r.Prime → q₁ ≠ q₂ →
        q₁ ^ a ≤ r ^ b → q₂ ^ a ≤ r ^ b →
        r ^ 2 ∣ σ 1 (q₁ ^ (2 * e_A)) → r ^ 2 ∣ σ 1 (q₂ ^ (2 * e_A)) →
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
          P₂ = 0 ∨ (r : ℝ) ≤ C ^ (2 * a) := by
  let Δ := 3 * a - 2 * b; have hΔ : 1 ≤ Δ := by omega
  let D := 4 * b * (2 * e_A + 1); let η : ℝ := (Δ : ℝ) / (D : ℝ)
  have hη_pos : 0 < η := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨P₂, C, hP_ne, hC_pos, hbound⟩ := hJ 2 η hη_pos
  refine ⟨P₂, C, hP_ne, hC_pos, fun q₁ q₂ r hq₁ hq₂ hr _hqne hsc₁ hsc₂ hd₁ hd₂ ↦ ?_⟩
  let qT : Fin 2 → ℕ := fun i ↦ if i = 0 then q₁ else q₂
  by_cases hzero : MvPolynomial.aeval
      (fun i : Fin 2 ↦ (1 : ℚ) / ((qT i : ℚ) ^ (2 * e_A + 1))) P₂ = 0
  · exact Or.inl hzero
  · right
    have hqT_p : ∀ i, (qT i).Prime := fun i ↦ by dsimp only [qT]; split_ifs <;> assumption
    let a' : Fin 2 → ℕ := fun _ ↦ 1
    let b' : Fin 2 → ℕ := fun i ↦ (qT i - 1) * σ 1 ((qT i) ^ (2 * e_A))
    let c' : Fin 2 → ℕ := fun i ↦ (qT i) ^ (2 * e_A + 1)
    let Q := ∏ i : Fin 2, qT i; let Cprod := ∏ i : Fin 2, c' i
    have hQ_eq : Q = q₁ * q₂ := by
      simp only [Q, Fin.prod_univ_two, qT, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hC_eq : Cprod = Q ^ (2 * e_A + 1) := by rw [← Finset.prod_pow]
    have hQ_pos : 0 < Q := hQ_eq ▸ Nat.mul_pos hq₁.pos hq₂.pos
    have hC_rpos : (0 : ℝ) < (Cprod : ℝ) :=
      Nat.cast_pos.mpr (hC_eq ▸ pow_pos hQ_pos _)
    have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
    have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) := by
      simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
        (fun i ↦ (sigma_triple_valid (hqT_p i) e_A).1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) e_A).2.1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) e_A).2.2.1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) e_A).2.2.2)
        (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hzero)
    have hcomp_nat : radical (∏ i : Fin 2, a' i * b' i * c' i) * r ^ 3 < Q * Cprod := by
      have hc := bipartite_excess_radical_compression (k := 2) (s := 1) (by decide)
        qT (fun _ ↦ e_A) hqT_p (fun _ ↦ r) (fun _ ↦ 4)
        (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hr) (fun _ ↦ by decide)
        (fun _ ↦ by
          rw [Fin.prod_univ_two]
          have hd1' : r ^ 2 ∣ b' 0 := dvd_mul_of_dvd_right hd₁ (q₁ - 1)
          have hd2' : r ^ 2 ∣ b' 1 := dvd_mul_of_dvd_right hd₂ (q₂ - 1)
          simpa only [b', qT, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            show r ^ 4 = r ^ 2 * r ^ 2 by ring] using mul_dvd_mul hd1' hd2')
      simpa only [Fin.prod_univ_one, a', b', c', Q, Cprod] using hc
    have hcomp_r : (radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) * (r : ℝ) ^ 3 ≤
        (Q : ℝ) * (Cprod : ℝ) := by exact_mod_cast hcomp_nat.le
    have hr3_le : (r : ℝ) ^ 3 ≤ C * (Q : ℝ) * (Q : ℝ) ^ (((2 * e_A + 1 : ℕ) : ℝ) * η) := by
      have h1 : (r : ℝ) ^ 3 ≤ C * (Q : ℝ) * (Cprod : ℝ) ^ η :=
        le_of_mul_le_mul_left (calc
          (Cprod : ℝ) ^ (1 - η) * (r : ℝ) ^ 3
              ≤ C * ((radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) * (r : ℝ) ^ 3) := by
                have := mul_le_mul_of_nonneg_right hjrb (pow_nonneg hr_rpos.le 3); linarith
          _ ≤ C * ((Q : ℝ) * (Cprod : ℝ)) := mul_le_mul_of_nonneg_left hcomp_r hC_pos.le
          _ = (Cprod : ℝ) ^ (1 - η) * (C * (Q : ℝ) * (Cprod : ℝ) ^ η) := by
                conv_lhs => rw [← Real.rpow_one (Cprod : ℝ), ← sub_add_cancel (1 : ℝ) η,
                  Real.rpow_add hC_rpos]
                ring) (Real.rpow_pos_of_pos hC_rpos (1 - η))
      rwa [show (Cprod : ℝ) = (Q : ℝ) ^ (2 * e_A + 1) by exact_mod_cast hC_eq,
        ← Real.rpow_natCast (Q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg Q)] at h1
    have hQa_le : (Q : ℝ) ^ a ≤ (r : ℝ) ^ (2 * b) := by
      exact_mod_cast (show Q ^ a ≤ r ^ (2 * b) by
        rw [hQ_eq, mul_pow, show 2 * b = b + b by ring, pow_add]; exact Nat.mul_le_mul hsc₁ hsc₂)
    have hexp_half : (2 * b : ℝ) * (((2 * e_A + 1 : ℕ) : ℝ) * η) = (Δ : ℝ) / 2 := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he0 : ((2 * e_A + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [η, D]; push_cast; field_simp [hb0, he0]; ring
    have hpow_a : (r : ℝ) ^ (3 * a) ≤ C ^ a * (r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (pow_nonneg hr_rpos.le 3) hr3_le a
      calc
        (r : ℝ) ^ (3 * a) = ((r : ℝ) ^ 3) ^ a := by rw [← pow_mul]
        _ ≤ C ^ a * (Q : ℝ) ^ a * ((Q : ℝ) ^ (((2 * e_A + 1 : ℕ) : ℝ) * η)) ^ a := by
              simpa only [mul_pow] using h1
        _ = C ^ a * (Q : ℝ) ^ a * ((Q : ℝ) ^ a) ^ (((2 * e_A + 1 : ℕ) : ℝ) * η) := by
              congr 1
              rw [← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg Q),
                ← Real.rpow_natCast (Q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg Q), mul_comm]
        _ ≤ C ^ a * (r : ℝ) ^ (2 * b) * ((r : ℝ) ^ (2 * b)) ^ (((2 * e_A + 1 : ℕ) : ℝ) * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQa_le (pow_nonneg hC_pos.le _))
                (Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg Q) _) hQa_le (by positivity))
                (by positivity) (by positivity)
        _ = C ^ a * (r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
              rw [← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul hr_rpos.le,
                show ((2 * b : ℕ) : ℝ) = (2 * b : ℝ) by push_cast; ring, hexp_half]
    have hhalf : (r : ℝ) ^ ((Δ : ℝ) / 2) ≤ C ^ a := by
      have hsplit : (r : ℝ) ^ (3 * a) =
          ((r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2)) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
        rw [show 3 * a = 2 * b + Δ by omega, pow_add, mul_assoc,
          ← Real.rpow_add hr_rpos, add_halves, Real.rpow_natCast]
      exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
    exact le_pow_two_mul_of_rpow_half_le (by exact_mod_cast hr.one_le) hΔ hhalf

/-! ### Block 4 — Full Arbitrary-Valuation Kill of the Canonical `(6, 10)` Monster -/

private theorem odd_of_odd_mem_primeFactors_is {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) : Odd q := by
  rcases (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd with rfl | hm
  · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
      (Nat.not_even_iff_odd.mpr hodd)
  · exact Nat.odd_iff.mpr hm

/-- **Full Arbitrary-Valuation Kill of Iso-Scalar Asymmetric-Exponent Bipartite Blocks**:
under `ABCConjectureStmt` and rank-2 `JointRadicalBoundStmt`, for any `1 ≤ e_A < e_B` and
`1 ≤ a, 1 ≤ b, 2 * b < 3 * a` (covering the canonical `(6, 10)`-biregular Ramanujan monster at
`e_A = 3, e_B = 5, a = b = 1` uniformly in `ω(n) → ∞`), there exist `P₂ ≠ 0` and `M > 0`
depending ONLY on `(e_A, a, b)` such that every OPN block with `A_leak.card + 2 * e_A + 1 < 2 * e_B`
either produces a distinct pair `(q₁, q₂)` on `P₂ = 0` or satisfies `(B.max' hBne : ℝ) ≤ M`. -/
theorem opn_isoscalar_asymmetric_exp_bipartite_kill_of_abc_jrb
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (e_A e_B a b : ℕ) (heA : 1 ≤ e_A) (_heAB : e_A < e_B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (A A_leak B : Finset ℕ) (hBne : B.Nonempty),
          A ⊆ n.primeFactors → B ⊆ n.primeFactors →
          ¬ B.max' hBne ∣ 2 * e_A + 1 →
          (∀ q ∈ A, n.factorization q = 2 * e_A) →
          2 * e_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization (B.max' hBne) →
          A_leak.card + 2 * e_A + 1 < 2 * e_B →
          (∀ q ∈ A \ A_leak, ∃ L_q M_q : ℕ,
            M_q.primeFactors ⊆ B ∧ L_q * M_q = σ 1 (q ^ (2 * e_A)) ∧
            L_q ≤ 2 ^ (2 * e_A) ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) →
          (∀ q ∈ A, q ^ a ≤ (B.max' hBne) ^ b) →
          (∃ q₁ ∈ A, ∃ q₂ ∈ A, q₁ ≠ q₂ ∧
            MvPolynomial.aeval
              (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
              P₂ = 0) ∨
          ((B.max' hBne : ℝ) ≤ M) := by
  obtain ⟨M₁, hM₁_pos, hABC_cap⟩ :=
    iso_scalar_sigma_valuation_le_two_of_abc hABC e_A a b heA ha hb (by omega)
  obtain ⟨P₂, C, hP₂_ne, hC_pos, hJRB_sq⟩ :=
    iso_scalar_shared_square_kill_of_jrb_rank2 hJ e_A a b heA ha hb hba
  refine ⟨P₂, max M₁ (C ^ (2 * a)), hP₂_ne, lt_of_lt_of_le hM₁_pos (le_max_left _ _),
    fun n hodd _hperf A A_leak B hBne hAsub hBsub hndvd hAexp hval hleak hclean hscale ↦ ?_⟩
  set rMax := B.max' hBne
  have hr_mem : rMax ∈ n.primeFactors := hBsub (Finset.max'_mem B hBne)
  have hr_p : rMax.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd rMax := odd_of_odd_mem_primeFactors_is hodd hr_mem
  have hAp : ∀ q ∈ A, q.Prime ∧ Odd q := fun q hq ↦
    ⟨Nat.prime_of_mem_primeFactors (hAsub hq), odd_of_odd_mem_primeFactors_is hodd (hAsub hq)⟩
  set S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * e_A))
  let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * e_A))).factorization rMax
  have hσ_ne0 : ∀ q ∈ A, σ 1 (q ^ (2 * e_A)) ≠ 0 := fun q hq ↦
    (Nat.pos_of_mul_pos_left (sigma_triple_valid (hAp q hq).1 e_A).2.1).ne'
  by_cases h3 : ∃ q ∈ S, 3 ≤ v q
  · right
    obtain ⟨q, hqS, hv3⟩ := h3
    have hqA := (Finset.mem_filter.mp hqS).1
    have hd3 : rMax ^ 3 ∣ σ 1 (q ^ (2 * e_A)) :=
      (hr_p.pow_dvd_iff_le_factorization (hσ_ne0 q hqA)).mpr hv3
    exact (hABC_cap q rMax (hAp q hqA).1 hr_p (hscale q hqA) hd3).trans (le_max_left _ _)
  · push Not at h3
    set S₂ := S.filter fun q ↦ 2 ≤ v q
    by_cases h2 : 1 < S₂.card
    · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp h2
      have hq₁S := (Finset.mem_filter.mp hq₁).1; have hq₁A := (Finset.mem_filter.mp hq₁S).1
      have hq₂S := (Finset.mem_filter.mp hq₂).1; have hq₂A := (Finset.mem_filter.mp hq₂S).1
      have hd₁ : rMax ^ 2 ∣ σ 1 (q₁ ^ (2 * e_A)) :=
        (hr_p.pow_dvd_iff_le_factorization (hσ_ne0 q₁ hq₁A)).mpr (Finset.mem_filter.mp hq₁).2
      have hd₂ : rMax ^ 2 ∣ σ 1 (q₂ ^ (2 * e_A)) :=
        (hr_p.pow_dvd_iff_le_factorization (hσ_ne0 q₂ hq₂A)).mpr (Finset.mem_filter.mp hq₂).2
      rcases hJRB_sq q₁ q₂ rMax (hAp q₁ hq₁A).1 (hAp q₂ hq₂A).1 hr_p hne
          (hscale q₁ hq₁A) (hscale q₂ hq₂A) hd₁ hd₂ with hpoly | hbdd
      · exact Or.inl ⟨q₁, hq₁A, q₂, hq₂A, hne, hpoly⟩
      · exact Or.inr (hbdd.trans (le_max_right _ _))
    · exfalso
      have hS_card : S.card ≤ 2 * e_A + A_leak.card :=
        (iso_scalar_cyclotomic_max_barrier heA hBne hr_p hr_odd hndvd hAp hclean).2
      have hsum_eq : ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization rMax = ∑ q ∈ S, v q := by
        rw [Finset.sum_congr rfl fun q hq ↦ by rw [hAexp q hq]]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqA hqnS ↦ ?_
        have hnd : ¬ rMax ∣ σ 1 (q ^ (2 * e_A)) := fun hd ↦
          hqnS (Finset.mem_filter.mpr ⟨hqA, hd⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      have hsum_le : ∑ q ∈ S, v q ≤ S.card + S₂.card := by
        have hpt : ∀ q ∈ S, v q ≤ 1 + if 2 ≤ v q then 1 else 0 := fun q hq ↦ by
          have := h3 q hq; split_ifs <;> omega
        calc
          ∑ q ∈ S, v q ≤ ∑ q ∈ S, (1 + if 2 ≤ v q then 1 else 0) := Finset.sum_le_sum hpt
          _ = S.card + S₂.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      omega

/-! ### Block 5 — Scale-Free Directed 2-Core & Wide-Band Directed Excess Kill -/

private theorem jrb_sqrt_bound_of_rad_mul_le {X Cprod Rrad C : ℝ} {D : ℕ}
    (hX1 : 1 ≤ X) (hCprod_pos : 0 < Cprod) (hC_pos : 0 < C) (hD : 1 ≤ D)
    (hjrb : Cprod ^ (1 - (1 : ℝ) / (2 * (D : ℝ))) ≤ C * Rrad)
    (hcomp : Rrad * X ≤ Cprod) (hCprod_le : Cprod ≤ X ^ D) : X ≤ C ^ 2 := by
  let η : ℝ := 1 / (2 * (D : ℝ))
  have hη_pos : 0 < η := div_pos zero_lt_one (by positivity)
  have hX_pos : 0 < X := by linarith
  have hX_le_Cprod : X ≤ C * Cprod ^ η := le_of_mul_le_mul_left (calc
    Cprod ^ (1 - η) * X ≤ C * (Rrad * X) := by
      have := mul_le_mul_of_nonneg_right hjrb hX_pos.le; linarith
    _ ≤ C * Cprod := mul_le_mul_of_nonneg_left hcomp hC_pos.le
    _ = Cprod ^ (1 - η) * (C * Cprod ^ η) := by
      conv_lhs => rw [← Real.rpow_one Cprod, ← sub_add_cancel (1 : ℝ) η, Real.rpow_add hCprod_pos]
      ring) (Real.rpow_pos_of_pos hCprod_pos (1 - η))
  have hCprod_η : Cprod ^ η ≤ X ^ ((1 : ℝ) / 2) := by
    calc
      Cprod ^ η ≤ (X ^ D) ^ η := Real.rpow_le_rpow hCprod_pos.le hCprod_le hη_pos.le
      _ = X ^ ((D : ℝ) * η) := by rw [← Real.rpow_natCast X, ← Real.rpow_mul hX_pos.le]
      _ = X ^ ((1 : ℝ) / 2) := by
        have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        congr 1; dsimp only [η]; field_simp [hD0]
  have hhalf : X ^ ((1 : ℝ) / 2) ≤ C := by
    have hsplit : X = X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hX_pos, add_halves, Real.rpow_one]
    have hmul : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 2) * C := by
      have h1 := hX_le_Cprod.trans (mul_le_mul_of_nonneg_left hCprod_η hC_pos.le)
      linarith
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hX_pos _)
  simpa only [mul_one] using
    le_pow_two_mul_of_rpow_half_le (Δ := 1) (m := 1) hX1 le_rfl (by simpa only [pow_one, Nat.cast_one] using hhalf)

/-- **Scale-Free Directed 2-Core Kill (`JointRadicalBoundStmt`, ZERO scale band!)**:
for fixed rank `k ≥ 1` and exponent cap `E`, if every vertex in an injective directed `k`-tuple
of primes has in-degree `d j ≥ 2` (`(q j) ^ (d j) ∣ ∏ i, (q i - 1) * σ 1 ((q i) ^ (2 * e i))`),
then off `P = 0` we have `∏ i, (q i : ℝ) ≤ C ^ 2` with ZERO scale hypothesis between the `q i`. -/
theorem directed_two_core_scale_free_kill_of_jrb (hJ : JointRadicalBoundStmt)
    (k E : ℕ) (hk : 1 ≤ k) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (q e d : Fin k → ℕ), Function.Injective q → (∀ i, (q i).Prime) →
        (∀ i, e i ≤ E) → (∀ j, 2 ≤ d j) →
        (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
        (∏ i : Fin k, (q i : ℝ)) ≤ C ^ 2 := by
  let D := 2 * E + 1; let η : ℝ := 1 / (2 * (D : ℝ))
  have hη_pos : 0 < η := div_pos zero_lt_one (by positivity)
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ k η hη_pos
  refine ⟨P, C, hP_ne, hC_pos, fun q e d hq_inj hq_prime he hd hdvd hne ↦ ?_⟩
  let a' : Fin k → ℕ := fun _ ↦ 1
  let b' : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c' : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  let Q := ∏ i : Fin k, q i; let Cprod := ∏ i : Fin k, c' i
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ (hq_prime i).pos
  have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) := by
    simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.2.1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.2.2)
      (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hne)
  have hQ2_le : Q * Q ≤ ∏ j : Fin k, (q j) ^ (d j) := by
    rw [← sq, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun j _ ↦ Nat.pow_le_pow_right (hq_prime j).pos (hd j)
  have hcomp_nat : radical (∏ i : Fin k, a' i * b' i * c' i) * Q < Cprod :=
    Nat.lt_of_mul_lt_mul_left (calc
      Q * (radical (∏ i : Fin k, a' i * b' i * c' i) * Q)
          = radical (∏ i : Fin k, a' i * b' i * c' i) * (Q * Q) := by ring
      _ ≤ radical (∏ i : Fin k, a' i * b' i * c' i) * (∏ j : Fin k, (q j) ^ (d j)) :=
            Nat.mul_le_mul_left _ hQ2_le
      _ < Q * Cprod := directed_indegree_radical_compression hk q e d hq_inj hq_prime hdvd)
  have hCprod_le : Cprod ≤ Q ^ D := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (hq_prime i).pos (by have := he i; omega)
  simpa only [Q, Nat.cast_prod] using jrb_sqrt_bound_of_rad_mul_le (D := D)
    (by exact_mod_cast hQ_pos) (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hq_prime i).pos _))
    hC_pos (by omega) hjrb (by exact_mod_cast hcomp_nat.le) (by exact_mod_cast hCprod_le)

/-- **Wide-Band Directed Excess Kill (`JointRadicalBoundStmt`)**:
for fixed rank `k ≥ 1`, exponent cap `E`, and arbitrary polynomial band exponent `M ≥ 1`, if
every vertex has `d j ≥ 1`, one vertex `j₀` has excess `d j₀ ≥ 2`, and `∀ i, q i ≤ (q j₀) ^ M`,
then off `P = 0` we have `(q j₀ : ℝ) ≤ C ^ 2`. -/
theorem directed_excess_wide_band_kill_of_jrb (hJ : JointRadicalBoundStmt)
    (k E M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (q e d : Fin k → ℕ) (j₀ : Fin k), Function.Injective q → (∀ i, (q i).Prime) →
        (∀ i, e i ≤ E) → (∀ j, 1 ≤ d j) → 2 ≤ d j₀ →
        (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) →
        (∀ i, q i ≤ (q j₀) ^ M) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
        (q j₀ : ℝ) ≤ C ^ 2 := by
  let D := k * M * (2 * E + 1); let η : ℝ := 1 / (2 * (D : ℝ))
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos hk hM) (by omega)
  have hη_pos : 0 < η := div_pos zero_lt_one (by positivity)
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ k η hη_pos
  refine ⟨P, C, hP_ne, hC_pos, fun q e d j₀ hq_inj hq_prime he hd1 hd2 hdvd hband hne ↦ ?_⟩
  let a' : Fin k → ℕ := fun _ ↦ 1
  let b' : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c' : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  let Q := ∏ i : Fin k, q i; let Cprod := ∏ i : Fin k, c' i
  have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) := by
    simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.2.1)
      (fun i ↦ (sigma_triple_valid (hq_prime i) (e i)).2.2.2)
      (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hne)
  have hQd_ge : q j₀ * Q ≤ ∏ j : Fin k, (q j) ^ (d j) := by
    dsimp only [Q]
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (q j) ^ (d j)) (Finset.mem_univ j₀),
      ← mul_assoc, ← sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (hq_prime j₀).pos hd2)
      (Finset.prod_le_prod fun j _ ↦
        (pow_one (q j)).symm.trans_le (Nat.pow_le_pow_right (hq_prime j).pos (hd1 j)))
  have hcomp_nat : radical (∏ i : Fin k, a' i * b' i * c' i) * q j₀ < Cprod :=
    Nat.lt_of_mul_lt_mul_left (calc
      Q * (radical (∏ i : Fin k, a' i * b' i * c' i) * q j₀)
          = radical (∏ i : Fin k, a' i * b' i * c' i) * (q j₀ * Q) := by ring
      _ ≤ radical (∏ i : Fin k, a' i * b' i * c' i) * (∏ j : Fin k, (q j) ^ (d j)) :=
            Nat.mul_le_mul_left _ hQd_ge
      _ < Q * Cprod := directed_indegree_radical_compression hk q e d hq_inj hq_prime hdvd)
  have hCprod_le : Cprod ≤ (q j₀) ^ D := calc
    Cprod ≤ Q ^ (2 * E + 1) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (hq_prime i).pos (by have := he i; omega)
    _ ≤ ((q j₀) ^ (k * M)) ^ (2 * E + 1) := Nat.pow_le_pow_left (by
      calc Q ≤ ∏ _i : Fin k, (q j₀) ^ M := Finset.prod_le_prod fun i _ ↦ hband i
        _ = (q j₀) ^ (k * M) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]) _
    _ = (q j₀) ^ D := by rw [← pow_mul]
  exact jrb_sqrt_bound_of_rad_mul_le (D := D)
    (by exact_mod_cast (hq_prime j₀).one_le)
    (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hq_prime i).pos _))
    hC_pos hD hjrb (by exact_mod_cast hcomp_nat.le) (by exact_mod_cast hCprod_le)

end Strategy.Proofs
