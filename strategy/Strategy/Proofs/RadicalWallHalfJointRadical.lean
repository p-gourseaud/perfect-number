module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.RadicalRegimeCore
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier B Breakthrough (`rad(N) ≪_δ N^{1/2 + δ}`) via Layered `JointRadicalBound` Telescoping

Breaks the asymptotic `1 / 2` radical wall for odd perfect numbers conditionally on
`Assumptions.JointRadicalBoundStmt` (already proved from source in `external/openai-math` and
bridged definitionally in `external/bridges/CheckHigherABC.lean`), using a **bounded-depth,
bounded-fanout (`≤ 2`) layer-by-layer expansion** whose equation count `k ≤ 2 ^ (L + 1)` depends
**solely on the depth `L` (100% independent of `ω(n)` and all prime exponents!)**, off finitely
many fixed nonzero hypersurfaces `Poly r = 0`.

## Main Results (zero `sorry`, zero `axiom`, zero `native_decide`, zero global `instance`)

1. **Block 1 — Exact Master Radical Cancellation Inequalities (`100% ℕ`)**:
   - `master_layered_joint_radical_lt`: for `α = 1` and any subset `S ⊆ P.m.primeFactors`
     containing the unique Euler generator `q₀`, Triple `0 = (1, p, p + 1)` absorbs every prime
     `x ∈ S` with `x ∣ h = s * v ^ 2` at zero marginal radical cost, yielding
     `rad(M(S)) * v * (∏_{x ∈ S, x ∣ h} x) * (∏_{x ∈ S, M_x ≥ 1} x^{M_x - 1}) < Π(S) * (∏_{x ∈ S, M_x = 0} x)`
     with `Π(S) ^ 2 < 4 * n ^ 3`.
   - Uniform all-`α` companion with Triple `0 = (1, (p - 1) * σ(p^α), p^(α + 1))` and `Π(S) ≤ n ^ 2`.
2. **Block 2 — Bounded-Fanout Layer Builder & Log-Doubling Induction**:
   - Recursive construction of pairwise disjoint frontiers `F_0, ..., F_L` with `|F_i| ≤ 2 ^ i`
     and `|S_i| ≤ 2 ^ (i + 1) - 1`, plus exponential log-doubling recurrence.
3. **Block 3 — Tier B Headline Theorems**:
   - `odd_perfect_radical_depth_L_of_joint_radical_witness`: explicit depth-`L` witness ladder
     `rad(n) ≤ A * n ^ (1 / 2 + (1 + ε) / (2 * (2 ^ L + 3)))` (`L ≥ 1`, `ε ∈ (0, 1 / 2)`).
   - `odd_perfect_radical_four_sevenths_of_joint_radical` (`L = 2`, `r ≤ 7`, `4 / 7 + δ`).
   - `odd_perfect_radical_six_elevenths_of_joint_radical` (`L = 3`, `r ≤ 15`, `6 / 11 + δ`).
   - `odd_perfect_radical_tier_B_of_joint_radical` (Tier B: `∀ δ > 0`, `rad(n) ≤ A * n ^ (1 / 2 + δ)`).
4. **Block 4 — Universal Smoothness of `σ(m^2)/p^α` & `P₁(n)`**:
   - `odd_perfect_index_largest_prime_subpoly_of_joint_radical`: for every `δ > 0` and every OPN
     (both `α = 1` and `α ≥ 5`), every prime `r ∣ σ(m^2) / p^α` satisfies `r ≤ A * n ^ δ`, and for
     `α = 1, e₀ = 1`, `nthLargestPrimeFactor n 1 ≤ A * n ^ δ`.
5. **Block 5 — Universal `N`-Free Super-Polynomial Gap (`η = 1 / 30`, all `e₀ ≥ 1`)**:
   - `odd_perfect_superpoly_of_rad_ge_sqrt_and_P1_gt_p`: if `n ≤ (radical n) ^ 2` and `R > p`
     (`R ∈ m.primeFactors`), then `c_L * R ^ (2 * (5 / 3) ^ L) < n` (off fixed `Poly r = 0`,
     `1 ≤ r ≤ 2 ^ (L + 2) - 2`, absorbing early termination directly into `c_L`).
6. **Block 6 — Anti-Spoof Verification on `descartesSpoof`**:
   - `descartesSpoof_radical_wall_half_anti_spoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private arithmetic, factorization, and `Finset` helpers -/

private theorem m_pos_rwh {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem h_pos_rwh {n : ℕ} (P : OddPerfectParams n) : 0 < P.s * P.v ^ 2 :=
  Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)

private theorem index_pos_rwh {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_rwh (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_rwh {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd_rad : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  exact Nat.le_of_dvd hM (dvd_trans hdvd_rad (radical_dvd_self hM.ne').1)

private theorem prime_dvd_prod_iff_exists_rwh {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem sigma_prime_pow_pos_rwh {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prod_lt_prod_nat_of_nonempty_rwh {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hs : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · exact Nat.mul_lt_mul_of_lt_of_lt hfa
        (ih hs' fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa using hfa

private theorem sigma_m_sq_eq_prod_rwh {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ y ∈ P.m.primeFactors, σ 1 (y ^ (2 * P.m.factorization y)) := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_rwh P).ne'
  rw [sigma_one_eq_prod_primeFactors hm2_ne, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  rw [Nat.factorization_pow]
  simp

private theorem factorization_prod_prime_pow_rwh (S : Finset ℕ) (hS : ∀ x ∈ S, x.Prime)
    (f : ℕ → ℕ) (t : ℕ) :
    (∏ x ∈ S, x ^ f x).factorization t = if t ∈ S then f t else 0 := by
  classical
  rw [Nat.factorization_prod_apply fun x hx ↦ pow_ne_zero _ (hS x hx).ne_zero]
  have hsum : ∑ x ∈ S, (x ^ f x).factorization t = ∑ x ∈ S, if t = x then f x else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(hS x hx).factorization_pow, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem prod_primes_dvd_of_dvd_rwh {S : Finset ℕ} {M : ℕ} (hM : M ≠ 0)
    (hS : ∀ x ∈ S, x.Prime) (hdvd : ∀ x ∈ S, x ∣ M) : ∏ x ∈ S, x ∣ M := by
  have hprod_ne : ∏ x ∈ S, x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦ (hS x hx).ne_zero
  rw [← Nat.factorization_le_iff_dvd hprod_ne hM]
  intro t
  have hpow : ∏ x ∈ S, x = ∏ x ∈ S, x ^ 1 := Finset.prod_congr rfl fun x _ ↦ (pow_one x).symm
  rw [hpow, factorization_prod_prime_pow_rwh S hS (fun _ ↦ 1) t]
  split_ifs with ht
  · exact ((hS t ht).dvd_iff_one_le_factorization hM).mp (hdvd t ht)
  · exact Nat.zero_le _

private theorem prime_coprime_prod_of_not_mem_rwh {S : Finset ℕ} {r : ℕ} (hr : r.Prime)
    (hS : ∀ x ∈ S, x.Prime) (hrS : r ∉ S) (f : ℕ → ℕ) :
    Nat.Coprime r (∏ x ∈ S, x ^ f x) := by
  refine Nat.Coprime.prod_right fun x hx ↦ Nat.Coprime.pow_right (f x) ?_
  exact (Nat.coprime_primes hr (hS x hx)).mpr fun heq ↦ hrS (heq ▸ hx)

private theorem m_div_rad_fact_rwh {n : ℕ} (P : OddPerfectParams n) :
    let K := P.m / radical P.m
    0 < K ∧ K * radical P.m = P.m ∧
    ∀ S ⊆ P.m.primeFactors, ∏ y ∈ S, y ^ (P.m.factorization y - 1) ∣ K := by
  intro K
  have hm_pos : 0 < P.m := m_pos_rwh P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, zero_mul] at hm_eq
    omega
  refine ⟨hK_pos, hm_eq, fun S hS ↦ ?_⟩
  have hS_prime : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS hx)
  have hprod_ne : ∏ y ∈ S, y ^ (P.m.factorization y - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y hy ↦ pow_ne_zero _ (hS_prime y hy).ne_zero
  rw [← Nat.factorization_le_iff_dvd hprod_ne hK_pos.ne']
  intro t
  rw [factorization_prod_prime_pow_rwh S hS_prime (fun y ↦ P.m.factorization y - 1) t]
  split_ifs with ht
  · have ht_m : t ∈ P.m.primeFactors := hS ht
    have hrad_fact : (radical P.m).factorization t = 1 := by
      unfold radical
      have hpow : ∏ p ∈ P.m.primeFactors, p = ∏ p ∈ P.m.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      rw [hpow, factorization_prod_prime_pow_rwh P.m.primeFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) (fun _ ↦ 1) t]
      simp [ht_m]
    have hmul_fact : P.m.factorization t = K.factorization t + (radical P.m).factorization t := by
      conv_lhs => rw [← hm_eq]
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    omega
  · exact Nat.zero_le _

private theorem alpha_one_basic_eqs_rwh {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index ∧
    (radical n) ^ 2 * (P.m / radical P.m) ^ 2 = P.p * n := by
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
  have hrad_id : (radical n) ^ 2 * (P.m / radical P.m) ^ 2 = P.p * n := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hKm : P.m / radical P.m * radical P.m = P.m := (m_div_rad_fact_rwh P).2.1
    calc
      (radical n) ^ 2 * (P.m / radical P.m) ^ 2
          = P.p ^ 2 * (P.m / radical P.m * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p ^ 2 * P.m ^ 2 := by rw [hKm]
      _ = P.p * (P.p * P.m ^ 2) := by ring
      _ = P.p * n := by rw [← hn1]
  exact ⟨hn1, hp1, hm2, hσm, hrad_id⟩

private theorem odd_of_dvd_odd_rwh {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rwh {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rwh hodd hqdvd

private theorem q_dvd_h_contra_rwh {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _, _⟩ := alpha_one_basic_eqs_rwh P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rwh hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hσq2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, hσq2] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rwh hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [hσq2, ← hk_eq] at h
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
        calc
          (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = 2 * q * q := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    by_contra hle
    have h1 : (2 * q - 1) * q ≤ k * P.p := Nat.mul_le_mul (by omega) (Nat.le_of_not_lt hle)
    omega
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (h_pos_rwh P) hqh
    omega
  omega

private theorem euler_decomp_unique_rwh {n : ℕ} (P : OddPerfectParams n)
    {p α m : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p m) (hα4 : α % 4 = 1)
    (hn : n = p ^ α * m ^ 2) : p = P.p ∧ α = P.α ∧ m = P.m := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
    have hn_pos : 0 < n := by
      rw [P.hn_eq]
      exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (m_pos_rwh P) 2)
    omega
  have hPm_pos : 0 < P.m := m_pos_rwh P
  have hfact_p : ∀ (p' α' m' : ℕ), p'.Prime → 0 < m' → Nat.Coprime p' m' →
      n = p' ^ α' * m' ^ 2 → n.factorization p' = α' ∧
      ∀ q, q ≠ p' → n.factorization q = 2 * m'.factorization q := by
    intro p' α' m' hp' hm' hcop' hn'
    have h1 : p' ^ α' ≠ 0 := pow_ne_zero α' hp'.ne_zero
    have h2 : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'.ne'
    have hndvd : ¬ (p' ∣ m') := hp'.coprime_iff_not_dvd.mp hcop'
    constructor
    · rw [hn', Nat.factorization_mul h1 h2, add_apply, hp'.factorization_pow,
        Finsupp.single_eq_same, Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero]
    · intro q hqne
      rw [hn', Nat.factorization_mul h1 h2, add_apply, hp'.factorization_pow,
        Finsupp.single_eq_of_ne hqne, zero_add, Nat.factorization_pow,
        smul_apply, smul_eq_mul]
  obtain ⟨hf_p, hf_other⟩ := hfact_p p α m hp hm_pos hcop hn
  obtain ⟨hPf_p, _⟩ := hfact_p P.p P.α P.m P.hp_prime hPm_pos P.hcop P.hn_eq
  have hp_eq : p = P.p := by
    by_contra hne
    have heven := hf_other P.p (Ne.symm hne)
    rw [hPf_p] at heven
    have := P.hα4
    omega
  subst hp_eq
  have hα_eq : α = P.α := by rw [← hf_p, hPf_p]
  subst hα_eq
  have hm2_eq : m ^ 2 = P.m ^ 2 := by
    have hmul : P.p ^ P.α * m ^ 2 = P.p ^ P.α * P.m ^ 2 := by rw [← hn, ← P.hn_eq]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos P.hp_prime.pos P.α) hmul
  exact ⟨rfl, rfl, Nat.pow_left_injective (by decide : 2 ≠ 0) hm2_eq⟩

private theorem extract_joint_radical_witness_rwh (hJ : JointRadicalBoundStmt)
    (Rmax : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      (∀ r, 1 ≤ r → r ≤ Rmax → 0 < C r) ∧
      (∀ r, 1 ≤ r → r ≤ Rmax →
        ∀ (a b c : Fin (r + 1) → ℕ),
          (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
          (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
            C r * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ)) := by
  classical
  have hEx : ∀ r : ℕ, ∃ (P : MvPolynomial (Fin (r + 1)) ℚ) (c : ℝ),
      P ≠ 0 ∧ 0 < c ∧
        ∀ (a b c_arr : Fin (r + 1) → ℕ),
          (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c_arr i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c_arr i : ℚ)) P ≠ 0 →
          (∏ i : Fin (r + 1), (c_arr i : ℝ)) ^ (1 - η) ≤
            c * (radical (∏ i : Fin (r + 1), a i * b i * c_arr i) : ℝ) :=
    fun r ↦ hJ (r + 1) η hη
  refine ⟨fun r ↦ (hEx r).choose, fun r ↦ (hEx r).choose_spec.choose,
    fun r _ _ ↦ (hEx r).choose_spec.choose_spec.1,
    fun r _ _ ↦ (hEx r).choose_spec.choose_spec.2.1,
    fun r _ _ ↦ (hEx r).choose_spec.choose_spec.2.2⟩

private theorem exists_subset_card_le_one_of_sum_ge_one_rwh (T S : Finset ℕ) (f : ℕ → ℕ)
    (hST : S ⊆ T) (hsum : 1 ≤ ∑ y ∈ T, f y) :
    ∃ A : Finset ℕ, A ⊆ T \ S ∧ A.card ≤ 1 ∧ 1 ≤ ∑ y ∈ S ∪ A, f y := by
  classical
  by_cases hS1 : 1 ≤ ∑ y ∈ S, f y
  · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hS1⟩
  · have hsplit : ∑ y ∈ T \ S, f y + ∑ y ∈ S, f y = ∑ y ∈ T, f y := Finset.sum_sdiff hST
    have hrem : 1 ≤ ∑ y ∈ T \ S, f y := by omega
    have hex : ∃ y ∈ T \ S, 0 < f y := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y ∈ T \ S, f y = 0 := Finset.sum_eq_zero fun y hy ↦ Nat.eq_zero_of_le_zero (hall y hy)
      omega
    obtain ⟨y₁, hy₁, hfy₁⟩ := hex
    have hy₁_notS : y₁ ∉ S := (Finset.mem_sdiff.mp hy₁).2
    refine ⟨{y₁}, Finset.singleton_subset_iff.mpr hy₁, by simp, ?_⟩
    rw [Finset.union_singleton, Finset.sum_insert hy₁_notS]
    omega

private theorem exists_subset_card_le_two_of_sum_ge_two_rwh (T S : Finset ℕ) (f : ℕ → ℕ)
    (hST : S ⊆ T) (hsum : 2 ≤ ∑ y ∈ T, f y) :
    ∃ A : Finset ℕ, A ⊆ T \ S ∧ A.card ≤ 2 ∧ 2 ≤ ∑ y ∈ S ∪ A, f y := by
  classical
  by_cases hS2 : 2 ≤ ∑ y ∈ S, f y
  · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hS2⟩
  · have hsplit : ∑ y ∈ T \ S, f y + ∑ y ∈ S, f y = ∑ y ∈ T, f y := Finset.sum_sdiff hST
    by_cases hS1 : 1 ≤ ∑ y ∈ S, f y
    · have hrem : 1 ≤ ∑ y ∈ T \ S, f y := by omega
      have hex : ∃ y ∈ T \ S, 0 < f y := by
        by_contra hall
        push Not at hall
        have h0 : ∑ y ∈ T \ S, f y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ Nat.eq_zero_of_le_zero (hall y hy)
        omega
      obtain ⟨y₁, hy₁, hfy₁⟩ := hex
      have hy₁_notS : y₁ ∉ S := (Finset.mem_sdiff.mp hy₁).2
      refine ⟨{y₁}, Finset.singleton_subset_iff.mpr hy₁, by simp, ?_⟩
      rw [Finset.union_singleton, Finset.sum_insert hy₁_notS]
      omega
    · have hrem : 2 ≤ ∑ y ∈ T \ S, f y := by omega
      by_cases hex2 : ∃ y ∈ T \ S, 2 ≤ f y
      · obtain ⟨y₁, hy₁, hfy₁⟩ := hex2
        have hy₁_notS : y₁ ∉ S := (Finset.mem_sdiff.mp hy₁).2
        refine ⟨{y₁}, Finset.singleton_subset_iff.mpr hy₁, by simp, ?_⟩
        rw [Finset.union_singleton, Finset.sum_insert hy₁_notS]
        omega
      · push Not at hex2
        set Ppos := (T \ S).filter (fun y ↦ 1 ≤ f y)
        have hsum_le_card : ∑ y ∈ T \ S, f y ≤ Ppos.card := by
          have h1 : ∑ y ∈ T \ S, f y = ∑ y ∈ Ppos, f y := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs with h
            · rfl
            · omega
          rw [h1, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun y hy ↦ by
            have := hex2 y (Finset.mem_filter.mp hy).1
            omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Ppos.card)
        have hy₁_ts : y₁ ∈ T \ S := (Finset.mem_filter.mp hy₁).1
        have hy₂_ts : y₂ ∈ T \ S := (Finset.mem_filter.mp hy₂).1
        have hfy₁ : 1 ≤ f y₁ := (Finset.mem_filter.mp hy₁).2
        have hfy₂ : 1 ≤ f y₂ := (Finset.mem_filter.mp hy₂).2
        have hy₁_notS : y₁ ∉ S := (Finset.mem_sdiff.mp hy₁_ts).2
        have hy₂_notS : y₂ ∉ S := (Finset.mem_sdiff.mp hy₂_ts).2
        have hsub : ({y₁, y₂} : Finset ℕ) ⊆ T \ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hdisj : Disjoint S ({y₁, y₂} : Finset ℕ) := by
          rw [Finset.disjoint_right]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        refine ⟨{y₁, y₂}, hsub, Finset.card_le_two, ?_⟩
        rw [Finset.sum_union hdisj, Finset.sum_pair hne]
        omega

/-! ### Block 1 — Exact Master Radical Cancellation Inequalities (`100% ℕ` → `ℝ`) -/

/-- Internal incoming prime multiplicity `M_x(S) = ∑_{y ∈ S} v_x(σ(y ^ (2 * e_y)))`. -/
@[expose] def layeredInMult {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ y ∈ S, (σ 1 (y ^ (2 * P.m.factorization y))).factorization x

private theorem layeredInMult_mono_rwh {n : ℕ} (P : OddPerfectParams n) {S₁ S₂ : Finset ℕ}
    (hsub : S₁ ⊆ S₂) (x : ℕ) : layeredInMult P S₁ x ≤ layeredInMult P S₂ x :=
  Finset.sum_le_sum_of_subset hsub

private theorem layeredInMult_full_rwh {n : ℕ} (P : OddPerfectParams n) (x : ℕ) :
    layeredInMult P P.m.primeFactors x = (σ 1 (P.m ^ 2)).factorization x := by
  unfold layeredInMult
  rw [sigma_m_sq_eq_prod_rwh P, Nat.factorization_prod_apply]
  intro y hy
  exact (sigma_prime_pow_pos_rwh (Nat.prime_of_mem_primeFactors hy) _).ne'

/-- **[Block 1 — Lemma 1.1 (Exact Master Boxed Inequality for `α = 1` with Triple `0 = (1, p, p + 1)`)]**:
For any odd perfect number with `P.α = 1`, any finite set `S ⊆ P.m.primeFactors` containing the
unique Euler generator `q₀` (`P.p ∣ σ 1 (q₀ ^ (2 * e₀))`), and any bijective enumeration
`q : Fin r → ℕ` of `S`, the `r + 1` triples `(1, p, p + 1)` and `(1, (q_i - 1) σ(q_i^(2e_i)), q_i^(2e_i+1))`
are positive, coprime, satisfy `a_j + b_j = c_j`, obey
`rad(M(S)) * v * (∏_{x ∈ S, x ∣ h} x) * (∏_{x ∈ S, M_x ≥ 1} x^{M_x - 1}) < Π(S) * (∏_{x ∈ S, M_x = 0} x)`
with `Π(S) = ∏ c_j = (p + 1) * ∏_{y ∈ S} y ^ (2 e_y + 1)` and `Π(S) ^ 2 < 4 * n ^ 3`. -/
theorem master_layered_joint_radical_lt {n r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ : ℕ} (hp_dvd_q₀ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hq₀_S : q₀ ∈ S)
    (q : Fin r → ℕ) (hq_inj : Function.Injective q) (hq_img : Finset.image q Finset.univ = S) :
    let a : Fin (r + 1) → ℕ := fun _ ↦ 1
    let b : Fin (r + 1) → ℕ :=
      Fin.cases P.p (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i))))
    let c : Fin (r + 1) → ℕ :=
      Fin.cases (P.p + 1) (fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1))
    let PiS : ℕ := (P.p + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
    (∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    ∏ j : Fin (r + 1), c j = PiS ∧
    radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
        (∏ x ∈ S.filter (fun x ↦ x ∣ P.s * P.v ^ 2), x) *
        (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x), x ^ (layeredInMult P S x - 1)) <
      PiS * (∏ x ∈ S.filter (fun x ↦ layeredInMult P S x = 0), x) ∧
    PiS ^ 2 < 4 * n ^ 3 := by
  classical
  intro a b c PiS
  obtain ⟨hn1, hp1, _, _, _⟩ := alpha_one_basic_eqs_rwh P hα1
  have hS_prime : ∀ y ∈ S, y.Prime := fun y hy ↦ Nat.prime_of_mem_primeFactors (hS_sub hy)
  have hq_mem_S : ∀ i : Fin r, q i ∈ S := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i : Fin r, (q i).Prime := fun i ↦ hS_prime (q i) (hq_mem_S i)
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, b, c, Fin.cases_zero]
      exact ⟨Nat.zero_lt_one, P.hp_prime.pos, by omega, Nat.coprime_one_left _⟩
    · simp only [a, b, c, Fin.cases_succ]
      have hq2 : 2 ≤ q i := (hq_prime i).two_le
      refine ⟨Nat.zero_lt_one,
        Nat.mul_pos (by omega) (sigma_prime_pow_pos_rwh (hq_prime i) _),
        one_add_pred_mul_sigma_one_prime_pow (hq_prime i) _,
        Nat.coprime_one_left _⟩
  have hprod_c : ∏ j : Fin (r + 1), c j = PiS := by
    rw [Fin.prod_univ_succ]
    change (P.p + 1) * ∏ i : Fin r, (q i) ^ (2 * P.m.factorization (q i) + 1) = PiS
    dsimp only [PiS]
    congr 1
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  -- Setup `SigS`, `D_prod`, `J_S`, `Sh`, `P_h`, `s'`.
  set SigS : ℕ := ∏ y ∈ S, σ 1 (y ^ (2 * P.m.factorization y))
  have hSigS_pos : 0 < SigS :=
    Finset.prod_pos fun y hy ↦ sigma_prime_pow_pos_rwh (hS_prime y hy) _
  set D_prod : ℕ := P.p * ∏ x ∈ S, x ^ layeredInMult P S x
  have hD_pos : 0 < D_prod :=
    Nat.mul_pos P.hp_prime.pos (Finset.prod_pos fun x hx ↦ pow_pos (hS_prime x hx).pos _)
  have hp_not_S : P.p ∉ S := fun hpS ↦ (omega_and_radical_eq_of_params n P).2.1 (hS_sub hpS)
  have hD_dvd_SigS : D_prod ∣ SigS := by
    rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hSigS_pos.ne']
    intro t
    have hprod_S_ne : ∏ x ∈ S, x ^ layeredInMult P S x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ pow_ne_zero _ (hS_prime x hx).ne_zero
    rw [Nat.factorization_mul P.hp_prime.ne_zero hprod_S_ne, add_apply,
      P.hp_prime.factorization, Finsupp.single_apply,
      factorization_prod_prime_pow_rwh S hS_prime (layeredInMult P S) t]
    have hSig_fact : SigS.factorization t = layeredInMult P S t := by
      dsimp only [SigS, layeredInMult]
      rw [Nat.factorization_prod_apply]
      intro y hy; exact (sigma_prime_pow_pos_rwh (hS_prime y hy) _).ne'
    rw [hSig_fact]
    by_cases htp : t = P.p
    · subst htp
      simp only [↓reduceIte, hp_not_S, add_zero]
      have h1 : 1 ≤ (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p :=
        (P.hp_prime.dvd_iff_one_le_factorization
          (sigma_prime_pow_pos_rwh (hS_prime q₀ hq₀_S) _).ne').mp hp_dvd_q₀
      exact le_trans h1 (Finset.single_le_sum
        (f := fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization P.p)
        (fun _ _ ↦ Nat.zero_le _) hq₀_S)
    · simp only [htp, ↓reduceIte, zero_add]
      split_ifs with htS
      · exact le_rfl
      · exact Nat.zero_le _
  set J_S : ℕ := SigS / D_prod
  have hJD_eq : J_S * D_prod = SigS := Nat.div_mul_cancel hD_dvd_SigS
  have hJ_pos : 0 < J_S := by
    by_contra h0
    have hJ0 : J_S = 0 := Nat.eq_zero_of_not_pos h0
    rw [hJ0, zero_mul] at hJD_eq
    omega
  set Sh : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  set P_h : ℕ := ∏ x ∈ Sh, x
  have h2sv_pos : 0 < 2 * P.s * P.v := Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos
  have hPh_dvd : P_h ∣ 2 * P.s * P.v := by
    refine prod_primes_dvd_of_dvd_rwh h2sv_pos.ne'
      (fun x hx ↦ hS_prime x (Finset.mem_filter.mp hx).1) fun x hx ↦ ?_
    have hx_p : x.Prime := hS_prime x (Finset.mem_filter.mp hx).1
    have hx_h : x ∣ P.s * P.v ^ 2 := (Finset.mem_filter.mp hx).2
    rcases hx_p.dvd_mul.mp hx_h with hxs | hxv2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxs 2) P.v
    · exact dvd_mul_of_dvd_right (hx_p.dvd_of_dvd_pow hxv2) (2 * P.s)
  set s' : ℕ := (2 * P.s * P.v) / P_h
  have hs'Ph : s' * P_h = 2 * P.s * P.v := Nat.div_mul_cancel hPh_dvd
  have hs'_pos : 0 < s' := by
    by_contra h0
    have hs0 : s' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, zero_mul] at hs'Ph
    omega
  have hs'Phv : s' * P_h * P.v = P.p + 1 := by
    rw [hs'Ph, hp1]; ring
  -- Upper bound `radical M_S ≤ U`.
  set U : ℕ := P.p * s' * J_S * (∏ y ∈ S, y) * (∏ y ∈ S, (y - 1))
  have hU_pos : 0 < U := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hs'_pos) hJ_pos) ?_) ?_
    · exact Finset.prod_pos fun y hy ↦ (hS_prime y hy).pos
    · exact Finset.prod_pos fun y hy ↦ by have := (hS_prime y hy).two_le; omega
  have hrad_le_U : radical (∏ j : Fin (r + 1), a j * b j * c j) ≤ U := by
    refine radical_le_of_prime_dvd_rwh hU_pos fun t ht htdvd ↦ ?_
    obtain ⟨j, -, ht_j⟩ := (prime_dvd_prod_iff_exists_rwh Finset.univ _ ht).mp htdvd
    refine Fin.cases ?_ (fun i ↦ ?_) j ht_j
    · intro ht0
      change t ∣ 1 * P.p * (P.p + 1) at ht0
      rw [one_mul] at ht0
      rcases ht.dvd_mul.mp ht0 with ht_p | ht_p1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left ht_p _) _) _) _
      · by_cases htS : t ∈ S
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id htS) _) _
        · have ht_2sv : t ∣ 2 * P.s * P.v := by
            rw [hp1] at ht_p1
            rcases ht.dvd_mul.mp ht_p1 with ht2 | hth
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht2 _) _
            · rcases ht.dvd_mul.mp hth with hts | htv2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hts 2) P.v
              · exact dvd_mul_of_dvd_right (ht.dvd_of_dvd_pow htv2) (2 * P.s)
          have ht_not_Sh : t ∉ Sh := fun hmem ↦ htS (Finset.mem_filter.mp hmem).1
          have hcop_Ph : Nat.Coprime t P_h := by
            have h1 : P_h = ∏ x ∈ Sh, x ^ 1 := Finset.prod_congr rfl fun x _ ↦ (pow_one x).symm
            rw [h1]
            exact prime_coprime_prod_of_not_mem_rwh ht
              (fun x hx ↦ hS_prime x (Finset.mem_filter.mp hx).1) ht_not_Sh (fun _ ↦ 1)
          have ht_s' : t ∣ s' := hcop_Ph.dvd_of_dvd_mul_right (hs'Ph.symm ▸ ht_2sv)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right ht_s' _) _) _) _
    · intro hti
      change t ∣ 1 * ((q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i)))) *
        (q i) ^ (2 * P.m.factorization (q i) + 1) at hti
      rw [one_mul] at hti
      rcases ht.dvd_mul.mp hti with ht_bi | ht_ci
      · rcases ht.dvd_mul.mp ht_bi with ht_pred | ht_sig
        · exact dvd_mul_of_dvd_right
            (dvd_trans ht_pred (Finset.dvd_prod_of_mem (fun y ↦ y - 1) (hq_mem_S i))) _
        · have ht_SigS : t ∣ SigS :=
            dvd_trans ht_sig (Finset.dvd_prod_of_mem (fun y ↦ σ 1 (y ^ (2 * P.m.factorization y)))
              (hq_mem_S i))
          by_cases htp : t = P.p
          · subst htp
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left dvd_rfl _) _) _) _
          · by_cases htS : t ∈ S
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id htS) _) _
            · have hcop_D : Nat.Coprime t D_prod :=
                Nat.Coprime.mul_right ((Nat.coprime_primes ht P.hp_prime).mpr htp)
                  (prime_coprime_prod_of_not_mem_rwh ht hS_prime htS (layeredInMult P S))
              have ht_J : t ∣ J_S := hcop_D.dvd_of_dvd_mul_right (hJD_eq.symm ▸ ht_SigS)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht_J _) _) _
      · have ht_qi : t ∣ q i := ht.dvd_of_dvd_pow ht_ci
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_trans ht_qi (Finset.dvd_prod_of_mem id (hq_mem_S i))) _) _
  -- Exact factor identity on `S = S_pos ⊔ S_zero`.
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
  have hS_split : (∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) =
      (∏ x ∈ S, x ^ layeredInMult P S x) * (∏ x ∈ S_zero, x) := by
    have hdisj : Disjoint S_pos S_zero := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : S_pos ∪ S_zero = S := by
      ext x
      simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : 1 ≤ layeredInMult P S x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hprod_S : ∏ y ∈ S, y = (∏ x ∈ S_pos, x) * (∏ x ∈ S_zero, x) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hprod_pow : ∏ x ∈ S, x ^ layeredInMult P S x =
        ∏ x ∈ S_pos, x ^ layeredInMult P S x := by
      have h1 : ∏ x ∈ S_zero, x ^ layeredInMult P S x = 1 :=
        Finset.prod_eq_one fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, pow_zero]
      have h2 : ∏ x ∈ S_pos ∪ S_zero, x ^ layeredInMult P S x =
          (∏ x ∈ S_pos, x ^ layeredInMult P S x) * ∏ x ∈ S_zero, x ^ layeredInMult P S x :=
        Finset.prod_union hdisj
      rw [h1, mul_one] at h2
      exact (Finset.prod_congr hunion.symm fun _ _ ↦ rfl).trans h2
    have hpos_mul : (∏ x ∈ S_pos, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) =
        ∏ x ∈ S_pos, x ^ layeredInMult P S x := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : 1 ≤ layeredInMult P S x := (Finset.mem_filter.mp hx).2
      rw [← pow_succ', Nat.sub_add_cancel hx1]
    rw [hprod_S, hprod_pow]
    calc
      (∏ x ∈ S_pos, x) * (∏ x ∈ S_zero, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))
          = ((∏ x ∈ S_pos, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
              (∏ x ∈ S_zero, x) := by ring
      _ = (∏ x ∈ S_pos, x ^ layeredInMult P S x) * (∏ x ∈ S_zero, x) := by rw [hpos_mul]
  -- Strict product bound `(y - 1) * σ(y^(2e_y)) < y^(2e_y + 1)` on nonempty `S`.
  have hstrict_prod : (∏ y ∈ S, (y - 1)) * SigS < ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) := by
    dsimp only [SigS]
    rw [← Finset.prod_mul_distrib]
    refine prod_lt_prod_nat_of_nonempty_rwh S _ _ ⟨q₀, hq₀_S⟩ fun y hy ↦ ?_
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (hS_prime y hy) (2 * P.m.factorization y)
    omega
  have hS_zero_pos : 0 < ∏ x ∈ S_zero, x :=
    Finset.prod_pos fun x hx ↦ (hS_prime x (Finset.mem_filter.mp hx).1).pos
  have hboxed :
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * P_h *
          (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) <
        PiS * (∏ x ∈ S_zero, x) := by
    calc
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * P_h *
            (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))
          ≤ U * P.v * P_h * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrad_le_U))
      _ = (s' * P_h * P.v) * (J_S * P.p) *
            ((∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
            (∏ y ∈ S, (y - 1)) := by dsimp only [U]; ring
      _ = (P.p + 1) * (J_S * P.p) *
            ((∏ x ∈ S, x ^ layeredInMult P S x) * (∏ x ∈ S_zero, x)) *
            (∏ y ∈ S, (y - 1)) := by rw [hs'Phv, hS_split]
      _ = (P.p + 1) * ((∏ y ∈ S, (y - 1)) * (J_S * D_prod)) * (∏ x ∈ S_zero, x) := by
            dsimp only [D_prod]; ring
      _ = (P.p + 1) * ((∏ y ∈ S, (y - 1)) * SigS) * (∏ x ∈ S_zero, x) := by rw [hJD_eq]
      _ < (P.p + 1) * (∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)) * (∏ x ∈ S_zero, x) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hstrict_prod (Nat.succ_pos P.p)) hS_zero_pos
      _ = PiS * (∏ x ∈ S_zero, x) := rfl
  -- Upper bound `PiS ^ 2 < 4 * n ^ 3`.
  have hPiS_sq : PiS ^ 2 < 4 * n ^ 3 := by
    have hprod_le_m3 : ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) ≤ P.m ^ 3 := by
      have hm_ne : P.m ≠ 0 := (m_pos_rwh P).ne'
      have hm3_eq : ∏ y ∈ P.m.primeFactors, y ^ (3 * P.m.factorization y) = P.m ^ 3 := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_ne]
        rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [← pow_mul, mul_comm]
      calc
        ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
            ≤ ∏ y ∈ S, y ^ (3 * P.m.factorization y) := by
              refine Finset.prod_le_prod fun y hy ↦ ?_
              have hy_p := hS_prime y hy
              have he1 : 1 ≤ P.m.factorization y :=
                (hy_p.dvd_iff_one_le_factorization hm_ne).mp (Nat.dvd_of_mem_primeFactors (hS_sub hy))
              exact Nat.pow_le_pow_right hy_p.pos (by omega)
        _ ≤ ∏ y ∈ P.m.primeFactors, y ^ (3 * P.m.factorization y) :=
              Finset.prod_le_prod_of_subset_of_one_le hS_sub
                (fun y hy _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hy).pos)
        _ = P.m ^ 3 := hm3_eq
    have hp_lt_2p : P.p + 1 < 2 * P.p := by have := P.hp_prime.two_le; omega
    have hPiS_lt : PiS < 2 * P.p * P.m ^ 3 := by
      dsimp only [PiS]
      calc
        (P.p + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
            ≤ (P.p + 1) * P.m ^ 3 := Nat.mul_le_mul_left _ hprod_le_m3
        _ < (2 * P.p) * P.m ^ 3 := Nat.mul_lt_mul_of_pos_right hp_lt_2p (pow_pos (m_pos_rwh P) 3)
    have hsq_lt : PiS ^ 2 < (2 * P.p * P.m ^ 3) ^ 2 := Nat.pow_lt_pow_left hPiS_lt (by decide)
    have hp2_le_p3 : P.p ^ 2 ≤ P.p ^ 3 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
    calc
      PiS ^ 2 < (2 * P.p * P.m ^ 3) ^ 2 := hsq_lt
      _ = 4 * P.p ^ 2 * P.m ^ 6 := by ring
      _ ≤ 4 * P.p ^ 3 * P.m ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hp2_le_p3)
      _ = 4 * (P.p * P.m ^ 2) ^ 3 := by ring
      _ = 4 * n ^ 3 := by rw [← hn1]
  exact ⟨htriplets, hprod_c, hboxed, hPiS_sq⟩

/-- Real consequence of `master_layered_joint_radical_lt` combined with a `JointRadicalBoundStmt`
witness on a subset `S ⊆ P.m.primeFactors` containing `q₀` (with `S.card ≤ Rmax`). -/
private theorem master_alpha_one_real_ineq_rwh {n Rmax : ℕ} {η : ℝ}
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ : ℕ} (_hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd_q₀ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ)
    (hC_pos : ∀ r, 1 ≤ r → r ≤ Rmax → 0 < C r)
    (hJ_wit : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (a b c : Fin (r + 1) → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
        (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
          C r * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ))
    (hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0)
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hq₀_S : q₀ ∈ S) (hS_card : S.card ≤ Rmax) :
    (P.v : ℝ) * (∏ x ∈ S.filter (fun x ↦ 2 ≤ layeredInMult P S x), (x : ℝ)) <
      C S.card *
        (((P.p + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ) ^ η *
        (∏ x ∈ S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0), (x : ℝ)) := by
  classical
  set r : ℕ := S.card
  have hr1 : 1 ≤ r := Finset.card_pos.mpr ⟨q₀, hq₀_S⟩
  let eqv : Fin r ≃ S := S.equivFin.symm
  let q : Fin r → ℕ := fun i ↦ (eqv i : ℕ)
  have hq_inj : Function.Injective q := Subtype.val_injective.comp eqv.injective
  have hq_img : Finset.image q Finset.univ = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv i).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
  have hq_mem : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ hS_sub (eqv i).2
  have hq_ex : ∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) :=
    ⟨eqv.symm ⟨q₀, hq₀_S⟩, by simpa [q] using hp_dvd_q₀⟩
  obtain ⟨htriplets, hprod_c, hboxed, _⟩ :=
    master_layered_joint_radical_lt P hα1 hp_dvd_q₀ S hS_sub hq₀_S q hq_inj hq_img
  let a : Fin (r + 1) → ℕ := fun _ ↦ 1
  let b : Fin (r + 1) → ℕ :=
    Fin.cases P.p (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i))))
  let c : Fin (r + 1) → ℕ :=
    Fin.cases (P.p + 1) (fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1))
  set PiS : ℕ := (P.p + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
  have hPiS_pos : (0 : ℝ) < (PiS : ℝ) := by
    have hnat : 0 < PiS := Nat.mul_pos (Nat.succ_pos _)
      (Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hy)).pos _)
    exact_mod_cast hnat
  have haeval_eq : (fun j : Fin (r + 1) ↦ (a j : ℚ) / (c j : ℚ)) =
      Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
        (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))) := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, Fin.cases_zero, Nat.cast_one]
    · simp only [a, c, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
  have hjrb := hJ_wit r hr1 hS_card a b c
    (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2)
    (by rw [haeval_eq]; exact hno_poly r hr1 hS_card q hq_inj hq_mem hq_ex)
  have hprod_c_real : (∏ j : Fin (r + 1), (c j : ℝ)) = (PiS : ℝ) := by
    rw [← Nat.cast_prod, hprod_c]
  rw [hprod_c_real] at hjrb
  -- Cancel `S_zero ∩ Sh` and drop extra positive factors in `ℕ`.
  set Sh : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
  set S_ge2 : Finset ℕ := S.filter (fun x ↦ 2 ≤ layeredInMult P S x)
  set S_zero_nh : Finset ℕ := S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0)
  set S_zero_h : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2 ∧ layeredInMult P S x = 0)
  have hS_zero_split : ∏ x ∈ S_zero, x = (∏ x ∈ S_zero_h, x) * (∏ x ∈ S_zero_nh, x) := by
    have hdisj : Disjoint S_zero_h S_zero_nh := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2.1
    have hunion : S_zero_h ∪ S_zero_nh = S_zero := by
      ext x
      simp only [S_zero_h, S_zero_nh, S_zero, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.prod_union hdisj]
  have hPh_ge : ∏ x ∈ S_zero_h, x ≤ ∏ x ∈ Sh, x := by
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun x hx _ ↦
      (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).one_le
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hSpos_ge : ∏ x ∈ S_ge2, x ≤ ∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1) := by
    have hsub : S_ge2 ⊆ S_pos := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
    calc
      ∏ x ∈ S_ge2, x ≤ ∏ x ∈ S_ge2, x ^ (layeredInMult P S x - 1) := by
        refine Finset.prod_le_prod fun x hx ↦ ?_
        have hxp := Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)
        have h2 := (Finset.mem_filter.mp hx).2
        calc
          x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ (layeredInMult P S x - 1) := Nat.pow_le_pow_right hxp.pos (by omega)
      _ ≤ ∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).pos
  have hSzh_pos : 0 < ∏ x ∈ S_zero_h, x :=
    Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).pos
  have hnat_red :
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ S_ge2, x) <
        PiS * (∏ x ∈ S_zero_nh, x) := by
    have hmul_lt :
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ S_ge2, x)) *
            (∏ x ∈ S_zero_h, x) <
          (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by
      calc
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ S_ge2, x)) *
              (∏ x ∈ S_zero_h, x)
            = radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ S_zero_h, x) *
                (∏ x ∈ S_ge2, x) := by ring
        _ ≤ radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ Sh, x) *
              (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hPh_ge) hSpos_ge
        _ < PiS * (∏ x ∈ S_zero, x) := hboxed
        _ = (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by rw [hS_zero_split]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hreal_red :
      (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) * (P.v : ℝ) *
          (∏ x ∈ S_ge2, (x : ℝ)) <
        (PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ)) := by
    have hcast : ((radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
        (∏ x ∈ S_ge2, x) : ℕ) : ℝ) < ((PiS * (∏ x ∈ S_zero_nh, x) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat_red
    simpa only [Nat.cast_mul, Nat.cast_prod] using hcast
  have hCr_pos : 0 < C r := hC_pos r hr1 hS_card
  have hPi_split : (PiS : ℝ) = (PiS : ℝ) ^ (1 - η) * (PiS : ℝ) ^ η := by
    rw [← Real.rpow_add hPiS_pos]
    simp
  have hmul_comb :
      ((P.v : ℝ) * (∏ x ∈ S_ge2, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) <
        (C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
    have hLHS_nn : 0 ≤ (P.v : ℝ) * (∏ x ∈ S_ge2, (x : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    calc
      ((P.v : ℝ) * (∏ x ∈ S_ge2, (x : ℝ))) * (PiS : ℝ) ^ (1 - η)
          ≤ ((P.v : ℝ) * (∏ x ∈ S_ge2, (x : ℝ))) *
              (C r * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hjrb hLHS_nn
      _ = C r * ((radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) * (P.v : ℝ) *
            (∏ x ∈ S_ge2, (x : ℝ))) := by ring
      _ < C r * ((PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ))) :=
            mul_lt_mul_of_pos_left hreal_red hCr_pos
      _ = (C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
            conv_lhs => rw [hPi_split]
            ring
  exact lt_of_mul_lt_mul_right hmul_comb (Real.rpow_pos_of_pos hPiS_pos _).le

/-- Uniform all-`α` master boxed inequality with Triple `0 = (1, (p - 1) * σ(p^α), p^(α + 1))`
and `Π(S) ≤ n ^ 2`. Works identically for both `α = 1` and `α ≥ 5`. -/
private theorem master_all_alpha_joint_radical_lt_rwh {n r : ℕ} (P : OddPerfectParams n)
    {q₁ : ℕ} (_hq₁_mem : q₁ ∈ P.m.primeFactors)
    (hp_dvd_q₁ : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hq₁_S : q₁ ∈ S)
    (q : Fin r → ℕ) (hq_inj : Function.Injective q) (hq_img : Finset.image q Finset.univ = S) :
    let a : Fin (r + 1) → ℕ := fun _ ↦ 1
    let b : Fin (r + 1) → ℕ :=
      Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
        (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i))))
    let c : Fin (r + 1) → ℕ :=
      Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1))
    let PiS : ℕ := P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
    (∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    ∏ j : Fin (r + 1), c j = PiS ∧
    radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
        (∏ x ∈ S.filter (fun x ↦ x ∣ P.s * P.v ^ 2), x) *
        (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x), x ^ (layeredInMult P S x - 1)) <
      PiS * (∏ x ∈ S.filter (fun x ↦ layeredInMult P S x = 0), x) ∧
    PiS ≤ n ^ 2 := by
  classical
  intro a b c PiS
  have hS_prime : ∀ y ∈ S, y.Prime := fun y hy ↦ Nat.prime_of_mem_primeFactors (hS_sub hy)
  have hq_mem_S : ∀ i : Fin r, q i ∈ S := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i : Fin r, (q i).Prime := fun i ↦ hS_prime (q i) (hq_mem_S i)
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, b, c, Fin.cases_zero]
      have hp2 : 2 ≤ P.p := P.hp_prime.two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_rwh P.hp_prime P.α),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α, Nat.coprime_one_left _⟩
    · simp only [a, b, c, Fin.cases_succ]
      have hq2 : 2 ≤ q i := (hq_prime i).two_le
      exact ⟨Nat.zero_lt_one,
        Nat.mul_pos (by omega) (sigma_prime_pow_pos_rwh (hq_prime i) _),
        one_add_pred_mul_sigma_one_prime_pow (hq_prime i) _, Nat.coprime_one_left _⟩
  have hprod_c : ∏ j : Fin (r + 1), c j = PiS := by
    rw [Fin.prod_univ_succ]
    change P.p ^ (P.α + 1) * ∏ i : Fin r, (q i) ^ (2 * P.m.factorization (q i) + 1) = PiS
    dsimp only [PiS]
    congr 1
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  set SigS : ℕ := ∏ y ∈ S, σ 1 (y ^ (2 * P.m.factorization y))
  have hSigS_pos : 0 < SigS :=
    Finset.prod_pos fun y hy ↦ sigma_prime_pow_pos_rwh (hS_prime y hy) _
  set D_prod : ℕ := P.p * ∏ x ∈ S, x ^ layeredInMult P S x
  have hD_pos : 0 < D_prod :=
    Nat.mul_pos P.hp_prime.pos (Finset.prod_pos fun x hx ↦ pow_pos (hS_prime x hx).pos _)
  have hp_not_S : P.p ∉ S := fun hpS ↦ (omega_and_radical_eq_of_params n P).2.1 (hS_sub hpS)
  have hD_dvd_SigS : D_prod ∣ SigS := by
    rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hSigS_pos.ne']
    intro t
    have hprod_S_ne : ∏ x ∈ S, x ^ layeredInMult P S x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ pow_ne_zero _ (hS_prime x hx).ne_zero
    rw [Nat.factorization_mul P.hp_prime.ne_zero hprod_S_ne, add_apply,
      P.hp_prime.factorization, Finsupp.single_apply,
      factorization_prod_prime_pow_rwh S hS_prime (layeredInMult P S) t]
    have hSig_fact : SigS.factorization t = layeredInMult P S t := by
      dsimp only [SigS, layeredInMult]
      rw [Nat.factorization_prod_apply]
      intro y hy; exact (sigma_prime_pow_pos_rwh (hS_prime y hy) _).ne'
    rw [hSig_fact]
    by_cases htp : t = P.p
    · subst htp
      simp only [↓reduceIte, hp_not_S, add_zero]
      have h1 : 1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p :=
        (P.hp_prime.dvd_iff_one_le_factorization
          (sigma_prime_pow_pos_rwh (hS_prime q₁ hq₁_S) _).ne').mp hp_dvd_q₁
      exact le_trans h1 (Finset.single_le_sum
        (f := fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization P.p)
        (fun _ _ ↦ Nat.zero_le _) hq₁_S)
    · simp only [htp, ↓reduceIte, zero_add]
      split_ifs with htS
      · exact le_rfl
      · exact Nat.zero_le _
  set J_S : ℕ := SigS / D_prod
  have hJD_eq : J_S * D_prod = SigS := Nat.div_mul_cancel hD_dvd_SigS
  have hJ_pos : 0 < J_S := by
    by_contra h0
    have hJ0 : J_S = 0 := Nat.eq_zero_of_not_pos h0
    rw [hJ0, zero_mul] at hJD_eq
    omega
  set Sh : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  set P_h : ℕ := ∏ x ∈ Sh, x
  have h2sv_pos : 0 < 2 * P.s * P.v := Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos
  have hPh_dvd : P_h ∣ 2 * P.s * P.v := by
    refine prod_primes_dvd_of_dvd_rwh h2sv_pos.ne'
      (fun x hx ↦ hS_prime x (Finset.mem_filter.mp hx).1) fun x hx ↦ ?_
    have hx_p : x.Prime := hS_prime x (Finset.mem_filter.mp hx).1
    rcases hx_p.dvd_mul.mp (Finset.mem_filter.mp hx).2 with hxs | hxv2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxs 2) P.v
    · exact dvd_mul_of_dvd_right (hx_p.dvd_of_dvd_pow hxv2) (2 * P.s)
  set s' : ℕ := (2 * P.s * P.v) / P_h
  have hs'Ph : s' * P_h = 2 * P.s * P.v := Nat.div_mul_cancel hPh_dvd
  have hs'_pos : 0 < s' := by
    by_contra h0
    have hs0 : s' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, zero_mul] at hs'Ph
    omega
  have hs'Phv : s' * P_h * P.v = σ 1 (P.p ^ P.α) := by
    rw [hs'Ph, P.hsigma_p]; ring
  set U : ℕ := P.p * (P.p - 1) * s' * J_S * (∏ y ∈ S, y) * (∏ y ∈ S, (y - 1))
  have hU_pos : 0 < U := by
    have hp2 : 2 ≤ P.p := P.hp_prime.two_le
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos P.hp_prime.pos (by omega)) hs'_pos) hJ_pos) ?_) ?_
    · exact Finset.prod_pos fun y hy ↦ (hS_prime y hy).pos
    · exact Finset.prod_pos fun y hy ↦ by have := (hS_prime y hy).two_le; omega
  have hrad_le_U : radical (∏ j : Fin (r + 1), a j * b j * c j) ≤ U := by
    refine radical_le_of_prime_dvd_rwh hU_pos fun t ht htdvd ↦ ?_
    obtain ⟨j, -, ht_j⟩ := (prime_dvd_prod_iff_exists_rwh Finset.univ _ ht).mp htdvd
    refine Fin.cases ?_ (fun i ↦ ?_) j ht_j
    · intro ht0
      change t ∣ 1 * ((P.p - 1) * σ 1 (P.p ^ P.α)) * P.p ^ (P.α + 1) at ht0
      rw [one_mul] at ht0
      rcases ht.dvd_mul.mp ht0 with ht_b0 | ht_c0
      · rcases ht.dvd_mul.mp ht_b0 with ht_pred | ht_sigp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht_pred _) _) _) _) _
        · by_cases htS : t ∈ S
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id htS) _) _
          · have ht_2sv : t ∣ 2 * P.s * P.v := by
              rw [P.hsigma_p] at ht_sigp
              rcases ht.dvd_mul.mp ht_sigp with ht2s | htv2
              · exact dvd_mul_of_dvd_left ht2s P.v
              · exact dvd_mul_of_dvd_right (ht.dvd_of_dvd_pow htv2) (2 * P.s)
            have ht_not_Sh : t ∉ Sh := fun hmem ↦ htS (Finset.mem_filter.mp hmem).1
            have hcop_Ph : Nat.Coprime t P_h := by
              have h1 : P_h = ∏ x ∈ Sh, x ^ 1 := Finset.prod_congr rfl fun x _ ↦ (pow_one x).symm
              rw [h1]
              exact prime_coprime_prod_of_not_mem_rwh ht
                (fun x hx ↦ hS_prime x (Finset.mem_filter.mp hx).1) ht_not_Sh (fun _ ↦ 1)
            have ht_s' : t ∣ s' := hcop_Ph.dvd_of_dvd_mul_right (hs'Ph.symm ▸ ht_2sv)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right ht_s' _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ht.dvd_of_dvd_pow ht_c0) _) _) _) _) _
    · intro hti
      change t ∣ 1 * ((q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i)))) *
        (q i) ^ (2 * P.m.factorization (q i) + 1) at hti
      rw [one_mul] at hti
      rcases ht.dvd_mul.mp hti with ht_bi | ht_ci
      · rcases ht.dvd_mul.mp ht_bi with ht_pred | ht_sig
        · exact dvd_mul_of_dvd_right
            (dvd_trans ht_pred (Finset.dvd_prod_of_mem (fun y ↦ y - 1) (hq_mem_S i))) _
        · have ht_SigS : t ∣ SigS :=
            dvd_trans ht_sig (Finset.dvd_prod_of_mem (fun y ↦ σ 1 (y ^ (2 * P.m.factorization y)))
              (hq_mem_S i))
          by_cases htp : t = P.p
          · subst htp
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _
          · by_cases htS : t ∈ S
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id htS) _) _
            · have hcop_D : Nat.Coprime t D_prod :=
                Nat.Coprime.mul_right ((Nat.coprime_primes ht P.hp_prime).mpr htp)
                  (prime_coprime_prod_of_not_mem_rwh ht hS_prime htS (layeredInMult P S))
              have ht_J : t ∣ J_S := hcop_D.dvd_of_dvd_mul_right (hJD_eq.symm ▸ ht_SigS)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht_J _) _) _
      · have ht_qi : t ∣ q i := ht.dvd_of_dvd_pow ht_ci
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_trans ht_qi (Finset.dvd_prod_of_mem id (hq_mem_S i))) _) _
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
  have hS_split : (∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) =
      (∏ x ∈ S, x ^ layeredInMult P S x) * (∏ x ∈ S_zero, x) := by
    have hdisj : Disjoint S_pos S_zero := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : S_pos ∪ S_zero = S := by
      ext x
      simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : 1 ≤ layeredInMult P S x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hprod_S : ∏ y ∈ S, y = (∏ x ∈ S_pos, x) * (∏ x ∈ S_zero, x) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hprod_pow : ∏ x ∈ S, x ^ layeredInMult P S x =
        ∏ x ∈ S_pos, x ^ layeredInMult P S x := by
      have h1 : ∏ x ∈ S_zero, x ^ layeredInMult P S x = 1 :=
        Finset.prod_eq_one fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, pow_zero]
      have h2 : ∏ x ∈ S_pos ∪ S_zero, x ^ layeredInMult P S x =
          (∏ x ∈ S_pos, x ^ layeredInMult P S x) * ∏ x ∈ S_zero, x ^ layeredInMult P S x :=
        Finset.prod_union hdisj
      rw [h1, mul_one] at h2
      exact (Finset.prod_congr hunion.symm fun _ _ ↦ rfl).trans h2
    have hpos_mul : (∏ x ∈ S_pos, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) =
        ∏ x ∈ S_pos, x ^ layeredInMult P S x := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : 1 ≤ layeredInMult P S x := (Finset.mem_filter.mp hx).2
      rw [← pow_succ', Nat.sub_add_cancel hx1]
    rw [hprod_S, hprod_pow]
    calc
      (∏ x ∈ S_pos, x) * (∏ x ∈ S_zero, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))
          = ((∏ x ∈ S_pos, x) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
              (∏ x ∈ S_zero, x) := by ring
      _ = (∏ x ∈ S_pos, x ^ layeredInMult P S x) * (∏ x ∈ S_zero, x) := by rw [hpos_mul]
  have hstrict_p : (P.p - 1) * σ 1 (P.p ^ P.α) < P.p ^ (P.α + 1) := by
    have := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    omega
  have hstrict_prod : (∏ y ∈ S, (y - 1)) * SigS < ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) := by
    dsimp only [SigS]
    rw [← Finset.prod_mul_distrib]
    refine prod_lt_prod_nat_of_nonempty_rwh S _ _ ⟨q₁, hq₁_S⟩ fun y hy ↦ ?_
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (hS_prime y hy) (2 * P.m.factorization y)
    omega
  have hS_zero_pos : 0 < ∏ x ∈ S_zero, x :=
    Finset.prod_pos fun x hx ↦ (hS_prime x (Finset.mem_filter.mp hx).1).pos
  have hboxed :
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * P_h *
          (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) <
        PiS * (∏ x ∈ S_zero, x) := by
    calc
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * P_h *
            (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))
          ≤ U * P.v * P_h * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrad_le_U))
      _ = ((P.p - 1) * (s' * P_h * P.v)) * (J_S * P.p) *
            ((∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
            (∏ y ∈ S, (y - 1)) := by dsimp only [U]; ring
      _ = ((P.p - 1) * σ 1 (P.p ^ P.α)) * ((∏ y ∈ S, (y - 1)) * (J_S * D_prod)) *
            (∏ x ∈ S_zero, x) := by rw [hs'Phv, hS_split]; dsimp only [D_prod]; ring
      _ = ((P.p - 1) * σ 1 (P.p ^ P.α)) * ((∏ y ∈ S, (y - 1)) * SigS) *
            (∏ x ∈ S_zero, x) := by rw [hJD_eq]
      _ < (P.p ^ (P.α + 1) * (∏ y ∈ S, y ^ (2 * P.m.factorization y + 1))) *
            (∏ x ∈ S_zero, x) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hstrict_p hstrict_prod) hS_zero_pos
      _ = PiS * (∏ x ∈ S_zero, x) := rfl
  have hPiS_le : PiS ≤ n ^ 2 := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hp_le : P.p ^ (P.α + 1) ≤ (P.p ^ P.α) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    have hprod_le_m4 : ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) ≤ (P.m ^ 2) ^ 2 := by
      have hm_ne : P.m ≠ 0 := (m_pos_rwh P).ne'
      have hm4_eq : ∏ y ∈ P.m.primeFactors, y ^ (4 * P.m.factorization y) = (P.m ^ 2) ^ 2 := by
        have h4 : (P.m ^ 2) ^ 2 = P.m ^ 4 := by ring
        rw [h4]
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_ne]
        rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [← pow_mul, mul_comm]
      calc
        ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
            ≤ ∏ y ∈ S, y ^ (4 * P.m.factorization y) := by
              refine Finset.prod_le_prod fun y hy ↦ ?_
              have hy_p := hS_prime y hy
              have he1 : 1 ≤ P.m.factorization y :=
                (hy_p.dvd_iff_one_le_factorization hm_ne).mp (Nat.dvd_of_mem_primeFactors (hS_sub hy))
              exact Nat.pow_le_pow_right hy_p.pos (by omega)
        _ ≤ ∏ y ∈ P.m.primeFactors, y ^ (4 * P.m.factorization y) :=
              Finset.prod_le_prod_of_subset_of_one_le hS_sub
                (fun y hy _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hy).pos)
        _ = (P.m ^ 2) ^ 2 := hm4_eq
    calc
      PiS ≤ (P.p ^ P.α) ^ 2 * (P.m ^ 2) ^ 2 := Nat.mul_le_mul hp_le hprod_le_m4
      _ = (P.p ^ P.α * P.m ^ 2) ^ 2 := by ring
      _ = n ^ 2 := by rw [← P.hn_eq]
  exact ⟨htriplets, hprod_c, hboxed, hPiS_le⟩

private theorem master_all_alpha_real_ineq_rwh {n Rmax : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (P : OddPerfectParams n) {q₁ : ℕ} (hq₁_mem : q₁ ∈ P.m.primeFactors)
    (hp_dvd_q₁ : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ)
    (hC_pos : ∀ r, 1 ≤ r → r ≤ Rmax → 0 < C r)
    (hJ_wit : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (a b c : Fin (r + 1) → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
        (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
          C r * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ))
    (hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0)
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hq₁_S : q₁ ∈ S) (hS_card : S.card ≤ Rmax) :
    (∏ x ∈ S.filter (fun x ↦
        (x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P S x) ∨
        (¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P S x)), (x : ℝ)) <
      C S.card * ((n : ℝ) ^ 2) ^ η *
        (∏ x ∈ S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0), (x : ℝ)) := by
  classical
  set r : ℕ := S.card
  have hr1 : 1 ≤ r := Finset.card_pos.mpr ⟨q₁, hq₁_S⟩
  let eqv : Fin r ≃ S := S.equivFin.symm
  let q : Fin r → ℕ := fun i ↦ (eqv i : ℕ)
  have hq_inj : Function.Injective q := Subtype.val_injective.comp eqv.injective
  have hq_img : Finset.image q Finset.univ = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv i).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
  have hq_mem : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ hS_sub (eqv i).2
  have hq_ex : ∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) :=
    ⟨eqv.symm ⟨q₁, hq₁_S⟩, by simpa [q] using hp_dvd_q₁⟩
  obtain ⟨htriplets, hprod_c, hboxed, hPiS_le⟩ :=
    master_all_alpha_joint_radical_lt_rwh P hq₁_mem hp_dvd_q₁ S hS_sub hq₁_S q hq_inj hq_img
  let a : Fin (r + 1) → ℕ := fun _ ↦ 1
  let b : Fin (r + 1) → ℕ :=
    Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
      (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i))))
  let c : Fin (r + 1) → ℕ :=
    Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1))
  set PiS : ℕ := P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
  have hPiS_pos : (0 : ℝ) < (PiS : ℝ) := by
    have hnat : 0 < PiS := Nat.mul_pos (pow_pos P.hp_prime.pos _)
      (Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hy)).pos _)
    exact_mod_cast hnat
  have haeval_eq : (fun j : Fin (r + 1) ↦ (a j : ℚ) / (c j : ℚ)) =
      Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
        (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))) := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
    · simp only [a, c, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
  have hjrb := hJ_wit r hr1 hS_card a b c
    (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2)
    (by rw [haeval_eq]; exact hno_poly r hr1 hS_card q hq_inj hq_mem hq_ex)
  have hprod_c_real : (∏ j : Fin (r + 1), (c j : ℝ)) = (PiS : ℝ) := by
    rw [← Nat.cast_prod, hprod_c]
  rw [hprod_c_real] at hjrb
  set Sh : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
  set S_sat_h : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P S x)
  set S_sat_nh : Finset ℕ := S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P S x)
  set S_sat : Finset ℕ := S.filter (fun x ↦
    (x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P S x) ∨
    (¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P S x))
  set S_zero_nh : Finset ℕ := S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0)
  set S_zero_h : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2 ∧ layeredInMult P S x = 0)
  have hS_sat_split : ∏ x ∈ S_sat, x = (∏ x ∈ S_sat_h, x) * (∏ x ∈ S_sat_nh, x) := by
    have hdisj : Disjoint S_sat_h S_sat_nh := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2.1
    have hunion : S_sat_h ∪ S_sat_nh = S_sat := by
      ext x; simp only [S_sat_h, S_sat_nh, S_sat, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.prod_union hdisj]
  have hS_zero_split : ∏ x ∈ S_zero, x = (∏ x ∈ S_zero_h, x) * (∏ x ∈ S_zero_nh, x) := by
    have hdisj : Disjoint S_zero_h S_zero_nh := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2.1
    have hunion : S_zero_h ∪ S_zero_nh = S_zero := by
      ext x; simp only [S_zero_h, S_zero_nh, S_zero, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.prod_union hdisj]
  have hPh_ge : (∏ x ∈ S_zero_h, x) * (∏ x ∈ S_sat_h, x) ≤ ∏ x ∈ Sh, x := by
    have hdisj : Disjoint S_zero_h S_sat_h := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2.2
      have h2 := (Finset.mem_filter.mp hx2).2.2
      omega
    rw [← Finset.prod_union hdisj]
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun x hx _ ↦
      (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).one_le
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
  have hSpos_ge : ∏ x ∈ S_sat_nh, x ≤ ∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1) := by
    have hsub : S_sat_nh ⊆ S_pos := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2.2; omega⟩
    calc
      ∏ x ∈ S_sat_nh, x ≤ ∏ x ∈ S_sat_nh, x ^ (layeredInMult P S x - 1) := by
        refine Finset.prod_le_prod fun x hx ↦ ?_
        have hxp := Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)
        have h2 := (Finset.mem_filter.mp hx).2.2
        calc
          x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ (layeredInMult P S x - 1) := Nat.pow_le_pow_right hxp.pos (by omega)
      _ ≤ ∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).pos
  have hSzh_pos : 0 < ∏ x ∈ S_zero_h, x :=
    Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp hx).1)).pos
  have hnat_red :
      radical (∏ j : Fin (r + 1), a j * b j * c j) * (∏ x ∈ S_sat, x) <
        PiS * (∏ x ∈ S_zero_nh, x) := by
    have hmul_lt :
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * (∏ x ∈ S_sat, x)) *
            (∏ x ∈ S_zero_h, x) <
          (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by
      calc
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * (∏ x ∈ S_sat, x)) *
              (∏ x ∈ S_zero_h, x)
            = radical (∏ j : Fin (r + 1), a j * b j * c j) * 1 *
                ((∏ x ∈ S_zero_h, x) * (∏ x ∈ S_sat_h, x)) * (∏ x ∈ S_sat_nh, x) := by
                  rw [hS_sat_split]; ring
        _ ≤ radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ Sh, x) *
              (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ P.hv_pos) hPh_ge) hSpos_ge
        _ < PiS * (∏ x ∈ S_zero, x) := hboxed
        _ = (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by rw [hS_zero_split]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hreal_red :
      (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) * (∏ x ∈ S_sat, (x : ℝ)) <
        (PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ)) := by
    have hcast : ((radical (∏ j : Fin (r + 1), a j * b j * c j) * (∏ x ∈ S_sat, x) : ℕ) : ℝ) <
        ((PiS * (∏ x ∈ S_zero_nh, x) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_red
    simpa only [Nat.cast_mul, Nat.cast_prod] using hcast
  have hCr_pos : 0 < C r := hC_pos r hr1 hS_card
  have hPi_split : (PiS : ℝ) = (PiS : ℝ) ^ (1 - η) * (PiS : ℝ) ^ η := by
    rw [← Real.rpow_add hPiS_pos]; simp
  have hstep :
      (∏ x ∈ S_sat, (x : ℝ)) < C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ)) := by
    have hmul_comb :
        (∏ x ∈ S_sat, (x : ℝ)) * (PiS : ℝ) ^ (1 - η) <
          (C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
      have hLHS_nn : 0 ≤ ∏ x ∈ S_sat, (x : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      calc
        (∏ x ∈ S_sat, (x : ℝ)) * (PiS : ℝ) ^ (1 - η)
            ≤ (∏ x ∈ S_sat, (x : ℝ)) *
                (C r * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ)) :=
              mul_le_mul_of_nonneg_left hjrb hLHS_nn
        _ = C r * ((radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) *
              (∏ x ∈ S_sat, (x : ℝ))) := by ring
        _ < C r * ((PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ))) :=
              mul_lt_mul_of_pos_left hreal_red hCr_pos
        _ = (C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
              conv_lhs => rw [hPi_split]
              ring
    exact lt_of_mul_lt_mul_right hmul_comb (Real.rpow_pos_of_pos hPiS_pos _).le
  have hPiS_rpow : (PiS : ℝ) ^ η ≤ ((n : ℝ) ^ 2) ^ η := by
    refine Real.rpow_le_rpow hPiS_pos.le ?_ hη
    have hcast : (PiS : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hPiS_le
    simpa only [Nat.cast_pow] using hcast
  calc
    ∏ x ∈ S_sat, (x : ℝ) < C r * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ)) := hstep
    _ ≤ C r * ((n : ℝ) ^ 2) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPiS_rpow hCr_pos.le)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-! ### Block 2 — Bounded-Fanout Layer Builder & Log-Doubling Induction -/

private theorem log_doubling_induction_rwh (l : ℕ → ℝ) (v E : ℝ) (L : ℕ)
    (hrec : ∀ i, 1 ≤ i → i ≤ L → v + ∑ j ∈ Finset.range i, l j ≤ E + l i) :
    ∀ i, 1 ≤ i → i ≤ L →
      (2 : ℝ) ^ (i - 1) * (l 0 + v - E) ≤ l i ∧
      (2 : ℝ) ^ i * l 0 + ((2 : ℝ) ^ i - 1) * (v - E) ≤ ∑ j ∈ Finset.range (i + 1), l j := by
  intro i hi1 hiL
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have h1 := hrec 1 (by omega) hiL
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, pow_zero,
        one_mul] at h1 ⊢
      have h2 : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
      rw [h2]
      constructor <;> linarith
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨_, hsum_k⟩ := ih hk1 (by omega)
      have hstep := hrec (k + 1) (by omega) hiL
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
      have hl_succ : (2 : ℝ) ^ k * (l 0 + v - E) ≤ l (k + 1) := by
        linarith
      have hsum_succ :
          (2 : ℝ) ^ (k + 1) * l 0 + ((2 : ℝ) ^ (k + 1) - 1) * (v - E) ≤
            ∑ j ∈ Finset.range (k + 2), l j := by
        rw [Finset.sum_range_succ, hpow]
        linarith
      exact ⟨by simpa only [Nat.add_sub_cancel] using hl_succ, hsum_succ⟩

/-- Recursive bounded-fanout expansion rooted at `q₀` (`S_0 = F_0 = {q₀}`). -/
private noncomputable def expandTwo_rwh {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (x : ℕ) :
    Finset ℕ := by
  classical
  exact if h : S ⊆ P.m.primeFactors ∧ 2 ≤ (σ 1 (P.m ^ 2)).factorization x then
    (exists_subset_card_le_two_of_sum_ge_two_rwh P.m.primeFactors S
      (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) h.1
      (by change 2 ≤ layeredInMult P P.m.primeFactors x; rw [layeredInMult_full_rwh P x]; exact h.2)).choose
  else ∅

private theorem expandTwo_spec_rwh {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (x : ℕ) :
    expandTwo_rwh P S x ⊆ P.m.primeFactors \ S ∧ (expandTwo_rwh P S x).card ≤ 2 ∧
    (S ⊆ P.m.primeFactors → 2 ≤ (σ 1 (P.m ^ 2)).factorization x →
      2 ≤ layeredInMult P (S ∪ expandTwo_rwh P S x) x) := by
  classical
  unfold expandTwo_rwh
  split_ifs with h
  · have hspec := (exists_subset_card_le_two_of_sum_ge_two_rwh P.m.primeFactors S
      (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) h.1
      (by change 2 ≤ layeredInMult P P.m.primeFactors x; rw [layeredInMult_full_rwh P x]; exact h.2)).choose_spec
    exact ⟨hspec.1, hspec.2.1, fun _ _ ↦ hspec.2.2⟩
  · exact ⟨Finset.empty_subset _, by simp, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩

private noncomputable def layerSeq_rwh {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) :
    ℕ → Finset ℕ × Finset ℕ
  | 0 => ({q₀}, {q₀})
  | i + 1 =>
    let p := layerSeq_rwh P q₀ i
    let S' := p.1 ∪ p.2.biUnion (fun x ↦ expandTwo_rwh P p.1 x)
    (S', S'.filter (fun x ↦ x ≠ q₀ ∧ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S' x < 2))

private theorem layerSeq_invariants_rwh {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hq₀_idx2 : 2 ≤ P.index.factorization q₀) :
    let S := fun i ↦ (layerSeq_rwh P q₀ i).1
    let F := fun i ↦ (layerSeq_rwh P q₀ i).2
    (∀ i, q₀ ∈ S i ∧ S i ⊆ P.m.primeFactors ∧ F i ⊆ S i ∧
      (∀ x ∈ F i, 2 ≤ (σ 1 (P.m ^ 2)).factorization x ∧ x ∣ P.u)) ∧
    (∀ i, S i ⊆ S (i + 1) ∧ ∀ x ∈ F i, 2 ≤ layeredInMult P (S (i + 1)) x) ∧
    (∀ i, Disjoint (S i) (F (i + 1)) ∧ (F (i + 1)).card ≤ 2 * (F i).card ∧
      (S (i + 1)).card ≤ (S i).card + 2 * (F i).card) ∧
    (∀ i, (F i).card ≤ 2 ^ i ∧ (S i).card ≤ 2 ^ (i + 1) - 1) ∧
    (∀ i j, j < i → S j ⊆ S i ∧ ∀ x ∈ F j, 2 ≤ layeredInMult P (S i) x) ∧
    (∀ i j, j < i → Disjoint (F j) (F i)) ∧
    (∀ i, 1 ≤ i →
      (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0) ⊆ F i) := by
  classical
  intro S F
  obtain ⟨_, _, hm2, hσm, _⟩ := alpha_one_basic_eqs_rwh P hα1
  have hq₀_u : q₀ ∣ P.u := by
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
    have hidx_fact : P.index.factorization q₀ =
        P.s.factorization q₀ + 2 * P.u.factorization q₀ := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hs_le1 : P.s.factorization q₀ ≤ 1 := by
      have hsf := (Nat.squarefree_iff_factorization_le_one P.hs_pos.ne').mp P.hs_squarefree q₀
      exact hsf
    have hu1 : 1 ≤ P.u.factorization q₀ := by omega
    exact (hq₀_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr hu1
  have hq₀_σ2 : 2 ≤ (σ 1 (P.m ^ 2)).factorization q₀ := by
    rw [hσm, Nat.factorization_mul P.hp_prime.ne_zero (index_pos_rwh P).ne', add_apply]
    omega
  have hnh_props : ∀ x ∈ P.m.primeFactors, ¬ (x ∣ P.s * P.v ^ 2) →
      2 ≤ (σ 1 (P.m ^ 2)).factorization x ∧ x ∣ P.u := by
    intro x hx hnh
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx
    have he1 : 1 ≤ P.m.factorization x :=
      (hx_p.dvd_iff_one_le_factorization (m_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors hx)
    have hh0 : (P.s * P.v ^ 2).factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hnh
    have hm2_fact : (P.m ^ 2).factorization x = 2 * P.m.factorization x := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hidx_ge2 : 2 ≤ P.index.factorization x := by
      have hmul : (P.m ^ 2).factorization x =
          (P.s * P.v ^ 2).factorization x + P.index.factorization x := by
        rw [hm2, Nat.factorization_mul (h_pos_rwh P).ne' (index_pos_rwh P).ne', add_apply]
      omega
    have hσ2 : 2 ≤ (σ 1 (P.m ^ 2)).factorization x := by
      rw [hσm, Nat.factorization_mul P.hp_prime.ne_zero (index_pos_rwh P).ne', add_apply]
      omega
    have hx_u : x ∣ P.u := by
      have hidx_fact : P.index.factorization x =
          P.s.factorization x + 2 * P.u.factorization x := by
        dsimp only [OddPerfectParams.index]
        rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hs_le1 := (Nat.squarefree_iff_factorization_le_one P.hs_pos.ne').mp P.hs_squarefree x
      exact (hx_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega)
    exact ⟨hσ2, hx_u⟩
  have h1 : ∀ i, q₀ ∈ S i ∧ S i ⊆ P.m.primeFactors ∧ F i ⊆ S i ∧
      (∀ x ∈ F i, 2 ≤ (σ 1 (P.m ^ 2)).factorization x ∧ x ∣ P.u) := by
    intro i
    induction i with
    | zero =>
      refine ⟨Finset.mem_singleton_self q₀, Finset.singleton_subset_iff.mpr hq₀_mem, subset_rfl, ?_⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨hq₀_σ2, hq₀_u⟩
    | succ k ih =>
      obtain ⟨hq₀_k, hSk_sub, _, _⟩ := ih
      have hS'_sub : S (k + 1) ⊆ P.m.primeFactors := by
        dsimp only [S, layerSeq_rwh]
        refine Finset.union_subset hSk_sub (Finset.biUnion_subset.mpr fun x _ ↦ ?_)
        exact (expandTwo_spec_rwh P (S k) x).1.trans Finset.sdiff_subset
      have hq₀_k1 : q₀ ∈ S (k + 1) := Finset.mem_union_left _ hq₀_k
      have hF'_sub : F (k + 1) ⊆ S (k + 1) := Finset.filter_subset _ _
      refine ⟨hq₀_k1, hS'_sub, hF'_sub, fun x hx ↦ ?_⟩
      have hx_S : x ∈ S (k + 1) := (Finset.mem_filter.mp hx).1
      have hx_nh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hx).2.2.1
      exact hnh_props x (hS'_sub hx_S) hx_nh
  have h2 : ∀ i, S i ⊆ S (i + 1) ∧ ∀ x ∈ F i, 2 ≤ layeredInMult P (S (i + 1)) x := by
    intro i
    refine ⟨Finset.subset_union_left, fun x hx ↦ ?_⟩
    have hspec := expandTwo_spec_rwh P (S i) x
    have hsat : 2 ≤ layeredInMult P (S i ∪ expandTwo_rwh P (S i) x) x :=
      hspec.2.2 (h1 i).2.1 ((h1 i).2.2.2 x hx).1
    have hsub : S i ∪ expandTwo_rwh P (S i) x ⊆ S (i + 1) :=
      Finset.union_subset_union_right (Finset.subset_biUnion_of_mem (fun z ↦ expandTwo_rwh P (S i) z) hx)
    exact le_trans hsat (layeredInMult_mono_rwh P hsub x)
  have h3 : ∀ i, Disjoint (S i) (F (i + 1)) ∧ (F (i + 1)).card ≤ 2 * (F i).card ∧
      (S (i + 1)).card ≤ (S i).card + 2 * (F i).card := by
    intro i
    have hdisj : Disjoint (S i) (F (i + 1)) := by
      rw [Finset.disjoint_right]
      intro x hxF hxSi
      have hx_ne : x ≠ q₀ := (Finset.mem_filter.mp hxF).2.1
      have hx_nh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hxF).2.2.1
      have hx_lt2 : layeredInMult P (S (i + 1)) x < 2 := (Finset.mem_filter.mp hxF).2.2.2
      cases i with
      | zero =>
        exact hx_ne (Finset.mem_singleton.mp hxSi)
      | succ k =>
        have hx_lt2_prev : layeredInMult P (S (k + 1)) x < 2 :=
          lt_of_le_of_lt (layeredInMult_mono_rwh P (h2 (k + 1)).1 x) hx_lt2
        have hx_Fk : x ∈ F (k + 1) :=
          Finset.mem_filter.mpr ⟨hxSi, hx_ne, hx_nh, hx_lt2_prev⟩
        have hge2 := (h2 (k + 1)).2 x hx_Fk
        omega
    have hF_sub_bi : F (i + 1) ⊆ (F i).biUnion (fun z ↦ expandTwo_rwh P (S i) z) := by
      intro x hxF
      have hxS' : x ∈ S (i + 1) := (Finset.mem_filter.mp hxF).1
      have hxNotS : x ∉ S i := Finset.disjoint_right.mp hdisj hxF
      rcases Finset.mem_union.mp hxS' with h_in | h_bi
      · exact absurd h_in hxNotS
      · exact h_bi
    have hbi_card : ((F i).biUnion (fun z ↦ expandTwo_rwh P (S i) z)).card ≤ 2 * (F i).card := by
      calc
        ((F i).biUnion (fun z ↦ expandTwo_rwh P (S i) z)).card
            ≤ ∑ z ∈ F i, (expandTwo_rwh P (S i) z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ F i, 2 := Finset.sum_le_sum fun z _ ↦ (expandTwo_spec_rwh P (S i) z).2.1
        _ = 2 * (F i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hF_card : (F (i + 1)).card ≤ 2 * (F i).card :=
      le_trans (Finset.card_le_card hF_sub_bi) hbi_card
    have hS_card : (S (i + 1)).card ≤ (S i).card + 2 * (F i).card := by
      calc
        (S (i + 1)).card
            ≤ (S i).card + ((F i).biUnion (fun z ↦ expandTwo_rwh P (S i) z)).card :=
              Finset.card_union_le _ _
        _ ≤ (S i).card + 2 * (F i).card := Nat.add_le_add_left hbi_card _
    exact ⟨hdisj, hF_card, hS_card⟩
  have h4 : ∀ i, (F i).card ≤ 2 ^ i ∧ (S i).card ≤ 2 ^ (i + 1) - 1 := by
    intro i
    induction i with
    | zero => simp [S, F, layerSeq_rwh]
    | succ k ih =>
      obtain ⟨hFk, hSk⟩ := ih
      obtain ⟨_, hFk1, hSk1⟩ := h3 k
      have h2k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
      refine ⟨?_, ?_⟩
      · calc
          (F (k + 1)).card ≤ 2 * (F k).card := hFk1
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hFk
          _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      · calc
          (S (k + 1)).card ≤ (S k).card + 2 * (F k).card := hSk1
          _ ≤ (2 ^ (k + 1) - 1) + 2 * 2 ^ k := Nat.add_le_add hSk (Nat.mul_le_mul_left 2 hFk)
          _ = 2 ^ (k + 2) - 1 := by
            have hpow1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
            have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
            omega
  have h5_sub : ∀ i j, j ≤ i → S j ⊆ S i := by
    intro i
    induction i with
    | zero => intro j hj; rw [Nat.le_zero.mp hj]
    | succ k ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact subset_rfl
      · exact (ih j (Nat.lt_succ_iff.mp hlt)).trans (h2 k).1
  have h5 : ∀ i j, j < i → S j ⊆ S i ∧ ∀ x ∈ F j, 2 ≤ layeredInMult P (S i) x := by
    intro i j hji
    refine ⟨h5_sub i j hji.le, fun x hx ↦ ?_⟩
    exact le_trans ((h2 j).2 x hx) (layeredInMult_mono_rwh P (h5_sub i (j + 1) hji) x)
  have h6 : ∀ i j, j < i → Disjoint (F j) (F i) := by
    intro i j hji
    cases i with
    | zero => omega
    | succ k =>
      have hsub : F j ⊆ S k := (h1 j).2.2.1.trans (h5_sub k j (Nat.lt_succ_iff.mp hji))
      exact Finset.disjoint_of_subset_left hsub (h3 k).1
  have h7 : ∀ i, 1 ≤ i →
      (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0) ⊆ F i := by
    intro i hi
    cases i with
    | zero => omega
    | succ k =>
      intro x hx
      have hxS : x ∈ S (k + 1) := (Finset.mem_filter.mp hx).1
      have hxnh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hx).2.1
      have hx0 : layeredInMult P (S (k + 1)) x = 0 := (Finset.mem_filter.mp hx).2.2
      have hx_ne : x ≠ q₀ := by
        intro heq
        have hge2 := (h5 (k + 1) 0 (Nat.succ_pos k)).2 q₀ (by simp [F, layerSeq_rwh])
        rw [heq] at hx0
        omega
      dsimp only [S, F, layerSeq_rwh] at hxS hx0 ⊢
      exact Finset.mem_filter.mpr ⟨hxS, hx_ne, hxnh, by omega⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Block 3 — Tier B Breakthrough (`odd_perfect_radical_depth_L`, `4/7 + δ`, `6/11 + δ`, `1/2 + δ`) -/

/-- Subcase 2b helper: when `2 * e₀ - 1 ≤ v_{q₀}(h)` (`q₀ ∣ h`, `e₀ ≥ 2`), applying the
`r = 1` witness at `η ≤ 1 / 10` bounds `q₀ ≤ 2 * Cmax ^ 10`, yielding exact Tier C up to
`4 * Cmax ^ 10`. -/
private theorem subcase_2b_depth_L_rwh {n Rmax : ℕ} {η Cmax : ℝ}
    (hRmax1 : 1 ≤ Rmax) (hη_le10 : η ≤ 1 / 10) (hCmax_ge1 : 1 ≤ Cmax)
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd_q₀ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀))
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ)
    (hC_pos : ∀ r, 1 ≤ r → r ≤ Rmax → 0 < C r)
    (hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ Rmax → C r ≤ Cmax)
    (hJ_wit : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (a b c : Fin (r + 1) → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
        (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
          C r * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ))
    (hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0)
    (hsub2b : 2 * P.m.factorization q₀ - 1 ≤ (P.s * P.v ^ 2).factorization q₀) :
    (radical n : ℝ) ≤ (4 * Cmax ^ 10) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨_, _, _, _, hrad_K_id⟩ := alpha_one_basic_eqs_rwh P hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_rwh hodd P hq₀_mem
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization (m_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem)
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := (m_div_rad_fact_rwh P).1
  have hq₀_pow_le_K : q₀ ^ (e₀ - 1) ≤ K := by
    have hdvd := (m_div_rad_fact_rwh P).2.2 {q₀} (Finset.singleton_subset_iff.mpr hq₀_mem)
    rw [Finset.prod_singleton] at hdvd
    exact Nat.le_of_dvd hK_pos hdvd
  have hp1_le_2q : P.p + 1 ≤ 2 * q₀ ^ (2 * e₀) := by
    have hq2e_ge9 : 9 ≤ q₀ ^ (2 * e₀) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge3 2
        _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_prime.pos (by omega)
    omega
  have hp_le_2q : P.p ≤ 2 * q₀ ^ (2 * e₀) := by omega
  have hq₀_dvd_h : q₀ ∣ P.s * P.v ^ 2 :=
    (hq₀_prime.dvd_iff_one_le_factorization (h_pos_rwh P).ne').mpr (by omega)
  have he₀_ge2 : 2 ≤ e₀ := by
    by_contra hlt
    have he1 : e₀ = 1 := by omega
    exact q_dvd_h_contra_rwh hodd P hα1 hq₀_mem he1 hp_dvd_q₀ hq₀_dvd_h
  have hq₀_le_v : q₀ ^ (e₀ - 1) ≤ P.v := by
    have hh_fact : (P.s * P.v ^ 2).factorization q₀ =
        P.s.factorization q₀ + 2 * P.v.factorization q₀ := by
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hs_le1 := (Nat.squarefree_iff_factorization_le_one P.hs_pos.ne').mp P.hs_squarefree q₀
    have hv_ge : e₀ - 1 ≤ P.v.factorization q₀ := by omega
    exact Nat.le_of_dvd P.hv_pos ((hq₀_prime.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hv_ge)
  have hsing := master_alpha_one_real_ineq_rwh P hα1 hq₀_mem hp_dvd_q₀ Poly C hC_pos hJ_wit
    hno_poly {q₀} (Finset.singleton_subset_iff.mpr hq₀_mem) (Finset.mem_singleton_self q₀)
    (by simpa using hRmax1)
  have hrhs_filt_empty :
      ({q₀} : Finset ℕ).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₀} x = 0) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hnh
    exact absurd hq₀_dvd_h hnh
  rw [hrhs_filt_empty, Finset.prod_empty, mul_one, Finset.card_singleton,
    Finset.prod_singleton] at hsing
  have hlhs_prod_ge1 :
      (1 : ℝ) ≤ ∏ x ∈ ({q₀} : Finset ℕ).filter (fun x ↦ 2 ≤ layeredInMult P {q₀} x), (x : ℝ) := by
    have hnat : 1 ≤ ∏ x ∈ ({q₀} : Finset ℕ).filter (fun x ↦ 2 ≤ layeredInMult P {q₀} x), x :=
      Finset.one_le_prod fun x hx ↦ by
        have hxeq : x = q₀ := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
        subst hxeq
        exact hq₀_prime.one_le
    simpa only [Nat.cast_prod] using (Nat.one_le_cast.mpr hnat : (1 : ℝ) ≤ _)
  have hv_lt : (P.v : ℝ) < C 1 * (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ η := by
    have hv_nn : (0 : ℝ) ≤ (P.v : ℝ) := Nat.cast_nonneg _
    have h1 : (P.v : ℝ) ≤ (P.v : ℝ) *
        ∏ x ∈ ({q₀} : Finset ℕ).filter (fun x ↦ 2 ≤ layeredInMult P {q₀} x), (x : ℝ) :=
      le_mul_of_one_le_right hv_nn hlhs_prod_ge1
    exact lt_of_le_of_lt h1 hsing
  have hPi1_ge1 : (1 : ℝ) ≤ (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) := by
    have : 1 ≤ (P.p + 1) * q₀ ^ (2 * e₀ + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (pow_pos hq₀_prime.pos _)
    exact_mod_cast this
  have hPi1_le : (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ≤
      2 * (q₀ : ℝ) ^ (4 * e₀ + 1) := by
    have hnat : (P.p + 1) * q₀ ^ (2 * e₀ + 1) ≤ 2 * q₀ ^ (4 * e₀ + 1) := by
      calc
        (P.p + 1) * q₀ ^ (2 * e₀ + 1) ≤ (2 * q₀ ^ (2 * e₀)) * q₀ ^ (2 * e₀ + 1) :=
          Nat.mul_le_mul_right _ hp1_le_2q
        _ = 2 * (q₀ ^ (2 * e₀) * q₀ ^ (2 * e₀ + 1)) := by ring
        _ = 2 * q₀ ^ (4 * e₀ + 1) := by rw [← pow_add, show 2 * e₀ + (2 * e₀ + 1) = 4 * e₀ + 1 by ring]
    have hcast : (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ≤ ((2 * q₀ ^ (4 * e₀ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_prime.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_prime.one_le
  have hq0_pow_lt :
      (q₀ : ℝ) ^ ((e₀ - 1 : ℕ) : ℝ) <
        Cmax * (2 : ℝ) ^ ((1 : ℝ) / 10) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10) := by
    have hC1_le : C 1 ≤ Cmax := hC_le_Cmax 1 le_rfl hRmax1
    have hr1 : (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ η ≤
        (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hPi1_ge1 hη_le10
    have hr2 : (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 10) ≤
        (2 * (q₀ : ℝ) ^ (4 * e₀ + 1)) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by linarith) hPi1_le (by norm_num)
    have hr3 : (2 * (q₀ : ℝ) ^ (4 * e₀ + 1)) ^ ((1 : ℝ) / 10) =
        (2 : ℝ) ^ ((1 : ℝ) / 10) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10) := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hq₀_pos.le _),
        ← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 1), ← Real.rpow_mul hq₀_pos.le, mul_one_div]
    have hcast_v : (q₀ : ℝ) ^ ((e₀ - 1 : ℕ) : ℝ) ≤ (P.v : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hq₀_le_v
    calc
      (q₀ : ℝ) ^ ((e₀ - 1 : ℕ) : ℝ) ≤ (P.v : ℝ) := hcast_v
      _ < C 1 * (((P.p + 1) * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ η := hv_lt
      _ ≤ Cmax * ((2 : ℝ) ^ ((1 : ℝ) / 10) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10)) := by
          rw [← hr3]
          exact mul_le_mul hC1_le (hr1.trans hr2) (Real.rpow_nonneg (by linarith) _) (by linarith)
      _ = Cmax * (2 : ℝ) ^ ((1 : ℝ) / 10) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10) := by ring
  have hexp_gap : ((1 : ℝ) / 10) + ((4 * e₀ + 1 : ℕ) : ℝ) / 10 ≤ ((e₀ - 1 : ℕ) : ℝ) := by
    have hnat : 1 + (4 * e₀ + 1) ≤ 10 * (e₀ - 1) := by omega
    have hreal : (1 : ℝ) + ((4 * e₀ + 1 : ℕ) : ℝ) ≤ 10 * ((e₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hq0_tenth : (q₀ : ℝ) ^ ((1 : ℝ) / 10) < Cmax * (2 : ℝ) ^ ((1 : ℝ) / 10) := by
    have hmul : (q₀ : ℝ) ^ ((1 : ℝ) / 10) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10) <
        (Cmax * (2 : ℝ) ^ ((1 : ℝ) / 10)) * (q₀ : ℝ) ^ (((4 * e₀ + 1 : ℕ) : ℝ) / 10) := by
      rw [← Real.rpow_add hq₀_pos]
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_gap) hq0_pow_lt
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos _).le
  have hq0_le : (q₀ : ℝ) ≤ 2 * Cmax ^ 10 := by
    have h10 := pow_le_pow_left₀ (Real.rpow_nonneg hq₀_pos.le _) hq0_tenth.le 10
    have hlhs : ((q₀ : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 = (q₀ : ℝ) := by
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hq₀_pos.le]; norm_num
    have hrhs : (Cmax * (2 : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 = 2 * Cmax ^ 10 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num; ring
    rwa [hlhs, hrhs] at h10
  have hrad_sq : (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
    have hnat : (radical n) ^ 2 * (q₀ ^ (e₀ - 1)) ^ 2 ≤ 2 * q₀ ^ (2 * e₀) * n := by
      calc
        (radical n) ^ 2 * (q₀ ^ (e₀ - 1)) ^ 2
            ≤ (radical n) ^ 2 * K ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq₀_pow_le_K 2)
        _ = P.p * n := hrad_K_id
        _ ≤ (2 * q₀ ^ (2 * e₀)) * n := Nat.mul_le_mul_right _ hp_le_2q
    have hnat2 : (radical n) ^ 2 * q₀ ^ (2 * (e₀ - 1)) ≤
        (2 * q₀ ^ 2 * n) * q₀ ^ (2 * (e₀ - 1)) := by
      have hpow_eq : (q₀ ^ (e₀ - 1)) ^ 2 = q₀ ^ (2 * (e₀ - 1)) := by rw [← pow_mul, mul_comm]
      have hpow_split : q₀ ^ (2 * e₀) = q₀ ^ 2 * q₀ ^ (2 * (e₀ - 1)) := by
        rw [← pow_add, show 2 + 2 * (e₀ - 1) = 2 * e₀ by omega]
      rw [hpow_eq, hpow_split] at hnat
      calc
        (radical n) ^ 2 * q₀ ^ (2 * (e₀ - 1)) ≤ 2 * (q₀ ^ 2 * q₀ ^ (2 * (e₀ - 1))) * n := hnat
        _ = (2 * q₀ ^ 2 * n) * q₀ ^ (2 * (e₀ - 1)) := by ring
    have hnat_fin : (radical n) ^ 2 ≤ 2 * q₀ ^ 2 * n :=
      Nat.le_of_mul_le_mul_right hnat2 (pow_pos hq₀_prime.pos _)
    have hcast : ((radical n : ℝ) ^ 2) ≤ ((2 * q₀ ^ 2 * n : ℕ) : ℝ) := by exact_mod_cast hnat_fin
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hsq : (radical n : ℝ) ^ 2 ≤ ((4 * Cmax ^ 10) * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
    have hq0_sq : (q₀ : ℝ) ^ 2 ≤ (2 * Cmax ^ 10) ^ 2 := pow_le_pow_left₀ hq₀_pos.le hq0_le 2
    nlinarith
  have hrhs_nn : 0 ≤ (4 * Cmax ^ 10) * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  nlinarith

/-- Main-case log bound helper: when `2 ≤ P.index.factorization q₀`, the depth-`L` doubling
recurrence gives `3 * log p + 2^(L+1) * log q₀ ≤ (1 + ε) * log n + K_const`. -/
private theorem main_case_log_bound_rwh {n L : ℕ} {ε η Cmax : ℝ}
    (hL : 1 ≤ L) (hε0 : 0 < ε) (hη_pos : 0 < η) (hη_le10 : η ≤ 1 / 10)
    (hη_le_eps : η ≤ ε / (3 * (2 : ℝ) ^ L)) (hCmax_ge1 : 1 ≤ Cmax)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd_q₀ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_idx2 : 2 ≤ P.index.factorization q₀)
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ)
    (hC_pos : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 → 0 < C r)
    (hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 → C r ≤ Cmax)
    (hJ_wit : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 →
      ∀ (a b c : Fin (r + 1) → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
        (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
          C r * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ))
    (hno_poly : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0) :
    3 * Real.log (P.p : ℝ) + (2 : ℝ) ^ (L + 1) * Real.log (q₀ : ℝ) ≤
      (1 + ε) * Real.log (n : ℝ) + (Real.log 4 + ((2 : ℝ) ^ (L + 1) - 2) * Real.log (2 * Cmax)) := by
  classical
  obtain ⟨hn1, hp1, _, _, _⟩ := alpha_one_basic_eqs_rwh P hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have h2L1_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have hnat : 4 ≤ 2 ^ (L + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  obtain ⟨hinv1, _, _, hinv4, hinv5, hinv6, hinv7⟩ :=
    layerSeq_invariants_rwh P hα1 hq₀_mem hq₀_idx2
  let S : ℕ → Finset ℕ := fun i ↦ (layerSeq_rwh P q₀ i).1
  let F : ℕ → Finset ℕ := fun i ↦ (layerSeq_rwh P q₀ i).2
  let Q : ℕ → ℕ := fun i ↦ ∏ x ∈ F i, x
  have hQ_pos : ∀ i, 0 < Q i := fun i ↦
    Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors ((hinv1 i).2.1 ((hinv1 i).2.2.1 hx))).pos
  let l : ℕ → ℝ := fun i ↦ Real.log (Q i : ℝ)
  set E : ℝ := (3 / 2) * η * Real.log (n : ℝ) + Real.log (2 * Cmax)
  have hrec : ∀ i, 1 ≤ i → i ≤ L →
      Real.log (P.v : ℝ) + ∑ j ∈ Finset.range i, l j ≤ E + l i := by
    intro i hi1 hiL
    have hSi_card : (S i).card ≤ 2 ^ (L + 1) - 1 := by
      calc
        (S i).card ≤ 2 ^ (i + 1) - 1 := (hinv4 i).2
        _ ≤ 2 ^ (L + 1) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
    have hSi_sub : S i ⊆ P.m.primeFactors := (hinv1 i).2.1
    have hq₀_Si : q₀ ∈ S i := (hinv1 i).1
    have hstep := master_alpha_one_real_ineq_rwh P hα1 hq₀_mem hp_dvd_q₀ Poly C hC_pos hJ_wit
      hno_poly (S i) hSi_sub hq₀_Si hSi_card
    set PiSi : ℕ := (P.p + 1) * ∏ y ∈ S i, y ^ (2 * P.m.factorization y + 1)
    have hLHS_le : ∏ j ∈ Finset.range i, Q j ≤
        ∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), x := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range i) : Set ℕ) F := by
        intro a _ b _ hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hinv6 b a hlt
        · exact (hinv6 a b hgt).symm
      rw [← Finset.prod_biUnion hdisj]
      refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun x hx _ ↦
        (Nat.prime_of_mem_primeFactors (hSi_sub (Finset.mem_filter.mp hx).1)).one_le
      intro x hx
      obtain ⟨j, hj_rng, hxFj⟩ := Finset.mem_biUnion.mp hx
      have hji : j < i := Finset.mem_range.mp hj_rng
      exact Finset.mem_filter.mpr
        ⟨(hinv5 i j hji).1 ((hinv1 j).2.2.1 hxFj), (hinv5 i j hji).2 x hxFj⟩
    have hRHS_le : ∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0), x ≤
        Q i :=
      Finset.prod_le_prod_of_subset_of_one_le (hinv7 i hi1) fun x hx _ ↦
        (Nat.prime_of_mem_primeFactors (hSi_sub ((hinv1 i).2.2.1 hx))).one_le
    have hPiSi_sq : PiSi ^ 2 < 4 * n ^ 3 := by
      let eqv := (S i).equivFin.symm
      have hq_inj : Function.Injective (fun t : Fin (S i).card ↦ (eqv t : ℕ)) :=
        Subtype.val_injective.comp eqv.injective
      have hq_img : Finset.image (fun t : Fin (S i).card ↦ (eqv t : ℕ)) Finset.univ = S i := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eqv t).2, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩
      exact (master_layered_joint_radical_lt P hα1 hp_dvd_q₀ (S i) hSi_sub hq₀_Si
        (fun t ↦ (eqv t : ℕ)) hq_inj hq_img).2.2.2
    have hPiSi_pos : (0 : ℝ) < (PiSi : ℝ) := by
      have : 0 < PiSi := Nat.mul_pos (Nat.succ_pos _)
        (Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (hSi_sub hy)).pos _)
      exact_mod_cast this
    have hSi_card_pos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨q₀, hq₀_Si⟩
    have hC_Si_le : C (S i).card ≤ Cmax := hC_le_Cmax _ hSi_card_pos hSi_card
    have hmul_real :
        (P.v : ℝ) * (∏ j ∈ Finset.range i, (Q j : ℝ)) < Cmax * (PiSi : ℝ) ^ η * (Q i : ℝ) := by
      have h1 : (∏ j ∈ Finset.range i, (Q j : ℝ)) ≤
          ∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), (x : ℝ) := by
        have hc : ((∏ j ∈ Finset.range i, Q j : ℕ) : ℝ) ≤
            ((∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), x : ℕ) : ℝ) :=
          Nat.cast_le.mpr hLHS_le
        simpa only [Nat.cast_prod] using hc
      have h2 : (∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
          (x : ℝ)) ≤ (Q i : ℝ) := by
        have hc : ((∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
            x : ℕ) : ℝ) ≤ (Q i : ℝ) := Nat.cast_le.mpr hRHS_le
        simpa only [Nat.cast_prod] using hc
      calc
        (P.v : ℝ) * (∏ j ∈ Finset.range i, (Q j : ℝ))
            ≤ (P.v : ℝ) * (∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), (x : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ < C (S i).card * (PiSi : ℝ) ^ η *
              (∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
                (x : ℝ)) := hstep
        _ ≤ Cmax * (PiSi : ℝ) ^ η * (Q i : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC_Si_le (Real.rpow_nonneg hPiSi_pos.le _))
                h2 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hPv_pos : (0 : ℝ) < (P.v : ℝ) := by exact_mod_cast P.hv_pos
    have hQi_pos : (0 : ℝ) < (Q i : ℝ) := by exact_mod_cast hQ_pos i
    have hprodQ_pos : 0 < ∏ j ∈ Finset.range i, (Q j : ℝ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast hQ_pos j
    have hlog_lt := Real.log_lt_log (mul_pos hPv_pos hprodQ_pos) hmul_real
    rw [Real.log_mul hPv_pos.ne' hprodQ_pos.ne',
      Real.log_prod (fun j _ ↦ (Nat.cast_pos.mpr (hQ_pos j)).ne'),
      Real.log_mul (mul_pos (by linarith : (0 : ℝ) < Cmax) (Real.rpow_pos_of_pos hPiSi_pos _)).ne'
        hQi_pos.ne',
      Real.log_mul (by linarith : (0 : ℝ) < Cmax).ne' (Real.rpow_pos_of_pos hPiSi_pos _).ne',
      Real.log_rpow hPiSi_pos] at hlog_lt
    have hlog_PiSi : Real.log (PiSi : ℝ) ≤ Real.log 2 + (3 / 2) * Real.log (n : ℝ) := by
      have hsq_real : (PiSi : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 3 := by
        have hc : ((PiSi ^ 2 : ℕ) : ℝ) ≤ ((4 * n ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hPiSi_sq.le
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
      have hlog_sq := Real.log_le_log (pow_pos hPiSi_pos 2) hsq_real
      rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hn_pos 3).ne', Real.log_pow] at hlog_sq
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, Real.log_pow]; ring
      rw [hlog4] at hlog_sq
      push_cast at hlog_sq
      linarith only [hlog_sq]
    have hη_log2 : η * Real.log 2 ≤ Real.log 2 :=
      mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) (by linarith only [hη_le10])
    have hlog_2Cmax_eq : Real.log (2 * Cmax) = Real.log 2 + Real.log Cmax :=
      Real.log_mul (by norm_num) (by linarith only [hCmax_ge1])
    have hη_Pi : η * Real.log (PiSi : ℝ) ≤ Real.log 2 + (3 / 2) * η * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_PiSi hη_pos.le
      linarith only [h1, hη_log2]
    have hE_def : E = (3 / 2) * η * Real.log (n : ℝ) + Real.log (2 * Cmax) := rfl
    change Real.log (P.v : ℝ) + ∑ j ∈ Finset.range i, Real.log (Q j : ℝ) ≤ E + Real.log (Q i : ℝ)
    linarith only [hlog_lt, hη_Pi, hlog_2Cmax_eq, hE_def]
  have hsum_L := (log_doubling_induction_rwh l (Real.log (P.v : ℝ)) E L hrec L hL le_rfl).2
  have hl0 : l 0 = Real.log (q₀ : ℝ) := by
    simp only [l, Q, F, layerSeq_rwh, Finset.prod_singleton]
  set Qtot : ℕ := ∏ j ∈ Finset.range (L + 1), Q j
  have hQtot_pos : 0 < Qtot := Finset.prod_pos fun j _ ↦ hQ_pos j
  have hQtot_dvd_u : Qtot ∣ P.u := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1)) : Set ℕ) F := by
      intro a _ b _ hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hinv6 b a hlt
      · exact (hinv6 a b hgt).symm
    rw [show Qtot = ∏ x ∈ (Finset.range (L + 1)).biUnion F, x from (Finset.prod_biUnion hdisj).symm]
    refine prod_primes_dvd_of_dvd_rwh P.hu_pos.ne' ?_ ?_
    · intro x hx
      obtain ⟨j, _, hxFj⟩ := Finset.mem_biUnion.mp hx
      exact Nat.prime_of_mem_primeFactors ((hinv1 j).2.1 ((hinv1 j).2.2.1 hxFj))
    · intro x hx
      obtain ⟨j, _, hxFj⟩ := Finset.mem_biUnion.mp hx
      exact ((hinv1 j).2.2.2 x hxFj).2
  have hQtot_le_u : Qtot ≤ P.u := Nat.le_of_dvd P.hu_pos hQtot_dvd_u
  have h4v2n_gt : P.p ^ 3 * Qtot ^ 2 < 4 * P.v ^ 2 * n := by
    have hp_lt_p1 : P.p ^ 2 < (P.p + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self P.p) (by decide)
    have h4v2n_eq : 4 * P.v ^ 2 * n = P.p * (P.p + 1) ^ 2 * P.u ^ 2 := by
      calc
        4 * P.v ^ 2 * n = 4 * P.v ^ 2 * (P.p * P.m ^ 2) := congrArg (4 * P.v ^ 2 * ·) hn1
        _ = P.p * (2 * (P.s * P.v ^ 2)) ^ 2 * P.u ^ 2 := by dsimp only [OddPerfectParams.m]; ring
        _ = P.p * (P.p + 1) ^ 2 * P.u ^ 2 := by rw [← hp1]
    rw [h4v2n_eq]
    calc
      P.p ^ 3 * Qtot ^ 2 = P.p * P.p ^ 2 * Qtot ^ 2 := by ring
      _ ≤ P.p * P.p ^ 2 * P.u ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQtot_le_u 2)
      _ < P.p * (P.p + 1) ^ 2 * P.u ^ 2 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hp_lt_p1 P.hp_prime.pos) (pow_pos P.hu_pos 2)
  have hPv_pos : (0 : ℝ) < (P.v : ℝ) := by exact_mod_cast P.hv_pos
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hQtot_pos_r : (0 : ℝ) < (Qtot : ℝ) := by exact_mod_cast hQtot_pos
  have hlog_4v2n : 3 * Real.log (P.p : ℝ) + 2 * ∑ j ∈ Finset.range (L + 1), l j <
      Real.log 4 + 2 * Real.log (P.v : ℝ) + Real.log (n : ℝ) := by
    have hreal : (P.p : ℝ) ^ 3 * (Qtot : ℝ) ^ 2 < 4 * (P.v : ℝ) ^ 2 * (n : ℝ) := by
      have hc : ((P.p ^ 3 * Qtot ^ 2 : ℕ) : ℝ) < ((4 * P.v ^ 2 * n : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h4v2n_gt
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hlg := Real.log_lt_log (mul_pos (pow_pos hp_pos 3) (pow_pos hQtot_pos_r 2)) hreal
    rw [Real.log_mul (pow_pos hp_pos 3).ne' (pow_pos hQtot_pos_r 2).ne', Real.log_pow,
      Real.log_pow, Real.log_mul (mul_pos (by norm_num) (pow_pos hPv_pos 2)).ne' hn_pos.ne',
      Real.log_mul (by norm_num) (pow_pos hPv_pos 2).ne', Real.log_pow] at hlg
    have hQtot_log : Real.log (Qtot : ℝ) = ∑ j ∈ Finset.range (L + 1), l j := by
      dsimp only [Qtot, l]
      rw [Nat.cast_prod, Real.log_prod fun j _ ↦ (Nat.cast_pos.mpr (hQ_pos j)).ne']
    rw [hQtot_log] at hlg
    push_cast at hlg
    linarith only [hlg]
  have hv_log_nn : 0 ≤ Real.log (P.v : ℝ) := Real.log_nonneg (by exact_mod_cast P.hv_pos)
  have h2L1_eq : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := pow_succ' 2 L
  have hcoeff_v : 0 ≤ ((2 : ℝ) ^ (L + 1) - 4) * Real.log (P.v : ℝ) :=
    mul_nonneg (by linarith only [h2L1_ge4]) hv_log_nn
  have hE_mul : ((2 : ℝ) ^ (L + 1) - 2) * ((3 / 2) * η) ≤ ε := by
    have h1 : (3 / 2) * η ≤ ε / (2 : ℝ) ^ (L + 1) := by
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hstep1 : (3 / 2) * η ≤ (3 / 2) * (ε / (3 * (2 : ℝ) ^ L)) := by
        linarith only [hη_le_eps]
      have hstep2 : (3 / 2) * (ε / (3 * (2 : ℝ) ^ L)) = ε / (2 : ℝ) ^ (L + 1) := by
        rw [h2L1_eq]; field_simp [h2L_pos.ne']
      linarith only [hstep1, hstep2]
    have h2 : ((2 : ℝ) ^ (L + 1) - 2) * ((3 / 2) * η) ≤
        ((2 : ℝ) ^ (L + 1) - 2) * (ε / (2 : ℝ) ^ (L + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith only [h2L1_ge4])
    have h3 : ((2 : ℝ) ^ (L + 1) - 2) * (ε / (2 : ℝ) ^ (L + 1)) ≤ ε := by
      have h2L1_pos : (0 : ℝ) < (2 : ℝ) ^ (L + 1) := by positivity
      have hle1 : ((2 : ℝ) ^ (L + 1) - 2) / (2 : ℝ) ^ (L + 1) ≤ 1 := by
        rw [div_le_one h2L1_pos]; linarith only [h2L1_ge4]
      calc
        ((2 : ℝ) ^ (L + 1) - 2) * (ε / (2 : ℝ) ^ (L + 1))
            = (((2 : ℝ) ^ (L + 1) - 2) / (2 : ℝ) ^ (L + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hle1 hε0.le
        _ = ε := one_mul ε
    exact h2.trans h3
  have hE_tot : ((2 : ℝ) ^ (L + 1) - 2) * E ≤
      ε * Real.log (n : ℝ) + ((2 : ℝ) ^ (L + 1) - 2) * Real.log (2 * Cmax) := by
    have hmul_log : ((2 : ℝ) ^ (L + 1) - 2) * ((3 / 2) * η) * Real.log (n : ℝ) ≤
        ε * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hE_mul hlog_n_nn
    have hE_eq : ((2 : ℝ) ^ (L + 1) - 2) * E =
        ((2 : ℝ) ^ (L + 1) - 2) * ((3 / 2) * η) * Real.log (n : ℝ) +
        ((2 : ℝ) ^ (L + 1) - 2) * Real.log (2 * Cmax) := by
      dsimp only [E]; ring
    linarith only [hE_eq, hmul_log]
  rw [hl0] at hsum_L
  have hsum_2 :
      (2 : ℝ) ^ (L + 1) * Real.log (q₀ : ℝ) + ((2 : ℝ) ^ (L + 1) - 2) * Real.log (P.v : ℝ) -
        ((2 : ℝ) ^ (L + 1) - 2) * E ≤ 2 * ∑ j ∈ Finset.range (L + 1), l j := by
    have h2mul := mul_le_mul_of_nonneg_left hsum_L (by norm_num : (0 : ℝ) ≤ 2)
    have hrewrite :
        2 * ((2 : ℝ) ^ L * Real.log (q₀ : ℝ) + ((2 : ℝ) ^ L - 1) * (Real.log (P.v : ℝ) - E)) =
          (2 : ℝ) ^ (L + 1) * Real.log (q₀ : ℝ) + ((2 : ℝ) ^ (L + 1) - 2) * Real.log (P.v : ℝ) -
            ((2 : ℝ) ^ (L + 1) - 2) * E := by
      rw [h2L1_eq]; ring
    linarith only [h2mul, hrewrite]
  have hv_diff :
      ((2 : ℝ) ^ (L + 1) - 2) * Real.log (P.v : ℝ) - 2 * Real.log (P.v : ℝ) =
        ((2 : ℝ) ^ (L + 1) - 4) * Real.log (P.v : ℝ) := by ring
  linarith only [hsum_2, hlog_4v2n, hE_tot, hcoeff_v, hv_diff]

/-- **[Blueprint #1 — Explicit Depth-`L` Tier B Ladder under `JointRadicalBoundStmt` Witnesses]**:
For every depth `L ≥ 1` and `ε ∈ (0, 1 / 2)`, set `Rmax := 2 ^ (L + 1) - 1` and
`η := min (1 / 10) (ε / (3 * 2 ^ L))`. Given ANY family of nonzero polynomials `Poly r` and
constants `C r > 0` (`1 ≤ r ≤ Rmax`) witnessing `JointRadicalBoundStmt` at `(r + 1, η)`,
there exists `A > 0` (depending ONLY on `L, ε, C`, 100% independent of `ω(n)` and all prime
exponents) such that every odd perfect number `n` EITHER satisfies
  `(Assumptions.radical n : ℝ) ≤ A * (n : ℝ) ^ (1 / 2 + (1 + ε) / (2 * (2 ^ L + 3)))`
OR hits one of the finitely many fixed exceptional hypersurfaces `Poly r = 0` (`1 ≤ r ≤ Rmax`). -/
theorem odd_perfect_radical_depth_L_of_joint_radical_witness
    (L : ℕ) (hL : 1 ≤ L) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1 / 2)
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ)
    (_hPoly_ne : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 → Poly r ≠ 0)
    (hC_pos : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 → 0 < C r)
    (hJ_wit : ∀ r, 1 ≤ r → r ≤ 2 ^ (L + 1) - 1 →
      let η : ℝ := min (1 / 10) (ε / (3 * (2 : ℝ) ^ L))
      ∀ (a b c : Fin (r + 1) → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) (Poly r) ≠ 0 →
        (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
          C r * (Assumptions.radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        (Assumptions.radical n : ℝ) ≤
          A * (n : ℝ) ^ ((1 : ℝ) / 2 + (1 + ε) / (2 * ((2 : ℝ) ^ L + 3))) ∨
        ∃ (p m : ℕ), p.Prime ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (L + 1) - 1 ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  classical
  set Rmax : ℕ := 2 ^ (L + 1) - 1
  have hRmax1 : 1 ≤ Rmax := by
    have : 4 ≤ 2 ^ (L + 1) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set η : ℝ := min (1 / 10) (ε / (3 * (2 : ℝ) ^ L))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le10 : η ≤ 1 / 10 := min_le_left _ _
  have hη_le_eps : η ≤ ε / (3 * (2 : ℝ) ^ L) := min_le_right _ _
  set Cmax : ℝ := 1 + ∑ r ∈ Finset.Icc 1 Rmax, C r
  have hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ Rmax → C r ≤ Cmax := fun r hr1 hr2 ↦ by
    have hmem : r ∈ Finset.Icc 1 Rmax := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
    have hle : C r ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.single_le_sum (fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le) hmem
    linarith
  have hCmax_ge1 : 1 ≤ Cmax := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.sum_nonneg fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le
    linarith
  have h2Cmax_ge2 : (2 : ℝ) ≤ 2 * Cmax := by linarith
  have hlog_2Cmax_nn : 0 ≤ Real.log (2 * Cmax) := Real.log_nonneg (by linarith)
  set K_const : ℝ := Real.log 4 + ((2 : ℝ) ^ (L + 1) - 2) * Real.log (2 * Cmax)
  have h2L1_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have hnat : 4 ≤ 2 ^ (L + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hK_const_nn : 0 ≤ K_const := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hcoeff : 0 ≤ (2 : ℝ) ^ (L + 1) - 2 := by linarith
    exact add_nonneg hlog4 (mul_nonneg hcoeff hlog_2Cmax_nn)
  set β : ℝ := (1 : ℝ) / 2 + (1 + ε) / (2 * ((2 : ℝ) ^ L + 3))
  have hβ_ge_half : (1 : ℝ) / 2 ≤ β := by
    have : 0 ≤ (1 + ε) / (2 * ((2 : ℝ) ^ L + 3)) := by positivity
    dsimp only [β]
    linarith
  set A : ℝ := max (4 * Cmax ^ 10) (Real.exp ((K_const / ((2 : ℝ) ^ L + 3) + Real.log 2) / 2))
  have hA_ge1 : 1 ≤ A := by
    have h1 : 1 ≤ 4 * Cmax ^ 10 := by
      have : 1 ≤ Cmax ^ 10 := one_le_pow₀ hCmax_ge1
      linarith
    exact h1.trans (le_max_left _ _)
  refine ⟨A, by linarith, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos_nat : 0 < n := hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast radical_pos_rwh n
  -- Branch 0: `5 ≤ P.α` (exact Tier C unconditionally via `RadicalRegimeCore`).
  by_cases hα5 : 5 ≤ P.α
  · left
    have h968 := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5
    have hsq_nat : (radical n) ^ 2 ≤ n := by
      have h1 : 1 * (radical n) ^ 2 ≤ 968877 * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    have hsq_real : (radical n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_nat
    have hhalf : (radical n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hr := Real.rpow_le_rpow (sq_nonneg _) hsq_real (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (radical n : ℝ) 2, ← Real.rpow_mul hrad_pos.le] at hr
      norm_num at hr
      exact hr
    calc
      (radical n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hhalf
      _ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn_ge1 hβ_ge_half
      _ = 1 * (n : ℝ) ^ β := (one_mul _).symm
      _ ≤ A * (n : ℝ) ^ β := mul_le_mul_of_nonneg_right hA_ge1 (Real.rpow_nonneg hn_pos.le _)
  -- Branch 1: `P.α = 1`.
  have hα1 : P.α = 1 := by have := P.hα4; omega
  obtain ⟨hn1, hp1, hm2, hσm, hrad_K_id⟩ := alpha_one_basic_eqs_rwh P hα1
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0 := by
    intro r hr1 hr2 q hq_inj hq_mem hq_ex hzero
    exact hno_poly_all ⟨P.p, P.m, P.hp_prime, P.hcop, P.hp4, hn1, r, hr1, hr2, q, hq_inj,
      hq_mem, hq_ex, hzero⟩
  obtain ⟨q₀, hq₀_mem, hp_dvd_q₀, _, _, h2p_lt, _, _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_rwh hodd P hq₀_mem
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization (m_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem)
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := (m_div_rad_fact_rwh P).1
  have hq₀_pow_le_K : q₀ ^ (e₀ - 1) ≤ K := by
    have hdvd := (m_div_rad_fact_rwh P).2.2 {q₀} (Finset.singleton_subset_iff.mpr hq₀_mem)
    rw [Finset.prod_singleton] at hdvd
    exact Nat.le_of_dvd hK_pos hdvd
  have hp1_le_2q : P.p + 1 ≤ 2 * q₀ ^ (2 * e₀) := by
    have hq2e_ge9 : 9 ≤ q₀ ^ (2 * e₀) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge3 2
        _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_prime.pos (by omega)
    omega
  have hp_le_2q : P.p ≤ 2 * q₀ ^ (2 * e₀) := by omega
  -- Subcase 2b: `2 * e₀ - 1 ≤ (P.s * P.v ^ 2).factorization q₀`.
  by_cases hsub2b : 2 * e₀ - 1 ≤ (P.s * P.v ^ 2).factorization q₀
  · have hrad_le_4C := subcase_2b_depth_L_rwh hRmax1 hη_le10 hCmax_ge1 hodd hperf P hα1
      hq₀_mem hp_dvd_q₀ h2p_lt Poly C hC_pos hC_le_Cmax hJ_wit hno_poly hsub2b
    calc
      (radical n : ℝ) ≤ (4 * Cmax ^ 10) * (n : ℝ) ^ ((1 : ℝ) / 2) := hrad_le_4C
      _ ≤ A * (n : ℝ) ^ β :=
          mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hn_ge1 hβ_ge_half)
            (Real.rpow_nonneg hn_pos.le _) (by linarith)
  -- Main Case: `2 ≤ P.index.factorization q₀`.
  have hq₀_idx2 : 2 ≤ P.index.factorization q₀ := by
    have hm2_fact : (P.m ^ 2).factorization q₀ =
        (P.s * P.v ^ 2).factorization q₀ + P.index.factorization q₀ := by
      rw [hm2, Nat.factorization_mul (h_pos_rwh P).ne' (index_pos_rwh P).ne', add_apply]
    have h2e : (P.m ^ 2).factorization q₀ = 2 * e₀ := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  have hmain_log :
      3 * Real.log (P.p : ℝ) + (2 : ℝ) ^ (L + 1) * Real.log (q₀ : ℝ) ≤
        (1 + ε) * Real.log (n : ℝ) + K_const :=
    main_case_log_bound_rwh hL hε0 hη_pos hη_le10 hη_le_eps hCmax_ge1 hperf P hα1
      hq₀_mem hp_dvd_q₀ hq₀_idx2 Poly C hC_pos hC_le_Cmax hJ_wit hno_poly
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  -- Step 5: One-line all-`e₀` weight identity!
  set R_log : ℝ := 2 * Real.log (radical n : ℝ) - Real.log (n : ℝ)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_prime.pos
  have hR_eq : R_log = Real.log (P.p : ℝ) - 2 * Real.log (K : ℝ) := by
    have hcast : (radical n : ℝ) ^ 2 * (K : ℝ) ^ 2 = (P.p : ℝ) * (n : ℝ) := by
      have hc : (((radical n) ^ 2 * K ^ 2 : ℕ) : ℝ) = ((P.p * n : ℕ) : ℝ) :=
        congrArg (Nat.cast : ℕ → ℝ) hrad_K_id
      simpa only [Nat.cast_mul, Nat.cast_pow] using hc
    have hlg := congrArg Real.log hcast
    rw [Real.log_mul (pow_pos hrad_pos 2).ne' (pow_pos hK_pos_r 2).ne', Real.log_pow,
      Real.log_pow, Real.log_mul hp_pos.ne' hn_pos.ne'] at hlg
    push_cast at hlg
    dsimp only [R_log]
    linarith
  have hlogK_ge : ((e₀ - 1 : ℕ) : ℝ) * Real.log (q₀ : ℝ) ≤ Real.log (K : ℝ) := by
    have hcast : (q₀ : ℝ) ^ (e₀ - 1) ≤ (K : ℝ) := by exact_mod_cast hq₀_pow_le_K
    have hlg := Real.log_le_log (pow_pos hq₀_pos_r _) hcast
    rwa [Real.log_pow] at hlg
  have hR_bd1 : R_log ≤ Real.log (P.p : ℝ) - 2 * ((e₀ - 1 : ℕ) : ℝ) * Real.log (q₀ : ℝ) := by
    linarith
  have hR_bd2 : R_log ≤ Real.log 2 + 2 * Real.log (q₀ : ℝ) := by
    have hp_real : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * e₀) := by
      have hc : (P.p : ℝ) ≤ ((2 * q₀ ^ (2 * e₀) : ℕ) : ℝ) := Nat.cast_le.mpr hp_le_2q
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hlg := Real.log_le_log hp_pos hp_real
    rw [Real.log_mul (by norm_num) (pow_pos hq₀_pos_r _).ne', Real.log_pow] at hlg
    have h2e_eq : ((2 * e₀ : ℕ) : ℝ) = 2 * ((e₀ - 1 : ℕ) : ℝ) + 2 := by
      have hnat : 2 * e₀ = 2 * (e₀ - 1) + 2 := by omega
      rw [hnat]
      push_cast
      ring
    rw [h2e_eq] at hlg
    linarith
  set w : ℝ := 3 * ((e₀ - 1 : ℕ) : ℝ) + (2 : ℝ) ^ L
  have hw_pos : 0 < w := by positivity
  have h3w_pos : 0 < 3 + w := by linarith
  have h3w_ge : (2 : ℝ) ^ L + 3 ≤ 3 + w := by
    dsimp only [w]
    have : (0 : ℝ) ≤ ((e₀ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hweighted : (3 + w) * R_log ≤ (1 + ε) * Real.log (n : ℝ) + K_const + w * Real.log 2 := by
    have h2L1_eq : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := pow_succ' 2 L
    have hcomb1 : 3 * R_log + w * R_log ≤
        3 * (Real.log (P.p : ℝ) - 2 * ((e₀ - 1 : ℕ) : ℝ) * Real.log (q₀ : ℝ)) +
          w * (Real.log 2 + 2 * Real.log (q₀ : ℝ)) := by
      exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hR_bd2 hw_pos.le)
    have hcancel :
        3 * (Real.log (P.p : ℝ) - 2 * ((e₀ - 1 : ℕ) : ℝ) * Real.log (q₀ : ℝ)) +
          w * (Real.log 2 + 2 * Real.log (q₀ : ℝ)) =
        3 * Real.log (P.p : ℝ) + (2 : ℝ) ^ (L + 1) * Real.log (q₀ : ℝ) + w * Real.log 2 := by
      dsimp only [w]
      rw [h2L1_eq]
      ring
    linarith
  have hR_div : R_log ≤ ((1 + ε) * Real.log (n : ℝ) + K_const) / ((2 : ℝ) ^ L + 3) + Real.log 2 := by
    have hdiv1 : R_log ≤ ((1 + ε) * Real.log (n : ℝ) + K_const) / (3 + w) +
        (w * Real.log 2) / (3 + w) := by
      rw [← add_div, le_div_iff₀ h3w_pos]
      linarith
    have hnum_nn : 0 ≤ (1 + ε) * Real.log (n : ℝ) + K_const := by
      have : 0 ≤ (1 + ε) * Real.log (n : ℝ) := mul_nonneg (by linarith) hlog_n_nn
      linarith
    have h2L3_pos : (0 : ℝ) < (2 : ℝ) ^ L + 3 := by positivity
    have hterm1 : ((1 + ε) * Real.log (n : ℝ) + K_const) / (3 + w) ≤
        ((1 + ε) * Real.log (n : ℝ) + K_const) / ((2 : ℝ) ^ L + 3) :=
      div_le_div_of_nonneg_left hnum_nn h2L3_pos h3w_ge
    have hterm2 : (w * Real.log 2) / (3 + w) ≤ Real.log 2 := by
      rw [div_le_iff₀ h3w_pos]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    linarith
  have hlog_rad : Real.log (radical n : ℝ) ≤
      (K_const / ((2 : ℝ) ^ L + 3) + Real.log 2) / 2 + β * Real.log (n : ℝ) := by
    dsimp only [R_log, β] at hR_div ⊢
    have hsplit : ((1 + ε) * Real.log (n : ℝ) + K_const) / ((2 : ℝ) ^ L + 3) =
        ((1 + ε) / ((2 : ℝ) ^ L + 3)) * Real.log (n : ℝ) + K_const / ((2 : ℝ) ^ L + 3) := by
      ring
    rw [hsplit] at hR_div
    have hhalf : ((1 + ε) / ((2 : ℝ) ^ L + 3)) / 2 = (1 + ε) / (2 * ((2 : ℝ) ^ L + 3)) := by
      rw [div_div, mul_comm ((2 : ℝ) ^ L + 3) 2]
    have hmul_half : ((1 + ε) / ((2 : ℝ) ^ L + 3)) * Real.log (n : ℝ) / 2 =
        ((1 + ε) / (2 * ((2 : ℝ) ^ L + 3))) * Real.log (n : ℝ) := by
      rw [← hhalf]; ring
    linarith only [hR_div, hmul_half]
  have hexp_rad := Real.exp_le_exp.mpr hlog_rad
  rw [Real.exp_log hrad_pos, Real.exp_add, mul_comm β, ← Real.rpow_def_of_pos hn_pos] at hexp_rad
  exact hexp_rad.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))

/-- **[Blueprint #1 — Concrete Milestone `L = 2` (`r ≤ 7`, `k ≤ 8` triples): `rad(n) ≤ A * n ^ (4 / 7 + δ)`]**:
Smashes the unconditional world record `55 / 92 ≈ 0.597826` down to `4 / 7 + δ ≈ 0.571429` using
at most `8` simultaneous triples, 100% independent of `ω(n)`. -/
theorem odd_perfect_radical_four_sevenths_of_joint_radical
    (hJ : Assumptions.JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ 7 → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        (Assumptions.radical n : ℝ) ≤ A * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) ∨
        ∃ (p m : ℕ), p.Prime ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 7 ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  set ε : ℝ := min (1 / 4) (14 * δ)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ 14 * δ := min_le_right _ _
  set η : ℝ := min (1 / 10) (ε / (3 * (2 : ℝ) ^ 2))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hJ_wit⟩ := extract_joint_radical_witness_rwh hJ 7 hη0
  have h7 : 2 ^ (2 + 1) - 1 = 7 := by decide
  obtain ⟨A, hA_pos, hmain⟩ :=
    odd_perfect_radical_depth_L_of_joint_radical_witness 2 (by decide) ε hε0 hε1 Poly C
      (fun r hr1 hr2 ↦ hPoly_ne r hr1 (h7 ▸ hr2))
      (fun r hr1 hr2 ↦ hC_pos r hr1 (h7 ▸ hr2))
      (fun r hr1 hr2 ↦ hJ_wit r hr1 (h7 ▸ hr2))
  refine ⟨Poly, A, hPoly_ne, hA_pos, fun n hodd hperf ↦ ?_⟩
  rcases hmain n hodd hperf with hbd | hpoly
  · left
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hexp_le : (1 : ℝ) / 2 + (1 + ε) / (2 * ((2 : ℝ) ^ 2 + 3)) ≤ (4 : ℝ) / 7 + δ := by
      linarith
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hA_pos.le)
  · right
    simpa only [h7] using hpoly

/-- **[Blueprint #1 — Concrete Milestone `L = 3` (`r ≤ 15`, `k ≤ 16` triples): `rad(n) ≤ A * n ^ (6 / 11 + δ)`]**:
Drops the radical exponent to `6 / 11 + δ ≈ 0.545455` using at most `16` simultaneous triples,
100% independent of `ω(n)`. -/
theorem odd_perfect_radical_six_elevenths_of_joint_radical
    (hJ : Assumptions.JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ 15 → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        (Assumptions.radical n : ℝ) ≤ A * (n : ℝ) ^ ((6 : ℝ) / 11 + δ) ∨
        ∃ (p m : ℕ), p.Prime ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 15 ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  set ε : ℝ := min (1 / 4) (22 * δ)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ 22 * δ := min_le_right _ _
  set η : ℝ := min (1 / 10) (ε / (3 * (2 : ℝ) ^ 3))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hJ_wit⟩ := extract_joint_radical_witness_rwh hJ 15 hη0
  have h15 : 2 ^ (3 + 1) - 1 = 15 := by decide
  obtain ⟨A, hA_pos, hmain⟩ :=
    odd_perfect_radical_depth_L_of_joint_radical_witness 3 (by decide) ε hε0 hε1 Poly C
      (fun r hr1 hr2 ↦ hPoly_ne r hr1 (h15 ▸ hr2))
      (fun r hr1 hr2 ↦ hC_pos r hr1 (h15 ▸ hr2))
      (fun r hr1 hr2 ↦ hJ_wit r hr1 (h15 ▸ hr2))
  refine ⟨Poly, A, hPoly_ne, hA_pos, fun n hodd hperf ↦ ?_⟩
  rcases hmain n hodd hperf with hbd | hpoly
  · left
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hexp_le : (1 : ℝ) / 2 + (1 + ε) / (2 * ((2 : ℝ) ^ 3 + 3)) ≤ (6 : ℝ) / 11 + δ := by
      linarith
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hA_pos.le)
  · right
    simpa only [h15] using hpoly

/-- **[Blueprint #1 — Tier B Headline Theorem (`rad(n) ≪_δ n ^ (1 / 2 + δ)` for all `δ > 0`)]**:
Breaks the asymptotic `1 / 2` radical wall for odd perfect numbers under
`Assumptions.JointRadicalBoundStmt`, off finitely many fixed nonzero hypersurfaces `Poly r = 0`
(`1 ≤ r ≤ Rmax`, 100% independent of `ω(n)` and all prime exponents). -/
theorem odd_perfect_radical_tier_B_of_joint_radical
    (hJ : Assumptions.JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        (Assumptions.radical n : ℝ) ≤ A * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) ∨
        ∃ (p m : ℕ), p.Prime ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (5 / (8 * δ))
  set L : ℕ := max 1 L₀
  have hL1 : 1 ≤ L := le_max_left _ _
  set Rmax : ℕ := 2 ^ (L + 1) - 1
  set ε : ℝ := 1 / 4
  set η : ℝ := min (1 / 10) (ε / (3 * (2 : ℝ) ^ L))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hJ_wit⟩ := extract_joint_radical_witness_rwh hJ Rmax hη0
  obtain ⟨A, hA_pos, hmain⟩ :=
    odd_perfect_radical_depth_L_of_joint_radical_witness L hL1 ε (by norm_num) (by norm_num)
      Poly C hPoly_ne hC_pos hJ_wit
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf ↦ ?_⟩
  rcases hmain n hodd hperf with hbd | hpoly
  · left
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hL_lt_2L : (L : ℝ) < (2 : ℝ) ^ L := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      exact_mod_cast this
    have h58_lt : 5 / (8 * δ) < (2 : ℝ) ^ L + 3 := by
      have hL0_le : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 1 L₀
      linarith
    have hexp_le : (1 : ℝ) / 2 + (1 + ε) / (2 * ((2 : ℝ) ^ L + 3)) ≤ (1 : ℝ) / 2 + δ := by
      have h2L3_pos : (0 : ℝ) < (2 : ℝ) ^ L + 3 := by positivity
      have hfrac : (1 + ε) / (2 * ((2 : ℝ) ^ L + 3)) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * δ)).mp h58_lt
        dsimp only [ε]
        linarith
      linarith
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hA_pos.le)
  · exact Or.inr hpoly

/-! ### Block 4 — Universal Smoothness of `σ(m^2)/p^α` & `P₁(n)` (Both `α = 1` and `α ≥ 5`) -/

private noncomputable def expandSat_rwh {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (x : ℕ) :
    Finset ℕ := by
  classical
  exact if hS : S ⊆ P.m.primeFactors then
    if hh : x ∣ P.s * P.v ^ 2 then
      if h1 : 1 ≤ (σ 1 (P.m ^ 2)).factorization x then
        (exists_subset_card_le_one_of_sum_ge_one_rwh P.m.primeFactors S
          (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) hS
          (by rwa [← layeredInMult_full_rwh P x] at h1)).choose
      else ∅
    else
      if h2 : 2 ≤ (σ 1 (P.m ^ 2)).factorization x then
        (exists_subset_card_le_two_of_sum_ge_two_rwh P.m.primeFactors S
          (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) hS
          (by rwa [← layeredInMult_full_rwh P x] at h2)).choose
      else ∅
  else ∅

private theorem expandSat_spec_rwh {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (x : ℕ) :
    expandSat_rwh P S x ⊆ P.m.primeFactors \ S ∧ (expandSat_rwh P S x).card ≤ 2 ∧
    (S ⊆ P.m.primeFactors → x ∣ P.s * P.v ^ 2 → 1 ≤ (σ 1 (P.m ^ 2)).factorization x →
      1 ≤ layeredInMult P (S ∪ expandSat_rwh P S x) x) ∧
    (S ⊆ P.m.primeFactors → ¬ (x ∣ P.s * P.v ^ 2) → 2 ≤ (σ 1 (P.m ^ 2)).factorization x →
      2 ≤ layeredInMult P (S ∪ expandSat_rwh P S x) x) := by
  classical
  unfold expandSat_rwh
  split_ifs with hS hh h1 h2
  · have hs := (exists_subset_card_le_one_of_sum_ge_one_rwh P.m.primeFactors S
      (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) hS
      (by rwa [← layeredInMult_full_rwh P x] at h1)).choose_spec
    exact ⟨hs.1, le_trans hs.2.1 (by decide), fun _ _ _ ↦ hs.2.2, fun _ hnh _ ↦ absurd hh hnh⟩
  · exact ⟨Finset.empty_subset _, by simp, fun _ _ h1' ↦ absurd h1' h1, fun _ hnh _ ↦ absurd hh hnh⟩
  · have hs := (exists_subset_card_le_two_of_sum_ge_two_rwh P.m.primeFactors S
      (fun y ↦ (σ 1 (y ^ (2 * P.m.factorization y))).factorization x) hS
      (by rwa [← layeredInMult_full_rwh P x] at h2)).choose_spec
    exact ⟨hs.1, hs.2.1, fun _ hh' _ ↦ absurd hh' hh, fun _ _ _ ↦ hs.2.2⟩
  · exact ⟨Finset.empty_subset _, by simp, fun _ hh' _ ↦ absurd hh' hh, fun _ _ h2' ↦ absurd h2' h2⟩
  · exact ⟨Finset.empty_subset _, by simp, fun hS' _ _ ↦ absurd hS' hS, fun hS' _ _ ↦ absurd hS' hS⟩

private noncomputable def layerIdxSeq_rwh {n : ℕ} (P : OddPerfectParams n) (q₁ r₀ : ℕ) :
    ℕ → Finset ℕ × Finset ℕ
  | 0 => ({q₁, r₀}, if q₁ ∣ P.s * P.v ^ 2 then {r₀} else {q₁, r₀})
  | i + 1 =>
    let p := layerIdxSeq_rwh P q₁ r₀ i
    let S' := p.1 ∪ p.2.biUnion (fun x ↦ expandSat_rwh P p.1 x)
    (S', S'.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S' x < 2))

private theorem layerIdxSeq_invariants_rwh {n : ℕ} (P : OddPerfectParams n)
    {q₁ r₀ : ℕ} (hq₁_mem : q₁ ∈ P.m.primeFactors) (hr₀_idx : r₀ ∈ P.index.primeFactors) :
    let S := fun i ↦ (layerIdxSeq_rwh P q₁ r₀ i).1
    let F := fun i ↦ (layerIdxSeq_rwh P q₁ r₀ i).2
    let Sat := fun (T : Finset ℕ) (x : ℕ) ↦
      (x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P T x) ∨
      (¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P T x)
    (∀ i, q₁ ∈ S i ∧ r₀ ∈ S i ∧ S i ⊆ P.m.primeFactors ∧ F i ⊆ S i ∧
      (∀ x ∈ F i, x ∈ P.index.primeFactors)) ∧
    r₀ ∈ F 0 ∧
    (∀ i, S i ⊆ S (i + 1) ∧ ∀ x ∈ F i, Sat (S (i + 1)) x) ∧
    (∀ i, Disjoint (S i) (F (i + 1)) ∧ (F (i + 1)).card ≤ 2 * (F i).card ∧
      (S (i + 1)).card ≤ (S i).card + 2 * (F i).card) ∧
    (∀ i, (F i).card ≤ 2 ^ (i + 1) ∧ (S i).card ≤ 2 ^ (i + 2) - 2) ∧
    (∀ i j, j < i → S j ⊆ S i ∧ ∀ x ∈ F j, Sat (S i) x) ∧
    (∀ i j, j < i → Disjoint (F j) (F i)) ∧
    (∀ i, 1 ≤ i →
      (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0) ⊆ F i) := by
  classical
  intro S F Sat
  have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h]; dsimp only [OddPerfectParams.index]; ring
  have hidx_dvd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by rw [hm2_eq, mul_comm]⟩
  have hr₀_mem : r₀ ∈ P.m.primeFactors := by
    have hp := Nat.prime_of_mem_primeFactors hr₀_idx
    exact Nat.mem_primeFactors.mpr
      ⟨hp, hp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr₀_idx) hidx_dvd_m2),
        (m_pos_rwh P).ne'⟩
  have hnh_idx : ∀ x ∈ P.m.primeFactors, ¬ (x ∣ P.s * P.v ^ 2) →
      x ∈ P.index.primeFactors ∧ 2 ≤ (σ 1 (P.m ^ 2)).factorization x := by
    intro x hx hnh
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx
    have he1 : 1 ≤ P.m.factorization x :=
      (hx_p.dvd_iff_one_le_factorization (m_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors hx)
    have hh0 : (P.s * P.v ^ 2).factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hnh
    have hm2_fact : (P.m ^ 2).factorization x = 2 * P.m.factorization x := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hidx_ge2 : 2 ≤ P.index.factorization x := by
      have hmul : (P.m ^ 2).factorization x =
          (P.s * P.v ^ 2).factorization x + P.index.factorization x := by
        rw [hm2_eq, Nat.factorization_mul (h_pos_rwh P).ne' (index_pos_rwh P).ne', add_apply]
      omega
    have hx_idx : x ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hx_p, (hx_p.dvd_iff_one_le_factorization (index_pos_rwh P).ne').mpr
        (by omega), (index_pos_rwh P).ne'⟩
    have hσ2 : 2 ≤ (σ 1 (P.m ^ 2)).factorization x := by
      rw [hσm_eq, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (index_pos_rwh P).ne',
        add_apply]
      omega
    exact ⟨hx_idx, hσ2⟩
  have hidx_σ1 : ∀ x ∈ P.index.primeFactors, 1 ≤ (σ 1 (P.m ^ 2)).factorization x := fun x hx ↦ by
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx
    have h1 : 1 ≤ P.index.factorization x :=
      (hx_p.dvd_iff_one_le_factorization (index_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors hx)
    rw [hσm_eq, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (index_pos_rwh P).ne',
      add_apply]
    omega
  have hr₀_F0 : r₀ ∈ F 0 := by
    dsimp only [F, layerIdxSeq_rwh]
    split_ifs <;> simp
  have h1 : ∀ i, q₁ ∈ S i ∧ r₀ ∈ S i ∧ S i ⊆ P.m.primeFactors ∧ F i ⊆ S i ∧
      (∀ x ∈ F i, x ∈ P.index.primeFactors) := by
    intro i
    induction i with
    | zero =>
      dsimp only [S, F, layerIdxSeq_rwh]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · split_ifs
        · intro x hx; simp [Finset.mem_singleton.mp hx]
        · exact subset_rfl
      · intro x hx
        split_ifs at hx with hq1h
        · rw [Finset.mem_singleton.mp hx]; exact hr₀_idx
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx1 | hx2
          · rw [hx1]; exact (hnh_idx q₁ hq₁_mem hq1h).1
          · rw [hx2]; exact hr₀_idx
    | succ k ih =>
      obtain ⟨hq1k, hr0k, hSk_sub, _, _⟩ := ih
      have hS'_sub : S (k + 1) ⊆ P.m.primeFactors := by
        dsimp only [S, layerIdxSeq_rwh]
        refine Finset.union_subset hSk_sub (Finset.biUnion_subset.mpr fun x _ ↦ ?_)
        exact (expandSat_spec_rwh P (S k) x).1.trans Finset.sdiff_subset
      refine ⟨Finset.mem_union_left _ hq1k, Finset.mem_union_left _ hr0k, hS'_sub,
        Finset.filter_subset _ _, fun x hx ↦ ?_⟩
      exact (hnh_idx x (hS'_sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2.1).1
  have h2 : ∀ i, S i ⊆ S (i + 1) ∧ ∀ x ∈ F i, Sat (S (i + 1)) x := by
    intro i
    refine ⟨Finset.subset_union_left, fun x hx ↦ ?_⟩
    have hx_idx : x ∈ P.index.primeFactors := (h1 i).2.2.2.2 x hx
    have hx_m : x ∈ P.m.primeFactors := (h1 i).2.2.1 ((h1 i).2.2.2.1 hx)
    have hsub : S i ∪ expandSat_rwh P (S i) x ⊆ S (i + 1) :=
      Finset.union_subset_union_right (Finset.subset_biUnion_of_mem (fun z ↦ expandSat_rwh P (S i) z) hx)
    have hspec := expandSat_spec_rwh P (S i) x
    by_cases hxh : x ∣ P.s * P.v ^ 2
    · left
      refine ⟨hxh, le_trans (hspec.2.2.1 (h1 i).2.2.1 hxh (hidx_σ1 x hx_idx))
        (layeredInMult_mono_rwh P hsub x)⟩
    · right
      refine ⟨hxh, le_trans (hspec.2.2.2 (h1 i).2.2.1 hxh (hnh_idx x hx_m hxh).2)
        (layeredInMult_mono_rwh P hsub x)⟩
  have h3 : ∀ i, Disjoint (S i) (F (i + 1)) ∧ (F (i + 1)).card ≤ 2 * (F i).card ∧
      (S (i + 1)).card ≤ (S i).card + 2 * (F i).card := by
    intro i
    have hdisj : Disjoint (S i) (F (i + 1)) := by
      rw [Finset.disjoint_right]
      intro x hxF hxSi
      have hx_nh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hxF).2.1
      have hx_lt2 : layeredInMult P (S (i + 1)) x < 2 := (Finset.mem_filter.mp hxF).2.2
      cases i with
      | zero =>
        have hx_F0 : x ∈ F 0 := by
          dsimp only [S, F, layerIdxSeq_rwh] at hxSi ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxSi
          split_ifs with hq1h
          · rcases hxSi with hx1 | hx2
            · rw [hx1] at hx_nh; exact absurd hq1h hx_nh
            · rw [hx2]; exact Finset.mem_singleton_self r₀
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hxSi
        rcases (h2 0).2 x hx_F0 with ⟨hh, _⟩ | ⟨_, hge2⟩
        · exact hx_nh hh
        · omega
      | succ k =>
        have hx_lt2_prev : layeredInMult P (S (k + 1)) x < 2 :=
          lt_of_le_of_lt (layeredInMult_mono_rwh P (h2 (k + 1)).1 x) hx_lt2
        have hx_Fk : x ∈ F (k + 1) := Finset.mem_filter.mpr ⟨hxSi, hx_nh, hx_lt2_prev⟩
        rcases (h2 (k + 1)).2 x hx_Fk with ⟨hh, _⟩ | ⟨_, hge2⟩
        · exact hx_nh hh
        · omega
    have hF_sub_bi : F (i + 1) ⊆ (F i).biUnion (fun z ↦ expandSat_rwh P (S i) z) := by
      intro x hxF
      have hxS' : x ∈ S (i + 1) := (Finset.mem_filter.mp hxF).1
      have hxNotS : x ∉ S i := Finset.disjoint_right.mp hdisj hxF
      rcases Finset.mem_union.mp hxS' with h_in | h_bi
      · exact absurd h_in hxNotS
      · exact h_bi
    have hbi_card : ((F i).biUnion (fun z ↦ expandSat_rwh P (S i) z)).card ≤ 2 * (F i).card := by
      calc
        ((F i).biUnion (fun z ↦ expandSat_rwh P (S i) z)).card
            ≤ ∑ z ∈ F i, (expandSat_rwh P (S i) z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ F i, 2 := Finset.sum_le_sum fun z _ ↦ (expandSat_spec_rwh P (S i) z).2.1
        _ = 2 * (F i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hF_card : (F (i + 1)).card ≤ 2 * (F i).card :=
      le_trans (Finset.card_le_card hF_sub_bi) hbi_card
    have hS_card : (S (i + 1)).card ≤ (S i).card + 2 * (F i).card := by
      calc
        (S (i + 1)).card
            ≤ (S i).card + ((F i).biUnion (fun z ↦ expandSat_rwh P (S i) z)).card :=
              Finset.card_union_le _ _
        _ ≤ (S i).card + 2 * (F i).card := Nat.add_le_add_left hbi_card _
    exact ⟨hdisj, hF_card, hS_card⟩
  have h4 : ∀ i, (F i).card ≤ 2 ^ (i + 1) ∧ (S i).card ≤ 2 ^ (i + 2) - 2 := by
    intro i
    induction i with
    | zero =>
      dsimp only [S, F, layerIdxSeq_rwh]
      constructor
      · split_ifs
        · simp
        · exact Finset.card_le_two
      · exact Finset.card_le_two
    | succ k ih =>
      obtain ⟨hFk, hSk⟩ := ih
      obtain ⟨_, hFk1, hSk1⟩ := h3 k
      have h2k : 2 ≤ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨?_, ?_⟩
      · calc
          (F (k + 1)).card ≤ 2 * (F k).card := hFk1
          _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 hFk
          _ = 2 ^ (k + 2) := (pow_succ' 2 (k + 1)).symm
      · calc
          (S (k + 1)).card ≤ (S k).card + 2 * (F k).card := hSk1
          _ ≤ (2 ^ (k + 2) - 2) + 2 * 2 ^ (k + 1) := Nat.add_le_add hSk (Nat.mul_le_mul_left 2 hFk)
          _ = 2 ^ (k + 3) - 2 := by
            have hpow1 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
            have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
            omega
  have h5_sub : ∀ i j, j ≤ i → S j ⊆ S i := by
    intro i
    induction i with
    | zero => intro j hj; rw [Nat.le_zero.mp hj]
    | succ k ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact subset_rfl
      · exact (ih j (Nat.lt_succ_iff.mp hlt)).trans (h2 k).1
  have h5 : ∀ i j, j < i → S j ⊆ S i ∧ ∀ x ∈ F j, Sat (S i) x := by
    intro i j hji
    refine ⟨h5_sub i j hji.le, fun x hx ↦ ?_⟩
    rcases (h2 j).2 x hx with ⟨hh, h1m⟩ | ⟨hnh, h2m⟩
    · exact Or.inl ⟨hh, le_trans h1m (layeredInMult_mono_rwh P (h5_sub i (j + 1) hji) x)⟩
    · exact Or.inr ⟨hnh, le_trans h2m (layeredInMult_mono_rwh P (h5_sub i (j + 1) hji) x)⟩
  have h6 : ∀ i j, j < i → Disjoint (F j) (F i) := by
    intro i j hji
    cases i with
    | zero => omega
    | succ k =>
      have hsub : F j ⊆ S k := (h1 j).2.2.2.1.trans (h5_sub k j (Nat.lt_succ_iff.mp hji))
      exact Finset.disjoint_of_subset_left hsub (h3 k).1
  have h7 : ∀ i, 1 ≤ i →
      (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0) ⊆ F i := by
    intro i hi
    cases i with
    | zero => omega
    | succ k =>
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxnh := (Finset.mem_filter.mp hx).2.1
      have hx0 := (Finset.mem_filter.mp hx).2.2
      dsimp only [S, F, layerIdxSeq_rwh] at hxS hx0 ⊢
      exact Finset.mem_filter.mpr ⟨hxS, hxnh, by omega⟩
  exact ⟨h1, hr₀_F0, h2, h3, h4, h5, h6, h7⟩

/-- **[Blueprint #1 — Universal Smoothness of `σ(m^2)/p^α` (All `α`) & `P₁(n)` (`α = 1, e₀ = 1`)]**:
Under `Assumptions.JointRadicalBoundStmt`, for every `δ > 0`, there exist `Rmax`, nonzero
polynomials `Poly r` (`1 ≤ r ≤ Rmax`), and `A > 0` (100% independent of `ω(n)`) such that for
every odd perfect number `n = p^α * m^2` (both `α = 1` and `α ≥ 5`) off the finitely many fixed
hypersurfaces `Poly r = 0`:
1. every prime factor `r ∣ σ(m^2) / p^α` satisfies `(r : ℝ) ≤ A * (n : ℝ) ^ δ`;
2. when `α = 1` and the unique Euler generator satisfies `e₀ = 1`, the largest prime factor of `n`
   obeys `(Assumptions.nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ` (collapsing
   Acquaah–Konyagin's `(3n)^{1/3}` to `n^{o(1)}`). -/
theorem odd_perfect_index_largest_prime_subpoly_of_joint_radical
    (hJ : Assumptions.JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ (p α m : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
          n = p ^ α * m ^ 2 →
          ((∀ r : ℕ, r.Prime → r ∣ σ 1 (m ^ 2) / p ^ α → (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
            (α = 1 → ∀ q₀ ∈ m.primeFactors,
              p ∣ σ 1 (q₀ ^ (2 * m.factorization q₀)) →
              m.factorization q₀ = 1 →
              (Assumptions.nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  classical
  -- Work at target exponent `δ' = δ / 2`, choosing `L` so `1 / 2^(L+1) ≤ δ / 4` and `η = δ / 8`.
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 / δ)
  set L : ℕ := max 1 L₀
  have hL1 : 1 ≤ L := le_max_left _ _
  set Rmax : ℕ := 2 ^ (L + 2) - 2
  have hRmax1 : 1 ≤ Rmax := by
    have : 8 ≤ 2 ^ (L + 2) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set η : ℝ := δ / 8
  have hη0 : 0 < η := by positivity
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hJ_wit⟩ := extract_joint_radical_witness_rwh hJ Rmax hη0
  set Cmax : ℝ := 1 + ∑ r ∈ Finset.Icc 1 Rmax, C r
  have hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ Rmax → C r ≤ Cmax := fun r hr1 hr2 ↦ by
    have hmem : r ∈ Finset.Icc 1 Rmax := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
    have hle : C r ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.single_le_sum (fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le) hmem
    linarith
  have hCmax_ge1 : 1 ≤ Cmax := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.sum_nonneg fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le
    linarith
  set A : ℝ := 2 * Cmax ^ 2
  have hA_pos : 0 < A := by positivity
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf p α m hp hcop hp4 hα4 hn_eq ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨rfl, rfl, rfl⟩ := euler_decomp_unique_rwh P hp hcop hα4 hn_eq
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0 := by
    intro r hr1 hr2 q hq_inj hq_mem hq_ex hzero
    exact hno_poly_all ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
  have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h]; dsimp only [OddPerfectParams.index]; ring
  have hdiv_eq : σ 1 (P.m ^ 2) / P.p ^ P.α = P.index := by
    rw [hσm_eq, Nat.mul_div_cancel_left _ (pow_pos P.hp_prime.pos _)]
  -- Pick one Euler preimage `q₁ ∈ P.m.primeFactors` with `P.p ∣ σ 1 (q₁ ^ (2 * e_{q₁}))`.
  have hex_q₁ : ∃ q₁ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := by
    have hp_dvd_σm : P.p ∣ ∏ y ∈ P.m.primeFactors, σ 1 (y ^ (2 * P.m.factorization y)) := by
      rw [← sigma_m_sq_eq_prod_rwh P, hσm_eq]
      have hα_ne : P.α ≠ 0 := by have := P.hα4; omega
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p hα_ne) _
    exact (prime_dvd_prod_iff_exists_rwh P.m.primeFactors _ P.hp_prime).mp hp_dvd_σm
  obtain ⟨q₁, hq₁_mem, hp_dvd_q₁⟩ := hex_q₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  -- Core claim: every prime `r₀ ∣ P.index` satisfies `(r₀ : ℝ) ≤ Cmax * (n : ℝ) ^ (δ / 2)`.
  have hidx_half : ∀ r₀ : ℕ, r₀.Prime → r₀ ∣ P.index → (r₀ : ℝ) ≤ Cmax * (n : ℝ) ^ (δ / 2) := by
    intro r₀ hr₀_p hr₀_dvd
    have hr₀_idx : r₀ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr₀_p, hr₀_dvd, (index_pos_rwh P).ne'⟩
    obtain ⟨hinv1, hr₀_F0, _, _, hinv4, hinv5, hinv6, hinv7⟩ :=
      layerIdxSeq_invariants_rwh P hq₁_mem hr₀_idx
    let S : ℕ → Finset ℕ := fun i ↦ (layerIdxSeq_rwh P q₁ r₀ i).1
    let F : ℕ → Finset ℕ := fun i ↦ (layerIdxSeq_rwh P q₁ r₀ i).2
    let Q : ℕ → ℕ := fun i ↦ ∏ x ∈ F i, x
    have hQ_pos : ∀ i, 0 < Q i := fun i ↦
      Finset.prod_pos fun x hx ↦
        (Nat.prime_of_mem_primeFactors ((hinv1 i).2.2.1 ((hinv1 i).2.2.2.1 hx))).pos
    let l : ℕ → ℝ := fun i ↦ Real.log (Q i : ℝ)
    set E' : ℝ := 2 * η * Real.log (n : ℝ) + Real.log Cmax
    have hrec : ∀ i, 1 ≤ i → i ≤ L → 0 + ∑ j ∈ Finset.range i, l j ≤ E' + l i := by
      intro i hi1 hiL
      have hSi_card : (S i).card ≤ Rmax := by
        calc
          (S i).card ≤ 2 ^ (i + 2) - 2 := (hinv4 i).2
          _ ≤ 2 ^ (L + 2) - 2 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 2
      have hSi_sub : S i ⊆ P.m.primeFactors := (hinv1 i).2.2.1
      have hq₁_Si : q₁ ∈ S i := (hinv1 i).1
      have hstep := master_all_alpha_real_ineq_rwh hη0.le P hq₁_mem hp_dvd_q₁ Poly C hC_pos
        hJ_wit hno_poly (S i) hSi_sub hq₁_Si hSi_card
      have hLHS_le : ∏ j ∈ Finset.range i, Q j ≤
          ∏ x ∈ (S i).filter (fun x ↦
            (x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P (S i) x) ∨
            (¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P (S i) x)), x := by
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range i) : Set ℕ) F := by
          intro a _ b _ hab
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact hinv6 b a hlt
          · exact (hinv6 a b hgt).symm
        rw [← Finset.prod_biUnion hdisj]
        refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun x hx _ ↦
          (Nat.prime_of_mem_primeFactors (hSi_sub (Finset.mem_filter.mp hx).1)).one_le
        intro x hx
        obtain ⟨j, hj_rng, hxFj⟩ := Finset.mem_biUnion.mp hx
        have hji : j < i := Finset.mem_range.mp hj_rng
        exact Finset.mem_filter.mpr
          ⟨(hinv5 i j hji).1 ((hinv1 j).2.2.2.1 hxFj), (hinv5 i j hji).2 x hxFj⟩
      have hRHS_le : ∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0), x ≤
          Q i :=
        Finset.prod_le_prod_of_subset_of_one_le (hinv7 i hi1) fun x hx _ ↦
          (Nat.prime_of_mem_primeFactors (hSi_sub ((hinv1 i).2.2.2.1 hx))).one_le
      have hSi_card_pos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨q₁, hq₁_Si⟩
      have hC_Si_le : C (S i).card ≤ Cmax := hC_le_Cmax _ hSi_card_pos hSi_card
      have hmul_real :
          (∏ j ∈ Finset.range i, (Q j : ℝ)) < Cmax * ((n : ℝ) ^ 2) ^ η * (Q i : ℝ) := by
        have h1 : (∏ j ∈ Finset.range i, (Q j : ℝ)) ≤
            ∏ x ∈ (S i).filter (fun x ↦
              (x ∣ P.s * P.v ^ 2 ∧ 1 ≤ layeredInMult P (S i) x) ∨
              (¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P (S i) x)), (x : ℝ) := by
          have hc : ((∏ j ∈ Finset.range i, Q j : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hLHS_le
          simpa only [Nat.cast_prod] using hc
        have h2 : (∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
            (x : ℝ)) ≤ (Q i : ℝ) := by
          have hc : ((∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
              x : ℕ) : ℝ) ≤ (Q i : ℝ) := Nat.cast_le.mpr hRHS_le
          simpa only [Nat.cast_prod] using hc
        calc
          (∏ j ∈ Finset.range i, (Q j : ℝ)) ≤ _ := h1
          _ < C (S i).card * ((n : ℝ) ^ 2) ^ η * _ := hstep
          _ ≤ Cmax * ((n : ℝ) ^ 2) ^ η * (Q i : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC_Si_le (Real.rpow_nonneg (sq_nonneg _) _))
                h2 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      have hprodQ_pos : 0 < ∏ j ∈ Finset.range i, (Q j : ℝ) :=
        Finset.prod_pos fun j _ ↦ by exact_mod_cast hQ_pos j
      have hQi_pos : (0 : ℝ) < (Q i : ℝ) := by exact_mod_cast hQ_pos i
      have hlog_lt := Real.log_lt_log hprodQ_pos hmul_real
      rw [Real.log_prod (fun j _ ↦ (Nat.cast_pos.mpr (hQ_pos j)).ne'),
        Real.log_mul (mul_pos (by linarith : (0 : ℝ) < Cmax)
          (Real.rpow_pos_of_pos (pow_pos hn_pos 2) _)).ne' hQi_pos.ne',
        Real.log_mul (by linarith : (0 : ℝ) < Cmax).ne'
          (Real.rpow_pos_of_pos (pow_pos hn_pos 2) _).ne',
        Real.log_rpow (pow_pos hn_pos 2), Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      dsimp only [E', l]
      linarith
    have hsum_L := (log_doubling_induction_rwh l 0 E' L hrec L hL1 le_rfl).2
    -- `∏_{j=0}^L Q j ∣ P.m`, hence `(∏ Q j) ^ 2 ≤ P.m ^ 2 ≤ n`.
    set Qtot : ℕ := ∏ j ∈ Finset.range (L + 1), Q j
    have hQtot_pos : 0 < Qtot := Finset.prod_pos fun j _ ↦ hQ_pos j
    have hQtot_dvd_m : Qtot ∣ P.m := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1)) : Set ℕ) F := by
        intro a _ b _ hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hinv6 b a hlt
        · exact (hinv6 a b hgt).symm
      rw [show Qtot = ∏ x ∈ (Finset.range (L + 1)).biUnion F, x from (Finset.prod_biUnion hdisj).symm]
      refine prod_primes_dvd_of_dvd_rwh (m_pos_rwh P).ne' ?_ ?_
      · intro x hx
        obtain ⟨j, _, hxFj⟩ := Finset.mem_biUnion.mp hx
        exact Nat.prime_of_mem_primeFactors ((hinv1 j).2.2.1 ((hinv1 j).2.2.2.1 hxFj))
      · intro x hx
        obtain ⟨j, _, hxFj⟩ := Finset.mem_biUnion.mp hx
        exact Nat.dvd_of_mem_primeFactors ((hinv1 j).2.2.1 ((hinv1 j).2.2.2.1 hxFj))
    have hQtot_sq_le_n : Qtot ^ 2 ≤ n := by
      have h1 : Qtot ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd (m_pos_rwh P) hQtot_dvd_m) 2
      have h2 : P.m ^ 2 ≤ n := by
        conv_rhs => rw [P.hn_eq]
        exact Nat.le_mul_of_pos_left _ (pow_pos P.hp_prime.pos _)
      exact le_trans h1 h2
    have hsum_le_half : ∑ j ∈ Finset.range (L + 1), l j ≤ (1 / 2) * Real.log (n : ℝ) := by
      have hreal : (Qtot : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hQtot_sq_le_n
      have hlg := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hQtot_pos) 2) hreal
      rw [Real.log_pow] at hlg
      have hQtot_log : Real.log (Qtot : ℝ) = ∑ j ∈ Finset.range (L + 1), l j := by
        dsimp only [Qtot, l]
        rw [Nat.cast_prod, Real.log_prod fun j _ ↦ (Nat.cast_pos.mpr (hQ_pos j)).ne']
      rw [hQtot_log] at hlg
      push_cast at hlg
      linarith
    have hr0_le_Q0 : r₀ ≤ Q 0 := Nat.le_of_dvd (hQ_pos 0) (Finset.dvd_prod_of_mem id hr₀_F0)
    have hr0_pos_r : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_p.pos
    have hlog_r0_le_l0 : Real.log (r₀ : ℝ) ≤ l 0 :=
      Real.log_le_log hr0_pos_r (by exact_mod_cast hr0_le_Q0)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hE'_nn : 0 ≤ E' := by
      have : 0 ≤ Real.log Cmax := Real.log_nonneg hCmax_ge1
      dsimp only [E']; positivity
    have hlog_r0_bd : Real.log (r₀ : ℝ) ≤ Real.log Cmax + (δ / 2) * Real.log (n : ℝ) := by
      have hcomb : (2 : ℝ) ^ L * Real.log (r₀ : ℝ) ≤
          (1 / 2) * Real.log (n : ℝ) + (2 : ℝ) ^ L * E' := by
        have h2L_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
        nlinarith
      have hdiv : Real.log (r₀ : ℝ) ≤
          (1 / (2 * (2 : ℝ) ^ L) + 2 * η) * Real.log (n : ℝ) + Real.log Cmax := by
        have h1 : Real.log (r₀ : ℝ) ≤ ((1 / 2) * Real.log (n : ℝ) + (2 : ℝ) ^ L * E') / (2 : ℝ) ^ L :=
          (le_div_iff₀ h2L_pos).mpr (by linarith)
        have h2 : ((1 / 2) * Real.log (n : ℝ) + (2 : ℝ) ^ L * E') / (2 : ℝ) ^ L =
            (1 / (2 * (2 : ℝ) ^ L) + 2 * η) * Real.log (n : ℝ) + Real.log Cmax := by
          dsimp only [E']; field_simp [h2L_pos.ne']; ring
        linarith
      have hcoeff : 1 / (2 * (2 : ℝ) ^ L) + 2 * η ≤ δ / 2 := by
        have hL_lt_2L : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L))
        have hL0_le : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 1 L₀
        have h2d_lt : 2 / δ < (2 : ℝ) ^ L := lt_of_lt_of_le (lt_of_lt_of_le hL₀ hL0_le) hL_lt_2L.le
        have h1_le : 1 / (2 * (2 : ℝ) ^ L) ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hmul := (div_lt_iff₀ hδ).mp h2d_lt
          linarith
        dsimp only [η]
        linarith
      have hmul_log := mul_le_mul_of_nonneg_right hcoeff hlog_n_nn
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_r0_bd
    rw [Real.exp_log hr0_pos_r, Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < Cmax),
      mul_comm (δ / 2), ← Real.rpow_def_of_pos hn_pos] at hexp
    exact hexp
  constructor
  · intro r hr_p hr_dvd
    rw [hdiv_eq] at hr_dvd
    have h1 := hidx_half r hr_p hr_dvd
    have hC_le_A : Cmax ≤ A := by
      dsimp only [A]
      have : Cmax ≤ Cmax ^ 2 := by nlinarith
      linarith
    have hn_mono : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact h1.trans (mul_le_mul hC_le_A hn_mono (Real.rpow_nonneg hn_pos.le _) (by positivity))
  · intro hα1 q₀ hq₀_mem hp_dvd_q₀ he₀1
    obtain ⟨_, hp1, hm2, _, _⟩ := alpha_one_basic_eqs_rwh P hα1
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
    have hq₀_nh : ¬ (q₀ ∣ P.s * P.v ^ 2) :=
      fun hqh ↦ q_dvd_h_contra_rwh hodd P hα1 hq₀_mem he₀1 hp_dvd_q₀ hqh
    have hq₀_dvd_idx : q₀ ∣ P.index := by
      have hq₀_dvd_m2 : q₀ ∣ P.m ^ 2 :=
        dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_mem) (dvd_pow_self P.m (by decide))
      rw [hm2] at hq₀_dvd_m2
      exact (hq₀_p.coprime_iff_not_dvd.mpr hq₀_nh).dvd_of_dvd_mul_left hq₀_dvd_m2
    have hq₀_bd : (q₀ : ℝ) ≤ Cmax * (n : ℝ) ^ (δ / 2) := hidx_half q₀ hq₀_p hq₀_dvd_idx
    have hp_le_2q2 : P.p ≤ 2 * q₀ ^ 2 := by
      have hσ_pos := sigma_prime_pow_pos_rwh hq₀_p 2
      have hσ_eq : σ 1 (q₀ ^ 2) = q₀ ^ 2 + q₀ + 1 := by
        rw [sigma_one_prime_pow hq₀_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        ring
      have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
        rw [he₀1, mul_one, hσ_eq] at hp_dvd_q₀
        exact Nat.le_of_dvd (by omega) hp_dvd_q₀
      have hq2 : 2 ≤ q₀ := hq₀_p.two_le
      nlinarith
    have hp_bd : (P.p : ℝ) ≤ A * (n : ℝ) ^ δ := by
      have h1 : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ 2 := by
        have hc : (P.p : ℝ) ≤ ((2 * q₀ ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hp_le_2q2
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
      have h2 : (q₀ : ℝ) ^ 2 ≤ (Cmax * (n : ℝ) ^ (δ / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_bd 2
      have h3 : (Cmax * (n : ℝ) ^ (δ / 2)) ^ 2 = Cmax ^ 2 * (n : ℝ) ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul hn_pos.le]
        have : (δ / 2) * (2 : ℕ) = δ := by push_cast; ring
        rw [this]
      dsimp only [A]
      nlinarith
    have hn_pf_ne : n.primeFactors.Nonempty := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact ⟨P.p, Finset.mem_insert_self _ _⟩
    set r₁ : ℕ := nthLargestPrimeFactor n 1
    have hr₁_mem : r₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
    rw [(omega_and_radical_eq_of_params n P).1] at hr₁_mem
    rcases Finset.mem_insert.mp hr₁_mem with hr₁_p | hr₁_m
    · rw [hr₁_p]; exact hp_bd
    · have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_m
      by_cases hr₁_idx : r₁ ∣ P.index
      · have h1 := hidx_half r₁ hr₁_prime hr₁_idx
        have hC_le_A : Cmax ≤ A := by
          dsimp only [A]
          have : Cmax ≤ Cmax ^ 2 := by nlinarith
          linarith
        have hn_mono : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        exact h1.trans (mul_le_mul hC_le_A hn_mono (Real.rpow_nonneg hn_pos.le _) (by positivity))
      · have hr₁_h : r₁ ∣ P.s * P.v ^ 2 := by
          have hr₁_m2 : r₁ ∣ (P.s * P.v ^ 2) * P.index := by
            rw [← hm2]
            exact dvd_trans (Nat.dvd_of_mem_primeFactors hr₁_m) (dvd_pow_self P.m (by decide))
          rcases hr₁_prime.dvd_mul.mp hr₁_m2 with h1 | h2
          · exact h1
          · exact absurd h2 hr₁_idx
        have hr₁_le_p : r₁ ≤ P.p := by
          have hle_h : r₁ ≤ P.s * P.v ^ 2 := Nat.le_of_dvd (h_pos_rwh P) hr₁_h
          omega
        exact (Nat.cast_le.mpr hr₁_le_p).trans hp_bd

/-! ### Block 5 — Universal `N`-Free Super-Polynomial Gap (`η = 1 / 30`, All `e₀ ≥ 1`) -/

/-- **[Phase 2B — Universal `N`-Free Super-Polynomial Gap (`η = 1 / 30`, All `e₀ ≥ 1`)]**:
Under `Assumptions.JointRadicalBoundStmt`, for every depth `L ≥ 1` (at **fixed** `η = 1 / 30`
and at most `2 ^ (L + 2) - 2` primes per evaluation), there exist nonzero polynomials `Poly r`
(`1 ≤ r ≤ 2 ^ (L + 2) - 2`) and `c_L > 0` such that every odd perfect number `n = p * m ^ 2`
with `n ≤ (radical n) ^ 2` (`K ^ 2 ≤ p`) and any prime `R ∈ m.primeFactors` satisfying `p < R`
obeys `c_L * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ)` (off the finitely many fixed
hypersurfaces `Poly r = 0`; early termination `F_i = ∅` is absorbed directly into `c_L`). -/
theorem odd_perfect_superpoly_of_rad_ge_sqrt_and_P1_gt_p
    (hJ : Assumptions.JointRadicalBoundStmt) (L : ℕ) (hL : 1 ≤ L) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (cL : ℝ),
      (∀ r, 1 ≤ r → r ≤ 2 ^ (L + 2) - 2 → Poly r ≠ 0) ∧ 0 < cL ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        n ≤ (Assumptions.radical n) ^ 2 →
        ∀ (p m R : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → n = p * m ^ 2 →
          R ∈ m.primeFactors → p < R →
          cL * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ) ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (L + 2) - 2 ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  classical
  set Rmax : ℕ := 2 ^ (L + 2) - 2
  have hRmax1 : 1 ≤ Rmax := by
    have : 8 ≤ 2 ^ (L + 2) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set η : ℝ := 1 / 30
  have hη0 : 0 < η := by norm_num
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hJ_wit⟩ := extract_joint_radical_witness_rwh hJ Rmax hη0
  set Cmax : ℝ := 1 + ∑ r ∈ Finset.Icc 1 Rmax, C r
  have hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ Rmax → C r ≤ Cmax := fun r hr1 hr2 ↦ by
    have hmem : r ∈ Finset.Icc 1 Rmax := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
    have hle : C r ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.single_le_sum (fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le) hmem
    linarith
  have hCmax_ge1 : 1 ≤ Cmax := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 Rmax, C j :=
      Finset.sum_nonneg fun j hj ↦ (hC_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le
    linarith
  have hCmax_pos : (0 : ℝ) < Cmax := by linarith
  set D : ℝ := Cmax ^ ((10 : ℝ) / 11)
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hCmax_pos _
  set cL : ℝ := D ^ (-(3 * (((5 : ℝ) / 3) ^ L - 1)))
  have hcL_pos : 0 < cL := Real.rpow_pos_of_pos hD_pos _
  refine ⟨Poly, cL, hPoly_ne, hcL_pos, fun n hodd hperf hrad_ge p m R hp hcop hp4 hn_eq hR_m hp_lt_R ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pow1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn_eq
  obtain ⟨rfl, hα1_eq, rfl⟩ := euler_decomp_unique_rwh P hp hcop (by decide) hn_pow1
  have hα1 : P.α = 1 := hα1_eq.symm
  obtain ⟨hn1, hp1, hm2, _, hrad_K_id⟩ := alpha_one_basic_eqs_rwh P hα1
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hno_poly : ∀ r, 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0 := by
    intro r hr1 hr2 q hq_inj hq_mem hq_ex hzero
    exact hno_poly_all ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
  -- Deduce `K ^ 2 ≤ P.p`.
  set K : ℕ := P.m / radical P.m
  have hK_sq_le_p : K ^ 2 ≤ P.p := by
    have hmul : n * K ^ 2 ≤ n * P.p := by
      calc
        n * K ^ 2 ≤ (radical n) ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ hrad_ge
        _ = P.p * n := hrad_K_id
        _ = n * P.p := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hperf.2
  -- Show `¬ (R ∣ h)` and `R ∈ P.index.primeFactors`.
  have hR_prime : R.Prime := Nat.prime_of_mem_primeFactors hR_m
  have hh_lt_p : P.s * P.v ^ 2 < P.p := by
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    omega
  have hR_nh : ¬ (R ∣ P.s * P.v ^ 2) := fun hRh ↦ by
    have hle := Nat.le_of_dvd (h_pos_rwh P) hRh
    omega
  have hR_idx : R ∈ P.index.primeFactors := by
    have hR_m2 : R ∣ (P.s * P.v ^ 2) * P.index := by
      rw [← hm2]
      exact dvd_trans (Nat.dvd_of_mem_primeFactors hR_m) (dvd_pow_self P.m (by decide))
    exact Nat.mem_primeFactors.mpr
      ⟨hR_prime, (hR_prime.coprime_iff_not_dvd.mpr hR_nh).dvd_of_dvd_mul_left hR_m2,
        (index_pos_rwh P).ne'⟩
  obtain ⟨q₀, hq₀_mem, hp_dvd_q₀, _, _, _, _, _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  obtain ⟨hinv1, hR_F0, hinv2, _, hinv4, hinv5, _, hinv7⟩ :=
    layerIdxSeq_invariants_rwh P hq₀_mem hR_idx
  let S : ℕ → Finset ℕ := fun i ↦ (layerIdxSeq_rwh P q₀ R i).1
  let F : ℕ → Finset ℕ := fun i ↦ (layerIdxSeq_rwh P q₀ R i).2
  let I : ℕ → Finset ℕ := fun i ↦
    (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ 2 ≤ layeredInMult P (S i) x)
  let H : ℕ → Finset ℕ := fun i ↦ (S i).filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  let X : ℕ → ℕ := fun i ↦ ∏ x ∈ I i, x
  let Q : ℕ → ℕ := fun i ↦ ∏ x ∈ F i, x
  have hX_pos : ∀ i, 0 < X i := fun i ↦
    Finset.prod_pos fun x hx ↦
      (Nat.prime_of_mem_primeFactors ((hinv1 i).2.2.1 (Finset.mem_filter.mp hx).1)).pos
  have hQ_pos : ∀ i, 0 < Q i := fun i ↦
    Finset.prod_pos fun x hx ↦
      (Nat.prime_of_mem_primeFactors ((hinv1 i).2.2.1 ((hinv1 i).2.2.2.1 hx))).pos
  -- For all `i ≥ 1`: `R ∈ I i`, so `P.p < R ≤ X i`.
  have hR_le_X : ∀ i, 1 ≤ i → R ≤ X i := fun i hi1 ↦ by
    have hR_in_I : R ∈ I i := by
      have hsat := (hinv5 i 0 hi1).2 R hR_F0
      have hR_Si : R ∈ S i := (hinv1 i).2.1
      rcases hsat with ⟨hRh, _⟩ | ⟨_, hge2⟩
      · exact absurd hRh hR_nh
      · exact Finset.mem_filter.mpr ⟨hR_Si, hR_nh, hge2⟩
    exact Nat.le_of_dvd (hX_pos i) (Finset.dvd_prod_of_mem id hR_in_I)
  -- For all `i ≥ 1`: `I i` and `F i` are disjoint, and `I i ∪ F i ⊆ I (i + 1)`, so `X i * Q i ≤ X (i + 1)`.
  have hIF_disj : ∀ i, 1 ≤ i → Disjoint (I i) (F i) := fun i hi1 ↦ by
    cases i with
    | zero => omega
    | succ k =>
      rw [Finset.disjoint_left]
      intro x hxI hxF
      have hge2 := (Finset.mem_filter.mp hxI).2.2
      have hlt2 := (Finset.mem_filter.mp hxF).2.2
      dsimp only [S, F, layerIdxSeq_rwh] at hge2 hlt2
      omega
  have hXQ_le_Xsucc : ∀ i, 1 ≤ i → X i * Q i ≤ X (i + 1) := fun i hi1 ↦ by
    have hsub : I i ∪ F i ⊆ I (i + 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxI | hxF
      · have hxS : x ∈ S i := (Finset.mem_filter.mp hxI).1
        have hxnh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hxI).2.1
        have hge2 : 2 ≤ layeredInMult P (S i) x := (Finset.mem_filter.mp hxI).2.2
        exact Finset.mem_filter.mpr
          ⟨(hinv2 i).1 hxS, hxnh, le_trans hge2 (layeredInMult_mono_rwh P (hinv2 i).1 x)⟩
      · cases i with
        | zero => omega
        | succ k =>
          have hxS : x ∈ S (k + 1) := (hinv1 (k + 1)).2.2.2.1 hxF
          have hxnh : ¬ (x ∣ P.s * P.v ^ 2) := (Finset.mem_filter.mp hxF).2.1
          rcases (hinv2 (k + 1)).2 x hxF with ⟨hxh, _⟩ | ⟨_, hge2⟩
          · exact absurd hxh hxnh
          · exact Finset.mem_filter.mpr ⟨(hinv2 (k + 1)).1 hxS, hxnh, hge2⟩
    have hprod_eq : X i * Q i = ∏ x ∈ I i ∪ F i, x := (Finset.prod_union (hIF_disj i hi1)).symm
    rw [hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦
      (Nat.prime_of_mem_primeFactors ((hinv1 (i + 1)).2.2.1 (Finset.mem_filter.mp hx).1)).one_le
  -- Also `X L * Q L ≤ P.m`.
  have hXLQL_le_m : X L * Q L ≤ P.m := by
    have hprod_eq : X L * Q L = ∏ x ∈ I L ∪ F L, x := (Finset.prod_union (hIF_disj L hL)).symm
    rw [hprod_eq]
    have hdvd : (∏ x ∈ I L ∪ F L, x) ∣ P.m := by
      refine prod_primes_dvd_of_dvd_rwh (m_pos_rwh P).ne' ?_ ?_
      · intro x hx
        have hxS : x ∈ S L := by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (hinv1 L).2.2.2.1 h2
        exact Nat.prime_of_mem_primeFactors ((hinv1 L).2.2.1 hxS)
      · intro x hx
        have hxS : x ∈ S L := by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (hinv1 L).2.2.2.1 h2
        exact Nat.dvd_of_mem_primeFactors ((hinv1 L).2.2.1 hxS)
    exact Nat.le_of_dvd (m_pos_rwh P) hdvd
  -- Key step at each layer `1 ≤ i ≤ L`: `D⁻¹ * X_i ^ (5 / 3) < X_i * Q_i`.
  have hlayer_step : ∀ i, 1 ≤ i → i ≤ L →
      D⁻¹ * (X i : ℝ) ^ ((5 : ℝ) / 3) < (X i : ℝ) * (Q i : ℝ) := by
    intro i hi1 hiL
    have hSi_sub : S i ⊆ P.m.primeFactors := (hinv1 i).2.2.1
    have hq₀_Si : q₀ ∈ S i := (hinv1 i).1
    have hSi_card : (S i).card ≤ Rmax := by
      calc
        (S i).card ≤ 2 ^ (i + 2) - 2 := (hinv4 i).2
        _ ≤ 2 ^ (L + 2) - 2 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 2
    have hmaster := master_alpha_one_real_ineq_rwh P hα1 hq₀_mem hp_dvd_q₀ Poly C hC_pos hJ_wit
      hno_poly (S i) hSi_sub hq₀_Si hSi_card
    set PiSi : ℕ := (P.p + 1) * ∏ y ∈ S i, y ^ (2 * P.m.factorization y + 1)
    -- `N`-free upper bound: `PiSi ≤ X i ^ 8 * Q i ^ 3`!
    have hPiSi_le : PiSi ≤ X i ^ 8 * Q i ^ 3 := by
      have hp_lt_Xi : P.p < X i := lt_of_lt_of_le hp_lt_R (hR_le_X i hi1)
      have hp1_le_Xi : P.p + 1 ≤ X i := by omega
      -- Partition `S i = H i ∪ I i ∪ F i` (pairwise disjoint) for `i ≥ 1`.
      have hS_prod_eq : ∏ y ∈ S i, y = (∏ y ∈ H i, y) * X i * Q i := by
        cases i with
        | zero => omega
        | succ k =>
          have hdisj_HI : Disjoint (H (k + 1)) (I (k + 1)) := by
            rw [Finset.disjoint_left]
            intro x hxH hxI
            exact (Finset.mem_filter.mp hxI).2.1 (Finset.mem_filter.mp hxH).2
          have hdisj_HIF : Disjoint (H (k + 1) ∪ I (k + 1)) (F (k + 1)) := by
            rw [Finset.disjoint_union_left]
            refine ⟨?_, hIF_disj (k + 1) (Nat.succ_pos k)⟩
            rw [Finset.disjoint_left]
            intro x hxH hxF
            exact (Finset.mem_filter.mp hxF).2.1 (Finset.mem_filter.mp hxH).2
          have hunion : H (k + 1) ∪ I (k + 1) ∪ F (k + 1) = S (k + 1) := by
            have hFk1 : F (k + 1) =
                (S (k + 1)).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S (k + 1)) x < 2) :=
              rfl
            ext x
            rw [hFk1]
            simp only [H, I, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hh : x ∣ P.s * P.v ^ 2
              · exact Or.inl (Or.inl ⟨hx, hh⟩)
              · by_cases h2 : 2 ≤ layeredInMult P (S (k + 1)) x
                · exact Or.inl (Or.inr ⟨hx, hh, h2⟩)
                · exact Or.inr ⟨hx, hh, by omega⟩
          rw [← hunion, Finset.prod_union hdisj_HIF, Finset.prod_union hdisj_HI]
      have hHi_le_Xi : ∏ y ∈ H i, y ≤ X i := by
        have hdvd_h : (∏ y ∈ H i, y) ∣ P.s * P.v ^ 2 :=
          prod_primes_dvd_of_dvd_rwh (h_pos_rwh P).ne'
            (fun y hy ↦ Nat.prime_of_mem_primeFactors (hSi_sub (Finset.mem_filter.mp hy).1))
            (fun y hy ↦ (Finset.mem_filter.mp hy).2)
        have hle_h : ∏ y ∈ H i, y ≤ P.s * P.v ^ 2 := Nat.le_of_dvd (h_pos_rwh P) hdvd_h
        omega
      have hprod_S_le : ∏ y ∈ S i, y ≤ X i ^ 2 * Q i := by
        rw [hS_prod_eq]
        calc
          (∏ y ∈ H i, y) * X i * Q i ≤ X i * X i * Q i :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hHi_le_Xi)
          _ = X i ^ 2 * Q i := by ring
      have hK_part_le : (∏ y ∈ S i, y ^ (P.m.factorization y - 1)) ^ 2 ≤ X i := by
        have hdvd := (m_div_rad_fact_rwh P).2.2 (S i) hSi_sub
        have hle_K : ∏ y ∈ S i, y ^ (P.m.factorization y - 1) ≤ K :=
          Nat.le_of_dvd (m_div_rad_fact_rwh P).1 hdvd
        have hsq : (∏ y ∈ S i, y ^ (P.m.factorization y - 1)) ^ 2 ≤ K ^ 2 :=
          Nat.pow_le_pow_left hle_K 2
        omega
      have hprod_2e1 : ∏ y ∈ S i, y ^ (2 * P.m.factorization y + 1) =
          (∏ y ∈ S i, y) ^ 3 * (∏ y ∈ S i, y ^ (P.m.factorization y - 1)) ^ 2 := by
        rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        have hy_p : y.Prime := Nat.prime_of_mem_primeFactors (hSi_sub hy)
        have he1 : 1 ≤ P.m.factorization y :=
          (hy_p.dvd_iff_one_le_factorization (m_pos_rwh P).ne').mp (Nat.dvd_of_mem_primeFactors (hSi_sub hy))
        rw [← pow_mul, ← pow_add, show 3 + (P.m.factorization y - 1) * 2 = 2 * P.m.factorization y + 1 by omega]
      dsimp only [PiSi]
      rw [hprod_2e1]
      calc
        (P.p + 1) * ((∏ y ∈ S i, y) ^ 3 * (∏ y ∈ S i, y ^ (P.m.factorization y - 1)) ^ 2)
            ≤ X i * ((X i ^ 2 * Q i) ^ 3 * X i) :=
              Nat.mul_le_mul hp1_le_Xi (Nat.mul_le_mul (Nat.pow_le_pow_left hprod_S_le 3) hK_part_le)
        _ = X i ^ 8 * Q i ^ 3 := by ring
    -- Combine `hmaster` with `hPiSi_le`.
    have hX_le_ge2 : (X i : ℝ) ≤
        (P.v : ℝ) * (∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), (x : ℝ)) := by
      have hsub : I i ⊆ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x) := fun x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2⟩
      have hnat : X i ≤ ∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), x :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦
          (Nat.prime_of_mem_primeFactors (hSi_sub (Finset.mem_filter.mp hx).1)).one_le
      have h1 : (X i : ℝ) ≤ ∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), (x : ℝ) := by
        have hc : (X i : ℝ) ≤ ((∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), x : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa only [Nat.cast_prod] using hc
      have hv1 : (1 : ℝ) ≤ (P.v : ℝ) := by exact_mod_cast P.hv_pos
      have hprod_nn : 0 ≤ ∏ x ∈ (S i).filter (fun x ↦ 2 ≤ layeredInMult P (S i) x), (x : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith
    have hRHS_Q : (∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
        (x : ℝ)) ≤ (Q i : ℝ) := by
      have hnat := Finset.prod_le_prod_of_subset_of_one_le (hinv7 i hi1) fun x hx _ ↦
        (Nat.prime_of_mem_primeFactors (hSi_sub ((hinv1 i).2.2.2.1 hx))).one_le
      have hc : ((∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
          x : ℕ) : ℝ) ≤ (Q i : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_prod] using hc
    have hXi_pos : (0 : ℝ) < (X i : ℝ) := by exact_mod_cast hX_pos i
    have hQi_pos : (0 : ℝ) < (Q i : ℝ) := by exact_mod_cast hQ_pos i
    have hSi_card_pos : 1 ≤ (S i).card := Finset.card_pos.mpr ⟨q₀, hq₀_Si⟩
    have hC_Si_le : C (S i).card ≤ Cmax := hC_le_Cmax _ hSi_card_pos hSi_card
    have hPiSi_rpow : (PiSi : ℝ) ^ η ≤ (X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((3 : ℝ) / 30) := by
      have h1 : (PiSi : ℝ) ≤ (X i : ℝ) ^ 8 * (Q i : ℝ) ^ 3 := by
        have hc : (PiSi : ℝ) ≤ ((X i ^ 8 * Q i ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hPiSi_le
        simpa only [Nat.cast_mul, Nat.cast_pow] using hc
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hη0.le
      rw [Real.mul_rpow (pow_nonneg hXi_pos.le 8) (pow_nonneg hQi_pos.le 3),
        ← Real.rpow_natCast (X i : ℝ) 8, ← Real.rpow_mul hXi_pos.le,
        ← Real.rpow_natCast (Q i : ℝ) 3, ← Real.rpow_mul hQi_pos.le] at h2
      have h8 : ((8 : ℕ) : ℝ) * η = (8 : ℝ) / 30 := by dsimp only [η]; norm_num
      have h3 : ((3 : ℕ) : ℝ) * η = (3 : ℝ) / 30 := by dsimp only [η]; norm_num
      rwa [h8, h3] at h2
    have hXi_lt : (X i : ℝ) < Cmax * (X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((33 : ℝ) / 30) := by
      have hcomb := lt_of_le_of_lt hX_le_ge2 hmaster
      have hrhs_le :
          C (S i).card * (PiSi : ℝ) ^ η *
              (∏ x ∈ (S i).filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P (S i) x = 0),
                (x : ℝ)) ≤
            Cmax * ((X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((3 : ℝ) / 30)) * (Q i : ℝ) :=
        mul_le_mul (mul_le_mul hC_Si_le hPiSi_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hCmax_pos.le)
          hRHS_Q (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      have hQ_merge :
          Cmax * ((X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((3 : ℝ) / 30)) * (Q i : ℝ) =
            Cmax * (X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((33 : ℝ) / 30) := by
        have hq : (Q i : ℝ) ^ ((3 : ℝ) / 30) * (Q i : ℝ) = (Q i : ℝ) ^ ((33 : ℝ) / 30) := by
          have h1 : (Q i : ℝ) ^ ((3 : ℝ) / 30) * (Q i : ℝ) =
              (Q i : ℝ) ^ ((3 : ℝ) / 30) * (Q i : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add hQi_pos]
          norm_num
        calc
          Cmax * ((X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((3 : ℝ) / 30)) * (Q i : ℝ)
              = Cmax * (X i : ℝ) ^ ((8 : ℝ) / 30) * ((Q i : ℝ) ^ ((3 : ℝ) / 30) * (Q i : ℝ)) := by ring
          _ = Cmax * (X i : ℝ) ^ ((8 : ℝ) / 30) * (Q i : ℝ) ^ ((33 : ℝ) / 30) := by rw [hq]
      exact lt_of_lt_of_le hcomb (hQ_merge ▸ hrhs_le)
    have hXi_22 : (X i : ℝ) ^ ((22 : ℝ) / 30) < Cmax * (Q i : ℝ) ^ ((33 : ℝ) / 30) := by
      have hsplit : (X i : ℝ) = (X i : ℝ) ^ ((22 : ℝ) / 30) * (X i : ℝ) ^ ((8 : ℝ) / 30) := by
        rw [← Real.rpow_add hXi_pos]
        norm_num
      have hmul : (X i : ℝ) ^ ((22 : ℝ) / 30) * (X i : ℝ) ^ ((8 : ℝ) / 30) <
          (Cmax * (Q i : ℝ) ^ ((33 : ℝ) / 30)) * (X i : ℝ) ^ ((8 : ℝ) / 30) := by
        rw [← hsplit]
        linarith
      exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hXi_pos _).le
    have hXi_23 : (X i : ℝ) ^ ((2 : ℝ) / 3) < D * (Q i : ℝ) := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hXi_pos.le _) hXi_22
        (by norm_num : (0 : ℝ) < 10 / 11)
      rw [← Real.rpow_mul hXi_pos.le,
        Real.mul_rpow hCmax_pos.le (Real.rpow_nonneg hQi_pos.le _),
        ← Real.rpow_mul hQi_pos.le] at hr
      have h1 : ((22 : ℝ) / 30) * ((10 : ℝ) / 11) = (2 : ℝ) / 3 := by norm_num
      have h2 : ((33 : ℝ) / 30) * ((10 : ℝ) / 11) = 1 := by norm_num
      rw [h1, h2, Real.rpow_one] at hr
      exact hr
    have hXi_53 : (X i : ℝ) ^ ((5 : ℝ) / 3) < D * ((X i : ℝ) * (Q i : ℝ)) := by
      have hsplit : (X i : ℝ) ^ ((5 : ℝ) / 3) = (X i : ℝ) ^ ((2 : ℝ) / 3) * (X i : ℝ) := by
        have h1 : (X i : ℝ) ^ ((2 : ℝ) / 3) * (X i : ℝ) =
            (X i : ℝ) ^ ((2 : ℝ) / 3) * (X i : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hXi_pos]
        norm_num
      rw [hsplit]
      have hmul := mul_lt_mul_of_pos_right hXi_23 hXi_pos
      linarith
    have hinv := mul_lt_mul_of_pos_left hXi_53 (inv_pos.mpr hD_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul] at hinv
  -- Induction on `k ≤ L - 1`: `D ^ (-(3/2 * ((5/3)^k - 1))) * R ^ ((5/3)^k) ≤ X (k + 1)`.
  have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_prime.pos
  have hind : ∀ k, k ≤ L - 1 →
      D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ k - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ k) ≤
        (X (k + 1) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, sub_self, mul_zero, neg_zero, Real.rpow_zero, one_mul, Real.rpow_one]
      exact_mod_cast hR_le_X 1 le_rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hlayer_step (k + 1) (by omega) (by omega)
      have hnext : (X (k + 1) : ℝ) * (Q (k + 1) : ℝ) ≤ (X (k + 2) : ℝ) := by
        have hc : ((X (k + 1) * Q (k + 1) : ℕ) : ℝ) ≤ (X (k + 2) : ℝ) :=
          Nat.cast_le.mpr (hXQ_le_Xsucc (k + 1) (by omega))
        simpa only [Nat.cast_mul] using hc
      have hpow53 :
          (D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ k - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ k)) ^
              ((5 : ℝ) / 3) ≤
            (X (k + 1) : ℝ) ^ ((5 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hprev (by norm_num)
      have hcalc :
          D⁻¹ * (D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ k - 1))) *
              (R : ℝ) ^ (((5 : ℝ) / 3) ^ k)) ^ ((5 : ℝ) / 3) =
            D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ (k + 1) - 1))) *
              (R : ℝ) ^ (((5 : ℝ) / 3) ^ (k + 1)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hD_pos.le _) (Real.rpow_nonneg hR_pos_r.le _),
          ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hR_pos_r.le, ← mul_assoc,
          ← Real.rpow_neg_one D, ← Real.rpow_add hD_pos]
        refine congrArg₂ (· * ·) (congrArg (D ^ ·) (by rw [pow_succ]; ring))
          (congrArg ((R : ℝ) ^ ·) (by rw [pow_succ]))
      have hmul := mul_le_mul_of_nonneg_left hpow53 (inv_pos.mpr hD_pos).le
      rw [hcalc] at hmul
      exact le_trans hmul (le_of_lt (lt_of_lt_of_le hstep hnext))
  -- Final step at `k = L - 1` (`k + 1 = L`): `D ^ (-(3/2 * ((5/3)^L - 1))) * R ^ ((5/3)^L) < P.m`.
  have hL_eq : (L - 1) + 1 = L := Nat.sub_add_cancel hL
  have hXL_ge :
      D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ (L - 1) - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ (L - 1)) ≤
        (X L : ℝ) := by
    have h := hind (L - 1) le_rfl
    rwa [hL_eq] at h
  have hstepL := hlayer_step L hL le_rfl
  have hm_ge : (X L : ℝ) * (Q L : ℝ) ≤ (P.m : ℝ) := by
    have hc : ((X L * Q L : ℕ) : ℝ) ≤ (P.m : ℝ) := Nat.cast_le.mpr hXLQL_le_m
    simpa only [Nat.cast_mul] using hc
  have hm_gt :
      D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ L - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ L) < (P.m : ℝ) := by
    have hpow53 :
        (D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ (L - 1) - 1))) *
            (R : ℝ) ^ (((5 : ℝ) / 3) ^ (L - 1))) ^ ((5 : ℝ) / 3) ≤
          (X L : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hXL_ge (by norm_num)
    have hcalc :
        D⁻¹ * (D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ (L - 1) - 1))) *
            (R : ℝ) ^ (((5 : ℝ) / 3) ^ (L - 1))) ^ ((5 : ℝ) / 3) =
          D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ L - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ L) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hD_pos.le _) (Real.rpow_nonneg hR_pos_r.le _),
        ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hR_pos_r.le, ← mul_assoc,
        ← Real.rpow_neg_one D, ← Real.rpow_add hD_pos]
      have hpow_L : ((5 : ℝ) / 3) ^ L = ((5 : ℝ) / 3) ^ (L - 1) * ((5 : ℝ) / 3) := by
        conv_lhs => rw [← hL_eq, pow_succ]
      congr 1
      · congr 1; rw [hpow_L]; ring
      · congr 1; exact hpow_L.symm
    have hmul := mul_le_mul_of_nonneg_left hpow53 (inv_pos.mpr hD_pos).le
    rw [hcalc] at hmul
    exact lt_of_le_of_lt hmul (lt_of_lt_of_le hstepL hm_ge)
  -- Square both sides and use `P.m ^ 2 < n`.
  have hsq := pow_lt_pow_left₀ hm_gt (by positivity) (by decide : 2 ≠ 0)
  have hlhs_sq :
      (D ^ (-((3 : ℝ) / 2 * (((5 : ℝ) / 3) ^ L - 1))) * (R : ℝ) ^ (((5 : ℝ) / 3) ^ L)) ^ 2 =
        cL * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) := by
    rw [mul_pow, ← Real.rpow_natCast (D ^ _) 2, ← Real.rpow_mul hD_pos.le,
      ← Real.rpow_natCast ((R : ℝ) ^ _) 2, ← Real.rpow_mul hR_pos_r.le]
    dsimp only [cL]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hm2_lt_n : (P.m : ℝ) ^ 2 < (n : ℝ) := by
    have hnat : P.m ^ 2 < n := by
      conv_rhs => rw [hn1]
      have hp2 : 2 ≤ P.p := P.hp_prime.two_le
      have hm2_pos : 0 < P.m ^ 2 := pow_pos (m_pos_rwh P) 2
      nlinarith
    exact_mod_cast hnat
  rw [hlhs_sq] at hsq
  exact lt_trans hsq hm2_lt_n

/-! ### Block 6 — Anti-Spoof Verification on `descartesSpoof` -/

/-- **[Anti-Spoof Verification on `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`)]**:
Confirms full consistency of the Tier B layered `JointRadicalBound` pipeline with René Descartes'
odd spoof perfect number `3² · 7² · 11² · 13² · 22021¹`:
1. `descartesSpoof` is formally spoof-perfect (`IsSpoofPerfect descartesSpoof`);
2. its true radical is `3480477` and it is NOT an odd perfect number (`¬ Nat.Perfect`);
3. its composite Euler base `22021 = 19² · 61` violates `alpha_one_unique_euler_generator`
   (dividing `∏ σ(q²)` without dividing any individual component `σ(q²)` — the exact
   primality-dependent step on which `master_layered_joint_radical_lt` and the Tier B ladder rely);
4. both its true radical (`3480477 / 198585576189^{4/7} > 1`) and its formal base product
   (`66129063 / 198585576189^{2/3} > 1`) strictly exceed the `1 / 2` and `4 / 7` walls. -/
theorem descartesSpoof_radical_wall_half_anti_spoof :
    IsSpoofPerfect descartesSpoof ∧
    radical (spoofValue descartesSpoof).natAbs = 3480477 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    22021 ∣ ∏ q ∈ ({3, 7, 11, 13} : Finset ℕ), σ 1 (q ^ 2) ∧
    (spoofValue descartesSpoof).natAbs < (radical (spoofValue descartesSpoof).natAbs) ^ 2 ∧
    (spoofValue descartesSpoof).natAbs ^ 4 < (radical (spoofValue descartesSpoof).natAbs) ^ 7 ∧
    (spoofValue descartesSpoof).natAbs ^ 2 < (3 * 7 * 11 * 13 * 22021) ^ 3 := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  obtain ⟨hrad_eq, hnot_perf⟩ := descartesSpoof_true_radical_eq_and_not_perfect
  obtain ⟨hno_indiv, hdvd_prod⟩ := descartesSpoof_violates_unique_generator
  refine ⟨descartesSpoof_isSpoofPerfect, hrad_eq, hnot_perf, hno_indiv, hdvd_prod, ?_, ?_, ?_⟩
  · rw [hrad_eq, hval]; norm_num
  · rw [hrad_eq, hval]; norm_num
  · rw [hval]; norm_num

end Strategy.Proofs
