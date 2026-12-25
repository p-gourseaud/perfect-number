module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RadicalWallHalfJointRadical
public import Strategy.Proofs.SuperNortonPastenCoupling
public import Strategy.Proofs.TopPrimesEngine
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.BigOmegaLinearBounds
import Strategy.Proofs.UniversalFixedExponentAndPell7

/-!
# Front 1 Grand Coupling: Universal `JRB` Smoothness, Fermat Sub-Polynomial Bound, & Zero-`ω` Selberg × `ABC`

Self-contained Lean 4 (`v4.37.0`) formalization (ZERO `sorry`, ZERO `axiom`, ZERO `admit`,
ZERO `unsafe`, ZERO `native_decide`, ZERO new global `instance` [`IMP-06`]) covering:

1. **Block 1 — Universal All-`α`, All-`e₀` `JRB` Smoothness**:
   - `opn_v_and_m_largest_prime_subpoly_of_joint_radical`
   - `opn_alpha_ge_five_euler_prime_bound_of_joint_radical`
   - `opn_alpha_one_bounded_e0_P1_subpoly`
2. **Block 2 — High `v_{q₀}(h)` Constant Bound & Bounded-`|T(q₀)|` Full Smoothness**:
   - `opn_alpha_one_high_vq0_h_euler_prime_bounded`
   - `opn_alpha_one_bounded_T_q0_P1_subpoly`
3. **Block 3 — Pure-`m` `JRB` Inequality & `N`-Free Cofactor Bound**:
   - `pure_m_joint_radical_lt`
   - `opn_T_q0_cofactor_n_free_lower`
4. **Block 4 — Unconditional Uniform Fermat-`q₀` Euler-Prime Sub-Polynomial Bound + `JRB` Upgrade**:
   - `opn_fermat_q0_euler_prime_subpoly_unconditional`
   - `opn_fermat_q0_P1_subpoly_of_joint_radical`
5. **Block 5 — Tier C / Tier D Criteria & Pure-Mathlib Zero-`ω` Selberg × `ABC` Coupling**:
   - `opn_tier_C_violation_omega_ge_inv_delta_of_jrb`
   - `opn_tier_D_of_P1_subpoly_and_K_rpow`
   - `ZeroOmegaSelbergHighExpStmt`
   - `component_omega_gt_of_radical_gt_and_poly_spread_gc`
   - `zero_omega_selberg_abc_component_radical_explosion`
   - `zero_omega_selberg_abc_spread_degree_dichotomy`
6. **Block 6 — Anti-Spoof Filter on `descartesSpoof`**:
   - `descartesSpoof_grand_coupling_filter`
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Self-Contained Private Helpers (`_gc`) -/

private theorem prod_le_prod_real_gc {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hfs (hfa.trans hga)

private theorem m_pos_gc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_gc {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_le_of_prime_dvd_gc {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd_rad : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  exact Nat.le_of_dvd hM (dvd_trans hdvd_rad (radical_dvd_self hM.ne').1)

private theorem prime_dvd_prod_iff_exists_gc {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false,
      hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem sigma_prime_pow_pos_gc {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prod_lt_prod_nat_of_nonempty_gc {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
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

private theorem sigma_m_sq_eq_prod_gc {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ y ∈ P.m.primeFactors, σ 1 (y ^ (2 * P.m.factorization y)) := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_gc P).ne'
  rw [sigma_one_eq_prod_primeFactors hm2_ne, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem factorization_prod_prime_pow_gc (S : Finset ℕ) (hS : ∀ x ∈ S, x.Prime)
    (f : ℕ → ℕ) (t : ℕ) :
    (∏ x ∈ S, x ^ f x).factorization t = if t ∈ S then f t else 0 := by
  classical
  rw [Nat.factorization_prod_apply fun x hx ↦ pow_ne_zero _ (hS x hx).ne_zero]
  have hsum : ∑ x ∈ S, (x ^ f x).factorization t = ∑ x ∈ S, if t = x then f x else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(hS x hx).factorization_pow, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem prod_primes_dvd_of_dvd_gc {S : Finset ℕ} {M : ℕ} (hM : M ≠ 0)
    (hS : ∀ x ∈ S, x.Prime) (hdvd : ∀ x ∈ S, x ∣ M) : ∏ x ∈ S, x ∣ M := by
  have hprod_ne : ∏ x ∈ S, x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦ (hS x hx).ne_zero
  rw [← Nat.factorization_le_iff_dvd hprod_ne hM]
  intro t
  have hpow : ∏ x ∈ S, x = ∏ x ∈ S, x ^ 1 := Finset.prod_congr rfl fun x _ ↦ (pow_one x).symm
  rw [hpow, factorization_prod_prime_pow_gc S hS (fun _ ↦ 1) t]
  split_ifs with ht
  · exact ((hS t ht).dvd_iff_one_le_factorization hM).mp (hdvd t ht)
  · exact Nat.zero_le _

private theorem prime_coprime_prod_of_not_mem_gc {S : Finset ℕ} {r : ℕ} (hr : r.Prime)
    (hS : ∀ x ∈ S, x.Prime) (hrS : r ∉ S) (f : ℕ → ℕ) :
    Nat.Coprime r (∏ x ∈ S, x ^ f x) := by
  refine Nat.Coprime.prod_right fun x hx ↦ Nat.Coprime.pow_right (f x) ?_
  exact (Nat.coprime_primes hr (hS x hx)).mpr fun heq ↦ hrS (heq ▸ hx)

private theorem exists_euler_preimage_gc {n : ℕ} (P : OddPerfectParams n) :
    ∃ q₁ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := by
  have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h]; dsimp only [OddPerfectParams.index]; ring
  have hp_dvd_σm : P.p ∣ ∏ y ∈ P.m.primeFactors, σ 1 (y ^ (2 * P.m.factorization y)) := by
    rw [← sigma_m_sq_eq_prod_gc P, hσm_eq]
    have hα_ne : P.α ≠ 0 := by have := P.hα4; omega
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p hα_ne) _
  exact (prime_dvd_prod_iff_exists_gc P.m.primeFactors _ P.hp_prime).mp hp_dvd_σm

private theorem sigma_prime_pow_lt_two_mul_gc {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) := by
    calc
      (q - 1) * σ 1 (q ^ k) < q ^ (k + 1) := by omega
      _ = q * q ^ k := pow_succ' q k
      _ ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_lt_sigma_prime_pow_gc {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem nthLargestPrimeFactor_one_eq_p_or_mem_m_gc {n : ℕ} (P : OddPerfectParams n) :
    nthLargestPrimeFactor n 1 = P.p ∨ nthLargestPrimeFactor n 1 ∈ P.m.primeFactors := by
  have hpf := (omega_and_radical_eq_of_params n P).1
  have hne : n.primeFactors.Nonempty := ⟨P.p, by rw [hpf]; exact Finset.mem_insert_self _ _⟩
  have hmem : nthLargestPrimeFactor n 1 ∈ insert P.p P.m.primeFactors := by
    rw [← hpf]
    exact nthLargestPrimeFactor_one_mem_primeFactors hne
  exact Finset.mem_insert.mp hmem

/-! ### Block 1 — Universal All-`α`, All-`e₀` `JRB` Smoothness -/

/-- Self-contained uniform all-`α` master boxed inequality with Triple
`0 = (1, (p - 1) * σ(p^α), p^(α + 1))` and `Π(S) ≤ n ^ 2`. -/
private theorem master_all_alpha_joint_radical_lt_gc {n r : ℕ} (P : OddPerfectParams n)
    {q₁ : ℕ} (hp_dvd_q₁ : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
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
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_gc P.hp_prime P.α),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α, Nat.coprime_one_left _⟩
    · simp only [a, b, c, Fin.cases_succ]
      have hq2 : 2 ≤ q i := (hq_prime i).two_le
      exact ⟨Nat.zero_lt_one,
        Nat.mul_pos (by omega) (sigma_prime_pow_pos_gc (hq_prime i) _),
        one_add_pred_mul_sigma_one_prime_pow (hq_prime i) _, Nat.coprime_one_left _⟩
  have hprod_c : ∏ j : Fin (r + 1), c j = PiS := by
    rw [Fin.prod_univ_succ]
    change P.p ^ (P.α + 1) * ∏ i : Fin r, (q i) ^ (2 * P.m.factorization (q i) + 1) = PiS
    dsimp only [PiS]
    congr 1
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  set SigS : ℕ := ∏ y ∈ S, σ 1 (y ^ (2 * P.m.factorization y))
  have hSigS_pos : 0 < SigS :=
    Finset.prod_pos fun y hy ↦ sigma_prime_pow_pos_gc (hS_prime y hy) _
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
      factorization_prod_prime_pow_gc S hS_prime (layeredInMult P S) t]
    have hSig_fact : SigS.factorization t = layeredInMult P S t := by
      dsimp only [SigS, layeredInMult]
      rw [Nat.factorization_prod_apply]
      intro y hy; exact (sigma_prime_pow_pos_gc (hS_prime y hy) _).ne'
    rw [hSig_fact]
    by_cases htp : t = P.p
    · subst htp
      simp only [↓reduceIte, hp_not_S, add_zero]
      have h1 : 1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p :=
        (P.hp_prime.dvd_iff_one_le_factorization
          (sigma_prime_pow_pos_gc (hS_prime q₁ hq₁_S) _).ne').mp hp_dvd_q₁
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
    refine prod_primes_dvd_of_dvd_gc h2sv_pos.ne'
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
    refine radical_le_of_prime_dvd_gc hU_pos fun t ht htdvd ↦ ?_
    obtain ⟨j, -, ht_j⟩ := (prime_dvd_prod_iff_exists_gc Finset.univ _ ht).mp htdvd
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
              exact prime_coprime_prod_of_not_mem_gc ht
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
                  (prime_coprime_prod_of_not_mem_gc ht hS_prime htS (layeredInMult P S))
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
    refine prod_lt_prod_nat_of_nonempty_gc S _ _ ⟨q₁, hq₁_S⟩ fun y hy ↦ ?_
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
      have hm_ne : P.m ≠ 0 := (m_pos_gc P).ne'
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

/-- Real consequence of `master_all_alpha_joint_radical_lt_gc` combined with a single
`JointRadicalBoundStmt` witness on a subset `S ⊆ P.m.primeFactors` containing an Euler
preimage `q₁`, keeping BOTH `P.v` and the full internal multiplicity product
`∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)` on the LHS. -/
private theorem master_all_alpha_v_real_ineq_gc {n r : ℕ} {η C : ℝ}
    (P : OddPerfectParams n) {q₁ : ℕ}
    (hp_dvd_q₁ : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hq₁_S : q₁ ∈ S) (hS_card : S.card = r)
    (PolyS : MvPolynomial (Fin (r + 1)) ℚ) (hC_pos : 0 < C)
    (hJ_wit : ∀ (a b c : Fin (r + 1) → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) PolyS ≠ 0 →
      (∏ i : Fin (r + 1), (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin (r + 1), a i * b i * c i) : ℝ))
    (hno_poly : ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ S) →
      (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
      MvPolynomial.aeval
        (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
        PolyS ≠ 0) :
    (P.v : ℝ) *
        (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
          (x : ℝ) ^ (layeredInMult P S x - 1)) <
      C * ((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ) ^ η *
        (∏ x ∈ S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0), (x : ℝ)) := by
  classical
  let eqv : Fin r ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
  let q : Fin r → ℕ := fun i ↦ (eqv i : ℕ)
  have hq_inj : Function.Injective q := Subtype.val_injective.comp eqv.injective
  have hq_img : Finset.image q Finset.univ = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv i).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩
  have hq_mem : ∀ i, q i ∈ S := fun i ↦ (eqv i).2
  have hq_ex : ∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) :=
    ⟨eqv.symm ⟨q₁, hq₁_S⟩, by simpa [q] using hp_dvd_q₁⟩
  obtain ⟨htriplets, hprod_c, hboxed, _⟩ :=
    master_all_alpha_joint_radical_lt_gc P hp_dvd_q₁ S hS_sub hq₁_S q hq_inj hq_img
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
  have hjrb := hJ_wit a b c
    (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2)
    (by rw [haeval_eq]; exact hno_poly q hq_inj hq_mem hq_ex)
  have hprod_c_real : (∏ j : Fin (r + 1), (c j : ℝ)) = (PiS : ℝ) := by
    rw [← Nat.cast_prod, hprod_c]
  rw [hprod_c_real] at hjrb
  set Sh : Finset ℕ := S.filter (fun x ↦ x ∣ P.s * P.v ^ 2)
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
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
  have hnat_red :
      radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
          (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) <
        PiS * (∏ x ∈ S_zero_nh, x) := by
    have hmul_lt :
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
            (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
            (∏ x ∈ S_zero_h, x) <
          (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by
      calc
        (radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
              (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
              (∏ x ∈ S_zero_h, x)
            = radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ S_zero_h, x) *
                (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) := by ring
        _ ≤ radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v * (∏ x ∈ Sh, x) *
              (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPh_ge)
        _ < PiS * (∏ x ∈ S_zero, x) := hboxed
        _ = (PiS * (∏ x ∈ S_zero_nh, x)) * (∏ x ∈ S_zero_h, x) := by rw [hS_zero_split]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hreal_red :
      (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) * (P.v : ℝ) *
          (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1)) <
        (PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ)) := by
    have hcast : ((radical (∏ j : Fin (r + 1), a j * b j * c j) * P.v *
        (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) : ℕ) : ℝ) <
        ((PiS * (∏ x ∈ S_zero_nh, x) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_red
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using hcast
  have hPi_split : (PiS : ℝ) = (PiS : ℝ) ^ (1 - η) * (PiS : ℝ) ^ η := by
    rw [← Real.rpow_add hPiS_pos, sub_add_cancel, Real.rpow_one]
  have hmul_comb :
      ((P.v : ℝ) * (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1))) * (PiS : ℝ) ^ (1 - η) <
        (C * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
    have hLHS_nn : 0 ≤ (P.v : ℝ) * (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
    calc
      ((P.v : ℝ) * (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1))) * (PiS : ℝ) ^ (1 - η)
          ≤ ((P.v : ℝ) * (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1))) *
              (C * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hjrb hLHS_nn
      _ = C * ((radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) * (P.v : ℝ) *
            (∏ x ∈ S_pos, (x : ℝ) ^ (layeredInMult P S x - 1))) := by ring
      _ < C * ((PiS : ℝ) * (∏ x ∈ S_zero_nh, (x : ℝ))) :=
            mul_lt_mul_of_pos_left hreal_red hC_pos
      _ = (C * (PiS : ℝ) ^ η * (∏ x ∈ S_zero_nh, (x : ℝ))) * (PiS : ℝ) ^ (1 - η) := by
            conv_lhs => rw [hPi_split]
            ring
  exact lt_of_mul_lt_mul_right hmul_comb (Real.rpow_pos_of_pos hPiS_pos _).le

/-- **Universal `v`-Smoothness and `m`-Smoothness (ALL `α ≥ 1`, ALL `e₀ ≥ 1`)**:
under `JointRadicalBoundStmt`, for every `δ > 0`, there exist `Rmax`, fixed nonzero polynomials
`Poly r : MvPolynomial (Fin (r + 1)) ℚ` (`1 ≤ r ≤ Rmax`, 100% independent of `ω(n)` and all
exponents), and `A > 0` such that every OPN `n = p^α * m^2` (canonical `P`) off `Poly r = 0`
satisfies:
1. `(P.v : ℝ) ≤ A * (n : ℝ) ^ δ`;
2. `∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ` (i.e. `P₁(m) ≤ A * n ^ δ`). -/
theorem opn_v_and_m_largest_prime_subpoly_of_joint_radical
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ((P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
          ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  classical
  obtain ⟨Rmax₀, Poly₀, A₀, hPoly₀_ne, hA₀_pos, hidx_all⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ (δ / 2) (by positivity)
  obtain ⟨Poly_v, C_v, hPoly_v_ne, hC_v_pos, hJ_v⟩ := hJ 2 (δ / 4) (by positivity)
  let Rmax : ℕ := max 1 Rmax₀
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦
    match r with
    | 1 => if 1 ≤ Rmax₀ then Poly₀ 1 * Poly_v else Poly_v
    | k => Poly₀ k
  have hPoly_ne : ∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0 := by
    intro r hr1 hr2
    cases r with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        change (if 1 ≤ Rmax₀ then Poly₀ 1 * Poly_v else Poly_v) ≠ 0
        split_ifs with h1
        · exact mul_ne_zero (hPoly₀_ne 1 le_rfl h1) hPoly_v_ne
        · exact hPoly_v_ne
      | succ k' =>
        have hr_le : k' + 2 ≤ Rmax₀ := by omega
        exact hPoly₀_ne (k' + 2) (by omega) hr_le
  set A : ℝ := max 1 A₀ * max 1 C_v
  have hA_pos : 0 < A := by positivity
  have hA₀_le_A : A₀ ≤ A := by
    calc A₀ ≤ max 1 A₀ := le_max_right 1 A₀
      _ = max 1 A₀ * 1 := (mul_one _).symm
      _ ≤ max 1 A₀ * max 1 C_v := mul_le_mul_of_nonneg_left (le_max_left 1 C_v) (by positivity)
  have hCv_le_A : C_v ≤ A := by
    calc C_v ≤ max 1 C_v := le_max_right 1 C_v
      _ = 1 * max 1 C_v := (one_mul _).symm
      _ ≤ max 1 A₀ * max 1 C_v := mul_le_mul_of_nonneg_right (le_max_left 1 A₀) (by positivity)
  have hCvA₀_le_A : C_v * A₀ ≤ A := by
    calc C_v * A₀ = A₀ * C_v := mul_comm C_v A₀
      _ ≤ max 1 A₀ * max 1 C_v :=
          mul_le_mul (le_max_right 1 A₀) (le_max_right 1 C_v) hC_v_pos.le (by positivity)
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hidx_res := hidx_all n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq
  have hidx_bound : ∀ r : ℕ, r.Prime → r ∣ P.index → (r : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / 2) := by
    rcases hidx_res with ⟨hidx, _⟩ | ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · intro r hr_p hr_dvd
      have hdiv_eq : σ 1 (P.m ^ 2) / P.p ^ P.α = P.index := by
        have h := P.hsigma_m
        change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
        have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
          rw [h]; dsimp only [OddPerfectParams.index]; ring
        rw [hσm, Nat.mul_div_cancel_left _ (pow_pos P.hp_prime.pos _)]
      exact hidx r hr_p (hdiv_eq.symm ▸ hr_dvd)
    · exfalso
      apply hno_poly_all
      refine ⟨r, hr1, hr2.trans (le_max_right 1 Rmax₀), q, hq_inj, hq_mem, hq_ex, ?_⟩
      cases r with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          change MvPolynomial.aeval _ (if 1 ≤ Rmax₀ then Poly₀ 1 * Poly_v else Poly_v) = 0
          have h1R : 1 ≤ Rmax₀ := by omega
          simp only [h1R, ↓reduceIte, map_mul, hzero, zero_mul]
        | succ k' => exact hzero
  have hno_poly_v : ∀ (q : Fin 1 → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
      (∃ i₀ : Fin 1, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
      MvPolynomial.aeval
        (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
        Poly_v ≠ 0 := by
    intro q hq_inj hq_mem hq_ex hzero
    apply hno_poly_all
    refine ⟨1, le_rfl, le_max_left 1 Rmax₀, q, hq_inj, hq_mem, hq_ex, ?_⟩
    change MvPolynomial.aeval _ (if 1 ≤ Rmax₀ then Poly₀ 1 * Poly_v else Poly_v) = 0
    split_ifs with h1R
    · rw [map_mul, hzero, mul_zero]
    · exact hzero
  obtain ⟨q₁, hq₁_mem, hp_dvd_q₁⟩ := exists_euler_preimage_gc P
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hS_card : ({q₁} : Finset ℕ).card = 1 := Finset.card_singleton q₁
  have hS_sub : ({q₁} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hq₁_mem
  have hv_raw := master_all_alpha_v_real_ineq_gc (η := δ / 4) (C := C_v) P hp_dvd_q₁ {q₁} hS_sub
    (Finset.mem_singleton_self q₁) hS_card Poly_v hC_v_pos hJ_v
    (fun q hq_inj hq_S hq_ex ↦ hno_poly_v q hq_inj (fun i ↦ hS_sub (hq_S i)) hq_ex)
  have hPi_le_n2 :
      P.p ^ (P.α + 1) * ∏ y ∈ ({q₁} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) ≤ n ^ 2 := by
    let q : Fin 1 → ℕ := fun _ ↦ q₁
    have hq_inj : Function.Injective q := fun i j _ ↦ Subsingleton.elim i j
    have hq_img : Finset.image q Finset.univ = {q₁} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, q,
        exists_const, eq_comm]
    exact (master_all_alpha_joint_radical_lt_gc P hp_dvd_q₁ {q₁} hS_sub
      (Finset.mem_singleton_self q₁) q hq_inj hq_img).2.2.2
  have hPi_rpow :
      (((P.p ^ (P.α + 1) * ∏ y ∈ ({q₁} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^
        (δ / 4) ≤ (n : ℝ) ^ (δ / 2) := by
    have hcast :
        ((P.p ^ (P.α + 1) * ∏ y ∈ ({q₁} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ) ≤
          ((n : ℝ) ^ (2 : ℝ)) := by
      rw [Real.rpow_two]; exact_mod_cast hPi_le_n2
    calc
      (((P.p ^ (P.α + 1) * ∏ y ∈ ({q₁} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^
          (δ / 4)
          ≤ ((n : ℝ) ^ (2 : ℝ)) ^ (δ / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
      _ = (n : ℝ) ^ (2 * (δ / 4)) := (Real.rpow_mul hn_pos.le 2 (δ / 4)).symm
      _ = (n : ℝ) ^ (δ / 2) := by ring_nf
  have hone_le_pos :
      (1 : ℝ) ≤ ∏ x ∈ ({q₁} : Finset ℕ).filter (fun x ↦ 1 ≤ layeredInMult P {q₁} x),
        (x : ℝ) ^ (layeredInMult P {q₁} x - 1) := by
    have hnat : 1 ≤ ∏ x ∈ ({q₁} : Finset ℕ).filter (fun x ↦ 1 ≤ layeredInMult P {q₁} x),
        x ^ (layeredInMult P {q₁} x - 1) := by
      refine Finset.one_le_prod fun x hx ↦ one_le_pow₀ ?_
      have hx_eq : x = q₁ := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
      subst hx_eq
      exact (Nat.prime_of_mem_primeFactors hq₁_mem).one_le
    simpa only [Nat.cast_one, Nat.cast_prod, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr hnat
  have hv_le_rhs :
      (P.v : ℝ) ≤ C_v * (n : ℝ) ^ (δ / 2) *
        (∏ x ∈ ({q₁} : Finset ℕ).filter
          (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0), (x : ℝ)) := by
    have h1 : (P.v : ℝ) ≤ (P.v : ℝ) *
        (∏ x ∈ ({q₁} : Finset ℕ).filter (fun x ↦ 1 ≤ layeredInMult P {q₁} x),
          (x : ℝ) ^ (layeredInMult P {q₁} x - 1)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hone_le_pos
    have h2 : C_v * (((P.p ^ (P.α + 1) *
        ∏ y ∈ ({q₁} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ (δ / 4) ≤
        C_v * (n : ℝ) ^ (δ / 2) := mul_le_mul_of_nonneg_left hPi_rpow hC_v_pos.le
    have h3 : 0 ≤ ∏ x ∈ ({q₁} : Finset ℕ).filter
        (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0), (x : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact (h1.trans hv_raw.le).trans (mul_le_mul_of_nonneg_right h2 h3)
  have hv_bound : (P.v : ℝ) ≤ A * (n : ℝ) ^ δ := by
    by_cases hq₁_h : q₁ ∣ P.s * P.v ^ 2
    · have hempty : ({q₁} : Finset ℕ).filter
          (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl hnh _
        exact hnh hq₁_h
      rw [hempty, Finset.prod_empty, mul_one] at hv_le_rhs
      calc
        (P.v : ℝ) ≤ C_v * (n : ℝ) ^ (δ / 2) := hv_le_rhs
        _ ≤ A * (n : ℝ) ^ δ :=
            mul_le_mul hCv_le_A
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) hA_pos.le
    · have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_mem
      have hq₁_dvd_m2 : q₁ ∣ (P.s * P.v ^ 2) * P.index := by
        have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
          dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
        rw [← hm2_eq]
        exact dvd_pow (Nat.dvd_of_mem_primeFactors hq₁_mem) (by decide)
      have hq₁_idx : q₁ ∣ P.index := (hq₁_p.dvd_mul.mp hq₁_dvd_m2).resolve_left hq₁_h
      have hq₁_le : (q₁ : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / 2) := hidx_bound q₁ hq₁_p hq₁_idx
      have hprod_le : (∏ x ∈ ({q₁} : Finset ℕ).filter
          (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0), (x : ℝ)) ≤ (q₁ : ℝ) := by
        have hnat : (∏ x ∈ ({q₁} : Finset ℕ).filter
            (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0), x) ≤ q₁ := by
          have hsub : ({q₁} : Finset ℕ).filter
              (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0) ⊆ {q₁} :=
            Finset.filter_subset _ _
          calc
            (∏ x ∈ ({q₁} : Finset ℕ).filter
                (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₁} x = 0), x)
                ≤ ∏ x ∈ ({q₁} : Finset ℕ), x :=
                  Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦ by
                    have hxeq := Finset.mem_singleton.mp hx
                    subst hxeq
                    exact hq₁_p.one_le
            _ = q₁ := Finset.prod_singleton _ _
        simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
      calc
        (P.v : ℝ) ≤ C_v * (n : ℝ) ^ (δ / 2) * (q₁ : ℝ) :=
          hv_le_rhs.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        _ ≤ C_v * (n : ℝ) ^ (δ / 2) * (A₀ * (n : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hq₁_le (by positivity)
        _ = (C_v * A₀) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) := by ring
        _ = (C_v * A₀) * (n : ℝ) ^ δ := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        _ ≤ A * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_right hCvA₀_le_A (Real.rpow_nonneg hn_pos.le _)
  refine ⟨hv_bound, fun r hr_mem ↦ ?_⟩
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_m : r ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hr_mem
  by_cases hr_idx : r ∣ P.index
  · calc
      (r : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / 2) := hidx_bound r hr_p hr_idx
      _ ≤ A * (n : ℝ) ^ δ :=
          mul_le_mul hA₀_le_A (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (Real.rpow_nonneg hn_pos.le _) hA_pos.le
  · have hr_dvd_v : r ∣ P.v := by
      rcases hr_p.dvd_mul.mp hr_dvd_m with hr_su | hr_v
      · exfalso
        apply hr_idx
        dsimp only [OddPerfectParams.index]
        rcases hr_p.dvd_mul.mp hr_su with hr_s | hr_u
        · exact dvd_mul_of_dvd_left hr_s _
        · exact dvd_mul_of_dvd_right (dvd_pow hr_u (by decide)) _
      · exact hr_v
    have hr_le_v : (r : ℝ) ≤ (P.v : ℝ) := by exact_mod_cast Nat.le_of_dvd P.hv_pos hr_dvd_v
    exact hr_le_v.trans hv_bound

/-- For `5 ≤ P.α`, pure-`ℕ` `p ^ (3 * α) < 4 * v ^ 4 * n` + universal `v`-smoothness yield
`(P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ)` (and `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * n ^ δ`
whenever `1 ≤ 3 * (P.α : ℝ) * (δ / 2)`). -/
theorem opn_alpha_ge_five_euler_prime_bound_of_joint_radical
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α →
        ((P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
          (1 ≤ 3 * (P.α : ℝ) * (δ / 2) →
            (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨Rmax, Poly, A₀, hPoly_ne, hA₀_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ (δ / 2) (by positivity)
  set M : ℝ := max 1 (4 * A₀ ^ 4)
  set A : ℝ := max A₀ M
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (hM_ge1.trans (le_max_right A₀ M))
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P hα5 ↦ ?_⟩
  rcases hvm n hodd hperf P with ⟨hv_le, hm_le⟩ | hex
  · left
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (by omega : 0 < P.α)
    have h3α_ge15 : (15 : ℝ) ≤ 3 * (P.α : ℝ) := by
      have : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
      linarith
    -- Pure-`ℕ`: `P.p ^ (3 * P.α) < 4 * P.v ^ 4 * n`.
    have hp3α_nat : P.p ^ (3 * P.α) < 4 * P.v ^ 4 * n := by
      have hpα_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
        rw [← P.hsigma_p]
        exact pow_lt_sigma_prime_pow_gc P.hp_prime (by omega)
      have hp2α_lt : P.p ^ (2 * P.α) < 4 * P.s ^ 2 * P.v ^ 4 := by
        have hsq := Nat.pow_lt_pow_left hpα_lt (by decide : 2 ≠ 0)
        calc
          P.p ^ (2 * P.α) = (P.p ^ P.α) ^ 2 := by rw [← pow_mul, mul_comm]
          _ < (2 * P.s * P.v ^ 2) ^ 2 := hsq
          _ = 4 * P.s ^ 2 * P.v ^ 4 := by ring
      have hs2_le_m2 : P.s ^ 2 ≤ P.m ^ 2 := by
        have hs_le_m : P.s ≤ P.m := by
          dsimp only [OddPerfectParams.m]
          calc P.s = P.s * 1 * 1 := by ring
            _ ≤ P.s * P.u * P.v := Nat.mul_le_mul (Nat.mul_le_mul_left P.s P.hu_pos) P.hv_pos
        exact Nat.pow_le_pow_left hs_le_m 2
      have hps2_le_n : P.p ^ P.α * P.s ^ 2 ≤ n := by
        conv_rhs => rw [P.hn_eq]
        exact Nat.mul_le_mul_left _ hs2_le_m2
      calc
        P.p ^ (3 * P.α) = P.p ^ (2 * P.α) * P.p ^ P.α := by rw [← pow_add]; ring_nf
        _ < (4 * P.s ^ 2 * P.v ^ 4) * P.p ^ P.α :=
            Nat.mul_lt_mul_of_pos_right hp2α_lt (pow_pos P.hp_prime.pos P.α)
        _ = 4 * P.v ^ 4 * (P.p ^ P.α * P.s ^ 2) := by ring
        _ ≤ 4 * P.v ^ 4 * n := Nat.mul_le_mul_left _ hps2_le_n
    have hp3α_real : (P.p : ℝ) ^ (3 * (P.α : ℝ)) ≤ M * (n : ℝ) ^ (1 + 2 * δ) := by
      have hcast : ((P.p ^ (3 * P.α) : ℕ) : ℝ) < ((4 * P.v ^ 4 * n : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hp3α_nat
      have hlhs : ((P.p ^ (3 * P.α) : ℕ) : ℝ) = (P.p : ℝ) ^ (3 * (P.α : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have hv4 : (P.v : ℝ) ^ 4 ≤ A₀ ^ 4 * (n : ℝ) ^ (2 * δ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hv_le 4
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)) 4, ← Real.rpow_mul hn_pos.le] at h1
        have hexp : δ / 2 * (4 : ℕ) = 2 * δ := by push_cast; ring
        rwa [hexp] at h1
      rw [hlhs] at hcast
      push_cast at hcast
      calc
        (P.p : ℝ) ^ (3 * (P.α : ℝ)) ≤ 4 * (P.v : ℝ) ^ 4 * (n : ℝ) := hcast.le
        _ ≤ 4 * (A₀ ^ 4 * (n : ℝ) ^ (2 * δ)) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv4 (by norm_num : (0 : ℝ) ≤ 4))
              hn_pos.le
            exact this
        _ = (4 * A₀ ^ 4) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * δ)) := by
            rw [Real.rpow_one]; ring
        _ = (4 * A₀ ^ 4) * (n : ℝ) ^ (1 + 2 * δ) := by rw [← Real.rpow_add hn_pos]
        _ ≤ M * (n : ℝ) ^ (1 + 2 * δ) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le _)
    have hp_rpow_half : (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ / 2) := by
      have hinv_pos : 0 < 1 / (3 * (P.α : ℝ)) := by positivity
      have hpow := Real.rpow_le_rpow (by positivity) hp3α_real hinv_pos.le
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by positivity : 3 * (P.α : ℝ) ≠ 0),
        Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at hpow
      have hM_pow : M ^ (1 / (3 * (P.α : ℝ))) ≤ M := by
        calc M ^ (1 / (3 * (P.α : ℝ))) ≤ M ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM_ge1 (by rw [div_le_one (by positivity)]; linarith)
          _ = M := Real.rpow_one M
      have hexp_le : (1 + 2 * δ) * (1 / (3 * (P.α : ℝ))) ≤ 1 / (3 * (P.α : ℝ)) + δ / 2 := by
        have h1 : (1 + 2 * δ) * (1 / (3 * (P.α : ℝ))) =
            1 / (3 * (P.α : ℝ)) + (2 * δ) / (3 * (P.α : ℝ)) := by ring
        rw [h1]
        have h2 : (2 * δ) / (3 * (P.α : ℝ)) ≤ δ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        linarith
      calc
        (P.p : ℝ) ≤ M ^ (1 / (3 * (P.α : ℝ))) * (n : ℝ) ^ ((1 + 2 * δ) * (1 / (3 * (P.α : ℝ)))) :=
          hpow
        _ ≤ M * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ / 2) :=
          mul_le_mul hM_pow (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)
            (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right A₀ M) (Real.rpow_nonneg hn_pos.le _)
    refine ⟨?_, ?_⟩
    · exact hp_rpow_half.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hA_pos.le)
    · intro h3αδ
      have hinv_le : 1 / (3 * (P.α : ℝ)) ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rcases nthLargestPrimeFactor_one_eq_p_or_mem_m_gc P with hP1_p | hP1_m
      · rw [hP1_p]
        exact hp_rpow_half.trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hA_pos.le)
      · calc
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / 2) := hm_le _ hP1_m
          _ ≤ A * (n : ℝ) ^ δ :=
              mul_le_mul (le_max_left A₀ M)
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                (Real.rpow_nonneg hn_pos.le _) hA_pos.le
  · exact Or.inr hex

/-- For every fixed `E₀ ≥ 1` and `δ > 0`, every `α = 1` OPN with Euler generator exponent
`e₀ ≤ E₀` satisfies `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ` off fixed `Poly r = 0`. -/
theorem opn_alpha_one_bounded_e0_P1_subpoly
    (hJ : JointRadicalBoundStmt) (E₀ : ℕ) (hE₀ : 1 ≤ E₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ ≤ E₀ →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  have hE₀R : (1 : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE₀
  obtain ⟨Rmax, Poly, A₀, hPoly_ne, hA₀_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ (δ / (2 * (E₀ : ℝ))) (by positivity)
  set A : ℝ := max A₀ (2 * A₀ ^ (2 * E₀))
  have hA_pos : 0 < A := lt_of_lt_of_le hA₀_pos (le_max_left _ _)
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P _ q₀ hq₀_mem hp_dvd he₀_le ↦ ?_⟩
  rcases hvm n hodd hperf P with ⟨_, hm_le⟩ | hex
  · left
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hδ'_le : δ / (2 * (E₀ : ℝ)) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rcases nthLargestPrimeFactor_one_eq_p_or_mem_m_gc P with hP1_p | hP1_m
    · rw [hP1_p]
      have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
      have hp_nat : P.p ≤ 2 * q₀ ^ (2 * E₀) := by
        have h1 : P.p ≤ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
          Nat.le_of_dvd (sigma_prime_pow_pos_gc hq₀_p _) hp_dvd
        have h2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) < 2 * q₀ ^ (2 * P.m.factorization q₀) :=
          sigma_prime_pow_lt_two_mul_gc hq₀_p _
        have h3 : q₀ ^ (2 * P.m.factorization q₀) ≤ q₀ ^ (2 * E₀) :=
          Nat.pow_le_pow_right hq₀_p.pos (by omega)
        omega
      have hp_real : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E₀) := by exact_mod_cast hp_nat
      have hq₀_le : (q₀ : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / (2 * (E₀ : ℝ))) := hm_le q₀ hq₀_mem
      have hq₀_pow : (q₀ : ℝ) ^ (2 * E₀) ≤ A₀ ^ (2 * E₀) * (n : ℝ) ^ δ := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_le (2 * E₀)
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / (2 * (E₀ : ℝ)))) (2 * E₀),
          ← Real.rpow_mul hn_pos.le] at h1
        have hexp : δ / (2 * (E₀ : ℝ)) * ((2 * E₀ : ℕ) : ℝ) = δ := by
          push_cast
          field_simp
        rwa [hexp] at h1
      calc
        (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E₀) := hp_real
        _ ≤ 2 * (A₀ ^ (2 * E₀) * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hq₀_pow (by norm_num)
        _ = (2 * A₀ ^ (2 * E₀)) * (n : ℝ) ^ δ := by ring
        _ ≤ A * (n : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
    · calc
        (nthLargestPrimeFactor n 1 : ℝ) ≤ A₀ * (n : ℝ) ^ (δ / (2 * (E₀ : ℝ))) := hm_le _ hP1_m
        _ ≤ A * (n : ℝ) ^ δ :=
            mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ'_le)
              (Real.rpow_nonneg hn_pos.le _) hA_pos.le
  · exact Or.inr hex

/-! ### Block 2 — High `v_{q₀}(h)` Constant Bound & Bounded-`|T(q₀)|` Full Smoothness -/

private theorem odd_of_dvd_odd_gc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_gc {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_gc hodd hqdvd

private theorem factorization_le_one_of_squarefree_gc {s q : ℕ} (hs : Squarefree s) (hq : q.Prime) :
    s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem alpha_one_p_add_one_eq_gc {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * (P.s * P.v ^ 2) := by
  have h := P.hsigma_p
  rw [hα1, sigma_one_prime_pow P.hp_prime] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linarith

private theorem q0_dvd_h_imp_e0_ge_two_gc {n q₀ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_h : q₀ ∣ P.s * P.v ^ 2) : 2 ≤ P.m.factorization q₀ := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have he1 : 1 ≤ P.m.factorization q₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (m_pos_gc P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem)
  by_contra hlt
  have he_eq : P.m.factorization q₀ = 1 := by omega
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := alpha_one_p_add_one_eq_gc P hα1
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_gc hodd P hq₀_mem
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hσq2 : σ 1 (q₀ ^ 2) = q₀ ^ 2 + q₀ + 1 := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hp_dvd_quad : P.p ∣ q₀ ^ 2 + q₀ + 1 := by rwa [he_eq, mul_one, hσq2] at hp_dvd
  set k : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  have hk_eq : k * P.p = q₀ ^ 2 + q₀ + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q₀ ^ 2 + q₀ + 1) := by
    obtain ⟨t, rfl⟩ := hq₀_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_gc hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q₀ - 1) * (k * P.p) = q₀ ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₀_p 2
    rwa [hσq2, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q₀ - 1) * k :=
    le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hk_pos)
  have hadd : q₀ ^ 3 + ((q₀ - 1) * k - 1) = 2 * (q₀ - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q₀ - 1) * k - 1) = (q₀ - 1) * k := by omega
    calc
      q₀ ^ 3 + ((q₀ - 1) * k - 1)
          = (1 + (q₀ - 1) * (k * P.p)) + ((q₀ - 1) * k - 1) := by rw [← hgeom]
      _ = (q₀ - 1) * (k * P.p) + (1 + ((q₀ - 1) * k - 1)) := by ring
      _ = (q₀ - 1) * (k * P.p) + (q₀ - 1) * k := by rw [h1]
      _ = (q₀ - 1) * k * (P.p + 1) := by ring
      _ = (q₀ - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q₀ - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q₀ ∣ (q₀ - 1) * k - 1 :=
    (Nat.dvd_add_right (dvd_pow_self q₀ (by decide))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hq₀_h _)
  have hq_dvd_k1 : q₀ ∣ k + 1 := by
    have hsum : ((q₀ - 1) * k - 1) + (k + 1) = q₀ * k := by
      have hsub1 : (q₀ - 1) * k - 1 + 1 = (q₀ - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q₀ - 1 + 1 = q₀ := by omega
      calc
        ((q₀ - 1) * k - 1) + (k + 1) = ((q₀ - 1) * k - 1 + 1) + k := by ring
        _ = (q₀ - 1) * k + k := by rw [hsub1]
        _ = (q₀ - 1 + 1) * k := by ring
        _ = q₀ * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q₀ k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q₀ ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k)
      (hq₀_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have h2q_le_p1 : 2 * q₀ ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos hq₀_h
    omega
  have hprod_ge : (2 * q₀ - 1) * (2 * q₀ - 1) ≤ q₀ ^ 2 + q₀ + 1 := by
    rw [← hk_eq]
    exact Nat.mul_le_mul (by omega) (by omega)
  zify [(show 1 ≤ 2 * q₀ by omega)] at hprod_ge
  nlinarith

private theorem singleton_q0_PiS_lt_pow_gc {n q₀ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    P.p ^ (P.α + 1) * ∏ y ∈ ({q₀} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) <
      q₀ ^ (6 * P.m.factorization q₀ + 3) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_gc hodd P hq₀_mem
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hp_lt : P.p < 2 * q₀ ^ (2 * P.m.factorization q₀) :=
    lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_gc hq₀_p _) hp_dvd)
      (sigma_prime_pow_lt_two_mul_gc hq₀_p _)
  have hp2_lt : P.p ^ 2 < 4 * q₀ ^ (4 * P.m.factorization q₀) := by
    have hsq := Nat.pow_lt_pow_left hp_lt (by decide : 2 ≠ 0)
    rw [mul_pow, ← pow_mul] at hsq
    simpa only [show 2 ^ 2 = 4 by decide, show 2 * P.m.factorization q₀ * 2 = 4 * P.m.factorization q₀ by ring] using hsq
  have h4_lt : 4 < q₀ ^ 2 := by nlinarith
  rw [hα1, Finset.prod_singleton]
  calc
    P.p ^ (1 + 1) * q₀ ^ (2 * P.m.factorization q₀ + 1)
        < (4 * q₀ ^ (4 * P.m.factorization q₀)) * q₀ ^ (2 * P.m.factorization q₀ + 1) :=
          Nat.mul_lt_mul_of_pos_right hp2_lt (pow_pos hq₀_p.pos _)
    _ = 4 * q₀ ^ (6 * P.m.factorization q₀ + 1) := by
          rw [mul_assoc, ← pow_add]; ring_nf
    _ < q₀ ^ 2 * q₀ ^ (6 * P.m.factorization q₀ + 1) :=
          Nat.mul_lt_mul_of_pos_right h4_lt (pow_pos hq₀_p.pos _)
    _ = q₀ ^ (6 * P.m.factorization q₀ + 3) := by rw [← pow_add]; ring_nf

private theorem singleton_q0_v_lt_of_dvd_h_gc {n q₀ : ℕ} {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_h : q₀ ∣ P.s * P.v ^ 2)
    (Poly₁ : MvPolynomial (Fin 2) ℚ)
    (hJ₁ : ∀ (a b c : Fin 2 → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly₁ ≠ 0 →
      (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ))
    (hno_poly : MvPolynomial.aeval
      (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ 2))
        (fun _ : Fin 1 ↦ (1 : ℚ) / ((q₀ : ℚ) ^ (2 * P.m.factorization q₀ + 1))))
      Poly₁ ≠ 0) :
    (P.v : ℝ) < C * (q₀ : ℝ) ^ (((6 * (P.m.factorization q₀ : ℝ) + 3) * η)) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hS_sub : ({q₀} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hq₀_mem
  have hS_card : ({q₀} : Finset ℕ).card = 1 := Finset.card_singleton q₀
  have hno_S : ∀ (q : Fin 1 → ℕ), Function.Injective q → (∀ i, q i ∈ ({q₀} : Finset ℕ)) →
      (∃ i₀ : Fin 1, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
      MvPolynomial.aeval
        (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
        Poly₁ ≠ 0 := by
    intro q _ hq_S _
    have hq_eq : q = fun _ : Fin 1 ↦ q₀ := by
      funext i; exact Finset.mem_singleton.mp (hq_S i)
    rw [hq_eq, hα1]
    exact hno_poly
  have hv_raw := master_all_alpha_v_real_ineq_gc (η := η) (C := C) P hp_dvd {q₀} hS_sub
    (Finset.mem_singleton_self q₀) hS_card Poly₁ hC hJ₁ hno_S
  have hempty : ({q₀} : Finset ℕ).filter
      (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P {q₀} x = 0) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hnh _
    exact hnh hq₀_h
  have hone_le_pos : (1 : ℝ) ≤ ∏ x ∈ ({q₀} : Finset ℕ).filter (fun x ↦ 1 ≤ layeredInMult P {q₀} x),
      (x : ℝ) ^ (layeredInMult P {q₀} x - 1) := by
    have hnat : 1 ≤ ∏ x ∈ ({q₀} : Finset ℕ).filter (fun x ↦ 1 ≤ layeredInMult P {q₀} x),
        x ^ (layeredInMult P {q₀} x - 1) := by
      refine Finset.one_le_prod fun x hx ↦ one_le_pow₀ ?_
      have hx_eq : x = q₀ := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
      subst hx_eq
      exact hq₀_p.one_le
    simpa only [Nat.cast_one, Nat.cast_prod, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr hnat
  rw [hempty, Finset.prod_empty, mul_one] at hv_raw
  have hv_lt_Pi : (P.v : ℝ) <
      C * (((P.p ^ (P.α + 1) * ∏ y ∈ ({q₀} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ η :=
    lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hone_le_pos) hv_raw
  have hPi_lt : ((P.p ^ (P.α + 1) * ∏ y ∈ ({q₀} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ) <
      (q₀ : ℝ) ^ (6 * (P.m.factorization q₀ : ℝ) + 3) := by
    have hnat := singleton_q0_PiS_lt_pow_gc hodd P hα1 hq₀_mem hp_dvd
    refine ((Nat.cast_lt (α := ℝ)).mpr hnat).trans_eq ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    push_cast
    rfl
  have hPi_rpow :
      (((P.p ^ (P.α + 1) * ∏ y ∈ ({q₀} : Finset ℕ), y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ η <
        (q₀ : ℝ) ^ ((6 * (P.m.factorization q₀ : ℝ) + 3) * η) := by
    have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg _) hPi_lt hη
    rwa [← Real.rpow_mul (Nat.cast_nonneg _)] at h1
  exact hv_lt_Pi.trans (mul_lt_mul_of_pos_left hPi_rpow hC)

/-- **High `v_{q₀}(h)` Constant Bound (`F1A-6`, Oracle-1 Fixed)**:
under `JointRadicalBoundStmt`, for every `θ ∈ (0, 1]`, there exist a fixed nonzero polynomial
`Poly₁ : MvPolynomial (Fin 2) ℚ` and constant `B > 0` such that every `α = 1` OPN with
`θ * e₀ + 2 ≤ v_{q₀}(s * v ^ 2)` satisfies `(P.p : ℝ) < B` off `Poly₁ = 0`. -/
theorem opn_alpha_one_high_vq0_h_euler_prime_bounded
    (hJ : JointRadicalBoundStmt) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ (Poly₁ : MvPolynomial (Fin 2) ℚ) (B : ℝ), Poly₁ ≠ 0 ∧ 0 < B ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          θ * (P.m.factorization q₀ : ℝ) + 2 ≤ ((P.s * P.v ^ 2).factorization q₀ : ℝ) →
          (P.p : ℝ) < B ∨
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ 2))
              (fun _ : Fin 1 ↦ (1 : ℚ) / ((q₀ : ℚ) ^ (2 * P.m.factorization q₀ + 1))))
            Poly₁ = 0 := by
  obtain ⟨Poly₁, C₁, hPoly₁_ne, hC₁_pos, hJ₁⟩ := hJ 2 (θ / 24) (by positivity)
  set M : ℝ := max 1 C₁
  set B : ℝ := 8 * M ^ (8 / θ)
  have hM_ge1 : 1 ≤ M := le_max_left 1 C₁
  have hB_pos : 0 < B := by positivity
  refine ⟨Poly₁, B, hPoly₁_ne, hB_pos, fun n hodd _ P hα1 q₀ hq₀_mem hp_dvd hvh ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly ↦ ?_
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_gc hodd P hq₀_mem
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by
    have : (3 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀3
    linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := zero_lt_one.trans hq₀_gt1
  have hvh_pos : 1 ≤ (P.s * P.v ^ 2).factorization q₀ := by
    have h1 : (2 : ℝ) ≤ ((P.s * P.v ^ 2).factorization q₀ : ℝ) := by
      have : 0 ≤ θ * (P.m.factorization q₀ : ℝ) := mul_nonneg hθ0.le (Nat.cast_nonneg _)
      linarith
    have h2 : 2 ≤ (P.s * P.v ^ 2).factorization q₀ := by exact_mod_cast h1
    omega
  have hq₀_h : q₀ ∣ P.s * P.v ^ 2 :=
    (hq₀_p.dvd_iff_one_le_factorization
      (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne').mpr hvh_pos
  have hv_lt := singleton_q0_v_lt_of_dvd_h_gc (by positivity : 0 < θ / 24) hC₁_pos hodd P hα1
    hq₀_mem hp_dvd hq₀_h Poly₁ hJ₁ hno_poly
  have hfact_h : (P.s * P.v ^ 2).factorization q₀ ≤ 1 + 2 * P.v.factorization q₀ := by
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hs1 := factorization_le_one_of_squarefree_gc P.hs_squarefree hq₀_p
    omega
  have hv_exp_lb : (θ / 2) * (P.m.factorization q₀ : ℝ) + 1 / 2 ≤ (P.v.factorization q₀ : ℝ) := by
    have hcast : ((P.s * P.v ^ 2).factorization q₀ : ℝ) ≤ 1 + 2 * (P.v.factorization q₀ : ℝ) := by
      exact_mod_cast hfact_h
    linarith
  have hq_pow_le_v : (q₀ : ℝ) ^ ((θ / 2) * (P.m.factorization q₀ : ℝ) + 1 / 2) ≤ (P.v : ℝ) := by
    have hnat : q₀ ^ P.v.factorization q₀ ≤ P.v :=
      Nat.le_of_dvd P.hv_pos (Nat.ordProj_dvd P.v q₀)
    have hcast : (q₀ : ℝ) ^ (P.v.factorization q₀ : ℝ) ≤ (P.v : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    exact (Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hv_exp_lb).trans hcast
  set e₀R : ℝ := (P.m.factorization q₀ : ℝ)
  have hsplit : (q₀ : ℝ) ^ ((θ / 4) * e₀R) * (q₀ : ℝ) ^ ((6 * e₀R + 3) * (θ / 24)) <
      C₁ * (q₀ : ℝ) ^ ((6 * e₀R + 3) * (θ / 24)) := by
    rw [← Real.rpow_add hq₀_pos]
    have hexp : (θ / 4) * e₀R + (6 * e₀R + 3) * (θ / 24) ≤ (θ / 2) * e₀R + 1 / 2 := by
      nlinarith
    exact ((Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp).trans hq_pow_le_v).trans_lt hv_lt
  have hq_quarter_lt : (q₀ : ℝ) ^ ((θ / 4) * e₀R) < M :=
    (lt_of_mul_lt_mul_right hsplit (Real.rpow_pos_of_pos hq₀_pos _).le).trans_le (le_max_right 1 C₁)
  have hq_2e0_lt : (q₀ : ℝ) ^ (2 * P.m.factorization q₀) < M ^ (8 / θ) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq_quarter_lt
      (by positivity : 0 < 8 / θ)
    rw [← Real.rpow_mul hq₀_pos.le] at hpow
    have hexp : (θ / 4) * e₀R * (8 / θ) = ((2 * P.m.factorization q₀ : ℕ) : ℝ) := by
      dsimp only [e₀R]; push_cast; field_simp; ring
    rw [hexp, Real.rpow_natCast] at hpow
    exact hpow
  have hp_lt_2q : (P.p : ℝ) < 2 * (q₀ : ℝ) ^ (2 * P.m.factorization q₀) := by
    have hnat : P.p < 2 * q₀ ^ (2 * P.m.factorization q₀) :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_gc hq₀_p _) hp_dvd)
        (sigma_prime_pow_lt_two_mul_gc hq₀_p _)
    exact_mod_cast hnat
  calc
    (P.p : ℝ) < 2 * (q₀ : ℝ) ^ (2 * P.m.factorization q₀) := hp_lt_2q
    _ < 2 * M ^ (8 / θ) := mul_lt_mul_of_pos_left hq_2e0_lt (by norm_num)
    _ ≤ 8 * M ^ (8 / θ) := by
        have : 0 < M ^ (8 / θ) := by positivity
        linarith

private theorem opn_alpha_one_vq0_h_ge_e0_bounded_gc
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly₁ : MvPolynomial (Fin 2) ℚ) (B : ℝ), Poly₁ ≠ 0 ∧ 0 < B ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ ≤ (P.s * P.v ^ 2).factorization q₀ →
          (P.p : ℝ) < B ∨
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ 2))
              (fun _ : Fin 1 ↦ (1 : ℚ) / ((q₀ : ℚ) ^ (2 * P.m.factorization q₀ + 1))))
            Poly₁ = 0 := by
  obtain ⟨Poly₁, C₁, hPoly₁_ne, hC₁_pos, hJ₁⟩ := hJ 2 (1 / 30 : ℝ) (by norm_num)
  set M : ℝ := max 1 C₁
  set B : ℝ := 2 * M ^ (24 : ℕ)
  have hM_ge1 : 1 ≤ M := le_max_left 1 C₁
  have hB_pos : 0 < B := by positivity
  refine ⟨Poly₁, B, hPoly₁_ne, hB_pos, fun n hodd _ P hα1 q₀ hq₀_mem hp_dvd hvh ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly ↦ ?_
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_gc hodd P hq₀_mem
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by
    have : (3 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀3
    linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := zero_lt_one.trans hq₀_gt1
  have he1 : 1 ≤ P.m.factorization q₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (m_pos_gc P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem)
  have hq₀_h : q₀ ∣ P.s * P.v ^ 2 :=
    (hq₀_p.dvd_iff_one_le_factorization
      (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne').mpr (by omega)
  have he2 : 2 ≤ P.m.factorization q₀ := q0_dvd_h_imp_e0_ge_two_gc hodd P hα1 hq₀_mem hp_dvd hq₀_h
  have hfact_h : (P.s * P.v ^ 2).factorization q₀ ≤ 1 + 2 * P.v.factorization q₀ := by
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hs1 := factorization_le_one_of_squarefree_gc P.hs_squarefree hq₀_p
    omega
  have h3v : P.m.factorization q₀ ≤ 3 * P.v.factorization q₀ := by omega
  have hv_lt := singleton_q0_v_lt_of_dvd_h_gc (by norm_num : (0 : ℝ) < 1 / 30) hC₁_pos hodd P hα1
    hq₀_mem hp_dvd hq₀_h Poly₁ hJ₁ hno_poly
  set e₀R : ℝ := (P.m.factorization q₀ : ℝ)
  have he₂R : (2 : ℝ) ≤ e₀R := by dsimp only [e₀R]; exact_mod_cast he2
  have hq_pow_le_v : (q₀ : ℝ) ^ (e₀R / 3) ≤ (P.v : ℝ) := by
    have hnat : q₀ ^ P.v.factorization q₀ ≤ P.v :=
      Nat.le_of_dvd P.hv_pos (Nat.ordProj_dvd P.v q₀)
    have hcast : (q₀ : ℝ) ^ (P.v.factorization q₀ : ℝ) ≤ (P.v : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    have hexp : e₀R / 3 ≤ (P.v.factorization q₀ : ℝ) := by
      have : e₀R ≤ 3 * (P.v.factorization q₀ : ℝ) := by dsimp only [e₀R]; exact_mod_cast h3v
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp).trans hcast
  have hsplit : (q₀ : ℝ) ^ (e₀R / 12) * (q₀ : ℝ) ^ ((6 * e₀R + 3) * (1 / 30 : ℝ)) <
      C₁ * (q₀ : ℝ) ^ ((6 * e₀R + 3) * (1 / 30 : ℝ)) := by
    rw [← Real.rpow_add hq₀_pos]
    have hexp : e₀R / 12 + (6 * e₀R + 3) * (1 / 30 : ℝ) ≤ e₀R / 3 := by linarith
    exact ((Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp).trans hq_pow_le_v).trans_lt hv_lt
  have hq_twelfth_lt : (q₀ : ℝ) ^ (e₀R / 12) < M :=
    (lt_of_mul_lt_mul_right hsplit (Real.rpow_pos_of_pos hq₀_pos _).le).trans_le (le_max_right 1 C₁)
  have hq_2e0_lt : (q₀ : ℝ) ^ (2 * P.m.factorization q₀) < M ^ (24 : ℕ) := by
    have hpow := pow_lt_pow_left₀ hq_twelfth_lt (Real.rpow_nonneg hq₀_pos.le _) (by decide : 24 ≠ 0)
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (e₀R / 12)) 24, ← Real.rpow_mul hq₀_pos.le] at hpow
    have hexp : e₀R / 12 * ((24 : ℕ) : ℝ) = ((2 * P.m.factorization q₀ : ℕ) : ℝ) := by
      dsimp only [e₀R]; push_cast; ring
    rw [hexp, Real.rpow_natCast] at hpow
    exact hpow
  have hp_lt_2q : (P.p : ℝ) < 2 * (q₀ : ℝ) ^ (2 * P.m.factorization q₀) := by
    have hnat : P.p < 2 * q₀ ^ (2 * P.m.factorization q₀) :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_gc hq₀_p _) hp_dvd)
        (sigma_prime_pow_lt_two_mul_gc hq₀_p _)
    exact_mod_cast hnat
  exact hp_lt_2q.trans (mul_lt_mul_of_pos_left hq_2e0_lt (by norm_num))

private theorem extract_joint_radical_witness_gc (hJ : JointRadicalBoundStmt)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℕ → ℝ),
      (∀ r, Poly r ≠ 0) ∧ (∀ r, 0 < C r) ∧
      (∀ r (a b c : Fin (r + 1) → ℕ),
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
    fun r ↦ (hEx r).choose_spec.choose_spec.1,
    fun r ↦ (hEx r).choose_spec.choose_spec.2.1,
    fun r ↦ (hEx r).choose_spec.choose_spec.2.2⟩

/-- For every fixed `K₀ ≥ 1` and `δ > 0`, every `α = 1` OPN whose `q₀`-preimage set
`T(q₀) = {r ∈ P.m.primeFactors | q₀ ∣ σ(r^(2*e_r))}` has cardinality `≤ K₀` satisfies
`(nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ` off fixed `Poly r = 0` (`1 ≤ r ≤ Rmax`). -/
theorem opn_alpha_one_bounded_T_q0_P1_subpoly
    (hJ : JointRadicalBoundStmt) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          (P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))).card ≤ K₀ →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  classical
  have hK₀R : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
  obtain ⟨Rmax_m, Poly_m, A_m, hPoly_m_ne, hA_m_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ (δ / (4 * (K₀ : ℝ))) (by positivity)
  obtain ⟨Poly_h, B_h, hPoly_h_ne, hB_h_pos, hvh_bnd⟩ :=
    opn_alpha_one_vq0_h_ge_e0_bounded_gc hJ
  obtain ⟨Poly_S, C_S, hPoly_S_ne, hC_S_pos, hJ_S⟩ :=
    extract_joint_radical_witness_gc hJ (η := δ / 12) (by positivity)
  set Rmax : ℕ := max (K₀ + 1) Rmax_m
  let Pm1 : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ if r ≤ Rmax_m then Poly_m r else 1
  let Ph1 : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦
    match r with
    | 1 => Poly_h
    | _ => 1
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ Pm1 r * Poly_S r * Ph1 r
  have hPoly_ne : ∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0 := by
    intro r hr1 _
    have h1 : Pm1 r ≠ 0 := by
      dsimp only [Pm1]
      split_ifs with hle
      · exact hPoly_m_ne r hr1 hle
      · exact one_ne_zero
    have h2 : Poly_S r ≠ 0 := hPoly_S_ne r
    have h3 : Ph1 r ≠ 0 := by
      cases r with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact hPoly_h_ne
        | succ _ => exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  set Cmax : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (K₀ + 1), C_S r
  have hC_le_Cmax : ∀ r, 1 ≤ r → r ≤ K₀ + 1 → C_S r ≤ Cmax := fun r hr1 hr2 ↦ by
    have hle : C_S r ≤ ∑ j ∈ Finset.Icc 1 (K₀ + 1), C_S j :=
      Finset.single_le_sum (fun j _ ↦ (hC_S_pos j).le) (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)
    linarith
  have hCmax_pos : 0 < Cmax := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (K₀ + 1), C_S j :=
      Finset.sum_nonneg fun j _ ↦ (hC_S_pos j).le
    linarith
  set Am1 : ℝ := max 1 A_m
  set A : ℝ := max (max Am1 B_h) (2 * (Cmax * Am1 ^ K₀) ^ 2)
  have hA_pos : 0 < A := by
    have : 0 < Am1 := lt_of_lt_of_le zero_lt_one (le_max_left 1 A_m)
    exact lt_of_lt_of_le this ((le_max_left Am1 B_h).trans (le_max_left _ _))
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P hα1 q₀ hq₀_mem hp_dvd hT_card ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hδm_le : δ / (4 * (K₀ : ℝ)) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- Extract `hm_le` from `hvm` (ruling out `Poly_m r = 0`).
  have hm_le : ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A_m * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ))) := by
    rcases hvm n hodd hperf P with ⟨_, hm⟩ | ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · exact hm
    · exfalso
      apply hno_poly_all
      refine ⟨r, hr1, hr2.trans (le_max_right _ _), q, hq_inj, hq_mem, hq_ex, ?_⟩
      dsimp only [Poly]
      rw [map_mul, map_mul]
      have hPm : MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Pm1 r) = 0 := by
        dsimp only [Pm1]; simp only [hr2, ↓reduceIte]; exact hzero
      rw [hPm, zero_mul, zero_mul]
  rcases nthLargestPrimeFactor_one_eq_p_or_mem_m_gc P with hP1_p | hP1_m
  · rw [hP1_p]
    by_cases hvh : P.m.factorization q₀ ≤ (P.s * P.v ^ 2).factorization q₀
    · rcases hvh_bnd n hodd hperf P hα1 q₀ hq₀_mem hp_dvd hvh with hp_lt_B | hzero_h
      · calc
          (P.p : ℝ) ≤ B_h := hp_lt_B.le
          _ = B_h * 1 := (mul_one _).symm
          _ ≤ A * (n : ℝ) ^ δ :=
              mul_le_mul ((le_max_right Am1 B_h).trans (le_max_left _ _))
                (Real.one_le_rpow hn_ge1 hδ.le) zero_le_one hA_pos.le
      · exfalso
        apply hno_poly_all
        refine ⟨1, le_rfl, le_trans (by omega : 1 ≤ K₀ + 1) (le_max_left _ _),
          fun _ ↦ q₀, fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ hq₀_mem, ⟨0, hp_dvd⟩, ?_⟩
        dsimp only [Poly]
        have hPh1 : Ph1 1 = Poly_h := rfl
        rw [hPh1, map_mul, map_mul, hα1]
        have hzero' : MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (1 + 1)))
              (fun _ : Fin 1 ↦ (1 : ℚ) / ((q₀ : ℚ) ^ (2 * P.m.factorization q₀ + 1))))
            Poly_h = 0 := hzero_h
        rw [hzero', mul_zero]
    · -- Case 2: `(P.s * P.v ^ 2).factorization q₀ < e₀`, so `layeredInMult P S q₀ ≥ e₀ + 1`.
      set T : Finset ℕ :=
        P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
      set S : Finset ℕ := insert q₀ T
      have hS_sub : S ⊆ P.m.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hq₀_mem
        · exact (Finset.mem_filter.mp hxT).1
      have hq₀_S : q₀ ∈ S := Finset.mem_insert_self q₀ T
      have hS_card_ge1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨q₀, hq₀_S⟩
      have hS_card_le : S.card ≤ K₀ + 1 :=
        (Finset.card_insert_le q₀ T).trans (Nat.add_le_add_right hT_card 1)
      have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
      have hmult_eq : layeredInMult P S q₀ = (σ 1 (P.m ^ 2)).factorization q₀ := by
        unfold layeredInMult
        rw [sigma_m_sq_eq_prod_gc P,
          Nat.factorization_prod_apply fun y hy ↦
            (sigma_prime_pow_pos_gc (Nat.prime_of_mem_primeFactors hy) _).ne']
        refine Finset.sum_subset hS_sub fun y hy_m hy_notS ↦ ?_
        by_contra hne
        have hy_dvd : q₀ ∣ σ 1 (y ^ (2 * P.m.factorization y)) :=
          (hq₀_p.dvd_iff_one_le_factorization
            (sigma_prime_pow_pos_gc (Nat.prime_of_mem_primeFactors hy_m) _).ne').mpr (by omega)
        exact hy_notS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy_m, hy_dvd⟩))
      have hidx_fact : (σ 1 (P.m ^ 2)).factorization q₀ = P.index.factorization q₀ := by
        have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
          have h := P.hsigma_m
          change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
          rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
        have hqp_ne : q₀ ≠ P.p := fun heq ↦
          (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀_mem)
        rw [hσm, Nat.factorization_mul P.hp_prime.ne_zero (index_pos_gc P).ne', add_apply,
          P.hp_prime.factorization, Finsupp.single_eq_of_ne hqp_ne, zero_add]
      have h2e0_eq : 2 * P.m.factorization q₀ =
          (P.s * P.v ^ 2).factorization q₀ + P.index.factorization q₀ := by
        have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
          dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
        have h := congrArg (fun x ↦ x.factorization q₀) hm2_eq
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_mul (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
            (index_pos_gc P).ne', add_apply] at h
        exact h
      have hmult_ge : P.m.factorization q₀ + 1 ≤ layeredInMult P S q₀ := by omega
      have hno_S : ∀ (q : Fin S.card → ℕ), Function.Injective q → (∀ i, q i ∈ S) →
          (∃ i₀ : Fin S.card, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
              (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
            (Poly_S S.card) ≠ 0 := by
        intro q hq_inj hq_S hq_ex hzero
        apply hno_poly_all
        refine ⟨S.card, hS_card_ge1, hS_card_le.trans (le_max_left _ _),
          q, hq_inj, fun i ↦ hS_sub (hq_S i), hq_ex, ?_⟩
        dsimp only [Poly]
        rw [map_mul, map_mul, hzero, mul_zero, zero_mul]
      have hv_raw := master_all_alpha_v_real_ineq_gc (η := δ / 12) (C := C_S S.card) P hp_dvd S
        hS_sub hq₀_S rfl (Poly_S S.card) (hC_S_pos S.card) (hJ_S S.card) hno_S
      -- Lower bound LHS by `(q₀ : ℝ) ^ e₀`:
      have hlhs_ge : (q₀ : ℝ) ^ P.m.factorization q₀ ≤
          (P.v : ℝ) *
            (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
              (x : ℝ) ^ (layeredInMult P S x - 1)) := by
        have hq₀_pos_mem : q₀ ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x) :=
          Finset.mem_filter.mpr ⟨hq₀_S, by omega⟩
        have hnat : q₀ ^ P.m.factorization q₀ ≤
            P.v * ∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
              x ^ (layeredInMult P S x - 1) := by
          have hsingle : q₀ ^ (layeredInMult P S q₀ - 1) ≤
              ∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
                x ^ (layeredInMult P S x - 1) := by
            have hsub : ({q₀} : Finset ℕ) ⊆ S.filter (fun x ↦ 1 ≤ layeredInMult P S x) :=
              Finset.singleton_subset_iff.mpr hq₀_pos_mem
            calc
              q₀ ^ (layeredInMult P S q₀ - 1)
                  = ∏ x ∈ ({q₀} : Finset ℕ), x ^ (layeredInMult P S x - 1) :=
                    (Finset.prod_singleton _ _).symm
              _ ≤ ∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
                    x ^ (layeredInMult P S x - 1) :=
                    Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦
                      one_le_pow₀ (Nat.prime_of_mem_primeFactors
                        (hS_sub (Finset.mem_filter.mp hx).1)).one_le
          calc
            q₀ ^ P.m.factorization q₀ ≤ q₀ ^ (layeredInMult P S q₀ - 1) :=
              Nat.pow_le_pow_right hq₀_p.pos (by omega)
            _ ≤ 1 * ∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
                  x ^ (layeredInMult P S x - 1) := by rw [one_mul]; exact hsingle
            _ ≤ P.v * ∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x),
                  x ^ (layeredInMult P S x - 1) :=
              Nat.mul_le_mul_right _ P.hv_pos
        simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_prod] using
          (Nat.cast_le (α := ℝ)).mpr hnat
      -- Upper bound `PiS ^ (δ / 12) ≤ n ^ (δ / 6)`:
      have hPi_rpow :
          (((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ (δ / 12) ≤
            (n : ℝ) ^ (δ / 6) := by
        let eqv : Fin S.card ≃ S := S.equivFin.symm
        let q : Fin S.card → ℕ := fun i ↦ (eqv i : ℕ)
        have hq_inj : Function.Injective q := Subtype.val_injective.comp eqv.injective
        have hq_img : Finset.image q Finset.univ = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
          constructor
          · rintro ⟨i, rfl⟩; exact (eqv i).2
          · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩
        have hPi_le_n2 :=
          (master_all_alpha_joint_radical_lt_gc P hp_dvd S hS_sub hq₀_S q hq_inj hq_img).2.2.2
        have hcast :
            ((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ) ≤
              (n : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; exact_mod_cast hPi_le_n2
        calc
          (((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ (δ / 12)
              ≤ ((n : ℝ) ^ (2 : ℝ)) ^ (δ / 12) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
          _ = (n : ℝ) ^ (2 * (δ / 12)) := (Real.rpow_mul hn_pos.le 2 (δ / 12)).symm
          _ = (n : ℝ) ^ (δ / 6) := by ring_nf
      -- Upper bound `∏_{S_zero_nh} x ≤ Am1 ^ K₀ * n ^ (δ / 4)`:
      set S_znh := S.filter (fun x ↦ ¬ (x ∣ P.s * P.v ^ 2) ∧ layeredInMult P S x = 0)
      have hSznh_sub_T : S_znh ⊆ T := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hx0 := (Finset.mem_filter.mp hx).2.2
        rcases Finset.mem_insert.mp hxS with rfl | hxT
        · omega
        · exact hxT
      have hSznh_card : S_znh.card ≤ K₀ := (Finset.card_le_card hSznh_sub_T).trans hT_card
      have hSznh_prod : (∏ x ∈ S_znh, (x : ℝ)) ≤ Am1 ^ K₀ * (n : ℝ) ^ (δ / 4) := by
        have hM_ge1 : 1 ≤ Am1 * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ))) :=
          one_le_mul_of_one_le_of_one_le (le_max_left 1 A_m)
            (Real.one_le_rpow hn_ge1 (by positivity))
        calc
          (∏ x ∈ S_znh, (x : ℝ))
              ≤ ∏ _x ∈ S_znh, (Am1 * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ)))) := by
                refine prod_le_prod_real_gc _ _ _ (fun _ _ ↦ Nat.cast_nonneg _) fun x hx ↦ ?_
                have hx_m : x ∈ P.m.primeFactors := hS_sub (Finset.mem_filter.mp hx).1
                exact (hm_le x hx_m).trans
                  (mul_le_mul_of_nonneg_right (le_max_right 1 A_m) (Real.rpow_nonneg hn_pos.le _))
          _ = (Am1 * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ)))) ^ S_znh.card := Finset.prod_const _
          _ ≤ (Am1 * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ)))) ^ K₀ := pow_le_pow_right₀ hM_ge1 hSznh_card
          _ = Am1 ^ K₀ * ((n : ℝ) ^ (δ / (4 * (K₀ : ℝ)))) ^ K₀ := mul_pow _ _ _
          _ = Am1 ^ K₀ * (n : ℝ) ^ (δ / 4) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _) K₀, ← Real.rpow_mul hn_pos.le]
              congr 2; field_simp
      have hq₀_e0_le : (q₀ : ℝ) ^ P.m.factorization q₀ ≤
          (Cmax * Am1 ^ K₀) * (n : ℝ) ^ (5 * δ / 12) := by
        have h1 : (q₀ : ℝ) ^ P.m.factorization q₀ ≤
            C_S S.card *
              (((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ (δ / 12) *
              (∏ x ∈ S_znh, (x : ℝ)) := hlhs_ge.trans hv_raw.le
        have h2 : C_S S.card *
            (((P.p ^ (P.α + 1) * ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1) : ℕ) : ℝ)) ^ (δ / 12) ≤
            Cmax * (n : ℝ) ^ (δ / 6) :=
          mul_le_mul (hC_le_Cmax S.card hS_card_ge1 hS_card_le) hPi_rpow
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) hCmax_pos.le
        calc
          (q₀ : ℝ) ^ P.m.factorization q₀
              ≤ (Cmax * (n : ℝ) ^ (δ / 6)) * (Am1 ^ K₀ * (n : ℝ) ^ (δ / 4)) :=
                h1.trans (mul_le_mul h2 hSznh_prod
                  (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
          _ = (Cmax * Am1 ^ K₀) * ((n : ℝ) ^ (δ / 6) * (n : ℝ) ^ (δ / 4)) := by ring
          _ = (Cmax * Am1 ^ K₀) * (n : ℝ) ^ (5 * δ / 12) := by
              rw [← Real.rpow_add hn_pos]; ring_nf
      have hq₀_2e0_le : (q₀ : ℝ) ^ (2 * P.m.factorization q₀) ≤
          (Cmax * Am1 ^ K₀) ^ 2 * (n : ℝ) ^ δ := by
        have hsq := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) hq₀_e0_le 2
        rw [← pow_mul, mul_comm (P.m.factorization q₀) 2, mul_pow,
          ← Real.rpow_natCast ((n : ℝ) ^ (5 * δ / 12)) 2, ← Real.rpow_mul hn_pos.le] at hsq
        have hexp : 5 * δ / 12 * ((2 : ℕ) : ℝ) ≤ δ := by push_cast; linarith
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) (by positivity))
      have hp_lt_2q : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * P.m.factorization q₀) := by
        have hnat : P.p < 2 * q₀ ^ (2 * P.m.factorization q₀) :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_gc hq₀_p _) hp_dvd)
            (sigma_prime_pow_lt_two_mul_gc hq₀_p _)
        exact_mod_cast hnat.le
      calc
        (P.p : ℝ) ≤ 2 * ((Cmax * Am1 ^ K₀) ^ 2 * (n : ℝ) ^ δ) :=
            hp_lt_2q.trans (mul_le_mul_of_nonneg_left hq₀_2e0_le (by norm_num))
        _ = (2 * (Cmax * Am1 ^ K₀) ^ 2) * (n : ℝ) ^ δ := by ring
        _ ≤ A * (n : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
  · calc
      (nthLargestPrimeFactor n 1 : ℝ) ≤ A_m * (n : ℝ) ^ (δ / (4 * (K₀ : ℝ))) := hm_le _ hP1_m
      _ ≤ A * (n : ℝ) ^ δ :=
          mul_le_mul
            (((le_max_right 1 A_m).trans (le_max_left Am1 B_h)).trans (le_max_left _ _))
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 hδm_le)
            (Real.rpow_nonneg hn_pos.le _) hA_pos.le

/-! ### Block 3 — Pure-`m` `JRB` Inequality `(\diamondsuit)` & `N`-Free Cofactor Bound -/

/-- **Pure-`m` `JRB` Boxed Inequality (`F1A-8`)**:
for any nonempty subset `S ⊆ P.m.primeFactors` enumerated injectively by `q : Fin r → ℕ`,
the `r` pure-`m` triples `(1, (q_i - 1) * σ(q_i^(2 e_i)), q_i^(2 e_i + 1))` satisfy
`rad(∏ a_i b_i c_i) * (∏_{M_x ≥ 1} x^{M_x - 1}) < Π_m(S) * (∏_{M_x = 0} x)`. -/
theorem pure_m_joint_radical_lt {n r : ℕ} (P : OddPerfectParams n)
    (S : Finset ℕ) (hS_sub : S ⊆ P.m.primeFactors) (hS_ne : S.Nonempty)
    (q : Fin r → ℕ) (hq_inj : Function.Injective q) (hq_img : Finset.image q Finset.univ = S) :
    let a : Fin r → ℕ := fun _ ↦ 1
    let b : Fin r → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i)))
    let c : Fin r → ℕ := fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1)
    let PiM : ℕ := ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
    (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) ∧
    ∏ i : Fin r, c i = PiM ∧
    radical (∏ i : Fin r, a i * b i * c i) *
        (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x), x ^ (layeredInMult P S x - 1)) <
      PiM * (∏ x ∈ S.filter (fun x ↦ layeredInMult P S x = 0), x) := by
  classical
  intro a b c PiM
  have hS_prime : ∀ y ∈ S, y.Prime := fun y hy ↦ Nat.prime_of_mem_primeFactors (hS_sub hy)
  have hq_mem_S : ∀ i : Fin r, q i ∈ S := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i : Fin r, (q i).Prime := fun i ↦ hS_prime (q i) (hq_mem_S i)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    have hq2 : 2 ≤ q i := (hq_prime i).two_le
    exact ⟨Nat.zero_lt_one,
      Nat.mul_pos (by omega) (sigma_prime_pow_pos_gc (hq_prime i) _),
      one_add_pred_mul_sigma_one_prime_pow (hq_prime i) _, Nat.coprime_one_left _⟩
  have hprod_c : ∏ i : Fin r, c i = PiM := by
    dsimp only [c, PiM]
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  set SigS : ℕ := ∏ y ∈ S, σ 1 (y ^ (2 * P.m.factorization y))
  have hSigS_pos : 0 < SigS :=
    Finset.prod_pos fun y hy ↦ sigma_prime_pow_pos_gc (hS_prime y hy) _
  set D_prod : ℕ := ∏ x ∈ S, x ^ layeredInMult P S x
  have hD_pos : 0 < D_prod :=
    Finset.prod_pos fun x hx ↦ pow_pos (hS_prime x hx).pos _
  have hD_dvd_SigS : D_prod ∣ SigS := by
    rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hSigS_pos.ne']
    intro t
    rw [factorization_prod_prime_pow_gc S hS_prime (layeredInMult P S) t]
    have hSig_fact : SigS.factorization t = layeredInMult P S t := by
      dsimp only [SigS, layeredInMult]
      rw [Nat.factorization_prod_apply]
      intro y hy; exact (sigma_prime_pow_pos_gc (hS_prime y hy) _).ne'
    rw [hSig_fact]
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
  set U : ℕ := J_S * (∏ y ∈ S, y) * (∏ y ∈ S, (y - 1))
  have hU_pos : 0 < U := by
    refine Nat.mul_pos (Nat.mul_pos hJ_pos ?_) ?_
    · exact Finset.prod_pos fun y hy ↦ (hS_prime y hy).pos
    · exact Finset.prod_pos fun y hy ↦ by have := (hS_prime y hy).two_le; omega
  have hrad_le_U : radical (∏ i : Fin r, a i * b i * c i) ≤ U := by
    refine radical_le_of_prime_dvd_gc hU_pos fun t ht htdvd ↦ ?_
    obtain ⟨i, -, hti⟩ := (prime_dvd_prod_iff_exists_gc Finset.univ _ ht).mp htdvd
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
        by_cases htS : t ∈ S
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id htS) _) _
        · have hcop_D : Nat.Coprime t D_prod :=
            prime_coprime_prod_of_not_mem_gc ht hS_prime htS (layeredInMult P S)
          have ht_J : t ∣ J_S := hcop_D.dvd_of_dvd_mul_right (hJD_eq.symm ▸ ht_SigS)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht_J _) _
    · have ht_qi : t ∣ q i := ht.dvd_of_dvd_pow ht_ci
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_trans ht_qi (Finset.dvd_prod_of_mem id (hq_mem_S i))) _) _
  set S_pos : Finset ℕ := S.filter (fun x ↦ 1 ≤ layeredInMult P S x)
  set S_zero : Finset ℕ := S.filter (fun x ↦ layeredInMult P S x = 0)
  have hS_split : (∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) =
      D_prod * (∏ x ∈ S_zero, x) := by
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
    have hprod_pow : D_prod = ∏ x ∈ S_pos, x ^ layeredInMult P S x := by
      dsimp only [D_prod]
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
  have hstrict_prod : (∏ y ∈ S, (y - 1)) * SigS < PiM := by
    dsimp only [SigS, PiM]
    rw [← Finset.prod_mul_distrib]
    refine prod_lt_prod_nat_of_nonempty_gc S _ _ hS_ne fun y hy ↦ ?_
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (hS_prime y hy) (2 * P.m.factorization y)
    omega
  have hS_zero_pos : 0 < ∏ x ∈ S_zero, x :=
    Finset.prod_pos fun x hx ↦ (hS_prime x (Finset.mem_filter.mp hx).1).pos
  have hboxed :
      radical (∏ i : Fin r, a i * b i * c i) *
          (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) <
        PiM * (∏ x ∈ S_zero, x) := by
    calc
      radical (∏ i : Fin r, a i * b i * c i) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))
          ≤ U * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1)) :=
            Nat.mul_le_mul_right _ hrad_le_U
      _ = J_S * ((∏ y ∈ S, y) * (∏ x ∈ S_pos, x ^ (layeredInMult P S x - 1))) *
            (∏ y ∈ S, (y - 1)) := by dsimp only [U]; ring
      _ = ((∏ y ∈ S, (y - 1)) * (J_S * D_prod)) * (∏ x ∈ S_zero, x) := by rw [hS_split]; ring
      _ = ((∏ y ∈ S, (y - 1)) * SigS) * (∏ x ∈ S_zero, x) := by rw [hJD_eq]
      _ < PiM * (∏ x ∈ S_zero, x) := Nat.mul_lt_mul_of_pos_right hstrict_prod hS_zero_pos
  exact ⟨htriplets, hprod_c, hboxed⟩

/-- Multivariate nonvanishing on a finite grid `A ^ L`: if `P : MvPolynomial (Fin L) ℚ ≠ 0` and
`P.totalDegree < A.card`, then there exists `x : Fin L → ℚ` taking values in `A` with
`MvPolynomial.aeval x P ≠ 0`. -/
private theorem mvPolynomial_exists_ne_zero_on_finset_gc :
    ∀ {L : ℕ} (P : MvPolynomial (Fin L) ℚ), P ≠ 0 → ∀ (A : Finset ℚ), P.totalDegree < A.card →
      ∃ x : Fin L → ℚ, (∀ i, x i ∈ A) ∧ MvPolynomial.aeval x P ≠ 0
  | 0, P, hP, _, _ => by
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty P] at hP ⊢
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ne_eq,
      MvPolynomial.C_eq_zero] using hP
  | L + 1, P, hP, A, hA => by
    set Q : Polynomial (MvPolynomial (Fin L) ℚ) := MvPolynomial.finSuccEquiv ℚ L P
    have hQ_ne : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hdeg_le : Q.leadingCoeff.totalDegree + Q.natDegree ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc_ne
    obtain ⟨s, hsA, hs_ne⟩ :=
      mvPolynomial_exists_ne_zero_on_finset_gc Q.leadingCoeff hlc_ne A (by omega)
    have hs_eval_ne : MvPolynomial.eval s Q.leadingCoeff ≠ 0 := hs_ne
    set q : Polynomial ℚ := Polynomial.map (MvPolynomial.eval s) Q
    have hq_deg : q.natDegree = Q.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hs_eval_ne
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (fun p ↦ p.coeff Q.natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at this
      exact hs_eval_ne this
    have hroots_lt : q.roots.toFinset.card < A.card := by
      have h1 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
      have h2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      omega
    obtain ⟨y, hyA, hy_not_root⟩ : ∃ y ∈ A, y ∉ q.roots.toFinset := by
      by_contra hall
      push Not at hall
      have hsub : A ⊆ q.roots.toFinset := fun y hy ↦ hall y hy
      have := Finset.card_le_card hsub
      omega
    refine ⟨Fin.cons y s, fun i ↦ Fin.cases hyA hsA i, ?_⟩
    have hy_eval_ne : Polynomial.eval y q ≠ 0 := by
      intro h0
      exact hy_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))
    have heval : MvPolynomial.aeval (Fin.cons y s) P = Polynomial.eval y q := by
      rw [← MvPolynomial.eval_eq_eval_mv_eval' s y P]
      rfl
    rw [heval]
    exact hy_eval_ne

/-- **`N`-Free Cofactor Lower Bound on `T(q₀)` (`F1A-8`, Oracle-1 Fixed, ZERO `Poly = 0` Exception)**:
under `JointRadicalBoundStmt`, there exist absolute constants `c > 0` and `D : ℕ` such that for
every canonical OPN `P` and every prime `q₀`, at most `D` primes `r ∈ T(q₀)` can violate
`u_r ≥ c * q₀ ^ ((4 / 11) * b_r)`. -/
theorem opn_T_q0_cofactor_n_free_lower (hJ : JointRadicalBoundStmt) :
    ∃ (c : ℝ) (D : ℕ), 0 < c ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        q₀.Prime →
        let T := P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
        let b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
        let u_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * P.m.factorization r)) / q₀ ^ b_fn r
        (T.filter (fun r ↦ (u_fn r : ℝ) < c * (q₀ : ℝ) ^ ((4 / 11 : ℝ) * (b_fn r : ℝ)))).card ≤ D := by
  classical
  obtain ⟨P₄, C₄, hP₄_ne, hC₄_pos, hJ₄⟩ := hJ 4 (1 / 30 : ℝ) (by norm_num)
  set M₄ : ℝ := max 1 (4 * C₄)
  have hM₄_pos : 0 < M₄ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set c : ℝ := M₄ ^ (-(5 / 11 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM₄_pos _
  refine ⟨c, P₄.totalDegree, hc_pos, fun n P q₀ hq₀ ↦ ?_⟩
  intro T b_fn u_fn
  set Bad : Finset ℕ :=
    T.filter (fun r ↦ (u_fn r : ℝ) < c * (q₀ : ℝ) ^ ((4 / 11 : ℝ) * (b_fn r : ℝ)))
  by_contra hgt
  have hcard_gt : P₄.totalDegree < Bad.card := by omega
  let φ : ℕ → ℚ := fun r ↦ (1 : ℚ) / (r : ℚ) ^ (2 * P.m.factorization r + 1)
  have hφ_inj : Set.InjOn φ Bad := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁_p : r₁.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_p : r₂.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1
    have hden_eq : (r₁ : ℚ) ^ (2 * P.m.factorization r₁ + 1) =
        (r₂ : ℚ) ^ (2 * P.m.factorization r₂ + 1) := by
      have h1 : (r₁ : ℚ) ^ (2 * P.m.factorization r₁ + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hr₁_p.ne_zero)
      have h2 : (r₂ : ℚ) ^ (2 * P.m.factorization r₂ + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hr₂_p.ne_zero)
      dsimp only [φ] at heq
      field_simp at heq
      exact heq.symm
    have hnat_eq : r₁ ^ (2 * P.m.factorization r₁ + 1) = r₂ ^ (2 * P.m.factorization r₂ + 1) := by
      exact_mod_cast hden_eq
    have hdvd : r₁ ∣ r₂ ^ (2 * P.m.factorization r₂ + 1) :=
      hnat_eq ▸ dvd_pow_self r₁ (Nat.succ_ne_zero _)
    exact (Nat.prime_dvd_prime_iff_eq hr₁_p hr₂_p).mp (hr₁_p.dvd_of_dvd_pow hdvd)
  set A : Finset ℚ := Bad.image φ
  have hA_card : P₄.totalDegree < A.card := by
    rw [Finset.card_image_of_injOn hφ_inj]
    exact hcard_gt
  obtain ⟨x, hxA, hx_ne⟩ := mvPolynomial_exists_ne_zero_on_finset_gc P₄ hP₄_ne A hA_card
  have hex_r : ∀ i : Fin 4, ∃ r ∈ Bad, φ r = x i := fun i ↦ Finset.mem_image.mp (hxA i)
  let r : Fin 4 → ℕ := fun i ↦ (hex_r i).choose
  have hr_Bad : ∀ i : Fin 4, r i ∈ Bad := fun i ↦ (hex_r i).choose_spec.1
  have hr_φ : ∀ i : Fin 4, φ (r i) = x i := fun i ↦ (hex_r i).choose_spec.2
  have hr_m : ∀ i : Fin 4, r i ∈ P.m.primeFactors := fun i ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hr_Bad i)).1).1
  have hr_p : ∀ i : Fin 4, (r i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hr_m i)
  have hr_e1 : ∀ i : Fin 4, 1 ≤ P.m.factorization (r i) := fun i ↦
    ((hr_p i).dvd_iff_one_le_factorization (m_pos_gc P).ne').mp (Nat.dvd_of_mem_primeFactors (hr_m i))
  have hr_b1 : ∀ i : Fin 4, 1 ≤ b_fn (r i) := fun i ↦ by
    have hdvd : q₀ ∣ σ 1 ((r i) ^ (2 * P.m.factorization (r i))) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hr_Bad i)).1).2
    exact (hq₀.dvd_iff_one_le_factorization (sigma_prime_pow_pos_gc (hr_p i) _).ne').mp hdvd
  have hr_sig_eq : ∀ i : Fin 4,
      u_fn (r i) * q₀ ^ b_fn (r i) = σ 1 ((r i) ^ (2 * P.m.factorization (r i))) := fun i ↦
    Nat.div_mul_cancel (Nat.ordProj_dvd _ q₀)
  have hr_u_pos : ∀ i : Fin 4, 0 < u_fn (r i) := fun i ↦ by
    have hpos := sigma_prime_pow_pos_gc (hr_p i) (2 * P.m.factorization (r i))
    have heq := hr_sig_eq i
    by_contra h0
    have hu0 : u_fn (r i) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hu0, zero_mul] at heq
    omega
  have hr_bad_lt : ∀ i : Fin 4,
      (u_fn (r i) : ℝ) < c * (q₀ : ℝ) ^ ((4 / 11 : ℝ) * (b_fn (r i) : ℝ)) := fun i ↦
    (Finset.mem_filter.mp (hr_Bad i)).2
  let a : Fin 4 → ℕ := fun _ ↦ 1
  let b : Fin 4 → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * P.m.factorization (r i)))
  let c_arr : Fin 4 → ℕ := fun i ↦ (r i) ^ (2 * P.m.factorization (r i) + 1)
  have ha_pos : ∀ i, 0 < a i := fun _ ↦ Nat.zero_lt_one
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    have := (hr_p i).two_le
    exact Nat.mul_pos (by omega) (sigma_prime_pow_pos_gc (hr_p i) _)
  have habc_eq : ∀ i, a i + b i = c_arr i := fun i ↦
    one_add_pred_mul_sigma_one_prime_pow (hr_p i) _
  have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun _ ↦ Nat.coprime_one_left _
  have hratio_eq : (fun i : Fin 4 ↦ (a i : ℚ) / (c_arr i : ℚ)) = x := by
    funext i
    rw [← hr_φ i]
    simp only [a, c_arr, φ, Nat.cast_one, Nat.cast_pow]
  have hjrb := hJ₄ a b c_arr ha_pos hb_pos habc_eq hcop (by rw [hratio_eq]; exact hx_ne)
  -- Radical upper bound `rad(∏ a_i b_i c_i) ≤ q₀ * ∏ ((r i) ^ 2 * u_fn (r i))`:
  have hrad_le : radical (∏ i : Fin 4, a i * b i * c_arr i) ≤
      q₀ * ∏ i : Fin 4, ((r i) ^ 2 * u_fn (r i)) := by
    set M : ℕ := q₀ * ∏ i : Fin 4, ((r i - 1) * r i * u_fn (r i))
    have hM_pos : 0 < M := by
      refine Nat.mul_pos hq₀.pos (Finset.prod_pos fun i _ ↦ ?_)
      have := (hr_p i).two_le
      exact Nat.mul_pos (Nat.mul_pos (by omega) (hr_p i).pos) (hr_u_pos i)
    have hrad_M : radical (∏ i : Fin 4, a i * b i * c_arr i) ≤ M := by
      refine radical_le_of_prime_dvd_gc hM_pos fun t ht htdvd ↦ ?_
      obtain ⟨i, -, hti⟩ := (prime_dvd_prod_iff_exists_gc Finset.univ _ ht).mp htdvd
      change t ∣ 1 * ((r i - 1) * σ 1 ((r i) ^ (2 * P.m.factorization (r i)))) *
        (r i) ^ (2 * P.m.factorization (r i) + 1) at hti
      rw [one_mul, ← hr_sig_eq i] at hti
      rcases ht.dvd_mul.mp hti with ht_bi | ht_ci
      · rcases ht.dvd_mul.mp ht_bi with ht_pred | ht_uq
        · exact dvd_mul_of_dvd_right
            (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht_pred _) _)
              (Finset.dvd_prod_of_mem (fun j ↦ (r j - 1) * r j * u_fn (r j)) (Finset.mem_univ i))) _
        · rcases ht.dvd_mul.mp ht_uq with ht_u | ht_qb
          · exact dvd_mul_of_dvd_right
              (dvd_trans (dvd_mul_of_dvd_right ht_u _)
                (Finset.dvd_prod_of_mem (fun j ↦ (r j - 1) * r j * u_fn (r j)) (Finset.mem_univ i))) _
          · exact dvd_mul_of_dvd_left (ht.dvd_of_dvd_pow ht_qb) _
      · exact dvd_mul_of_dvd_right
          (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ht.dvd_of_dvd_pow ht_ci) _) _)
            (Finset.dvd_prod_of_mem (fun j ↦ (r j - 1) * r j * u_fn (r j)) (Finset.mem_univ i))) _
    have hM_le : M ≤ q₀ * ∏ i : Fin 4, ((r i) ^ 2 * u_fn (r i)) := by
      refine Nat.mul_le_mul_left q₀ (Finset.prod_le_prod fun i _ ↦ ?_)
      have h1 : (r i - 1) * r i ≤ (r i) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact Nat.mul_le_mul_right _ h1
    exact hrad_M.trans hM_le
  -- Real algebra contradiction:
  have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by
    have : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀.two_le
    linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := zero_lt_one.trans hq₀_gt1
  -- Per-coordinate lower bound:
  -- `(1 / 2) ^ (9 / 20) * (u_i : ℝ) ^ (9 / 20) * q₀ ^ ((9 / 20) * b_i) * r_i ^ 2 < (c_arr i : ℝ) ^ (29 / 30)`
  have hcoord_lt : ∀ i : Fin 4,
      ((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ) *
        (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) * (r i : ℝ) ^ 2 <
        (c_arr i : ℝ) ^ (1 - 1 / 30 : ℝ) := by
    intro i
    have hri_gt1 : (1 : ℝ) < (r i : ℝ) := by
      have : (2 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (hr_p i).two_le
      linarith
    have hri_pos : (0 : ℝ) < (r i : ℝ) := zero_lt_one.trans hri_gt1
    have hei_ge1 : (1 : ℝ) ≤ (P.m.factorization (r i) : ℝ) := by exact_mod_cast hr_e1 i
    have huq_lt : (1 / 2 : ℝ) * (u_fn (r i) : ℝ) * (q₀ : ℝ) ^ (b_fn (r i) : ℝ) <
        (r i : ℝ) ^ (2 * (P.m.factorization (r i) : ℝ)) := by
      have hnat : u_fn (r i) * q₀ ^ b_fn (r i) < 2 * (r i) ^ (2 * P.m.factorization (r i)) := by
        rw [hr_sig_eq i]
        exact sigma_prime_pow_lt_two_mul_gc (hr_p i) _
      have hcast : (u_fn (r i) : ℝ) * (q₀ : ℝ) ^ (b_fn (r i) : ℝ) <
          2 * (r i : ℝ) ^ (2 * (P.m.factorization (r i) : ℝ)) := by
        have h := (Nat.cast_lt (α := ℝ)).mpr hnat
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
          ← Real.rpow_natCast (q₀ : ℝ), ← Real.rpow_natCast (r i : ℝ),
          Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      linarith
    have hpow_lt := Real.rpow_lt_rpow (by positivity) huq_lt (by norm_num : (0 : ℝ) < 9 / 20)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq₀_pos.le _),
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
      ← Real.rpow_mul hq₀_pos.le, ← Real.rpow_mul hri_pos.le] at hpow_lt
    have hexp_q : (b_fn (r i) : ℝ) * (9 / 20 : ℝ) = (9 / 20 : ℝ) * (b_fn (r i) : ℝ) := by ring
    rw [hexp_q] at hpow_lt
    have hmul_r2 := mul_lt_mul_of_pos_right hpow_lt (by positivity : (0 : ℝ) < (r i : ℝ) ^ 2)
    have hri_rhs :
        (r i : ℝ) ^ (2 * (P.m.factorization (r i) : ℝ) * (9 / 20 : ℝ)) * (r i : ℝ) ^ 2 ≤
          (c_arr i : ℝ) ^ (1 - 1 / 30 : ℝ) := by
      have hc_eq : (c_arr i : ℝ) ^ (1 - 1 / 30 : ℝ) =
          (r i : ℝ) ^ ((2 * (P.m.factorization (r i) : ℝ) + 1) * (1 - 1 / 30 : ℝ)) := by
        dsimp only [c_arr]
        rw [Nat.cast_pow, ← Real.rpow_natCast (r i : ℝ), ← Real.rpow_mul hri_pos.le]
        push_cast; rfl
      rw [hc_eq, ← Real.rpow_two (r i : ℝ), ← Real.rpow_add hri_pos]
      exact Real.rpow_le_rpow_of_exponent_le hri_gt1.le (by linarith)
    exact hmul_r2.trans_le hri_rhs
  -- Multiply across `i : Fin 4`:
  have hprod_lhs :
      (1 / 4 : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
        (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
        (∏ i : Fin 4, (r i : ℝ) ^ 2) <
      (∏ i : Fin 4, (c_arr i : ℝ)) ^ (1 - 1 / 30 : ℝ) := by
    have hprod4 :
        ∏ i : Fin 4,
          (((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ) *
            (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) * (r i : ℝ) ^ 2) <
        ∏ i : Fin 4, (c_arr i : ℝ) ^ (1 - 1 / 30 : ℝ) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have h0 := hcoord_lt 0
      have h1 := hcoord_lt 1
      have h2 := hcoord_lt 2
      have h3 := hcoord_lt 3
      have hp0 : 0 < ((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r 0) : ℝ) ^ (9 / 20 : ℝ) *
          (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r 0) : ℝ))) * (r 0 : ℝ) ^ 2 := by
        have := Nat.cast_pos (α := ℝ).mpr (hr_u_pos 0)
        have := Nat.cast_pos (α := ℝ).mpr (hr_p 0).pos
        positivity
      have hp1 : 0 < ((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r 1) : ℝ) ^ (9 / 20 : ℝ) *
          (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r 1) : ℝ))) * (r 1 : ℝ) ^ 2 := by
        have := Nat.cast_pos (α := ℝ).mpr (hr_u_pos 1)
        have := Nat.cast_pos (α := ℝ).mpr (hr_p 1).pos
        positivity
      have hp2 : 0 < ((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r 2) : ℝ) ^ (9 / 20 : ℝ) *
          (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r 2) : ℝ))) * (r 2 : ℝ) ^ 2 := by
        have := Nat.cast_pos (α := ℝ).mpr (hr_u_pos 2)
        have := Nat.cast_pos (α := ℝ).mpr (hr_p 2).pos
        positivity
      have hp3 : 0 < ((1 / 2 : ℝ) ^ (9 / 20 : ℝ) * (u_fn (r 3) : ℝ) ^ (9 / 20 : ℝ) *
          (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r 3) : ℝ))) * (r 3 : ℝ) ^ 2 := by
        have := Nat.cast_pos (α := ℝ).mpr (hr_u_pos 3)
        have := Nat.cast_pos (α := ℝ).mpr (hr_p 3).pos
        positivity
      exact mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' h0 h1 hp0.le hp1.le) h2
        (mul_nonneg hp0.le hp1.le) hp2.le) h3
        (mul_nonneg (mul_nonneg hp0.le hp1.le) hp2.le) hp3.le
    have hpow_prod : ∏ i : Fin 4, (c_arr i : ℝ) ^ (1 - 1 / 30 : ℝ) =
        (∏ i : Fin 4, (c_arr i : ℝ)) ^ (1 - 1 / 30 : ℝ) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hconst_le : (1 / 4 : ℝ) ≤ ∏ _i : Fin 4, (1 / 2 : ℝ) ^ (9 / 20 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (9 / 20 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h14]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow_prod] at hprod4
    have hrest_nn : 0 ≤ (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
        (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
        (∏ i : Fin 4, (r i : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hq₀_pos.le _))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      (1 / 4 : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
            (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
            (∏ i : Fin 4, (r i : ℝ) ^ 2)
          = (1 / 4 : ℝ) * ((∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
              (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
              (∏ i : Fin 4, (r i : ℝ) ^ 2)) := by ring
      _ ≤ (∏ _i : Fin 4, (1 / 2 : ℝ) ^ (9 / 20 : ℝ)) *
            ((∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
              (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
              (∏ i : Fin 4, (r i : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hconst_le hrest_nn
      _ = (∏ _i : Fin 4, (1 / 2 : ℝ) ^ (9 / 20 : ℝ)) *
            (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
            (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
            (∏ i : Fin 4, (r i : ℝ) ^ 2) := by ring
      _ < (∏ i : Fin 4, (c_arr i : ℝ)) ^ (1 - 1 / 30 : ℝ) := hprod4
  -- Combine with `hjrb` and `hrad_le`, then cancel `∏ r_i ^ 2` and `∏ u_i ^ (9 / 20)`:
  have hrad_real : (radical (∏ i : Fin 4, a i * b i * c_arr i) : ℝ) ≤
      (q₀ : ℝ) * (∏ i : Fin 4, (r i : ℝ) ^ 2) * (∏ i : Fin 4, (u_fn (r i) : ℝ)) := by
    refine ((Nat.cast_le (α := ℝ)).mpr hrad_le).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_prod]
    simp only [Nat.cast_mul, Nat.cast_pow, Finset.prod_mul_distrib]
    ring
  have hcomb :
      (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
        ((∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) * (∏ i : Fin 4, (r i : ℝ) ^ 2)) <
      (4 * C₄ * (q₀ : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ))) *
        ((∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) * (∏ i : Fin 4, (r i : ℝ) ^ 2)) := by
    have hu_split :
        ∏ i : Fin 4, (u_fn (r i) : ℝ) =
          (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ)) *
          (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hu_pos : (0 : ℝ) < (u_fn (r i) : ℝ) := Nat.cast_pos.mpr (hr_u_pos i)
      rw [← Real.rpow_add hu_pos]
      norm_num
    have hlt_main :
        (1 / 4 : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) *
          (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) *
          (∏ i : Fin 4, (r i : ℝ) ^ 2) <
        C₄ * ((q₀ : ℝ) * (∏ i : Fin 4, (r i : ℝ) ^ 2) * (∏ i : Fin 4, (u_fn (r i) : ℝ))) :=
      hprod_lhs.trans_le (hjrb.trans (mul_le_mul_of_nonneg_left hrad_real hC₄_pos.le))
    rw [hu_split] at hlt_main
    linarith
  have hpos_cancel :
      0 < (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (9 / 20 : ℝ)) * (∏ i : Fin 4, (r i : ℝ) ^ 2) :=
    mul_pos
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hr_u_pos i)) _)
      (Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hr_p i).pos) 2)
  have hkey_lt :
      (∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ))) <
        4 * C₄ * (q₀ : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ)) :=
    lt_of_mul_lt_mul_right hcomb hpos_cancel.le
  -- Plug in `u_fn (r i) < c * q₀ ^ ((4 / 11) * b_fn (r i))`:
  have hu11_le :
      (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ)) ≤
        c ^ (11 / 5 : ℝ) * (∏ i : Fin 4, (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ))) := by
    have hstep : ∀ i : Fin 4,
        (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ) ≤
          c ^ (11 / 20 : ℝ) * (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ)) := fun i ↦ by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hr_bad_lt i).le (by norm_num : (0 : ℝ) ≤ 11 / 20)
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hq₀_pos.le _), ← Real.rpow_mul hq₀_pos.le] at h1
      have hexp : (4 / 11 : ℝ) * (b_fn (r i) : ℝ) * (11 / 20 : ℝ) =
          (4 / 20 : ℝ) * (b_fn (r i) : ℝ) := by ring
      rwa [hexp] at h1
    calc
      (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ))
          ≤ ∏ i : Fin 4, (c ^ (11 / 20 : ℝ) * (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ))) :=
            prod_le_prod_real_gc _ _ _ (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (fun i _ ↦ hstep i)
      _ = (∏ _i : Fin 4, c ^ (11 / 20 : ℝ)) *
            (∏ i : Fin 4, (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ))) :=
            Finset.prod_mul_distrib
      _ = c ^ (11 / 5 : ℝ) * (∏ i : Fin 4, (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast (c ^ (11 / 20 : ℝ)) 4, ← Real.rpow_mul hc_pos.le]
            norm_num
  have h4C4_c : 4 * C₄ * c ^ (11 / 5 : ℝ) ≤ 1 := by
    have hc11 : c ^ (11 / 5 : ℝ) = M₄⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_mul hM₄_pos.le, show -(5 / 11 : ℝ) * (11 / 5 : ℝ) = -1 by ring,
        Real.rpow_neg_one]
    rw [hc11]
    have hle : 4 * C₄ ≤ M₄ := le_max_right 1 (4 * C₄)
    calc
      4 * C₄ * M₄⁻¹ ≤ M₄ * M₄⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hM₄_pos.le)
      _ = 1 := mul_inv_cancel₀ hM₄_pos.ne'
  -- Express products of `q₀ ^ (...)` as single powers `q₀ ^ (∑ ...)`:
  have hprod_q : ∀ (α : ℝ),
      (∏ i : Fin 4, (q₀ : ℝ) ^ (α * (b_fn (r i) : ℝ))) =
        (q₀ : ℝ) ^ (α * ∑ i : Fin 4, (b_fn (r i) : ℝ)) := fun α ↦ by
    rw [Fin.prod_univ_four, Fin.sum_univ_four, ← Real.rpow_add hq₀_pos,
      ← Real.rpow_add hq₀_pos, ← Real.rpow_add hq₀_pos]
    congr 1; ring
  have hsum_b_ge4 : (4 : ℝ) ≤ ∑ i : Fin 4, (b_fn (r i) : ℝ) := by
    rw [Fin.sum_univ_four]
    have h0 : (1 : ℝ) ≤ (b_fn (r 0) : ℝ) := by exact_mod_cast hr_b1 0
    have h1 : (1 : ℝ) ≤ (b_fn (r 1) : ℝ) := by exact_mod_cast hr_b1 1
    have h2 : (1 : ℝ) ≤ (b_fn (r 2) : ℝ) := by exact_mod_cast hr_b1 2
    have h3 : (1 : ℝ) ≤ (b_fn (r 3) : ℝ) := by exact_mod_cast hr_b1 3
    linarith
  have hcontra :
      (q₀ : ℝ) ^ ((9 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ)) <
        (q₀ : ℝ) ^ ((9 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ)) := by
    calc
      (q₀ : ℝ) ^ ((9 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ))
          = ∏ i : Fin 4, (q₀ : ℝ) ^ ((9 / 20 : ℝ) * (b_fn (r i) : ℝ)) := (hprod_q _).symm
      _ < 4 * C₄ * (q₀ : ℝ) * (∏ i : Fin 4, (u_fn (r i) : ℝ) ^ (11 / 20 : ℝ)) := hkey_lt
      _ ≤ 4 * C₄ * (q₀ : ℝ) *
            (c ^ (11 / 5 : ℝ) * (∏ i : Fin 4, (q₀ : ℝ) ^ ((4 / 20 : ℝ) * (b_fn (r i) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hu11_le (by positivity)
      _ = (4 * C₄ * c ^ (11 / 5 : ℝ)) *
            ((q₀ : ℝ) * (q₀ : ℝ) ^ ((4 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ))) := by
            rw [hprod_q]; ring
      _ ≤ 1 * ((q₀ : ℝ) * (q₀ : ℝ) ^ ((4 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ))) :=
            mul_le_mul_of_nonneg_right h4C4_c (by positivity)
      _ = (q₀ : ℝ) ^ (1 + (4 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ)) := by
            rw [one_mul, Real.rpow_add hq₀_pos, Real.rpow_one]
      _ ≤ (q₀ : ℝ) ^ ((9 / 20 : ℝ) * ∑ i : Fin 4, (b_fn (r i) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le (by linarith)
  exact lt_irrefl _ hcontra

/-! ### Block 4 — Unconditional Uniform Fermat-`q₀` Euler-Prime Sub-Polynomial Bound (`L-1-1`) + `JRB` Upgrade -/

private theorem sq_add_one_le_three_pow_gc (x : ℕ) : x ^ 2 + 1 ≤ 3 ^ x := by
  induction x with
  | zero => decide
  | succ k ih =>
    have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have h2 : (k + 1) ^ 2 + 1 = k ^ 2 + 2 * k + 2 := by ring
    have h3 : 2 * k ≤ 2 * k ^ 2 + 1 := by
      rcases k with _ | m
      · decide
      · nlinarith
    omega

private theorem bernoulli_pred_mul_le_pow_sub_one_gc {p : ℕ} (hp : 1 ≤ p) (b : ℕ) :
    (p - 1) * b ≤ p ^ b - 1 := by
  induction b with
  | zero => simp only [mul_zero, pow_zero, Nat.sub_self, le_refl]
  | succ b ih =>
    have hpow : 1 ≤ p ^ b := Nat.one_le_pow b p hp
    have hpow' : 1 ≤ p ^ (b + 1) := Nat.one_le_pow (b + 1) p hp
    have h1 : (p - 1) * (b + 1) = (p - 1) * b + (p - 1) := by ring
    have h2 : p ^ (b + 1) - 1 = p * (p ^ b - 1) + (p - 1) := by
      zify [hpow, hpow', hp]
      rw [pow_succ']
      ring
    rw [h1, h2]
    have h3 : (p - 1) * b ≤ p * (p ^ b - 1) :=
      le_trans ih (Nat.le_mul_of_pos_left _ hp)
    omega

private theorem half_card_pow_le_prod_gc (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r) :
    (S.card / 2) ^ (S.card / 2) ≤ ∏ r ∈ S, r := by
  classical
  set t := S.card
  set h := t / 2
  rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
  · rw [hh0, pow_zero]
    exact Finset.one_le_prod hS
  · set S_hi := S.filter (fun r ↦ h < r)
    have hsub_hi : S_hi ⊆ S := Finset.filter_subset _ _
    have hsdiff_sub : S \ S_hi ⊆ Finset.Icc 1 h := by
      intro r hr
      rw [Finset.mem_sdiff] at hr
      have hr1 : 1 ≤ r := hS r hr.1
      have hr_le : r ≤ h := by
        by_contra hgt
        exact hr.2 (Finset.mem_filter.mpr ⟨hr.1, by omega⟩)
      exact Finset.mem_Icc.mpr ⟨hr1, hr_le⟩
    have hsdiff_card : (S \ S_hi).card ≤ h := by
      calc (S \ S_hi).card ≤ (Finset.Icc 1 h).card := Finset.card_le_card hsdiff_sub
        _ = h := by rw [Nat.card_Icc]; omega
    have hcard_add : (S \ S_hi).card + S_hi.card = t := Finset.card_sdiff_add_card_eq_card hsub_hi
    have hhi_card : h ≤ S_hi.card := by omega
    calc
      h ^ h ≤ h ^ S_hi.card := Nat.pow_le_pow_right hh_pos hhi_card
      _ = ∏ _r ∈ S_hi, h := (Finset.prod_const h).symm
      _ ≤ ∏ r ∈ S_hi, r := Finset.prod_le_prod fun r hr ↦ by
            have := (Finset.mem_filter.mp hr).2; omega
      _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod_of_subset_of_one_le hsub_hi fun r hr _ ↦ hS r hr

private theorem fermat_preimage_lte_lower_gc {q₀ r a s : ℕ}
    (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀) (hferm : q₀ - 1 = 2 ^ s)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q₀) (ha : 1 ≤ a)
    (hb : 1 ≤ (σ 1 (r ^ (2 * a))).factorization q₀) :
    let b_r := (σ 1 (r ^ (2 * a))).factorization q₀
    q₀ < r ∧ q₀ ^ b_r - 1 ≤ 2 * a ∧ (q₀ - 1) * b_r ≤ 2 * a := by
  intro b_r
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hq_ndvd_r : ¬ q₀ ∣ r := fun hd ↦ hrq ((Nat.prime_dvd_prime_iff_eq hq₀ hr).mp hd).symm
  have hr_ne : (r : ZMod q₀) ≠ 0 := fun h0 ↦ hq_ndvd_r ((ZMod.natCast_eq_zero_iff r q₀).mp h0)
  set d := orderOf (r : ZMod q₀)
  have hd_dvd_2s : d ∣ 2 ^ s := hferm ▸ ZMod.orderOf_dvd_card_sub_one hr_ne
  have hσ_pos : 0 < σ 1 (r ^ (2 * a)) := sigma_prime_pow_pos_gc hr (2 * a)
  have hq_dvd_σ : q₀ ∣ σ 1 (r ^ (2 * a)) :=
    (hq₀.dvd_iff_one_le_factorization hσ_pos.ne').mpr hb
  have hgeom : (r - 1) * σ 1 (r ^ (2 * a)) = r ^ (2 * a + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr (2 * a)
    omega
  have hq_dvd_r2a1 : q₀ ∣ r ^ (2 * a + 1) - 1 := by
    rw [← hgeom]; exact dvd_mul_of_dvd_right hq_dvd_σ (r - 1)
  have hr_pow1 : (r : ZMod q₀) ^ (2 * a + 1) = 1 := by
    have hmod : r ^ (2 * a + 1) ≡ 1 [MOD q₀] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hr.pos)).mpr hq_dvd_r2a1).symm
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ q₀).mpr hmod
  have hd_dvd_2a1 : d ∣ 2 * a + 1 := orderOf_dvd_of_pow_eq_one hr_pow1
  have hd_odd : Odd d := odd_of_dvd_odd_gc ⟨a, by ring⟩ hd_dvd_2a1
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_2s
  have hd1 : d = 1 := by
    cases j with
    | zero => simpa only [pow_zero] using hj_eq
    | succ k =>
      exfalso
      have hev : Even d := by rw [hj_eq, pow_succ']; exact ⟨2 ^ k, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hd_odd) hev
  have hq_dvd_rm1 : q₀ ∣ r - 1 := by
    have h1 : (r : ZMod q₀) ^ d = 1 := pow_orderOf_eq_one (r : ZMod q₀)
    rw [hd1, pow_one] at h1
    have hmod : r ≡ 1 [MOD q₀] :=
      (ZMod.natCast_eq_natCast_iff r 1 q₀).mp (by simpa only [Nat.cast_one] using h1)
    exact (Nat.modEq_iff_dvd' hr.one_le).mp hmod.symm
  have hq_lt_r : q₀ < r := by
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hq_dvd_rm1
    omega
  have hfac := factorization_pow_sub_one_eq_ite_orderOf_dvd hq₀ hq₀3 hr.two_le hq_ndvd_r
    (by omega : 0 < 2 * a + 1)
  change (r ^ (2 * a + 1) - 1).factorization q₀ =
    if d ∣ 2 * a + 1 then (r ^ d - 1).factorization q₀ + (2 * a + 1).factorization q₀ else 0 at hfac
  simp only [hd1, one_dvd, ↓reduceIte, pow_one] at hfac
  rw [← hgeom, Nat.factorization_mul (by omega : r - 1 ≠ 0) hσ_pos.ne', add_apply] at hfac
  have hbr_eq : b_r = (2 * a + 1).factorization q₀ := by
    change (r - 1).factorization q₀ + b_r =
      (r - 1).factorization q₀ + (2 * a + 1).factorization q₀ at hfac
    omega
  have hqb_le : q₀ ^ b_r ≤ 2 * a + 1 := by
    rw [hbr_eq]
    exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (2 * a + 1) q₀)
  have hsub_le : q₀ ^ b_r - 1 ≤ 2 * a := by omega
  have hbern : (q₀ - 1) * b_r ≤ 2 * a :=
    le_trans (bernoulli_pred_mul_le_pow_sub_one_gc hq₀.one_le b_r) hsub_le
  exact ⟨hq_lt_r, hsub_le, hbern⟩

private theorem prod_pow_eq_pow_sum_gc (T : Finset ℕ) (q : ℕ) (f : ℕ → ℕ) :
    (∏ r ∈ T, q ^ f r) = q ^ (∑ r ∈ T, f r) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert r s hrs ih =>
    rw [Finset.prod_insert hrs, Finset.sum_insert hrs, pow_add, ih]

/-- **Unconditional Uniform Fermat-`q₀` Euler-Prime Sub-Polynomial Bound (`L-1-1`, Oracle-1 Fixed)**:
for EVERY `δ > 0`, there exists `C > 0` (independent of `q₀, s, e₀, ω(n)`) such that every
`α = 1` OPN whose Euler generator `q₀` is a Fermat prime (`q₀ - 1 = 2 ^ s`, covering `3, 5, 17, …`)
satisfies `(P.p : ℝ) ≤ C * (n : ℝ) ^ δ` (ZERO conjectures!). -/
theorem opn_fermat_q0_euler_prime_subpoly_unconditional (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          ∀ s : ℕ, q₀ - 1 = 2 ^ s →
          (P.p : ℝ) ≤ C * (n : ℝ) ^ δ := by
  classical
  set K : ℕ := max 2 ⌈1 / δ⌉₊
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hinvK_le : 1 / (K : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (K : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans (Nat.cast_le.mpr (le_max_right 2 _))
    rw [div_le_iff₀ hK_pos]
    rw [div_le_iff₀ hδ] at h1
    linarith
  set T₀ : ℕ := 2 * K ^ (2 * K ^ 2)
  set C : ℝ := 3 * (K : ℝ) ^ (K * T₀)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hC_ge3 : 3 ≤ C := by
    have : (1 : ℝ) ≤ (K : ℝ) ^ (K * T₀) := one_le_pow₀ hK_ge1
    dsimp only [C]; linarith
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun n hodd hperf P hα1 q₀ hq₀_mem hp_dvd s hferm ↦ ?_⟩
  obtain ⟨hq₀_p, _, hq₀3, he1, hm_eq, hm'_pos, hcop_qm', _, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_mem hp_dvd
  obtain ⟨hb1, hqb_dvd, hq2p_lt, _⟩ :=
    euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_mem hp_dvd
  set e := P.m.factorization q₀
  set f := ((P.p + 1) / 2).factorization q₀
  set b := 2 * e - f
  set m' := P.m / q₀ ^ e
  have hp_lt_3qb : P.p < 3 * q₀ ^ b := by
    have hq_le3 : q₀ ≤ 3 * (q₀ - 2) := by omega
    have hmul : q₀ * P.p < q₀ * (3 * q₀ ^ b) := by
      calc
        q₀ * P.p ≤ 3 * (q₀ - 2) * P.p := Nat.mul_le_mul_right P.p hq_le3
        _ = 3 * ((q₀ - 2) * P.p) := by ring
        _ < 3 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q₀ * (3 * q₀ ^ b) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hm'_odd : Odd m' := by
    have hm_dvd_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_gc (odd_of_dvd_odd_gc hodd hm_dvd_n) ⟨q₀ ^ e, by rw [hm_eq, mul_comm]⟩
  have hm'2_le_n : m' ^ 2 ≤ n := by
    have hm'_le_m : m' ≤ P.m := by
      rw [hm_eq]
      exact Nat.le_mul_of_pos_left m' (pow_pos hq₀_p.pos e)
    have hm'2_le_m2 : m' ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm'_le_m 2
    conv_rhs => rw [P.hn_eq]
    exact hm'2_le_m2.trans (Nat.le_mul_of_pos_left _ (pow_pos P.hp_prime.pos P.α))
  have hm'2_prod : m' ^ 2 = ∏ r ∈ m'.primeFactors, r ^ (2 * m'.factorization r) := by
    have hne : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'_pos.ne'
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
    rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow m' (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hσm'_prod : σ 1 (m' ^ 2) = ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
    have hne : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'_pos.ne'
    rw [sigma_one_eq_prod_primeFactors hne, Nat.primeFactors_pow m' (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization q₀
  set T' : Finset ℕ := m'.primeFactors.filter (fun r ↦ 1 ≤ b_fn r)
  have hb_le_sum : b ≤ ∑ r ∈ T', b_fn r := by
    have hσ_pos : 0 < σ 1 (m' ^ 2) := by
      rw [hσm'_prod]
      exact Finset.prod_pos fun r hr ↦ sigma_prime_pow_pos_gc (Nat.prime_of_mem_primeFactors hr) _
    have h1 : b ≤ (σ 1 (m' ^ 2)).factorization q₀ :=
      (hq₀_p.pow_dvd_iff_le_factorization hσ_pos.ne').mp hqb_dvd
    have h2 : (σ 1 (m' ^ 2)).factorization q₀ = ∑ r ∈ m'.primeFactors, b_fn r := by
      rw [hσm'_prod]
      exact Nat.factorization_prod_apply fun r hr ↦
        (sigma_prime_pow_pos_gc (Nat.prime_of_mem_primeFactors hr) _).ne'
    have h3 : ∑ r ∈ m'.primeFactors, b_fn r = ∑ r ∈ T', b_fn r := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      have : ¬ (1 ≤ b_fn r) := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hr, h1⟩)
      omega
    omega
  have hT'_lte : ∀ r ∈ T',
      q₀ < r ∧ q₀ ^ b_fn r - 1 ≤ 2 * m'.factorization r ∧
        (q₀ - 1) * b_fn r ≤ 2 * m'.factorization r := fun r hr ↦ by
    have hr_m' : r ∈ m'.primeFactors := (Finset.mem_filter.mp hr).1
    have hbr1 : 1 ≤ b_fn r := (Finset.mem_filter.mp hr).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
    have hr_odd : Odd r := odd_of_dvd_odd_gc hm'_odd (Nat.dvd_of_mem_primeFactors hr_m')
    have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hrq : r ≠ q₀ := fun heq ↦
      (hq₀_p.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ Nat.dvd_of_mem_primeFactors hr_m')
    have ha1 : 1 ≤ m'.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m')
    exact fermat_preimage_lte_lower_gc hq₀_p hq₀3 hferm hr_p hr3 hrq ha1 hbr1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  -- Helper: from `q₀ ^ (K * B) ≤ n`, deduce `(q₀ : ℝ) ^ B ≤ (n : ℝ) ^ δ`.
  have hpow_to_rpow : ∀ B : ℕ, q₀ ^ (K * B) ≤ n → (q₀ : ℝ) ^ B ≤ (n : ℝ) ^ δ := fun B hle ↦ by
    have hcast : ((q₀ : ℝ) ^ B) ^ (K : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast, ← pow_mul, mul_comm B K]
      exact_mod_cast hle
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) B) (K : ℝ))
      hcast (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    rw [← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) B),
      mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hinvK_le)
  have hprod_sub_le_n : ∀ S ⊆ m'.primeFactors,
      ∏ r ∈ S, r ^ (2 * m'.factorization r) ≤ n := fun S hS ↦ by
    have h1 : ∏ r ∈ S, r ^ (2 * m'.factorization r) ≤ m' ^ 2 := by
      rw [hm'2_prod]
      exact Finset.prod_le_prod_of_subset_of_one_le hS fun r hr _ ↦
        one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    exact h1.trans hm'2_le_n
  have hp_cast : (P.p : ℝ) ≤ 3 * (q₀ : ℝ) ^ b := by exact_mod_cast hp_lt_3qb.le
  by_cases hq_big : K + 1 ≤ q₀
  · -- Case 1: `q₀ - 1 ≥ K`, every `r ∈ T'` directly gives `K * b_r ≤ 2 * a_r`.
    have hqKb_le : q₀ ^ (K * b) ≤ n := by
      calc
        q₀ ^ (K * b) ≤ q₀ ^ (K * ∑ r ∈ T', b_fn r) :=
            Nat.pow_le_pow_right hq₀_p.pos (Nat.mul_le_mul_left K hb_le_sum)
        _ = q₀ ^ (∑ r ∈ T', K * b_fn r) := by rw [Finset.mul_sum]
        _ = ∏ r ∈ T', q₀ ^ (K * b_fn r) := (prod_pow_eq_pow_sum_gc T' q₀ (fun r ↦ K * b_fn r)).symm
        _ ≤ ∏ r ∈ T', r ^ (2 * m'.factorization r) := by
            refine Finset.prod_le_prod fun r hr ↦ ?_
            obtain ⟨hqr, _, hbern⟩ := hT'_lte r hr
            have hKb : K * b_fn r ≤ 2 * m'.factorization r :=
              (Nat.mul_le_mul_right _ (by omega : K ≤ q₀ - 1)).trans hbern
            calc
              q₀ ^ (K * b_fn r) ≤ r ^ (K * b_fn r) := Nat.pow_le_pow_left hqr.le _
              _ ≤ r ^ (2 * m'.factorization r) :=
                  Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos hKb
        _ ≤ n := hprod_sub_le_n T' (Finset.filter_subset _ _)
    have hqb_rpow := hpow_to_rpow b hqKb_le
    calc
      (P.p : ℝ) ≤ 3 * (q₀ : ℝ) ^ b := hp_cast
      _ ≤ 3 * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hqb_rpow (by norm_num)
      _ ≤ C * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_right hC_ge3 (Real.rpow_nonneg hn_pos.le _)
  · -- Case 2: `q₀ ≤ K`. Split `T'` into `T_big = {b_r ≥ K}` and `T_small = {b_r < K}`.
    have hq₀_le_K : q₀ ≤ K := by omega
    set T_big : Finset ℕ := T'.filter (fun r ↦ K ≤ b_fn r)
    set T_small : Finset ℕ := T'.filter (fun r ↦ ¬ (K ≤ b_fn r))
    have hdisj : Disjoint T_big T_small := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
    have hunion : T_big ∪ T_small = T' := by
      ext r
      simp only [T_big, T_small, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsum_split : ∑ r ∈ T', b_fn r = (∑ r ∈ T_big, b_fn r) + (∑ r ∈ T_small, b_fn r) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hT_big_bound :
        q₀ ^ (K * ∑ r ∈ T_big, b_fn r) ≤ ∏ r ∈ T_big, r ^ (2 * m'.factorization r) := by
      rw [Finset.mul_sum, ← prod_pow_eq_pow_sum_gc]
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hrT' : r ∈ T' := (Finset.mem_filter.mp hr).1
      have hbrK : K ≤ b_fn r := (Finset.mem_filter.mp hr).2
      obtain ⟨hqr, hsub_le, _⟩ := hT'_lte r hrT'
      have hKb : K * b_fn r ≤ 2 * m'.factorization r := by
        have h1 : K * b_fn r ≤ (b_fn r) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hbrK
        have h2 : (b_fn r) ^ 2 + 1 ≤ 3 ^ b_fn r := sq_add_one_le_three_pow_gc (b_fn r)
        have h3 : 3 ^ b_fn r ≤ q₀ ^ b_fn r := Nat.pow_le_pow_left hq₀3 _
        omega
      calc
        q₀ ^ (K * b_fn r) ≤ r ^ (K * b_fn r) := Nat.pow_le_pow_left hqr.le _
        _ ≤ r ^ (2 * m'.factorization r) :=
            Nat.pow_le_pow_right
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrT').1).pos hKb
    by_cases hcard_big : T₀ ≤ T_small.card
    · -- Subcase 2a: `T_small` is large (`≥ T₀`), so `(t/2)^(2*(t/2))` beats `K^(K^2 * t)`.
      set t := T_small.card
      have ht_ge2 : 2 ≤ t := by
        have hT0_ge2 : 2 ≤ T₀ := by
          dsimp only [T₀]
          have : 1 ≤ K ^ (2 * K ^ 2) := one_le_pow₀ (by omega)
          omega
        omega
      have hsum_small_le : ∑ r ∈ T_small, b_fn r ≤ K * t := by
        calc
          ∑ r ∈ T_small, b_fn r ≤ ∑ _r ∈ T_small, K :=
            Finset.sum_le_sum fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega
          _ = t * K := Finset.sum_const K
          _ = K * t := mul_comm t K
      have hT_small_bound :
          q₀ ^ (K * ∑ r ∈ T_small, b_fn r) ≤ ∏ r ∈ T_small, r ^ (2 * m'.factorization r) := by
        have hbase_le : K ^ (2 * K ^ 2) ≤ t / 2 := by
          have : 2 * K ^ (2 * K ^ 2) ≤ t := hcard_big
          omega
        have ht_le_4h : t ≤ 4 * (t / 2) := by omega
        have hprod_r_ge : (t / 2) ^ (t / 2) ≤ ∏ r ∈ T_small, r :=
          half_card_pow_le_prod_gc T_small fun r hr ↦
            (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).one_le
        have hsq_ge : (t / 2) ^ (2 * (t / 2)) ≤ (∏ r ∈ T_small, r) ^ 2 := by
          rw [mul_comm 2 (t / 2), pow_mul]
          exact Nat.pow_le_pow_left hprod_r_ge 2
        have hsq_le_prod : (∏ r ∈ T_small, r) ^ 2 ≤ ∏ r ∈ T_small, r ^ (2 * m'.factorization r) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_m' : r ∈ m'.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
          have ha1 : 1 ≤ m'.factorization r :=
            (hr_p.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m')
          exact Nat.pow_le_pow_right hr_p.pos (by omega)
        calc
          q₀ ^ (K * ∑ r ∈ T_small, b_fn r)
              ≤ K ^ (K * ∑ r ∈ T_small, b_fn r) := Nat.pow_le_pow_left hq₀_le_K _
          _ ≤ K ^ (K * (K * t)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hsum_small_le)
          _ ≤ K ^ (K * (K * (4 * (t / 2)))) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K (Nat.mul_le_mul_left K ht_le_4h))
          _ = (K ^ (2 * K ^ 2)) ^ (2 * (t / 2)) := by
              rw [← pow_mul]; congr 1; ring
          _ ≤ (t / 2) ^ (2 * (t / 2)) := Nat.pow_le_pow_left hbase_le _
          _ ≤ (∏ r ∈ T_small, r) ^ 2 := hsq_ge
          _ ≤ ∏ r ∈ T_small, r ^ (2 * m'.factorization r) := hsq_le_prod
      have hqKb_le : q₀ ^ (K * b) ≤ n := by
        calc
          q₀ ^ (K * b) ≤ q₀ ^ (K * ∑ r ∈ T', b_fn r) :=
              Nat.pow_le_pow_right hq₀_p.pos (Nat.mul_le_mul_left K hb_le_sum)
          _ = q₀ ^ (K * ∑ r ∈ T_big, b_fn r) * q₀ ^ (K * ∑ r ∈ T_small, b_fn r) := by
              rw [hsum_split, mul_add, pow_add]
          _ ≤ (∏ r ∈ T_big, r ^ (2 * m'.factorization r)) *
                (∏ r ∈ T_small, r ^ (2 * m'.factorization r)) :=
              Nat.mul_le_mul hT_big_bound hT_small_bound
          _ = ∏ r ∈ T', r ^ (2 * m'.factorization r) := by
              rw [← Finset.prod_union hdisj, hunion]
          _ ≤ n := hprod_sub_le_n T' (Finset.filter_subset _ _)
      have hqb_rpow := hpow_to_rpow b hqKb_le
      calc
        (P.p : ℝ) ≤ 3 * (q₀ : ℝ) ^ b := hp_cast
        _ ≤ 3 * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hqb_rpow (by norm_num)
        _ ≤ C * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_right hC_ge3 (Real.rpow_nonneg hn_pos.le _)
    · -- Subcase 2b: `T_small.card < T₀`, so `∑_{T_small} b_r ≤ K * T₀`, absorbed into `C`.
      have hT_big_le_n : q₀ ^ (K * ∑ r ∈ T_big, b_fn r) ≤ n :=
        hT_big_bound.trans (hprod_sub_le_n T_big
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      have hqB_rpow := hpow_to_rpow (∑ r ∈ T_big, b_fn r) hT_big_le_n
      have hsum_small_le : ∑ r ∈ T_small, b_fn r ≤ K * T₀ := by
        calc
          ∑ r ∈ T_small, b_fn r ≤ ∑ _r ∈ T_small, K :=
            Finset.sum_le_sum fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega
          _ = T_small.card * K := Finset.sum_const K
          _ ≤ T₀ * K := Nat.mul_le_mul_right K (by omega)
          _ = K * T₀ := mul_comm T₀ K
      have hqb_split : (q₀ : ℝ) ^ b ≤ (q₀ : ℝ) ^ (∑ r ∈ T_big, b_fn r) * (K : ℝ) ^ (K * T₀) := by
        have hnat : q₀ ^ b ≤ q₀ ^ (∑ r ∈ T_big, b_fn r) * K ^ (K * T₀) := by
          calc
            q₀ ^ b ≤ q₀ ^ ((∑ r ∈ T_big, b_fn r) + (∑ r ∈ T_small, b_fn r)) :=
                Nat.pow_le_pow_right hq₀_p.pos (by omega)
            _ = q₀ ^ (∑ r ∈ T_big, b_fn r) * q₀ ^ (∑ r ∈ T_small, b_fn r) := pow_add _ _ _
            _ ≤ q₀ ^ (∑ r ∈ T_big, b_fn r) * q₀ ^ (K * T₀) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₀_p.pos hsum_small_le)
            _ ≤ q₀ ^ (∑ r ∈ T_big, b_fn r) * K ^ (K * T₀) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq₀_le_K _)
        exact_mod_cast hnat
      calc
        (P.p : ℝ) ≤ 3 * (q₀ : ℝ) ^ b := hp_cast
        _ ≤ 3 * ((q₀ : ℝ) ^ (∑ r ∈ T_big, b_fn r) * (K : ℝ) ^ (K * T₀)) :=
            mul_le_mul_of_nonneg_left hqb_split (by norm_num)
        _ = C * (q₀ : ℝ) ^ (∑ r ∈ T_big, b_fn r) := by dsimp only [C]; ring
        _ ≤ C * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hqB_rpow hC_pos.le

/-- Coupling `opn_fermat_q0_euler_prime_subpoly_unconditional` with Block 1 upgrades Fermat `q₀`
to full `P₁(n) ≤ A * n ^ δ` under `JointRadicalBoundStmt` (ALL `e₀ ≥ 1`). -/
theorem opn_fermat_q0_P1_subpoly_of_joint_radical
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          ∀ s : ℕ, q₀ - 1 = 2 ^ s →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  obtain ⟨C_f, hCf_pos, hferm_bnd⟩ := opn_fermat_q0_euler_prime_subpoly_unconditional δ hδ
  obtain ⟨Rmax, Poly, A_m, hPoly_ne, hAm_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  set A : ℝ := max C_f A_m
  have hA_pos : 0 < A := lt_of_lt_of_le hCf_pos (le_max_left _ _)
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P hα1 q₀ hq₀_mem hp_dvd s hferm ↦ ?_⟩
  rcases hvm n hodd hperf P with ⟨_, hm_le⟩ | hex
  · left
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases nthLargestPrimeFactor_one_eq_p_or_mem_m_gc P with hP1_p | hP1_m
    · rw [hP1_p]
      exact (hferm_bnd n hodd hperf P hα1 q₀ hq₀_mem hp_dvd s hferm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_nn)
    · exact (hm_le _ hP1_m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn_nn)
  · exact Or.inr hex

/-! ### Block 5 — Tier C / Tier D Criteria & Pure-Mathlib Zero-`ω` Selberg × `ABC` Coupling -/

/-- Under `JointRadicalBoundStmt`, any Tier C violation (`n ≤ (radical n) ^ 2`) with `N₀ ≤ n`
forces `1 / (7 * δ) ≤ (P.m.primeFactors.card : ℝ)` (direct proof of `ω → ∞` without Nielsen!). -/
theorem opn_tier_C_violation_omega_ge_inv_delta_of_jrb
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ ≤ n → ∀ (P : OddPerfectParams n),
        n ≤ (radical n) ^ 2 →
        1 / (7 * δ) ≤ (P.m.primeFactors.card : ℝ) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  set A₁ : ℝ := max 1 A
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left 1 A
  set W₀ : ℕ := ⌈1 / (7 * δ)⌉₊
  set N₀ : ℕ := ⌈(9 * A₁ ^ (6 * W₀)) ^ (7 : ℕ)⌉₊ + 1
  refine ⟨Rmax, Poly, N₀, hPoly_ne, fun n hodd hperf hN₀ P htierC ↦ ?_⟩
  rcases hvm n hodd hperf P with ⟨_, hm_le⟩ | hex
  · left
    by_contra hlt
    push Not at hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    -- Pure-`ℕ` elimination of `P.p` via Acquaah–Konyagin (`P.p ^ 3 < 3 * n`):
    have hn_lt_rad6 : n < 9 * (radical P.m) ^ 6 := by
      have hp_mem : P.p ∈ n.primeFactors := by
        rw [(omega_and_radical_eq_of_params n P).1]
        exact Finset.mem_insert_self _ _
      have hp3_lt : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem
      have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
      have hcube : n ^ 3 ≤ (radical n) ^ 6 := by
        have h := Nat.pow_le_pow_left htierC 3
        rwa [← pow_mul] at h
      have hrad_pos : 0 < (radical P.m) ^ 6 := pow_pos (radical_dvd_self (m_pos_gc P).ne').2 6
      have hmul_lt : n ^ 2 * n < n ^ 2 * (9 * (radical P.m) ^ 6) := by
        have hp6_lt : P.p ^ 6 < 9 * n ^ 2 := by
          have h := Nat.pow_lt_pow_left hp3_lt (by decide : 2 ≠ 0)
          calc
            P.p ^ 6 = (P.p ^ 3) ^ 2 := by ring
            _ < (3 * n) ^ 2 := h
            _ = 9 * n ^ 2 := by ring
        calc
          n ^ 2 * n = n ^ 3 := by ring
          _ ≤ (P.p * radical P.m) ^ 6 := by rwa [← hrad_eq]
          _ = P.p ^ 6 * (radical P.m) ^ 6 := by ring
          _ < (9 * n ^ 2) * (radical P.m) ^ 6 := Nat.mul_lt_mul_of_pos_right hp6_lt hrad_pos
          _ = n ^ 2 * (9 * (radical P.m) ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    -- Bound `(radical P.m : ℝ)` by `(A₁ * n ^ δ) ^ ω_m`:
    set ωm : ℕ := P.m.primeFactors.card
    have hωm_le : ωm ≤ W₀ := by
      have h1 : (ωm : ℝ) < (W₀ : ℝ) := hlt.trans_le (Nat.le_ceil _)
      have h2 : ωm < W₀ := by exact_mod_cast h1
      omega
    have hrad_m_le : (radical P.m : ℝ) ≤ A₁ ^ ωm * (n : ℝ) ^ (δ * (ωm : ℝ)) := by
      unfold radical
      rw [Nat.cast_prod]
      calc
        ∏ r ∈ P.m.primeFactors, (r : ℝ)
            ≤ ∏ _r ∈ P.m.primeFactors, (A₁ * (n : ℝ) ^ δ) := by
              refine prod_le_prod_real_gc _ _ _ (fun _ _ ↦ Nat.cast_nonneg _) fun r hr ↦ ?_
              exact (hm_le r hr).trans
                (mul_le_mul_of_nonneg_right (le_max_right 1 A) (Real.rpow_nonneg hn_pos.le _))
        _ = (A₁ * (n : ℝ) ^ δ) ^ ωm := Finset.prod_const _
        _ = A₁ ^ ωm * ((n : ℝ) ^ δ) ^ ωm := mul_pow _ _ _
        _ = A₁ ^ ωm * (n : ℝ) ^ (δ * (ωm : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ δ) ωm, ← Real.rpow_mul hn_pos.le]
    have hrad_m6 : (radical P.m : ℝ) ^ 6 ≤ A₁ ^ (6 * W₀) * (n : ℝ) ^ (6 / 7 : ℝ) := by
      have hpow6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_m_le 6
      rw [mul_pow, ← pow_mul, mul_comm ωm 6,
        ← Real.rpow_natCast ((n : ℝ) ^ (δ * (ωm : ℝ))) 6, ← Real.rpow_mul hn_pos.le] at hpow6
      have hA_pow : A₁ ^ (6 * ωm) ≤ A₁ ^ (6 * W₀) :=
        pow_le_pow_right₀ hA₁_ge1 (by omega)
      have hexp : δ * (ωm : ℝ) * ((6 : ℕ) : ℝ) ≤ 6 / 7 := by
        have h7δ : 0 < 7 * δ := by positivity
        have h1 : 7 * δ * (ωm : ℝ) < 1 := by
          have := mul_lt_mul_of_pos_left hlt h7δ
          rwa [mul_one_div_cancel h7δ.ne'] at this
        push_cast; linarith
      calc
        (radical P.m : ℝ) ^ 6 ≤ A₁ ^ (6 * ωm) * (n : ℝ) ^ (δ * (ωm : ℝ) * ((6 : ℕ) : ℝ)) := hpow6
        _ ≤ A₁ ^ (6 * W₀) * (n : ℝ) ^ (6 / 7 : ℝ) :=
            mul_le_mul hA_pow (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp)
              (Real.rpow_nonneg hn_pos.le _) (by positivity)
    have hn_lt_real : (n : ℝ) < (9 * A₁ ^ (6 * W₀)) * (n : ℝ) ^ (6 / 7 : ℝ) := by
      have hcast : (n : ℝ) < 9 * (radical P.m : ℝ) ^ 6 := by exact_mod_cast hn_lt_rad6
      calc
        (n : ℝ) < 9 * (radical P.m : ℝ) ^ 6 := hcast
        _ ≤ 9 * (A₁ ^ (6 * W₀) * (n : ℝ) ^ (6 / 7 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrad_m6 (by norm_num)
        _ = (9 * A₁ ^ (6 * W₀)) * (n : ℝ) ^ (6 / 7 : ℝ) := by ring
    have hpow7 : (n : ℝ) ^ 7 < (9 * A₁ ^ (6 * W₀)) ^ 7 * (n : ℝ) ^ 6 := by
      have h := pow_lt_pow_left₀ hn_lt_real hn_pos.le (by decide : 7 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (6 / 7 : ℝ)) 7, ← Real.rpow_mul hn_pos.le] at h
      have h6 : (6 / 7 : ℝ) * ((7 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by push_cast; ring
      rwa [h6, Real.rpow_natCast] at h
    have hn_lt_const : (n : ℝ) < (9 * A₁ ^ (6 * W₀)) ^ 7 := by
      have hmul : (n : ℝ) * (n : ℝ) ^ 6 < (9 * A₁ ^ (6 * W₀)) ^ 7 * (n : ℝ) ^ 6 := by
        simpa only [show (n : ℝ) * (n : ℝ) ^ 6 = (n : ℝ) ^ 7 by ring] using hpow7
      exact lt_of_mul_lt_mul_right hmul (pow_pos hn_pos 6).le
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀
    have hconst_lt_N₀ : (9 * A₁ ^ (6 * W₀)) ^ 7 < (N₀ : ℝ) := by
      have h1 : (9 * A₁ ^ (6 * W₀)) ^ 7 ≤ (⌈(9 * A₁ ^ (6 * W₀)) ^ (7 : ℕ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      dsimp only [N₀]; push_cast; linarith
    linarith
  · exact Or.inr hex

/-- Exact 3-line Tier D criterion from `P₁(n) ≤ A * n^δ` and `K = m / rad(m) ≥ B * n^(γ + δ/2)`. -/
theorem opn_tier_D_of_P1_subpoly_and_K_rpow
    {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {A B δ γ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hP1 : (P.p : ℝ) ≤ A * (n : ℝ) ^ δ)
    (hK : B * (n : ℝ) ^ (γ + δ / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ)) :
    (radical n : ℝ) ≤ (Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ) := by
  have hn_pos_nat : 0 < n := by
    rw [P.hn_eq]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (m_pos_gc P) 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hrad_id_nat : (radical n) ^ 2 * (P.m / radical P.m) ^ 2 = P.p * n := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hKm : P.m / radical P.m * radical P.m = P.m :=
      Nat.div_mul_cancel (radical_dvd_self (m_pos_gc P).ne').1
    have hn1 : n = P.p * P.m ^ 2 := by
      have h := P.hn_eq
      change n = P.p ^ P.α * P.m ^ 2 at h
      rwa [hα1, pow_one] at h
    calc
      (radical n) ^ 2 * (P.m / radical P.m) ^ 2
          = P.p ^ 2 * (P.m / radical P.m * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p ^ 2 * P.m ^ 2 := by rw [hKm]
      _ = P.p * (P.p * P.m ^ 2) := by ring
      _ = P.p * n := by rw [← hn1]
  have hrad_id : (radical n : ℝ) ^ 2 * ((P.m / radical P.m : ℕ) : ℝ) ^ 2 = (P.p : ℝ) * (n : ℝ) := by
    exact_mod_cast hrad_id_nat
  have hK_sq : B ^ 2 * (n : ℝ) ^ (2 * γ + δ) ≤ ((P.m / radical P.m : ℕ) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hK 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (γ + δ / 2)) 2, ← Real.rpow_mul hn_pos.le] at h
    have hexp : (γ + δ / 2) * ((2 : ℕ) : ℝ) = 2 * γ + δ := by push_cast; ring
    rwa [hexp] at h
  have hfac_pos : 0 < B ^ 2 * (n : ℝ) ^ (2 * γ + δ) := by positivity
  have hsq_mul :
      (radical n : ℝ) ^ 2 * (B ^ 2 * (n : ℝ) ^ (2 * γ + δ)) ≤
        ((Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ)) ^ 2 * (B ^ 2 * (n : ℝ) ^ (2 * γ + δ)) := by
    have hrhs_eq :
        ((Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ)) ^ 2 * (B ^ 2 * (n : ℝ) ^ (2 * γ + δ)) =
          A * (n : ℝ) ^ (1 + δ) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hA.le,
        ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - γ)) 2, ← Real.rpow_mul hn_pos.le]
      have hcancel : A / B ^ 2 * (n : ℝ) ^ ((1 / 2 - γ) * ((2 : ℕ) : ℝ)) *
          (B ^ 2 * (n : ℝ) ^ (2 * γ + δ)) =
          A * ((n : ℝ) ^ (1 - 2 * γ) * (n : ℝ) ^ (2 * γ + δ)) := by
        have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB.ne'
        have hexp : (1 / 2 - γ) * ((2 : ℕ) : ℝ) = 1 - 2 * γ := by push_cast; ring
        rw [hexp]; field_simp
      rw [hcancel, ← Real.rpow_add hn_pos]
      congr 2; ring
    rw [hrhs_eq]
    calc
      (radical n : ℝ) ^ 2 * (B ^ 2 * (n : ℝ) ^ (2 * γ + δ))
          ≤ (radical n : ℝ) ^ 2 * ((P.m / radical P.m : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
      _ = (P.p : ℝ) * (n : ℝ) := hrad_id
      _ ≤ (A * (n : ℝ) ^ δ) * (n : ℝ) := mul_le_mul_of_nonneg_right hP1 hn_pos.le
      _ = A * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ) := by rw [Real.rpow_one]; ring
      _ = A * (n : ℝ) ^ (1 + δ) := by rw [← Real.rpow_add hn_pos]
  have hsq_le : (radical n : ℝ) ^ 2 ≤ ((Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ)) ^ 2 :=
    le_of_mul_le_mul_right hsq_mul hfac_pos
  have hrhs_nn : 0 ≤ (Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (radical n)]

/-- Pure-Mathlib interface matching verbatim the already-proved unconditional theorem
`OvernightLab.Track2.GlobalSelbergConcentration.opn_high_exp_count_ge_zero_omega`. -/
@[expose] def ZeroOmegaSelbergHighExpStmt : Prop :=
  ∀ (K₀ : ℕ), 1 ≤ K₀ →
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤
          ((n.primeFactors.filter (fun q ↦ 2 * K₀ < n.factorization q)).card : ℝ)

/-- Under polynomial prime spread `P₁(n) ≤ p₁ ^ D`, any component `σ(q ^ v_q(n))` with radical
`> q ^ (D * M)` has strictly more than `M` distinct prime factors (`M < omega (σ(q ^ v_q(n)))`). -/
theorem component_omega_gt_of_radical_gt_and_poly_spread_gc
    {n q M : ℕ} {D : ℝ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) (hD : 0 < D)
    (hP1 : (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D)
    (hrad : (q : ℝ) ^ (D * (M : ℝ)) < (radical (σ 1 (q ^ n.factorization q)) : ℝ)) :
    M < omega (σ 1 (q ^ n.factorization q)) := by
  have hn_ne1 : n ≠ 1 := by
    intro h1; rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ
    omega
  have hmf_p : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hmf_odd : Odd n.minFac := odd_of_dvd_odd_gc hodd (Nat.minFac_dvd n)
  have hmf3 : 3 ≤ n.minFac := by have := hmf_p.two_le; have := Nat.odd_iff.mp hmf_odd; omega
  have hmf_gt1 : (1 : ℝ) < (n.minFac : ℝ) := by
    have : (3 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmf3
    linarith
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := zero_lt_one.trans hmf_gt1
  have hmf_le_q : (n.minFac : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
      (Nat.dvd_of_mem_primeFactors hq)
  have hrad_le := radical_sigma_component_le_P1_pow hodd hperf hq
  have hrad_leR :
      (radical (σ 1 (q ^ n.factorization q)) : ℝ) ≤
        (nthLargestPrimeFactor n 1 : ℝ) ^ omega (σ 1 (q ^ n.factorization q)) := by
    unfold omega; exact_mod_cast hrad_le
  have hpow_lt :
      (n.minFac : ℝ) ^ (D * (M : ℝ)) <
        (n.minFac : ℝ) ^ (D * (omega (σ 1 (q ^ n.factorization q)) : ℝ)) := by
    calc
      (n.minFac : ℝ) ^ (D * (M : ℝ))
          ≤ (q : ℝ) ^ (D * (M : ℝ)) := Real.rpow_le_rpow hmf_pos.le hmf_le_q (by positivity)
      _ < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := hrad
      _ ≤ (nthLargestPrimeFactor n 1 : ℝ) ^ omega (σ 1 (q ^ n.factorization q)) := hrad_leR
      _ ≤ ((n.minFac : ℝ) ^ D) ^ omega (σ 1 (q ^ n.factorization q)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hP1 _
      _ = (n.minFac : ℝ) ^ (D * (omega (σ 1 (q ^ n.factorization q)) : ℝ)) := by
          rw [← Real.rpow_natCast ((n.minFac : ℝ) ^ D), ← Real.rpow_mul hmf_pos.le]
  have hexp_lt : D * (M : ℝ) < D * (omega (σ 1 (q ^ n.factorization q)) : ℝ) :=
    (Real.rpow_lt_rpow_left_iff hmf_gt1).mp hpow_lt
  have hM_ltR : (M : ℝ) < (omega (σ 1 (q ^ n.factorization q)) : ℝ) :=
    lt_of_mul_lt_mul_left hexp_lt hD.le
  exact_mod_cast hM_ltR

/-- **Zero-`ω` Selberg × `ABC` Component-Radical Explosion (Oracle-1 Fixed: `c ↦ c / 2`)**:
erasing `P.p` costs at most `1 ≤ (c / 2) * p₁² / log p₁` once `P₀` is large enough! -/
theorem zero_omega_selberg_abc_component_radical_explosion
    (hSel : ZeroOmegaSelbergHighExpStmt) (hABC : ABCConjectureStmt) (R : ℕ) :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤
          ((P.m.primeFactors.filter
            (fun q ↦ q ^ R < radical (σ 1 (q ^ (2 * P.m.factorization q))))).card : ℝ) := by
  classical
  obtain ⟨K, hK, hABC1⟩ := hABC 1 one_pos
  have hABC2 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ 2 := fun a b c ha hb hab hcop ↦ by
    have h := hABC1 a b c ha hb hab hcop
    have h2 : (radical (a * b * c) : ℝ) ^ (1 + 1 : ℝ) = (radical (a * b * c) : ℝ) ^ 2 := by
      norm_num
    rw [h2] at h
    exact h.le
  obtain ⟨c₁, P₁, hc₁_pos, hSel_bnd⟩ := hSel (R + 2) (by omega)
  set c : ℝ := c₁ / 2
  have hc_pos : 0 < c := by positivity
  set P₀ : ℕ := max (max P₁ (⌊K⌋₊ + 1)) (max 3 (⌈1 / c⌉₊ + 1))
  refine ⟨c, P₀, hc_pos, fun n P hodd hperf hmin ↦ ?_⟩
  have hP₁_le : P₁ ≤ n.minFac := ((le_max_left _ _).trans (le_max_left _ _)).trans hmin
  have hK_lt_mf : K < (n.minFac : ℝ) := by
    have h1 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
    have h2 : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hmin
    push_cast at h2; linarith
  have hmf3 : 3 ≤ n.minFac := ((le_max_left _ _).trans (le_max_right _ _)).trans hmin
  have hmf_gt1 : (1 : ℝ) < (n.minFac : ℝ) := by
    have : (3 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmf3
    linarith
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := zero_lt_one.trans hmf_gt1
  have hlog_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos hmf_gt1
  have hlog_le_mf : Real.log (n.minFac : ℝ) ≤ (n.minFac : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmf_pos
    linarith
  have hone_le_c_term : 1 ≤ c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) := by
    have h1 : 1 / c ≤ (n.minFac : ℝ) := by
      have ha : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      have hb : ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hmin
      push_cast at hb; linarith
    have h2 : (n.minFac : ℝ) ≤ (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) := by
      rw [le_div_iff₀ hlog_pos, sq]
      exact mul_le_mul_of_nonneg_left hlog_le_mf hmf_pos.le
    calc
      (1 : ℝ) = c * (1 / c) := by field_simp
      _ ≤ c * (n.minFac : ℝ) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ ≤ c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hc_pos.le
  set H : Finset ℕ := n.primeFactors.filter (fun q ↦ 2 * (R + 2) < n.factorization q)
  have hH_lb := hSel_bnd n hodd hperf hP₁_le
  have herase_lb : c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤ ((H.erase P.p).card : ℝ) := by
    have hcard_nat : H.card ≤ (H.erase P.p).card + 1 := by
      by_cases hpH : P.p ∈ H
      · rw [Finset.card_erase_add_one hpH]
      · rw [Finset.erase_eq_of_notMem hpH]; omega
    have hcard_real : (H.card : ℝ) ≤ ((H.erase P.p).card : ℝ) + 1 := by exact_mod_cast hcard_nat
    have hc1_eq : c₁ = 2 * c := by dsimp only [c]; ring
    rw [hc1_eq] at hH_lb
    linarith
  have hsub :
      H.erase P.p ⊆
        P.m.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ (2 * P.m.factorization q)))) := by
    intro q hq
    obtain ⟨hq_ne_p, hqH⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq_n, hq_exp⟩ := Finset.mem_filter.mp hqH
    have hq_m : q ∈ P.m.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1] at hq_n
      exact (Finset.mem_insert.mp hq_n).resolve_left hq_ne_p
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
      have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_gc P).ne'
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul hpα_ne hm2_ne, add_apply, P.hp_prime.factorization_pow,
        Finsupp.single_eq_of_ne hq_ne_p, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hKq : K < (q : ℝ) :=
      hK_lt_mf.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hq_p.two_le
        (Nat.dvd_of_mem_primeFactors hq_n)))
    rw [hfact_q] at hq_exp
    exact Finset.mem_filter.mpr
      ⟨hq_m, abc_high_exp_imp_component_radical_gt_pow hK hABC2 hq_p hKq (by omega)⟩
  exact herase_lb.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- **Zero-`ω` Selberg × `ABC` Spread-Degree Dichotomy**: eliminates the `ω > p₁^A` branch! -/
theorem zero_omega_selberg_abc_spread_degree_dichotomy
    (hSel : ZeroOmegaSelbergHighExpStmt) (hABC : ABCConjectureStmt) (M : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
        c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤
          ((P.m.primeFactors.filter
            (fun q ↦ M < omega (σ 1 (q ^ (2 * P.m.factorization q))))).card : ℝ) := by
  classical
  set R : ℕ := ⌈D * (M : ℝ)⌉₊
  obtain ⟨c, P₀, hc_pos, hexp⟩ := zero_omega_selberg_abc_component_radical_explosion hSel hABC R
  refine ⟨c, P₀, hc_pos, fun n P hodd hperf hmin ↦ ?_⟩
  by_cases hP1 : (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ)
  · exact Or.inl hP1
  · right
    push Not at hP1
    have hbase := hexp n P hodd hperf hmin
    have hsub :
        P.m.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ (2 * P.m.factorization q)))) ⊆
          P.m.primeFactors.filter (fun q ↦ M < omega (σ 1 (q ^ (2 * P.m.factorization q)))) := by
      intro q hq
      obtain ⟨hq_m, hq_rad⟩ := Finset.mem_filter.mp hq
      have hq_ne_p : q ≠ P.p := fun heq ↦
        (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq_m)
      have hq_n : q ∈ n.primeFactors := by
        rw [(omega_and_radical_eq_of_params n P).1]
        exact Finset.mem_insert_of_mem hq_m
      have hfact_q : n.factorization q = 2 * P.m.factorization q := by
        have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
        have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_gc P).ne'
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul hpα_ne hm2_ne, add_apply, P.hp_prime.factorization_pow,
          Finsupp.single_eq_of_ne hq_ne_p, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq_m).one_le
      have hrad_rpow : (q : ℝ) ^ (D * (M : ℝ)) < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
        have h1 : (q : ℝ) ^ (D * (M : ℝ)) ≤ (q : ℝ) ^ (R : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (Nat.le_ceil _)
        rw [Real.rpow_natCast] at h1
        have h2 : (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
          rw [hfact_q]; exact_mod_cast hq_rad
        exact h1.trans_lt h2
      have hω_gt := component_omega_gt_of_radical_gt_and_poly_spread_gc hodd hperf hq_n hD hP1 hrad_rpow
      rw [hfact_q] at hω_gt
      exact Finset.mem_filter.mpr ⟨hq_m, hω_gt⟩
    exact hbase.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-! ### Block 6 — Mandatory Anti-Spoof Filter on `descartesSpoof` (`100% ℕ`) -/

/-- Pure-`ℕ` anti-spoof filter on `descartesSpoof = 198585576189 = 3²·7²·11²·13²·19²·61`:
confirms `descartesSpoof` is spoof-perfect with composite `22021 = 19²·61`, true radical
`3480477`, violates Tier C (`3480477² > 198585576189`), violates Acquaah–Konyagin on its
composite spoof Euler base (`22021³ > 3 * 198585576189`), and has `minFac = 3`. -/
theorem descartesSpoof_grand_coupling_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect 198585576189 ∧
    radical 198585576189 = 3480477 ∧
    198585576189 < 3480477 ^ 2 ∧
    3 * 198585576189 < 22021 ^ 3 ∧
    (198585576189 : ℕ).minFac = 3 := by
  have hval : spoofValue descartesSpoof = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have hnatAbs : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    rw [hval]; norm_num
  obtain ⟨hrad, hnp⟩ := descartesSpoof_true_radical_eq_and_not_perfect
  rw [hnatAbs] at hrad hnp
  have hnot_prime : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨1159, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h1 | h2 <;> omega
  have hminFac : (198585576189 : ℕ).minFac = 3 := by
    have hmp : (198585576189 : ℕ).minFac.Prime := Nat.minFac_prime (by norm_num)
    have hle3 : (198585576189 : ℕ).minFac ≤ 3 :=
      Nat.minFac_le_of_dvd (by decide) ⟨66195192063, by norm_num⟩
    have hge2 : 2 ≤ (198585576189 : ℕ).minFac := hmp.two_le
    have hne2 : (198585576189 : ℕ).minFac ≠ 2 := by
      intro h2
      have hdvd : 2 ∣ 198585576189 := h2 ▸ Nat.minFac_dvd 198585576189
      omega
    omega
  exact ⟨descartesSpoof_isSpoofPerfect, hval, hnot_prime, hnp, hrad,
    by norm_num, by norm_num, hminFac⟩

end Strategy.Proofs
