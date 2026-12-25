module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.SigmaIncidence
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.SigmaPowerResidueOrientation
public import Strategy.Proofs.BiquadraticReciprocitySigmaGraph
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Exact Forward/Backward Divisibility, `2`-Sylow Projection (`11/12`), and Global Burde Cohomology

Unconditional, pure `ℕ`/`ℤ`/`ZMod` (zero `ℝ`, zero `ℂ`) theorems on an odd perfect number's `σ`-digraph:
1. Exact forward potential divisibility (`sigma_exact_forward_potential_dvd`) and `D_non(s v²) < s u²`
   with half-Dris (`non_todd_euler_part_lt_su2`), breaking `descartesSpoof` (`847 > 819`);
2. Exact backward potential divisibility (`sigma_exact_backward_potential_dvd`) and
   `P.p ^ V(U₀) < 2 * (P.s * P.u ^ 2)` (`pure_u_preimages_val_bound`);
3. `2`-Sylow projection `π₂` and `91.67%` (`11/12`) escape bridge (`euler_two_sylow_projection_and_91pct_escape_bridge`);
4. Burde row conservation (`sigma_burde_row_conservation`) and global cohomology under `V₃ = ∅`
   (`sigma_burde_global_cohomology_of_V3_empty`);
5. Anti-spoof & `91.67%` / `p ≡ 9 [16]` witness certificate (`descartesSpoof_two_sylow_and_burde_filter`).
-/

public section
namespace Strategy.Proofs
open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Shared helpers -/

private theorem params_m_pos {n : ℕ} (P : OddPerfectParams n) : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
private theorem params_n_pos {n : ℕ} (P : OddPerfectParams n) : 0 < n := by rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos (params_m_pos P) 2)
private theorem params_sigma_n {n : ℕ} (P : OddPerfectParams n) : σ 1 n = 2 * n := by
  (conv_lhs => rw [P.hn_eq]); rw [isMultiplicative_sigma.map_mul_of_coprime ((P.hcop.pow_left P.α).pow_right 2), P.hsigma_p, P.hsigma_m]; (conv_rhs => rw [P.hn_eq]); ring
private theorem params_val_split {n : ℕ} (P : OddPerfectParams n) (r : ℕ) :
    2 * P.m.factorization r = (P.s * P.v ^ 2).factorization r + (P.s * P.u ^ 2).factorization r := by
  have h := congrArg (fun x : ℕ => x.factorization r) (show P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) by change (P.s * P.u * P.v) ^ 2 = _; ring)
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')) (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne')), add_apply] at h; exact h
private theorem params_sigma_m_sq_prod {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 (params_m_pos P).ne'), Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m two_ne_zero]
  exact Finset.prod_congr rfl fun q _ => by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
private theorem params_sum_val_sigma_m {n : ℕ} (P : OddPerfectParams n) {r : ℕ} (hrp : r ≠ P.p) :
    ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r = (P.s * P.u ^ 2).factorization r := by
  have hne : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 := fun q hq => (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  have h := congrArg (fun x : ℕ => x.factorization r) (params_sigma_m_sq_prod P)
  rw [P.hsigma_m, mul_assoc, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne')),
    add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul, P.hp_prime.factorization, Finsupp.single_eq_of_ne hrp, mul_zero, zero_add, Nat.factorization_prod hne, sum_apply] at h; exact h.symm
private theorem params_val_n_eq_two_m {n : ℕ} (P : OddPerfectParams n) {r : ℕ} (hr : r ∈ P.m.primeFactors) : n.factorization r = 2 * P.m.factorization r := by
  have hrp : r ≠ P.p := fun h => (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr)
  (conv_lhs => rw [P.hn_eq]); rw [Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero 2 (params_m_pos P).ne'),
    add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, P.hp_prime.factorization, Finsupp.single_eq_of_ne hrp, mul_zero, zero_add]
private theorem params_prime_dvd_sigma_mem {n q r : ℕ} (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) (hr : r.Prime) (hdvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q))) : r ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hr, hdvd.trans ((params_sigma_m_sq_prod P ▸ Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ (2 * P.m.factorization q))) hq).trans
    (by rw [P.hsigma_m]; (conv_rhs => rw [P.hn_eq]); exact ⟨P.s * P.v ^ 2, by ring⟩)), (params_n_pos P).ne'⟩
private theorem prod_pow_factorization_eq_of_subset {x : ℕ} {S : Finset ℕ} (hx0 : x ≠ 0) (hsub : x.primeFactors ⊆ S) : ∏ r ∈ S, r ^ x.factorization r = x := by
  rw [← Finset.prod_subset hsub fun r _ hr => by rw [show x.factorization r = 0 from by_contra fun hne => hr (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne), pow_zero]]
  exact (Nat.prod_primeFactors_pow_factorization hx0).symm
private theorem params_su2_prod {n : ℕ} (P : OddPerfectParams n) : ∏ r ∈ P.m.primeFactors, r ^ (P.s * P.u ^ 2).factorization r = P.s * P.u ^ 2 := by
  refine prod_pow_factorization_eq_of_subset (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne')) ?_
  have hsub := Nat.primeFactors_mono (show P.s * P.u ^ 2 ∣ P.m ^ 2 from ⟨P.s * P.v ^ 2, by change (P.s * P.u * P.v) ^ 2 = _; ring⟩) (pow_ne_zero 2 (params_m_pos P).ne')
  rwa [Nat.primeFactors_pow P.m two_ne_zero] at hsub
private theorem factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) (r : ℕ) : (∏ q ∈ S, q ^ e q).factorization r = if r ∈ S then e r else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hS q hq).ne_zero, sum_apply, Finset.sum_congr rfl fun q hq =>
    show (q ^ e q).factorization r = if q = r then e q else 0 by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hS q hq).factorization]
      by_cases hqr : q = r
      · subst hqr; rw [Finsupp.single_eq_same, mul_one]; simp only [↓reduceIte]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hqr), mul_zero]; simp only [hqr, ↓reduceIte], Finset.sum_ite_eq']
private theorem nat_prod_lt_prod_of_le_of_exists_lt {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  obtain ⟨i₀, hi₀, hlt₀⟩ := hlt; rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt₀ (Finset.prod_pos fun i hi => hf i (Finset.mem_of_mem_erase hi))) (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i hi => hle i (Finset.mem_of_mem_erase hi)))
private theorem sigma_subset_lt_two_mul {n : ℕ} (P : OddPerfectParams n) {S : Finset ℕ} (hS : S ⊆ P.m.primeFactors) :
    ∏ q ∈ S, σ 1 (q ^ (2 * P.m.factorization q)) < 2 * ∏ q ∈ S, q ^ (2 * P.m.factorization q) := by
  set N := ∏ q ∈ S, q ^ (2 * P.m.factorization q); set Q := P.p ^ P.α * ∏ q ∈ P.m.primeFactors \ S, q ^ (2 * P.m.factorization q)
  have hN_sig : σ 1 N = ∏ q ∈ S, σ 1 (q ^ (2 * P.m.factorization q)) := isMultiplicative_sigma.map_prod (fun q => q ^ (2 * P.m.factorization q)) S
    fun x hx y hy hxy => Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hx)) (Nat.prime_of_mem_primeFactors (hS hy))).mpr hxy)
  have hcop : Nat.Coprime N Q := Nat.Coprime.prod_left fun x hx => Nat.Coprime.mul_right
    (Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hx)) P.hp_prime).mpr fun h => (omega_and_radical_eq_of_params n P).2.1 (h ▸ hS hx)))
    (Nat.Coprime.prod_right fun y hy => Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hx)) (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hy))).mpr fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx)))
  have hNQ : N * Q = n := by
    have hm2 : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) = P.m ^ 2 := by
      rw [← Nat.primeFactors_pow P.m two_ne_zero, show ∏ q ∈ (P.m ^ 2).primeFactors, q ^ (2 * P.m.factorization q) = ∏ q ∈ (P.m ^ 2).primeFactors, q ^ (P.m ^ 2).factorization q from Finset.prod_congr rfl fun q _ => by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
      exact (Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 (params_m_pos P).ne')).symm
    (conv_rhs => rw [P.hn_eq]); calc N * Q = P.p ^ P.α * ((∏ q ∈ P.m.primeFactors \ S, q ^ (2 * P.m.factorization q)) * N) := by ring
      _ = P.p ^ P.α * P.m ^ 2 := by rw [Finset.prod_sdiff hS, hm2]
  have hQ_gt1 : 1 < Q := lt_of_lt_of_le P.hp_prime.one_lt <| (Nat.le_self_pow (by have := P.hα4; omega) P.p).trans <|
    (mul_one _).symm.trans_le <| Nat.mul_le_mul_left _ <| Finset.one_le_prod fun q hq => one_le_pow₀ (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)).one_le
  have hQ_lt : Q < σ 1 Q := by rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; have := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hQ_gt1); omega
  rw [← hN_sig]; exact Nat.lt_of_mul_lt_mul_right (show σ 1 N * Q < (2 * N) * Q by
    calc σ 1 N * Q < σ 1 N * σ 1 Q := Nat.mul_lt_mul_of_pos_left hQ_lt (sigma_pos _ _ (Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne')
      _ = σ 1 (N * Q) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = (2 * N) * Q := by rw [hNQ, params_sigma_n P, ← hNQ]; ring)
private theorem sigma_prime_pow_zmod_one {q a : ℕ} (hq : q.Prime) : (σ 1 (q ^ a) : ZMod q) = 1 := by
  rw [sigma_one_apply_prime_pow hq, sum_range_succ', pow_zero]; push_cast; rw [Finset.sum_eq_zero fun i _ => by rw [pow_succ, ZMod.natCast_self, mul_zero], zero_add]
private theorem params_euler_split {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) * (P.p ^ ((P.α + 1) / 2) + 1) := by
  set k := (P.α + 1) / 2; rw [sigma_one_apply_prime_pow P.hp_prime, sigma_one_apply_prime_pow P.hp_prime, show P.α + 1 = 2 * k by have := P.hα4; omega, sum_range_mul_eq, show k - 1 + 1 = k by have := P.hα4; omega, mul_comm]; congr 1; rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]

/-! ### Block 1: Exact Forward Potential Divisibility & `D_non(s v²) < s u²` + Half-Dris -/

/-- **Exact forward potential divisibility** and upper bound `≤ s u²` (strict `<` if `∃ q, 2 ≤ f q`). -/
theorem sigma_exact_forward_potential_dvd {n : ℕ} (P : OddPerfectParams n) (f : ℕ → ℕ)
    (hf_p : f P.p = 0) (hf_pos : ∀ q ∈ P.m.primeFactors, 1 ≤ f q)
    (hf_step : ∀ q ∈ P.m.primeFactors, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → f q ≤ 1 + f r) :
    ((∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * f r)) * (∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ (f q - 1)) ∣ ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * f r)) ∧
    (∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1)) ≤ P.s * P.u ^ 2) ∧
    ((∃ q ∈ P.m.primeFactors, 2 ≤ f q) → ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1)) < P.s * P.u ^ 2) := by
  have hm_pr : ∀ q ∈ P.m.primeFactors, q.Prime := fun _ hq => Nat.prime_of_mem_primeFactors hq
  have hL1_pos : 0 < ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * f r) := Finset.prod_pos fun r hr => pow_pos (hm_pr r hr).pos _
  have hL2_ne : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ (f q - 1) ≠ 0 := fun q hq => pow_ne_zero _ (sigma_pos _ _ (pow_ne_zero _ (hm_pr q hq).ne_zero)).ne'
  have hL2_pos := Finset.prod_pos fun q hq => Nat.pos_of_ne_zero (hL2_ne q hq); have hR_pos : 0 < ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * f r) := Finset.prod_pos fun r hr => pow_pos (hm_pr r hr).pos _
  have hdvd : (∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * f r)) * (∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ (f q - 1)) ∣ ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * f r) := by
    refine (Nat.factorization_le_iff_dvd (mul_ne_zero hL1_pos.ne' hL2_pos.ne') hR_pos.ne').mp fun r => ?_
    rw [Nat.factorization_mul hL1_pos.ne' hL2_pos.ne', add_apply, factorization_prod_prime_pow hm_pr, factorization_prod_prime_pow hm_pr, Nat.factorization_prod hL2_ne, sum_apply,
      Finset.sum_congr rfl fun q _ => by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
    by_cases hr_m : r ∈ P.m.primeFactors
    · simp only [hr_m, ↓reduceIte]; have hr_n : r ∈ n.primeFactors := (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_of_mem hr_m; have hrp : r ≠ P.p := fun h => (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr_m)
      have hsum_le : ∑ q ∈ P.m.primeFactors, (f q - 1) * (σ 1 (q ^ (2 * P.m.factorization q))).factorization r ≤ ∑ q ∈ P.m.primeFactors, f r * (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := Finset.sum_le_sum fun q hq => by
        by_cases hval : (σ 1 (q ^ (2 * P.m.factorization q))).factorization r = 0
        · rw [hval, mul_zero, mul_zero]
        · have := hf_step q hq r hr_n (Nat.dvd_of_factorization_pos hval); exact Nat.mul_le_mul_right _ (by omega)
      rw [← Finset.mul_sum, params_sum_val_sigma_m P hrp] at hsum_le; have heq : (P.s * P.v ^ 2).factorization r * f r + f r * (P.s * P.u ^ 2).factorization r = 2 * P.m.factorization r * f r := by rw [params_val_split P r]; ring
      omega
    · simp only [hr_m, ↓reduceIte, zero_add]
      have hzero : ∑ q ∈ P.m.primeFactors, (f q - 1) * (σ 1 (q ^ (2 * P.m.factorization q))).factorization r = 0 := Finset.sum_eq_zero fun q hq => by
        by_cases hval : (σ 1 (q ^ (2 * P.m.factorization q))).factorization r = 0
        · rw [hval, mul_zero]
        · have hr_pr := Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hval); have hr_n := params_prime_dvd_sigma_mem P hq hr_pr (Nat.dvd_of_factorization_pos hval)
          have hrp := (Finset.mem_insert.mp ((omega_and_radical_eq_of_params n P).1 ▸ hr_n)).resolve_right hr_m; have hstep := hf_step q hq r hr_n (Nat.dvd_of_factorization_pos hval); rw [hrp, hf_p] at hstep; rw [show f q - 1 = 0 by omega, zero_mul]
      omega
  have hle_R := Nat.le_of_dvd hR_pos hdvd; set C := ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * (f r - 1) + (P.s * P.v ^ 2).factorization r); have hC_pos : 0 < C := Finset.prod_pos fun r hr => pow_pos (hm_pr r hr).pos _
  have hLHS_eq : C * (∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1))) = (∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * f r)) * (∏ q ∈ P.m.primeFactors, (q ^ (2 * P.m.factorization q)) ^ (f q - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r hr => ?_; rw [← pow_add, ← pow_mul, ← pow_add]; congr 1
    have hfr := hf_pos r hr; have heq : (P.s * P.v ^ 2).factorization r * f r = (P.s * P.v ^ 2).factorization r + (P.s * P.v ^ 2).factorization r * (f r - 1) := by (conv_lhs => rw [show f r = 1 + (f r - 1) by omega]); ring
    omega
  have hRHS_eq : ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * f r) = C * (P.s * P.u ^ 2) := by
    rw [← params_su2_prod P, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r hr => ?_; rw [← pow_add]; congr 1
    have hfr := hf_pos r hr; have hsp := params_val_split P r; have heq : 2 * P.m.factorization r * f r = 2 * P.m.factorization r * (f r - 1) + 2 * P.m.factorization r := by (conv_lhs => rw [show f r = (f r - 1) + 1 by omega]); ring
    omega
  have hbase_lt : ∀ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) < σ 1 (q ^ (2 * P.m.factorization q)) := fun q hq => by
    have hpos := (hm_pr q hq).factorization_pos_of_dvd (params_m_pos P).ne' (Nat.dvd_of_mem_primeFactors hq); rw [sigma_one_apply_prime_pow (hm_pr q hq), sum_range_succ]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * P.m.factorization q ≠ 0); rw [hm, sum_range_succ', pow_zero]; omega
  have hpow_le : ∀ q ∈ P.m.primeFactors, (q ^ (2 * P.m.factorization q)) ^ (f q - 1) ≤ σ 1 (q ^ (2 * P.m.factorization q)) ^ (f q - 1) := fun q hq => Nat.pow_le_pow_left (hbase_lt q hq).le _
  refine ⟨hdvd, Nat.le_of_mul_le_mul_left (by rw [hLHS_eq, ← hRHS_eq]; exact (Nat.mul_le_mul_left _ (Finset.prod_le_prod hpow_le)).trans hle_R) hC_pos,
    fun ⟨q₀, hq₀, hfq₀⟩ => Nat.lt_of_mul_lt_mul_left (show C * _ < C * (P.s * P.u ^ 2) by
      rw [hLHS_eq, ← hRHS_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (nat_prod_lt_prod_of_le_of_exists_lt (fun q hq => pow_pos (pow_pos (hm_pr q hq).pos _) _) hpow_le ⟨q₀, hq₀, Nat.pow_lt_pow_left (hbase_lt q₀ hq₀) (by omega)⟩) hL1_pos) hle_R)⟩

/-- **Non-Todd Euler part bound `D_non(s v²) < s u²` and half-Dris corollary**. -/
theorem non_todd_euler_part_lt_su2 {n : ℕ} (P : OddPerfectParams n) :
    let W := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ oddPart (P.p - 1) ≠ 1)
    let D_non := ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r
    D_non ≤ P.s * P.u ^ 2 ∧ (W.Nonempty → D_non < P.s * P.u ^ 2) ∧
    (∀ {r b : ℕ}, P.α = 1 → r.Prime → 1 ≤ b → (P.p + 1) / 2 = r ^ b → (2 : ZMod P.p) ^ oddPart (P.p - 1) ≠ 1 → P.v < P.u ∧ (P.v = 1 → P.p < P.m)) := by
  set u₀ := oddPart (P.p - 1); set W : Finset ℕ := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ u₀ ≠ 1); set f : ℕ → ℕ := fun q => if q = P.p then 0 else if q ∈ W then 2 else 1; have hp_not_m := (omega_and_radical_eq_of_params n P).2.1
  have hf_pos : ∀ q ∈ P.m.primeFactors, 1 ≤ f q := fun q hq => by have hqp : q ≠ P.p := fun h => hp_not_m (h ▸ hq); simp only [f, hqp, ↓reduceIte]; split_ifs <;> omega
  have hf_step : ∀ q ∈ P.m.primeFactors, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → f q ≤ 1 + f r := fun q hq r hr hdvd => by
    have hqp : q ≠ P.p := fun h => hp_not_m (h ▸ hq)
    by_cases hrp : r = P.p
    · subst hrp; have hqW : q ∉ W := fun h => (Finset.mem_filter.mp h).2 (non_euler_sigma_edge_power_residue (Nat.prime_of_mem_primeFactors hq) P.hp_prime (by have := P.hp4; omega) ⟨P.m.factorization q, by ring⟩ hdvd).2.2.1; simp only [f, hqp, hqW, ↓reduceIte]; omega
    · have := hf_pos r ((Finset.mem_insert.mp ((omega_and_radical_eq_of_params n P).1 ▸ hr)).resolve_left hrp); simp only [f, hqp, ↓reduceIte]; split_ifs <;> omega
  obtain ⟨_, hle, hlt⟩ := sigma_exact_forward_potential_dvd P f (by simp only [f, ↓reduceIte]) hf_pos hf_step
  have hD_eq : ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1)) = ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r := by
    rw [← Finset.prod_filter_mul_prod_filter_not P.m.primeFactors (fun r => r ∈ W), show P.m.primeFactors.filter (fun r => r ∈ W) = W by ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => Finset.filter_subset _ _ hx]
    have h1 : ∏ r ∈ W, r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1)) = ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r := Finset.prod_congr rfl fun r hr => by have hrp : r ≠ P.p := fun h => hp_not_m (h ▸ Finset.filter_subset _ _ hr); simp only [f, hrp, hr, ↓reduceIte, Nat.reduceSub, mul_one]
    have h2 : ∏ r ∈ P.m.primeFactors.filter (fun r => r ∉ W), r ^ ((P.s * P.v ^ 2).factorization r * (f r - 1)) = 1 := Finset.prod_eq_one fun r hr => by obtain ⟨hr_m, hrW⟩ := Finset.mem_filter.mp hr; have hrp : r ≠ P.p := fun h => hp_not_m (h ▸ hr_m); simp only [f, hrp, hrW, ↓reduceIte, Nat.sub_self, mul_zero, pow_zero]
    rw [h1, h2, mul_one]
  rw [hD_eq] at hle hlt
  refine ⟨hle, fun ⟨q, hq⟩ => hlt ⟨q, Finset.filter_subset _ _ hq, by have hqp : q ≠ P.p := fun h => hp_not_m (h ▸ Finset.filter_subset _ _ hq); simp only [f, hqp, hq, ↓reduceIte, le_refl]⟩, fun {r b} hα1 hr hb hrb h2u => ?_⟩
  have hsv2_eq : P.s * P.v ^ 2 = r ^ b := by have hsp := P.hsigma_p; rw [hα1, sigma_one_apply_prime_pow P.hp_prime, sum_range_succ, sum_range_one, pow_zero, pow_one, mul_assoc] at hsp; have := P.hp4; omega
  have hr_m : r ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow <| (hsv2_eq.symm ▸ dvd_pow_self r (by omega)).trans ⟨P.s * P.u ^ 2, by change (P.s * P.u * P.v) ^ 2 = _; ring⟩, (params_m_pos P).ne'⟩
  have hru : (r : ZMod P.p) ^ u₀ ≠ 1 := fun h1 => h2u <| by
    have h2r : (2 : ZMod P.p) * (r : ZMod P.p) ^ b = 1 := by have h := congrArg (fun x : ℕ => (x : ZMod P.p)) (show 2 * r ^ b = P.p + 1 by have := P.hp4; omega); push_cast at h; rwa [ZMod.natCast_self, zero_add] at h
    have hp : (2 : ZMod P.p) ^ u₀ * ((r : ZMod P.p) ^ u₀) ^ b = 1 := by rw [← pow_mul, mul_comm u₀ b, pow_mul, ← mul_pow, h2r, one_pow]
    rwa [h1, one_pow, mul_one] at hp
  have hrW : r ∈ W := Finset.mem_filter.mpr ⟨hr_m, hru⟩
  have hD_ge : P.s * P.v ^ 2 ≤ ∏ q ∈ W, q ^ (P.s * P.v ^ 2).factorization q := by
    have hdvd_D := Finset.dvd_prod_of_mem (fun q => q ^ (P.s * P.v ^ 2).factorization q) hrW; rw [show (P.s * P.v ^ 2).factorization r = b by rw [hsv2_eq, hr.factorization_pow, Finsupp.single_eq_same], ← hsv2_eq] at hdvd_D
    exact Nat.le_of_dvd (Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)).pos _) hdvd_D
  have hv2_lt : P.v ^ 2 < P.u ^ 2 := Nat.lt_of_mul_lt_mul_left <| lt_of_le_of_lt hD_ge <| hlt ⟨r, hr_m, by have hrp : r ≠ P.p := fun h => hp_not_m (h ▸ hr_m); simp only [f, hrp, hrW, ↓reduceIte, le_refl]⟩
  have hvu : P.v < P.u := by_contra fun h => by have := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2; omega
  refine ⟨hvu, fun hv1 => ?_⟩; have h2s : 2 * P.s = P.p + 1 := by have := P.hp4; rw [hv1, one_pow, mul_one] at hsv2_eq; omega
  calc P.p < P.p + 1 := Nat.lt_succ_self P.p
    _ = 2 * P.s := h2s.symm
    _ ≤ P.u * P.s := Nat.mul_le_mul_right P.s (by omega)
    _ = P.m := by change P.u * P.s = P.s * P.u * P.v; rw [hv1]; ring

/-! ### Block 2: Exact Backward Potential Divisibility & Pure-`u` Preimage Bound -/

private theorem prod_pow_eq_layer_cake {S : Finset ℕ} {a g : ℕ → ℕ} {M : ℕ} (hg : ∀ q ∈ S, g q ≤ M) :
    ∏ q ∈ S, a q ^ g q = ∏ k ∈ range M, ∏ q ∈ S.filter (fun q => k + 1 ≤ g q), a q := by
  rw [Finset.prod_congr rfl fun k _ => Finset.prod_filter _ _, Finset.prod_comm]
  exact (Finset.prod_congr rfl fun q hq => by rw [← Finset.prod_filter, show (range M).filter (fun k => k + 1 ≤ g q) = range (g q) by ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hg q hq; omega, Finset.prod_const, Finset.card_range]).symm

/-- **Exact backward potential divisibility** and layer-cake upper bound. -/
theorem sigma_exact_backward_potential_dvd {n : ℕ} (P : OddPerfectParams n) (g : ℕ → ℕ)
    (hg_step : ∀ q ∈ P.m.primeFactors, ∀ r ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → g r ≤ 1 + g q) :
    ((P.p ^ (∑ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)) * (∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.u ^ 2).factorization r * (g r - 1))) ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ (g q)) ∧
    (∀ M : ℕ, 1 ≤ M → (∀ q ∈ P.m.primeFactors, g q ≤ M) → P.p ^ (∑ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) < 2 ^ M * (P.s * P.u ^ 2) * ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * g r)) := by
  have hm_pr : ∀ q ∈ P.m.primeFactors, q.Prime := fun _ hq => Nat.prime_of_mem_primeFactors hq; have hp_not_m := (omega_and_radical_eq_of_params n P).2.1
  set Vp := ∑ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p; set L2 := ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.u ^ 2).factorization r * (g r - 1))
  have hL2_pos : 0 < L2 := Finset.prod_pos fun r hr => pow_pos (hm_pr r hr).pos _
  have hR_ne : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ g q ≠ 0 := fun q hq => pow_ne_zero _ (sigma_pos _ _ (pow_ne_zero _ (hm_pr q hq).ne_zero)).ne'
  have hR_pos := Finset.prod_pos fun q hq => Nat.pos_of_ne_zero (hR_ne q hq)
  have hdvd : P.p ^ Vp * L2 ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ g q := by
    refine (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero Vp P.hp_prime.ne_zero) hL2_pos.ne') hR_pos.ne').mp fun r => ?_
    rw [Nat.factorization_mul (pow_ne_zero Vp P.hp_prime.ne_zero) hL2_pos.ne', add_apply, P.hp_prime.factorization_pow, factorization_prod_prime_pow hm_pr, Nat.factorization_prod hR_ne, sum_apply,
      Finset.sum_congr rfl fun q _ => by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
    by_cases hrp : r = P.p
    · subst hrp; rw [Finsupp.single_eq_same]; simp only [hp_not_m, ↓reduceIte, add_zero]; exact le_rfl
    · rw [Finsupp.single_eq_of_ne hrp, zero_add]
      by_cases hr_m : r ∈ P.m.primeFactors
      · simp only [hr_m, ↓reduceIte]
        have hle : ∑ q ∈ P.m.primeFactors, (g r - 1) * (σ 1 (q ^ (2 * P.m.factorization q))).factorization r ≤ ∑ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := Finset.sum_le_sum fun q hq => by
          by_cases hval : (σ 1 (q ^ (2 * P.m.factorization q))).factorization r = 0
          · rw [hval, mul_zero, mul_zero]
          · have := hg_step q hq r hr_m (Nat.dvd_of_factorization_pos hval); exact Nat.mul_le_mul_right _ (by omega)
        rwa [← Finset.mul_sum, params_sum_val_sigma_m P hrp, mul_comm] at hle
      · simp only [hr_m, ↓reduceIte]; exact Nat.zero_le _
  refine ⟨hdvd, fun M hM hgM => ?_⟩
  have hlayer_lt : ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ g q < 2 ^ M * ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q * g q) := by
    rw [prod_pow_eq_layer_cake hgM]
    have hlt := nat_prod_lt_prod_of_le_of_exists_lt (s := range M) (fun k _ => Finset.prod_pos fun q hq => sigma_pos _ _ (pow_ne_zero _ (hm_pr q (Finset.filter_subset _ _ hq)).ne_zero))
      (fun k _ => (sigma_subset_lt_two_mul P (Finset.filter_subset (fun q => k + 1 ≤ g q) P.m.primeFactors)).le) ⟨0, Finset.mem_range.mpr (by omega), sigma_subset_lt_two_mul P (Finset.filter_subset (fun q => 0 + 1 ≤ g q) P.m.primeFactors)⟩
    have hlc := prod_pow_eq_layer_cake (a := fun q => q ^ (2 * P.m.factorization q)) hgM; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hlc] at hlt
    exact lt_of_lt_of_eq hlt (congrArg _ (Finset.prod_congr rfl fun q _ => (pow_mul q _ _).symm))
  have hexp_le : ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r * g r) ≤ L2 * ((P.s * P.u ^ 2) * ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * g r)) := by
    rw [← params_su2_prod P, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_le_prod fun r hr => ?_; rw [← pow_add, ← pow_add]; refine Nat.pow_le_pow_right (hm_pr r hr).pos ?_; have hsp := params_val_split P r
    by_cases hg0 : g r = 0
    · rw [hg0]; omega
    · have h1 : (P.s * P.u ^ 2).factorization r * (g r - 1) + (P.s * P.u ^ 2).factorization r = (P.s * P.u ^ 2).factorization r * g r := by (conv_rhs => rw [show g r = (g r - 1) + 1 by omega]); ring
      have h2 : 2 * P.m.factorization r * g r = (P.s * P.v ^ 2).factorization r * g r + (P.s * P.u ^ 2).factorization r * g r := by rw [hsp]; ring
      omega
  exact Nat.lt_of_mul_lt_mul_right (show P.p ^ Vp * L2 < _ * L2 by
    calc P.p ^ Vp * L2 ≤ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ^ g q := Nat.le_of_dvd hR_pos hdvd
      _ < 2 ^ M * ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q * g q) := hlayer_lt
      _ ≤ 2 ^ M * (L2 * ((P.s * P.u ^ 2) * ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * g r))) := Nat.mul_le_mul_left _ hexp_le
      _ = (2 ^ M * (P.s * P.u ^ 2) * ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * g r)) * L2 := by ring)

/-- **Pure-`u` preimage bound**: `P.p ^ V(U₀) < 2 * (P.s * P.u ^ 2)` for `U₀ := {q ∈ P.m.primeFactors | ¬ q ∣ P.s * P.v ^ 2}`. -/
theorem pure_u_preimages_val_bound {n : ℕ} (P : OddPerfectParams n) :
    let U₀ := P.m.primeFactors.filter (fun q => ¬ q ∣ P.s * P.v ^ 2)
    P.p ^ (∑ q ∈ U₀, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) < 2 * (P.s * P.u ^ 2) := by
  set U₀ := P.m.primeFactors.filter (fun q => ¬ q ∣ P.s * P.v ^ 2); set g : ℕ → ℕ := fun q => if q ∈ U₀ then 1 else 0
  have hbound := (sigma_exact_backward_potential_dvd P g (fun _ _ _ _ _ => by simp only [g]; split_ifs <;> omega)).2 1 le_rfl (fun _ _ => by simp only [g]; split_ifs <;> omega)
  have hsum : ∑ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = ∑ q ∈ U₀, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    rw [Finset.sum_congr rfl (show ∀ q ∈ P.m.primeFactors, g q * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = if q ∈ U₀ then (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p else 0 from fun q _ => by simp only [g]; split_ifs <;> simp only [one_mul, zero_mul]), ← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => Finset.filter_subset _ _ hx
  have hprod1 : ∏ r ∈ P.m.primeFactors, r ^ ((P.s * P.v ^ 2).factorization r * g r) = 1 := Finset.prod_eq_one fun r _ => by
    by_cases hr : r ∈ U₀
    · rw [Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hr).2, zero_mul, pow_zero]
    · simp only [g, hr, ↓reduceIte, mul_zero, pow_zero]
  rwa [hsum, hprod1, pow_one, mul_one] at hbound

/-! ### Block 3: `2`-Sylow Projection `π₂` & Universal `91.67%` (`11/12`) Escape Bridge -/

private theorem orderOf_eq_of_mul_eq_one {M : Type*} [CommMonoid M] {x y : M} (h : x * y = 1) : orderOf x = orderOf y := by
  have hdvd : ∀ a b : M, a * b = 1 → orderOf a ∣ orderOf b := fun a b hab => orderOf_dvd_of_pow_eq_one (by calc a ^ orderOf b = a ^ orderOf b * 1 := (mul_one _).symm
    _ = a ^ orderOf b * b ^ orderOf b := by rw [pow_orderOf_eq_one]
    _ = 1 := by rw [← mul_pow, hab, one_pow])
  exact Nat.dvd_antisymm (hdvd x y h) (hdvd y x (mul_comm x y ▸ h))
private theorem exists_mem_orderOf_dvd_prod_two_group {ι M : Type*} [CommMonoid M] {s : Finset ι} {f : ι → M} {t : ℕ}
    (hf : ∀ i ∈ s, orderOf (f i) ∣ 2 ^ t) (hne : ∏ i ∈ s, f i ≠ 1) : ∃ i ∈ s, orderOf (∏ j ∈ s, f j) ∣ orderOf (f i) := by
  have hz_dvd : orderOf (∏ i ∈ s, f i) ∣ 2 ^ t := orderOf_dvd_of_pow_eq_one <| by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i hi => orderOf_dvd_iff_pow_eq_one.mp (hf i hi)
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hz_dvd; have ha1 : 1 ≤ a := by_contra fun h0 => hne <| orderOf_eq_one_iff.mp (by rw [ha, show a = 0 by omega, pow_zero])
  by_contra hall; push Not at hall
  have hpow : (∏ i ∈ s, f i) ^ (2 ^ (a - 1)) = 1 := by
    rw [← Finset.prod_pow]; refine Finset.prod_eq_one fun i hi => orderOf_dvd_iff_pow_eq_one.mp ?_
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hf i hi); have hba : b < a := by_contra fun hge => hall i hi (by rw [ha, hb]; exact Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hge))
    rw [hb]; exact Nat.pow_dvd_pow 2 (by omega)
  have hle := Nat.le_of_dvd (pow_pos two_pos _) (ha ▸ orderOf_dvd_of_pow_eq_one hpow); have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a - 1 < a); omega

/-- **`2`-Sylow projection `π₂` and universal `91.67%` (`11/12`) escape bridge**. -/
theorem euler_two_sylow_projection_and_91pct_escape_bridge {n : ℕ} (P : OddPerfectParams n) :
    let u := oddPart (P.p - 1); let k := (P.α + 1) / 2; let A := σ 1 (P.p ^ (k - 1)); let B := (P.p ^ k + 1) / 2
    let W := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ u ≠ 1)
    ((A : ZMod P.p) ^ u = 1 ∧ (2 : ZMod P.p) ^ u * (B : ZMod P.p) ^ u = 1) ∧
    ((2 : ZMod P.p) ^ u ≠ 1 →
      (∃ r₀ ∈ B.primeFactors, r₀ ∈ P.m.primeFactors ∧ (r₀ : ZMod P.p) ^ u ≠ 1 ∧ ¬ sigmaEdge n r₀ P.p ∧ orderOf ((2 : ZMod P.p) ^ u) ∣ orderOf (((r₀ : ZMod P.p) ^ u) ^ B.factorization r₀)) ∧
      (3 ≤ ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r ∧ ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r < P.s * P.u ^ 2) ∧
      (∀ j : ℕ, 1 ≤ j → 2 ^ j ∣ orderOf ((2 : ZMod P.p) ^ u) → ∃ w ∈ P.m.primeFactors, ∃ q ∈ P.m.primeFactors, sigmaEdge n w q ∧ 2 ^ j ∣ orderOf ((w : ZMod P.p) ^ u) ∧ ¬ (2 ^ j ∣ orderOf ((q : ZMod P.p) ^ u)))) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set u := oddPart (P.p - 1); set k := (P.α + 1) / 2; set A := σ 1 (P.p ^ (k - 1)); set B := (P.p ^ k + 1) / 2
  set W : Finset ℕ := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ u ≠ 1); have hk1 : 1 ≤ k := by have := P.hα4; omega
  have hpk_mod4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; rfl
  have h2B : 2 * B = P.p ^ k + 1 := (by omega); have hB_odd : B % 2 = 1 := (by omega); have hB_pos : 0 < B := (by omega)
  have h2Bu : (2 : ZMod P.p) ^ u * (B : ZMod P.p) ^ u = 1 := by
    have h2B_z : (2 : ZMod P.p) * (B : ZMod P.p) = 1 := by have h := congrArg (fun x : ℕ => (x : ZMod P.p)) h2B; push_cast at h; rwa [ZMod.natCast_self, zero_pow (Nat.ne_of_gt hk1), zero_add] at h
    rw [← mul_pow, h2B_z, one_pow]
  have hAB_eq : A * B = P.s * P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * (P.s * P.v ^ 2) := by calc 2 * (A * B) = A * (2 * B) := by ring
      _ = σ 1 (P.p ^ P.α) := by rw [h2B, ← params_euler_split P]
      _ = 2 * (P.s * P.v ^ 2) := by rw [P.hsigma_p]; ring
    omega
  refine ⟨⟨by rw [sigma_prime_pow_zmod_one P.hp_prime, one_pow], h2Bu⟩, fun h2u => ?_⟩
  have hBu_ne1 : (B : ZMod P.p) ^ u ≠ 1 := fun h1 => h2u (by rwa [h1, mul_one] at h2Bu)
  have hBu_prod : (B : ZMod P.p) ^ u = ∏ r ∈ B.primeFactors, ((r : ZMod P.p) ^ u) ^ B.factorization r := by
    (conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hB_pos.ne']); push_cast; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ => by rw [← pow_mul, mul_comm, pow_mul]
  set t := (P.p - 1).factorization 2
  have h2t_dvd : ∀ r ∈ B.primeFactors, orderOf (((r : ZMod P.p) ^ u) ^ B.factorization r) ∣ 2 ^ t := fun r hr => by
    have hrp : r ≠ P.p := by rintro rfl; exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (Nat.ne_of_gt hk1))).mp ((Nat.dvd_of_mem_primeFactors hr).trans ⟨2, by rw [← h2B]; ring⟩))
    have hr0 : (r : ZMod P.p) ≠ 0 := fun h0 => hrp ((Nat.prime_dvd_prime_iff_eq P.hp_prime (Nat.prime_of_mem_primeFactors hr)).mp ((ZMod.natCast_eq_zero_iff r P.p).mp h0)).symm
    exact orderOf_dvd_of_pow_eq_one (by calc (((r : ZMod P.p) ^ u) ^ B.factorization r) ^ (2 ^ t) = ((r : ZMod P.p) ^ (2 ^ t * u)) ^ B.factorization r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = 1 := by rw [two_pow_mul_oddPart, ZMod.pow_card_sub_one_eq_one hr0, one_pow])
  obtain ⟨r₀, hr₀B, hord_r₀⟩ := exists_mem_orderOf_dvd_prod_two_group h2t_dvd (hBu_prod ▸ hBu_ne1); rw [← hBu_prod, ← orderOf_eq_of_mul_eq_one h2Bu] at hord_r₀
  have hr₀_pr := Nat.prime_of_mem_primeFactors hr₀B; have hr₀_dvd_sv2 : r₀ ∣ P.s * P.v ^ 2 := (Nat.dvd_of_mem_primeFactors hr₀B).trans ⟨A, by rw [← hAB_eq]; ring⟩
  have hr₀_m : r₀ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr₀_pr, hr₀_pr.dvd_of_dvd_pow <| hr₀_dvd_sv2.trans ⟨P.s * P.u ^ 2, by change (P.s * P.u * P.v) ^ 2 = _; ring⟩, (params_m_pos P).ne'⟩
  have hr₀_u : (r₀ : ZMod P.p) ^ u ≠ 1 := fun h1 => by rw [h1, one_pow, orderOf_one] at hord_r₀; exact h2u (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_r₀))
  have hr₀_no_edge : ¬ sigmaEdge n r₀ P.p := fun hedge => hr₀_u <| (non_euler_sigma_edge_power_residue hr₀_pr P.hp_prime (by have := P.hp4; omega) ⟨P.m.factorization r₀, by have := params_val_n_eq_two_m P hr₀_m; omega⟩ hedge.2.2).2.2.1
  have hr₀W : r₀ ∈ W := Finset.mem_filter.mpr ⟨hr₀_m, hr₀_u⟩
  have hD_ge3 : 3 ≤ ∏ r ∈ W, r ^ (P.s * P.v ^ 2).factorization r := by
    have hr₀_ne2 : r₀ ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hr₀B; omega
    have hv1 := hr₀_pr.factorization_pos_of_dvd (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')) hr₀_dvd_sv2
    exact (by have := hr₀_pr.two_le; omega : 3 ≤ r₀).trans ((Nat.le_self_pow (by omega : (P.s * P.v ^ 2).factorization r₀ ≠ 0) r₀).trans <|
      Nat.le_of_dvd (Finset.prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hr)).pos _) (Finset.dvd_prod_of_mem (fun r => r ^ (P.s * P.v ^ 2).factorization r) hr₀W))
  refine ⟨⟨r₀, hr₀B, hr₀_m, hr₀_u, hr₀_no_edge, hord_r₀⟩, ⟨hD_ge3, (non_todd_euler_part_lt_su2 P).2.1 ⟨r₀, hr₀W⟩⟩, fun j hj h2j => ?_⟩
  set C : Finset ℕ := P.m.primeFactors.filter (fun w : ℕ => 2 ^ j ∣ orderOf ((w : ZMod P.p) ^ u))
  have hCsub : C ⊆ n.primeFactors := fun x hx => (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_of_mem (Finset.filter_subset _ _ hx)
  have hr₀C : r₀ ∈ C := Finset.mem_filter.mpr ⟨hr₀_m, h2j.trans (hord_r₀.trans <| orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]))⟩
  have hCneq : C ≠ n.primeFactors := fun hEq => (omega_and_radical_eq_of_params n P).2.1 <| Finset.filter_subset _ _ (hEq.symm ▸ (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_self _ _)
  obtain ⟨w, hwC, q, hq_n, hqNotC, hedge⟩ : ∃ w ∈ C, ∃ q ∈ n.primeFactors, q ∉ C ∧ sigmaEdge n w q := by_contra fun h => by
    push Not at h; exact hCneq (closed_eq_primeFactors (params_n_pos P).ne' (params_sigma_n P) hCsub ⟨r₀, hr₀C⟩ fun w hw q hq hdvd => by_contra fun hqC => h w hw q hq hqC ⟨hCsub hw, hq, hdvd⟩)
  obtain ⟨hw_m, hw_ord⟩ := Finset.mem_filter.mp hwC
  have hqp : q ≠ P.p := by
    rintro rfl; have h1 := (non_euler_sigma_edge_power_residue (Nat.prime_of_mem_primeFactors hw_m) P.hp_prime (by have := P.hp4; omega) ⟨P.m.factorization w, by have := params_val_n_eq_two_m P hw_m; omega⟩ hedge.2.2).2.2.1
    rw [h1, orderOf_one] at hw_ord; have := Nat.le_of_dvd one_pos hw_ord; have := Nat.le_self_pow (by omega : j ≠ 0) 2; omega
  have hq_m := (Finset.mem_insert.mp ((omega_and_radical_eq_of_params n P).1 ▸ hq_n)).resolve_left hqp
  exact ⟨w, hw_m, q, hq_m, hedge, hw_ord, fun hq_ord => hqNotC (Finset.mem_filter.mpr ⟨hq_m, hq_ord⟩)⟩

/-! ### Block 4: Burde Row Conservation & Global Cohomology (`V₃ = ∅`) -/

/-- Burde symbol `((a q * a r + b q * b r) / q)`, equal to `legendreSym q` whenever `q.Prime`. -/
@[expose] def burdeSym (a b : ℕ → ℕ) (q r : ℕ) : ℤ := jacobiSym ((a q * a r + b q * b r : ℕ) : ℤ) q
theorem burdeSym_eq_legendreSym (a b : ℕ → ℕ) {q r : ℕ} [Fact q.Prime] : burdeSym a b q r = legendreSym q ((a q * a r + b q * b r : ℕ) : ℤ) := (jacobiSym.legendreSym.to_jacobiSym _ _).symm
private theorem neg_one_ne_one_zmod' {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp <| by rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact (congrArg (· + 1) h.symm).trans (neg_add_cancel 1)))
private theorem mul_pm_one {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
private theorem int_eq_one_of_pm_one_zmod {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {x : ℤ} (hx : x = 1 ∨ x = -1) (h : (x : ZMod q) = 1) : x = 1 := by
  rcases hx with rfl | rfl <;> first | rfl | (rw [Int.cast_neg, Int.cast_one] at h; exact absurd h (neg_one_ne_one_zmod' hq2))
private theorem prod_pm_one {ι : Type*} {s : Finset ι} {f : ι → ℤ} (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) : ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 := Finset.prod_induction f (fun z => z = 1 ∨ z = -1) (fun _ _ => mul_pm_one) (Or.inl rfl) hf
private theorem pow_pm_one {x : ℤ} (hx : x = 1 ∨ x = -1) (k : ℕ) : x ^ k = 1 ∨ x ^ k = -1 := by induction k with | zero => exact Or.inl (pow_zero x) | succ k ih => rw [pow_succ]; exact mul_pm_one ih hx
private theorem quarticSym_pm_one (q a : ℕ) : quarticSym q a = 1 ∨ quarticSym q a = -1 := by unfold quarticSym; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
private theorem quarticSym_branch_B_five_mod_eight' {p α r : ℕ} [Fact r.Prime] (hp : p.Prime) (hp4 : p % 4 = 1) (hα : α % 4 = 1) (hr8 : r % 8 = 5) (hrB : r ∣ p ^ ((α + 1) / 2) + 1) : quarticSym r p = -1 := by
  have hr : r.Prime := Fact.out; have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hsig : r ∣ σ 1 (p ^ α) := by set k := (α + 1) / 2; rw [show σ 1 (p ^ α) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) by rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, show α + 1 = 2 * k by omega, sum_range_mul_eq, show k - 1 + 1 = k by omega, mul_comm]; congr 1; rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]]; exact dvd_mul_of_dvd_right hrB _
  have hno := ((euler_sigma_edge_power_residue hp hp4 hα hr (by omega) hsig).2.2.2.2 hrB).2.2
  have ht2 : (r - 1).factorization 2 = 2 := by have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp (⟨(r - 1) / 4, by omega⟩ : 2 ^ 2 ∣ r - 1); have : ¬ (3 ≤ (r - 1).factorization 2) := fun h3 => (by have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mpr h3; omega); omega
  rw [ht2, show (2 : ℕ) ^ 2 = 4 by decide] at hno; unfold quarticSym; split_ifs with h
  · exact absurd ((quarticSym_eq_one_iff_exists_pow_four (by omega) fun h0 => hr.not_dvd_one ((Nat.dvd_add_right (((ZMod.natCast_eq_zero_iff p r).mp h0).trans (dvd_pow_self p (by omega)))).mp hrB)).mp (by unfold quarticSym; simp only [h, ↓reduceIte])) hno
  · rfl
private theorem mod_four_eq_one_of_primeFactors {M : ℕ} (hM : M ≠ 0) (h1 : ∀ r ∈ M.primeFactors, r % 4 = 1) : M % 4 = 1 := by
  have hmod : ((M % 4 : ℕ) : ZMod 4) = 1 := by rw [ZMod.natCast_mod]; (conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hM]); push_cast; exact Finset.prod_eq_one fun r hr => by rw [← ZMod.natCast_mod, h1 r hr, Nat.cast_one, one_pow]
  have hlt := Nat.mod_lt M (by decide : 0 < 4); interval_cases M % 4 <;> first | rfl | exact absurd hmod (by decide)

/-- **Burde row conservation** for every non-Euler `q ∈ V₁`. -/
theorem sigma_burde_row_conservation {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (a b : ℕ → ℕ)
    (hab : ∀ q ∈ n.primeFactors.filter (· % 4 = 1), q = a q ^ 2 + b q ^ 2 ∧ Odd (a q) ∧ Even (b q))
    {q : ℕ} (hq : q ∈ n.primeFactors.filter (· % 4 = 1)) (hqp : q ≠ P.p) :
    let V₁ := n.primeFactors.filter (· % 4 = 1); let V₃ := n.primeFactors.filter (· % 4 = 3)
    haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)⟩
    (∏ r ∈ V₁.erase q, legendreSym q ((a q * a r + b q * b r : ℕ) : ℤ) ^ (σ 1 (q ^ n.factorization q)).factorization r) * (∏ w ∈ V₃, quarticSym q w ^ (σ 1 (q ^ n.factorization q)).factorization w) = 1 := by
  set V₁ := n.primeFactors.filter (· % 4 = 1); set V₃ := n.primeFactors.filter (· % 4 = 3); have hq_n := Finset.filter_subset _ _ hq; have hq_pr := Nat.prime_of_mem_primeFactors hq_n; have hq4 := (Finset.mem_filter.mp hq).2; have : Fact q.Prime := ⟨hq_pr⟩
  have hq_m := (Finset.mem_insert.mp ((omega_and_radical_eq_of_params n P).1 ▸ hq_n)).resolve_left hqp; have hval_q := params_val_n_eq_two_m P hq_m; set S := σ 1 (q ^ n.factorization q); have hS_ne0 : S ≠ 0 := (sigma_pos _ _ (pow_ne_zero _ hq_pr.ne_zero)).ne'
  have hdisj : Disjoint (V₁.erase q) V₃ := Finset.disjoint_left.mpr fun x hx1 hx3 => by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).2; have := (Finset.mem_filter.mp hx3).2; omega
  have hS_sub : S.primeFactors ⊆ V₁.erase q ∪ V₃ := fun x hx => by
    have hx_pr := Nat.prime_of_mem_primeFactors hx; have hx_n := params_prime_dvd_sigma_mem P hq_m hx_pr (by have h := Nat.dvd_of_mem_primeFactors hx; rwa [show S = σ 1 (q ^ n.factorization q) from rfl, hval_q] at h)
    have hxq : x ≠ q := by rintro rfl; have h1 := (hq_pr.dvd_iff_one_le_factorization hS_ne0).mp (Nat.dvd_of_mem_primeFactors hx); rw [valuation_sigma_self_pow hq_pr] at h1; omega
    have hx2 : x ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hx_n))
    rcases (by obtain ⟨m, hm⟩ := hx_pr.odd_of_ne_two hx2; omega : x % 4 = 1 ∨ x % 4 = 3) with h1 | h3
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxq, Finset.mem_filter.mpr ⟨hx_n, h1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_n, h3⟩)
  have hS_fac : S = (∏ r ∈ V₁.erase q, r ^ S.factorization r) * (∏ w ∈ V₃, w ^ S.factorization w) := by rw [← Finset.prod_union hdisj]; exact (prod_pow_factorization_eq_of_subset hS_ne0 hS_sub).symm
  have hx_cast : ∀ x ∈ n.primeFactors, x ≠ q → ((x : ZMod q) ^ ((q - 1) / 4)) ^ S.factorization x = ((quarticSym q x ^ S.factorization x : ℤ) : ZMod q) := fun x hx_n hxq => by
    by_cases hv : S.factorization x = 0
    · rw [hv, pow_zero, pow_zero, Int.cast_one]
    · have hx_pr := Nat.prime_of_mem_primeFactors hx_n; have : Fact x.Prime := ⟨hx_pr⟩; have hx2 : x ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hx_n))
      have hleg_xq := legendreSym_eq_one_of_dvd_sigma_even (r := x) hq_pr hxq.symm (by have h := Nat.dvd_of_factorization_pos hv; rwa [show S = σ 1 (q ^ n.factorization q) from rfl, hval_q] at h)
      rw [Int.cast_pow, quarticSym_cast hq4 (by rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := x) hq4 hx2, hleg_xq])]
  have hZ : (((∏ r ∈ V₁.erase q, quarticSym q r ^ S.factorization r) * (∏ w ∈ V₃, quarticSym q w ^ S.factorization w) : ℤ) : ZMod q) = 1 := by
    have h1 : (S : ZMod q) ^ ((q - 1) / 4) = 1 := by rw [sigma_prime_pow_zmod_one hq_pr, one_pow]
    rw [hS_fac] at h1; push_cast at h1 ⊢; rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at h1
    have hc1 : ∏ r ∈ V₁.erase q, ((r : ZMod q) ^ S.factorization r) ^ ((q - 1) / 4) = ∏ r ∈ V₁.erase q, ((quarticSym q r : ZMod q) ^ S.factorization r) := Finset.prod_congr rfl fun r hr => by rw [← pow_mul, mul_comm, pow_mul, hx_cast r (Finset.filter_subset _ _ (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr), Int.cast_pow]
    have hc2 : ∏ w ∈ V₃, ((w : ZMod q) ^ S.factorization w) ^ ((q - 1) / 4) = ∏ w ∈ V₃, ((quarticSym q w : ZMod q) ^ S.factorization w) := Finset.prod_congr rfl fun w hw => by have hw4 := (Finset.mem_filter.mp hw).2; rw [← pow_mul, mul_comm, pow_mul, hx_cast w (Finset.filter_subset _ _ hw) (by omega), Int.cast_pow]
    rwa [hc1, hc2] at h1
  have hQ_eq1 : (∏ r ∈ V₁.erase q, quarticSym q r ^ S.factorization r) * (∏ w ∈ V₃, quarticSym q w ^ S.factorization w) = 1 := int_eq_one_of_pm_one_zmod (by omega) (mul_pm_one (prod_pm_one fun r _ => pow_pm_one (quarticSym_pm_one q r) _) (prod_pm_one fun w _ => pow_pm_one (quarticSym_pm_one q w) _)) hZ
  rw [← hQ_eq1]; congr 1; refine Finset.prod_congr rfl fun r hr => ?_
  by_cases hv : S.factorization r = 0
  · rw [hv, pow_zero, pow_zero]
  · have hr_V1 := Finset.mem_of_mem_erase hr; have hrq := Finset.ne_of_mem_erase hr; have hr_pr := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hr_V1); have hr4 := (Finset.mem_filter.mp hr_V1).2; have : Fact r.Prime := ⟨hr_pr⟩
    have hr_dvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by have h := Nat.dvd_of_factorization_pos hv; rwa [show S = σ 1 (q ^ n.factorization q) from rfl, hval_q] at h
    have hq_rq : quarticSym r q = 1 := (quarticSym_eq_one_iff_exists_pow_four hr4 fun h0 => hrq.symm ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp ((ZMod.natCast_eq_zero_iff q r).mp h0)).symm).mpr <| by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (non_euler_sigma_edge_power_residue hq_pr hr_pr (by omega) ⟨P.m.factorization q, by ring⟩ hr_dvd).2.2.2 2
    obtain ⟨hq_sq, haq, hbq⟩ := hab q hq; obtain ⟨hr_sq, har, hbr⟩ := hab r hr_V1
    have hB := (burde_biquadratic_reciprocity hrq.symm hq4 hr4 (legendreSym_eq_one_of_dvd_sigma_even (r := r) hq_pr hrq.symm hr_dvd) hq_sq haq hbq hr_sq har hbr).2; rw [hq_rq, one_mul] at hB; rw [hB]

/-- **Global Burde cohomology under `V₃ = ∅`**: forces `P.p % 8 = 1`, `P.α % 8 = 1`, global product law,
and an odd-valuation Euler edge with Burde symbol `-1` whenever `P.p % 16 = 9 ∧ quarticSym P.p 2 = 1`. -/
theorem sigma_burde_global_cohomology_of_V3_empty {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (a b : ℕ → ℕ)
    (hab : ∀ q ∈ n.primeFactors.filter (· % 4 = 1), q = a q ^ 2 + b q ^ 2 ∧ Odd (a q) ∧ Even (b q))
    (hV3 : n.primeFactors.filter (· % 4 = 3) = ∅) :
    let V₁ := n.primeFactors.filter (· % 4 = 1); haveI : Fact P.p.Prime := ⟨P.hp_prime⟩
    P.p % 8 = 1 ∧ P.α % 8 = 1 ∧
    (∏ q ∈ V₁, ∏ r ∈ V₁.erase q, burdeSym a b q r ^ (σ 1 (q ^ n.factorization q)).factorization r = quarticSym P.p 2 * (-1 : ℤ) ^ (∑ r ∈ V₁.filter (fun r => r % 8 = 5 ∧ r ∣ P.p ^ ((P.α + 1) / 2) + 1), (σ 1 (P.p ^ P.α)).factorization r)) ∧
    (P.p % 16 = 9 → quarticSym P.p 2 = 1 → ∃ r ∈ V₁.erase P.p, Odd ((σ 1 (P.p ^ P.α)).factorization r) ∧ legendreSym P.p ((a P.p * a r + b P.p * b r : ℕ) : ℤ) = -1) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set V₁ := n.primeFactors.filter (· % 4 = 1); set k := (P.α + 1) / 2; set M := (P.p ^ k + 1) / 2
  have hV1_eq : V₁ = n.primeFactors := Finset.Subset.antisymm (Finset.filter_subset _ _) fun x hx => by
    have hx_pr := Nat.prime_of_mem_primeFactors hx; have hx2 : x ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hx))
    rcases (by obtain ⟨m, hm⟩ := hx_pr.odd_of_ne_two hx2; omega : x % 4 = 1 ∨ x % 4 = 3) with h1 | h3
    · exact Finset.mem_filter.mpr ⟨hx, h1⟩
    · exact absurd (Finset.mem_filter.mpr ⟨hx, h3⟩) (by rw [hV3]; exact Finset.notMem_empty x)
  have hall4 : ∀ x ∈ n.primeFactors, x % 4 = 1 := fun x hx => (Finset.mem_filter.mp (show x ∈ V₁ by rwa [hV1_eq])).2
  have hp_mem : P.p ∈ V₁ := hV1_eq.symm ▸ (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_self _ _; have hpk_mod4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; rfl
  have h2M : 2 * M = P.p ^ k + 1 := by omega
  have hM_dvd_sv2 : M ∣ P.s * P.v ^ 2 := ⟨σ 1 (P.p ^ (k - 1)), by
    have h2 : 2 * (P.s * P.v ^ 2) = 2 * (M * σ 1 (P.p ^ (k - 1))) := by calc 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]; ring
      _ = σ 1 (P.p ^ (k - 1)) * (2 * M) := by rw [params_euler_split P, ← h2M]
      _ = 2 * (M * σ 1 (P.p ^ (k - 1))) := by ring
    omega⟩
  have hsv2_sub : (P.s * P.v ^ 2).primeFactors ⊆ V₁.erase P.p := fun r hr => by
    have hr_pr := Nat.prime_of_mem_primeFactors hr; have hr_m : r ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_pr.dvd_of_dvd_pow <| (Nat.dvd_of_mem_primeFactors hr).trans ⟨P.s * P.u ^ 2, by change (P.s * P.u * P.v) ^ 2 = _; ring⟩, (params_m_pos P).ne'⟩
    exact Finset.mem_erase.mpr ⟨fun h => (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr_m), hV1_eq.symm ▸ (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_of_mem hr_m⟩
  have hM_sub : M.primeFactors ⊆ V₁.erase P.p := (Nat.primeFactors_mono hM_dvd_sv2 (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'))).trans hsv2_sub
  have hM_mod4 : M % 4 = 1 := mod_four_eq_one_of_primeFactors (by omega) fun r hr => hall4 r (hV1_eq ▸ Finset.mem_of_mem_erase (hM_sub hr))
  have hp8 : P.p % 8 = 1 := by
    by_contra hne; have hp85 : P.p % 8 = 5 := (by have := P.hp4; omega); obtain ⟨m, hm⟩ : Odd k := ⟨(P.α - 1) / 4, by have := P.hα4; omega⟩
    have hpk8 : P.p ^ k % 8 = 5 := by have hp28 : P.p ^ 2 % 8 = 1 := (by rw [Nat.pow_mod, hp85]); rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp28, hp85]; norm_num
    omega
  have hα8 : P.α % 8 = 1 := by
    have hsv2_4 := mod_four_eq_one_of_primeFactors (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')) fun r hr => hall4 r (hV1_eq ▸ Finset.mem_of_mem_erase (hsv2_sub hr))
    have hsig8 : (σ 1 (P.p ^ P.α) : ZMod 8) = ((P.α + 1 : ℕ) : ZMod 8) := by rw [sigma_one_apply_prime_pow P.hp_prime]; push_cast; rw [Finset.sum_congr rfl fun i _ => by rw [← ZMod.natCast_mod P.p 8, hp8, Nat.cast_one, one_pow], Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    have h28 : (σ 1 (P.p ^ P.α) : ZMod 8) = 2 := by rw [P.hsigma_p, mul_assoc]; (conv_lhs => rw [← Nat.div_add_mod (P.s * P.v ^ 2) 4]); push_cast; rw [hsv2_4, Nat.cast_one, show (2 : ZMod 8) * (4 * ((P.s * P.v ^ 2 / 4 : ℕ) : ZMod 8) + 1) = (8 : ZMod 8) * ((P.s * P.v ^ 2 / 4 : ℕ) : ZMod 8) + 2 by ring, show (8 : ZMod 8) = 0 by decide]; ring
    have hmod : (((P.α + 1) % 8 : ℕ) : ZMod 8) = 2 := by rw [ZMod.natCast_mod]; exact hsig8.symm.trans h28
    have hlt := Nat.mod_lt (P.α + 1) (by decide : 0 < 8); interval_cases h : (P.α + 1) % 8 <;> first | omega | exact absurd hmod (by decide)
  set Sp := σ 1 (P.p ^ P.α)
  have hdouble : ∏ q ∈ V₁, ∏ r ∈ V₁.erase q, burdeSym a b q r ^ (σ 1 (q ^ n.factorization q)).factorization r = ∏ r ∈ V₁.erase P.p, burdeSym a b P.p r ^ Sp.factorization r := by
    rw [← Finset.mul_prod_erase V₁ _ hp_mem, factorization_euler_prime P]
    have hrest : ∏ q ∈ V₁.erase P.p, ∏ r ∈ V₁.erase q, burdeSym a b q r ^ (σ 1 (q ^ n.factorization q)).factorization r = 1 := Finset.prod_eq_one fun q hq => by
      have hqV := Finset.mem_of_mem_erase hq; have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hqV)⟩; have hrow := sigma_burde_row_conservation hodd P a b hab hqV (Finset.ne_of_mem_erase hq); simp only [hV3, Finset.prod_empty, mul_one] at hrow; exact (Finset.prod_congr rfl fun r _ => by rw [burdeSym_eq_legendreSym]).trans hrow
    rw [hrest, mul_one]
  have hSp_fac : Sp = 2 * ∏ r ∈ V₁.erase P.p, r ^ Sp.factorization r := by
    have hcongr : ∏ r ∈ V₁.erase P.p, r ^ (P.s * P.v ^ 2).factorization r = ∏ r ∈ V₁.erase P.p, r ^ Sp.factorization r := Finset.prod_congr rfl fun r hr => by
      have hr2 : r ≠ 2 := by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2; omega
      rw [show Sp = 2 * (P.s * P.v ^ 2) by rw [show Sp = σ 1 (P.p ^ P.α) from rfl, P.hsigma_p, mul_assoc], Nat.factorization_mul two_ne_zero (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')), add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr2, zero_add]
    rw [← hcongr, prod_pow_factorization_eq_of_subset (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')) hsv2_sub, show Sp = σ 1 (P.p ^ P.α) from rfl, P.hsigma_p, mul_assoc]
  have hleg_pr : ∀ r ∈ V₁.erase P.p, Sp.factorization r ≠ 0 → legendreSym P.p (r : ℤ) = 1 := fun r hr hv => by
    have hrV := Finset.mem_of_mem_erase hr; have hrp := Finset.ne_of_mem_erase hr; have hr_pr := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hrV); have : Fact r.Prime := ⟨hr_pr⟩; have hr4 := (Finset.mem_filter.mp hrV).2
    have hr0 : ((r : ℤ) : ZMod P.p) ≠ 0 := by rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => hrp ((Nat.prime_dvd_prime_iff_eq P.hp_prime hr_pr).mp hd).symm
    exact (legendreSym.eq_one_or_neg_one P.p hr0).resolve_right fun hm1 => by have := (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 (by omega) (Nat.dvd_of_factorization_pos hv)).mp hm1; omega
  have hQ_p : ∏ r ∈ V₁.erase P.p, quarticSym P.p r ^ Sp.factorization r = quarticSym P.p 2 := by
    have hleg2 : legendreSym P.p (2 : ℤ) = 1 := by rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hp8]; decide
    have hZ : ((quarticSym P.p 2 * ∏ r ∈ V₁.erase P.p, quarticSym P.p r ^ Sp.factorization r : ℤ) : ZMod P.p) = 1 := by
      have h1 : (Sp : ZMod P.p) ^ ((P.p - 1) / 4) = 1 := by rw [sigma_prime_pow_zmod_one P.hp_prime, one_pow]
      rw [hSp_fac] at h1; push_cast at h1 ⊢; have hq2c : (2 : ZMod P.p) ^ ((P.p - 1) / 4) = (quarticSym P.p 2 : ZMod P.p) := by simpa only [Nat.cast_ofNat] using (quarticSym_cast P.hp4 hleg2).symm
      rw [mul_pow, ← Finset.prod_pow, hq2c] at h1
      have hc : ∏ r ∈ V₁.erase P.p, ((r : ZMod P.p) ^ Sp.factorization r) ^ ((P.p - 1) / 4) = ∏ r ∈ V₁.erase P.p, (quarticSym P.p r : ZMod P.p) ^ Sp.factorization r := Finset.prod_congr rfl fun r hr => by
        by_cases hv : Sp.factorization r = 0
        · rw [hv, pow_zero, pow_zero, one_pow]
        · rw [← pow_mul, mul_comm, pow_mul, ← quarticSym_cast P.hp4 (hleg_pr r hr hv)]
      rwa [hc] at h1
    have h1 := int_eq_one_of_pm_one_zmod (by omega) (mul_pm_one (quarticSym_pm_one P.p 2) (prod_pm_one fun r _ => pow_pm_one (quarticSym_pm_one P.p r) _)) hZ
    rcases quarticSym_pm_one P.p 2 with h2 | h2 <;> rw [h2] at h1 ⊢ <;> omega
  have hB_eq : ∀ r ∈ V₁.erase P.p, Sp.factorization r ≠ 0 → burdeSym a b P.p r = quarticSym P.p r * (if r % 8 = 5 ∧ r ∣ P.p ^ k + 1 then -1 else 1) := fun r hr hv => by
    have hrV := Finset.mem_of_mem_erase hr; have hrp := Finset.ne_of_mem_erase hr; have hr_pr := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hrV); have : Fact r.Prime := ⟨hr_pr⟩; have hr4 := (Finset.mem_filter.mp hrV).2; have hr_sig := Nat.dvd_of_factorization_pos hv
    have hleg_rp : legendreSym r (P.p : ℤ) = 1 := by rw [legendreSym.quadratic_reciprocity_one_mod_four (p := P.p) (q := r) P.hp4 (by omega), hleg_pr r hr hv]
    obtain ⟨hp_sq, hap, hbp⟩ := hab P.p hp_mem; obtain ⟨hr_sq, har, hbr⟩ := hab r hrV; have hB := (burde_biquadratic_reciprocity hrp.symm P.hp4 hr4 hleg_rp hp_sq hap hbp hr_sq har hbr).2
    have hrp_val : quarticSym r P.p = if r % 8 = 5 ∧ r ∣ P.p ^ k + 1 then -1 else 1 := by
      split_ifs with hcond
      · exact quarticSym_branch_B_five_mod_eight' P.hp_prime P.hp4 P.hα4 hcond.1 hcond.2
      · refine (quarticSym_eq_one_iff_exists_pow_four hr4 fun h0 => hrp ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp ((ZMod.natCast_eq_zero_iff P.p r).mp h0))).mpr ?_
        have hspec := euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr_pr (by omega) hr_sig
        rcases (by omega : r % 8 = 1 ∨ r % 8 = 5) with h1 | h5
        · exact hspec.2.2.1 h1
        · simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (hspec.2.2.2.1 ((hr_pr.dvd_mul.mp (params_euler_split P ▸ hr_sig)).resolve_right fun hB' => hcond ⟨h5, hB'⟩)).2 2
    rw [burdeSym_eq_legendreSym, ← hB, hrp_val, mul_comm]
  have hEuler_prod : ∏ r ∈ V₁.erase P.p, burdeSym a b P.p r ^ Sp.factorization r = quarticSym P.p 2 * (-1 : ℤ) ^ (∑ r ∈ V₁.filter (fun r => r % 8 = 5 ∧ r ∣ P.p ^ k + 1), Sp.factorization r) := by
    have hstep : ∏ r ∈ V₁.erase P.p, burdeSym a b P.p r ^ Sp.factorization r = (∏ r ∈ V₁.erase P.p, quarticSym P.p r ^ Sp.factorization r) * (∏ r ∈ V₁.erase P.p, (if r % 8 = 5 ∧ r ∣ P.p ^ k + 1 then (-1 : ℤ) ^ Sp.factorization r else 1)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r hr => ?_
      by_cases hv : Sp.factorization r = 0
      · rw [hv, pow_zero, pow_zero, one_mul]; split_ifs <;> simp only [pow_zero]
      · rw [hB_eq r hr hv, mul_pow]; congr 1; split_ifs <;> simp only [one_pow]
    have hfilt_eq : (V₁.erase P.p).filter (fun r => r % 8 = 5 ∧ r ∣ P.p ^ k + 1) = V₁.filter (fun r => r % 8 = 5 ∧ r ∣ P.p ^ k + 1) := by ext r; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by omega, h1⟩, h2⟩⟩
    rw [hstep, hQ_p, ← Finset.prod_filter, hfilt_eq, Finset.prod_pow_eq_pow_sum]
  refine ⟨hp8, hα8, hdouble.trans hEuler_prod, fun hp16 hq2 => ?_⟩
  have hM8 : M % 8 = 5 := by obtain ⟨m, hm⟩ : Odd k := ⟨(P.α - 1) / 4, by have := P.hα4; omega⟩; have hpk16 : P.p ^ k % 16 = 9 := (by have hp2 : P.p ^ 2 % 16 = 1 := (by rw [Nat.pow_mod, hp16]); rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2, hp16]; norm_num); omega
  set F := V₁.filter (fun r => r % 8 = 5 ∧ r ∣ P.p ^ k + 1)
  have hF_eq : F = M.primeFactors.filter (· % 8 = 5) := by
    ext r; simp only [F, Finset.mem_filter]
    exact ⟨fun ⟨hrV, hr5, hrB⟩ => ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hrV), ((Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hrV)).dvd_mul.mp (h2M.symm ▸ hrB)).resolve_left (fun h2 => by have := Nat.le_of_dvd two_pos h2; omega), by omega⟩, hr5⟩,
      fun ⟨hrM, hr5⟩ => ⟨Finset.mem_of_mem_erase (hM_sub hrM), hr5, (Nat.dvd_of_mem_primeFactors hrM).trans ⟨2, by rw [← h2M]; ring⟩⟩⟩
  have hval_eq : ∀ r ∈ F, Sp.factorization r = M.factorization r := fun r hr => by
    obtain ⟨hrV, hr5, hrB⟩ := Finset.mem_filter.mp hr; have hr_pr := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hrV)
    have hr_ndvd_A : ¬ (r ∣ σ 1 (P.p ^ (k - 1))) := fun hrA => by have : Fact r.Prime := ⟨hr_pr⟩; have hspec := euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr_pr (by omega) (params_euler_split P ▸ dvd_mul_of_dvd_right hrB _); exact neg_one_ne_one_zmod' (by omega : r ≠ 2) ((hspec.2.2.2.2 hrB).2.1.symm.trans (hspec.2.2.2.1 hrA).1)
    have hA0 : σ 1 (P.p ^ (k - 1)) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero (k - 1) P.hp_prime.ne_zero)).ne'; have hSp_eq : Sp = σ 1 (P.p ^ (k - 1)) * (2 * M) := by change σ 1 (P.p ^ P.α) = _; rw [params_euler_split P, ← h2M]
    rw [hSp_eq, Nat.factorization_mul hA0 (mul_ne_zero two_ne_zero (by omega)), add_apply, Nat.factorization_mul two_ne_zero (by omega), add_apply, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_A, Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by omega : r ≠ 2), zero_add, zero_add]
  have hsum_odd : Odd (∑ r ∈ F, Sp.factorization r) := by
    rw [Finset.sum_congr rfl hval_eq, hF_eq]; by_contra hev; obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hev
    have hM1 : (M : ZMod 8) = 1 := by
      (conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)]); push_cast; rw [← Finset.prod_filter_mul_prod_filter_not M.primeFactors (· % 8 = 5)]
      have h1 : ∏ r ∈ M.primeFactors.filter (· % 8 = 5), (r : ZMod 8) ^ M.factorization r = (5 : ZMod 8) ^ (∑ r ∈ M.primeFactors.filter (· % 8 = 5), M.factorization r) := by rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun r hr => by rw [← ZMod.natCast_mod r 8, (Finset.mem_filter.mp hr).2]; rfl
      have h2 : ∏ r ∈ M.primeFactors.filter (fun r => ¬ r % 8 = 5), (r : ZMod 8) ^ M.factorization r = 1 := Finset.prod_eq_one fun r hr => by obtain ⟨hrM, hr5⟩ := Finset.mem_filter.mp hr; have hr4 := hall4 r (hV1_eq ▸ Finset.mem_of_mem_erase (hM_sub hrM)); rw [← ZMod.natCast_mod r 8, show r % 8 = 1 by omega, Nat.cast_one, one_pow]
      rw [h1, h2, mul_one, hj, ← two_mul, pow_mul, show (5 : ZMod 8) ^ 2 = 1 by decide, one_pow]
    rw [← ZMod.natCast_mod M 8, hM8] at hM1; exact absurd hM1 (by decide)
  have hprod_m1 : ∏ r ∈ V₁.erase P.p, burdeSym a b P.p r ^ Sp.factorization r = -1 := by obtain ⟨j, hj⟩ := hsum_odd; rw [hEuler_prod, hq2, one_mul, hj, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  obtain ⟨r, hr, hne1⟩ : ∃ r ∈ V₁.erase P.p, burdeSym a b P.p r ^ Sp.factorization r ≠ 1 := by_contra fun h => by push Not at h; exact absurd ((Finset.prod_eq_one h).symm.trans hprod_m1) (by decide)
  have hv_ne0 : Sp.factorization r ≠ 0 := fun hv => hne1 (by rw [hv, pow_zero])
  have hBm1 : burdeSym a b P.p r = -1 := (by rw [hB_eq r hr hv_ne0]; rcases quarticSym_pm_one P.p r with h1 | h1 <;> rw [h1] <;> split_ifs <;> decide : burdeSym a b P.p r = 1 ∨ burdeSym a b P.p r = -1).resolve_left fun h1 => hne1 (by rw [h1, one_pow])
  have hodd_r : Odd (Sp.factorization r) := by_contra fun hev => by obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hev; exact hne1 (by rw [hBm1, hj, ← two_mul, pow_mul, neg_one_sq, one_pow])
  exact ⟨r, hr, hodd_r, by rwa [← burdeSym_eq_legendreSym]⟩

/-! ### Block 5: Anti-Spoof Certificate & `91.67%` / `p ≡ 9 [16]` Witnesses -/

private theorem oddPart_eq_of_mul_pow_two {m k u : ℕ} (hu : Odd u) (hm : m = 2 ^ k * u) : oddPart m = u := by
  have hu0 : u ≠ 0 := by obtain ⟨j, rfl⟩ := hu; omega
  have hu2 : u.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2 => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2)
  have hv2 : m.factorization 2 = k := by rw [hm, Nat.factorization_mul (pow_ne_zero k two_ne_zero) hu0, add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hu2, add_zero]
  unfold oddPart; rw [hv2, hm, Nat.mul_div_cancel_left u (pow_pos two_pos k)]
private theorem legendreSym_eq_neg_one_of_pow {p : ℕ} [Fact p.Prime] {a : ℤ} (hp2 : p ≠ 2) (h : (a : ZMod p) ^ (p / 2) = -1) : legendreSym p a = -1 := by
  rw [← legendreSym.eq_pow] at h
  rcases (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact jacobiSym.trichotomy a p : legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1) with h0 | h1 | hm1
  · rw [h0, Int.cast_zero] at h; exact absurd h.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [h1, Int.cast_one] at h; exact absurd h.symm (neg_one_ne_one_zmod' hp2)
  · exact hm1

/-- **Anti-spoof & `91.67%` / `p ≡ 9 [16]` witness certificate**. -/
theorem descartesSpoof_two_sylow_and_burde_filter :
    let D := (spoofValue descartesSpoof).natAbs; haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
    IsSpoofPerfect descartesSpoof ∧ D = 198585576189 ∧ ¬ Nat.Perfect D ∧
    (legendreSym 61 (7 : ℤ) = -1 ∧ legendreSym 61 (11 : ℤ) = -1 ∧ 7 * 11 ^ 2 = 847 ∧ 91 * 3 ^ 2 = 819 ∧ 91 * 3 ^ 2 < 7 * 11 ^ 2) ∧
    (Nat.Prime 17 ∧ 17 % 16 = 1 ∧ (2 : ZMod 17) ^ oddPart (17 - 1) ≠ 1 ∧ quarticSym 17 2 = -1) ∧
    (Nat.Prime 97 ∧ 97 % 16 = 1 ∧ (2 : ZMod 97) ^ oddPart (97 - 1) ≠ 1 ∧ quarticSym 97 2 = -1) ∧
    (Nat.Prime 193 ∧ 193 % 16 = 1 ∧ (2 : ZMod 193) ^ oddPart (193 - 1) ≠ 1 ∧ quarticSym 193 2 = -1) ∧
    (Nat.Prime 241 ∧ 241 % 16 = 1 ∧ (2 : ZMod 241) ^ oddPart (241 - 1) ≠ 1 ∧ quarticSym 241 2 = -1) ∧
    (Nat.Prime 73 ∧ 73 % 16 = 9 ∧ quarticSym 73 2 = 1) ∧ (Nat.Prime 89 ∧ 89 % 16 = 9 ∧ quarticSym 89 2 = 1) := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have h16 : oddPart (17 - 1) = 1 := oddPart_eq_of_mul_pow_two ⟨0, rfl⟩ (k := 4) (by norm_num)
  have h96 : oddPart (97 - 1) = 3 := oddPart_eq_of_mul_pow_two ⟨1, rfl⟩ (k := 5) (by norm_num)
  have h192 : oddPart (193 - 1) = 3 := oddPart_eq_of_mul_pow_two ⟨1, rfl⟩ (k := 6) (by norm_num)
  have h240 : oddPart (241 - 1) = 15 := oddPart_eq_of_mul_pow_two ⟨7, rfl⟩ (k := 4) (by norm_num)
  refine ⟨descartesSpoof_isSpoofPerfect, by unfold descartesSpoof spoofValue; norm_num, descartesSpoof_true_radical_eq_and_not_perfect.2,
    ⟨legendreSym_eq_neg_one_of_pow (by decide) (by decide), legendreSym_eq_neg_one_of_pow (by decide) (by decide), by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by rw [h16]; decide, by unfold quarticSym; decide⟩, ⟨by norm_num, by decide, by rw [h96]; decide, by unfold quarticSym; decide⟩,
    ⟨by norm_num, by decide, by rw [h192]; decide, by unfold quarticSym; decide⟩, ⟨by norm_num, by decide, by rw [h240]; decide, by unfold quarticSym; decide⟩,
    ⟨by norm_num, by decide, by unfold quarticSym; decide⟩, ⟨by norm_num, by decide, by unfold quarticSym; decide⟩⟩

end Strategy.Proofs
