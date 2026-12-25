module

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.CyclotomicAndGraph
public import Strategy.Proofs.RadicalAndSpoof

/-!
# Self-Contained Odd-Sigma Graph Obstructions (`SelfContainedOddSigma`)

Unconditional structural theorems on self-contained odd prime-power divisor-sum systems
`SelfContainedOddSigma S a` (matching `SelfContainedOddProductABCStmt` verbatim) and their
direct odd perfect number corollaries (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance`):

1. **Euler structure (`selfContained_v2_le_one_euler_form`)**: either `v₂ = 0` (every
   exponent even) or `v₂ = 1` (unique Euler prime `p ∈ S` with `p % 4 = 1`, `a p % 4 = 1`,
   and all other exponents even);
2. **Zsigmondy order-of-element bridge (`zsigmondy_orderOf_primitive`)**: for every odd prime
   `q` and `3 ≤ d`, there exists an odd prime `r ∣ σ 1 (q ^ (d - 1))` with `r % d = 1` and
   `orderOf (q : ZMod r) = d`;
3. **Theorem B1 (`selfContained_card_ge_three`)**: `3 ≤ S.card`;
4. **Theorem B2 (`selfContained_divisors_card_le_card`, `selfContained_card_three_v2_one_alpha_eq_one`,
   `odd_perfect_divisors_card_le_omega`)**: `d(a q + 1) ≤ |S|` for every `q ∈ S`, forcing
   `a p = 1` at `|S| = 3`, `v₂ = 1`, and `d(v_q(n) + 1) ≤ ω(n)` for every OPN `n`;
5. **Theorem B3 (`selfContained_fermat_prime_anti_sink`)**: for every `q ∈ S` with `Even (a q)`,
   `σ 1 (q ^ a q)` has a prime factor in `S` that is not a Fermat prime `2 ^ m + 1`;
6. **Theorem B5 (`selfContained_all_even_exp_dvd_succ_imp_ell_mem`,
   `odd_perfect_ell_dvd_of_all_even_exp_dvd_succ`)**: for EVERY odd prime `ℓ ≥ 3`, if
   `ℓ ∣ a q + 1` for every `q ∈ S` with `Even (a q)`, then `ℓ ∈ S` (unconditionally
   generalizing Kanold's individual primes `ℓ ∈ {5, 11, 13}` to all odd primes simultaneously);
7. **Radical bound & sharpness/anti-spoof (`selfContained_v2_zero_radical_cube_lt_prod_sq`,
   `selfContained_sharpness_witnesses_and_descartesSpoof_filter`)**:
   `(rad (∏ (q - 1) * q * σ(q ^ a q))) ^ 3 < (∏ q ^ (a q + 1)) ^ 2` for `v₂ = 0`,
   sharpness witnesses at `v₂ ∈ {2, 3}` (`3, 891, 4455, 45623655`), and rejection of
   Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Block 1 — Definition & Euler Structure (`SelfContainedOddSigma`) -/

/-- Self-contained odd prime-power divisor-sum system (matching `SelfContainedOddProductABCStmt`
verbatim): a nonempty finite set `S` of odd primes with exponents `1 ≤ a q`, graph closure
`rad(∏ σ(q ^ a q)) ∣ 2 * ∏ q`, and global 2-adic cap `v₂(∏ σ(q ^ a q)) ≤ 1`. -/
@[expose] def SelfContainedOddSigma (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  S.Nonempty ∧
  (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) ∧
  radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q ∧
  (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1

private theorem sigma_prime_pow_pos {q e : ℕ} (hq : q.Prime) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_gt_one {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    1 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle : ∑ i ∈ ({0, 1} : Finset ℕ), q ^ i ≤ ∑ i ∈ range (e + 1), q ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have hpair : ∑ i ∈ ({0, 1} : Finset ℕ), q ^ i = 1 + q := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
  have hq2 := hq.two_le
  omega

private theorem sigma_prime_pow_mod_four_of_mod_four_eq_one
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 4 = (e + 1) % 4 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp4, one_pow]
    omega

private theorem sigma_prime_pow_dvd_of_succ_dvd {q d e : ℕ} (hq : q.Prime) (hd : 1 ≤ d)
    (hdvd : d ∣ e + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ e) := by
  rcases hdvd with ⟨k, hk⟩
  rw [sigma_one_prime_pow hq, sigma_one_prime_pow hq, Nat.sub_add_cancel hd, hk,
    geom_sum_range_mul_nat]
  exact dvd_mul_right _ _

private theorem odd_of_dvd_odd_nat {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hdvd))
  · exact ha_od

private theorem eq_prime_pow_of_prime_dvd_eq {n p : ℕ} (hn : 0 < n)
    (h : ∀ r, r.Prime → r ∣ n → r = p) : ∃ k : ℕ, n = p ^ k := by
  have hn0 : n ≠ 0 := hn.ne'
  by_cases hpf : n.primeFactors = ∅
  · refine ⟨0, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty, pow_zero]
  · obtain ⟨r₀, hr₀⟩ := Finset.ne_empty_iff_nonempty.mp hpf
    have hr₀_eq : r₀ = p :=
      h r₀ (Nat.prime_of_mem_primeFactors hr₀) (Nat.dvd_of_mem_primeFactors hr₀)
    subst hr₀_eq
    have hpf_eq : n.primeFactors = {r₀} := by
      ext r
      constructor
      · intro hr
        exact Finset.mem_singleton.mpr
          (h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
      · intro hr
        rw [Finset.mem_singleton.mp hr]
        exact hr₀
    refine ⟨n.factorization r₀, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]

private theorem odd_perfect_selfContained {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    SelfContainedOddSigma n.primeFactors (fun q ↦ n.factorization q) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hS_ne : n.primeFactors.Nonempty := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    exact Finset.card_pos.mp (by unfold omega at h4; omega)
  have hall : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 1 ≤ n.factorization q := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    exact ⟨hq_pr, odd_of_dvd_odd_nat hodd hq_dvd,
      (hq_pr.dvd_iff_one_le_factorization hn0).mp hq_dvd⟩
  have hprod_σ : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2_not_mem : 2 ∉ n.primeFactors := fun h2 ↦
    (Nat.not_odd_iff_even.mpr even_two) (hall 2 h2).2.1
  have hrad_2n : radical (2 * n) = 2 * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert h2_not_mem]
  have hrad_dvd : radical (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)) ∣
      2 * ∏ q ∈ n.primeFactors, q := by
    rw [hprod_σ, hrad_2n]
    exact dvd_rfl
  have hv2_le : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization 2 ≤ 1 := by
    rw [hprod_σ, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2_not_mem
        ((Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_two, h⟩)), add_zero]
  exact ⟨hS_ne, hall, hrad_dvd, hv2_le⟩

private theorem prime_dvd_finset_prod_exists {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- **Graph closure for `SelfContainedOddSigma`**: every odd prime divisor `r` of
`σ 1 (q ^ a q)` (`q ∈ S`) belongs to `S`. -/
theorem selfContained_prime_dvd_sigma_mem {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) {q r : ℕ} (hq : q ∈ S)
    (hr : r.Prime) (hr_odd : Odd r) (hr_dvd : r ∣ σ 1 (q ^ a q)) : r ∈ S := by
  have hW_pos : 0 < ∏ x ∈ S, σ 1 (x ^ a x) :=
    Finset.prod_pos fun x hx ↦ sigma_prime_pow_pos (hSC.2.1 x hx).1
  have hr_dvd_W : r ∣ ∏ x ∈ S, σ 1 (x ^ a x) :=
    dvd_trans hr_dvd (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ a x)) hq)
  have hr_mem_pf : r ∈ (∏ x ∈ S, σ 1 (x ^ a x)).primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hW_pos.ne').mpr ⟨hr, hr_dvd_W⟩
  have hr_dvd_rad : r ∣ radical (∏ x ∈ S, σ 1 (x ^ a x)) := by
    unfold radical
    exact Finset.dvd_prod_of_mem id hr_mem_pf
  have hr_dvd_2R : r ∣ 2 * ∏ x ∈ S, x := dvd_trans hr_dvd_rad hSC.2.2.1
  have hr_dvd_R : r ∣ ∏ x ∈ S, x := by
    rcases hr.dvd_mul.mp hr_dvd_2R with h2 | hR
    · exfalso
      have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      rw [hr2] at hr_odd
      exact (Nat.not_odd_iff_even.mpr even_two) hr_odd
    · exact hR
  obtain ⟨x, hxS, hr_dvd_x⟩ := prime_dvd_finset_prod_exists S id hr hr_dvd_R
  have hreq : r = x := (Nat.prime_dvd_prime_iff_eq hr (hSC.2.1 x hxS).1).mp hr_dvd_x
  rwa [hreq]

private theorem selfContained_prime_dvd_sigma_ne {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) {q r : ℕ} (hq : q ∈ S)
    (hr : r.Prime) (hr_dvd : r ∣ σ 1 (q ^ a q)) : r ≠ q := by
  intro hreq
  subst hreq
  have hcop := coprime_prime_sigma_one_prime_pow (hSC.2.1 r hq).1 (a r)
  exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)

private theorem factorization_prod_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hnz : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx0 : f x ≠ 0 := hnz x (Finset.mem_insert_self x s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hnz i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Nat.factorization_mul hx0 hs0,
      add_apply, ih fun i hi ↦ hnz i (Finset.mem_insert_of_mem hi)]

/-- **Euler structure for `SelfContainedOddSigma`**: the 2-adic cap `v₂(∏ σ(q ^ a q)) ≤ 1`
partitions all self-contained odd-sigma systems into two disjoint branches:
- `v₂ = 0`: every exponent `a q` is even;
- `v₂ = 1`: there is a unique Euler prime `p ∈ S` with `Odd (a p)`, `p % 4 = 1`, `a p % 4 = 1`,
  and every other `q ∈ S` (`q ≠ p`) has `Even (a q)`. -/
theorem selfContained_v2_le_one_euler_form {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) :
    ((∀ q ∈ S, Even (a q)) ∧ (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = 0) ∨
    (∃ p ∈ S, Odd (a p) ∧ p % 4 = 1 ∧ a p % 4 = 1 ∧
      (∀ q ∈ S, q ≠ p → Even (a q)) ∧
      (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = 1) := by
  have hnz : ∀ q ∈ S, σ 1 (q ^ a q) ≠ 0 :=
    fun q hq ↦ (sigma_prime_pow_pos (hSC.2.1 q hq).1).ne'
  have hv2_sum :
      (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = ∑ q ∈ S, (σ 1 (q ^ a q)).factorization 2 :=
    factorization_prod_apply S (fun q ↦ σ 1 (q ^ a q)) 2 hnz
  have hterm_zero_iff : ∀ q ∈ S, (σ 1 (q ^ a q)).factorization 2 = 0 ↔ Even (a q) := by
    intro q hq
    have hq_pr := (hSC.2.1 q hq).1
    have hq_odd := (hSC.2.1 q hq).2.1
    rw [← Nat.not_odd_iff_even, ← even_sigma_one_prime_pow_iff hq_pr hq_odd (a q),
      even_iff_two_dvd, Nat.prime_two.dvd_iff_one_le_factorization (hnz q hq)]
    omega
  have hv2_le := hSC.2.2.2
  have hcases : (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = 0 ∨
      (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = 1 := by omega
  rcases hcases with hv0 | hv1
  · left
    refine ⟨fun q hq ↦ ?_, hv0⟩
    rw [hv0] at hv2_sum
    exact (hterm_zero_iff q hq).mp ((Finset.sum_eq_zero_iff.mp hv2_sum.symm) q hq)
  · right
    rw [hv1] at hv2_sum
    have hex_ne : ∃ p ∈ S, (σ 1 (p ^ a p)).factorization 2 ≠ 0 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ q ∈ S, (σ 1 (q ^ a q)).factorization 2 = 0 := Finset.sum_eq_zero hno
      omega
    obtain ⟨p, hpS, hp_ne0⟩ := hex_ne
    have hsplit := Finset.add_sum_erase S (fun q ↦ (σ 1 (q ^ a q)).factorization 2) hpS
    have hp_v2 : (σ 1 (p ^ a p)).factorization 2 = 1 := by omega
    have hrest_zero : ∑ q ∈ S.erase p, (σ 1 (q ^ a q)).factorization 2 = 0 := by omega
    have hrest_even : ∀ q ∈ S, q ≠ p → Even (a q) := fun q hq hqp ↦
      (hterm_zero_iff q hq).mp
        ((Finset.sum_eq_zero_iff.mp hrest_zero) q (Finset.mem_erase.mpr ⟨hqp, hq⟩))
    have hα_odd : Odd (a p) := by
      have hnot_ev : ¬ Even (a p) := fun hev ↦ hp_ne0 ((hterm_zero_iff p hpS).mpr hev)
      exact Nat.not_even_iff_odd.mp hnot_ev
    have hp_pr := (hSC.2.1 p hpS).1
    have hp_odd := (hSC.2.1 p hpS).2.1
    have hnot4 : ¬ (4 ∣ σ 1 (p ^ a p)) := by
      intro h4
      have h22 : 2 ^ 2 ∣ σ 1 (p ^ a p) := by simpa using h4
      have hge2 : 2 ≤ (σ 1 (p ^ a p)).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (hnz p hpS)).mp h22
      omega
    have hp4 : p % 4 = 1 := by
      have hp2 := Nat.odd_iff.mp hp_odd
      by_contra hne1
      have h4_p1 : 4 ∣ p + 1 := by omega
      exact hnot4 (dvd_trans h4_p1 (one_add_dvd_sigma_one_prime_pow_of_odd hp_pr hα_odd))
    have hα4 : a p % 4 = 1 := by
      have hmod := sigma_prime_pow_mod_four_of_mod_four_eq_one hp_pr hp4 (a p)
      have hα2 := Nat.odd_iff.mp hα_odd
      have hne0 : σ 1 (p ^ a p) % 4 ≠ 0 := fun h0 ↦ hnot4 (Nat.dvd_of_mod_eq_zero h0)
      omega
    exact ⟨p, hpS, hα_odd, hp4, hα4, hrest_even, hv1⟩

/-! ### Block 2 — Zsigmondy Order-of-Element Bridge -/

private theorem cyclotomic_eval_dvd_geom_sum_of_proper_dvd' {q c d : ℕ}
    (hq2 : 2 ≤ q) (hc_pos : 0 < c) (hc_dvd : c ∣ d) (hc_lt : c < d) :
    (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣
      ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i := by
  have hd0 : d ≠ 0 := by omega
  have hpoly := Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ hc_dvd hd0
  have heval := congrArg (Polynomial.evalRingHom (q : ℤ)) hpoly
  simp only [map_mul, map_sub, map_pow, map_one, map_prod,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  have hgeom : ((q : ℤ) ^ c - 1) * ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i = (q : ℤ) ^ d - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hc_dvd]
  have hqc_gt1 : 1 < q ^ c := by
    calc
      1 < q := by omega
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ c := Nat.pow_le_pow_right (by omega) hc_pos
  have hqc_ne : (q : ℤ) ^ c - 1 ≠ 0 := by
    have : (1 : ℤ) < (q : ℤ) ^ c := by exact_mod_cast hqc_gt1
    omega
  have hprod_eq :
      ∏ x ∈ d.divisors \ c.divisors, (Polynomial.cyclotomic x ℤ).eval (q : ℤ) =
        ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i :=
    mul_left_cancel₀ hqc_ne (heval.trans hgeom.symm)
  rw [← hprod_eq]
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
  refine ⟨⟨dvd_rfl, hd0⟩, ?_⟩
  rintro ⟨hd_dvd_c, _⟩
  have := Nat.le_of_dvd hc_pos hd_dvd_c
  omega

/-- **Zsigmondy order-of-element bridge**: for every odd prime `q` and every `d ≥ 3`,
there exists an odd prime `r ∣ σ 1 (q ^ (d - 1))` with `r % d = 1` and
`orderOf (q : ZMod r) = d`. -/
theorem zsigmondy_orderOf_primitive {q d : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hd : 3 ≤ d) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ σ 1 (q ^ (d - 1)) ∧ r % d = 1 ∧ orderOf (q : ZMod r) = d := by
  obtain ⟨r, hr_pr, hr_phi, hr_mod⟩ := zsigmondy_primitive_divisor q d hq hq_odd hd
  have hd_lt_r : d < r := by
    have hr2 := hr_pr.two_le
    by_contra hle
    have hr_le : r ≤ d := by omega
    rcases lt_or_eq_of_le hr_le with hlt | rfl
    · rw [Nat.mod_eq_of_lt hlt] at hr_mod; omega
    · rw [Nat.mod_self] at hr_mod; omega
  have hr_odd : Odd r := hr_pr.odd_of_ne_two (by omega)
  have hr_ndvd_d : ¬ (r ∣ d) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have hr_dvd_σ : r ∣ σ 1 (q ^ (d - 1)) := by
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (d - 1)) : ℤ) := by
      rw [cyclotomic_sigma_factorization q (d - 1) hq]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact ⟨by omega, dvd_rfl, by omega⟩
    exact Int.natCast_dvd_natCast.mp (dvd_trans hr_phi hphi_dvd)
  have hqd_one : (q : ZMod r) ^ d = 1 := by
    have h1 : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq (d - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    have hcast : ((1 + (q - 1) * σ 1 (q ^ (d - 1)) : ℕ) : ZMod r) = ((q ^ d : ℕ) : ZMod r) :=
      congrArg Nat.cast h1
    have hzero : (((q - 1) * σ 1 (q ^ (d - 1)) : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr (dvd_mul_of_dvd_right hr_dvd_σ _)
    push_cast at hcast
    rw [Nat.cast_mul] at hzero
    rw [hzero, add_zero] at hcast
    exact hcast.symm
  have hc_dvd : orderOf (q : ZMod r) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hqd_one
  have hc_pos : 0 < orderOf (q : ZMod r) := Nat.pos_of_dvd_of_pos hc_dvd (by omega)
  have hc_eq : orderOf (q : ZMod r) = d := by
    set c := orderOf (q : ZMod r)
    have hc_le : c ≤ d := Nat.le_of_dvd (by omega) hc_dvd
    refine le_antisymm hc_le ?_
    by_contra hlt
    have hc_lt : c < d := by omega
    have hgeom_dvd :=
      cyclotomic_eval_dvd_geom_sum_of_proper_dvd' hq.two_le hc_pos hc_dvd hc_lt
    have hr_geom : (r : ℤ) ∣ ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i := dvd_trans hr_phi hgeom_dvd
    have h0 : ((∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hr_geom
    have h0' : (∑ i ∈ range (d / c), ((q : ZMod r) ^ c) ^ i) = 0 := by
      simpa [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using h0
    have hqc : (q : ZMod r) ^ c = 1 := pow_orderOf_eq_one (q : ZMod r)
    simp only [hqc, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0'
    have hr_dvd_dc : r ∣ d / c := (ZMod.natCast_eq_zero_iff (d / c) r).mp h0'
    exact hr_ndvd_d (dvd_trans hr_dvd_dc (Nat.div_dvd_of_dvd hc_dvd))
  exact ⟨r, hr_pr, hr_odd, hr_dvd_σ, hr_mod, hc_eq⟩

/-! ### Block 3 — Theorem B1 (`3 ≤ S.card`) -/

private theorem sigma_prime_pow_mod_self_eq_one {q e : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ e) : ℕ) : ZMod q) = 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero]
  have hsum_zero : ((∑ x ∈ range e, q ^ (x + 1) : ℕ) : ZMod q) = 0 := by
    refine (ZMod.natCast_eq_zero_iff _ q).mpr ?_
    refine Finset.dvd_sum fun x _ ↦ ?_
    exact dvd_pow_self q (Nat.succ_ne_zero x)
  rw [Nat.cast_add, hsum_zero, zero_add, Nat.cast_one]

private theorem sigma_prime_pow_lt_pow_succ {q e : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    σ 1 (q ^ e) < q ^ (e + 1) := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hσ_pos := sigma_prime_pow_pos hq (e := e)
  have hmul : σ 1 (q ^ e) ≤ (q - 1) * σ 1 (q ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem even_of_neg_one_pow_eq_one_zmod {q c : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (h : (-1 : ZMod q) ^ c = 1) : Even c := by
  by_contra hnot
  have hc_odd : Odd c := Nat.not_even_iff_odd.mp hnot
  rw [hc_odd.neg_one_pow] at h
  have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
    have hadd : (1 : ZMod q) + 1 = 0 := by
      calc
        (1 : ZMod q) + 1 = (-1 : ZMod q) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hadd
  have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
  have hq2 := Nat.odd_iff.mp hq_odd
  have hq_ge2 := hq.two_le
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
  omega

private theorem selfContained_card_ne_one {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) (h1 : S.card = 1) : False := by
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
  have hqS : q ∈ ({q} : Finset ℕ) := Finset.mem_singleton_self q
  have hq_pr := (hSC.2.1 q hqS).1
  have hq_odd := (hSC.2.1 q hqS).2.1
  have ha1 := (hSC.2.1 q hqS).2.2
  rcases selfContained_v2_le_one_euler_form hSC with ⟨hall_ev, _⟩ |
      ⟨p, hpS, hα_odd, hp4, _, _, _⟩
  · have hσ_odd : Odd (σ 1 (q ^ a q)) := by
      rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_pr hq_odd]
      exact Nat.not_odd_iff_even.mpr (hall_ev q hqS)
    have hgt1 := sigma_prime_pow_gt_one hq_pr ha1
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (q ^ a q) ≠ 1)
    have hrS := selfContained_prime_dvd_sigma_mem hSC hqS hr_pr
      (odd_of_dvd_odd_nat hσ_odd hr_dvd) hr_dvd
    exact selfContained_prime_dvd_sigma_ne hSC hqS hr_pr hr_dvd (Finset.mem_singleton.mp hrS)
  · have hpq : p = q := Finset.mem_singleton.mp hpS
    subst hpq
    set t := (p + 1) / 2
    have hp5 : 5 ≤ p := by have := hq_pr.two_le; omega
    have h2t : p + 1 = 2 * t := by omega
    have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
    obtain ⟨r, hr_pr, hr_dvd_t⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hr_dvd_σ : r ∣ σ 1 (p ^ a p) :=
      dvd_trans (dvd_trans hr_dvd_t ⟨2, by rw [mul_comm, h2t]⟩)
        (one_add_dvd_sigma_one_prime_pow_of_odd hq_pr hα_odd)
    have hrS := selfContained_prime_dvd_sigma_mem hSC hqS hr_pr
      (odd_of_dvd_odd_nat ht_odd hr_dvd_t) hr_dvd_σ
    exact selfContained_prime_dvd_sigma_ne hSC hqS hr_pr hr_dvd_σ (Finset.mem_singleton.mp hrS)

private theorem selfContained_card_two_v2_zero_false {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) (h2 : S.card = 2)
    (hall_ev : ∀ q ∈ S, Even (a q)) : False := by
  obtain ⟨q₁, q₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
  have h1S : q₁ ∈ ({q₁, q₂} : Finset ℕ) := Finset.mem_insert_self q₁ {q₂}
  have h2S : q₂ ∈ ({q₁, q₂} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  have hq₁ := hSC.2.1 q₁ h1S
  have hq₂ := hSC.2.1 q₂ h2S
  have hd₁ : 3 ≤ a q₁ + 1 := by rcases hall_ev q₁ h1S with ⟨k, hk⟩; omega
  have hd₂ : 3 ≤ a q₂ + 1 := by rcases hall_ev q₂ h2S with ⟨k, hk⟩; omega
  have hpow : ∀ x y : ℕ, x ∈ ({q₁, q₂} : Finset ℕ) → y ∈ ({q₁, q₂} : Finset ℕ) → x ≠ y →
      ∃ k : ℕ, 1 ≤ k ∧ σ 1 (x ^ a x) = y ^ k := by
    intro x y hx hy hxy
    have hx_info := hSC.2.1 x hx
    have hσ_odd : Odd (σ 1 (x ^ a x)) := by
      rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hx_info.1 hx_info.2.1]
      exact Nat.not_odd_iff_even.mpr (hall_ev x hx)
    obtain ⟨k, hk⟩ := eq_prime_pow_of_prime_dvd_eq (p := y) (sigma_prime_pow_pos hx_info.1)
      fun r hr hdvd ↦ by
      have hrS := selfContained_prime_dvd_sigma_mem hSC hx hr
        (odd_of_dvd_odd_nat hσ_odd hdvd) hdvd
      have hr_ne := selfContained_prime_dvd_sigma_ne hSC hx hr hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hrS
      omega
    have hgt1 := sigma_prime_pow_gt_one hx_info.1 hx_info.2.2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      omega
    exact ⟨k, hk1, hk⟩
  obtain ⟨b, hb1, hσ₁⟩ := hpow q₁ q₂ h1S h2S hne
  obtain ⟨c, hc1, hσ₂⟩ := hpow q₂ q₁ h2S h1S hne.symm
  obtain ⟨r₁, hr₁_pr, _, hr₁_dvd, _, hord₁⟩ :=
    zsigmondy_orderOf_primitive hq₁.1 hq₁.2.1 hd₁
  rw [Nat.add_sub_cancel, hσ₁] at hr₁_dvd
  have hr₁_eq : r₁ = q₂ :=
    (Nat.prime_dvd_prime_iff_eq hr₁_pr hq₂.1).mp (hr₁_pr.dvd_of_dvd_pow hr₁_dvd)
  rw [hr₁_eq] at hord₁
  obtain ⟨r₂, hr₂_pr, _, hr₂_dvd, _, hord₂⟩ :=
    zsigmondy_orderOf_primitive hq₂.1 hq₂.2.1 hd₂
  rw [Nat.add_sub_cancel, hσ₂] at hr₂_dvd
  have hr₂_eq : r₂ = q₁ :=
    (Nat.prime_dvd_prime_iff_eq hr₂_pr hq₁.1).mp (hr₂_pr.dvd_of_dvd_pow hr₂_dvd)
  rw [hr₂_eq] at hord₂
  have hq₂b_one : (q₂ : ZMod q₁) ^ b = 1 := by
    have h := sigma_prime_pow_mod_self_eq_one hq₁.1 (e := a q₁)
    rw [hσ₁] at h
    simpa only [Nat.cast_pow] using h
  have hq₁c_one : (q₁ : ZMod q₂) ^ c = 1 := by
    have h := sigma_prime_pow_mod_self_eq_one hq₂.1 (e := a q₂)
    rw [hσ₂] at h
    simpa only [Nat.cast_pow] using h
  have hd₂_le_b : a q₂ + 1 ≤ b :=
    Nat.le_of_dvd (by omega) (hord₂ ▸ orderOf_dvd_iff_pow_eq_one.mpr hq₂b_one)
  have hd₁_le_c : a q₁ + 1 ≤ c :=
    Nat.le_of_dvd (by omega) (hord₁ ▸ orderOf_dvd_iff_pow_eq_one.mpr hq₁c_one)
  have hpinch : q₂ ^ (a q₂ + 1) < q₂ ^ (a q₂ + 1) :=
    calc
      q₂ ^ (a q₂ + 1) ≤ q₂ ^ b := Nat.pow_le_pow_right hq₂.1.pos hd₂_le_b
      _ = σ 1 (q₁ ^ a q₁) := hσ₁.symm
      _ < q₁ ^ (a q₁ + 1) := sigma_prime_pow_lt_pow_succ hq₁.1 hq₁.2.1
      _ ≤ q₁ ^ c := Nat.pow_le_pow_right hq₁.1.pos hd₁_le_c
      _ = σ 1 (q₂ ^ a q₂) := hσ₂.symm
      _ < q₂ ^ (a q₂ + 1) := sigma_prime_pow_lt_pow_succ hq₂.1 hq₂.2.1
  exact lt_irrefl _ hpinch

private theorem selfContained_card_two_v2_one_alpha_ge_five_false {p q α b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hα5 : 5 ≤ α) (hσp : σ 1 (p ^ α) = 2 * q ^ b) : False := by
  set u := (α + 1) / 2
  have hu3 : 3 ≤ u := by omega
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  have hα_eq : α + 1 = u * 2 := by omega
  have hfac : σ 1 (p ^ α) = σ 1 (p ^ (u - 1)) * (p ^ u + 1) := by
    rw [sigma_one_prime_pow hp, sigma_one_prime_pow hp, Nat.sub_add_cancel (by omega : 1 ≤ u),
      hα_eq, geom_sum_range_mul_nat]
    have h2 : ∑ j ∈ range 2, (p ^ u) ^ j = p ^ u + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
    rw [h2]
  have hpu_odd : Odd (p ^ u) := (Nat.odd_iff.mpr (by omega)).pow
  have hpu_even : 2 ∣ p ^ u + 1 := by
    rcases hpu_odd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  set t := (p ^ u + 1) / 2
  have h2t : p ^ u + 1 = 2 * t := by omega
  have hprod_eq : σ 1 (p ^ (u - 1)) * t = q ^ b := by
    have h1 : 2 * (σ 1 (p ^ (u - 1)) * t) = 2 * q ^ b := by
      calc
        2 * (σ 1 (p ^ (u - 1)) * t) = σ 1 (p ^ (u - 1)) * (2 * t) := by ring
        _ = σ 1 (p ^ (u - 1)) * (p ^ u + 1) := by rw [← h2t]
        _ = σ 1 (p ^ α) := hfac.symm
        _ = 2 * q ^ b := hσp
    exact Nat.mul_left_cancel (by decide : 0 < 2) h1
  have hσu_gt1 : 1 < σ 1 (p ^ (u - 1)) := sigma_prime_pow_gt_one hp (by omega)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have ht_gt1 : 1 < t := by
    have hpu_ge : 5 ≤ p ^ u := le_trans hp5 (Nat.le_self_pow (by omega) p)
    omega
  have hq_dvd_σu : q ∣ σ 1 (p ^ (u - 1)) := by
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (p ^ (u - 1)) ≠ 1)
    have hr_eq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr_pr hq).mp
        (hr_pr.dvd_of_dvd_pow (dvd_trans hr_dvd ⟨t, hprod_eq.symm⟩))
    rwa [← hr_eq]
  have hq_dvd_t : q ∣ t := by
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hr_eq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr_pr hq).mp
        (hr_pr.dvd_of_dvd_pow (dvd_trans hr_dvd ⟨σ 1 (p ^ (u - 1)), by rw [mul_comm, hprod_eq]⟩))
    rwa [← hr_eq]
  have hq_dvd_sub : q ∣ p ^ u - 1 := by
    have h1 : 1 + (p - 1) * σ 1 (p ^ (u - 1)) = p ^ u := by
      have h := one_add_pred_mul_sigma_one_prime_pow hp (u - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h
    have hsub : p ^ u - 1 = (p - 1) * σ 1 (p ^ (u - 1)) := by omega
    rw [hsub]
    exact dvd_mul_of_dvd_right hq_dvd_σu _
  have hq_dvd_add : q ∣ p ^ u + 1 := dvd_trans hq_dvd_t ⟨2, by rw [mul_comm, h2t]⟩
  have hq_dvd_2 : q ∣ 2 := by
    have h1_le : 1 ≤ p ^ u := one_le_pow₀ hp.one_le
    have hdiff : (p ^ u + 1) - (p ^ u - 1) = 2 := by omega
    rw [← hdiff]
    exact Nat.dvd_sub hq_dvd_add hq_dvd_sub
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd_2
  have := Nat.odd_iff.mp hq_odd
  have := hq.two_le
  omega

private theorem selfContained_card_two_v2_one_alpha_eq_one_false {p q b c e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hb1 : 1 ≤ b) (_hc1 : 1 ≤ c) (he1 : 1 ≤ e)
    (hσp : p + 1 = 2 * q ^ b) (hσq : σ 1 (q ^ (2 * e)) = p ^ c) : False := by
  have hp_neg1 : (p : ZMod q) = -1 := by
    have h0 : ((p + 1 : ℕ) : ZMod q) = 0 := by
      rw [hσp]
      exact (ZMod.natCast_eq_zero_iff _ q).mpr (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 2)
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpc_one : (p : ZMod q) ^ c = 1 := by
    have h := sigma_prime_pow_mod_self_eq_one hq (e := 2 * e)
    rw [hσq] at h
    simpa only [Nat.cast_pow] using h
  rw [hp_neg1] at hpc_one
  have hc_even : Even c := even_of_neg_one_pow_eq_one_zmod hq hq_odd hpc_one
  rcases hc_even with ⟨c', hc'⟩
  have hqb_dvd_pc1 : q ^ b ∣ p ^ c - 1 := by
    have hqb_dvd_p1 : q ^ b ∣ p + 1 := ⟨2, by rw [mul_comm, hσp]⟩
    have hp1_dvd_p2 : p + 1 ∣ p ^ 2 - 1 := by
      refine ⟨p - 1, ?_⟩
      have hp1 := hp.one_le
      zify [hp1, one_le_pow₀ hp1]
      ring
    have hp2_dvd_pc : p ^ 2 - 1 ∣ p ^ c - 1 := by
      have hp1 := hp.one_le
      have hpow : p ^ c = (p ^ 2) ^ c' := by rw [← pow_mul]; congr 1; omega
      rw [hpow, ← Int.natCast_dvd_natCast, Nat.cast_sub (one_le_pow₀ hp1),
        Nat.cast_sub (one_le_pow₀ (one_le_pow₀ hp1))]
      simp only [Nat.cast_pow, Nat.cast_one]
      simpa only [one_pow] using sub_dvd_pow_sub_pow ((p : ℤ) ^ 2) 1 c'
    exact dvd_trans hqb_dvd_p1 (dvd_trans hp1_dvd_p2 hp2_dvd_pc)
  have hpc1_eq : p ^ c - 1 = q * ∑ i ∈ range (2 * e), q ^ i := by
    have h := sigma_one_prime_pow hq (2 * e)
    rw [hσq, Finset.sum_range_succ', pow_zero] at h
    have hfactor : ∑ i ∈ range (2 * e), q ^ (i + 1) = q * ∑ i ∈ range (2 * e), q ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    omega
  have hnot_q_sum : ¬ (q ∣ ∑ i ∈ range (2 * e), q ^ i) := by
    have h2e_pos : 1 ≤ 2 * e := by omega
    have hsum : ∑ i ∈ range (2 * e), q ^ i = (∑ i ∈ range (2 * e - 1), q ^ (i + 1)) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel h2e_pos, Finset.sum_range_succ', pow_zero]
    rw [hsum]
    intro hdvd
    have hmul : q ∣ ∑ i ∈ range (2 * e - 1), q ^ (i + 1) :=
      Finset.dvd_sum fun i _ ↦ dvd_pow_self q (Nat.succ_ne_zero i)
    exact hq.not_dvd_one ((Nat.dvd_add_right hmul).mp hdvd)
  have hb_eq1 : b = 1 := by
    by_contra hne1
    have hb2 : 2 ≤ b := by omega
    have hq2_dvd : q * q ∣ q * ∑ i ∈ range (2 * e), q ^ i := by
      rw [← sq, ← hpc1_eq]
      exact dvd_trans (pow_dvd_pow q hb2) hqb_dvd_pc1
    exact hnot_q_sum ((mul_dvd_mul_iff_left hq.ne_zero).mp hq2_dvd)
  rw [hb_eq1, pow_one] at hσp
  obtain ⟨r, hr_pr, _, hr_dvd, hr_mod, _⟩ :=
    zsigmondy_orderOf_primitive hq hq_odd (by omega : 3 ≤ 2 * e + 1)
  rw [Nat.add_sub_cancel, hσq] at hr_dvd
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp (hr_pr.dvd_of_dvd_pow hr_dvd)
  rw [hr_eq] at hr_mod
  have h2e1_dvd_p1 : 2 * e + 1 ∣ p - 1 := by
    have hmod_eq : p ≡ 1 [MOD (2 * e + 1)] := by
      change p % (2 * e + 1) = 1 % (2 * e + 1)
      rw [hr_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * e + 1)]
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hmod_eq.symm
  have hp1_eq : p - 1 = 2 * (q - 1) := by have := hq.two_le; omega
  rw [hp1_eq] at h2e1_dvd_p1
  have h2e1_dvd_q1 : 2 * e + 1 ∣ q - 1 := by
    have hcop : Nat.Coprime (2 * e + 1) 2 := (Nat.odd_iff.mpr (by omega)).coprime_two_right
    exact hcop.dvd_of_dvd_mul_left h2e1_dvd_p1
  obtain ⟨ℓ, hℓ_pr, hℓ_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * e + 1 ≠ 1)
  have hℓ_dvd_q1 : ℓ ∣ q - 1 := dvd_trans hℓ_dvd h2e1_dvd_q1
  have hℓ_dvd_σq : ℓ ∣ σ 1 (q ^ (2 * e)) := by
    have h1 : ℓ ^ 1 ∣ σ 1 (q ^ (2 * e)) :=
      sigma_one_prime_pow_dvd_of_prime_pow_dvd hq hℓ_dvd_q1 (by simpa only [pow_one] using hℓ_dvd)
    simpa only [pow_one] using h1
  rw [hσq] at hℓ_dvd_σq
  have hℓ_eq_p : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ_pr hp).mp (hℓ_pr.dvd_of_dvd_pow hℓ_dvd_σq)
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hℓ_le : ℓ ≤ q - 1 := Nat.le_of_dvd (by omega) hℓ_dvd_q1
  omega

/-- **[Theorem B1 — Unconditional cardinality lower bound]**:
Every self-contained odd-sigma system satisfies `3 ≤ S.card`. -/
theorem selfContained_card_ge_three {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) : 3 ≤ S.card := by
  by_contra hlt
  have hpos : 0 < S.card := Finset.card_pos.mpr hSC.1
  have hcases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h1 | h2
  · exact selfContained_card_ne_one hSC h1
  · rcases selfContained_v2_le_one_euler_form hSC with ⟨hall_ev, _⟩ |
        ⟨p, hpS, hα_odd, hp4, hα4, hrest_ev, hv1⟩
    · exact selfContained_card_two_v2_zero_false hSC h2 hall_ev
    · have herase_card : (S.erase p).card = 1 := by
        rw [Finset.card_erase_of_mem hpS, h2]
      obtain ⟨q, hq_erase⟩ := Finset.card_eq_one.mp herase_card
      have hq_in_erase : q ∈ S.erase p := by rw [hq_erase]; exact Finset.mem_singleton_self q
      have hqp : q ≠ p := (Finset.mem_erase.mp hq_in_erase).1
      have hqS : q ∈ S := (Finset.mem_erase.mp hq_in_erase).2
      have hS_eq : S = {p, q} := by
        rw [← Finset.insert_erase hpS, hq_erase]
      have hp_info := hSC.2.1 p hpS
      have hq_info := hSC.2.1 q hqS
      have hq_even := hrest_ev q hqS hqp
      rcases hq_even with ⟨e, he⟩
      have he1 : 1 ≤ e := by omega
      have haq_eq : a q = 2 * e := by omega
      have hσq_odd : Odd (σ 1 (q ^ a q)) := by
        rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_info.1 hq_info.2.1]
        exact Nat.not_odd_iff_even.mpr ⟨e, he⟩
      obtain ⟨c, hσq⟩ := eq_prime_pow_of_prime_dvd_eq (p := p) (sigma_prime_pow_pos hq_info.1)
        fun r hr hdvd ↦ by
          have hrS := selfContained_prime_dvd_sigma_mem hSC hqS hr
            (odd_of_dvd_odd_nat hσq_odd hdvd) hdvd
          have hr_ne := selfContained_prime_dvd_sigma_ne hSC hqS hr hdvd
          rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hrS
          rcases hrS with rfl | rfl
          · rfl
          · exact absurd rfl hr_ne
      have hc1 : 1 ≤ c := by
        have hgt1 := sigma_prime_pow_gt_one hq_info.1 hq_info.2.2
        by_contra h0
        have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hσq
        omega
      have hσp_v2 : (σ 1 (p ^ a p)).factorization 2 = 1 := by
        have hnz : ∀ x ∈ S, σ 1 (x ^ a x) ≠ 0 :=
          fun x hx ↦ (sigma_prime_pow_pos (hSC.2.1 x hx).1).ne'
        rw [factorization_prod_apply S (fun x ↦ σ 1 (x ^ a x)) 2 hnz, hS_eq,
          Finset.sum_pair hqp.symm] at hv1
        have hq_v2 : (σ 1 (q ^ a q)).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦
            (Nat.not_even_iff_odd.mpr hσq_odd) (even_iff_two_dvd.mpr h2))
        omega
      have h2_dvd_σp : 2 ∣ σ 1 (p ^ a p) :=
        (Nat.prime_two.dvd_iff_one_le_factorization (sigma_prime_pow_pos hp_info.1).ne').mpr
          (by omega)
      have hnot4_σp : ¬ (4 ∣ σ 1 (p ^ a p)) := fun h4 ↦ by
        have hge2 : 2 ≤ (σ 1 (p ^ a p)).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (sigma_prime_pow_pos hp_info.1).ne').mp
            (by simpa using h4)
        omega
      set M := σ 1 (p ^ a p) / 2
      have h2M : σ 1 (p ^ a p) = 2 * M := (Nat.mul_div_cancel' h2_dvd_σp).symm
      have hM_odd : Odd M := Nat.odd_iff.mpr (by omega)
      have hM_pos : 0 < M := by have := sigma_prime_pow_pos hp_info.1 (e := a p); omega
      obtain ⟨b, hM_eq⟩ := eq_prime_pow_of_prime_dvd_eq (p := q) hM_pos fun r hr hdvd ↦ by
        have hr_dvd_σp : r ∣ σ 1 (p ^ a p) := dvd_trans hdvd ⟨2, by rw [mul_comm, ← h2M]⟩
        have hrS := selfContained_prime_dvd_sigma_mem hSC hpS hr
          (odd_of_dvd_odd_nat hM_odd hdvd) hr_dvd_σp
        have hr_ne := selfContained_prime_dvd_sigma_ne hSC hpS hr hr_dvd_σp
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hrS
        rcases hrS with rfl | rfl
        · exact absurd rfl hr_ne
        · rfl
      have hσp : σ 1 (p ^ a p) = 2 * q ^ b := by rw [h2M, hM_eq]
      have hb1 : 1 ≤ b := by
        have hp5 : 5 ≤ p := by have := hp_info.1.two_le; omega
        have hp1_dvd : p + 1 ∣ σ 1 (p ^ a p) :=
          one_add_dvd_sigma_one_prime_pow_of_odd hp_info.1 hα_odd
        have hge6 : 6 ≤ σ 1 (p ^ a p) :=
          le_trans (by omega) (Nat.le_of_dvd (sigma_prime_pow_pos hp_info.1) hp1_dvd)
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, mul_one] at hσp
        omega
      by_cases hα5 : 5 ≤ a p
      · exact selfContained_card_two_v2_one_alpha_ge_five_false hp_info.1 hq_info.1 hq_info.2.1
          hp4 hα4 hα5 hσp
      · have hα1 : a p = 1 := by omega
        rw [hα1, sigma_one_prime_pow hp_info.1] at hσp
        have hσp1 : p + 1 = 2 * q ^ b := by
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            pow_zero, pow_one, add_comm] using hσp
        rw [haq_eq] at hσq
        exact selfContained_card_two_v2_one_alpha_eq_one_false hp_info.1 hq_info.1 hq_info.2.1
          hb1 hc1 he1 hσp1 hσq

/-! ### Block 4 — Theorem B2 (Divisor-Count Lower Bound) -/

/-- **[Theorem B2 — Unconditional divisor-count lower bound]**:
For every self-contained odd-sigma system `(S, a)` and every `q ∈ S`,
the number of divisors of `a q + 1` is bounded above by `S.card`. -/
theorem selfContained_divisors_card_le_card {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) {q : ℕ} (hq : q ∈ S) :
    (a q + 1).divisors.card ≤ S.card := by
  classical
  have hq_info := hSC.2.1 q hq
  set D := (a q + 1).divisors.erase 1
  have h1_mem : 1 ∈ (a q + 1).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero _⟩
  have hD_card : D.card + 1 = (a q + 1).divisors.card := Finset.card_erase_add_one h1_mem
  have hS_card : (S.erase q).card + 1 = S.card := Finset.card_erase_add_one hq
  have hex : ∀ d ∈ D, ∃ r ∈ S.erase q, orderOf (q : ZMod r) = d := by
    intro d hd
    have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hd_dvd : d ∣ a q + 1 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos _)
    by_cases hd3 : 3 ≤ d
    · obtain ⟨r, hr_pr, hr_odd, hr_dvd_d, _, hord⟩ :=
        zsigmondy_orderOf_primitive hq_info.1 hq_info.2.1 hd3
      have hr_dvd_σ : r ∣ σ 1 (q ^ a q) :=
        dvd_trans hr_dvd_d (sigma_prime_pow_dvd_of_succ_dvd hq_info.1 (by omega) hd_dvd)
      have hrS := selfContained_prime_dvd_sigma_mem hSC hq hr_pr hr_odd hr_dvd_σ
      have hr_ne := selfContained_prime_dvd_sigma_ne hSC hq hr_pr hr_dvd_σ
      exact ⟨r, Finset.mem_erase.mpr ⟨hr_ne, hrS⟩, hord⟩
    · have hd2 : d = 2 := by omega
      subst hd2
      have hα_odd : Odd (a q) := by
        rcases hd_dvd with ⟨k, hk⟩
        exact Nat.odd_iff.mpr (by omega)
      have hq4 : q % 4 = 1 := by
        rcases selfContained_v2_le_one_euler_form hSC with ⟨hall_ev, _⟩ |
            ⟨p, _, _, hp4, _, hrest_ev, _⟩
        · exact absurd (hall_ev q hq) (Nat.not_even_iff_odd.mpr hα_odd)
        · by_cases hqp : q = p
          · rwa [hqp]
          · exact absurd (hrest_ev q hq hqp) (Nat.not_even_iff_odd.mpr hα_odd)
      have hq5 : 5 ≤ q := by have := hq_info.1.two_le; omega
      set t := (q + 1) / 2
      have h2t : q + 1 = 2 * t := by omega
      have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
      obtain ⟨r, hr_pr, hr_dvd_t⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
      have hr_odd : Odd r := odd_of_dvd_odd_nat ht_odd hr_dvd_t
      have hr_dvd_q1 : r ∣ q + 1 := dvd_trans hr_dvd_t ⟨2, by rw [mul_comm, h2t]⟩
      have hr_dvd_σ : r ∣ σ 1 (q ^ a q) :=
        dvd_trans hr_dvd_q1 (one_add_dvd_sigma_one_prime_pow_of_odd hq_info.1 hα_odd)
      have hrS := selfContained_prime_dvd_sigma_mem hSC hq hr_pr hr_odd hr_dvd_σ
      have hr_ne := selfContained_prime_dvd_sigma_ne hSC hq hr_pr hr_dvd_σ
      have hq_neg1 : (q : ZMod r) = -1 := by
        have h0 : ((q + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd_q1
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hord_dvd : orderOf (q : ZMod r) ∣ 2 := by
        rw [orderOf_dvd_iff_pow_eq_one, hq_neg1]
        norm_num
      have hord_pos : 0 < orderOf (q : ZMod r) := Nat.pos_of_dvd_of_pos hord_dvd (by decide)
      have hord_ne1 : orderOf (q : ZMod r) ≠ 1 := by
        intro h1
        have hq1 : (q : ZMod r) = 1 := by
          simpa only [h1, pow_one] using pow_orderOf_eq_one (q : ZMod r)
        rw [hq_neg1] at hq1
        have h2zero : ((2 : ℕ) : ZMod r) = 0 := by
          have hadd : (1 : ZMod r) + 1 = 0 := by
            calc
              (1 : ZMod r) + 1 = (-1 : ZMod r) + 1 := by rw [hq1]
              _ = 0 := neg_add_cancel 1
          simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hadd
        have hr_dvd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2zero
        have := Nat.le_of_dvd (by decide) hr_dvd2
        have := Nat.odd_iff.mp hr_odd
        have := hr_pr.two_le
        omega
      have hord_eq2 : orderOf (q : ZMod r) = 2 := by
        have hle := Nat.le_of_dvd (by decide) hord_dvd
        omega
      exact ⟨r, Finset.mem_erase.mpr ⟨hr_ne, hrS⟩, hord_eq2⟩
  let f : ℕ → ℕ := fun d ↦ if h : d ∈ D then Classical.choose (hex d h) else 0
  have hf_eq : ∀ d (hd : d ∈ D), f d = Classical.choose (hex d hd) := fun d hd ↦ by
    dsimp only [f]
    split_ifs
    rfl
  have hf_mem : ∀ d ∈ D, f d ∈ S.erase q := fun d hd ↦ by
    rw [hf_eq d hd]
    exact (Classical.choose_spec (hex d hd)).1
  have hf_ord : ∀ d ∈ D, orderOf (q : ZMod (f d)) = d := fun d hd ↦ by
    rw [hf_eq d hd]
    exact (Classical.choose_spec (hex d hd)).2
  have hf_inj : Set.InjOn f D := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := hf_ord d₁ hd₁
    have h2 := hf_ord d₂ hd₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have hle : D.card ≤ (S.erase q).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  omega

/-- At `S.card = 3` and `v₂ = 1`, the Euler exponent `a p` is unconditionally forced to be `1`. -/
theorem selfContained_card_three_v2_one_alpha_eq_one {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) (hcard : S.card = 3)
    {p : ℕ} (hp : p ∈ S) (hα_odd : Odd (a p)) :
    a p = 1 := by
  have hα4 : a p % 4 = 1 := by
    rcases selfContained_v2_le_one_euler_form hSC with ⟨hall_ev, _⟩ |
        ⟨p', _, _, _, hα4', hrest_ev, _⟩
    · exact absurd (hall_ev p hp) (Nat.not_even_iff_odd.mpr hα_odd)
    · by_cases hpp : p = p'
      · rwa [hpp]
      · exact absurd (hrest_ev p hp hpp) (Nat.not_even_iff_odd.mpr hα_odd)
  by_contra hne1
  have hα5 : 5 ≤ a p := by omega
  set u := (a p + 1) / 2
  have hu3 : 3 ≤ u := by omega
  have h2u : a p + 1 = 2 * u := by omega
  have hsub : ({1, 2, u, 2 * u} : Finset ℕ) ⊆ (a p + 1).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨u, h2u⟩, by omega⟩
    · exact ⟨⟨2, by rw [mul_comm, h2u]⟩, by omega⟩
    · exact ⟨⟨1, by omega⟩, by omega⟩
  have h4 : ({1, 2, u, 2 * u} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hdiv_le : (a p + 1).divisors.card ≤ 3 :=
    hcard ▸ selfContained_divisors_card_le_card hSC hp
  have h4_le : 4 ≤ (a p + 1).divisors.card := h4 ▸ Finset.card_le_card hsub
  omega

/-- **Unconditional OPN corollary of Theorem B2**: for every odd perfect number `n` and every
prime factor `q ∣ n`, `d(v_q(n) + 1) ≤ ω(n)`. -/
theorem odd_perfect_divisors_card_le_omega {n q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors) :
    (n.factorization q + 1).divisors.card ≤ omega n :=
  selfContained_divisors_card_le_card (odd_perfect_selfContained hodd hperf) hq

/-! ### Block 5 — Theorem B3 (Fermat-Prime Anti-Sink) -/

/-- **[Theorem B3 — Fermat-prime anti-sink]**:
For every self-contained odd-sigma system `(S, a)` and every `q ∈ S` with `Even (a q)`,
`σ 1 (q ^ a q)` has at least one prime divisor `r ∈ S` that is not a Fermat prime `2 ^ m + 1`. -/
theorem selfContained_fermat_prime_anti_sink {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) {q : ℕ} (hq : q ∈ S) (heven : Even (a q)) :
    ∃ r ∈ S, r ∣ σ 1 (q ^ a q) ∧ ∀ m : ℕ, r ≠ 2 ^ m + 1 := by
  by_contra hno
  push Not at hno
  have hq_pr := (hSC.2.1 q hq).1
  have hq_odd := (hSC.2.1 q hq).2.1
  have ha1 := (hSC.2.1 q hq).2.2
  have hσ_pos := sigma_prime_pow_pos hq_pr (e := a q)
  have hσ_odd : Odd (σ 1 (q ^ a q)) := by
    rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_pr hq_odd]
    exact Nat.not_odd_iff_even.mpr heven
  have ha_succ_odd : Odd (a q + 1) := by rcases heven with ⟨e, he⟩; exact ⟨e, by omega⟩
  have hfac_le : (σ 1 (q ^ a q)).factorization ≤ (a q + 1).factorization := by
    intro r
    by_cases hr : r.Prime
    · by_cases hr_dvd : r ∣ σ 1 (q ^ a q)
      · have hr_odd : Odd r := odd_of_dvd_odd_nat hσ_odd hr_dvd
        have hr_gt2 : 2 < r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
        have hrS := selfContained_prime_dvd_sigma_mem hSC hq hr hr_odd hr_dvd
        have hr_ne := selfContained_prime_dvd_sigma_ne hSC hq hr hr_dvd
        obtain ⟨m, hm⟩ := hno r hrS hr_dvd
        have : Fact r.Prime := ⟨hr⟩
        have hq_ne0 : (q : ZMod r) ≠ 0 := by
          intro h0
          have hr_dvd_q : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp h0
          exact hr_ne ((Nat.prime_dvd_prime_iff_eq hr hq_pr).mp hr_dvd_q)
        have hflt : (q : ZMod r) ^ (2 ^ m) = 1 := by
          have hr1 : r - 1 = 2 ^ m := by omega
          rw [← hr1]
          exact ZMod.pow_card_sub_one_eq_one hq_ne0
        have hqpow : (q : ZMod r) ^ (a q + 1) = 1 := by
          have h1 := one_add_pred_mul_sigma_one_prime_pow hq_pr (a q)
          have hcast : ((1 + (q - 1) * σ 1 (q ^ a q) : ℕ) : ZMod r) =
              ((q ^ (a q + 1) : ℕ) : ZMod r) := congrArg Nat.cast h1
          have hzero : (((q - 1) * σ 1 (q ^ a q) : ℕ) : ZMod r) = 0 :=
            (ZMod.natCast_eq_zero_iff _ r).mpr (dvd_mul_of_dvd_right hr_dvd _)
          push_cast at hcast
          rw [Nat.cast_mul] at hzero
          rw [hzero, add_zero] at hcast
          exact hcast.symm
        have hord_dvd1 : orderOf (q : ZMod r) ∣ 1 := by
          have h1 : orderOf (q : ZMod r) ∣ 2 ^ m := orderOf_dvd_iff_pow_eq_one.mpr hflt
          have h2 : orderOf (q : ZMod r) ∣ a q + 1 := orderOf_dvd_iff_pow_eq_one.mpr hqpow
          have hcop : Nat.Coprime (2 ^ m) (a q + 1) :=
            ha_succ_odd.coprime_two_right.symm.pow_left m
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd h1 h2
        have hq_one : (q : ZMod r) = 1 := by
          simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp hord_dvd1
        have hr_dvd_q1 : r ∣ q - 1 := by
          refine (ZMod.natCast_eq_zero_iff (q - 1) r).mp ?_
          rw [Nat.cast_sub hq_pr.one_le, Nat.cast_one, hq_one, sub_self]
        have hlte :=
          lte_multiplicity_sigma_prime_pow_via_padic_log (α := a q) hq_pr hr hr_gt2 hr_dvd_q1
        rw [Nat.multiplicity_eq_factorization hr, Nat.multiplicity_eq_factorization hr] at hlte
        exact le_of_eq hlte
      · rw [Nat.factorization_eq_zero_of_not_dvd hr_dvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _
  have hσ_dvd : σ 1 (q ^ a q) ∣ a q + 1 :=
    (Nat.factorization_le_iff_dvd hσ_pos.ne' (Nat.succ_ne_zero _)).mp hfac_le
  have hσ_le : σ 1 (q ^ a q) ≤ a q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hσ_dvd
  have hσ_gt : a q + 1 < σ 1 (q ^ a q) := by
    rw [sigma_one_prime_pow hq_pr]
    calc
      a q + 1 = ∑ _i ∈ range (a q + 1), 1 := by simp
      _ < ∑ i ∈ range (a q + 1), q ^ i :=
        Finset.sum_lt_sum (fun i _ ↦ Nat.one_le_pow i q hq_pr.pos)
          ⟨1, Finset.mem_range.mpr (by omega), by simpa only [pow_one] using hq_pr.one_lt⟩
  omega

/-! ### Block 6 — Theorem B5 (Universal `ℓ ∈ S` for ALL Odd Primes `ℓ ≥ 3`) -/

private theorem zmod3_two_not_isSquare : ¬ IsSquare (2 : ZMod 3) := by decide

private theorem not_isSquare_three_zmod_of_mod4_eq1_dvd_add1 {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (h3 : 3 ∣ p + 1) : ¬ IsSquare (3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change ¬ IsSquare ((3 : ℕ) : ZMod p)
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (3 : ℕ) ≠ 2)]
  have hp3 : p % 3 = 2 := by omega
  have hp_cast : (p : ZMod 3) = (2 : ZMod 3) := by
    rw [← ZMod.natCast_mod p 3, hp3]
    rfl
  rw [hp_cast]
  exact zmod3_two_not_isSquare

/-- **[Theorem B5 — Universal odd-prime membership (`ℓ ∈ S` for ALL odd primes `ℓ ≥ 3`)]**:
For every self-contained odd-sigma system `(S, a)` and every odd prime `ℓ`, if `ℓ ∣ a q + 1`
for every `q ∈ S` with `Even (a q)`, then `ℓ ∈ S`. -/
theorem selfContained_all_even_exp_dvd_succ_imp_ell_mem {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hdvd : ∀ q ∈ S, Even (a q) → ℓ ∣ a q + 1) :
    ℓ ∈ S := by
  by_contra hℓ_not
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
  have hσ_phi : ∀ q : ℕ, q.Prime →
      (σ 1 (q ^ (ℓ - 1)) : ℤ) = (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) := by
    intro q hq
    rw [cyclotomic_sigma_factorization q (ℓ - 1) hq, Nat.sub_add_cancel (by omega : 1 ≤ ℓ),
      hℓ.divisors]
    have her : ({1, ℓ} : Finset ℕ).erase 1 = {ℓ} :=
      Finset.erase_insert (by simp only [Finset.mem_singleton]; omega)
    rw [her, Finset.prod_singleton]
  have hno_mod1 : ∀ q ∈ S, Even (a q) → q % ℓ ≠ 1 := by
    intro q hq hq_ev hmod1
    have hq_pr := (hSC.2.1 q hq).1
    have hℓ_dvd_q1 : ℓ ∣ q - 1 := by
      have hmeq : q ≡ 1 [MOD ℓ] := by
        change q % ℓ = 1 % ℓ
        rw [hmod1, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      exact (Nat.modEq_iff_dvd' hq_pr.one_le).mp hmeq.symm
    have hℓ_dvd_σ : ℓ ∣ σ 1 (q ^ a q) := by
      have h1 : ℓ ^ 1 ∣ σ 1 (q ^ a q) :=
        sigma_one_prime_pow_dvd_of_prime_pow_dvd hq_pr hℓ_dvd_q1
          (by simpa only [pow_one] using hdvd q hq hq_ev)
      simpa only [pow_one] using h1
    exact hℓ_not (selfContained_prime_dvd_sigma_mem hSC hq hℓ hℓ_odd hℓ_dvd_σ)
  have hprime_phi : ∀ q ∈ S, Even (a q) → ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (ℓ - 1)) →
      r ∈ S ∧ r % ℓ = 1 := by
    intro q hq hq_ev r hr hr_dvd
    have hq_pr := (hSC.2.1 q hq).1
    have hq_odd := (hSC.2.1 q hq).2.1
    have hσ_odd : Odd (σ 1 (q ^ (ℓ - 1))) := by
      rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_pr hq_odd]
      exact Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr (by have := Nat.odd_iff.mp hℓ_odd; omega))
    have hr_odd : Odd r := odd_of_dvd_odd_nat hσ_odd hr_dvd
    have hr_dvd_σq : r ∣ σ 1 (q ^ a q) :=
      dvd_trans hr_dvd (sigma_prime_pow_dvd_of_succ_dvd hq_pr (by omega) (hdvd q hq hq_ev))
    have hrS := selfContained_prime_dvd_sigma_mem hSC hq hr hr_odd hr_dvd_σq
    have hr_ne_ℓ : r ≠ ℓ := fun h ↦ hℓ_not (h ▸ hrS)
    have hr_phi : (r : ℤ) ∣ (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) := by
      rw [← hσ_phi q hq_pr]
      exact Int.natCast_dvd_natCast.mpr hr_dvd
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq_pr hq_odd hℓ3 hr hr_phi with
        hmod1 | ⟨hr_dvd_ℓ, _, _⟩
    · exact ⟨hrS, hmod1⟩
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hr_dvd_ℓ) hr_ne_ℓ
  rcases selfContained_v2_le_one_euler_form hSC with ⟨hall_ev, _⟩ |
      ⟨p, hpS, hα_odd, hp4, _, hrest_ev, _⟩
  · obtain ⟨q, hqS⟩ := hSC.1
    have hgt1 := sigma_prime_pow_gt_one (hSC.2.1 q hqS).1 (by omega : 1 ≤ ℓ - 1)
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (q ^ (ℓ - 1)) ≠ 1)
    obtain ⟨hrS, hr_mod1⟩ := hprime_phi q hqS (hall_ev q hqS) r hr_pr hr_dvd
    exact hno_mod1 r hrS (hall_ev r hrS) hr_mod1
  · have hp_pr := (hSC.2.1 p hpS).1
    have hp5 : 5 ≤ p := by have := hp_pr.two_le; omega
    set t := (p + 1) / 2
    have h2t : p + 1 = 2 * t := by omega
    have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
    obtain ⟨q, hq_pr, hq_dvd_t⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hq_odd : Odd q := odd_of_dvd_odd_nat ht_odd hq_dvd_t
    have hq_dvd_p1 : q ∣ p + 1 := dvd_trans hq_dvd_t ⟨2, by rw [mul_comm, h2t]⟩
    have hq_dvd_σp : q ∣ σ 1 (p ^ a p) :=
      dvd_trans hq_dvd_p1 (one_add_dvd_sigma_one_prime_pow_of_odd hp_pr hα_odd)
    have hqS := selfContained_prime_dvd_sigma_mem hSC hpS hq_pr hq_odd hq_dvd_σp
    have hqp := selfContained_prime_dvd_sigma_ne hSC hpS hq_pr hq_dvd_σp
    have hq_ev := hrest_ev q hqS hqp
    obtain ⟨c, hσq⟩ := eq_prime_pow_of_prime_dvd_eq (p := p) (sigma_prime_pow_pos hq_pr)
      fun r hr hdvd_r ↦ by
        obtain ⟨hrS, hr_mod1⟩ := hprime_phi q hqS hq_ev r hr hdvd_r
        by_contra hrp
        exact hno_mod1 r hrS (hrest_ev r hrS hrp) hr_mod1
    have hc1 : 1 ≤ c := by
      have hgt1 := sigma_prime_pow_gt_one hq_pr (by omega : 1 ≤ ℓ - 1)
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero] at hσq
      omega
    have hp_neg1 : (p : ZMod q) = -1 := by
      have h0 : ((p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_p1
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hpc_one : (p : ZMod q) ^ c = 1 := by
      have h := sigma_prime_pow_mod_self_eq_one hq_pr (e := ℓ - 1)
      rw [hσq] at h
      simpa only [Nat.cast_pow] using h
    rw [hp_neg1] at hpc_one
    obtain ⟨k, hk⟩ := even_of_neg_one_pow_eq_one_zmod hq_pr hq_odd hpc_one
    have hsq : σ 1 (q ^ (ℓ - 1)) = (p ^ k) ^ 2 := by
      rw [hσq, ← pow_mul]
      congr 1
      omega
    by_cases hq5 : 5 ≤ q
    · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq_pr hq5 hℓ_odd hℓ3 hsq
    · have hq3 : q = 3 := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
      subst hq3
      have hp_dvd_σ3 : p ∣ σ 1 (3 ^ (ℓ - 1)) := by
        rw [hσq]
        exact dvd_pow_self p (by omega)
      have h3pow : (3 : ZMod p) ^ ℓ = 1 := by
        have h1 : 1 + (3 - 1) * σ 1 (3 ^ (ℓ - 1)) = 3 ^ ℓ := by
          have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (ℓ - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h
        have hcast : ((1 + (3 - 1) * σ 1 (3 ^ (ℓ - 1)) : ℕ) : ZMod p) = ((3 ^ ℓ : ℕ) : ZMod p) :=
          congrArg Nat.cast h1
        have hzero : ((2 * σ 1 (3 ^ (ℓ - 1)) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_of_dvd_right hp_dvd_σ3 2)
        push_cast at hcast hzero
        rw [hzero, add_zero] at hcast
        exact hcast.symm
      have hsq3 : IsSquare (3 : ZMod p) := by
        rcases hℓ_odd with ⟨j, hj⟩
        refine ⟨(3 : ZMod p) ^ (j + 1), ?_⟩
        rw [← pow_add]
        have heq : j + 1 + (j + 1) = ℓ + 1 := by omega
        rw [heq, pow_succ, h3pow, one_mul]
      exact not_isSquare_three_zmod_of_mod4_eq1_dvd_add1 hp_pr hp4 hq_dvd_p1 hsq3

/-- **Unconditional OPN corollary of Theorem B5 (universal Kanold generalization)**:
for EVERY odd prime `ℓ ≥ 3` and every odd perfect number `n`, if `ℓ ∣ v_q(n) + 1` for every
even-exponent prime factor `q ∣ n`, then `ℓ ∣ n`. -/
theorem odd_perfect_ell_dvd_of_all_even_exp_dvd_succ {n ℓ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hdvd : ∀ q ∈ n.primeFactors, Even (n.factorization q) → ℓ ∣ n.factorization q + 1) :
    ℓ ∣ n :=
  Nat.dvd_of_mem_primeFactors
    (selfContained_all_even_exp_dvd_succ_imp_ell_mem
      (odd_perfect_selfContained hodd hperf) hℓ hℓ_odd hdvd)

/-! ### Block 7 — Radical Cube Theorem (`v₂ = 0`), Sharpness Witnesses & Anti-Spoof Filter -/

/-- **Unconditional `v₂ = 0` radical bound**:
for every self-contained odd-sigma system `(S, a)` with all exponents even,
`(rad (∏ (q - 1) * q * σ 1 (q ^ a q))) ^ 3 < (∏ q ^ (a q + 1)) ^ 2`. -/
theorem selfContained_v2_zero_radical_cube_lt_prod_sq {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) (hall_even : ∀ q ∈ S, Even (a q)) :
    (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q))) ^ 3 <
      (∏ q ∈ S, q ^ (a q + 1)) ^ 2 := by
  set A := ∏ q ∈ S, (q - 1)
  set R := ∏ q ∈ S, q
  set W := ∏ q ∈ S, σ 1 (q ^ a q)
  have hA_pos : 0 < A := Finset.prod_pos fun q hq ↦ by have := (hSC.2.1 q hq).1.two_le; omega
  have hR_pos : 0 < R := Finset.prod_pos fun q hq ↦ (hSC.2.1 q hq).1.pos
  have hW_pos : 0 < W := Finset.prod_pos fun q hq ↦ sigma_prime_pow_pos (hSC.2.1 q hq).1
  have h2_dvd_A : 2 ∣ A := by
    obtain ⟨q₀, hq₀⟩ := hSC.1
    rcases (hSC.2.1 q₀ hq₀).2.1 with ⟨t, ht⟩
    exact dvd_trans ⟨t, by omega⟩ (Finset.dvd_prod_of_mem (fun q ↦ q - 1) hq₀)
  have hprod_eq : ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) = A * R * W := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hpf_sub : (A * R * W).primeFactors ⊆ (A * R).primeFactors := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hA_pos.ne' hR_pos.ne')).mpr ⟨hr_pr, ?_⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with hAR | hW
    · exact hAR
    · have hr_rad : r ∣ radical W := by
        unfold radical
        exact Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hW_pos.ne').mpr ⟨hr_pr, hW⟩)
      rcases hr_pr.dvd_mul.mp (dvd_trans hr_rad hSC.2.2.1) with h2 | hR
      · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2
        rw [hr2]
        exact dvd_mul_of_dvd_left h2_dvd_A R
      · exact dvd_mul_of_dvd_right hR A
  have hrad_le_AR : radical (A * R * W) ≤ A * R := by
    have h1 : radical (A * R * W) ≤ radical (A * R) := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (Nat.le_of_dvd (mul_pos hA_pos hR_pos)
      (radical_dvd_self (mul_ne_zero hA_pos.ne' hR_pos.ne')).1)
  have hA_lt_R : A < R := by
    obtain ⟨q₀, hq₀⟩ := hSC.1
    rw [show A = (q₀ - 1) * ∏ q ∈ S.erase q₀, (q - 1) from
        (Finset.mul_prod_erase S (fun q ↦ q - 1) hq₀).symm,
      show R = q₀ * ∏ q ∈ S.erase q₀, q from (Finset.mul_prod_erase S id hq₀).symm]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₀, q :=
      Finset.prod_pos fun q hq ↦ (hSC.2.1 q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₀, (q - 1) ≤ ∏ q ∈ S.erase q₀, q :=
      Finset.prod_le_prod fun q _ ↦ Nat.sub_le q 1
    calc
      (q₀ - 1) * ∏ q ∈ S.erase q₀, (q - 1) ≤ (q₀ - 1) * ∏ q ∈ S.erase q₀, q :=
        Nat.mul_le_mul_left _ hrest_le
      _ < q₀ * ∏ q ∈ S.erase q₀, q :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hSC.2.1 q₀ hq₀).1.pos one_pos) hrest_pos
  have hrad_lt_R2 : radical (A * R * W) < R ^ 2 := by
    calc
      radical (A * R * W) ≤ A * R := hrad_le_AR
      _ < R * R := Nat.mul_lt_mul_of_pos_right hA_lt_R hR_pos
      _ = R ^ 2 := (sq R).symm
  have hR3_le : R ^ 3 ≤ ∏ q ∈ S, q ^ (a q + 1) := by
    change (∏ q ∈ S, q) ^ 3 ≤ ∏ q ∈ S, q ^ (a q + 1)
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have ha1 := (hSC.2.1 q hq).2.2
    rcases hall_even q hq with ⟨e, he⟩
    exact Nat.pow_le_pow_right (hSC.2.1 q hq).1.pos (by omega)
  rw [hprod_eq]
  calc
    (radical (A * R * W)) ^ 3 < (R ^ 2) ^ 3 := Nat.pow_lt_pow_left hrad_lt_R2 (by decide)
    _ = (R ^ 3) ^ 2 := by ring
    _ ≤ (∏ q ∈ S, q ^ (a q + 1)) ^ 2 := Nat.pow_le_pow_left hR3_le 2

private theorem radical_dvd_of_prime_dvd {M K : ℕ}
    (h : ∀ p, p.Prime → p ∣ M → p ∣ K) : radical M ∣ K := by
  unfold radical
  have hmem : ∀ p ∈ M.primeFactors, p.Prime ∧ p ∣ K := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  revert hmem
  induction M.primeFactors using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hmem
    have hx_info := hmem x (Finset.mem_insert_self x s)
    have hs_info : ∀ p ∈ s, p.Prime ∧ p ∣ K := fun p hp ↦ hmem p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime x (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes hx_info.1 (hs_info p hp).1).mpr (fun heq ↦ hx (heq ▸ hp))
    rw [Finset.prod_insert hx]
    exact hcop.mul_dvd_of_dvd_of_dvd hx_info.2 (ih hs_info)

private theorem factorization_two_mul_odd {k m : ℕ} (hm : Odd m) :
    (2 ^ k * m).factorization 2 = k := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨t, rfl⟩; omega
  have h2ndvd : ¬ (2 ∣ m) := fun h ↦ (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
  rw [Nat.factorization_mul (pow_ne_zero k (by decide)) hm0, add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]

private theorem sigma_one_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩

private theorem sigma_one_mul_eq {N a b : ℕ} (hN : N = a * b) (hcop : Nat.Coprime a b) :
    σ 1 N = σ 1 a * σ 1 b := by
  rw [hN]
  exact isMultiplicative_sigma.map_mul_of_coprime hcop

private theorem prime_dvd_radical_of_dvd {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hd : p ∣ m) :
    p ∣ radical m := by
  unfold radical
  exact Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hm0).mpr ⟨hp, hd⟩)

/-- **Sharpness witnesses (`v₂ ∈ {2, 3}`) & Descartes' spoof rejection**:
1. `n = 3` (`|S| = 1, v₂ = 2`): closed odd-sigma with `rad(σ(3)) ∣ 6` and `v₂ = 2`;
2. `n = 891 = 3 ^ 4 * 11` (`|S| = 2, v₂ = 2`): genuine non-Mersenne 2-cycle;
3. `n = 4455 = 3 ^ 4 * 5 * 11` (`|S| = 3, v₂ = 3`);
4. `n = 45623655 = 3 ^ 4 * 5 * 7 ^ 2 * 11 ^ 2 * 19` (`|S| = 5, v₂ = 3`, odd abundant);
5. Descartes' spoof `D = 198585576189`: fails graph closure (`31 ∣ σ 1 61 ∣ σ 1 D` while
   `¬ (31 ∣ 2 * D)`). -/
theorem selfContained_sharpness_witnesses_and_descartesSpoof_filter :
    (Odd 3 ∧ radical (σ 1 3) ∣ 2 * 3 ∧ (σ 1 3).factorization 2 = 2) ∧
    (Odd 891 ∧ radical (σ 1 891) ∣ 2 * 891 ∧ (σ 1 891).factorization 2 = 2) ∧
    (Odd 4455 ∧ radical (σ 1 4455) ∣ 2 * 4455 ∧ (σ 1 4455).factorization 2 = 3) ∧
    (Odd 45623655 ∧ radical (σ 1 45623655) ∣ 2 * 45623655 ∧
      (σ 1 45623655).factorization 2 = 3 ∧ 2 * 45623655 < σ 1 45623655) ∧
    ¬ (radical (σ 1 (spoofValue descartesSpoof).natAbs) ∣
      2 * (spoofValue descartesSpoof).natAbs) := by
  have hσ3 : σ 1 3 = 4 := by
    have h := sigma_one_prime_pow Nat.prime_three 1
    simpa [Finset.sum_range_succ] using h
  have hσ3_4 : σ 1 (3 ^ 4) = 121 := by
    rw [sigma_one_prime_pow Nat.prime_three]
    simp [Finset.sum_range_succ]
  have hσ5 : σ 1 5 = 6 := by
    have h := sigma_one_prime_pow (by norm_num : Nat.Prime 5) 1
    simpa [Finset.sum_range_succ] using h
  have hσ7_2 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    simp [Finset.sum_range_succ]
  have hσ11 : σ 1 11 = 12 := by
    have h := sigma_one_prime_pow (by norm_num : Nat.Prime 11) 1
    simpa [Finset.sum_range_succ] using h
  have hσ11_2 : σ 1 (11 ^ 2) = 133 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]
    simp [Finset.sum_range_succ]
  have hσ19 : σ 1 19 = 20 := by
    have h := sigma_one_prime_pow (by norm_num : Nat.Prime 19) 1
    simpa [Finset.sum_range_succ] using h
  have hσ891 : σ 1 891 = 1452 := by
    have hc : Nat.Coprime (3 ^ 4) 11 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by norm_num)).pow_left 4
    rw [sigma_one_mul_eq (a := 3 ^ 4) (b := 11) (by norm_num) hc, hσ3_4, hσ11]
  have hσ4455 : σ 1 4455 = 8712 := by
    have hc : Nat.Coprime 891 5 :=
      ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr (by norm_num)).symm
    rw [sigma_one_mul_eq (a := 891) (b := 5) (by norm_num) hc, hσ891, hσ5]
  have hσ45623655 : σ 1 45623655 = 110076120 := by
    have hc1 : Nat.Coprime (3 ^ 4) 563255 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by norm_num)).pow_left 4
    have hc2 : Nat.Coprime 5 112651 :=
      (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr (by norm_num)
    have hc3 : Nat.Coprime (7 ^ 2) 2299 :=
      ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr (by norm_num)).pow_left 2
    have hc4 : Nat.Coprime (11 ^ 2) 19 :=
      ((by norm_num : Nat.Prime 11).coprime_iff_not_dvd.mpr (by norm_num)).pow_left 2
    rw [sigma_one_mul_eq (N := 45623655) (a := 3 ^ 4) (b := 563255) (by norm_num) hc1,
      sigma_one_mul_eq (N := 563255) (a := 5) (b := 112651) (by norm_num) hc2,
      sigma_one_mul_eq (N := 112651) (a := 7 ^ 2) (b := 2299) (by norm_num) hc3,
      sigma_one_mul_eq (N := 2299) (a := 11 ^ 2) (b := 19) (by norm_num) hc4,
      hσ3_4, hσ5, hσ7_2, hσ11_2, hσ19]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1, by norm_num⟩, ?_, ?_⟩
    · rw [hσ3]
      refine radical_dvd_of_prime_dvd fun p hp hdvd ↦ ?_
      have hfac : p ∣ 2 ^ 2 := by rwa [show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hfac)
      rw [hp2]; norm_num
    · rw [hσ3, show (4 : ℕ) = 2 ^ 2 * 1 by norm_num]
      exact factorization_two_mul_odd ⟨0, by norm_num⟩
  · refine ⟨⟨445, by norm_num⟩, ?_, ?_⟩
    · rw [hσ891]
      refine radical_dvd_of_prime_dvd fun p hp hdvd ↦ ?_
      have hfac : p ∣ 2 ^ 2 * (3 * 11 ^ 2) := by
        rwa [show (1452 : ℕ) = 2 ^ 2 * (3 * 11 ^ 2) by norm_num] at hdvd
      rcases hp.dvd_mul.mp hfac with h2 | hrest
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]; norm_num
      · rcases hp.dvd_mul.mp hrest with h3 | h11
        · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3]; norm_num
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h11)]; norm_num
    · rw [hσ891, show (1452 : ℕ) = 2 ^ 2 * 363 by norm_num]
      exact factorization_two_mul_odd ⟨181, by norm_num⟩
  · refine ⟨⟨2227, by norm_num⟩, ?_, ?_⟩
    · rw [hσ4455]
      refine radical_dvd_of_prime_dvd fun p hp hdvd ↦ ?_
      have hfac : p ∣ 2 ^ 3 * (3 ^ 2 * 11 ^ 2) := by
        rwa [show (8712 : ℕ) = 2 ^ 3 * (3 ^ 2 * 11 ^ 2) by norm_num] at hdvd
      rcases hp.dvd_mul.mp hfac with h2 | hrest
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]; norm_num
      · rcases hp.dvd_mul.mp hrest with h3 | h11
        · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)]; norm_num
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h11)]; norm_num
    · rw [hσ4455, show (8712 : ℕ) = 2 ^ 3 * 1089 by norm_num]
      exact factorization_two_mul_odd ⟨544, by norm_num⟩
  · refine ⟨⟨22811827, by norm_num⟩, ?_, ?_, ?_⟩
    · rw [hσ45623655]
      refine radical_dvd_of_prime_dvd fun p hp hdvd ↦ ?_
      have hfac : p ∣ 2 ^ 3 * (3 ^ 2 * (5 * (7 * (11 ^ 2 * 19 ^ 2)))) := by
        rwa [show (110076120 : ℕ) = 2 ^ 3 * (3 ^ 2 * (5 * (7 * (11 ^ 2 * 19 ^ 2)))) by norm_num] at hdvd
      rcases hp.dvd_mul.mp hfac with h2 | hrest
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]; norm_num
      · rcases hp.dvd_mul.mp hrest with h3 | hrest
        · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)]; norm_num
        · rcases hp.dvd_mul.mp hrest with h5 | hrest
          · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5]; norm_num
          · rcases hp.dvd_mul.mp hrest with h7 | hrest
            · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7]; norm_num
            · rcases hp.dvd_mul.mp hrest with h11 | h19
              · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h11)]
                norm_num
              · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h19)]
                norm_num
    · rw [hσ45623655, show (110076120 : ℕ) = 2 ^ 3 * 13759515 by norm_num]
      exact factorization_two_mul_odd ⟨6879757, by norm_num⟩
    · rw [hσ45623655]; norm_num
  · have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by
      unfold descartesSpoof spoofValue; norm_num
    rw [hD]
    intro hdvd_rad
    have hσ61 : σ 1 61 = 62 := by
      have h := sigma_one_prime_pow (by norm_num : Nat.Prime 61) 1
      simpa [Finset.sum_range_succ] using h
    have hσD : σ 1 198585576189 = 62 * σ 1 3255501249 := by
      have hc : Nat.Coprime 61 3255501249 :=
        (by norm_num : Nat.Prime 61).coprime_iff_not_dvd.mpr (by norm_num)
      rw [sigma_one_mul_eq (N := 198585576189) (a := 61) (b := 3255501249) (by norm_num) hc, hσ61]
    have h31_dvd_σD : 31 ∣ σ 1 198585576189 := by
      rw [hσD]
      exact dvd_mul_of_dvd_left ⟨2, by norm_num⟩ _
    have hσD_ne0 : σ 1 198585576189 ≠ 0 := (sigma_one_pos_of_pos (by norm_num)).ne'
    have h31_rad : 31 ∣ radical (σ 1 198585576189) :=
      prime_dvd_radical_of_dvd (by norm_num) hσD_ne0 h31_dvd_σD
    have h31_2D : 31 ∣ 2 * 198585576189 := dvd_trans h31_rad hdvd_rad
    exact absurd h31_2D (by norm_num)

end Strategy.Proofs
