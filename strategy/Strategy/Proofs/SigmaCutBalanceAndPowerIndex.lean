module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Strategy.CanonicalForm
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.SigmaPowerResidueOrientation
public import Strategy.Proofs.PrimePowerCyclotomicConservation
public import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SigmaIncidence
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Multiplicative `σ`-Cut Balance, Power-Residue Index Factorization, and BFS Girth Domination

Pure `ℕ`/`ZMod` formalization (0 `ℝ`, 0 `sorry`, 0 `axiom`, 0 `instance`):
`sigmaFlow_cut_balance_nat`, `sigmaFlow_threshold_attractor`, `sigma_nonresidue_index_factorization`,
`sigma_branchB_square_closure_le_index`, `sigma_alpha_one_descartes_breaker`,
`sigma_euler_girth_domination`, `sigma_euler_two_cycle_of_u_le_v`,
`sigma_cyclotomic_cut_escape_bound`, `descartesSpoof_cut_balance_breaker`.
-/

public section
namespace Strategy.Proofs
open ArithmeticFunction Assumptions Finset
open scoped sigma

/-- Directed multiplicative `σ`-flow from prime set `A` into prime set `B`. -/
@[expose] def sigmaFlow (n : ℕ) (A B : Finset ℕ) : ℕ :=
  ∏ q ∈ A, ∏ r ∈ B, r ^ (σ 1 (q ^ n.factorization q)).factorization r
open Classical in
/-- BFS ball of radius `k` from vertex `u` in the `σ`-digraph of `n`. -/
@[expose] noncomputable def bfsBall (n u : ℕ) : ℕ → Finset ℕ
  | 0 => {u}
  | k + 1 => bfsBall n u k ∪ n.primeFactors.filter (fun r => ∃ q ∈ bfsBall n u k, sigmaEdge n q r)
/-- BFS layer at distance `k` from vertex `u` in the `σ`-digraph of `n`. -/
@[expose] noncomputable def bfsLayer (n u : ℕ) : ℕ → Finset ℕ
  | 0 => {u}
  | k + 1 => bfsBall n u (k + 1) \ bfsBall n u k

/-! ### Internal helpers -/

private theorem dvd_of_dvd_two_mul_ne_two {r m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h : r ∣ 2 * m) : r ∣ m :=
  (hr.dvd_mul.mp h).resolve_left fun h2 => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
private theorem ne_two_of_odd_mem_pf {x r : ℕ} (hx : Odd x) (hr : r ∈ x.primeFactors) : r ≠ 2 := fun h2 =>
  (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hr))
private theorem prime_of_mem_filter_pf {x : ℕ} {Q : ℕ → Prop} [DecidablePred Q] {r : ℕ}
    (hr : r ∈ x.primeFactors.filter Q) : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
private theorem prod_filter_pow_pos {x : ℕ} {Q : ℕ → Prop} [DecidablePred Q] (f : ℕ → ℕ) :
    0 < ∏ r ∈ x.primeFactors.filter Q, r ^ f r := Finset.prod_pos fun _ hr => pow_pos (prime_of_mem_filter_pf hr).pos _
private theorem prod_filter_pos {x : ℕ} {Q : ℕ → Prop} [DecidablePred Q] :
    0 < ∏ r ∈ x.primeFactors.filter Q, r := Finset.prod_pos fun _ hr => (prime_of_mem_filter_pf hr).pos
private theorem le_sigma_of_pos {N : ℕ} (hN : 0 < N) : N ≤ σ 1 N :=
  sigma_one_apply N ▸ Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hN.ne'⟩)
private theorem lt_sigma_of_one_lt' {N : ℕ} (hN : 1 < N) : N < σ 1 N := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hN); omega
private theorem sigma_le_sigma_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) : σ 1 a ≤ σ 1 b := by
  rw [sigma_one_apply, sigma_one_apply]; exact Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hb hdvd)
private theorem partPow_pos {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) : 0 < partPow n C :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (hC hq)).pos _
private theorem sigma_partPow' {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) :
    σ 1 (partPow n C) = ∏ q ∈ C, σ 1 (q ^ n.factorization q) :=
  isMultiplicative_sigma.map_prod (fun q => q ^ n.factorization q) C fun _ hx _ hy hxy =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hC hx))
      (Nat.prime_of_mem_primeFactors (hC hy))).mpr hxy)
private theorem one_lt_partPow' {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (hne : C.Nonempty) : 1 < partPow n C := by
  obtain ⟨q, hq⟩ := hne; have hqp := Nat.prime_of_mem_primeFactors (hC hq)
  have hle := Nat.le_of_dvd (partPow_pos hC) (Finset.dvd_prod_of_mem _ hq); have hmem := Nat.mem_primeFactors.mp (hC hq)
  have := Nat.le_self_pow (hqp.factorization_pos_of_dvd hmem.2.2 hmem.2.1).ne' q; have := hqp.two_le; omega
private theorem sigmaFlow_pos {n : ℕ} {A B : Finset ℕ} (hB : B ⊆ n.primeFactors) : 0 < sigmaFlow n A B :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hr => pow_pos (Nat.prime_of_mem_primeFactors (hB hr)).pos _
private theorem sigmaFlow_union_right {n : ℕ} {A B₁ B₂ : Finset ℕ} (hd : Disjoint B₁ B₂) :
    sigmaFlow n A (B₁ ∪ B₂) = sigmaFlow n A B₁ * sigmaFlow n A B₂ := by
  unfold sigmaFlow; simp_rw [Finset.prod_union hd]; exact Finset.prod_mul_distrib
private theorem sigmaFlow_eq_one_of_no_edge {n : ℕ} {A B : Finset ℕ} (hA : A ⊆ n.primeFactors)
    (hB : B ⊆ n.primeFactors) (hno : ∀ q ∈ A, ∀ r ∈ B, ¬ sigmaEdge n q r) : sigmaFlow n A B = 1 :=
  Finset.prod_eq_one fun q hq => Finset.prod_eq_one fun r hr => by
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hno q hq r hr ⟨hA hq, hB hr, hd⟩, pow_zero]
private theorem odd_sigma_pow_two_mul {q : ℕ} (hq : q.Prime) : ∀ e, Odd (σ 1 (q ^ (2 * e)))
  | 0 => by rw [mul_zero, pow_zero, sigma_one_apply]; decide
  | e + 1 => by
    rw [show σ 1 (q ^ (2 * (e + 1))) = σ 1 (q ^ (2 * e)) + q ^ (2 * e + 1) * (1 + q) by
      rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
        show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by ring, sum_range_succ, sum_range_succ, add_assoc, pow_succ]
      congr 1; ring]
    exact (odd_sigma_pow_two_mul hq e).add_even ((Nat.even_or_odd q).elim
      (fun h => (h.pow_of_ne_zero (by omega)).mul_right _) fun h => (Odd.add_odd odd_one h).mul_left _)
private theorem sigma_euler_split' {p α : ℕ} (hp : p.Prime) (hα : α % 4 = 1) :
    σ 1 (p ^ α) = σ 1 (p ^ ((α + 1) / 2 - 1)) * (p ^ ((α + 1) / 2) + 1) := by
  set k := (α + 1) / 2
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    show α + 1 = 2 * k by omega, sum_range_mul_eq, show k - 1 + 1 = k by omega, mul_comm]
  simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one, add_comm]
private theorem odd_and_perfect_of_params {n : ℕ} (P : OddPerfectParams n) :
    Odd n ∧ Nat.Perfect n ∧ σ 1 n = 2 * n ∧ Odd P.s ∧ Odd P.u ∧ Odd P.v ∧ Odd P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn_pos : 0 < n := P.hn_eq ▸ Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)
  have hσ : σ 1 n = 2 * n := by
    conv_lhs => rw [P.hn_eq]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow P.α 2), P.hsigma_p, P.hsigma_m]
    conv_rhs => rw [P.hn_eq]
    ring
  have hu_odd : Odd P.u := by
    have hσm : Odd (σ 1 (P.m ^ 2)) := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm_pos.ne')]
      change Odd (∏ q ∈ (P.m ^ 2).primeFactors, σ 1 (q ^ (P.m ^ 2).factorization q))
      rw [Nat.odd_iff, Finset.prod_nat_mod, Finset.prod_eq_one fun q hq => by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
        exact Nat.odd_iff.mp (odd_sigma_pow_two_mul (Nat.prime_of_mem_primeFactors hq) _)]; rfl
    rw [P.hsigma_m, sq] at hσm; exact (Nat.odd_mul.mp (Nat.odd_mul.mp hσm).2).1
  have hsv_odd : Odd (P.s * P.v ^ 2) := by
    set k := (P.α + 1) / 2
    have hA : Odd (σ 1 (P.p ^ (k - 1))) := by
      rw [show k - 1 = 2 * ((P.α - 1) / 4) by have := P.hα4; omega]; exact odd_sigma_pow_two_mul P.hp_prime _
    have hpk4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    have h2 : (2 * (P.s * P.v ^ 2)) % 4 = 2 := by
      rw [show 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) by
        rw [← sigma_euler_split' P.hp_prime P.hα4, P.hsigma_p]; ring,
        Nat.mul_mod, show (P.p ^ k + 1) % 4 = 2 by omega]; have := Nat.odd_iff.mp hA; omega
    rw [Nat.odd_iff]; omega
  have hs := (Nat.odd_mul.mp hsv_odd).1
  have hv := (Nat.odd_mul.mp (by simpa only [sq] using (Nat.odd_mul.mp hsv_odd).2)).1
  exact ⟨P.hn_eq ▸ (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow.mul ((hs.mul hu_odd).mul hv).pow,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mpr (by rwa [← sigma_one_apply]),
    hσ, hs, hu_odd, hv, (hs.mul hu_odd).mul hv⟩
private theorem sigma_pow_dvd_two_mul {n q : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    (hq : q ∈ n.primeFactors) : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
  rw [← hσ, isMultiplicative_sigma.multiplicative_factorization _ hn]
  exact Finset.dvd_prod_of_mem (fun x => σ 1 (x ^ n.factorization x)) hq
private theorem factorization_prod_prime_pow {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime)
    (f : ℕ → ℕ) (q : ℕ) : (∏ r ∈ T, r ^ f r).factorization q = if q ∈ T then f q else 0 := by
  have h : ∀ r ∈ T, (r ^ f r).factorization q = if r = q then f r else 0 := fun r hr => by
    rw [Nat.factorization_pow, (hT r hr).factorization, smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hqr : r = q <;> [ (subst hqr; simp only [↓reduceIte, mul_one]) ; simp only [hqr, Ne.symm hqr, ↓reduceIte, mul_zero] ]
  rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (hT r hr).ne_zero), sum_apply, Finset.sum_congr rfl h, Finset.sum_ite_eq']
private theorem factorization_prod_prime {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) (q : ℕ) :
    (∏ r ∈ T, r).factorization q = if q ∈ T then 1 else 0 := by
  simpa only [pow_one] using factorization_prod_prime_pow hT (fun _ => 1) q
private theorem prod_primeFactors_eq_of_subset {x : ℕ} {S : Finset ℕ} (hx : x ≠ 0)
    (hsub : x.primeFactors ⊆ S) (hS : ∀ r ∈ S, r.Prime) : ∏ r ∈ S, r ^ x.factorization r = x := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx]
  exact (Finset.prod_subset hsub fun r hr hrn => by
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hrn (Nat.mem_primeFactors.mpr ⟨hS r hr, hd, hx⟩), pow_zero]).symm
private theorem sigmaFlow_all_left {n : ℕ} (P : OddPerfectParams n) {B : Finset ℕ}
    (hB : B ⊆ n.primeFactors) : sigmaFlow n n.primeFactors B = partPow n B := by
  obtain ⟨hodd, hperf, _, _, _, _, _⟩ := odd_and_perfect_of_params P
  unfold sigmaFlow partPow; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun r hr => by
    rw [Finset.prod_pow_eq_pow_sum, valuation_conservation hodd hperf
      (Nat.prime_of_mem_primeFactors (hB hr)) (ne_two_of_odd_mem_pf hodd (hB hr))]
private theorem sigmaFlow_all_right {n : ℕ} (P : OddPerfectParams n) {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) (hpA : P.p ∉ A) : sigmaFlow n A n.primeFactors = σ 1 (partPow n A) := by
  obtain ⟨_, hperf, hσ, _, _, _, _⟩ := odd_and_perfect_of_params P
  rw [sigma_partPow' hA]; unfold sigmaFlow; refine Finset.prod_congr rfl fun q hq => ?_
  have hqp := Nat.prime_of_mem_primeFactors (hA hq)
  obtain ⟨e, he⟩ := even_val_of_ne_euler P hqp fun heq => hpA (heq ▸ hq)
  refine prod_primeFactors_eq_of_subset (sigma_pos _ _ (pow_ne_zero _ hqp.ne_zero)).ne' (fun r hr => ?_)
    fun _ hr => Nat.prime_of_mem_primeFactors hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hodd_q : Odd (σ 1 (q ^ n.factorization q)) := by rw [he, ← two_mul]; exact odd_sigma_pow_two_mul hqp e
  exact Nat.mem_primeFactors.mpr ⟨hrp, dvd_of_dvd_two_mul_ne_two hrp (ne_two_of_odd_mem_pf hodd_q hr)
    ((Nat.dvd_of_mem_primeFactors hr).trans (sigma_pow_dvd_two_mul hperf.2.ne' hσ (hA hq))), hperf.2.ne'⟩
private theorem sigmaFlow_euler_all_right {n : ℕ} (P : OddPerfectParams n) :
    sigmaFlow n {P.p} n.primeFactors = P.s * P.v ^ 2 := by
  obtain ⟨hodd, hperf, _, _, _, _, _⟩ := odd_and_perfect_of_params P
  have hsv_pos := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hsv_n : P.s * P.v ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact ⟨P.p ^ P.α * P.s * P.u ^ 2, by ring⟩
  have hcongr : ∀ r ∈ n.primeFactors,
      r ^ (σ 1 (P.p ^ n.factorization P.p)).factorization r = r ^ (P.s * P.v ^ 2).factorization r := fun r hr => by
    rw [factorization_euler_prime P, P.hsigma_p, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring,
      Nat.factorization_mul two_ne_zero hsv_pos.ne', add_apply, Nat.prime_two.factorization, Finsupp.single_apply]
    simp only [ne_two_of_odd_mem_pf hodd hr, ↓reduceIte, zero_add]
  unfold sigmaFlow; rw [Finset.prod_singleton, Finset.prod_congr rfl hcongr]
  exact prod_primeFactors_eq_of_subset hsv_pos.ne' (fun _ hr => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans hsv_n, hperf.2.ne'⟩)
    fun _ hr => Nat.prime_of_mem_primeFactors hr
private theorem partPow_m_primeFactors {n : ℕ} (P : OddPerfectParams n) :
    partPow n P.m.primeFactors = P.m ^ 2 := by
  obtain ⟨_, hp_not, _, _⟩ := omega_and_radical_eq_of_params n P
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hcongr : ∀ q ∈ P.m.primeFactors, q ^ n.factorization q = (q ^ P.m.factorization q) ^ 2 := fun q hq => by
    have hfn : n.factorization q = 2 * P.m.factorization q := by
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp_not (((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) P.hp_prime).mp hd) ▸ hq),
        smul_zero, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hfn, mul_comm, pow_mul]
  unfold partPow; rw [Finset.prod_congr rfl hcongr, Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hm_pos.ne']

/-! ### Block 1 — Exact Multiplicative Cut Balance & Threshold Attractor -/

/-- **Block 1.1 — Exact Multiplicative Cut Balance** across any Euler-avoiding `S ⊆ n.primeFactors`. -/
theorem sigmaFlow_cut_balance_nat {n : ℕ} (P : OddPerfectParams n) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) (hpS : P.p ∉ S) :
    let Sbar := n.primeFactors \ S
    partPow n S = sigmaFlow n S S * sigmaFlow n Sbar S ∧
    σ 1 (partPow n S) = sigmaFlow n S S * sigmaFlow n S Sbar ∧
    sigmaFlow n S Sbar * partPow n S = sigmaFlow n Sbar S * σ 1 (partPow n S) ∧
    (S.Nonempty → 1 < sigmaFlow n Sbar S ∧ sigmaFlow n Sbar S < sigmaFlow n S Sbar) := by
  intro Sbar; obtain ⟨_, hperf, hσ, _, _, _, _⟩ := odd_and_perfect_of_params P
  have h1 : partPow n S = sigmaFlow n S S * sigmaFlow n Sbar S := by
    rw [← sigmaFlow_all_left P hS, ← Finset.union_sdiff_of_subset hS]; exact Finset.prod_union disjoint_sdiff_self_right
  have h2 : σ 1 (partPow n S) = sigmaFlow n S S * sigmaFlow n S Sbar := by
    rw [← sigmaFlow_all_right P hS hpS, ← Finset.union_sdiff_of_subset hS, sigmaFlow_union_right disjoint_sdiff_self_right]
  refine ⟨h1, h2, by rw [h2, h1]; ring, fun hne => ?_⟩
  have hlt := lt_sigma_of_one_lt' (one_lt_partPow' hS hne); rw [h2, h1] at hlt
  have hpos := sigmaFlow_pos (A := Sbar) hS
  have hne1 : sigmaFlow n Sbar S ≠ 1 := fun heq1 => by
    have hcl : ∀ q ∈ Sbar, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ n.factorization q) → r ∈ Sbar := fun q hq r hr hdvd => by
      by_contra hrnot; have hrS : r ∈ S := by_contra fun h => hrnot (Finset.mem_sdiff.mpr ⟨hr, h⟩)
      have hpow : r ^ (σ 1 (q ^ n.factorization q)).factorization r ∣ sigmaFlow n Sbar S :=
        (Finset.dvd_prod_of_mem (fun r' => r' ^ (σ 1 (q ^ n.factorization q)).factorization r') hrS).trans
          (Finset.dvd_prod_of_mem _ hq)
      rw [heq1] at hpow; have hrp := Nat.prime_of_mem_primeFactors hr
      have := one_lt_pow₀ hrp.one_lt (hrp.factorization_pos_of_dvd (sigma_pos _ _
        (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).ne_zero)).ne' hdvd).ne'
      have := Nat.le_of_dvd Nat.zero_lt_one hpow; omega
    have hall := closed_eq_primeFactors hperf.2.ne' hσ Finset.sdiff_subset
      ⟨P.p, Finset.mem_sdiff.mpr ⟨(omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_self _ _, hpS⟩⟩ hcl
    obtain ⟨s₀, hs₀⟩ := hne; exact (Finset.mem_sdiff.mp (hall.symm ▸ hS hs₀)).2 hs₀
  exact ⟨by omega, lt_of_mul_lt_mul_left hlt (Nat.zero_le _)⟩

/-- **Block 1.2 — Threshold Attractor Toward `P.p`**. -/
theorem sigmaFlow_threshold_attractor {n : ℕ} (P : OddPerfectParams n) (T : ℕ) :
    let L_T := n.primeFactors.filter (· ≤ T)
    let S_T := n.primeFactors.filter (T < ·)
    (P.p ≤ T → S_T.Nonempty → sigmaFlow n L_T S_T < sigmaFlow n S_T L_T) ∧
    (T < P.p → L_T.Nonempty → sigmaFlow n S_T L_T < sigmaFlow n L_T S_T) := by
  intro L_T S_T
  have h1 : n.primeFactors \ S_T = L_T := by
    ext x; by_cases hx : x ∈ n.primeFactors <;> simp only [L_T, S_T, Finset.mem_sdiff, Finset.mem_filter, hx, true_and, false_and, not_false_eq_true, not_lt]
  have h2 : n.primeFactors \ L_T = S_T := by
    ext x; by_cases hx : x ∈ n.primeFactors <;> simp only [L_T, S_T, Finset.mem_sdiff, Finset.mem_filter, hx, true_and, false_and, not_false_eq_true, not_le]
  exact ⟨fun hpT hSne => h1 ▸ ((sigmaFlow_cut_balance_nat P (Finset.filter_subset _ _) fun h => by have := (Finset.mem_filter.mp h).2; omega).2.2.2 hSne).2,
    fun hTp hLne => h2 ▸ ((sigmaFlow_cut_balance_nat P (Finset.filter_subset _ _) fun h => by have := (Finset.mem_filter.mp h).2; omega).2.2.2 hLne).2⟩

/-! ### Block 2 — Exact Index Factorization by `2^t`-Non-Residues & `α = 1` Descartes Breaker -/

/-- **Block 2.1 — Exact Non-Residue Factorization of `d = P.s * P.u ^ 2`**. -/
theorem sigma_nonresidue_index_factorization {n : ℕ} (P : OddPerfectParams n) :
    let T_odd := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ oddPart (P.p - 1) = 1)
    let S_NR := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ oddPart (P.p - 1) ≠ 1)
    sigmaFlow n S_NR {P.p} = 1 ∧
    P.s * P.u ^ 2 = σ 1 (partPow n S_NR) * sigmaFlow n T_odd T_odd * sigmaFlow n T_odd S_NR ∧
    σ 1 (partPow n S_NR) ∣ P.s * P.u ^ 2 ∧ P.p ^ P.α ∣ σ 1 (partPow n T_odd) ∧
    P.p ^ P.α < 2 * partPow n T_odd ∧ (P.p + 1) * P.p ^ P.α ≤ 2 * P.p * partPow n T_odd := by
  intro T_odd S_NR; obtain ⟨hpf_eq, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
  have hm_sub : P.m.primeFactors ⊆ n.primeFactors := hpf_eq ▸ Finset.subset_insert _ _
  have hT_sub : T_odd ⊆ n.primeFactors := (Finset.filter_subset _ _).trans hm_sub
  have hS_sub : S_NR ⊆ n.primeFactors := (Finset.filter_subset _ _).trans hm_sub
  have hp_mem : P.p ∈ n.primeFactors := hpf_eq ▸ Finset.mem_insert_self _ _
  have hdisj_TS : Disjoint T_odd S_NR := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion_TS : T_odd ∪ S_NR = P.m.primeFactors := by
    ext q; simp only [T_odd, S_NR, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_pm := Finset.disjoint_singleton_left.mpr hp_not_m
  have hunion_pm : ({P.p} : Finset ℕ) ∪ P.m.primeFactors = n.primeFactors := (Finset.singleton_union _ _).trans hpf_eq.symm
  have hflow_NR_p : sigmaFlow n S_NR {P.p} = 1 :=
    sigmaFlow_eq_one_of_no_edge hS_sub (Finset.singleton_subset_iff.mpr hp_mem) fun q hq r hr hedge => by
      rw [Finset.mem_singleton.mp hr] at hedge; have hq_p := Nat.prime_of_mem_primeFactors (hS_sub hq)
      exact (Finset.mem_filter.mp hq).2 (non_euler_sigma_edge_power_residue hq_p P.hp_prime
        (by have := P.hp4; omega) (even_val_of_ne_euler P hq_p fun heq => hp_not_m (Finset.filter_subset _ _ (heq ▸ hq)))
        hedge.2.2).2.2.1
  have hflow_m_p : sigmaFlow n P.m.primeFactors {P.p} = P.p ^ P.α := by
    have h1 := sigmaFlow_all_left P (Finset.singleton_subset_iff.mpr hp_mem)
    rw [← hunion_pm, show sigmaFlow n ({P.p} ∪ P.m.primeFactors) {P.p} =
      sigmaFlow n {P.p} {P.p} * sigmaFlow n P.m.primeFactors {P.p} from Finset.prod_union hdisj_pm,
      show sigmaFlow n {P.p} {P.p} = 1 by unfold sigmaFlow; rw [Finset.prod_singleton, Finset.prod_singleton,
        factorization_euler_prime P, valuation_sigma_self_pow P.hp_prime P.α, pow_zero], one_mul] at h1
    unfold partPow at h1; rwa [Finset.prod_singleton, factorization_euler_prime P] at h1
  have hfact_d : P.s * P.u ^ 2 = σ 1 (partPow n S_NR) * sigmaFlow n T_odd T_odd * sigmaFlow n T_odd S_NR := by
    have hidx : P.s * P.u ^ 2 = sigmaFlow n P.m.primeFactors P.m.primeFactors := by
      have h1 := sigmaFlow_all_right P hm_sub hp_not_m
      rw [← hunion_pm, sigmaFlow_union_right hdisj_pm, hflow_m_p, partPow_m_primeFactors P, P.hsigma_m, mul_assoc] at h1
      exact Nat.mul_left_cancel (pow_pos P.hp_prime.pos P.α) h1.symm
    have hNRm : sigmaFlow n S_NR P.m.primeFactors = σ 1 (partPow n S_NR) := by
      have h1 := sigmaFlow_all_right P hS_sub fun h => hp_not_m (Finset.filter_subset _ _ h)
      rwa [← hunion_pm, sigmaFlow_union_right hdisj_pm, hflow_NR_p, one_mul] at h1
    have hl : sigmaFlow n P.m.primeFactors P.m.primeFactors =
        sigmaFlow n T_odd P.m.primeFactors * sigmaFlow n S_NR P.m.primeFactors := by
      conv_lhs => arg 2; rw [← hunion_TS]
      exact Finset.prod_union hdisj_TS
    rw [hidx, hl, hNRm, ← hunion_TS, sigmaFlow_union_right hdisj_TS]; ring
  have hpα_dvd_T : P.p ^ P.α ∣ σ 1 (partPow n T_odd) := by
    have h1 := sigmaFlow_all_right P hT_sub fun h => hp_not_m (Finset.filter_subset _ _ h)
    have hTp : sigmaFlow n T_odd {P.p} = P.p ^ P.α := by
      rw [← hunion_TS] at hflow_m_p
      rwa [show sigmaFlow n (T_odd ∪ S_NR) {P.p} = sigmaFlow n T_odd {P.p} * sigmaFlow n S_NR {P.p}
        from Finset.prod_union hdisj_TS, hflow_NR_p, mul_one] at hflow_m_p
    rw [← hunion_pm, sigmaFlow_union_right hdisj_pm, hTp] at h1; rw [← h1]; exact dvd_mul_right _ _
  have hsharp : (P.p + 1) * P.p ^ P.α ≤ 2 * P.p * partPow n T_odd := by
    have hpm : partPow n T_odd * partPow n S_NR = P.m ^ 2 := by
      unfold partPow; rw [← Finset.prod_union hdisj_TS, hunion_TS]; exact partPow_m_primeFactors P
    have hσm : σ 1 (partPow n T_odd) * σ 1 (partPow n S_NR) = σ 1 (P.m ^ 2) := by
      rw [sigma_partPow' hT_sub, sigma_partPow' hS_sub, ← Finset.prod_union hdisj_TS, hunion_TS,
        ← sigma_partPow' hm_sub, partPow_m_primeFactors P]
    have hbound1 : σ 1 (partPow n T_odd) * σ 1 (P.p ^ P.α) ≤ 2 * partPow n T_odd * P.p ^ P.α :=
      Nat.le_of_mul_le_mul_right ((show σ 1 (partPow n T_odd) * σ 1 (P.p ^ P.α) * σ 1 (partPow n S_NR) =
        2 * partPow n T_odd * P.p ^ P.α * partPow n S_NR by
          calc _ = σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by rw [← hσm]; ring
            _ = 2 * P.p ^ P.α * P.m ^ 2 := by rw [P.hsigma_p, P.hsigma_m]; ring
            _ = _ := by rw [← hpm]; ring) ▸ Nat.mul_le_mul_left _ (le_sigma_of_pos (partPow_pos hS_sub)))
        (partPow_pos hS_sub)
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hp_sig_ge : (P.p + 1) * P.p ^ P.α ≤ P.p * σ 1 (P.p ^ P.α) := by
      have htwo : P.p ^ (P.α - 1) + P.p ^ P.α ≤ σ 1 (P.p ^ P.α) := by
        rw [sigma_one_apply_prime_pow P.hp_prime, ← Nat.sub_add_cancel hα1, sum_range_succ, ← sigma_one_apply_prime_pow P.hp_prime]
        exact Nat.add_le_add_right (le_sigma_of_pos (pow_pos P.hp_prime.pos _)) _
      have hst : P.p * P.p ^ (P.α - 1) = P.p ^ P.α := by rw [← pow_succ', Nat.sub_add_cancel hα1]
      exact (by rw [mul_add, hst]; ring : (P.p + 1) * P.p ^ P.α = P.p * (P.p ^ (P.α - 1) + P.p ^ P.α)) ▸
        Nat.mul_le_mul_left P.p htwo
    have hmul : P.p ^ P.α * ((P.p + 1) * P.p ^ P.α) ≤ P.p ^ P.α * (2 * P.p * partPow n T_odd) :=
      calc P.p ^ P.α * ((P.p + 1) * P.p ^ P.α)
          ≤ σ 1 (partPow n T_odd) * (P.p * σ 1 (P.p ^ P.α)) := Nat.mul_le_mul
            (Nat.le_of_dvd (sigma_pos _ _ (partPow_pos hT_sub).ne') hpα_dvd_T) hp_sig_ge
        _ = P.p * (σ 1 (partPow n T_odd) * σ 1 (P.p ^ P.α)) := by ring
        _ ≤ P.p * (2 * partPow n T_odd * P.p ^ P.α) := Nat.mul_le_mul_left P.p hbound1
        _ = P.p ^ P.α * (2 * P.p * partPow n T_odd) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos P.hp_prime.pos P.α)
  exact ⟨hflow_NR_p, hfact_d, by rw [hfact_d, mul_assoc]; exact dvd_mul_right _ _, hpα_dvd_T,
    lt_of_mul_lt_mul_left (lt_of_lt_of_le (show P.p * P.p ^ P.α < (P.p + 1) * P.p ^ P.α by
        rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right (pow_pos P.hp_prime.pos P.α))
      (by rw [show P.p * (2 * partPow n T_odd) = 2 * P.p * partPow n T_odd by ring]; exact hsharp)) (Nat.zero_le _), hsharp⟩

/-- **Block 2.2 — Branch-B Square-Closure Bound on `d = P.s * P.u ^ 2`**. -/
theorem sigma_branchB_square_closure_le_index {n : ℕ} (P : OddPerfectParams n) :
    haveI : Fact P.p.Prime := ⟨P.hp_prime⟩
    let k := (P.α + 1) / 2
    let M := (P.p ^ k + 1) / 2
    let B3 := ∏ r ∈ M.primeFactors.filter (fun r => r % 4 = 3), r ^ M.factorization r
    let b3 := ∏ r ∈ M.primeFactors.filter (fun r => r % 4 = 3 ∧ Odd (M.factorization r)), r
    let S_NR := P.m.primeFactors.filter (fun q : ℕ => (q : ZMod P.p) ^ oddPart (P.p - 1) ≠ 1)
    let S_neg := P.m.primeFactors.filter (fun q : ℕ => legendreSym P.p (q : ℤ) = -1)
    S_neg ⊆ S_NR ∧ B3 * b3 ∣ partPow n S_neg ∧ σ 1 (B3 * b3) ≤ σ 1 (partPow n S_neg) ∧
    σ 1 (partPow n S_neg) ∣ P.s * P.u ^ 2 ∧
    (P.p % 8 = 5 → 13 ≤ P.s * P.u ^ 2) ∧ (P.p % 24 = 13 → 57 ≤ P.s * P.u ^ 2) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  intro k M B3 b3 S_NR S_neg
  obtain ⟨hodd, hperf, _, _, _, _, _⟩ := odd_and_perfect_of_params P
  obtain ⟨hpf_eq, _, _, _⟩ := omega_and_radical_eq_of_params n P
  have hm_sub : P.m.primeFactors ⊆ n.primeFactors := hpf_eq ▸ Finset.subset_insert _ _
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hSneg_sub_SNR : S_neg ⊆ S_NR := fun q hq => by
    obtain ⟨hqm, hleg⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hqm, fun hpow => ?_⟩
    obtain ⟨y, hy⟩ := exists_pow_two_pow_eq_of_pow_odd_eq_one (odd_oddPart (by omega : P.p - 1 ≠ 0)) hpow 1
    exact (legendreSym.eq_neg_one_iff' P.p).mp hleg ⟨y, by rw [← sq]; simpa only [pow_one] using hy.symm⟩
  have h2M : P.p ^ k + 1 = 2 * M := by have : P.p ^ k % 4 = 1 := (by rw [Nat.pow_mod, P.hp4, one_pow]; decide); dsimp only [M]; omega
  have hM_pos : 0 < M := by have := Nat.one_le_pow k P.p P.hp_prime.pos; dsimp only [M]; omega
  have hM_dvd_n : M ∣ n := by
    have hsv_n : P.s * P.v ^ 2 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact ⟨P.p ^ P.α * P.s * P.u ^ 2, by ring⟩
    exact dvd_trans ⟨σ 1 (P.p ^ (k - 1)), by have h := sigma_euler_split' P.hp_prime P.hα4; rw [P.hsigma_p, h2M] at h; linarith⟩ hsv_n
  have hSneg_sub_n : S_neg ⊆ n.primeFactors := (Finset.filter_subset _ _).trans hm_sub
  have hBb_dvd : B3 * b3 ∣ partPow n S_neg := by
    refine (Nat.factorization_le_iff_dvd (mul_ne_zero (prod_filter_pow_pos _).ne' prod_filter_pos.ne')
      (partPow_pos hSneg_sub_n).ne').mp fun r => ?_
    rw [Nat.factorization_mul (prod_filter_pow_pos _).ne' prod_filter_pos.ne', add_apply, partPow,
      factorization_prod_prime_pow (fun _ => prime_of_mem_filter_pf) _ r,
      factorization_prod_prime (fun _ => prime_of_mem_filter_pf) r,
      factorization_prod_prime_pow (fun _ hq => Nat.prime_of_mem_primeFactors (hSneg_sub_n hq)) _ r]
    by_cases hrF3 : r ∈ M.primeFactors.filter (fun r => r % 4 = 3)
    · obtain ⟨hrM, hr4⟩ := Finset.mem_filter.mp hrF3
      have hrp := Nat.prime_of_mem_primeFactors hrM; have : Fact r.Prime := ⟨hrp⟩
      have hrB : r ∣ P.p ^ k + 1 := (Nat.dvd_of_mem_primeFactors hrM).trans ⟨2, by omega⟩
      have hrS : r ∈ S_neg := Finset.mem_filter.mpr
        ⟨(Finset.mem_insert.mp (hpf_eq ▸ Nat.mem_primeFactors.mpr
          ⟨hrp, (Nat.dvd_of_mem_primeFactors hrM).trans hM_dvd_n, hperf.2.ne'⟩)).resolve_left (by have := P.hp4; omega),
         (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 (by omega)
          (sigma_euler_split' P.hp_prime P.hα4 ▸ dvd_mul_of_dvd_right hrB _)).mpr ⟨hr4, hrB⟩⟩
      have hle := (Nat.factorization_le_iff_dvd hM_pos.ne' hperf.2.ne').mpr hM_dvd_n r
      simp only [hrF3, hrS, ↓reduceIte]
      by_cases hrF3o : r ∈ M.primeFactors.filter (fun r => r % 4 = 3 ∧ Odd (M.factorization r))
      · simp only [hrF3o, ↓reduceIte]; obtain ⟨_, _⟩ := (Finset.mem_filter.mp hrF3o).2.2
        obtain ⟨_, _⟩ := even_val_of_ne_euler P hrp (by have := P.hp4; omega); omega
      · simp only [hrF3o, ↓reduceIte, add_zero]; exact hle
    · have hrNot : r ∉ M.primeFactors.filter (fun r => r % 4 = 3 ∧ Odd (M.factorization r)) := fun h =>
        hrF3 (let ⟨h1, h2, _⟩ := Finset.mem_filter.mp h; Finset.mem_filter.mpr ⟨h1, h2⟩)
      simp only [hrF3, hrNot, ↓reduceIte, add_zero]; exact Nat.zero_le _
  have hσ_le := sigma_le_sigma_of_dvd (partPow_pos hSneg_sub_n).ne' hBb_dvd
  have hσ_dvd_d : σ 1 (partPow n S_neg) ∣ P.s * P.u ^ 2 :=
    (by rw [sigma_partPow' hSneg_sub_n, sigma_partPow' ((Finset.filter_subset _ _).trans hm_sub)]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hSneg_sub_SNR :
      σ 1 (partPow n S_neg) ∣ σ 1 (partPow n S_NR)).trans (sigma_nonresidue_index_factorization P).2.2.1
  have hbound_mod8 : P.p % 8 = 5 →
      ∃ r ∈ n.primeFactors, r % 4 = 3 ∧ r ∣ P.p ^ k + 1 ∧ 1 + r + r ^ 2 ≤ P.s * P.u ^ 2 := fun hp8 => by
    obtain ⟨⟨r, hr_n, _, _, hr4, hrB, _, hleg, _⟩, _⟩ := euler_five_mod_eight_forced_bridge hodd hperf P hp8
    have hrp := Nat.prime_of_mem_primeFactors hr_n
    have h2le : 2 ≤ n.factorization r := by
      have := hrp.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hr_n)
      obtain ⟨_, _⟩ := even_val_of_ne_euler P hrp (by have := P.hp4; omega); omega
    have hle := sigma_le_sigma_of_dvd (partPow_pos hSneg_sub_n).ne' ((Nat.pow_dvd_pow r h2le).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_insert.mp (hpf_eq ▸ hr_n)).resolve_left (by have := P.hp4; omega), hleg⟩)))
    rw [sigma_one_apply_prime_pow hrp, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one] at hle
    exact ⟨r, hr_n, hr4, hrB, le_trans hle (Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)) hσ_dvd_d)⟩
  refine ⟨hSneg_sub_SNR, hBb_dvd, hσ_le, hσ_dvd_d, fun hp8 => ?_, fun hp24 => ?_⟩
  · obtain ⟨r, hr_n, hr4, _, hle⟩ := hbound_mod8 hp8
    have : 3 ≤ r := by have := (Nat.prime_of_mem_primeFactors hr_n).two_le; omega
    nlinarith
  · obtain ⟨r, hr_n, hr4, hrB, hle⟩ := hbound_mod8 (by omega)
    have : r ≠ 3 := fun h => by
      subst h; have : P.p ^ k % 3 = 1 := (by rw [Nat.pow_mod, show P.p % 3 = 1 by omega, one_pow]; decide); omega
    have : 7 ≤ r := by have := (Nat.prime_of_mem_primeFactors hr_n).two_le; omega
    nlinarith

/-- **Block 2.3 — `α = 1` Descartes Breaker**. -/
theorem sigma_alpha_one_descartes_breaker {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    let s1 := ∏ r ∈ P.s.primeFactors.filter (· % 4 = 1), r
    let s3 := ∏ r ∈ P.s.primeFactors.filter (· % 4 = 3), r
    let v1 := ∏ r ∈ P.v.primeFactors.filter (· % 4 = 1), r ^ P.v.factorization r
    let v3 := ∏ r ∈ P.v.primeFactors.filter (· % 4 = 3), r ^ P.v.factorization r
    (P.s = s1 * s3 ∧ P.v = v1 * v3) ∧ σ 1 ((s3 * v3) ^ 2) ≤ P.s * P.u ^ 2 ∧
    (s3 * v3 ^ 2 ≤ s1 * P.u ^ 2 ∧ (1 < s3 * v3 → s3 * v3 ^ 2 < s1 * P.u ^ 2)) ∧
    ((P.p + 1) / 2 ≤ (s1 * v1 * P.u) ^ 2 ∧ (1 < s3 * v3 → (P.p + 1) / 2 < (s1 * v1 * P.u) ^ 2)) := by
  intro s1 s3 v1 v3; obtain ⟨_, _, _, hs_odd, _, hv_odd, _⟩ := odd_and_perfect_of_params P
  have hodd_split : ∀ {x : ℕ}, x ≠ 0 → Odd x → x = (∏ r ∈ x.primeFactors.filter (· % 4 = 1), r ^ x.factorization r) *
      (∏ r ∈ x.primeFactors.filter (· % 4 = 3), r ^ x.factorization r) := fun {x} hx0 hx => by
    have hun : x.primeFactors.filter (· % 4 = 1) ∪ x.primeFactors.filter (· % 4 = 3) = x.primeFactors := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hr => ?_⟩
      obtain ⟨_, _⟩ := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two (ne_two_of_odd_mem_pf hx hr)
      exact (by omega : r % 4 = 1 ∨ r % 4 = 3).elim (fun h1 => Or.inl ⟨hr, h1⟩) fun h3 => Or.inr ⟨hr, h3⟩
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega), hun, ← Nat.prod_primeFactors_pow_factorization hx0]
  have hs_split : P.s = s1 * s3 := by
    have hsf : ∀ r ∈ P.s.primeFactors, P.s.factorization r = 1 := fun r hr => by
      have := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd P.hs_pos.ne' (Nat.dvd_of_mem_primeFactors hr)
      have := (Nat.squarefree_iff_factorization_le_one P.hs_pos.ne').mp P.hs_squarefree r; omega
    conv_lhs => rw [hodd_split P.hs_pos.ne' hs_odd]
    dsimp only [s1, s3]; congr 1 <;> exact Finset.prod_congr rfl fun r hr => by rw [hsf r (Finset.mem_filter.mp hr).1, pow_one]
  have hv_split : P.v = v1 * v3 := hodd_split P.hv_pos.ne' hv_odd
  have hhalf_p : (P.p + 1) / 2 = P.s * P.v ^ 2 := by
    have hσp := P.hsigma_p
    rw [hα, sigma_one_apply_prime_pow P.hp_prime, sum_range_succ, sum_range_one, pow_zero, pow_one,
      show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring] at hσp; omega
  set M := (P.p ^ ((P.α + 1) / 2) + 1) / 2
  have hM_eq : M = P.s * P.v ^ 2 := by dsimp only [M]; rw [hα, show (1 + 1) / 2 = 1 by decide, pow_one]; exact hhalf_p
  set B3 := ∏ r ∈ M.primeFactors.filter (fun r => r % 4 = 3), r ^ M.factorization r
  set b3 := ∏ r ∈ M.primeFactors.filter (fun r => r % 4 = 3 ∧ Odd (M.factorization r)), r
  have hBb_eq : B3 * b3 = (s3 * v3) ^ 2 := by
    rw [← Nat.prod_factorization_pow_eq_self (mul_ne_zero (prod_filter_pow_pos _).ne' prod_filter_pos.ne'),
      ← Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 (Nat.mul_pos prod_filter_pos (prod_filter_pow_pos _)).ne')]
    congr 1; ext q
    rw [Nat.factorization_mul (prod_filter_pow_pos _).ne' prod_filter_pos.ne', add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_mul prod_filter_pos.ne' (prod_filter_pow_pos _).ne', add_apply,
      factorization_prod_prime_pow (fun _ => prime_of_mem_filter_pf) _ q, factorization_prod_prime (fun _ => prime_of_mem_filter_pf) q,
      factorization_prod_prime (fun _ => prime_of_mem_filter_pf) q, factorization_prod_prime_pow (fun _ => prime_of_mem_filter_pf) _ q]
    have hMf : M.factorization q = P.s.factorization q + 2 * P.v.factorization q := by
      rw [hM_eq, Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hsf_le1 := (Nat.squarefree_iff_factorization_le_one P.hs_pos.ne').mp P.hs_squarefree q
    by_cases hq4 : q % 4 = 3
    · by_cases hqp : q.Prime
      · have hodd_M : Odd (M.factorization q) ↔ P.s.factorization q = 1 := by rw [hMf, Nat.odd_iff]; omega
        simp only [Finset.mem_filter, hq4, and_true, true_and, hodd_M, ← Nat.support_factorization, Finsupp.mem_support_iff]
        rw [hMf]; split_ifs <;> omega
      · simp only [Finset.mem_filter, show q ∉ M.primeFactors from fun h => hqp (Nat.prime_of_mem_primeFactors h),
          show q ∉ P.s.primeFactors from fun h => hqp (Nat.prime_of_mem_primeFactors h),
          show q ∉ P.v.primeFactors from fun h => hqp (Nat.prime_of_mem_primeFactors h), false_and, ↓reduceIte, add_zero, mul_zero]
    · simp only [Finset.mem_filter, hq4, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
  have hB := sigma_branchB_square_closure_le_index P
  have hσ_sq_le : σ 1 ((s3 * v3) ^ 2) ≤ P.s * P.u ^ 2 :=
    hBb_eq ▸ le_trans hB.2.2.1 (Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)) hB.2.2.2.1)
  have hle3 : s3 * v3 ^ 2 ≤ s1 * P.u ^ 2 := Nat.le_of_mul_le_mul_left (le_trans (show s3 * (s3 * v3 ^ 2) ≤ σ 1 ((s3 * v3) ^ 2) by
    rw [show s3 * (s3 * v3 ^ 2) = (s3 * v3) ^ 2 by ring]; exact le_sigma_of_pos (pow_pos (Nat.mul_pos prod_filter_pos (prod_filter_pow_pos _)) 2))
    (by rw [show s3 * (s1 * P.u ^ 2) = P.s * P.u ^ 2 by rw [hs_split]; ring]; exact hσ_sq_le)) prod_filter_pos
  have hlt3 : 1 < s3 * v3 → s3 * v3 ^ 2 < s1 * P.u ^ 2 := fun hgt1 =>
    lt_of_mul_lt_mul_left (lt_of_lt_of_le (show s3 * (s3 * v3 ^ 2) < σ 1 ((s3 * v3) ^ 2) by
      rw [show s3 * (s3 * v3 ^ 2) = (s3 * v3) ^ 2 by ring]; exact lt_sigma_of_one_lt' (one_lt_pow₀ hgt1 (by decide)))
      (by rw [show s3 * (s1 * P.u ^ 2) = P.s * P.u ^ 2 by rw [hs_split]; ring]; exact hσ_sq_le)) (Nat.zero_le _)
  have hhalf_eq : (P.p + 1) / 2 = (s1 * v1 ^ 2) * (s3 * v3 ^ 2) := by rw [hhalf_p, hs_split, hv_split]; ring
  exact ⟨⟨hs_split, hv_split⟩, hσ_sq_le, ⟨hle3, hlt3⟩,
    ⟨by rw [hhalf_eq]; exact le_trans (Nat.mul_le_mul_left _ hle3) (by rw [show (s1 * v1 ^ 2) * (s1 * P.u ^ 2) = (s1 * v1 * P.u) ^ 2 by ring]),
     fun hgt1 => by rw [hhalf_eq]; exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (hlt3 hgt1) (Nat.mul_pos prod_filter_pos (pow_pos (prod_filter_pow_pos _) 2))) (by ring)⟩⟩

/-! ### Block 3 — Exponential BFS Girth Domination & Forced Euler 2-Cycle -/

private theorem mem_bfsBall_succ {n u k r : ℕ} :
    r ∈ bfsBall n u (k + 1) ↔ r ∈ bfsBall n u k ∨ (r ∈ n.primeFactors ∧ ∃ q ∈ bfsBall n u k, sigmaEdge n q r) := by
  classical
  simp only [bfsBall, Finset.mem_union, Finset.mem_filter]
private theorem mem_bfsBall_self (n u : ℕ) : ∀ k, u ∈ bfsBall n u k
  | 0 => Finset.mem_singleton_self u
  | k + 1 => mem_bfsBall_succ.mpr (Or.inl (mem_bfsBall_self n u k))
private theorem bfsBall_subset_primeFactors {n u : ℕ} (hu : u ∈ n.primeFactors) : ∀ k, bfsBall n u k ⊆ n.primeFactors
  | 0 => Finset.singleton_subset_iff.mpr hu
  | k + 1 => fun _ hr => (mem_bfsBall_succ.mp hr).elim (bfsBall_subset_primeFactors hu k ·) (·.1)
private theorem bfsBall_mono (n u : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : bfsBall n u k₁ ⊆ bfsBall n u k₂ := by
  induction k₂ with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih => exact (Nat.eq_or_lt_of_le h).elim (fun h => h ▸ subset_rfl) fun hlt _ hr =>
      mem_bfsBall_succ.mpr (Or.inl (ih (Nat.lt_succ_iff.mp hlt) hr))

/-- **Block 3.1 — Exponential BFS Girth Domination**. -/
theorem sigma_euler_girth_domination {n d : ℕ} (P : OddPerfectParams n) (hd : 1 ≤ d)
    (hgirth : ∀ q ∈ (bfsBall n P.p d).erase P.p, ¬ sigmaEdge n q P.p) : (P.s * P.v ^ 2) ^ (d + 1) < P.m ^ 2 := by
  obtain ⟨hpf_eq, _, _, _⟩ := omega_and_radical_eq_of_params n P
  have hp_mem : P.p ∈ n.primeFactors := hpf_eq ▸ Finset.mem_insert_self _ _
  let B := bfsBall n P.p; let N : ℕ → ℕ := fun k => partPow n ((B k).erase P.p)
  have hstep : ∀ k ≤ d, (P.s * P.v ^ 2) * σ 1 (N k) ≤ N (k + 1) := fun k hk => by
    have hBk_sub := bfsBall_subset_primeFactors hp_mem k
    have hEk_sub := (Finset.erase_subset P.p (B k)).trans hBk_sub
    have hEk1_sub := (Finset.erase_subset P.p (B (k + 1))).trans (bfsBall_subset_primeFactors hp_mem (k + 1))
    have hLHS : sigmaFlow n (B k) n.primeFactors = (P.s * P.v ^ 2) * σ 1 (N k) := by
      have hun : ({P.p} : Finset ℕ) ∪ (B k).erase P.p = B k := by
        rw [Finset.singleton_union, Finset.insert_erase (mem_bfsBall_self n P.p k)]
      rw [← hun, show sigmaFlow n ({P.p} ∪ (B k).erase P.p) n.primeFactors =
        sigmaFlow n {P.p} n.primeFactors * sigmaFlow n ((B k).erase P.p) n.primeFactors from
          Finset.prod_union (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase P.p _)),
        sigmaFlow_euler_all_right P, sigmaFlow_all_right P hEk_sub (Finset.notMem_erase P.p _)]
    have hno : sigmaFlow n (B k) (n.primeFactors \ (B (k + 1)).erase P.p) = 1 :=
      sigmaFlow_eq_one_of_no_edge hBk_sub Finset.sdiff_subset fun q hq r hr hedge => by
        have hr_B1 := mem_bfsBall_succ.mpr (Or.inr ⟨(Finset.mem_sdiff.mp hr).1, q, hq, hedge⟩)
        have hrp : r = P.p := by_contra fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_erase.mpr ⟨h, hr_B1⟩)
        rw [hrp] at hedge
        by_cases hqp : q = P.p
        · have hd' := hqp ▸ hedge.2.2; rw [factorization_euler_prime P] at hd'
          exact P.hp_prime.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (coprime_prime_sigma_one_prime_pow P.hp_prime P.α) dvd_rfl hd')
        · exact hgirth q (Finset.mem_erase.mpr ⟨hqp, bfsBall_mono n P.p hk hq⟩) hedge
    have hdvd : (P.s * P.v ^ 2) * σ 1 (N k) ∣ N (k + 1) := by
      rw [← hLHS, ← Finset.union_sdiff_of_subset hEk1_sub, sigmaFlow_union_right disjoint_sdiff_self_right, hno, mul_one]
      change sigmaFlow n (B k) ((B (k + 1)).erase P.p) ∣ partPow n ((B (k + 1)).erase P.p)
      rw [← sigmaFlow_all_left P hEk1_sub]; exact Finset.prod_dvd_prod_of_subset _ _ _ hBk_sub
    exact Nat.le_of_dvd (partPow_pos hEk1_sub) hdvd
  have hsv_gt1 : 1 < P.s * P.v ^ 2 := by
    have : 5 ≤ P.p ^ P.α := le_trans (by have := P.hp_prime.two_le; have := P.hp4; omega)
      (Nat.le_self_pow (by have := P.hα4; omega) P.p)
    have hlt := lt_sigma_of_one_lt' (by omega : 1 < P.p ^ P.α)
    rw [P.hsigma_p, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring] at hlt; omega
  have hind : ∀ j ≤ d, (P.s * P.v ^ 2) ^ (j + 1) ≤ N (j + 1) ∧ (1 ≤ j → (P.s * P.v ^ 2) ^ (j + 1) < N (j + 1)) := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨?_, by omega⟩; have h0 := hstep 0 (Nat.zero_le d); rw [zero_add, pow_one]
      rwa [show N 0 = 1 by simp only [N, B, bfsBall, Finset.erase_singleton, partPow, Finset.prod_empty],
        show σ 1 1 = 1 by rw [sigma_one_apply]; decide, mul_one] at h0
    | succ j ih =>
      intro hjd; have hprev := (ih (by omega)).1
      have hlt : (P.s * P.v ^ 2) ^ (j + 1 + 1) < N (j + 1 + 1) :=
        lt_of_lt_of_le (lt_of_le_of_lt (pow_succ' (P.s * P.v ^ 2) (j + 1) ▸ Nat.mul_le_mul_left _ hprev)
          (Nat.mul_lt_mul_of_pos_left (lt_sigma_of_one_lt' (lt_of_lt_of_le (one_lt_pow₀ hsv_gt1 (by omega)) hprev))
            (by omega))) (hstep (j + 1) hjd)
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
  exact lt_of_lt_of_le ((hind d le_rfl).2 hd) (by
    rw [← partPow_m_primeFactors P]
    exact Nat.le_of_dvd (partPow_pos (hpf_eq ▸ Finset.subset_insert _ _)) (Finset.prod_dvd_prod_of_subset _ _ _ fun q hq =>
      (Finset.mem_insert.mp (hpf_eq ▸ bfsBall_subset_primeFactors hp_mem (d + 1) (Finset.mem_of_mem_erase hq))).resolve_left
        (Finset.ne_of_mem_erase hq)))

/-- **Block 3.2 — Forced Euler 2-Cycle when `P.u ≤ P.v`**. -/
theorem sigma_euler_two_cycle_of_u_le_v {n : ℕ} (P : OddPerfectParams n) (huv : P.u ≤ P.v) :
    ∃ r ∈ P.m.primeFactors, sigmaEdge n P.p r ∧ sigmaEdge n r P.p ∧
      (r : ZMod P.p) ^ oddPart (P.p - 1) = 1 ∧ (P.α = 1 → r % 4 = 1) := by
  obtain ⟨_, _, _, _, _, _, hm_odd⟩ := odd_and_perfect_of_params P
  obtain ⟨hpf_eq, _, _, _⟩ := omega_and_radical_eq_of_params n P
  have hm2_le : P.m ^ 2 ≤ (P.s * P.v ^ 2) ^ (1 + 1) :=
    calc P.m ^ 2 = (P.s ^ 2 * P.v ^ 2) * P.u ^ 2 := by dsimp only [OddPerfectParams.m]; ring
      _ ≤ (P.s ^ 2 * P.v ^ 2) * P.v ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv 2)
      _ = (P.s * P.v ^ 2) ^ (1 + 1) := by ring
  obtain ⟨r, hr_er, hret⟩ : ∃ r ∈ (bfsBall n P.p 1).erase P.p, sigmaEdge n r P.p := by
    by_contra hno; push Not at hno; exact absurd (sigma_euler_girth_domination P le_rfl hno) (Nat.not_lt.mpr hm2_le)
  have hrp_ne := Finset.ne_of_mem_erase hr_er
  obtain ⟨hr_n, q, hq_p, hedge_pr⟩ := (mem_bfsBall_succ.mp (Finset.mem_of_mem_erase hr_er)).resolve_left
    fun h0 => hrp_ne (Finset.mem_singleton.mp h0)
  rw [Finset.mem_singleton.mp hq_p] at hedge_pr
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_insert.mp (hpf_eq ▸ hr_n)).resolve_left hrp_ne
  have hr_prime := Nat.prime_of_mem_primeFactors hr_m
  refine ⟨r, hr_m, hedge_pr, hret, (non_euler_sigma_edge_power_residue hr_prime P.hp_prime
    (by have := P.hp4; omega) (even_val_of_ne_euler P hr_prime hrp_ne) hret.2.2).2.2.1, fun hα => ?_⟩
  obtain ⟨_, _⟩ := hr_prime.odd_of_ne_two (ne_two_of_odd_mem_pf hm_odd hr_m)
  exact (by omega : r % 4 = 1 ∨ r % 4 = 3).elim id fun h3 => False.elim <| by
    have hd := hedge_pr.2.2
    rw [factorization_euler_prime P, hα, sigma_one_apply_prime_pow P.hp_prime, sum_range_succ, sum_range_one, pow_zero, pow_one] at hd
    exact no_euler_two_cycle_of_three_mod_four_dvd_B_half P hr_prime h3
      (by simpa only [hα, show (1 + 1) / 2 = 1 by decide, pow_one, add_comm] using hd) hret

/-! ### Block 4 — Cyclotomic Cut Escape Bound & Descartes Anti-Spoof Certificate -/

/-- **Block 4.1 — Cyclotomic Cut Escape Bound**. -/
theorem sigma_cyclotomic_cut_escape_bound {n ℓ k : ℕ} (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) (hp_mod : P.p % ℓ ^ k ≠ 1) :
    let M := n.primeFactors.filter (fun r => r % ℓ ^ k = 1)
    let D := n.primeFactors.filter (fun q => ℓ ^ k ∣ n.factorization q + 1)
    ∏ q ∈ D \ M, psiPrimePow ℓ k q ≤ sigmaFlow n (n.primeFactors \ M) M ∧
    sigmaFlow n (n.primeFactors \ M) M ≤ sigmaFlow n M (n.primeFactors \ M) ∧
    (M.Nonempty → sigmaFlow n (n.primeFactors \ M) M < sigmaFlow n M (n.primeFactors \ M)) := by
  intro M D; obtain ⟨hodd, hperf, hσ, _, _, _, _⟩ := odd_and_perfect_of_params P
  have hM_sub : M ⊆ n.primeFactors := Finset.filter_subset _ _
  have hcut := (sigmaFlow_cut_balance_nat P hM_sub fun h => hp_mod (Finset.mem_filter.mp h).2).2.2.2
  have hpsi_dvd_each : ∀ q ∈ D \ M,
      psiPrimePow ℓ k q ∣ ∏ r ∈ M, r ^ (σ 1 (q ^ n.factorization q)).factorization r := fun q hq => by
    obtain ⟨hq_n, hq_div⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
    have hqp := Nat.prime_of_mem_primeFactors hq_n
    have hpsi_pos : 0 < psiPrimePow ℓ k q := lt_trans Nat.zero_lt_one (one_lt_psiPrimePow hℓ hℓ_odd hqp
      (hqp.odd_of_ne_two (ne_two_of_odd_mem_pf hodd hq_n)))
    have hpsi_dvd_σ : psiPrimePow ℓ k q ∣ σ 1 (q ^ n.factorization q) :=
      (psiPrimePow_dvd_phiPrimePow hℓ).trans (by
        rw [sigma_one_apply_prime_pow hqp]
        simpa only [Finset.Icc_self, Finset.prod_singleton] using phiPrimePow_prod_dvd_geom_sum (q := q) hk hq_div)
    refine (Nat.factorization_le_iff_dvd hpsi_pos.ne' (prod_filter_pow_pos _).ne').mp fun r => ?_
    rw [factorization_prod_prime_pow (fun _ hr => Nat.prime_of_mem_primeFactors (hM_sub hr)) _ r]
    by_cases hrM : r ∈ M
    · simp only [hrM, ↓reduceIte]
      exact (Nat.factorization_le_iff_dvd hpsi_pos.ne' (sigma_pos 1 _ (pow_ne_zero _ hqp.ne_zero)).ne').mpr hpsi_dvd_σ r
    · simp only [hrM, ↓reduceIte]
      by_cases hrp : r.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hrM ?_]
        have hmod := (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd hk hrp hd).2
        have hℓk3 : 3 ≤ ℓ ^ k := le_trans (by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega) (Nat.le_self_pow (by omega) ℓ)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, dvd_of_dvd_two_mul_ne_two hrp
          (fun h2 => by rw [h2, Nat.mod_eq_of_lt (by omega : 2 < ℓ ^ k)] at hmod; omega)
          (hd.trans (hpsi_dvd_σ.trans (sigma_pow_dvd_two_mul hperf.2.ne' hσ hq_n))), hperf.2.ne'⟩, hmod⟩
      · rw [Nat.factorization_eq_zero_of_not_prime _ hrp]
  exact ⟨Nat.le_of_dvd (sigmaFlow_pos hM_sub) ((Finset.prod_dvd_prod_of_dvd _ _ hpsi_dvd_each).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) subset_rfl))),
    by by_cases hMne : M.Nonempty <;> [ exact le_of_lt (hcut hMne).2 ;
        (rw [Finset.not_nonempty_iff_eq_empty.mp hMne]; unfold sigmaFlow; simp only [Finset.prod_empty, Finset.prod_const_one, le_refl]) ],
    fun hne => (hcut hne).2⟩

/-- **Block 4.2 — Descartes Spoof Anti-Spoof Certificate**. -/
theorem descartesSpoof_cut_balance_breaker :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
    ¬ Nat.Prime 22021 ∧ ¬ (7 * 11 ^ 2 < 13 * 3 ^ 2) ∧ ¬ ((22021 + 1) / 2 ≤ (13 * 1 * 3) ^ 2) ∧
    ¬ (σ 1 ((7 * 11) ^ 2) ≤ 13 * 7 * 3 ^ 2) ∧ 3 ≤ 11 ∧
    ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (r ^ 2)) := by
  have hσ_sq : ∀ {r : ℕ}, r.Prime → σ 1 (r ^ 2) = 1 + r + r ^ 2 := fun hr => by
    rw [sigma_one_apply_prime_pow hr, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one]
  have hσ77 : σ 1 ((7 * 11) ^ 2) = 57 * 133 := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((by norm_num : Nat.Coprime 7 11).pow 2 2),
      hσ_sq (by norm_num : Nat.Prime 7), hσ_sq (by norm_num : Nat.Prime 11)]; norm_num
  refine ⟨descartesSpoof_isSpoofPerfect, by unfold descartesSpoof spoofValue; norm_num,
    by norm_num, by norm_num, by norm_num, by rw [hσ77]; norm_num, by norm_num, fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (rw [hσ_sq (by norm_num)]; norm_num)⟩

end Strategy.Proofs
