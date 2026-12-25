module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Assumptions.Helpers
public import Strategy.CanonicalForm
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Primorial
import Assumptions.Proofs.AcquaahKonyagin
import Assumptions.Proofs.Euler
import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic
import Strategy.Proofs.GrunAndMinFac
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `Ω`-Conservation, Minimum-Prime Out-Degree Barrier, Integral-Free Complex
Dirichlet-Character Mertens (`mod 7`, `mod 11`, `mod 8`), and Iso-Scalarity Kill
-/
public section
namespace Strategy.Proofs
open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped Nat sigma

/-! ### Block 1 — Exact `Ω`-Conservation, Minimum-Prime Out-Degree Barrier & Strict Out-Regular Kill -/
private lemma odd_of_dvd_odd_bm {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a :=
  Nat.not_even_iff_odd.mp fun hev ↦ (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) h))
private lemma odd_m_and_opn_bm {n : ℕ} (P : OddPerfectParams n) : Odd P.m ∧ Odd n ∧ Nat.Perfect n := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k := fun r k N hr ↦ by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
    | succ N ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hσm : Odd (σ 1 (P.m ^ 2)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne')]
    refine Finset.prod_induction (fun q ↦ σ 1 (q ^ (P.m ^ 2).factorization q)) Odd (fun _ _ ha hb ↦ ha.mul hb) (by decide) fun q hq ↦ ?_
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    rw [show (P.m ^ 2).factorization q = 2 * P.m.factorization q by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
    rcases hq_pr.eq_two_or_odd with rfl | hq_odd
    · have hg := sigma_one_prime_pow_geom_eq Nat.prime_two (2 * P.m.factorization 2); have hpow_ge : 2 ≤ 2 ^ (2 * P.m.factorization 2 + 1) := (by rw [pow_succ]; exact Nat.le_mul_of_pos_left 2 (pow_pos (by decide) _)); have hev : 2 ∣ 2 ^ (2 * P.m.factorization 2 + 1) := dvd_pow_self 2 (Nat.succ_ne_zero _); exact Nat.odd_iff.mpr (by omega)
    · rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_pr (Nat.odd_iff.mpr hq_odd), Nat.not_odd_iff_even]; exact ⟨P.m.factorization q, by omega⟩
  rw [P.hsigma_m] at hσm; have hs_odd : Odd P.s := odd_of_dvd_odd_bm hσm ⟨P.p ^ P.α * P.u ^ 2, by ring⟩; have hu_odd : Odd P.u := odd_of_dvd_odd_bm hσm ⟨P.p ^ P.α * P.s * P.u, by ring⟩
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by have hσp := P.hsigma_p; rw [sigma_one_prime_pow P.hp_prime] at hσp; have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := (by rw [← hσp, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega); by_contra h; rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩; have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩; omega)
  have hm_odd : Odd P.m := (hs_odd.mul hu_odd).mul hv_odd; have hn_odd : Odd n := (by rw [P.hn_eq]; exact (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow.mul hm_odd.pow); have hn_pos : 0 < n := (by rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos hm_pos 2))
  have hσn : σ 1 n = 2 * n :=
    calc σ 1 n = σ 1 (P.p ^ P.α * P.m ^ 2) := congrArg (σ 1) P.hn_eq
      _ = σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := isMultiplicative_sigma.map_mul_of_coprime ((P.hcop.pow_left P.α).pow_right 2)
      _ = 2 * (P.p ^ P.α * P.m ^ 2) := by rw [P.hsigma_p, P.hsigma_m]; dsimp only [OddPerfectParams.m]; ring
      _ = 2 * n := congrArg (2 * ·) P.hn_eq.symm
  exact ⟨hm_odd, hn_odd, (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mpr (by rw [← sigma_one_apply]; exact hσn)⟩

/-- Complete additivity of `bigOmega` on nonzero natural numbers. -/
theorem bigOmega_mul_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega; rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

/-- `Ω(p ^ k) = k` for every prime `p`. -/
theorem bigOmega_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp only [pow_zero, bigOmega, Nat.primeFactorsList_one, List.length_nil]
  | succ k ih => rw [pow_succ, bigOmega_mul_eq (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih]; simp only [bigOmega, Nat.primeFactorsList_prime hp, List.length_singleton]

/-- Complete additivity of `bigOmega` over finite products of nonzero natural numbers. -/
theorem bigOmega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) : bigOmega (∏ i ∈ s, f i) = ∑ i ∈ s, bigOmega (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, bigOmega, Nat.primeFactorsList_one, List.length_nil]
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bigOmega_mul_eq (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

/-- Lower bound `M ^ Ω(x) ≤ x` when every prime divisor of `x ≠ 0` is at least `M`. -/
theorem pow_bigOmega_le_of_forall_prime_dvd {x M : ℕ} (hx : x ≠ 0) (hM : ∀ r : ℕ, r.Prime → r ∣ x → M ≤ r) : M ^ bigOmega x ≤ x := by
  have hlist : ∀ (L : List ℕ), (∀ r ∈ L, M ≤ r) → M ^ L.length ≤ L.prod := fun L hL ↦ by
    induction L with
    | nil => simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
    | cons a t ih => simp only [List.length_cons, pow_succ', List.prod_cons]; exact Nat.mul_le_mul (hL a List.mem_cons_self) (ih fun r hr ↦ hL r (List.mem_cons_of_mem a hr))
  unfold bigOmega; conv_rhs => rw [← Nat.prod_primeFactorsList hx]
  exact hlist x.primeFactorsList fun r hr ↦ hM r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)

/-- Any natural number with `Ω(x) = 1` is prime. -/
theorem prime_of_bigOmega_eq_one {x : ℕ} (h : bigOmega x = 1) : x.Prime := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at h; simp only [bigOmega, Nat.primeFactorsList_zero, List.length_nil] at h; omega
  unfold bigOmega at h; rcases List.length_eq_one_iff.mp h with ⟨p, hp⟩
  have hpx : p = x := (by have := Nat.prod_primeFactorsList hx0; rwa [hp, List.prod_singleton] at this)
  exact hpx ▸ Nat.prime_of_mem_primeFactorsList (hp ▸ List.mem_singleton_self p)

/-- Strict prime-power divisor-sum bound: `σ 1 (q ^ a) < (q + 2) ^ a` for prime `q ≥ 3`, `a ≥ 2`. -/
theorem sigma_prime_pow_lt_add_two_pow {q a : ℕ} (hq_pr : q.Prime) (hq : 3 ≤ q) (ha : 2 ≤ a) : σ 1 (q ^ a) < (q + 2) ^ a := by
  have hbinom : q ^ a + 4 * q ^ (a - 1) ≤ (q + 2) ^ a := by
    induction a, ha using Nat.le_induction with
    | base => rw [show 2 - 1 = 1 from rfl, pow_one, show (q + 2) ^ 2 = q ^ 2 + 4 * q + 4 by ring]; omega
    | succ k hk ih =>
      have hk1 : q ^ (k - 1) * q = q ^ k := (by rw [← pow_succ, Nat.sub_add_cancel (by omega)])
      rw [pow_succ (q + 2) k, Nat.add_sub_cancel]
      exact le_trans (by rw [show (q ^ k + 4 * q ^ (k - 1)) * (q + 2) = q ^ k * q + 2 * q ^ k + 4 * (q ^ (k - 1) * q) + 8 * q ^ (k - 1) by ring, ← pow_succ, hk1]; omega) (Nat.mul_le_mul_right (q + 2) ih)
  have hgeom := sigma_one_prime_pow_geom_eq hq_pr a
  have hq_pred : q ^ 2 ≤ (q - 1) * (q + 4) := (by set t := q - 1; have hqt : q = t + 1 := (by omega); have ht2 : 2 ≤ t := (by omega); rw [hqt]; nlinarith)
  have hmid : q ^ (a + 1) ≤ (q - 1) * (q ^ a + 4 * q ^ (a - 1)) := by
    rw [show q ^ (a + 1) = q ^ 2 * q ^ (a - 1) by rw [← pow_add, show 2 + (a - 1) = a + 1 by omega],
      show q ^ a = q * q ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      show (q - 1) * (q * q ^ (a - 1) + 4 * q ^ (a - 1)) = ((q - 1) * (q + 4)) * q ^ (a - 1) by ring]; exact Nat.mul_le_mul_right _ hq_pred
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (by omega : (q - 1) * σ 1 (q ^ a) < q ^ (a + 1)) (le_trans hmid (Nat.mul_le_mul_left _ hbinom)))

/-- The smallest prime factor of an odd perfect number is never the Euler prime `P.p`. -/
theorem minFac_ne_euler_prime {n : ℕ} (P : OddPerfectParams n) : n.minFac ≠ P.p := by
  have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); set k := (P.p + 1) / 2; have hk_eq : 2 * k = P.p + 1 := (by have := P.hp4; omega)
  have h2k_dvd : 2 * k ∣ 2 * (P.s * P.v ^ 2) := (by rw [hk_eq, ← mul_assoc, ← P.hsigma_p]; exact one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by have := P.hα4; omega)))
  have hk_dvd_n : k ∣ n := (by rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_trans ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2k_dvd) ⟨P.s * P.u ^ 2, by ring⟩) _)
  have := Nat.minFac_le_of_dvd (by omega : 2 ≤ k) hk_dvd_n; omega

/-- If every prime divisor of `σ 1 (q ^ (2 * e_q))` strictly exceeds `q`, then `Ω(σ 1 (q ^ (2 * e_q))) ≤ 2 * e_q - 1`. -/
theorem opn_out_neighbors_gt_implies_bigOmega_sigma_lt {n q : ℕ} (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors)
    (hgt : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q < r) : bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) ≤ 2 * P.m.factorization q - 1 := by
  obtain ⟨hm_odd, _, _⟩ := odd_m_and_opn_bm P; have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_dvd_odd_bm hm_odd (Nat.dvd_of_mem_primeFactors hq); have hq3 : 3 ≤ q := (by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega)
  have he1 : 1 ≤ P.m.factorization q := (by have : P.m.factorization q ≠ 0 := (by rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq); omega)
  set a := 2 * P.m.factorization q; have ha2 : 2 ≤ a := (by omega)
  have hσ_odd : Odd (σ 1 (q ^ a)) := (by rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_pr hq_odd, Nat.not_odd_iff_even]; exact ⟨P.m.factorization q, by omega⟩)
  have hge : (q + 2) ^ bigOmega (σ 1 (q ^ a)) ≤ σ 1 (q ^ a) := pow_bigOmega_le_of_forall_prime_dvd (fun h0 ↦ Nat.not_odd_zero (h0 ▸ hσ_odd)) fun r hr hdvd ↦ by
    have := hgt r hr hdvd; have := Nat.odd_iff.mp hq_odd; have := Nat.odd_iff.mp (odd_of_dvd_odd_bm hσ_odd hdvd); omega
  have hΩ_lt : bigOmega (σ 1 (q ^ a)) < a := (Nat.pow_lt_pow_iff_right (by omega)).mp (lt_of_le_of_lt hge (sigma_prime_pow_lt_add_two_pow hq_pr hq3 ha2)); omega

/-- Minimum-prime out-degree barrier: `n.minFac ∈ P.m.primeFactors`, `1 ≤ v_{p₁}(m)`, and `Ω(σ 1 (p₁ ^ (2 * e))) ≤ 2 * e - 1`. -/
theorem minFac_omega_sigma_lt_two_mul_e {n : ℕ} (P : OddPerfectParams n) :
    n.minFac ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization n.minFac ∧ bigOmega (σ 1 (n.minFac ^ (2 * P.m.factorization n.minFac))) ≤ 2 * P.m.factorization n.minFac - 1 := by
  obtain ⟨_, hn_odd, hn_perf⟩ := odd_m_and_opn_bm P
  have hn_ne1 : n ≠ 1 := fun h1 ↦ by rw [h1] at hn_perf; have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hn_perf; simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_mem_n : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn_ne1, Nat.minFac_dvd n, hn_perf.2.ne'⟩
  rw [(omega_and_radical_eq_of_params n P).1, Finset.mem_insert] at hmf_mem_n; have hmf_mem_m : n.minFac ∈ P.m.primeFactors := hmf_mem_n.resolve_left (minFac_ne_euler_prime P)
  have he1 : 1 ≤ P.m.factorization n.minFac := (by have : P.m.factorization n.minFac ≠ 0 := (by rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hmf_mem_m); omega)
  refine ⟨hmf_mem_m, he1, opn_out_neighbors_gt_implies_bigOmega_sigma_lt P hmf_mem_m fun r hr hdvd ↦ ?_⟩
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hσq_dvd_σm2 : σ 1 (n.minFac ^ (2 * P.m.factorization n.minFac)) ∣ σ 1 (P.m ^ 2) := (by rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide), ← show (P.m ^ 2).factorization n.minFac = 2 * P.m.factorization n.minFac by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]; exact Finset.dvd_prod_of_mem _ hmf_mem_m)
  have hσm2_dvd_2n : σ 1 (P.m ^ 2) ∣ 2 * n := ⟨σ 1 (P.p ^ P.α), by (conv_lhs => rw [P.hn_eq]); rw [P.hsigma_p, P.hsigma_m]; ring⟩
  have hmf_pr := Nat.minFac_prime hn_ne1; have hmf_odd : Odd n.minFac := odd_of_dvd_odd_bm hn_odd (Nat.minFac_dvd n)
  have hσ_odd : Odd (σ 1 (n.minFac ^ (2 * P.m.factorization n.minFac))) := (by rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hmf_pr hmf_odd, Nat.not_odd_iff_even]; exact ⟨P.m.factorization n.minFac, by omega⟩)
  have hr_dvd_n : r ∣ n := (hr.dvd_mul.mp (dvd_trans (dvd_trans hdvd hσq_dvd_σm2) hσm2_dvd_2n)).resolve_left fun h2 ↦ (Nat.not_even_iff_odd.mpr hσ_odd) (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) ▸ hdvd))
  have hle := Nat.minFac_le_of_dvd hr.two_le hr_dvd_n; have hne : r ≠ n.minFac := fun heq ↦ (hmf_pr.coprime_iff_not_dvd.mp (prime_coprime_sigma_one_prime_pow hmf_pr _)) (heq ▸ hdvd); omega

/-- If `v_{p₁}(m) = 1` for `p₁ = n.minFac`, then `σ 1 (p₁ ^ 2)` is prime. -/
theorem minFac_exp_two_sigma_prime {n : ℕ} (P : OddPerfectParams n) (he : P.m.factorization n.minFac = 1) : (σ 1 (n.minFac ^ 2)).Prime := by
  obtain ⟨hmf_mem, _, hle⟩ := minFac_omega_sigma_lt_two_mul_e P; rw [he, mul_one] at hle; have hmf_pr : n.minFac.Prime := Nat.prime_of_mem_primeFactors hmf_mem
  have hσ_gt1 : 1 < σ 1 (n.minFac ^ 2) := (by rw [sigma_one_prime_pow hmf_pr]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; have := hmf_pr.two_le; nlinarith)
  have hΩ_pos : 1 ≤ bigOmega (σ 1 (n.minFac ^ 2)) := (by by_contra h0; have hlen0 : (σ 1 (n.minFac ^ 2)).primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by unfold bigOmega at h0; omega); have hprod := Nat.prod_primeFactorsList (by omega : σ 1 (n.minFac ^ 2) ≠ 0); rw [hlen0, List.prod_nil] at hprod; omega)
  exact prime_of_bigOmega_eq_one (by omega)

/-- Unconditional kill of EVERY strict `(2 e_q)`-out-regular OPN (including strict `(6, 10)`-biregular). -/
theorem no_out_regular_sigma_graph_opn {n : ℕ} (P : OddPerfectParams n) (hreg : ∀ q ∈ P.m.primeFactors, 2 * P.m.factorization q ≤ bigOmega (σ 1 (q ^ (2 * P.m.factorization q)))) : False := by
  obtain ⟨hmf_mem, he1, hlt⟩ := minFac_omega_sigma_lt_two_mul_e P; have := hreg n.minFac hmf_mem; omega

/-- Exact global `Ω`-conservation law for every odd perfect number. -/
theorem opn_bigOmega_conservation_law {n : ℕ} (P : OddPerfectParams n) :
    bigOmega (σ 1 (P.p ^ P.α)) + ∑ q ∈ P.m.primeFactors, bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) = (P.α + 1) + ∑ q ∈ P.m.primeFactors, (2 * P.m.factorization q) ∧
    ((bigOmega (σ 1 (P.p ^ P.α)) : ℤ) - ((P.α + 1 : ℕ) : ℤ)) + ∑ q ∈ P.m.primeFactors, ((bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) : ℤ) - ((2 * P.m.factorization q : ℕ) : ℤ)) = 0 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos; have hm2_ne0 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hσm2_eq : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := (by rw [sigma_one_eq_prod_primeFactors hm2_ne0, Nat.primeFactors_pow P.m (by decide)]; exact Finset.prod_congr rfl fun q _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul])
  have hm2_eq : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := (by conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm2_ne0]; rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)]; exact Finset.prod_congr rfl fun q _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul])
  have hprod_eq : σ 1 (P.p ^ P.α) * ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) = 2 * P.p ^ P.α * ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := (by rw [← hσm2_eq, ← hm2_eq, P.hsigma_p, P.hsigma_m]; ring)
  have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 := (by rw [P.hsigma_p]; exact mul_ne_zero (mul_ne_zero (by decide) P.hs_pos.ne') (pow_ne_zero 2 P.hv_pos.ne'))
  have hσq_ne0 : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 := fun q hq ↦ by have hq_pr := Nat.prime_of_mem_primeFactors hq; rw [sigma_one_prime_pow hq_pr]; exact (Finset.sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have hq_ne0 : ∀ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) ≠ 0 := fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hnat : bigOmega (σ 1 (P.p ^ P.α)) + ∑ q ∈ P.m.primeFactors, bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) = (P.α + 1) + ∑ q ∈ P.m.primeFactors, (2 * P.m.factorization q) := by
    have hΩ := congrArg bigOmega hprod_eq
    rw [bigOmega_mul_eq hσp_ne0 (Finset.prod_ne_zero_iff.mpr hσq_ne0), bigOmega_prod _ _ hσq_ne0, bigOmega_mul_eq (mul_ne_zero (by decide) (pow_ne_zero P.α P.hp_prime.ne_zero)) (Finset.prod_ne_zero_iff.mpr hq_ne0),
      bigOmega_mul_eq (by decide) (pow_ne_zero P.α P.hp_prime.ne_zero), show bigOmega 2 = 1 from by simp only [bigOmega, Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton],
      bigOmega_prime_pow P.hp_prime P.α, bigOmega_prod _ _ hq_ne0, Finset.sum_congr rfl fun q hq ↦ bigOmega_prime_pow (Nat.prime_of_mem_primeFactors hq) _, add_comm 1 P.α] at hΩ; exact hΩ
  refine ⟨hnat, ?_⟩; rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  have hcast : ((bigOmega (σ 1 (P.p ^ P.α)) : ℤ) + ((∑ q ∈ P.m.primeFactors, bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℤ)) = ((P.α + 1 : ℕ) : ℤ) + ((∑ q ∈ P.m.primeFactors, (2 * P.m.factorization q) : ℕ) : ℤ) := (by exact_mod_cast hnat); linarith

/-- Nonemptiness of `P.m.primeFactors` for every `OddPerfectParams n`. -/
theorem m_primeFactors_nonempty {n : ℕ} (P : OddPerfectParams n) : P.m.primeFactors.Nonempty := ⟨n.minFac, (minFac_omega_sigma_lt_two_mul_e P).1⟩

private lemma cunningham_pow_two_mod_bm {w p : ℕ} (hw : w.Prime) (hp : p.Prime) (heq : 2 * w = p + 1) (k : ℕ) (hdvd : p ∣ σ 1 (w ^ k)) : p ∣ 2 ^ (k + 1) - 1 := by
  have hmod : ∀ j : ℕ, (2 ^ j * ∑ i ∈ Finset.range (j + 1), w ^ i) % p = (2 ^ (j + 1) - 1) % p := fun j ↦ by
    induction j with
    | zero => simp only [zero_add, pow_zero, one_mul, Finset.sum_range_one, pow_one]; rfl
    | succ j ih =>
      have hrec : 2 ^ (j + 1) * ∑ i ∈ Finset.range (j + 2), w ^ i = 2 * (2 ^ j * ∑ i ∈ Finset.range (j + 1), w ^ i) + (2 * w) ^ (j + 1) := (by rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, mul_pow]; ring)
      have h2w_mod : (2 * w) ^ (j + 1) % p = 1 % p := (by rw [heq, Nat.pow_mod, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt, one_pow]; exact Nat.mod_eq_of_lt hp.one_lt)
      have h2eq : 2 * (2 ^ (j + 1) - 1) + 1 = 2 ^ (j + 2) - 1 := (by have := Nat.one_le_pow (j + 1) 2 (by decide); have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := (by rw [pow_succ']); omega)
      rw [hrec, Nat.add_mod, Nat.mul_mod, ih, ← Nat.mul_mod, h2w_mod, ← Nat.add_mod, h2eq]
  have h0 : (2 ^ k * σ 1 (w ^ k)) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
  rw [sigma_one_prime_pow hw, hmod k] at h0; exact Nat.dvd_of_mod_eq_zero h0

/-- Zero `m`-defect Cunningham pinning for `α = 1`. -/
theorem opn_zero_m_omega_defect_cunningham_pinning {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hzero : ∑ q ∈ P.m.primeFactors, ((bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) : ℤ) - ((2 * P.m.factorization q : ℕ) : ℤ)) = 0) :
    ∃ r_star : ℕ, r_star.Prime ∧ r_star ∈ P.m.primeFactors ∧ P.p + 1 = 2 * r_star ∧ ((∀ q ∈ P.m.primeFactors, q % 4 = 1) → P.p % 8 = 1) ∧
      (let w₀ := P.m.primeFactors.max' (m_primeFactors_nonempty P); r_star ≤ w₀ ∧ P.p < 2 * w₀ ∧ ((P.m.factorization w₀ = 3 ∨ P.m.factorization w₀ = 5) → P.p ∣ σ 1 (w₀ ^ (2 * P.m.factorization w₀)) → r_star ≠ w₀)) := by
  have hcons := (opn_bigOmega_conservation_law P).2; rw [hzero, add_zero, hα1] at hcons; have hΩ_p : bigOmega (σ 1 (P.p ^ 1)) = 2 := (by omega)
  have hσp1 : σ 1 (P.p ^ 1) = P.p + 1 := (by rw [sigma_one_prime_pow P.hp_prime 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring)
  set r_star := (P.p + 1) / 2; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hr_eq : P.p + 1 = 2 * r_star := (by have := P.hp4; omega)
  have hr_pr : r_star.Prime := prime_of_bigOmega_eq_one (by rw [hσp1, hr_eq, bigOmega_mul_eq (by decide) (by omega), show bigOmega 2 = 1 from by simp only [bigOmega, Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton]] at hΩ_p; omega)
  have hr_mem : r_star ∈ P.m.primeFactors := by
    have hσeq := P.hsigma_p; rw [hα1, hσp1, hr_eq, mul_assoc] at hσeq; have hr_sv2 : r_star = P.s * P.v ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hσeq
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_pr.dvd_of_dvd_pow (n := 2) ⟨P.s * P.u ^ 2, by rw [hr_sv2]; dsimp only [OddPerfectParams.m]; ring⟩, hm_pos.ne'⟩
  refine ⟨r_star, hr_pr, hr_mem, hr_eq, fun hall ↦ by have := hall r_star hr_mem; omega, ?_⟩
  dsimp only; set w₀ := P.m.primeFactors.max' (m_primeFactors_nonempty P)
  refine ⟨Finset.le_max' P.m.primeFactors r_star hr_mem, by have := Finset.le_max' P.m.primeFactors r_star hr_mem; omega, fun he hdvd hrew ↦ ?_⟩
  have hw₀_pr : w₀.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _); have h2w₀ : 2 * w₀ = P.p + 1 := (by rw [← hrew, hr_eq])
  rcases he with he3 | he5
  · rw [he3] at hdvd; have hp127 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp (cunningham_pow_two_mod_bm hw₀_pr P.hp_prime h2w₀ 6 hdvd); have := P.hp4; omega
  · rw [he5] at hdvd; have hd2047 : P.p ∣ 23 * 89 := cunningham_pow_two_mod_bm hw₀_pr P.hp_prime h2w₀ 10 hdvd
    rcases P.hp_prime.dvd_mul.mp hd2047 with h23 | h89
    · have hp23 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h23; have := P.hp4; omega
    · have hp89 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h89; exact absurd ((show w₀ = 45 by omega) ▸ hw₀_pr) (by norm_num)

/-! ### Block 2 — Generic Integral-Free Complex Dirichlet-Character Mertens Engine -/
private theorem Icc_insert_right_bm {a b : ℕ} (h : a ≤ b + 1) : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private theorem sum_Icc_split_bm {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ c) : ∑ x ∈ Finset.Icc a c, f x = (∑ x ∈ Finset.Icc a b, f x) + ∑ x ∈ Finset.Icc (b + 1) c, f x := by
  rw [show Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c from by ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union (Finset.disjoint_left.mpr fun x h1' h2' ↦ by have := (Finset.mem_Icc.mp h1').2; have := (Finset.mem_Icc.mp h2').1; omega)]
private theorem sum_Icc_sub_succ_bm (a N : ℕ) (f : ℕ → ℝ) (h : a ≤ N) : ∑ k ∈ Finset.Icc a N, (f (k - 1) - f k) = f (a - 1) - f N := by
  induction N, h using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih => rw [Icc_insert_right_bm (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring
private theorem abs_sum_real_diff_mul_antitone_bm {g f : ℕ → ℝ} {M : ℝ} {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    (hD : ∀ k, |(∑ n ∈ Finset.Icc 1 k, g n) - ∑ n ∈ Finset.Icc 1 (a - 1), g n| ≤ M) (hf_nn : ∀ k ∈ Finset.Icc a N, 0 ≤ f k) (hf_anti : ∀ k, a ≤ k → k < N → f (k + 1) ≤ f k) : |∑ k ∈ Finset.Icc a N, g k * f k| ≤ M * f a := by
  set C : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, g n; set D : ℕ → ℝ := fun k ↦ C k - C (a - 1)
  have hD_diff : ∀ k ∈ Finset.Icc a N, D k - D (k - 1) = g k := fun k hk ↦ by have hk1 : 1 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1; dsimp only [D, C]; rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hsbp : ∀ L, a ≤ L → ∑ k ∈ Finset.Icc a L, (D k - D (k - 1)) * f k = D L * f L - D (a - 1) * f a + ∑ k ∈ Finset.Ico a L, D k * (f k - f (k + 1)) := fun L hL ↦ by
    induction L, hL using Nat.le_induction with
    | base => simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]; ring
    | succ m hm ih => rw [Icc_insert_right_bm (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel, Finset.sum_Ico_succ_top hm]; ring
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [← hD_diff k hk], hsbp N haN, show D (a - 1) = 0 from sub_self _, zero_mul, sub_zero]
  calc |D N * f N + ∑ k ∈ Finset.Ico a N, D k * (f k - f (k + 1))| ≤ |D N * f N| + |∑ k ∈ Finset.Ico a N, D k * (f k - f (k + 1))| := abs_add_le _ _
    _ ≤ M * f N + ∑ k ∈ Finset.Ico a N, M * (f k - f (k + 1)) := add_le_add (by rw [abs_mul, abs_of_nonneg (hf_nn N (Finset.mem_Icc.mpr ⟨haN, le_rfl⟩))]; exact mul_le_mul_of_nonneg_right (hD N) (hf_nn N (Finset.mem_Icc.mpr ⟨haN, le_rfl⟩)))
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk ↦ by have hd := sub_nonneg.mpr (hf_anti k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2); rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right (hD k) hd))
    _ = M * f a := by rw [← Finset.mul_sum, show ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) = f a - f N from by simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (f := fun k ↦ -f k) haN]; ring

/-- Discrete real Dirichlet test for partial sums bounded by `B`: `|∑_{k=a}^N g k * f k| ≤ 2 * B * f a`. -/
theorem abs_sum_real_bounded_mul_antitone_le {g f : ℕ → ℝ} {B : ℝ} {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hB : 0 ≤ B)
    (hS : ∀ k, |∑ n ∈ Finset.Icc 1 k, g n| ≤ B) (hf_nn : ∀ k ∈ Finset.Icc a N, 0 ≤ f k) (hf_anti : ∀ k, a ≤ k → k < N → f (k + 1) ≤ f k) : |∑ k ∈ Finset.Icc a N, g k * f k| ≤ 2 * B * f a := by
  have _ := hB; exact abs_sum_real_diff_mul_antitone_bm ha haN (fun k ↦ le_trans (abs_sub _ _) (by linarith [hS k, hS (a - 1)])) hf_nn hf_anti

private theorem norm_sum_complex_bounded_mul_antitone_bm {g : ℕ → ℂ} {f : ℕ → ℝ} {B_r B_i : ℝ} {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i)
    (hSr : ∀ k, |∑ n ∈ Finset.Icc 1 k, (g n).re| ≤ B_r) (hSi : ∀ k, |∑ n ∈ Finset.Icc 1 k, (g n).im| ≤ B_i) (hf_nn : ∀ k ∈ Finset.Icc a N, 0 ≤ f k) (hf_anti : ∀ k, a ≤ k → k < N → f (k + 1) ≤ f k) : ‖∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)‖ ≤ 2 * (B_r + B_i) * f a := by
  have hre : (∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).re = ∑ k ∈ Finset.Icc a N, (g k).re * f k := (by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
  have him : (∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).im = ∑ k ∈ Finset.Icc a N, (g k).im * f k := (by rw [Complex.im_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
  calc ‖∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)‖ ≤ |(∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).re| + |(∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * B_r * f a + 2 * B_i * f a := by rw [hre, him]; exact add_le_add (abs_sum_real_bounded_mul_antitone_le ha haN hBr hSr hf_nn hf_anti) (abs_sum_real_bounded_mul_antitone_le ha haN hBi hSi hf_nn hf_anti)
    _ = 2 * (B_r + B_i) * f a := by ring

private theorem vonMangoldt_nonprime_sum_le_bm (N : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * w d ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) := by
  set S := (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime ∧ IsPrimePow d); set P := (Finset.Icc 2 N).filter Nat.Prime; set T := P.sigma (fun p ↦ Finset.Icc 2 (Nat.log p N))
  rw [(Finset.sum_subset (s₁ := S) (fun d hd ↦ by rcases Finset.mem_filter.mp hd with ⟨hI, hnp, _⟩; exact Finset.mem_filter.mpr ⟨hI, hnp⟩) fun d hd hnot ↦ by rcases Finset.mem_filter.mp hd with ⟨hI, hnp⟩; rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)), zero_mul]).symm,
    show ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) = ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) from by rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _]
  set emb : ℕ → Σ _ : ℕ, ℕ := fun d ↦ ⟨d.minFac, Nat.log d.minFac d⟩
  have hspec : ∀ d ∈ S, d.minFac ^ Nat.log d.minFac d = d ∧ emb d ∈ T ∧ Λ d * w d = Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hnp, hpp⟩; rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have hmf : d.minFac = p := (by rw [← hpk, Nat.pow_minFac hk.ne', hp.minFac_eq]); have hlogk : Nat.log p d = k := (by rw [← hpk, Nat.log_pow hp.one_lt])
    have hpow : d.minFac ^ Nat.log d.minFac d = d := (by rw [hmf, hlogk, hpk]); have hdN : d ≤ N := (Finset.mem_Icc.mp hI).2
    have hk2 : 2 ≤ k := (by by_contra hlt; have hk1 : k = 1 := (by omega); rw [hk1, pow_one] at hpk; exact hnp (hpk ▸ hp))
    refine ⟨hpow, Finset.mem_sigma.mpr (by dsimp only [emb]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmf ▸ hp.two_le, hmf ▸ le_trans (by rw [← hpk]; exact Nat.le_self_pow hk.ne' p) hdN⟩, hmf ▸ hp⟩, Finset.mem_Icc.mpr ⟨by rw [hmf, hlogk]; exact hk2, by rw [hmf]; exact Nat.log_mono_right hdN⟩⟩), by dsimp only [emb]; rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp, hpow]⟩
  have hinj : Set.InjOn emb S := fun d₁ h₁ d₂ h₂ heq ↦ by have hf1 := congrArg Sigma.fst heq; have hf2 := congrArg Sigma.snd heq; dsimp only [emb] at hf1 hf2; calc d₁ = d₁.minFac ^ Nat.log d₁.minFac d₁ := (hspec d₁ h₁).1.symm
    _ = d₂.minFac ^ Nat.log d₂.minFac d₂ := by rw [hf2, hf1]
    _ = d₂ := (hspec d₂ h₂).1
  calc ∑ d ∈ S, Λ d * w d = ∑ d ∈ S, Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) := Finset.sum_congr rfl fun d hd ↦ (hspec d hd).2.2
    _ = ∑ x ∈ S.image emb, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) := (Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ ↦ Real.log (x.1 : ℝ) * w (x.1 ^ x.2)) hinj).symm
    _ ≤ ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hspec d hd).2.1) fun x hx _ ↦ mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2.one_le)) (hw _)

private theorem sum_vonMangoldt_le_bm {N : ℕ} (hN : 1 ≤ N) : ∑ d ∈ Finset.Icc 1 N, Λ d ≤ (Real.log 4 + 1) * (N : ℝ) := by
  have hI12 : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := (by ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun d ↦ Λ d), hI12, Finset.sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hprim : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
    have hprod : Real.log ((primorial N : ℕ) : ℝ) = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) := by rw [show (Finset.Icc 2 N).filter Nat.Prime = (Finset.range (N + 1)).filter Nat.Prime from by ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; exact ⟨fun ⟨⟨_, hN'⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨hN', hp⟩ ↦ ⟨⟨hp.two_le, by omega⟩, hp⟩⟩]; unfold primorial; push_cast; exact Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [← hprod]; calc _ ≤ Real.log (((4 ^ N : ℕ) : ℝ)) := Real.log_le_log (by exact_mod_cast primorial_pos N) (by exact_mod_cast primorial_le_four_pow N)
      _ = (N : ℝ) * Real.log 4 := by push_cast; exact Real.log_pow 4 N
  have hnonpr : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d ≤ (N : ℝ) := by
    by_cases hN2 : 2 ≤ N
    · have h1 := vonMangoldt_nonprime_sum_le_bm N (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one); simp only [mul_one] at h1; set Q := (Finset.Icc 2 N).filter (fun p ↦ p.Prime ∧ 2 ≤ Nat.log p N)
      have heqQ : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) = ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) := (Finset.sum_subset (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩) fun p hp hnot ↦ by rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩; rw [Finset.Icc_eq_empty (fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hI, hpr, h2⟩)), Finset.sum_empty, mul_zero]).symm
      have h2 : ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * Real.log (N : ℝ) :=
        calc _ ≤ ∑ _p ∈ Q, Real.log (N : ℝ) := Finset.sum_le_sum fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨_, hpr, _⟩; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; have hle_log : ((Nat.log p N + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log p N : ℝ) := (by exact_mod_cast (show Nat.log p N + 1 - 2 ≤ Nat.log p N by omega)); have hpow : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := (by rw [← Real.log_pow]; exact Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _) (by exact_mod_cast Nat.pow_log_le_self p (by omega))); nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)]
          _ ≤ ∑ _p ∈ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊, Real.log (N : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨_, hpr, hlog2⟩; exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.le_log_iff_pow_le hpr.one_lt (by omega)).mp hlog2))⟩) fun _ _ _ ↦ Real.log_nonneg (by exact_mod_cast hN)
          _ = _ := by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hlog_sq : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by have hN_pos : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega)); have h1' := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (N : ℝ) / 2 by positivity); rw [Real.log_div (Real.sqrt_pos.mpr hN_pos).ne' (by norm_num)] at h1'; have hlog : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := (by rw [Real.log_sqrt hN_pos.le]; ring); linarith [Real.log_two_lt_d9]
      have hfl := Nat.floor_le (Real.sqrt_nonneg (N : ℝ)); have hsq := Real.mul_self_sqrt (Nat.cast_nonneg N); nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
    · have hN1 : N = 1 := (by omega); subst hN1; simp only [Finset.Icc_self, Finset.filter_singleton, Nat.not_prime_one, not_false_eq_true, ↓reduceIte, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, Nat.cast_one, zero_le_one]
  linarith

/-- Generic integral-free complex Dirichlet-character Mertens bound (`0 MeasureTheory`, `0 PNT`). -/
theorem norm_M_dirichlet_le {χ : ℕ → ℂ} {B_r B_i c₀ : ℝ} (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i) (hc₀ : 0 < c₀)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ n, ‖χ n‖ ≤ 1)
    (hS_re : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).re| ≤ B_r) (hS_im : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).im| ≤ B_i)
    (hT_re : ∀ N, 1 ≤ N → c₀ ≤ (∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ)).re) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖ ≤ (2 + 2 * (B_r + B_i) * (Real.log 4 + 2)) / c₀ + 7 / 4 := by
  set T : ℕ → ℂ := fun M ↦ ∑ m ∈ Finset.Icc 1 M, χ m / (m : ℂ); set Λsum : ℂ := ∑ d ∈ Finset.Icc 1 N, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)
  have hI12 : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := (by ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩)
  have hdouble : ∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ) = ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * T (N / d) := by
    rw [show ∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ) = ∑ x ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors), χ x.1 * (((Λ x.2 / (x.1 : ℝ)) : ℝ) : ℂ) from by rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ ↦ by rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum],
      show ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * T (N / d) = ∑ y ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)), χ (y.1 * y.2) * (((Λ y.1 / ((y.1 * y.2 : ℕ) : ℝ)) : ℝ) : ℂ) from by rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp only [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hχ_mul, Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]; ring]
    exact Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 / x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.1⟩)
      (fun x hx ↦ by rcases Finset.mem_sigma.mp hx with ⟨hxI, hxd⟩; rcases Finset.mem_Icc.mp hxI with ⟨h1, hN'⟩; rcases Nat.mem_divisors.mp hxd with ⟨hdvd, _⟩; have hd_pos := Nat.pos_of_dvd_of_pos hdvd (by omega); have hd_le := Nat.le_of_dvd (by omega) hdvd; exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans hd_le hN'⟩, Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hN'⟩⟩)
      (fun y hy ↦ by rcases Finset.mem_sigma.mp hy with ⟨hyI, hym⟩; rcases Finset.mem_Icc.mp hyI with ⟨hd1, _⟩; rcases Finset.mem_Icc.mp hym with ⟨hm1, hmN⟩; have hpos : 0 < y.1 * y.2 := Nat.mul_pos (by omega) (by omega); exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_trans (Nat.mul_le_mul_left y.1 hmN) (Nat.mul_div_le N y.1)⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hpos.ne'⟩⟩)
      (fun x hx ↦ Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1) (heq_of_eq rfl)) (fun y hy ↦ Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).1).1))) (fun x hx ↦ by dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1])
  have hS12 : ‖∑ n ∈ Finset.Icc 1 2, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]; simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 ≤ Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num); rw [abs_of_nonneg hpos]; push_cast; have hmul := mul_le_mul_of_nonneg_right (hχ_norm 2) hpos; push_cast at hmul; linarith [Real.log_two_lt_d9]
  have hS_norm : ‖∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤ 2 + 2 * (B_r + B_i) := by
    by_cases hN3 : 3 ≤ N
    · rw [sum_Icc_split_bm (fun n ↦ χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)) (b := 2) (by decide) (by omega)]
      have h3N : ‖∑ n ∈ Finset.Icc 3 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤ 2 * (B_r + B_i) := by
        have hab := norm_sum_complex_bounded_mul_antitone_bm (g := χ) (f := fun k ↦ Real.log (k : ℝ) / (k : ℝ)) (by decide) hN3 hBr hBi hS_re hS_im (fun k hk ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega))) (Nat.cast_nonneg k)) fun k hk _ ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (show 0 < k by omega)); have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos k)
          rw [div_le_div_iff₀ hk1_pos hk_pos]; have hstep := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos); rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep; have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := (by push_cast; rfl); have h1 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := (by field_simp; ring)
          have hlog3 : 1 ≤ Real.log (k : ℝ) := (by linarith [Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk), Real.log_three_gt_d9]); have hmul := mul_le_mul_of_nonneg_left hstep hk_pos.le; rw [hcast] at hmul ⊢; nlinarith
        have hlog3_le1 : Real.log ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ 1 := (by push_cast; linarith [Real.log_three_lt_d9]); exact le_trans hab (by nlinarith)
      exact le_trans (norm_add_le _ _) (add_le_add hS12 h3N)
    · rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
      · rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, norm_zero]; linarith
      · linarith
  have herr : ‖∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ ≤ 2 * (B_r + B_i) * (Real.log 4 + 1) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega))
    calc _ ≤ ∑ d ∈ Finset.Icc 1 N, ‖(χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, 2 * (B_r + B_i) * (Λ d / (N : ℝ)) := Finset.sum_le_sum fun d hd ↦ by
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩; have hd_pos : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast (show 0 < d by omega))
          have hTdiff : ‖T (N / d) - T N‖ ≤ 2 * (B_r + B_i) * ((d : ℝ) / (N : ℝ)) := by
            have hle := Nat.div_le_self N d; have hdiv1 : 1 ≤ N / d := Nat.div_pos hdN (by omega)
            by_cases heq : N / d = N
            · rw [heq, sub_self, norm_zero]; positivity
            · have hsp := sum_Icc_split_bm (fun m ↦ χ m / (m : ℂ)) (a := 1) (b := N / d) (c := N) (by omega) hle
              rw [show T (N / d) - T N = -(∑ m ∈ Finset.Icc (N / d + 1) N, χ m * (((1 / (m : ℝ)) : ℝ) : ℂ)) by dsimp only [T]; rw [hsp, show ∑ m ∈ Finset.Icc (N / d + 1) N, χ m / (m : ℂ) = ∑ m ∈ Finset.Icc (N / d + 1) N, χ m * (((1 / (m : ℝ)) : ℝ) : ℂ) from Finset.sum_congr rfl fun m _ ↦ by rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, mul_one_div]]; ring, norm_neg]
              have hab := norm_sum_complex_bounded_mul_antitone_bm (g := χ) (f := fun m ↦ 1 / (m : ℝ)) (a := N / d + 1) (N := N) (by omega) (by omega) hBr hBi hS_re hS_im (fun _ _ ↦ by positivity) (fun m hm _ ↦ one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m))
              have hlt : (N : ℝ) < (d : ℝ) * (((N / d + 1 : ℕ) : ℝ)) := (by exact_mod_cast Nat.lt_mul_div_succ N (by omega))
              exact le_trans hab (mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (N / d)) hN_pos).mpr (by linarith)) (by linarith))
          have hcoef : ‖χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ Λ d / (d : ℝ) := (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_norm d) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le))
          rw [norm_mul]; calc _ ≤ (Λ d / (d : ℝ)) * (2 * (B_r + B_i) * ((d : ℝ) / (N : ℝ))) := mul_le_mul hcoef hTdiff (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)
            _ = 2 * (B_r + B_i) * (Λ d / (N : ℝ)) := by field_simp
      _ = 2 * (B_r + B_i) * ((∑ d ∈ Finset.Icc 1 N, Λ d) / (N : ℝ)) := by rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ 2 * (B_r + B_i) * (Real.log 4 + 1) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_pos).mpr (sum_vonMangoldt_le_bm hN)) (by linarith)
  have hΛ_norm : ‖Λsum‖ ≤ (2 + 2 * (B_r + B_i) * (Real.log 4 + 2)) / c₀ := by
    have hEq : T N * Λsum = (∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)) - ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N) := (by rw [hdouble]; dsimp only [Λsum]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by ring)
    exact (le_div_iff₀ hc₀).mpr (by
      have hmul_le : c₀ * ‖Λsum‖ ≤ 2 + 2 * (B_r + B_i) * (Real.log 4 + 2) :=
        calc c₀ * ‖Λsum‖ ≤ ‖T N‖ * ‖Λsum‖ := mul_le_mul_of_nonneg_right (le_trans (hT_re N hN) (le_trans (le_abs_self _) (Complex.abs_re_le_norm (T N)))) (norm_nonneg _)
          _ = ‖T N * Λsum‖ := (norm_mul _ _).symm
          _ ≤ ‖∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ + ‖∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ := by rw [hEq]; exact norm_sub_le _ _
          _ ≤ (2 + 2 * (B_r + B_i)) + 2 * (B_r + B_i) * (Real.log 4 + 1) := add_le_add hS_norm herr
          _ = 2 + 2 * (B_r + B_i) * (Real.log 4 + 2) := by ring
      linarith)
  have hM_split : Λsum = (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)) + ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) := (by dsimp only [Λsum]; rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun d ↦ χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)), hI12]; congr 1; exact Finset.sum_congr rfl fun p hp ↦ by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2])
  have hnonpr_norm : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ 7 / 4 := by
    have h1 : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * (1 / (d : ℝ)) := le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd ↦ by have hd_pos : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)); rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le), mul_one_div]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_norm d) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le))
    have h2 := vonMangoldt_nonprime_sum_le_bm N (fun d ↦ 1 / (d : ℝ)) (fun _ ↦ by positivity)
    have h3 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_le_sum fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le)
      have hgeom : ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        by_cases h2k : 2 ≤ Nat.log p N
        · have htele : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) = 1 / (p : ℝ) - 1 / (p : ℝ) ^ Nat.log p N := by rw [Finset.mul_sum, show ∑ k ∈ Finset.Icc 2 (Nat.log p N), ((p : ℝ) - 1) * ((1 : ℝ) / ((p ^ k : ℕ) : ℝ)) = ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) from Finset.sum_congr rfl fun k hk ↦ by have hp_ne : (p : ℝ) ≠ 0 := (by linarith); have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := (by rw [← pow_succ, Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)]); rw [Nat.cast_pow, hpk]; field_simp [hp_ne], sum_Icc_sub_succ_bm 2 (Nat.log p N) (fun j ↦ 1 / (p : ℝ) ^ j) h2k, show 2 - 1 = 1 from rfl, pow_one]
          refine le_of_mul_le_mul_left ?_ (show 0 < (p : ℝ) - 1 by linarith); rw [htele, show ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = 1 / (p : ℝ) by field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ Nat.log p N by positivity]
        · rw [Finset.Icc_eq_empty h2k, Finset.sum_empty]; exact div_nonneg zero_le_one (by nlinarith)
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg (by linarith))
    linarith [sum_prime_log_div_mul_pred_lt N]
  rw [show ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ) = Λsum - ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) by rw [hM_split, add_sub_cancel_right]]
  linarith [norm_sub_le Λsum (∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ))]

private theorem abs_re_M_periodic_le_bm {q N : ℕ} {χ : ℕ → ℂ} {B_r B_i c₀ Bout : ℝ} (hq : 0 < q) (hN : 1 ≤ N)
    (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i) (hc₀ : 0 < c₀) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ n, ‖χ n‖ ≤ 1)
    (hre_per : ∀ n, (χ (n + q)).re = (χ n).re) (him_per : ∀ n, (χ (n + q)).im = (χ n).im)
    (hre0 : ∑ n ∈ Finset.Icc 1 q, (χ n).re = 0) (him0 : ∑ n ∈ Finset.Icc 1 q, (χ n).im = 0)
    (hre_bd : ∀ k < q, |∑ n ∈ Finset.Icc 1 k, (χ n).re| ≤ B_r) (him_bd : ∀ k < q, |∑ n ∈ Finset.Icc 1 k, (χ n).im| ≤ B_i)
    (hT_small : ∀ M ∈ Finset.Icc 1 q, c₀ ≤ ∑ m ∈ Finset.Icc 1 M, (χ m).re / (m : ℝ))
    (hT_big : c₀ + B_r / ((q + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 q, (χ m).re / (m : ℝ))
    (hBout : (2 + 2 * (B_r + B_i) * (14 / 10 + 2)) / c₀ + 7 / 4 ≤ Bout) :
    |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (χ p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ Bout := by
  have hper_zero : ∀ {g : ℕ → ℝ}, (∀ n, g (n + q) = g n) → ∑ n ∈ Finset.Icc 1 q, g n = 0 → ∀ k, ∑ n ∈ Finset.Icc 1 k, g n = ∑ n ∈ Finset.Icc 1 (k % q), g n := fun {g} hp hz k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < q
      · rw [Nat.mod_eq_of_lt hlt]
      · have hqk : q ≤ k := not_lt.mp hlt; rw [sum_Icc_split_bm g (a := 1) (b := q) (c := k) (by omega) hqk, hz, zero_add]
        have hshift : ∑ x ∈ Finset.Icc (q + 1) k, g x = ∑ n ∈ Finset.Icc 1 (k - q), g n := Finset.sum_nbij' (fun x ↦ x - q) (fun n ↦ n + q) (fun x hx ↦ by rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun n hn ↦ by rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun x hx ↦ by have := (Finset.mem_Icc.mp hx).1; omega) (fun _ _ ↦ by omega) (fun x hx ↦ by have h1 := (Finset.mem_Icc.mp hx).1; conv_lhs => rw [show x = (x - q) + q by omega]; exact hp _)
        rw [hshift, ih (k - q) (by omega), show (k - q) % q = k % q from by have := Nat.add_mod_right (k - q) q; rw [Nat.sub_add_cancel hqk] at this; exact this.symm]
  have hS_re : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).re| ≤ B_r := fun k ↦ by rw [hper_zero hre_per hre0 k]; exact hre_bd (k % q) (Nat.mod_lt k hq)
  have hS_im : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).im| ≤ B_i := fun k ↦ by rw [hper_zero him_per him0 k]; exact him_bd (k % q) (Nat.mod_lt k hq)
  have hT_re : ∀ M, 1 ≤ M → c₀ ≤ (∑ m ∈ Finset.Icc 1 M, χ m / (m : ℂ)).re := fun M hM ↦ by
    rw [show (∑ m ∈ Finset.Icc 1 M, χ m / (m : ℂ)).re = ∑ m ∈ Finset.Icc 1 M, (χ m).re / (m : ℝ) from by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]]
    by_cases hMq : M ≤ q
    · exact hT_small M (Finset.mem_Icc.mpr ⟨hM, hMq⟩)
    · rw [sum_Icc_split_bm (fun m ↦ (χ m).re / (m : ℝ)) (a := 1) (b := q) (c := M) (by omega) (by omega)]
      have htail : |∑ m ∈ Finset.Icc (q + 1) M, (χ m).re * (1 / (m : ℝ))| ≤ B_r * (1 / ((q + 1 : ℕ) : ℝ)) := abs_sum_real_diff_mul_antitone_bm (by omega) (by omega) (fun k ↦ by rw [Nat.add_sub_cancel, hre0, sub_zero]; exact hS_re k) (fun _ _ ↦ by positivity) (fun m hm _ ↦ one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m))
      simp only [mul_one_div] at htail; linarith [(abs_le.mp htail).1]
  have hdir := norm_M_dirichlet_le hBr hBi hc₀ hχ_mul hχ_norm hS_re hS_im hT_re hN
  have hre_norm : |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (χ p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖ := by rw [← show (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)).re = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (χ p).re * (Real.log (p : ℝ) / (p : ℝ)) from by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun p _ ↦ by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]]; exact Complex.abs_re_le_norm _
  have hlog4 : Real.log 4 < 14 / 10 := (by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9])
  linarith [div_le_div_of_nonneg_right (show 2 + 2 * (B_r + B_i) * (Real.log 4 + 2) ≤ 2 + 2 * (B_r + B_i) * (14 / 10 + 2) by nlinarith) hc₀.le]

/-! ### Block 3 — Explicit Integral-Free Mertens for `1 (mod 7)`, `1 (mod 11)`, and `5 (mod 8)` -/
private lemma scale_harmonic_sum_bm {L q M : ℕ} (hdiv : ∀ m ∈ Finset.Icc 1 q, m ∣ L) (hM : M ≤ q) (f : ℕ → ℝ) :
    (L : ℝ) * ∑ m ∈ Finset.Icc 1 M, f m / (m : ℝ) = ∑ m ∈ Finset.Icc 1 M, f m * ((L / m : ℕ) : ℝ) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega))
  have hmul : ((L / m : ℕ) : ℝ) * (m : ℝ) = (L : ℝ) := (by exact_mod_cast Nat.div_mul_cancel (hdiv m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, le_trans (Finset.mem_Icc.mp hm).2 hM⟩)))
  field_simp [hm_ne]; linear_combination -(f m * hmul)
private lemma pow_dlog_mul_norm_bm {q d : ℕ} {ζ : ℂ} {dlog : ℕ → ℕ} (hq : 0 < q) (hζ : ζ ^ d = 1) (hnorm : ‖ζ‖ = 1)
    (hdlog : ∀ a b : Fin q, a.val ≠ 0 → b.val ≠ 0 → (a.val * b.val) % q ≠ 0 ∧ dlog ((a.val * b.val) % q) % d = (dlog a.val + dlog b.val) % d) (j : ℕ) :
    let χ : ℕ → ℂ := fun n ↦ if n % q = 0 then 0 else ζ ^ (j * dlog (n % q))
    (∀ a b, χ (a * b) = χ a * χ b) ∧ (∀ n, ‖χ n‖ ≤ 1) := by
  have hmod : ∀ k : ℕ, ζ ^ k = ζ ^ (k % d) := fun k ↦ by conv_lhs => rw [← Nat.div_add_mod k d]; rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  refine ⟨fun a b ↦ ?_, fun n ↦ ?_⟩
  · dsimp only; by_cases ha : a % q = 0
    · have hab : (a * b) % q = 0 := (by rw [Nat.mul_mod, ha, zero_mul, Nat.zero_mod]); simp only [ha, hab, ↓reduceIte, zero_mul]
    · by_cases hb : b % q = 0
      · have hab : (a * b) % q = 0 := (by rw [Nat.mul_mod, hb, mul_zero, Nat.zero_mod]); simp only [hb, hab, ↓reduceIte, mul_zero]
      · have h := hdlog ⟨a % q, Nat.mod_lt a hq⟩ ⟨b % q, Nat.mod_lt b hq⟩ ha hb; dsimp only at h
        rw [Nat.mul_mod a b q, ite_eq_right h.1, ite_eq_right ha, ite_eq_right hb, ← pow_add, ← mul_add, hmod (j * dlog _), hmod (j * (_ + _))]; congr 1; rw [Nat.mul_mod, h.2, ← Nat.mul_mod]
  · dsimp only; split_ifs
    · simp only [norm_zero, zero_le_one]
    · rw [norm_pow, hnorm, one_pow]
private theorem mertens_prog_upper_bm {R : ℕ → Prop} [DecidablePred R] {w : ℕ → ℝ} {q₀ a N : ℕ} {D B C : ℝ}
    (hq₀ : q₀.Prime) (ha : q₀ + 1 ≤ a) (haN : a ≤ N) (hD : 0 < D) (hwq : w q₀ = 1) (hR_q0 : ¬ R q₀)
    (hw_ne : ∀ p, p.Prime → p ≠ q₀ → w p = if R p then D else 0)
    (hE : ∀ k, 1 ≤ k → |∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ))| ≤ B) (hC : (19 / 4 + 2 * B) / D ≤ C) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ R p), (1 : ℝ) / (p : ℝ) ≤ (1 / D) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + C / Real.log (a : ℝ) := by
  set M_R : ℕ → ℝ := fun k ↦ ∑ p ∈ (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ R p), Real.log (p : ℝ) / (p : ℝ); have hq₀2 : 2 ≤ q₀ := hq₀.two_le
  have hid : ∀ k, q₀ ≤ k → D * M_R k = M₁ k + (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ))) - Real.log (q₀ : ℝ) / (q₀ : ℝ) := fun k hk ↦ by
    set P := (Finset.Icc 2 k).filter Nat.Prime; have hqmem : q₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₀2, hk⟩, hq₀⟩
    have hcomb : M₁ k + ∑ p ∈ P, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ)) = ∑ p ∈ P, w p * (Real.log (p : ℝ) / (p : ℝ)) := (by dsimp only [P, M₁]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring)
    rw [hcomb, ← Finset.add_sum_erase _ _ hqmem, hwq, one_mul]
    have herase : ∑ p ∈ P.erase q₀, w p * (Real.log (p : ℝ) / (p : ℝ)) = D * M_R k := by
      dsimp only [M_R]; rw [Finset.mul_sum, show (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ R p) = (P.erase q₀).filter R from by ext p; simp only [P, Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨hI, hpr, hR⟩ ↦ ⟨⟨fun heq ↦ hR_q0 (heq ▸ hR), hI, hpr⟩, hR⟩, fun ⟨⟨_, hI, hpr⟩, hR⟩ ↦ ⟨hI, hpr, hR⟩⟩, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rcases Finset.mem_erase.mp hp with ⟨hpq, hpP⟩; rw [hw_ne p (Finset.mem_filter.mp hpP).2 hpq]; split_ifs <;> ring
    linarith
  have hsum_eq : ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ R p), (1 : ℝ) / (p : ℝ) = ∑ k ∈ Finset.Icc a N, (M_R k - M_R (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1; have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
    dsimp only [M_R]; rw [show Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), add_sub_cancel_right]; field_simp
    · rw [sub_self, zero_div]
  rw [hsum_eq]
  have hab := abel_mertens_sum_inv_upper (A := M_R) (α := 1 / D) (c₁ := (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) (c₂ := (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) (by omega) haN (by positivity)
    (by have hm := (mertens_first_bounds (show 2 ≤ a - 1 by omega)).1; have he := (abs_le.mp (hE (a - 1) (by omega))).1; have hi := hid (a - 1) (by omega); refine le_of_mul_le_mul_left ?_ hD; rw [show D * (1 / D * Real.log ((a - 1 : ℕ) : ℝ) - (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) = Real.log ((a - 1 : ℕ) : ℝ) - (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) by field_simp [hD.ne']]; linarith)
    (fun k hk ↦ by have hk' : q₀ ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1; have hm := (mertens_first_bounds (show 2 ≤ k by omega)).2; have he := (abs_le.mp (hE k (by omega))).2; have hi := hid k hk'; refine le_of_mul_le_mul_left ?_ hD; rw [show D * (1 / D * Real.log (k : ℝ) + (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) = Real.log (k : ℝ) + (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) by field_simp [hD.ne']]; linarith)
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < a by omega) : (1 : ℝ) < (a : ℝ)); have ham1 : (1 / D) / ((a - 1 : ℕ) : ℝ) ≤ 1 / D := div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ a - 1 by omega))
  have hnum : (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D + (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D + (1 / D) / ((a - 1 : ℕ) : ℝ) ≤ C := (by have : (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D + (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D + 1 / D = (19 / 4 + 2 * B) / D := (by ring); linarith)
  linarith [div_le_div_of_nonneg_right hnum hlog_pos.le]

/-- Primitive `6`-th root of unity `ζ₆ = 1/2 + i √3 / 2` (algebraic, zero trigonometry). -/
@[expose] noncomputable def ζ₆ : ℂ := ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩
/-- Discrete logarithm modulo `7` in base `3`. -/
@[expose] def dlog7 (r : ℕ) : ℕ := match r with | 1 => 0 | 3 => 1 | 2 => 2 | 6 => 3 | 4 => 4 | 5 => 5 | _ => 0
/-- Dirichlet character `χ₇^j` modulo `7`. -/
@[expose] noncomputable def chi7 (j n : ℕ) : ℂ := if n % 7 = 0 then 0 else ζ₆ ^ (j * dlog7 (n % 7))
private def re7Z (j r : ℕ) : ℤ := if r % 7 = 0 then 0 else match (j * dlog7 (r % 7)) % 6 with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1
private def im7Z (j r : ℕ) : ℤ := if r % 7 = 0 then 0 else match (j * dlog7 (r % 7)) % 6 with | 1 => 1 | 2 => 1 | 4 => -1 | 5 => -1 | _ => 0
private lemma chi7_props_bm (j : ℕ) : (∀ a b, chi7 j (a * b) = chi7 j a * chi7 j b) ∧ (∀ n, ‖chi7 j n‖ ≤ 1) ∧
    (∀ n, (chi7 j n).re = (re7Z j (n % 7) : ℝ) / 2 ∧ (chi7 j n).im = (im7Z j (n % 7) : ℝ) * (Real.sqrt 3 / 2)) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm6 : ‖ζ₆‖ = 1 := (by rw [Complex.norm_eq_sqrt_sq_add_sq]; dsimp only [ζ₆]; rw [show ((1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 by linear_combination (1 / 4 : ℝ) * hs3, Real.sqrt_one])
  have hz2 : ζ₆ ^ 2 = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := (by rw [sq]; exact Complex.ext (by simp only [ζ₆, Complex.mul_re]; linear_combination -(1 / 4 : ℝ) * hs3) (by simp only [ζ₆, Complex.mul_im]; ring))
  have hz3 : ζ₆ ^ 3 = -1 := (by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hz2]; exact Complex.ext (by simp only [ζ₆, Complex.mul_re, Complex.neg_re, Complex.one_re]; linear_combination -(1 / 4 : ℝ) * hs3) (by simp only [ζ₆, Complex.mul_im, Complex.neg_im, Complex.one_im]; ring))
  have hz4 : ζ₆ ^ 4 = ⟨-(1 : ℝ) / 2, -(Real.sqrt 3 / 2)⟩ := (by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hz3, neg_one_mul]; exact Complex.ext (by simp only [ζ₆, Complex.neg_re]; ring) (by simp only [ζ₆, Complex.neg_im]))
  have hz5 : ζ₆ ^ 5 = ⟨(1 : ℝ) / 2, -(Real.sqrt 3 / 2)⟩ := (by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hz3, hz2, neg_one_mul]; exact Complex.ext (by simp only [Complex.neg_re]; ring) (by simp only [Complex.neg_im]))
  have hz6 : ζ₆ ^ 6 = 1 := (by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz3, neg_one_sq])
  have hmod6 : ∀ k : ℕ, ζ₆ ^ k = ζ₆ ^ (k % 6) := fun k ↦ by conv_lhs => rw [← Nat.div_add_mod k 6]; rw [pow_add, pow_mul, hz6, one_pow, one_mul]
  obtain ⟨hmul, hnorm⟩ := pow_dlog_mul_norm_bm (q := 7) (d := 6) (by decide) hz6 hnorm6 (by decide : ∀ a b : Fin 7, a.val ≠ 0 → b.val ≠ 0 → (a.val * b.val) % 7 ≠ 0 ∧ dlog7 ((a.val * b.val) % 7) % 6 = (dlog7 a.val + dlog7 b.val) % 6) j
  refine ⟨hmul, hnorm, fun n ↦ ?_⟩; unfold chi7 re7Z im7Z; rw [Nat.mod_mod]; split_ifs
  · simp only [Complex.zero_re, Complex.zero_im, Int.cast_zero, zero_div, zero_mul, and_self]
  · rw [hmod6]; have hlt : (j * dlog7 (n % 7)) % 6 < 6 := Nat.mod_lt _ (by decide)
    rcases (show (j * dlog7 (n % 7)) % 6 = 0 ∨ (j * dlog7 (n % 7)) % 6 = 1 ∨ (j * dlog7 (n % 7)) % 6 = 2 ∨ (j * dlog7 (n % 7)) % 6 = 3 ∨ (j * dlog7 (n % 7)) % 6 = 4 ∨ (j * dlog7 (n % 7)) % 6 = 5 by omega) with h | h | h | h | h | h <;> rw [h]
    · exact ⟨by simp only [pow_zero, Complex.one_re]; norm_num, by simp only [pow_zero, Complex.one_im, Int.cast_zero, zero_mul]⟩
    · exact ⟨by simp only [pow_one, ζ₆]; norm_num, by simp only [pow_one, ζ₆, Int.cast_one, one_mul]⟩
    · exact ⟨by rw [hz2]; norm_num, by rw [hz2]; simp only [Int.cast_one, one_mul]⟩
    · exact ⟨by rw [hz3]; simp only [Complex.neg_re, Complex.one_re]; norm_num, by rw [hz3]; simp only [Complex.neg_im, Complex.one_im, neg_zero, Int.cast_zero, zero_mul]⟩
    · exact ⟨by rw [hz4]; norm_num, by rw [hz4]; simp only [Int.cast_neg, Int.cast_one, neg_one_mul]⟩
    · exact ⟨by rw [hz5]; norm_num, by rw [hz5]; simp only [Int.cast_neg, Int.cast_one, neg_one_mul]⟩
private lemma abs_re_M_chi7_le_bm {j N : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) (hN : 1 ≤ N) : |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (chi7 j p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ 148 := by
  have hcert : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (∑ n ∈ Finset.Icc 1 7, re7Z j n = 0) ∧ (∀ k ∈ Finset.range 7, |∑ n ∈ Finset.Icc 1 k, re7Z j n| ≤ 4) ∧
      (∑ n ∈ Finset.Icc 1 7, im7Z j n = 0) ∧ (∀ k ∈ Finset.range 7, |∑ n ∈ Finset.Icc 1 k, im7Z j n| ≤ 2) ∧
      (∀ M ∈ Finset.Icc 1 7, (168 : ℤ) ≤ ∑ m ∈ Finset.Icc 1 M, re7Z j m * ((420 / m : ℕ) : ℤ)) ∧ ((378 : ℤ) ≤ ∑ m ∈ Finset.Icc 1 7, re7Z j m * ((420 / m : ℕ) : ℤ)) := by decide
  obtain ⟨hmul, hnorm, hreim⟩ := chi7_props_bm j; obtain ⟨hre0, hreB, him0, himB, hTsmall, hTbig⟩ := hcert j (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hj)
  have hre_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi7 j n).re = ((∑ n ∈ Finset.Icc 1 k, re7Z j n : ℤ) : ℝ) / 2 := fun k ↦ by rw [Int.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).1]; unfold re7Z; rw [Nat.mod_mod]
  have him_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi7 j n).im = ((∑ n ∈ Finset.Icc 1 k, im7Z j n : ℤ) : ℝ) * (Real.sqrt 3 / 2) := fun k ↦ by rw [Int.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).2]; unfold im7Z; rw [Nat.mod_mod]
  have hT_scale : ∀ M ≤ 7, 840 * ∑ m ∈ Finset.Icc 1 M, (chi7 j m).re / (m : ℝ) = ((∑ m ∈ Finset.Icc 1 M, re7Z j m * ((420 / m : ℕ) : ℤ) : ℤ) : ℝ) := fun M hM ↦ by
    have hs := scale_harmonic_sum_bm (L := 420) (q := 7) (by decide) hM (fun m ↦ (chi7 j m).re); push_cast at hs
    rw [show (840 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (chi7 j m).re / (m : ℝ) = 2 * ((420 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (chi7 j m).re / (m : ℝ)) by ring, hs, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by have hre_m : (chi7 j m).re = (re7Z j m : ℝ) / 2 := (by rw [(hreim m).1]; unfold re7Z; rw [Nat.mod_mod]); rw [hre_m, Int.cast_mul, Int.cast_natCast]; ring
  refine abs_re_M_periodic_le_bm (q := 7) (B_r := 2) (B_i := 2) (c₀ := 1 / 5) (by decide) hN (by norm_num) (by norm_num) (by norm_num) hmul hnorm
    (fun n ↦ by rw [(hreim _).1, (hreim _).1, Nat.add_mod_right]) (fun n ↦ by rw [(hreim _).2, (hreim _).2, Nat.add_mod_right])
    (by rw [hre_sum, hre0, Int.cast_zero, zero_div]) (by rw [him_sum, him0, Int.cast_zero, zero_mul])
    (fun k hk ↦ by rw [hre_sum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; have hZ : |((∑ n ∈ Finset.Icc 1 k, re7Z j n : ℤ) : ℝ)| ≤ 4 := (by rw [← Int.cast_abs]; exact_mod_cast hreB k (Finset.mem_range.mpr hk)); linarith)
    (fun k hk ↦ by rw [him_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]; have hZ : |((∑ n ∈ Finset.Icc 1 k, im7Z j n : ℤ) : ℝ)| ≤ 2 := (by rw [← Int.cast_abs]; exact_mod_cast himB k (Finset.mem_range.mpr hk)); have hs3 : Real.sqrt 3 / 2 ≤ 1 := (by have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith); nlinarith [abs_nonneg ((∑ n ∈ Finset.Icc 1 k, im7Z j n : ℤ) : ℝ)])
    (fun M hM ↦ by have hsc := hT_scale M (Finset.mem_Icc.mp hM).2; have hle : (168 : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 M, re7Z j m * ((420 / m : ℕ) : ℤ) : ℤ) : ℝ) := (by exact_mod_cast hTsmall M hM); linarith)
    (by have hsc := hT_scale 7 le_rfl; have hle : (378 : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 7, re7Z j m * ((420 / m : ℕ) : ℤ) : ℤ) : ℝ) := (by exact_mod_cast hTbig); push_cast; linarith) (by norm_num)

/-- Explicit integral-free Mertens' second theorem for `p ≡ 1 (mod 7)` (`8 ≤ a ≤ N`, coeff `1/6`). -/
theorem mertens_mod7_one_upper {a N : ℕ} (ha : 8 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 7 = 1), (1 : ℝ) / (p : ℝ) ≤ (1 / 6) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + 250 / Real.log (a : ℝ) := by
  have horth : ∀ r ∈ Finset.Icc 1 6, (2 : ℤ) + 2 * re7Z 1 r + 2 * re7Z 2 r + re7Z 3 r = if r = 1 then 12 else 0 := by decide
  refine mertens_prog_upper_bm (q₀ := 7) (w := fun p ↦ 1 + 2 * (chi7 1 p).re + 2 * (chi7 2 p).re + (chi7 3 p).re) (D := 6) (B := 5 * 148) (C := 250) (by norm_num) ha haN (by norm_num) (by simp only [chi7, Nat.mod_self, ↓reduceIte, Complex.zero_re]; norm_num) (by decide) (fun p hp hp7 ↦ ?_) (fun k hk ↦ ?_) (by norm_num)
  · have hmod0 : p % 7 ≠ 0 := fun h0 ↦ hp7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hrc := congrArg (fun z : ℤ ↦ (z : ℝ)) (horth (p % 7) (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt p (by decide : 0 < 7); omega⟩))
    rw [((chi7_props_bm 1).2.2 p).1, ((chi7_props_bm 2).2.2 p).1, ((chi7_props_bm 3).2.2 p).1]; push_cast at hrc; split_ifs at hrc ⊢ <;> linarith
  · rw [show ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 + 2 * (chi7 1 p).re + 2 * (chi7 2 p).re + (chi7 3 p).re - 1) * (Real.log (p : ℝ) / (p : ℝ)) = 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi7 1 p).re * (Real.log (p : ℝ) / (p : ℝ))) + 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi7 2 p).re * (Real.log (p : ℝ) / (p : ℝ))) + (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi7 3 p).re * (Real.log (p : ℝ) / (p : ℝ))) by simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring]
    have h1 := abs_le.mp (abs_re_M_chi7_le_bm (Or.inl rfl) hk); have h2 := abs_le.mp (abs_re_M_chi7_le_bm (Or.inr (Or.inl rfl)) hk); have h3 := abs_le.mp (abs_re_M_chi7_le_bm (Or.inr (Or.inr rfl)) hk); exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primitive `10`-th root of unity `ζ₁₀ = (1+√5)/4 + i √(1 - ((1+√5)/4)²)` (algebraic, zero trig). -/
@[expose] noncomputable def ζ₁₀ : ℂ := ⟨(1 + Real.sqrt 5) / 4, Real.sqrt (1 - ((1 + Real.sqrt 5) / 4) ^ 2)⟩
/-- Discrete logarithm modulo `11` in base `2`. -/
@[expose] def dlog11 (r : ℕ) : ℕ := match r with | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 5 => 4 | 10 => 5 | 9 => 6 | 7 => 7 | 3 => 8 | 6 => 9 | _ => 0
/-- Dirichlet character `χ₁₁^j` modulo `11`. -/
@[expose] noncomputable def chi11 (j n : ℕ) : ℂ := if n % 11 = 0 then 0 else ζ₁₀ ^ (j * dlog11 (n % 11))
private def re11AZ (j r : ℕ) : ℤ := if r % 11 = 0 then 0 else match (j * dlog11 (r % 11)) % 10 with | 0 => 4 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -1 | 5 => -4 | 6 => -1 | 7 => 1 | 8 => -1 | _ => 1
private def re11BZ (j r : ℕ) : ℤ := if r % 11 = 0 then 0 else match (j * dlog11 (r % 11)) % 10 with | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1 | 6 => -1 | 7 => -1 | 8 => 1 | 9 => 1 | _ => 0
private def im11U (j r : ℕ) : ℤ := if r % 11 = 0 then 0 else match (j * dlog11 (r % 11)) % 10 with | 1 => 1 | 4 => 1 | 6 => -1 | 9 => -1 | _ => 0
private def im11V (j r : ℕ) : ℤ := if r % 11 = 0 then 0 else match (j * dlog11 (r % 11)) % 10 with | 2 => 1 | 3 => 1 | 7 => -1 | 8 => -1 | _ => 0
private def r5LoZ (a b : ℤ) : ℤ := 100 * a + if 0 ≤ b then 223 * b else 224 * b
private def r5HiZ (a b : ℤ) : ℤ := 100 * a + if 0 ≤ b then 224 * b else 223 * b
private lemma sqrt5_and_s12_bounds_bm :
    let c1 : ℝ := (1 + Real.sqrt 5) / 4; let s1 : ℝ := Real.sqrt (1 - c1 ^ 2); let s2 : ℝ := 2 * c1 * s1
    (223 : ℝ) / 100 < Real.sqrt 5 ∧ Real.sqrt 5 < 224 / 100 ∧ 0 ≤ 1 - c1 ^ 2 ∧ 0 ≤ s1 ∧ s1 ≤ 6 / 10 ∧ 0 ≤ s2 ∧ s2 ≤ 98 / 100 := by
  dsimp only; have hr5_lo : (223 : ℝ) / 100 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num : ((223 : ℝ) / 100) ^ 2 < 5)
  have hr5_hi : Real.sqrt 5 < 224 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); have hr5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1c : 1 - ((1 + Real.sqrt 5) / 4) ^ 2 = (5 - Real.sqrt 5) / 8 := (by linear_combination -(1 / 16 : ℝ) * hr5_sq)
  have hs1_nn : 0 ≤ Real.sqrt (1 - ((1 + Real.sqrt 5) / 4) ^ 2) := Real.sqrt_nonneg _
  have hs1_le : Real.sqrt (1 - ((1 + Real.sqrt 5) / 4) ^ 2) ≤ 6 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [h1c]; linarith⟩
  have hc1_nn : 0 ≤ (1 + Real.sqrt 5) / 4 := (by linarith); exact ⟨hr5_lo, hr5_hi, by rw [h1c]; linarith, hs1_nn, hs1_le, by positivity, by nlinarith⟩
private lemma chi11_props_bm (j : ℕ) :
    let s1 : ℝ := Real.sqrt (1 - ((1 + Real.sqrt 5) / 4) ^ 2); let s2 : ℝ := 2 * ((1 + Real.sqrt 5) / 4) * s1
    (∀ a b, chi11 j (a * b) = chi11 j a * chi11 j b) ∧ (∀ n, ‖chi11 j n‖ ≤ 1) ∧
    (∀ n, (chi11 j n).re = ((re11AZ j (n % 11) : ℝ) + (re11BZ j (n % 11) : ℝ) * Real.sqrt 5) / 4 ∧ (chi11 j n).im = (im11U j (n % 11) : ℝ) * s1 + (im11V j (n % 11) : ℝ) * s2) := by
  dsimp only; set c1 : ℝ := (1 + Real.sqrt 5) / 4; set c2 : ℝ := (Real.sqrt 5 - 1) / 4; set s1 : ℝ := Real.sqrt (1 - c1 ^ 2); set s2 : ℝ := 2 * c1 * s1
  have hr5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); have hs1_sq : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt sqrt5_and_s12_bounds_bm.2.2.1
  have hc1_sq : c1 ^ 2 = (3 + Real.sqrt 5) / 8 := (by dsimp only [c1]; linear_combination (1 / 16 : ℝ) * hr5_sq)
  have hs1_r5 : s1 ^ 2 = (5 - Real.sqrt 5) / 8 := (by linear_combination hs1_sq - hc1_sq)
  have hnorm10 : ‖ζ₁₀‖ = 1 := (by rw [Complex.norm_eq_sqrt_sq_add_sq]; change Real.sqrt (c1 ^ 2 + s1 ^ 2) = 1; rw [hs1_sq, add_sub_cancel, Real.sqrt_one])
  have hz2 : ζ₁₀ ^ 2 = ⟨c2, s2⟩ := (by rw [sq]; exact Complex.ext (by simp only [ζ₁₀, Complex.mul_re]; change c1 * c1 - s1 * s1 = c2; rw [← sq, ← sq, hs1_sq]; dsimp only [c2]; linear_combination 2 * hc1_sq) (by simp only [ζ₁₀, Complex.mul_im]; change c1 * s1 + s1 * c1 = s2; dsimp only [s2]; ring))
  have hz3 : ζ₁₀ ^ 3 = ⟨-c2, s2⟩ := (by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hz2]; exact Complex.ext (by simp only [ζ₁₀, Complex.mul_re]; change c2 * c1 - s2 * s1 = -c2; rw [show c2 * c1 - s2 * s1 = c1 * (c2 - 2 * s1 ^ 2) by dsimp only [s2]; ring, hs1_r5]; dsimp only [c1, c2]; linear_combination (1 / 8 : ℝ) * hr5_sq) (by simp only [ζ₁₀, Complex.mul_im]; change c2 * s1 + s2 * c1 = s2; rw [show c2 * s1 + s2 * c1 = s1 * (c2 + 2 * c1 ^ 2) by dsimp only [s2]; ring]; dsimp only [s2, c1, c2]; linear_combination 2 * s1 * hc1_sq))
  have hz4 : ζ₁₀ ^ 4 = ⟨-c1, s1⟩ := (by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hz3]; exact Complex.ext (by simp only [ζ₁₀, Complex.mul_re]; change (-c2) * c1 - s2 * s1 = -c1; rw [show (-c2) * c1 - s2 * s1 = -c1 * (c2 + 2 * s1 ^ 2) by dsimp only [s2]; ring, hs1_sq]; dsimp only [c1, c2]; linear_combination (2 * c1) * hc1_sq) (by simp only [ζ₁₀, Complex.mul_im]; change (-c2) * s1 + s2 * c1 = s1; rw [show (-c2) * s1 + s2 * c1 = s1 * (2 * c1 ^ 2 - c2) by dsimp only [s2]; ring]; dsimp only [c2]; linear_combination 2 * s1 * hc1_sq))
  have hz5 : ζ₁₀ ^ 5 = -1 := (by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, hz4]; exact Complex.ext (by simp only [ζ₁₀, Complex.mul_re, Complex.neg_re, Complex.one_re]; change (-c1) * c1 - s1 * s1 = -1; rw [← sq, neg_mul, ← sq, hs1_sq]; ring) (by simp only [ζ₁₀, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero]; change (-c1) * s1 + s1 * c1 = 0; ring))
  have hz10 : ζ₁₀ ^ 10 = 1 := (by rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, hz5, neg_one_sq])
  have hmod10 : ∀ k : ℕ, ζ₁₀ ^ k = ζ₁₀ ^ (k % 10) := fun k ↦ by conv_lhs => rw [← Nat.div_add_mod k 10]; rw [pow_add, pow_mul, hz10, one_pow, one_mul]
  have hpow_neg : ∀ m : ℕ, ζ₁₀ ^ (m + 5) = -(ζ₁₀ ^ m) := fun m ↦ by rw [pow_add, hz5, mul_neg_one]
  obtain ⟨hmul, hnorm⟩ := pow_dlog_mul_norm_bm (q := 11) (d := 10) (by decide) hz10 hnorm10 (by decide : ∀ a b : Fin 11, a.val ≠ 0 → b.val ≠ 0 → (a.val * b.val) % 11 ≠ 0 ∧ dlog11 ((a.val * b.val) % 11) % 10 = (dlog11 a.val + dlog11 b.val) % 10) j
  refine ⟨hmul, hnorm, fun n ↦ ?_⟩; unfold chi11 re11AZ re11BZ im11U im11V; rw [Nat.mod_mod]; split_ifs
  · simp only [Complex.zero_re, Complex.zero_im, Int.cast_zero, zero_mul, add_zero, zero_div, and_self]
  · rw [hmod10]; have hlt : (j * dlog11 (n % 11)) % 10 < 10 := Nat.mod_lt _ (by decide); set m := (j * dlog11 (n % 11)) % 10
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 by omega) with h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨by simp only [pow_zero, Complex.one_re]; norm_num, by simp only [pow_zero, Complex.one_im, Int.cast_zero, zero_mul, add_zero]⟩
    · exact ⟨by simp only [pow_one, ζ₁₀]; push_cast; ring, by simp only [pow_one, ζ₁₀, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]; rfl⟩
    · exact ⟨by rw [hz2]; dsimp only [c2]; push_cast; ring, by rw [hz2]; simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]⟩
    · exact ⟨by rw [hz3]; dsimp only [c2]; push_cast; ring, by rw [hz3]; simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]⟩
    · exact ⟨by rw [hz4]; dsimp only [c1]; push_cast; ring, by rw [hz4]; simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]⟩
    · exact ⟨by rw [hz5]; simp only [Complex.neg_re, Complex.one_re]; norm_num, by rw [hz5]; simp only [Complex.neg_im, Complex.one_im, neg_zero, Int.cast_zero, zero_mul, add_zero]⟩
    · exact ⟨by rw [show (6 : ℕ) = 1 + 5 from rfl, hpow_neg, pow_one, Complex.neg_re]; dsimp only [ζ₁₀]; push_cast; ring, by rw [show (6 : ℕ) = 1 + 5 from rfl, hpow_neg, pow_one, Complex.neg_im]; dsimp only [ζ₁₀, s1]; push_cast; ring⟩
    · exact ⟨by rw [show (7 : ℕ) = 2 + 5 from rfl, hpow_neg, hz2, Complex.neg_re]; dsimp only [c2]; push_cast; ring, by rw [show (7 : ℕ) = 2 + 5 from rfl, hpow_neg, hz2, Complex.neg_im]; push_cast; ring⟩
    · exact ⟨by rw [show (8 : ℕ) = 3 + 5 from rfl, hpow_neg, hz3, Complex.neg_re]; dsimp only [c2]; push_cast; ring, by rw [show (8 : ℕ) = 3 + 5 from rfl, hpow_neg, hz3, Complex.neg_im]; push_cast; ring⟩
    · exact ⟨by rw [show (9 : ℕ) = 4 + 5 from rfl, hpow_neg, hz4, Complex.neg_re]; dsimp only [c1]; push_cast; ring, by rw [show (9 : ℕ) = 4 + 5 from rfl, hpow_neg, hz4, Complex.neg_im]; push_cast; ring⟩
private lemma abs_re_M_chi11_le_bm {j N : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (hN : 1 ≤ N) : |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (chi11 j p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ 182 := by
  have hcert : ∀ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (∑ n ∈ Finset.Icc 1 11, re11AZ j n = 0) ∧ (∑ n ∈ Finset.Icc 1 11, re11BZ j n = 0) ∧
      (∀ k ∈ Finset.range 11, -(1200 : ℤ) ≤ r5LoZ (∑ n ∈ Finset.Icc 1 k, re11AZ j n) (∑ n ∈ Finset.Icc 1 k, re11BZ j n) ∧ r5HiZ (∑ n ∈ Finset.Icc 1 k, re11AZ j n) (∑ n ∈ Finset.Icc 1 k, re11BZ j n) ≤ 1200) ∧
      (∑ n ∈ Finset.Icc 1 11, im11U j n = 0) ∧ (∑ n ∈ Finset.Icc 1 11, im11V j n = 0) ∧ (∀ k ∈ Finset.range 11, |∑ n ∈ Finset.Icc 1 k, im11U j n| * 60 + |∑ n ∈ Finset.Icc 1 k, im11V j n| * 98 ≤ 200) ∧
      (∀ M ∈ Finset.Icc 1 11, (2217600 : ℤ) ≤ r5LoZ (∑ m ∈ Finset.Icc 1 M, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 M, re11BZ j m * ((27720 / m : ℕ) : ℤ))) ∧
      ((4989600 : ℤ) ≤ r5LoZ (∑ m ∈ Finset.Icc 1 11, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 11, re11BZ j m * ((27720 / m : ℕ) : ℤ))) := by decide
  have hr5_int : ∀ a b : ℤ, (r5LoZ a b : ℝ) ≤ 100 * ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ∧ 100 * ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ≤ (r5HiZ a b : ℝ) := fun a b ↦ by
    obtain ⟨hlo, hhi, _⟩ := sqrt5_and_s12_bounds_bm; unfold r5LoZ r5HiZ; split_ifs with hb <;> push_cast
    · have hbr : (0 : ℝ) ≤ (b : ℝ) := (by exact_mod_cast hb); exact ⟨by nlinarith, by nlinarith⟩
    · have hbr : (b : ℝ) < 0 := (by exact_mod_cast not_le.mp hb); exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hmul, hnorm, hreim⟩ := chi11_props_bm j; obtain ⟨hA0, hB0, hreB, hU0, hV0, himB, hTsmall, hTbig⟩ := hcert j (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hj)
  have hre_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi11 j n).re = (((∑ n ∈ Finset.Icc 1 k, re11AZ j n : ℤ) : ℝ) + ((∑ n ∈ Finset.Icc 1 k, re11BZ j n : ℤ) : ℝ) * Real.sqrt 5) / 4 := fun k ↦ by rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).1]; unfold re11AZ re11BZ; rw [Nat.mod_mod]
  set s1 : ℝ := Real.sqrt (1 - ((1 + Real.sqrt 5) / 4) ^ 2); set s2 : ℝ := 2 * ((1 + Real.sqrt 5) / 4) * s1
  have him_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi11 j n).im = ((∑ n ∈ Finset.Icc 1 k, im11U j n : ℤ) : ℝ) * s1 + ((∑ n ∈ Finset.Icc 1 k, im11V j n : ℤ) : ℝ) * s2 := fun k ↦ by rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).2]; unfold im11U im11V; rw [Nat.mod_mod]
  have hT_scale : ∀ M ≤ 11, 4 * 27720 * ∑ m ∈ Finset.Icc 1 M, (chi11 j m).re / (m : ℝ) = ((∑ m ∈ Finset.Icc 1 M, re11AZ j m * ((27720 / m : ℕ) : ℤ) : ℤ) : ℝ) + ((∑ m ∈ Finset.Icc 1 M, re11BZ j m * ((27720 / m : ℕ) : ℤ) : ℤ) : ℝ) * Real.sqrt 5 := fun M hM ↦ by
    have hs := scale_harmonic_sum_bm (L := 27720) (q := 11) (by decide) hM (fun m ↦ (chi11 j m).re); push_cast at hs
    rw [show (4 : ℝ) * 27720 * ∑ m ∈ Finset.Icc 1 M, (chi11 j m).re / (m : ℝ) = 4 * ((27720 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (chi11 j m).re / (m : ℝ)) by ring, hs, Finset.mul_sum, Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by have hre_m : (chi11 j m).re = ((re11AZ j m : ℝ) + (re11BZ j m : ℝ) * Real.sqrt 5) / 4 := (by rw [(hreim m).1]; unfold re11AZ re11BZ; rw [Nat.mod_mod]); rw [hre_m, Int.cast_mul, Int.cast_mul, Int.cast_natCast]; ring
  refine abs_re_M_periodic_le_bm (q := 11) (B_r := 3) (B_i := 2) (c₀ := 1 / 5) (by decide) hN (by norm_num) (by norm_num) (by norm_num) hmul hnorm
    (fun n ↦ by rw [(hreim _).1, (hreim _).1, Nat.add_mod_right]) (fun n ↦ by rw [(hreim _).2, (hreim _).2, Nat.add_mod_right])
    (by rw [hre_sum, hA0, hB0]; simp only [Int.cast_zero, zero_mul, add_zero, zero_div]) (by rw [him_sum, hU0, hV0]; simp only [Int.cast_zero, zero_mul, add_zero])
    (fun k hk ↦ by rw [hre_sum]; have ⟨h1, h2⟩ := hr5_int (∑ n ∈ Finset.Icc 1 k, re11AZ j n) (∑ n ∈ Finset.Icc 1 k, re11BZ j n); have ⟨hc1, hc2⟩ := hreB k (Finset.mem_range.mpr hk); have h1' : -(1200 : ℝ) ≤ ((r5LoZ (∑ n ∈ Finset.Icc 1 k, re11AZ j n) (∑ n ∈ Finset.Icc 1 k, re11BZ j n) : ℤ) : ℝ) := (by exact_mod_cast hc1); have h2' : ((r5HiZ (∑ n ∈ Finset.Icc 1 k, re11AZ j n) (∑ n ∈ Finset.Icc 1 k, re11BZ j n) : ℤ) : ℝ) ≤ 1200 := (by exact_mod_cast hc2); exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun k hk ↦ by
      rw [him_sum]; obtain ⟨_, _, _, hs1_nn, hs1_le, hs2_nn, hs2_le⟩ := sqrt5_and_s12_bounds_bm
      have hUr : |((∑ n ∈ Finset.Icc 1 k, im11U j n : ℤ) : ℝ)| * 60 + |((∑ n ∈ Finset.Icc 1 k, im11V j n : ℤ) : ℝ)| * 98 ≤ 200 := by have hcast : ((|∑ n ∈ Finset.Icc 1 k, im11U j n| * 60 + |∑ n ∈ Finset.Icc 1 k, im11V j n| * 98 : ℤ) : ℝ) ≤ 200 := (by exact_mod_cast himB k (Finset.mem_range.mpr hk)); simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat] using hcast
      have htri := le_trans (abs_add_le (((∑ n ∈ Finset.Icc 1 k, im11U j n : ℤ) : ℝ) * s1) (((∑ n ∈ Finset.Icc 1 k, im11V j n : ℤ) : ℝ) * s2)) (by rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ s1 from hs1_nn), abs_of_nonneg (show 0 ≤ s2 from hs2_nn)])
      linarith [mul_le_mul_of_nonneg_left (show s1 ≤ 6 / 10 from hs1_le) (abs_nonneg ((∑ n ∈ Finset.Icc 1 k, im11U j n : ℤ) : ℝ)), mul_le_mul_of_nonneg_left (show s2 ≤ 98 / 100 from hs2_le) (abs_nonneg ((∑ n ∈ Finset.Icc 1 k, im11V j n : ℤ) : ℝ))])
    (fun M hM ↦ by have hsc := hT_scale M (Finset.mem_Icc.mp hM).2; have hlo : (2217600 : ℝ) ≤ ((r5LoZ (∑ m ∈ Finset.Icc 1 M, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 M, re11BZ j m * ((27720 / m : ℕ) : ℤ)) : ℤ) : ℝ) := (by exact_mod_cast hTsmall M hM); have hint := (hr5_int (∑ m ∈ Finset.Icc 1 M, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 M, re11BZ j m * ((27720 / m : ℕ) : ℤ))).1; linarith)
    (by have hsc := hT_scale 11 le_rfl; have hlo : (4989600 : ℝ) ≤ ((r5LoZ (∑ m ∈ Finset.Icc 1 11, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 11, re11BZ j m * ((27720 / m : ℕ) : ℤ)) : ℤ) : ℝ) := (by exact_mod_cast hTbig); have hint := (hr5_int (∑ m ∈ Finset.Icc 1 11, re11AZ j m * ((27720 / m : ℕ) : ℤ)) (∑ m ∈ Finset.Icc 1 11, re11BZ j m * ((27720 / m : ℕ) : ℤ))).1; push_cast; linarith) (by norm_num)

/-- Explicit integral-free Mertens' second theorem for `p ≡ 1 (mod 11)` (`12 ≤ a ≤ N`, coeff `1/10`). -/
theorem mertens_mod11_one_upper {a N : ℕ} (ha : 12 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 11 = 1), (1 : ℝ) / (p : ℝ) ≤ (1 / 10) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + 330 / Real.log (a : ℝ) := by
  have horth : ∀ r ∈ Finset.Icc 1 10, ((4 : ℤ) + 2 * re11AZ 1 r + 2 * re11AZ 2 r + 2 * re11AZ 3 r + 2 * re11AZ 4 r + re11AZ 5 r = if r = 1 then 40 else 0) ∧ (2 * re11BZ 1 r + 2 * re11BZ 2 r + 2 * re11BZ 3 r + 2 * re11BZ 4 r + re11BZ 5 r = 0) := by decide
  refine mertens_prog_upper_bm (q₀ := 11) (w := fun p ↦ 1 + 2 * (chi11 1 p).re + 2 * (chi11 2 p).re + 2 * (chi11 3 p).re + 2 * (chi11 4 p).re + (chi11 5 p).re) (D := 10) (B := 9 * 182) (C := 330) (by norm_num) ha haN (by norm_num) (by simp only [chi11, Nat.mod_self, ↓reduceIte, Complex.zero_re]; norm_num) (by decide) (fun p hp hp11 ↦ ?_) (fun k hk ↦ ?_) (by norm_num)
  · have hmod0 : p % 11 ≠ 0 := fun h0 ↦ hp11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    obtain ⟨hrA, hrB⟩ := horth (p % 11) (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt p (by decide : 0 < 11); omega⟩)
    rw [((chi11_props_bm 1).2.2 p).1, ((chi11_props_bm 2).2.2 p).1, ((chi11_props_bm 3).2.2 p).1, ((chi11_props_bm 4).2.2 p).1, ((chi11_props_bm 5).2.2 p).1]
    have hA := congrArg (fun z : ℤ ↦ (z : ℝ)) hrA; have hB := congrArg (fun z : ℤ ↦ (z : ℝ)) hrB; push_cast at hA hB; split_ifs at hA ⊢ <;> linear_combination (1 / 4 : ℝ) * hA + (Real.sqrt 5 / 4) * hB
  · rw [show ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 + 2 * (chi11 1 p).re + 2 * (chi11 2 p).re + 2 * (chi11 3 p).re + 2 * (chi11 4 p).re + (chi11 5 p).re - 1) * (Real.log (p : ℝ) / (p : ℝ)) = 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi11 1 p).re * (Real.log (p : ℝ) / (p : ℝ))) + 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi11 2 p).re * (Real.log (p : ℝ) / (p : ℝ))) + 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi11 3 p).re * (Real.log (p : ℝ) / (p : ℝ))) + 2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi11 4 p).re * (Real.log (p : ℝ) / (p : ℝ))) + (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi11 5 p).re * (Real.log (p : ℝ) / (p : ℝ))) by simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring]
    have h1 := abs_le.mp (abs_re_M_chi11_le_bm (Or.inl rfl) hk); have h2 := abs_le.mp (abs_re_M_chi11_le_bm (Or.inr (Or.inl rfl)) hk); have h3 := abs_le.mp (abs_re_M_chi11_le_bm (Or.inr (Or.inr (Or.inl rfl))) hk); have h4 := abs_le.mp (abs_re_M_chi11_le_bm (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hk); have h5 := abs_le.mp (abs_re_M_chi11_le_bm (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hk); exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Real Dirichlet character `χ_{-4}` modulo `4`. -/
@[expose] def chi8_m4 (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
/-- Real Dirichlet character `χ_{+8}` modulo `8`. -/
@[expose] def chi8_p8 (n : ℕ) : ℝ := if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0
/-- Real Dirichlet character `χ_{-8}` modulo `8`. -/
@[expose] def chi8_m8 (n : ℕ) : ℝ := if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0
private def chi8Z (i r : ℕ) : ℤ := if r % 2 = 0 then 0 else match i with | 0 => if r % 4 = 1 then 1 else -1 | 1 => if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1 | _ => if r % 8 = 1 ∨ r % 8 = 3 then 1 else -1
private lemma abs_M_chi8Z_le_bm {i N : ℕ} (hi : i = 0 ∨ i = 1 ∨ i = 2) (hN : 1 ≤ N) : |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (chi8Z i p : ℝ) * (Real.log (p : ℝ) / (p : ℝ))| ≤ 49 := by
  have hcert : ∀ i ∈ ({0, 1, 2} : Finset ℕ), (∀ a b : Fin 8, chi8Z i ((a.val * b.val) % 8) = chi8Z i a.val * chi8Z i b.val) ∧
      (∀ r : Fin 8, |chi8Z i r.val| ≤ 1) ∧ (∑ n ∈ Finset.Icc 1 8, chi8Z i n = 0) ∧ (∀ k ∈ Finset.range 8, |∑ n ∈ Finset.Icc 1 k, chi8Z i n| ≤ 2) ∧
      (∀ M ∈ Finset.Icc 1 8, (280 : ℤ) ≤ ∑ m ∈ Finset.Icc 1 M, chi8Z i m * ((840 / m : ℕ) : ℤ)) ∧ ((4200 : ℤ) ≤ 9 * ∑ m ∈ Finset.Icc 1 8, chi8Z i m * ((840 / m : ℕ) : ℤ)) := by decide
  obtain ⟨hmulZ, hbdZ, hzeroZ, hsumZ, hTsmall, hTbig⟩ := hcert i (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hi)
  have hmod8 : ∀ n, chi8Z i (n % 8) = chi8Z i n := fun n ↦ by unfold chi8Z; rw [Nat.mod_mod_of_dvd n (by decide), Nat.mod_mod_of_dvd n (by decide), Nat.mod_mod]
  set χ : ℕ → ℂ := fun n ↦ ((chi8Z i n : ℝ) : ℂ); have hχ_re : ∀ n, (χ n).re = (chi8Z i n : ℝ) := fun _ ↦ Complex.ofReal_re _
  have hT_scale : ∀ M ≤ 8, 840 * ∑ m ∈ Finset.Icc 1 M, (χ m).re / (m : ℝ) = ((∑ m ∈ Finset.Icc 1 M, chi8Z i m * ((840 / m : ℕ) : ℤ) : ℤ) : ℝ) := fun M hM ↦ by
    have hs := scale_harmonic_sum_bm (L := 840) (q := 8) (by decide) hM (fun m ↦ (χ m).re); push_cast at hs; rw [hs, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hχ_re, Int.cast_mul, Int.cast_natCast]
  have hres := abs_re_M_periodic_le_bm (q := 8) (χ := χ) (B_r := 2) (B_i := 0) (c₀ := 1 / 3) (Bout := 49) (by decide) hN (by norm_num) le_rfl (by norm_num)
    (fun a b ↦ by dsimp only [χ]; rw [← Complex.ofReal_mul, ← Int.cast_mul]; congr 2; rw [← hmod8 (a * b), Nat.mul_mod, hmulZ ⟨a % 8, Nat.mod_lt a (by decide)⟩ ⟨b % 8, Nat.mod_lt b (by decide)⟩, hmod8, hmod8])
    (fun n ↦ by dsimp only [χ]; rw [Complex.norm_real, Real.norm_eq_abs, ← hmod8 n, ← Int.cast_abs]; exact_mod_cast hbdZ ⟨n % 8, Nat.mod_lt n (by decide)⟩)
    (fun n ↦ by rw [hχ_re, hχ_re, ← hmod8 (n + 8), Nat.add_mod_right, hmod8]) (fun _ ↦ rfl)
    (by simp only [hχ_re, ← Int.cast_sum, hzeroZ, Int.cast_zero]) (by simp only [χ, Complex.ofReal_im, Finset.sum_const_zero])
    (fun k hk ↦ by simp only [hχ_re, ← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast hsumZ k (Finset.mem_range.mpr hk)) (fun _ _ ↦ by simp only [χ, Complex.ofReal_im, Finset.sum_const_zero, abs_zero, le_refl])
    (fun M hM ↦ by have hsc := hT_scale M (Finset.mem_Icc.mp hM).2; have hle : (280 : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 M, chi8Z i m * ((840 / m : ℕ) : ℤ) : ℤ) : ℝ) := (by exact_mod_cast hTsmall M hM); linarith)
    (by have hsc := hT_scale 8 le_rfl; have hle : (4200 : ℝ) ≤ 9 * ((∑ m ∈ Finset.Icc 1 8, chi8Z i m * ((840 / m : ℕ) : ℤ) : ℤ) : ℝ) := (by exact_mod_cast hTbig); push_cast; linarith) (by norm_num)
  simpa only [hχ_re] using hres

/-- Explicit integral-free Mertens' second theorem for `p ≡ 5 (mod 8)` (`3 ≤ a ≤ N`, coeff `1/4`). -/
theorem mertens_mod8_five_upper {a N : ℕ} (ha : 3 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 8 = 5), (1 : ℝ) / (p : ℝ) ≤ (1 / 4) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + 75 / Real.log (a : ℝ) := by
  have heq0 : ∀ n, chi8_m4 n = (chi8Z 0 n : ℝ) := fun n ↦ by unfold chi8_m4 chi8Z; split_ifs <;> first | (exfalso; omega) | norm_num
  have heq1 : ∀ n, chi8_p8 n = (chi8Z 1 n : ℝ) := fun n ↦ by unfold chi8_p8 chi8Z; split_ifs <;> first | (exfalso; omega) | norm_num
  have heq2 : ∀ n, chi8_m8 n = (chi8Z 2 n : ℝ) := fun n ↦ by unfold chi8_m8 chi8Z; split_ifs <;> first | (exfalso; omega) | norm_num
  refine mertens_prog_upper_bm (q₀ := 2) (w := fun p ↦ 1 + chi8_m4 p - chi8_p8 p - chi8_m8 p) (D := 4) (B := 3 * 49) (C := 75) Nat.prime_two ha haN (by norm_num) (by unfold chi8_m4 chi8_p8 chi8_m8; norm_num) (by decide) (fun p hp hp2 ↦ ?_) (fun k hk ↦ ?_) (by norm_num)
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2); unfold chi8_m4 chi8_p8 chi8_m8
    rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with hm | hm | hm | hm <;> simp only [hm, show p % 4 = (p % 8) % 4 from (Nat.mod_mod_of_dvd p (by decide)).symm] <;> norm_num
  · rw [show ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 + chi8_m4 p - chi8_p8 p - chi8_m8 p - 1) * (Real.log (p : ℝ) / (p : ℝ)) = (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi8Z 0 p : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) - (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi8Z 1 p : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) - (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi8Z 2 p : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) by simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by rw [heq0, heq1, heq2]; ring]
    have h0 := abs_le.mp (abs_M_chi8Z_le_bm (Or.inl rfl) hk); have h1 := abs_le.mp (abs_M_chi8Z_le_bm (Or.inr (Or.inl rfl)) hk); have h2 := abs_le.mp (abs_M_chi8Z_le_bm (Or.inr (Or.inr rfl)) hk); exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Block 4 — Unconditional Iso-Scalarity Kill & Dual Anti-Spoof Filter -/
private lemma opn_abundancy_sub_bm {n : ℕ} (P : OddPerfectParams n) (S : Finset ℕ) (hsub : P.m.primeFactors ⊆ S) :
    3 ≤ n.minFac ∧ n.minFac < nthLargestPrimeFactor n 1 ∧ Real.log 2 < (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) + 2 / Real.log (n.minFac : ℝ) := by
  obtain ⟨_, hodd, hperf⟩ := odd_m_and_opn_bm P; have hω_gt := minFac_lt_omega n hodd hperf
  have hn1 : n ≠ 1 := fun h1 ↦ by rw [h1] at hperf; have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf; simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr := Nat.minFac_prime hn1; have hmf3 : 3 ≤ n.minFac := (by have := hmf_pr.two_le; have := Nat.odd_iff.mp (odd_of_dvd_odd_bm hodd (Nat.minFac_dvd n)); omega)
  have hq_all : ∀ q ∈ n.primeFactors, q.Prime ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 := fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq, Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq), le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_lt_P1 : n.minFac < nthLargestPrimeFactor n 1 := by
    have hle := (hq_all n.minFac ((Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hmf_pr, Nat.minFac_dvd n⟩)).2.2
    by_contra hge; have heq : nthLargestPrimeFactor n 1 = n.minFac := (by omega)
    have hcard : omega n ≤ 1 := (by unfold omega; exact le_trans (Finset.card_le_card (fun q hq ↦ Finset.mem_singleton.mpr (by have := (hq_all q hq).2; omega) : n.primeFactors ⊆ {n.minFac})) (by simp only [Finset.card_singleton, le_refl])); omega
  have hab : Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
    have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) < ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) := Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
    push_cast at hreal; have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) := Finset.prod_pos fun q hq ↦ by exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
    have hlog := Real.log_lt_log (by positivity) hreal; rw [Real.log_mul (by norm_num) hprod_pos.ne', Real.log_prod fun q hq ↦ by exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega), Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
    have hsum_log : Real.log 2 < ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
      refine lt_of_lt_of_le (by rw [Finset.sum_sub_distrib]; linarith : Real.log 2 < ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) (Finset.sum_le_sum fun q hq ↦ ?_)
      have hq2 := (hq_all q hq).1.two_le; have hq_pos : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast (show 0 < q by omega)); have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := (by exact_mod_cast (show 0 < q - 1 by omega))
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos); rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1; have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := (by exact_mod_cast (show q = (q - 1) + 1 by omega)); have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 = 1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := (by rw [hcast]; field_simp; ring); linarith
    have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤ 1 / ((n.minFac : ℝ) - 1) :=
      calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_Icc.mpr (hq_all q hq).2) fun k hk _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega)) (by exact_mod_cast Nat.sub_le k 1))
        _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) := sum_Icc_sub_succ_bm _ _ (fun j ↦ 1 / (j : ℝ)) (le_of_lt hmf_lt_P1)
        _ ≤ _ := by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
    rw [Finset.sum_add_distrib] at hsum_log; linarith
  obtain ⟨hpf, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
  have hlogp_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n.minFac by omega)); have hlog_le : Real.log (n.minFac : ℝ) ≤ (n.minFac : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < n.minFac by omega))
  have hinv_m1 : 1 / ((n.minFac : ℝ) - 1) ≤ 1 / Real.log (n.minFac : ℝ) := one_div_le_one_div_of_le hlogp_pos hlog_le
  have hinv_p : 1 / (P.p : ℝ) ≤ 1 / Real.log (n.minFac : ℝ) := le_trans (one_div_le_one_div_of_le (show (0 : ℝ) < (n.minFac : ℝ) by exact_mod_cast (show 0 < n.minFac by omega)) (show (n.minFac : ℝ) ≤ (P.p : ℝ) by exact_mod_cast (hq_all P.p (by rw [hpf]; exact Finset.mem_insert_self _ _)).2.1)) (one_div_le_one_div_of_le hlogp_pos (by linarith))
  have hsum_n : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤ 1 / (P.p : ℝ) + ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := (by rw [hpf, Finset.sum_insert hp_not_m]; linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hsub fun q _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg q)])
  exact ⟨hmf3, hmf_lt_P1, by linarith [show 1 / Real.log (n.minFac : ℝ) + 1 / Real.log (n.minFac : ℝ) = 2 / Real.log (n.minFac : ℝ) by ring]⟩
private lemma scale_spread_contradiction_bm {p₁ P₁ c : ℕ} {α C : ℝ} (hp₁ : 3 ≤ p₁) (hp₁_le : p₁ ≤ P₁) (hα : 0 < α)
    (hspread : Real.log 2 < α * Real.log (Real.log (P₁ : ℝ) / Real.log (p₁ : ℝ)) + C / Real.log (p₁ : ℝ)) (hgap : α * Real.log (c : ℝ) < Real.log 2) (hbig : Real.exp (C / (Real.log 2 - α * Real.log (c : ℝ))) < (p₁ : ℝ)) : (p₁ : ℝ) ^ c < (P₁ : ℝ) := by
  by_contra hle; have hP₁_le : (P₁ : ℝ) ≤ (p₁ : ℝ) ^ c := not_lt.mp hle
  have hlogp : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega)); have hlogP_pos : 0 < Real.log (P₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < P₁ by omega))
  have hlog_rat : Real.log (Real.log (P₁ : ℝ) / Real.log (p₁ : ℝ)) ≤ Real.log (c : ℝ) := Real.log_le_log (div_pos hlogP_pos hlogp) ((div_le_iff₀ hlogp).mpr (by have h := Real.log_le_log (by exact_mod_cast (show 0 < P₁ by omega)) hP₁_le; rwa [Real.log_pow] at h))
  have hδ : 0 < Real.log 2 - α * Real.log (c : ℝ) := sub_pos.mpr hgap; have hlogp_gt : C / (Real.log 2 - α * Real.log (c : ℝ)) < Real.log (p₁ : ℝ) := (by have h := Real.log_lt_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at h)
  have hC_lt : C / Real.log (p₁ : ℝ) < Real.log 2 - α * Real.log (c : ℝ) := (by rw [div_lt_iff₀ hlogp]; linarith [(div_lt_iff₀ hδ).mp hlogp_gt]); linarith [mul_le_mul_of_nonneg_left hlog_rat hα.le]

/-- Unconditional bipartite Mertens scale spread (`q % 7 = 1 ∨ q % 11 = 1` on `P.m`) and iso-scalarity kill (`P₁ > p₁ ^ 13`). -/
theorem bipartite_mertens_scale_spread :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 7 = 1 ∨ q % 11 = 1) → Real.log 2 < (4 / 15) * Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ) / Real.log (n.minFac : ℝ)) + C / Real.log (n.minFac : ℝ)) ∧
      ∃ P₀ : ℕ,
        (∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 7 = 1 ∨ q % 11 = 1) → P₀ ≤ n.minFac → (n.minFac : ℝ) ^ (13 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
        (∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 7 = 1 ∨ q % 11 = 1) → P₀ ≤ n.minFac → ¬ ((nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ (13 : ℕ))) := by
  have hspread : ∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 7 = 1 ∨ q % 11 = 1) → Real.log 2 < (4 / 15) * Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ) / Real.log (n.minFac : ℝ)) + 582 / Real.log (n.minFac : ℝ) := fun n P hmod ↦ by
    set p₁ := n.minFac; set P₁ := nthLargestPrimeFactor n 1; set S₇ := (Finset.Icc p₁ P₁).filter (fun q ↦ q.Prime ∧ q % 7 = 1); set S₁₁ := (Finset.Icc p₁ P₁).filter (fun q ↦ q.Prime ∧ q % 11 = 1)
    have hpf := (omega_and_radical_eq_of_params n P).1
    have hsub_m : P.m.primeFactors ⊆ S₇ ∪ S₁₁ := fun q hq ↦ by
      have hqn : q ∈ n.primeFactors := (by rw [hpf]; exact Finset.mem_insert_of_mem hq); have hq_pr := Nat.prime_of_mem_primeFactors hqn
      simp only [Finset.mem_union, S₇, S₁₁, Finset.mem_filter, Finset.mem_Icc]
      rcases hmod q hq with h7 | h11
      · exact Or.inl ⟨⟨Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hqn), le_nthLargestPrimeFactor_one_of_mem hqn⟩, hq_pr, h7⟩
      · exact Or.inr ⟨⟨Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hqn), le_nthLargestPrimeFactor_one_of_mem hqn⟩, hq_pr, h11⟩
    obtain ⟨hmf3, hmf_lt_P1, hab⟩ := opn_abundancy_sub_bm P (S₇ ∪ S₁₁) hsub_m; obtain ⟨hmf_m, _, _⟩ := minFac_omega_sigma_lt_two_mul_e P; obtain ⟨_, hodd, _⟩ := odd_m_and_opn_bm P
    have hno_lt23 : ∀ q < 23, q.Prime → q % 2 = 1 → ¬ (q % 7 = 1 ∨ q % 11 = 1) := by decide
    have hmf23 : 23 ≤ p₁ := (by by_contra hlt; exact hno_lt23 p₁ (by omega) (Nat.prime_of_mem_primeFactors hmf_m) (Nat.odd_iff.mp (odd_of_dvd_odd_bm hodd (Nat.minFac_dvd n))) (hmod p₁ hmf_m))
    have hu := Finset.sum_union_inter (s₁ := S₇) (s₂ := S₁₁) (f := fun q ↦ (1 : ℝ) / (q : ℝ)); have hi_nn : (0 : ℝ) ≤ ∑ q ∈ S₇ ∩ S₁₁, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun q _ ↦ by positivity
    have hm7 := mertens_mod7_one_upper (a := p₁) (N := P₁) (by omega) (le_of_lt hmf_lt_P1); have hm11 := mertens_mod11_one_upper (a := p₁) (N := P₁) (by omega) (le_of_lt hmf_lt_P1)
    have h582 : 2 / Real.log (p₁ : ℝ) + 250 / Real.log (p₁ : ℝ) + 330 / Real.log (p₁ : ℝ) = 582 / Real.log (p₁ : ℝ) := (by ring); linarith
  have hgap : (4 / 15 : ℝ) * Real.log (13 : ℝ) < Real.log 2 := (by have hpow : Real.log ((13 : ℝ) ^ (4 : ℕ)) < Real.log ((2 : ℝ) ^ (15 : ℕ)) := Real.log_lt_log (by positivity) (by norm_num); rw [Real.log_pow, Real.log_pow] at hpow; push_cast at hpow; linarith)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (Real.exp (582 / (Real.log 2 - (4 / 15 : ℝ) * Real.log (13 : ℝ))))
  have hkill : ∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 7 = 1 ∨ q % 11 = 1) → P₀ ≤ n.minFac → (n.minFac : ℝ) ^ (13 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ) := fun n P hmod hge ↦ by
    obtain ⟨hmf3, hmf_lt_P1, _⟩ := opn_abundancy_sub_bm P P.m.primeFactors (Finset.Subset.refl _); exact scale_spread_contradiction_bm hmf3 (le_of_lt hmf_lt_P1) (by norm_num) (hspread n P hmod) (by norm_num; exact hgap) (lt_of_lt_of_le hP₀ (by exact_mod_cast hge))
  exact ⟨582, by norm_num, hspread, P₀, hkill, fun n P hmod hge ↦ not_le.mpr (hkill n P hmod hge)⟩

/-- Unconditional `5 (mod 8)` Mertens scale spread and iso-scalarity kill (`P₁ > p₁ ^ 15`). -/
theorem mod8_five_mertens_scale_spread :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∃ P₀ : ℕ,
      (∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 8 = 5) → Real.log 2 < (1 / 4) * Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ) / Real.log (n.minFac : ℝ)) + C₈ / Real.log (n.minFac : ℝ)) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 8 = 5) → P₀ ≤ n.minFac → (n.minFac : ℝ) ^ (15 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) := by
  have hspread : ∀ (n : ℕ) (P : OddPerfectParams n), (∀ q ∈ P.m.primeFactors, q % 8 = 5) → Real.log 2 < (1 / 4) * Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ) / Real.log (n.minFac : ℝ)) + 77 / Real.log (n.minFac : ℝ) := fun n P hmod ↦ by
    set p₁ := n.minFac; set P₁ := nthLargestPrimeFactor n 1; set S₈ := (Finset.Icc p₁ P₁).filter (fun q ↦ q.Prime ∧ q % 8 = 5); have hpf := (omega_and_radical_eq_of_params n P).1
    have hsub_m : P.m.primeFactors ⊆ S₈ := fun q hq ↦ by have hqn : q ∈ n.primeFactors := (by rw [hpf]; exact Finset.mem_insert_of_mem hq); have hq_pr := Nat.prime_of_mem_primeFactors hqn; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hqn), le_nthLargestPrimeFactor_one_of_mem hqn⟩, hq_pr, hmod q hq⟩
    obtain ⟨hmf3, hmf_lt_P1, hab⟩ := opn_abundancy_sub_bm P S₈ hsub_m; have hm8 := mertens_mod8_five_upper (a := p₁) (N := P₁) hmf3 (le_of_lt hmf_lt_P1)
    have h77 : 2 / Real.log (p₁ : ℝ) + 75 / Real.log (p₁ : ℝ) = 77 / Real.log (p₁ : ℝ) := (by ring); linarith
  have hgap : (1 / 4 : ℝ) * Real.log (15 : ℝ) < Real.log 2 := (by have hpow : Real.log (15 : ℝ) < Real.log ((2 : ℝ) ^ (4 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num); rw [Real.log_pow] at hpow; push_cast at hpow; linarith)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (Real.exp (77 / (Real.log 2 - (1 / 4 : ℝ) * Real.log (15 : ℝ))))
  refine ⟨77, by norm_num, P₀, hspread, fun n P hmod hge ↦ ?_⟩
  obtain ⟨hmf3, hmf_lt_P1, _⟩ := opn_abundancy_sub_bm P P.m.primeFactors (Finset.Subset.refl _); exact scale_spread_contradiction_bm hmf3 (le_of_lt hmf_lt_P1) (by norm_num) (hspread n P hmod) (by norm_num; exact hgap) (lt_of_lt_of_le hP₀ (by exact_mod_cast hge))

/-- Dual anti-spoof filter certifying prime-power bounds, Mersenne Cunningham obstructions, Descartes' spoof (`22021` composite), and Voight's negative spoof (`-127 < 0`). -/
theorem descartes_and_voight_monster_kill_filter :
    Nat.Prime (σ 1 (3 ^ 2)) ∧ σ 1 (3 ^ 2) < (3 + 2) ^ 2 ∧ σ 1 (29 ^ 10) < (29 + 2) ^ 10 ∧
    (2 ^ 7 - 1 = 127 ∧ 127 % 4 = 3) ∧ (2 ^ 11 - 1 = 23 * 89 ∧ 23 % 4 = 3 ∧ ¬ Nat.Prime 45) ∧ (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021) ∧
    ((-127 : ℤ) + 1 < 0 ∧ (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2) := by
  have hσ32 : σ 1 (3 ^ 2) = 13 := (by rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; norm_num [Finset.sum_range_succ])
  have hσ_voight : σ 1 ((9 * 7 * 11 * 19) ^ 2) = 121 * 57 * 133 * 381 := by
    rw [show (9 * 7 * 11 * 19) ^ 2 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 by norm_num, isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 7 ^ 2 * 11 ^ 2) (19 ^ 2)), isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 7 ^ 2) (11 ^ 2)), isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (7 ^ 2)),
      show σ 1 (3 ^ 4) = 121 from by rw [sigma_one_prime_pow (by norm_num)]; norm_num [Finset.sum_range_succ], show σ 1 (7 ^ 2) = 57 from by rw [sigma_one_prime_pow (by norm_num)]; norm_num [Finset.sum_range_succ], show σ 1 (11 ^ 2) = 133 from by rw [sigma_one_prime_pow (by norm_num)]; norm_num [Finset.sum_range_succ], show σ 1 (19 ^ 2) = 381 from by rw [sigma_one_prime_pow (by norm_num)]; norm_num [Finset.sum_range_succ]]
  exact ⟨by rw [hσ32]; norm_num, by rw [hσ32]; norm_num, sigma_prime_pow_lt_add_two_pow (by norm_num) (by decide) (by decide), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩, ⟨descartesSpoof_isSpoofPerfect, by norm_num⟩, ⟨by norm_num, by rw [hσ_voight]; norm_num⟩⟩

end Strategy.Proofs
