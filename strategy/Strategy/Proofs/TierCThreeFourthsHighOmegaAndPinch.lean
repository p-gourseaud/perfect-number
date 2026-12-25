module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Assumptions.Helpers
public import Strategy.Proofs.RestrainedBigOmega
import Assumptions.Proofs.AcquaahKonyagin
import Strategy.Proofs.BigOmegaLinearBounds
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 4 — Sharp Exact Tier C (`(radical n) ^ 2 < n`): `3/4`, `20/29`, `3.000`, and Product Pinch

Unconditional pure-`ℕ` exponential bounds on `K = m / rad(m)` (`α = 1`), new high-`ω` exact Tier C
records (`(radical n) ^ 2 < n`), sharpened `odd_perfect_tier_C_product_pinch`, and anti-spoof
separation in `K` on Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open Assumptions Finset

/-! ### Block 1 — `K = m / rad(m)`, `n₄`, `k_big` Identities & Exponential `K`-Bounds -/

private theorem odd_prime_ge_three_tc {n q : ℕ} (hodd : Odd n) (hq : q.Prime) (hd : q ∣ n) :
    Odd q ∧ 3 ≤ q := by
  have ho : Odd q := (Nat.even_or_odd q).resolve_left fun hev ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hd))
  have := hq.two_le; have := Nat.odd_iff.mp ho; exact ⟨ho, by omega⟩

private theorem one_lt_of_perfect_tc {n : ℕ} (hperf : Nat.Perfect n) : 1 < n := by
  have hpos := hperf.2; by_contra hle; have hn1 : n = 1 := by omega
  subst hn1; have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega

private theorem bigOmega_mul_tc {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega; rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prod_pow_tc {S : Finset ℕ} (f : ℕ → ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q ^ f q) = ∑ q ∈ S, f q := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; unfold bigOmega; simp only [Nat.primeFactorsList_one, List.length_nil]
  | insert a S ha ih =>
    have ha_p := hpr a (Finset.mem_insert_self a S)
    have hS_p : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      bigOmega_mul_tc (pow_pos ha_p.pos _).ne' (Finset.prod_pos fun q hq ↦ pow_pos (hS_p q hq).pos _).ne',
      show bigOmega (a ^ f a) = f a from by unfold bigOmega; rw [ha_p.primeFactorsList_pow, List.length_replicate], ih hS_p]

private theorem bigOmega_eq_sum_fact_tc {m : ℕ} (hm : m ≠ 0) :
    bigOmega m = ∑ q ∈ m.primeFactors, m.factorization q := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hprod]
  exact bigOmega_prod_pow_tc m.factorization fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem euler_pf_rad_tc {n p α m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : 1 ≤ α) (hn : n = p ^ α * m ^ 2) :
    0 < m ∧ n.primeFactors = insert p m.primeFactors ∧ p ∉ m.primeFactors ∧
    omega n = omega m + 1 ∧ radical n = p * radical m := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hn; have := hperf.2; omega
  have hpf : n.primeFactors = insert p m.primeFactors := by
    rw [hn, Nat.primeFactors_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_prime_pow (by omega) hp, Nat.primeFactors_pow m (by decide), Finset.singleton_union]
  have hp_not_m : p ∉ m.primeFactors := fun hmem ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  exact ⟨hm_pos, hpf, hp_not_m, by unfold omega; rw [hpf, Finset.card_insert_of_notMem hp_not_m],
    by unfold radical; rw [hpf, Finset.prod_insert hp_not_m]⟩

private theorem euler_alpha_one_K_core {n p m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    let K := m / radical m
    0 < m ∧ 0 < K ∧ K * radical m = m ∧ n.primeFactors = insert p m.primeFactors ∧
    omega n = omega m + 1 ∧ K ^ 2 * (radical n) ^ 2 = p * n ∧ K ∣ n ∧
    bigOmega n + 1 = 2 * omega n + 2 * bigOmega K ∧
    K.primeFactors = n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) := by
  obtain ⟨hm_pos, hpf, hp_not_m, hom, hrad_n⟩ := euler_pf_rad_tc hperf hp hcop le_rfl (by simpa only [pow_one] using hn)
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := m / radical m; have hKm : K * radical m = m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hKm; omega
  have hK_id : K ^ 2 * (radical n) ^ 2 = p * n := by
    calc K ^ 2 * (radical n) ^ 2 = p * (p * (K * radical m) ^ 2) := by rw [hrad_n]; ring
      _ = p * n := by rw [hKm, ← hn]
  have hK_dvd_n : K ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow ⟨radical m, hKm.symm⟩ (by decide)) p
  have hbo_n : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K := by
    have hbo_rad : bigOmega (radical m) = omega m := by
      rw [show radical m = ∏ q ∈ m.primeFactors, q ^ 1 from Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm,
        bigOmega_prod_pow_tc _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq]; unfold omega; rw [Finset.card_eq_sum_ones]
    have hbo_m : bigOmega m = bigOmega K + omega m := by
      conv_lhs => rw [← hKm]; rw [bigOmega_mul_tc hK_pos.ne' hrad_pos.ne', hbo_rad]
    have hbo_p : bigOmega p = 1 := by
      simpa only [pow_one] using (show bigOmega (p ^ 1) = 1 from by unfold bigOmega; rw [hp.primeFactorsList_pow]; rfl)
    have : bigOmega n = 1 + 2 * bigOmega m := by
      rw [hn, bigOmega_mul_tc hp.ne_zero (pow_ne_zero 2 hm_pos.ne'), hbo_p, sq, bigOmega_mul_tc hm_pos.ne' hm_pos.ne']; ring
    omega
  have hrad_fact : ∀ q, (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := fun q ↦ by
    unfold radical; rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero,
      Finset.sum_congr rfl fun r hr ↦ by rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply], Finset.sum_ite_eq]
  have hfact_K : ∀ q ∈ m.primeFactors, m.factorization q = K.factorization q + 1 := fun q hq ↦ by
    rw [← hKm, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fact q]; simp only [hq, ↓reduceIte]
  have hfact_n : ∀ q, n.factorization q = (if q = p then 1 else 0) + 2 * m.factorization q := fun q ↦ by
    rw [hn, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
      hp.factorization, Finsupp.single_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hK_pf : K.primeFactors = n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) := by
    have hp_ndvd : ¬ (p ∣ m) := fun hd ↦ hp_not_m ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hp, hd⟩)
    ext q; simp only [Finset.mem_filter]; by_cases hqp : q = p
    · subst hqp; have hnp : n.factorization q = 1 := by
        rw [hfact_n q]; simp only [↓reduceIte, Nat.factorization_eq_zero_of_not_dvd hp_ndvd, mul_zero, add_zero]
      exact ⟨fun hqK ↦ absurd (dvd_trans (Nat.dvd_of_mem_primeFactors hqK) ⟨radical m, hKm.symm⟩) hp_ndvd, fun ⟨_, _, h4⟩ ↦ by omega⟩
    · have hnq : n.factorization q = 2 * m.factorization q := by rw [hfact_n q]; simp only [hqp, ↓reduceIte, zero_add]
      constructor
      · intro hqK; have hq_p := Nat.prime_of_mem_primeFactors hqK
        have hq_m : q ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
          ⟨hq_p, dvd_trans (Nat.dvd_of_mem_primeFactors hqK) ⟨radical m, hKm.symm⟩⟩
        have := (hq_p.dvd_iff_one_le_factorization hK_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqK); have := hfact_K q hq_m
        exact ⟨hpf ▸ Finset.mem_insert_of_mem hq_m, ⟨m.factorization q, by omega⟩, by omega⟩
      · rintro ⟨hqn, _, hq4⟩; have hq_m : q ∈ m.primeFactors := (Finset.mem_insert.mp (hpf ▸ hqn)).resolve_left hqp
        have hq_p := Nat.prime_of_mem_primeFactors hq_m
        exact (Nat.mem_primeFactors_of_ne_zero hK_pos.ne').mpr
          ⟨hq_p, (hq_p.dvd_iff_one_le_factorization hK_pos.ne').mpr (by have := hfact_K q hq_m; omega)⟩
  exact ⟨hm_pos, hK_pos, hKm, hpf, hom, hK_id, hK_dvd_n, hbo_n, hK_pf⟩

/-- Weighted exponential `K`-absorption: if `a ≤ q` on `K.primeFactors` and `a ^ (r + w) ≤ q ^ r`
on `S ⊆ K.primeFactors`, then `a ^ (r * Ω(K) + w * |S|) ≤ K ^ r`. -/
private theorem pow_weighted_bigOmega_le_K_pow {K a r w : ℕ} (hK : K ≠ 0)
    {S : Finset ℕ} (hS : S ⊆ K.primeFactors)
    (ha : ∀ q ∈ K.primeFactors, a ≤ q) (hS_bd : ∀ q ∈ S, a ^ (r + w) ≤ q ^ r) :
    a ^ (r * bigOmega K + w * S.card) ≤ K ^ r := by
  set T := K.primeFactors \ S; have hdisj : Disjoint S T := Finset.disjoint_sdiff
  have hunion : S ∪ T = K.primeFactors := Finset.union_sdiff_of_subset hS
  have hexp : r * bigOmega K + w * S.card = (∑ q ∈ S, (r * K.factorization q + w)) + (∑ q ∈ T, r * K.factorization q) := by
    rw [bigOmega_eq_sum_fact_tc hK, ← hunion, Finset.sum_union hdisj, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
  rw [hexp, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  have hprodS : ∏ q ∈ S, a ^ (r * K.factorization q + w) ≤ ∏ q ∈ S, (q ^ K.factorization q) ^ r :=
    Finset.prod_le_prod fun q hq ↦ by
      have hqK := hS hq; have he1 := ((Nat.prime_of_mem_primeFactors hqK).dvd_iff_one_le_factorization hK).mp (Nat.dvd_of_mem_primeFactors hqK)
      set d := K.factorization q - 1; have h1 : K.factorization q = 1 + d := by omega
      calc a ^ (r * K.factorization q + w) = a ^ (r + w) * (a ^ r) ^ d := by rw [h1, show r * (1 + d) + w = (r + w) + r * d by ring, pow_add, pow_mul]
        _ ≤ q ^ r * (q ^ r) ^ d := Nat.mul_le_mul (hS_bd q hq) (Nat.pow_le_pow_left (Nat.pow_le_pow_left (ha q hqK) r) d)
        _ = (q ^ K.factorization q) ^ r := by rw [← pow_mul, ← pow_add, h1, show r + r * d = (1 + d) * r by ring, pow_mul]
  have hprodT : ∏ q ∈ T, a ^ (r * K.factorization q) ≤ ∏ q ∈ T, (q ^ K.factorization q) ^ r :=
    Finset.prod_le_prod fun q hq ↦ by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (ha q (Finset.mem_sdiff.mp hq).1) _) r
  calc _ ≤ (∏ q ∈ S, (q ^ K.factorization q) ^ r) * (∏ q ∈ T, (q ^ K.factorization q) ^ r) := Nat.mul_le_mul hprodS hprodT
    _ = K ^ r := by rw [← Finset.prod_union hdisj, hunion, Finset.prod_pow]; congr 1
                    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hK

private theorem pow_three_omega_of_S4_subset {n p m a c : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) (ha_pos : 0 < a)
    (ha_le : ∀ q ∈ (m / radical m).primeFactors, a ≤ q) (S : Finset ℕ)
    (hS_sub : S ⊆ n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4)
    (hcard : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card ≤ S.card + c)
    (hbd : ∀ q ∈ S, a ^ 9 ≤ q ^ 8) : a ^ (3 * omega n) ≤ a ^ (17 + c) * (m / radical m) ^ 8 := by
  obtain ⟨_, hK_pos, _, _, _, _, _, hbo_n, hK_pf⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; have h11 := odd_perfect_bigOmega_ge_11_4_minus_n4 n hperf hodd
  rw [← bigOmega_eq_sum_fact_tc hperf.2.ne'] at h11; change 11 * omega n ≤ 4 * bigOmega n + _ + 21 at h11
  have hS_K : S ⊆ K.primeFactors := by
    rw [hK_pf]; intro q hq; rcases Finset.mem_filter.mp (hS_sub hq) with ⟨hqm, _, hq4⟩
    exact Finset.mem_filter.mpr ⟨hqm, ⟨2, by omega⟩, by omega⟩
  calc a ^ (3 * omega n) ≤ a ^ ((17 + c) + (8 * bigOmega K + 1 * S.card)) := Nat.pow_le_pow_right ha_pos (by omega)
    _ = a ^ (17 + c) * a ^ (8 * bigOmega K + 1 * S.card) := pow_add _ _ _
    _ ≤ a ^ (17 + c) * K ^ 8 := Nat.mul_le_mul_left _ (pow_weighted_bigOmega_le_K_pow hK_pos.ne' hS_K ha_le hbd)

private theorem card_le_erase_add_one (S : Finset ℕ) (a : ℕ) : S.card ≤ (S.erase a).card + 1 := by
  by_cases ha : a ∈ S
  · rw [Finset.card_erase_add_one ha]
  · rw [Finset.erase_eq_of_notMem ha]; omega

private theorem odd_set_card_le_sub {S : Finset ℕ} {a b : ℕ}
    (h : ∀ q ∈ S, Odd q ∧ 2 * a ≤ q ∧ q < 2 * b) : S.card ≤ b - a := by
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn (s := S) (t := Finset.Ico a b) (fun q ↦ q / 2)
    (fun q hq ↦ by obtain ⟨ho, hlo, hhi⟩ := h q hq; have := Nat.odd_iff.mp ho; exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
    (fun q₁ h₁ q₂ h₂ heq ↦ by dsimp only at heq; have := Nat.odd_iff.mp (h q₁ h₁).1; have := Nat.odd_iff.mp (h q₂ h₂).1; omega)

/-- **[Block 1a — Universal Base-3 `3/4` Bound]**: `3 ^ (3 * ω(n)) ≤ 3 ^ 17 * (m / rad(m)) ^ 8`. -/
theorem three_pow_three_omega_le_K_pow_eight
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    3 ^ (3 * omega n) ≤ 3 ^ 17 * (m / radical m) ^ 8 := by
  obtain ⟨_, _, _, _, _, _, hK_dvd_n, _, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
  refine pow_three_omega_of_S4_subset (c := 0) hodd hperf hp hcop hn (by decide)
    (fun q hq ↦ (odd_prime_ge_three_tc hodd (Nat.prime_of_mem_primeFactors hq) (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hK_dvd_n)).2)
    _ (Finset.Subset.refl _) (by omega) fun q hq ↦ ?_
  rcases Finset.mem_filter.mp hq with ⟨hqm, hq3, _⟩
  obtain ⟨hq_odd, h3⟩ := odd_prime_ge_three_tc hodd (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm)
  exact le_trans (by norm_num : 3 ^ 9 ≤ 5 ^ 8) (Nat.pow_le_pow_left (by have := Nat.odd_iff.mp hq_odd; omega) 8)

/-- **[Block 1b — `n.minFac`-Base `3/4` Bound (`p₁ ≤ 7` and `p₁ ≤ 13`)]**:
`p₁ ≤ 7 → p₁ ^ (3 * ω(n)) ≤ p₁ ^ 18 * K ^ 8` and `p₁ ≤ 13 → p₁ ^ (3 * ω(n)) ≤ p₁ ^ 19 * K ^ 8`. -/
theorem minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    (n.minFac ≤ 7 → n.minFac ^ (3 * omega n) ≤ n.minFac ^ 18 * (m / radical m) ^ 8) ∧
    (n.minFac ≤ 13 → n.minFac ^ (3 * omega n) ≤ n.minFac ^ 19 * (m / radical m) ^ 8) := by
  obtain ⟨_, _, _, _, _, _, hK_dvd_n, _, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; set S₄ := n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4
  have hmf_p : n.minFac.Prime := Nat.minFac_prime (one_lt_of_perfect_tc hperf).ne'
  obtain ⟨hmf_odd, hmf_ge3⟩ := odd_prime_ge_three_tc hodd hmf_p (Nat.minFac_dvd n)
  have hmf_le_K : ∀ q ∈ K.primeFactors, n.minFac ≤ q := fun q hq ↦
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hK_dvd_n)
  have hfilt : ∀ (a b c : ℕ) (S : Finset ℕ), n.minFac = a → a ^ 9 ≤ b ^ 8 → S ⊆ S₄ →
      S₄.card ≤ S.card + c → (∀ q ∈ S, q.Prime → Odd q → a ≤ q → b ≤ q) →
      n.minFac ^ (3 * omega n) ≤ n.minFac ^ (17 + c) * K ^ 8 := fun a b c S ha hpow hsub hcard hgap ↦
    pow_three_omega_of_S4_subset hodd hperf hp hcop hn hmf_p.pos hmf_le_K S hsub hcard fun q hq ↦ by
      have hqm := (Finset.mem_filter.mp (hsub hq)).1; have hqp := Nat.prime_of_mem_primeFactors hqm
      have hle := ha ▸ Nat.minFac_le_of_dvd hqp.two_le (Nat.dvd_of_mem_primeFactors hqm)
      rw [ha]; exact le_trans hpow (Nat.pow_le_pow_left (hgap q hq hqp (odd_prime_ge_three_tc hodd hqp (Nat.dvd_of_mem_primeFactors hqm)).1 hle) 8)
  have hle7 : n.minFac ≤ 7 → n.minFac ^ (3 * omega n) ≤ n.minFac ^ 18 * K ^ 8 := fun h7 ↦ by
    rcases (show n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 by have := Nat.odd_iff.mp hmf_odd; omega) with h3 | h5 | h7eq
    · rw [h3]; exact le_trans (three_pow_three_omega_le_K_pow_eight n p m hodd hperf hp hcop hn)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))
    · exact hfilt 5 7 1 (S₄.erase 5) h5 (by norm_num) (Finset.erase_subset _ _) (card_le_erase_add_one S₄ 5)
        fun q hq _ ho _ ↦ by have := (Finset.mem_erase.mp hq).1; have := Nat.odd_iff.mp ho; omega
    · exact hfilt 7 11 1 (S₄.erase 7) h7eq (by norm_num) (Finset.erase_subset _ _) (card_le_erase_add_one S₄ 7)
        fun q hq hqp ho _ ↦ by have := (Finset.mem_erase.mp hq).1; have := Nat.odd_iff.mp ho; have : q ≠ 9 := fun h ↦ absurd (h ▸ hqp) (by decide); omega
  refine ⟨hle7, fun h13 ↦ ?_⟩
  by_cases h7 : n.minFac ≤ 7
  · exact le_trans (hle7 h7) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hmf_p.pos (by decide)))
  · have : n.minFac ≠ 9 := fun h ↦ absurd (h ▸ hmf_p) (by decide)
    have h2 : ∀ a e b, n.minFac = a → a ^ 9 ≤ b ^ 8 → (∀ q, q.Prime → Odd q → a ≤ q → q ≠ a → q ≠ e → b ≤ q) →
        n.minFac ^ (3 * omega n) ≤ n.minFac ^ 19 * K ^ 8 := fun a e b ha hp2 hgap ↦
      hfilt a b 2 ((S₄.erase a).erase e) ha hp2 (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        (by have := card_le_erase_add_one S₄ a; have := card_le_erase_add_one (S₄.erase a) e; omega) fun q hq hqp ho hle ↦
        hgap q hqp ho hle (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Finset.mem_erase.mp hq).1
    rcases (show n.minFac = 11 ∨ n.minFac = 13 by have := Nat.odd_iff.mp hmf_odd; omega) with h11 | h13eq
    · exact h2 11 13 17 h11 (by norm_num) fun q hqp ho _ _ _ ↦ by have := Nat.odd_iff.mp ho; have : q ≠ 15 := fun h ↦ absurd (h ▸ hqp) (by decide); omega
    · exact h2 13 17 19 h13eq (by norm_num) fun q hqp ho _ _ _ ↦ by have := Nat.odd_iff.mp ho; have : q ≠ 15 := fun h ↦ absurd (h ▸ hqp) (by decide); omega

/-- **[Block 1c — Universal `20/29` Bound]**:
`n.minFac ^ (20 * ω(n)) ≤ n.minFac ^ 113 * (m / rad(m)) ^ 58` (couples `3 ∣ n` + `kuhnel_omega_ge_six`
with `3 ∤ n` `78/29`). -/
theorem minFac_pow_twenty_omega_le_K_pow_58_universal
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    n.minFac ^ (20 * omega n) ≤ n.minFac ^ 113 * (m / radical m) ^ 58 := by
  obtain ⟨_, hK_pos, _, _, _, _, hK_dvd_n, hbo_n, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; have hmf_p : n.minFac.Prime := Nat.minFac_prime (one_lt_of_perfect_tc hperf).ne'
  by_cases h3 : 3 ∣ n
  · have hmf_eq3 : n.minFac = 3 := by have := (odd_prime_ge_three_tc hodd hmf_p (Nat.minFac_dvd n)).2; have := Nat.minFac_le_of_dvd (by decide) h3; omega
    rw [hmf_eq3]; have hω6 := kuhnel_omega_ge_six n hodd hperf
    have hbase := three_pow_three_omega_le_K_pow_eight n p m hodd hperf hp hcop hn
    have hpow4 : (3 ^ (20 * omega n)) ^ 4 * 3 ^ 493 ≤ (3 ^ 113 * K ^ 58) ^ 4 * 3 ^ 493 := calc
      _ = 3 ^ (80 * omega n + 493) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 3 ^ (87 * omega n + 452) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3 ^ (3 * omega n)) ^ 29 * 3 ^ 452 := by rw [pow_add, ← pow_mul]; congr 2; ring
      _ ≤ (3 ^ 17 * K ^ 8) ^ 29 * 3 ^ 452 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 29)
      _ = (3 ^ 113 * K ^ 58) ^ 4 * 3 ^ 493 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_right_comm _ (K ^ _), mul_right_comm _ (K ^ _), ← pow_add, ← pow_add]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _) (Nat.le_of_mul_le_mul_right hpow4 (pow_pos (by decide : 0 < 3) 493))
  · have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hperf h3
    calc n.minFac ^ (20 * omega n) ≤ n.minFac ^ (113 + (58 * bigOmega K + 0 * (∅ : Finset ℕ).card)) :=
          Nat.pow_le_pow_right hmf_p.pos (by simp only [Finset.card_empty, mul_zero, add_zero]; omega)
      _ = n.minFac ^ 113 * n.minFac ^ (58 * bigOmega K + 0 * (∅ : Finset ℕ).card) := pow_add _ _ _
      _ ≤ n.minFac ^ 113 * K ^ 58 := Nat.mul_le_mul_left _ (pow_weighted_bigOmega_le_K_pow hK_pos.ne'
          (Finset.empty_subset _) (fun q hq ↦ Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
            (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hK_dvd_n)) (fun _ hq ↦ absurd hq (Finset.notMem_empty _)))

/-- **[Block 1d — `3 ∤ n` Exponent-`3.000` Bound]**:
`3 ^ (3 * ω(n)) ≤ 3 ^ 482 * K ^ 2`, and `∀ B, p₁ ^ 9 ≤ B ^ 2 → p₁ ^ (3 * ω(n)) ≤ p₁ ^ (7 * (B / 2) + 6) * K ^ 2`. -/
theorem not_three_dvd_cube_omega_le_K_sq
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    3 ^ (3 * omega n) ≤ 3 ^ 482 * (m / radical m) ^ 2 ∧
    ∀ B : ℕ, n.minFac ^ 9 ≤ B ^ 2 → n.minFac ^ (3 * omega n) ≤ n.minFac ^ (7 * (B / 2) + 6) * (m / radical m) ^ 2 := by
  obtain ⟨_, hK_pos, _, _, _, _, hK_dvd_n, hbo_n, hK_pf⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; have h5 := odd_perfect_not_three_dvd_bigOmega_ge_5_kbig n hperf hodd hnot3
  rw [← bigOmega_eq_sum_fact_tc hperf.2.ne', ← hK_pf] at h5; change 5 * omega n ≤ bigOmega n + 7 * K.primeFactors.card + 7 at h5
  have hbase : ∀ a B M : ℕ, 0 < a → a ^ 9 ≤ B ^ 2 → (∀ q ∈ K.primeFactors, a ≤ q) →
      (K.primeFactors.filter fun q ↦ q < B).card ≤ M → a ^ (3 * omega n) ≤ a ^ (7 * M + 6) * K ^ 2 := fun a B M ha ha9 ha_le hlo ↦ by
    set Shi := K.primeFactors.filter fun q ↦ B ≤ q
    have hsplit : Shi.card + (K.primeFactors.filter fun q ↦ q < B).card = K.primeFactors.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := K.primeFactors) (p := fun q ↦ B ≤ q)
      rwa [show (K.primeFactors.filter fun q ↦ ¬ (B ≤ q)) = K.primeFactors.filter fun q ↦ q < B by ext q; simp only [Finset.mem_filter, not_le]] at h1
    calc a ^ (3 * omega n) ≤ a ^ ((7 * M + 6) + (2 * bigOmega K + 7 * Shi.card)) := Nat.pow_le_pow_right ha (by omega)
      _ = a ^ (7 * M + 6) * a ^ (2 * bigOmega K + 7 * Shi.card) := pow_add _ _ _
      _ ≤ a ^ (7 * M + 6) * K ^ 2 := Nat.mul_le_mul_left _ (pow_weighted_bigOmega_le_K_pow hK_pos.ne'
          (Finset.filter_subset _ _) ha_le fun q hq ↦ le_trans ha9 (Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2 2))
  have hodd_K : ∀ q ∈ K.primeFactors, Odd q ∧ 5 ≤ q := fun q hq ↦ by
    have hd := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hK_dvd_n
    obtain ⟨ho, _⟩ := odd_prime_ge_three_tc hodd (Nat.prime_of_mem_primeFactors hq) hd
    have : q ≠ 3 := fun h ↦ hnot3 (h ▸ hd); exact ⟨ho, by have := Nat.odd_iff.mp ho; omega⟩
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rw [show (482 : ℕ) = 7 * 68 + 6 from rfl]
    refine hbase 3 141 68 (by decide) (by norm_num) (fun q hq ↦ by have := (hodd_K q hq).2; omega)
      (odd_set_card_le_sub (a := 2) (b := 70) fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqK, hlt⟩; obtain ⟨ho, h5⟩ := hodd_K q hqK; have := Nat.odd_iff.mp ho; exact ⟨ho, by omega, by omega⟩)
  · have hmf_p : n.minFac.Prime := Nat.minFac_prime (one_lt_of_perfect_tc hperf).ne'
    refine hbase n.minFac B (B / 2) hmf_p.pos hB
      (fun q hq ↦ Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hK_dvd_n))
      (by simpa only [Nat.sub_zero] using odd_set_card_le_sub (a := 0) (b := B / 2) (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqK, hlt⟩; obtain ⟨ho, _⟩ := hodd_K q hqK; have := Nat.odd_iff.mp ho; exact ⟨ho, by omega, by omega⟩))

/-! ### Block 2 — High-`ω` Exact Tier C Records (`(radical n) ^ 2 < n`, ALL `α % 4 = 1`) -/

private theorem radical_sq_lt_self_of_alpha_ge_five_tc {n p α m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα5 : 5 ≤ α) (hn : n = p ^ α * m ^ 2) : (radical n) ^ 2 < n := by
  obtain ⟨hm_pos, _, _, _, hrad_eq⟩ := euler_pf_rad_tc hperf hp hcop (by omega) hn
  have hp2_lt : p ^ 2 < p ^ α := lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (by decide)) (Nat.pow_le_pow_right hp.pos hα5)
  calc (radical n) ^ 2 = p ^ 2 * (radical m) ^ 2 := by rw [hrad_eq]; ring
    _ ≤ p ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1) 2)
    _ < p ^ α * m ^ 2 := Nat.mul_lt_mul_of_pos_right hp2_lt (pow_pos hm_pos 2)
    _ = n := hn.symm

private theorem radical_sq_lt_self_of_K_pow_bound
    {n p α m a c t C : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hK_bd : n = p * m ^ 2 → a ^ (c * omega n) ≤ a ^ C * (m / radical m) ^ (2 * t))
    (hlt : p ^ t * a ^ C < a ^ (c * omega n)) : (radical n) ^ 2 < n := by
  rcases (show α = 1 ∨ 5 ≤ α by omega) with rfl | hα5
  · rw [pow_one] at hn; obtain ⟨_, _, _, _, _, hK_id, _, _, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
    set K := m / radical m
    have hmul : p ^ t * a ^ C < (K ^ 2) ^ t * a ^ C := calc
      p ^ t * a ^ C < a ^ (c * omega n) := hlt
      _ ≤ a ^ C * K ^ (2 * t) := hK_bd hn
      _ = (K ^ 2) ^ t * a ^ C := by rw [pow_mul]; ring
    have hp_lt := lt_of_pow_lt_pow_left₀ t (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_right hmul)
    exact Nat.lt_of_mul_lt_mul_left (a := K ^ 2) (by rw [hK_id]; exact Nat.mul_lt_mul_of_pos_right hp_lt hperf.2)
  · exact radical_sq_lt_self_of_alpha_ge_five_tc hperf hp hcop hα5 hn

/-- **[Block 2 — Unconditional High-`ω` Exact Tier C Records (ALL `α % 4 = 1`)]**:
Global `20/29` (non-subtractive & subtractive), base-3 `3/4`, `p₁ ≤ 7` / `p₁ ≤ 13` `3/4`,
and `¬ (3 ∣ n)` `3.000` (base 3 & general threshold `B`). -/
theorem odd_perfect_radical_sq_lt_self_sharp_high_omega
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (p α m : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2) :
    (p ^ 29 * n.minFac ^ 113 < n.minFac ^ (20 * omega n) → (radical n) ^ 2 < n) ∧
    (p ^ 29 < n.minFac ^ (20 * omega n - 113) → (radical n) ^ 2 < n) ∧
    (p ^ 4 * 3 ^ 17 < 3 ^ (3 * omega n) → (radical n) ^ 2 < n) ∧
    (n.minFac ≤ 7 → p ^ 4 * n.minFac ^ 18 < n.minFac ^ (3 * omega n) → (radical n) ^ 2 < n) ∧
    (n.minFac ≤ 13 → p ^ 4 * n.minFac ^ 19 < n.minFac ^ (3 * omega n) → (radical n) ^ 2 < n) ∧
    (¬ (3 ∣ n) → p * 3 ^ 482 < 3 ^ (3 * omega n) → (radical n) ^ 2 < n) ∧
    (¬ (3 ∣ n) → ∀ B : ℕ, n.minFac ^ 9 ≤ B ^ 2 → p * n.minFac ^ (7 * (B / 2) + 6) < n.minFac ^ (3 * omega n) → (radical n) ^ 2 < n) := by
  have h20 : p ^ 29 * n.minFac ^ 113 < n.minFac ^ (20 * omega n) → (radical n) ^ 2 < n :=
    radical_sq_lt_self_of_K_pow_bound hperf hp hcop hα hn (minFac_pow_twenty_omega_le_K_pow_58_universal n p m hodd hperf hp hcop)
  have h20_sub : p ^ 29 < n.minFac ^ (20 * omega n - 113) → (radical n) ^ 2 < n := fun hlt ↦ by
    have hmf_pos := (Nat.minFac_prime (one_lt_of_perfect_tc hperf).ne').pos
    have hge113 : 113 ≤ 20 * omega n := by
      by_contra h; rw [show 20 * omega n - 113 = 0 by omega, pow_zero] at hlt; have := Nat.one_le_pow 29 p hp.pos; omega
    exact h20 (calc p ^ 29 * n.minFac ^ 113 < n.minFac ^ (20 * omega n - 113) * n.minFac ^ 113 :=
        Nat.mul_lt_mul_of_pos_right hlt (pow_pos hmf_pos 113)
      _ = n.minFac ^ (20 * omega n) := by rw [← pow_add, Nat.sub_add_cancel hge113])
  exact ⟨h20, h20_sub,
    radical_sq_lt_self_of_K_pow_bound hperf hp hcop hα hn (three_pow_three_omega_le_K_pow_eight n p m hodd hperf hp hcop),
    fun h7 ↦ radical_sq_lt_self_of_K_pow_bound hperf hp hcop hα hn fun hn1 ↦ (minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen n p m hodd hperf hp hcop hn1).1 h7,
    fun h13 ↦ radical_sq_lt_self_of_K_pow_bound hperf hp hcop hα hn fun hn1 ↦ (minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen n p m hodd hperf hp hcop hn1).2 h13,
    fun hnot3 hlt ↦ radical_sq_lt_self_of_K_pow_bound (t := 1) hperf hp hcop hα hn
      (fun hn1 ↦ (not_three_dvd_cube_omega_le_K_sq n p m hodd hperf hnot3 hp hcop hn1).1) (by simpa only [pow_one] using hlt),
    fun hnot3 B hB hlt ↦ radical_sq_lt_self_of_K_pow_bound (t := 1) hperf hp hcop hα hn
      (fun hn1 ↦ (not_three_dvd_cube_omega_le_K_sq n p m hodd hperf hnot3 hp hcop hn1).2 B hB) (by simpa only [pow_one] using hlt)⟩

/-! ### Block 3 — Sharp Exact Tier C Product Pinch (Beats All Existing `13/19` Inequalities) -/

private theorem le_nthLargestPrimeFactor_one_tc {m q : ℕ} (hq : q ∈ m.primeFactors) :
    q ≤ nthLargestPrimeFactor m 1 := by
  unfold nthLargestPrimeFactor; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : m.primeFactors.sort (· ≥ ·) with
  | nil => have hlen := Finset.length_sort (s := m.primeFactors) (r := (· ≥ ·)); rw [hL, List.length_nil] at hlen; exact absurd hlen.symm (Finset.Nonempty.card_pos ⟨q, hq⟩).ne'
  | cons a rest =>
    simp only [List.getD_cons_zero]
    rcases List.mem_cons.mp (hL ▸ (Finset.mem_sort (s := m.primeFactors) (r := (· ≥ ·))).mpr hq) with rfl | hrest
    · exact le_rfl
    · exact (List.pairwise_cons.mp (hL ▸ Finset.pairwise_sort m.primeFactors (· ≥ ·))).1 q hrest

private theorem tier_C_pinch_core
    {n p m a c t C' : ℕ} {A : ℝ} (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hK2 : (m / radical m) ^ 2 ≤ p) (hprod : n ≤ p ^ 2 * (nthLargestPrimeFactor m 1) ^ (2 * omega m))
    (hP1m : nthLargestPrimeFactor m 1 ∈ m.primeFactors) (ha : 1 < a) (hc : 0 < c) (ht : 0 < t)
    (hA : ((C' + c : ℕ) : ℝ) ≤ 2 * (t : ℝ) * A) (hK_bd : a ^ (c * omega n) ≤ a ^ (C' + c) * (m / radical m) ^ (2 * t)) :
    a ^ (c * omega m) ≤ p ^ t * a ^ C' ∧
    (c : ℝ) * (omega m : ℝ) ≤ (t : ℝ) * (Real.log (p : ℝ) / Real.log (a : ℝ)) + (C' : ℝ) ∧
    Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) + ((2 * (t : ℝ) / (c : ℝ)) * (Real.log (p : ℝ) / Real.log (a : ℝ)) +
      2 * (C' : ℝ) / (c : ℝ)) * Real.log (nthLargestPrimeFactor m 1 : ℝ) ∧
    (p = nthLargestPrimeFactor n 1 → Real.sqrt ((c : ℝ) / (2 * (t : ℝ)) * Real.log (n : ℝ) * Real.log (a : ℝ)) ≤
      Real.log (p : ℝ) + A * Real.log (a : ℝ)) := by
  obtain ⟨_, _, _, hpf, hom_eq, _, _, _, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; set P1m := nthLargestPrimeFactor m 1
  have hP1m_p := Nat.prime_of_mem_primeFactors hP1m; have ha_pos : 0 < a := by omega
  have hnat : a ^ (c * omega m) ≤ p ^ t * a ^ C' := Nat.le_of_mul_le_mul_right (calc
    a ^ (c * omega m) * a ^ c = a ^ (c * omega n) := by rw [← pow_add, hom_eq, mul_add, mul_one]
    _ ≤ a ^ (C' + c) * K ^ (2 * t) := hK_bd
    _ = (K ^ 2) ^ t * a ^ C' * a ^ c := by rw [pow_mul, pow_add]; ring
    _ ≤ (p ^ t * a ^ C') * a ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK2 t))) (pow_pos ha_pos c)
  set La := Real.log (a : ℝ); set Lp := Real.log (p : ℝ); set LP := Real.log (P1m : ℝ)
  have hLa : 0 < La := Real.log_pos (by exact_mod_cast ha); have hLp : 0 < Lp := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hLP : 0 < LP := Real.log_pos (by exact_mod_cast hP1m_p.one_lt)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set M : ℝ := (2 * (t : ℝ) / (c : ℝ)) * (Lp / La) + 2 * (C' : ℝ) / (c : ℝ)
  have hreal_om : (c : ℝ) * (omega m : ℝ) ≤ (t : ℝ) * (Lp / La) + (C' : ℝ) := by
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast ha_pos) _) (show ((a : ℝ) ^ (c * omega m)) ≤ (p : ℝ) ^ t * (a : ℝ) ^ C' by exact_mod_cast hnat)
    rw [Real.log_mul (pow_ne_zero t (by exact_mod_cast hp.ne_zero)) (pow_ne_zero C' (by exact_mod_cast ha_pos.ne')),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; refine le_of_mul_le_mul_right ?_ hLa
    have : ((t : ℝ) * (Lp / La) + (C' : ℝ)) * La = (t : ℝ) * Lp + (C' : ℝ) * La := by field_simp
    linarith
  have h2om : (2 : ℝ) * (omega m : ℝ) ≤ M := by
    refine le_of_mul_le_mul_left ?_ hc_pos
    have : (c : ℝ) * M = 2 * ((t : ℝ) * (Lp / La) + (C' : ℝ)) := by dsimp only [M]; field_simp
    linarith
  have hlog_n : Real.log (n : ℝ) ≤ 2 * Lp + M * LP := by
    have hlog := Real.log_le_log (by exact_mod_cast hperf.2) (show (n : ℝ) ≤ (p : ℝ) ^ 2 * (P1m : ℝ) ^ (2 * omega m) by exact_mod_cast hprod)
    rw [Real.log_mul (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) (pow_ne_zero _ (by exact_mod_cast hP1m_p.ne_zero)), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith [mul_le_mul_of_nonneg_right h2om hLP.le]
  refine ⟨hnat, hreal_om, hlog_n, fun hp_eq ↦ ?_⟩
  have hLP_le : LP ≤ Lp := Real.log_le_log (by exact_mod_cast hP1m_p.pos)
    (by exact_mod_cast (hp_eq ▸ le_nthLargestPrimeFactor_one_tc (hpf ▸ Finset.mem_insert_of_mem hP1m)))
  have hlog_p : Real.log (n : ℝ) ≤ 2 * Lp + M * Lp := le_trans hlog_n (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLP_le (by dsimp only [M]; positivity)))
  have hmul := mul_le_mul_of_nonneg_right hlog_p (show 0 ≤ (c : ℝ) / (2 * (t : ℝ)) * La by positivity)
  have hrhs_eq : (2 * Lp + M * Lp) * ((c : ℝ) / (2 * (t : ℝ)) * La) = Lp ^ 2 + (((C' + c : ℕ) : ℝ) / (t : ℝ)) * (Lp * La) := by
    dsimp only [M]; push_cast; field_simp; ring
  have hA_nn : 0 ≤ A := by have : (0 : ℝ) ≤ ((C' + c : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hCt_le : ((C' + c : ℕ) : ℝ) / (t : ℝ) ≤ 2 * A := (div_le_iff₀ ht_pos).mpr (by linarith)
  have h1 : (c : ℝ) / (2 * (t : ℝ)) * Real.log (n : ℝ) * La ≤ Lp ^ 2 + (((C' + c : ℕ) : ℝ) / (t : ℝ)) * (Lp * La) := by linarith [hmul, hrhs_eq]
  have h2 := mul_le_mul_of_nonneg_right hCt_le (mul_nonneg hLp.le hLa.le)
  exact Real.sqrt_le_iff.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (A * La)]⟩

/-- **[Block 3 — Sharp Exact Tier C Product Pinch]**:
Under `n ≤ (radical n) ^ 2`, beats all existing `13/19` inequalities (`20/29` with `2 log p₁`),
plus base-3 `3/4` (`9/4`), `p₁ ≤ 7` (`9/4`), `p₁ ≤ 13` (`19/8`), and `3 ∤ n` `3.000` (`241`). -/
theorem odd_perfect_tier_C_sharp_product_pinch
    (n p α m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hfail : n ≤ (radical n) ^ 2) :
    α = 1 ∧ n ≤ p ^ 2 * (nthLargestPrimeFactor m 1) ^ (2 * omega m) ∧
    (n.minFac ^ (20 * omega m) ≤ p ^ 29 * n.minFac ^ 93 ∧
     (20 : ℝ) * (omega m : ℝ) ≤ 29 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 93 ∧
     Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) + ((29 : ℝ) / 10 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 93 / 10) * Real.log (nthLargestPrimeFactor m 1 : ℝ) ∧
     (p = nthLargestPrimeFactor n 1 → Real.sqrt ((10 : ℝ) / 29 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤ Real.log (p : ℝ) + 2 * Real.log (n.minFac : ℝ))) ∧
    (3 ^ (3 * omega m) ≤ p ^ 4 * 3 ^ 14 ∧
     (p = nthLargestPrimeFactor n 1 → Real.sqrt ((3 : ℝ) / 8 * Real.log (n : ℝ) * Real.log (3 : ℝ)) ≤ Real.log (p : ℝ) + (9 : ℝ) / 4 * Real.log (3 : ℝ))) ∧
    (n.minFac ≤ 7 → n.minFac ^ (3 * omega m) ≤ p ^ 4 * n.minFac ^ 15 ∧
      (p = nthLargestPrimeFactor n 1 → Real.sqrt ((3 : ℝ) / 8 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤ Real.log (p : ℝ) + (9 : ℝ) / 4 * Real.log (n.minFac : ℝ))) ∧
    (n.minFac ≤ 13 → n.minFac ^ (3 * omega m) ≤ p ^ 4 * n.minFac ^ 16 ∧
      (p = nthLargestPrimeFactor n 1 → Real.sqrt ((3 : ℝ) / 8 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤ Real.log (p : ℝ) + (19 : ℝ) / 8 * Real.log (n.minFac : ℝ))) ∧
    (¬ (3 ∣ n) → 3 ^ (3 * omega m) ≤ p * 3 ^ 479 ∧
      (p = nthLargestPrimeFactor n 1 → Real.sqrt ((3 : ℝ) / 2 * Real.log (n : ℝ) * Real.log (3 : ℝ)) ≤ Real.log (p : ℝ) + 241 * Real.log (3 : ℝ))) := by
  have hα1 : α = 1 := by by_contra hne1; have := radical_sq_lt_self_of_alpha_ge_five_tc hperf hp hcop (by omega) hn; omega
  subst hα1; rw [pow_one] at hn
  obtain ⟨hm_pos, _, hKm, _, _, hK_id, _, _, _⟩ := euler_alpha_one_K_core hperf hp hcop hn
  set K := m / radical m; set P1m := nthLargestPrimeFactor m 1
  have hK2 : K ^ 2 ≤ p := Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left _ hfail) hK_id.le) hperf.2
  have hm_gt1 : 1 < m := by
    by_contra hle; have hm1 : m = 1 := by omega
    exact perfect_not_prime_pow hperf (by rw [hn, hm1, one_pow, mul_one]; exact hp.isPrimePow)
  have hP1m : P1m ∈ m.primeFactors := Assumptions.Proofs.nthLargestPrimeFactor_one_mem_primeFactors
    ⟨m.minFac, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩⟩
  have hrad_m : radical m ≤ P1m ^ omega m := by
    unfold radical omega; calc ∏ q ∈ m.primeFactors, q ≤ ∏ _q ∈ m.primeFactors, P1m := Finset.prod_le_prod fun q hq ↦ le_nthLargestPrimeFactor_one_tc hq
      _ = P1m ^ m.primeFactors.card := Finset.prod_const P1m
  have hprod : n ≤ p ^ 2 * P1m ^ (2 * omega m) := calc
    n = p * (K * radical m) ^ 2 := by rw [hn, hKm]
    _ = p * K ^ 2 * (radical m) ^ 2 := by ring
    _ ≤ p * p * (P1m ^ omega m) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left p hK2) (Nat.pow_le_pow_left hrad_m 2)
    _ = p ^ 2 * P1m ^ (2 * omega m) := by rw [← pow_mul, mul_comm (omega m) 2]; ring
  have hmf1 : 1 < n.minFac := (Nat.minFac_prime (one_lt_of_perfect_tc hperf).ne').one_lt
  let core := fun a c t C' A ↦ tier_C_pinch_core (a := a) (c := c) (t := t) (C' := C') (A := A) hperf hp hcop hn hK2 hprod hP1m
  have h20 := core n.minFac 20 29 93 2 hmf1 (by decide) (by decide) (by norm_num) (minFac_pow_twenty_omega_le_K_pow_58_universal n p m hodd hperf hp hcop hn)
  have h3 := core 3 3 4 14 (9 / 4) (by decide) (by decide) (by decide) (by norm_num) (three_pow_three_omega_le_K_pow_eight n p m hodd hperf hp hcop hn)
  refine ⟨rfl, hprod,
    ⟨h20.1, by norm_num at h20; exact h20.2.1, by norm_num at h20; exact h20.2.2.1, fun h ↦ by norm_num at h20; exact h20.2.2.2 h⟩,
    ⟨h3.1, fun h ↦ by norm_num at h3; exact h3.2.2.2 h⟩, fun h7 ↦ ?_, fun h13 ↦ ?_, fun hnot3 ↦ ?_⟩
  · have hb := core n.minFac 3 4 15 (9 / 4) hmf1 (by decide) (by decide) (by norm_num) ((minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen n p m hodd hperf hp hcop hn).1 h7)
    exact ⟨hb.1, fun h ↦ by norm_num at hb; exact hb.2.2.2 h⟩
  · have hb := core n.minFac 3 4 16 (19 / 8) hmf1 (by decide) (by decide) (by norm_num) ((minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen n p m hodd hperf hp hcop hn).2 h13)
    exact ⟨hb.1, fun h ↦ by norm_num at hb; exact hb.2.2.2 h⟩
  · have hK482 := (not_three_dvd_cube_omega_le_K_sq n p m hodd hperf hnot3 hp hcop hn).1
    rw [show (482 : ℕ) = 479 + 3 from rfl] at hK482
    have hb := core 3 3 1 479 241 (by decide) (by decide) (by decide) (by norm_num) hK482
    exact ⟨by simpa only [pow_one] using hb.1, fun h ↦ by have := hb.2.2.2 h; norm_num at this; exact this⟩

/-! ### Block 4 — Anti-Spoof Filter on Descartes' Spoof `198585576189` -/

/-- **[Block 4 — Anti-Spoof Filter in `K`]**:
Descartes' spoof `N = 198585576189 = 61 * (3 * 7 * 11 * 13 * 19) ^ 2` (`ω = 6`, `K = 1`)
lies in `N ≤ (radical N) ^ 2` and strictly violates both exponential `K`-bounds
(`3 ^ 17 * 1 ^ 8 < 3 ^ 18` and `3 ^ 113 * 1 ^ 58 < 3 ^ 120`, with `¬ Nat.Perfect N`). -/
theorem descartesSpoof_tier_C_three_fourths_anti_spoof_filter :
    let N := descartesSpoofNat; let m := 3 * 7 * 11 * 13 * 19
    N = 198585576189 ∧ N = 61 * m ^ 2 ∧ N.minFac = 3 ∧ omega N = 6 ∧ m / radical m = 1 ∧
    N ≤ (radical N) ^ 2 ∧ 3 ^ 17 * (m / radical m) ^ 8 < 3 ^ (3 * omega N) ∧
    N.minFac ^ 113 * (m / radical m) ^ 58 < N.minFac ^ (20 * omega N) ∧ ¬ Nat.Perfect N := by
  dsimp only; set N := descartesSpoofNat; set m := 3 * 7 * 11 * 13 * 19
  have hNeq : N = 198585576189 := descartesSpoofNat_eq
  have hodd_N : Odd N := by rw [hNeq]; exact ⟨99292788094, by norm_num⟩
  have hmf_N : N.minFac = 3 := by
    have h3 : 3 ∣ N := ⟨3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61, by unfold N descartesSpoofNat; ring⟩
    have := (odd_prime_ge_three_tc hodd_N (Nat.minFac_prime (by rw [hNeq]; omega)) (Nat.minFac_dvd N)).2
    have := Nat.minFac_le_of_dvd (by decide) h3; omega
  have hω_N : omega N = 6 := descartesSpoofNat_invariants.1
  have hK1 : m / radical m = 1 := by
    have hm_pf : m.primeFactors = {3, 7, 11, 13, 19} := by
      dsimp only [m]
      rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
        (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 7).primeFactors,
        (by decide : Nat.Prime 11).primeFactors, (by decide : Nat.Prime 13).primeFactors, (by decide : Nat.Prime 19).primeFactors]; decide
    have hrm : radical m = m := by unfold radical; rw [hm_pf]; norm_num [m]
    rw [hrm, Nat.div_self (by norm_num [m])]
  have hrad_N : radical N = 3480477 := by unfold radical; rw [descartesSpoofNat_primeFactors]; norm_num
  refine ⟨hNeq, by unfold N descartesSpoofNat m; ring, hmf_N, hω_N, hK1, by rw [hrad_N, hNeq]; norm_num,
    ?_, ?_, fun hperf ↦ descartesSpoof_violates_11_4 (odd_perfect_bigOmega_ge_11_4_minus_n4 N hperf hodd_N)⟩
  · rw [hK1, hω_N, one_pow, mul_one]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  · rw [hmf_N, hK1, hω_N, one_pow, mul_one]; exact Nat.pow_lt_pow_right (by decide) (by decide)

end Strategy.Proofs
