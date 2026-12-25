module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Strategy.Proofs.SigmaIncidence
public import Strategy.Proofs.AlphaGeFiveStructure

/-!
# Euler support (`α ≥ 5`) and Fermat-prime flux law

* `exists_odd_val_sigma_euler_of_alpha_ge_five` (A1): if `5 ≤ α`, some odd prime `r ≠ p` dividing `n`
  has odd valuation in `σ(p ^ α)` (derived from `alpha_ge_five_s_arith_structure`, i.e.
  Ljunggren's theorem).
* `fermat_flux_law` (C2): for a Fermat prime `F = 2 ^ k + 1`, the exact valuation of `n` at `F`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped ArithmeticFunction.sigma

/-- `n ≠ 0` from the Euler parametrization. -/
theorem euler_n_ne_zero {n : ℕ} (P : OddPerfectParams n) : n ≠ 0 := by
  have hn := P.hn_eq
  have hs := P.hs_pos
  have hu := P.hu_pos
  have hv := P.hv_pos
  have hp := P.hp_prime.pos
  have hpos : 0 < P.p ^ P.α * (P.s * P.u * P.v) ^ 2 := by positivity
  omega

/-- **A1**: for `5 ≤ α`, some odd prime `r ≠ p` dividing `m` (hence `n`) has an odd
valuation in `σ(p ^ α)`. -/
theorem exists_odd_val_sigma_euler_of_alpha_ge_five (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ P.p ∧ r ∈ P.m.primeFactors ∧ r ∈ n.primeFactors ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization r) := by
  obtain ⟨hs1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hq⟩ :=
    alpha_ge_five_s_arith_structure n hodd hperf P hα5
  have hs0 : P.s ≠ 0 := P.hs_pos.ne'
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd hs1
  have hrmem : r ∈ P.s.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrs, hs0⟩
  obtain ⟨-, hrodd, -, hrp, hrm, -, hrval, -⟩ := hq r hrmem
  refine ⟨r, hr, ?_, hrp, hrm, ?_, hrval⟩
  · rintro rfl
    exact (Nat.not_even_iff_odd.mpr hrodd) even_two
  · have hrm' := (Nat.mem_primeFactors.mp hrm).2.1
    have hdvd : r ∣ P.p ^ P.α * P.m ^ 2 :=
      Dvd.dvd.mul_left (dvd_pow hrm' two_ne_zero) _
    rw [← P.hn_eq] at hdvd
    exact Nat.mem_primeFactors.mpr ⟨hr, hdvd, euler_n_ne_zero P⟩


/-! ### C2 — local valuations of `σ(q ^ a)` at a Fermat prime -/

/-- `σ₁(q^a) * (q - 1) = q^(a+1) - 1`. -/
private theorem sigma_mul_pred {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) * (q - 1) = q ^ (a + 1) - 1 := by
  have h1 : 1 ≤ q ^ (a + 1) := Nat.one_le_pow _ _ hq.pos
  have hq1 : 1 ≤ q := hq.one_le
  have := geom_sum_mul (q : ℤ) (a + 1)
  rw [sigma_one_apply_prime_pow hq]
  zify [h1, hq1]
  rw [← this]

private theorem sigma_pos' {q : ℕ} (hq : q.Prime) (a : ℕ) : σ 1 (q ^ a) ≠ 0 :=
  (sigma_pos _ _ (pow_ne_zero _ hq.ne_zero)).ne'

/-- Lifting the exponent, in `factorization` form, for `y = 1`. -/
private theorem lte_fact {F x N : ℕ} (hF : F.Prime) (hF2 : F ≠ 2) (hx : 1 < x)
    (hdvd : F ∣ x - 1) (hnd : ¬ F ∣ x) (hN : N ≠ 0) :
    (x ^ N - 1).factorization F = (x - 1).factorization F + N.factorization F := by
  have := Fact.mk hF
  have hodd : Odd F := hF.odd_of_ne_two hF2
  have h := Nat.multiplicity_pow_sub_pow hodd hx hdvd hnd hN
  rw [one_pow] at h
  rw [Nat.factorization_def _ hF, Nat.factorization_def _ hF, Nat.factorization_def _ hF]
  exact h

/-- `q ≡ 1 [F]` ⇒ `v_F σ(q^a) = v_F(a+1)`. -/
theorem val_sigma_of_mod_one {F q a : ℕ} (hF : F.Prime) (hF2 : F ≠ 2) (hq : q.Prime)
    (hqF : q % F = 1) : (σ 1 (q ^ a)).factorization F = (a + 1).factorization F := by
  have hF1 : 1 < F := hF.one_lt
  have hdvd : F ∣ q - 1 := by
    have h1 : 1 ≡ q [MOD F] := by
      unfold Nat.ModEq
      rw [hqF, Nat.mod_eq_of_lt hF1]
    exact (Nat.modEq_iff_dvd' hq.one_le).1 h1
  have hnd : ¬ F ∣ q := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hq2 : 1 < q := hq.one_lt
  have hlte := lte_fact (N := a + 1) hF hF2 hq2 hdvd hnd (Nat.succ_ne_zero a)
  have hmul := sigma_mul_pred hq a
  have hq10 : q - 1 ≠ 0 := by omega
  have h : (σ 1 (q ^ a) * (q - 1)).factorization F = (q ^ (a + 1) - 1).factorization F := by
    rw [hmul]
  rw [Nat.factorization_mul (sigma_pos' hq a) hq10, add_apply, hlte] at h
  omega


/-- `F ∣ p + 1` from `p % F = F - 1` (for `F ≥ 2`). -/
private theorem dvd_succ_of_mod_eq {F p : ℕ} (hF : 1 < F) (h : p % F = F - 1) : F ∣ p + 1 := by
  have h1 : (p + 1) % F = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hF]
    have : F - 1 + 1 = F := by omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

/-- `p % F = F - 1` from `F ∣ p + 1` (for `F ≥ 2`). -/
private theorem mod_eq_of_dvd_succ {F p : ℕ} (hF : 1 < F) (h : F ∣ p + 1) : p % F = F - 1 := by
  obtain ⟨t, ht⟩ := h
  have ht0 : t ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have hp : p = F * t' + (F - 1) := by
    rw [Nat.mul_succ] at ht
    omega
  rw [hp, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- **V2**: `p ≡ -1 [F]`, `α` odd ⇒ `v_F σ(p^α) = v_F(p+1) + v_F(α+1)`. -/
theorem val_sigma_of_mod_neg_one {F p α : ℕ} (hF : F.Prime) (hF2 : F ≠ 2) (hp : p.Prime)
    (hpF : p % F = F - 1) (hα : Odd α) :
    (σ 1 (p ^ α)).factorization F = (p + 1).factorization F + (α + 1).factorization F := by
  have hF1 : 1 < F := hF.one_lt
  have hF3 : 3 ≤ F := by have := hF.two_le; omega
  obtain ⟨c, hc⟩ := hα
  have hdvd1 : F ∣ p + 1 := dvd_succ_of_mod_eq hF1 hpF
  have hp2 : 2 ≤ p := hp.two_le
  have hndvdp : ¬ F ∣ p := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hnd1 : ¬ F ∣ p - 1 := by
    intro h
    have h2 : F ∣ (p + 1) - (p - 1) := Nat.dvd_sub hdvd1 h
    have : (p + 1) - (p - 1) = 2 := by omega
    rw [this] at h2
    exact hF2 ((Nat.prime_dvd_prime_iff_eq hF Nat.prime_two).1 h2)
  have hfp1 : (p - 1).factorization F = 0 := Nat.factorization_eq_zero_of_not_dvd hnd1
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    zify [h1, hp.one_le]
    ring
  have hsqf : (p ^ 2 - 1).factorization F = (p + 1).factorization F := by
    rw [hsq, Nat.factorization_mul (by omega) (by omega), add_apply, hfp1, zero_add]
  have hdvd2 : F ∣ p ^ 2 - 1 := by rw [hsq]; exact Dvd.dvd.mul_left hdvd1 _
  have hnd2 : ¬ F ∣ p ^ 2 := fun h => hndvdp (hF.dvd_of_dvd_pow h)
  have hlt : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  have hlte := lte_fact (N := c + 1) hF hF2 hlt hdvd2 hnd2 (Nat.succ_ne_zero c)
  have hpow : (p ^ 2) ^ (c + 1) = p ^ (α + 1) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, hsqf] at hlte
  have hmul := sigma_mul_pred hp α
  have h : (σ 1 (p ^ α) * (p - 1)).factorization F = (p ^ (α + 1) - 1).factorization F := by
    rw [hmul]
  rw [Nat.factorization_mul (sigma_pos' hp α) (by omega), add_apply, hfp1, add_zero, hlte] at h
  have h2 : (α + 1).factorization F = (c + 1).factorization F := by
    have e : α + 1 = 2 * (c + 1) := by omega
    rw [e, Nat.factorization_mul two_ne_zero (Nat.succ_ne_zero c), add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply]
    simp [hF2]
  rw [h2]
  exact h

/-! ### Vanishing: `F ∣ σ(q ^ a)` forces `q ≡ ±1 [F]` for a Fermat prime `F` -/

private theorem zmod_sq_eq_one {F k N : ℕ} [Fact F.Prime] (hFk : F = 2 ^ k + 1)
    {x : ZMod F} (hx0 : x ≠ 0) (hN : x ^ N = 1) (h4 : ¬ 4 ∣ N) : x ^ 2 = 1 := by
  have hfer : x ^ (F - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hF1 : F - 1 = 2 ^ k := by rw [hFk, Nat.add_sub_cancel]
  rw [hF1] at hfer
  have hg : x ^ (Nat.gcd N (2 ^ k)) = 1 := pow_gcd_eq_one.mpr ⟨hN, hfer⟩
  have hgd : Nat.gcd N (2 ^ k) ∣ 2 ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hgd
  have hj2 : j ≤ 1 := by
    by_contra hj'
    have h4' : 4 ∣ 2 ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
      simpa using this
    rw [← hjeq] at h4'
    exact h4 (h4'.trans (Nat.gcd_dvd_left _ _))
  have hdvd2 : Nat.gcd N (2 ^ k) ∣ 2 := by
    rw [hjeq]
    interval_cases j <;> simp
  obtain ⟨t, ht⟩ := hdvd2
  rw [ht, pow_mul, hg, one_pow]

private theorem cast_eq_one_of_dvd_sigma {F k q a : ℕ} [Fact F.Prime] (hFk : F = 2 ^ k + 1)
    (hq : q.Prime) (h : F ∣ σ 1 (q ^ a)) (h4 : ¬ 4 ∣ a + 1) :
    (q : ZMod F) ^ 2 = 1 := by
  have h0 : ((σ 1 (q ^ a) : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [sigma_one_apply_prime_pow hq] at h0
  push_cast at h0
  have hN : (q : ZMod F) ^ (a + 1) = 1 := by
    have := geom_sum_mul (q : ZMod F) (a + 1)
    rw [h0, zero_mul] at this
    exact sub_eq_zero.1 this.symm
  have hx0 : (q : ZMod F) ≠ 0 := by
    intro hx
    rw [hx, zero_pow (Nat.succ_ne_zero a)] at hN
    exact zero_ne_one hN
  exact zmod_sq_eq_one hFk hx0 hN h4

private theorem mod_one_or_neg_of_sq {F q : ℕ} [Fact F.Prime] (hF1 : 1 < F)
    (h : (q : ZMod F) ^ 2 = 1) : q % F = 1 ∨ q % F = F - 1 := by
  have h2 : ((q : ZMod F) - 1) * ((q : ZMod F) + 1) = 0 := by
    have : ((q : ZMod F) - 1) * ((q : ZMod F) + 1) = (q : ZMod F) ^ 2 - 1 := by ring
    rw [this, h, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    have h4 : (q : ZMod F) = ((1 : ℕ) : ZMod F) := by
      rw [Nat.cast_one]
      exact sub_eq_zero.1 h3
    have := (ZMod.natCast_eq_natCast_iff' q 1 F).1 h4
    rw [this, Nat.mod_eq_of_lt hF1]
  · right
    have h4 : ((q + 1 : ℕ) : ZMod F) = 0 := by
      push_cast
      exact h3
    exact mod_eq_of_dvd_succ hF1 ((ZMod.natCast_eq_zero_iff _ _).1 h4)

private theorem alt_sum_odd {R : Type*} [CommRing R] (c : ℕ) :
    ∑ i ∈ range (2 * c + 1), (-1 : R) ^ i = 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * (c + 1) + 1 = (2 * c + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp [pow_succ, pow_mul]

/-- For a Fermat prime `F` and `a` even, `F ∣ σ(q^a)` forces `q ≡ 1 [F]`. -/
theorem mod_one_of_dvd_sigma_even {F k q a : ℕ} (hF : F.Prime) (hFk : F = 2 ^ k + 1)
    (hq : q.Prime) (ha : Even a) (h : F ∣ σ 1 (q ^ a)) : q % F = 1 := by
  have := Fact.mk hF
  have h4 : ¬ 4 ∣ a + 1 := by
    obtain ⟨c, hc⟩ := ha
    omega
  have hsq := cast_eq_one_of_dvd_sigma hFk hq h h4
  rcases mod_one_or_neg_of_sq hF.one_lt hsq with h1 | h1
  · exact h1
  · -- `q ≡ -1` and `q^(a+1) = 1` with `a + 1` odd forces `-1 = 1`, impossible for odd `F`
    exfalso
    have h0 : ((σ 1 (q ^ a) : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [sigma_one_apply_prime_pow hq] at h0
    have hneg : (q : ZMod F) = -1 := by
      have h5 : ((q + 1 : ℕ) : ZMod F) = 0 := by
        rw [(ZMod.natCast_eq_zero_iff _ _)]
        exact dvd_succ_of_mod_eq hF.one_lt h1
      push_cast at h5
      exact eq_neg_of_add_eq_zero_left h5
    obtain ⟨c, hc⟩ := ha
    push_cast at h0
    rw [hneg] at h0
    have h6 : ∑ i ∈ range (a + 1), (-1 : ZMod F) ^ i = 1 := by
      rw [hc, ← two_mul]
      exact alt_sum_odd c
    rw [h6] at h0
    exact one_ne_zero h0


/-- For `α ≡ 1 [4]`, `F ∣ σ(p^α)` forces `p ≡ ±1 [F]`. -/
theorem mod_one_or_neg_of_dvd_sigma_euler {F k p α : ℕ} (hF : F.Prime) (hFk : F = 2 ^ k + 1)
    (hp : p.Prime) (hα : α % 4 = 1) (h : F ∣ σ 1 (p ^ α)) :
    p % F = 1 ∨ p % F = F - 1 := by
  have := Fact.mk hF
  have h4 : ¬ 4 ∣ α + 1 := by omega
  exact mod_one_or_neg_of_sq hF.one_lt (cast_eq_one_of_dvd_sigma hFk hp h h4)

/-- Local valuation at a non-Euler prime `q` (even exponent `a`) at a Fermat prime `F`. -/
theorem val_sigma_term_non_euler {F k q a : ℕ} (hF : F.Prime) (hF2 : F ≠ 2)
    (hFk : F = 2 ^ k + 1) (hq : q.Prime) (ha : Even a) :
    (σ 1 (q ^ a)).factorization F = if q % F = 1 then (a + 1).factorization F else 0 := by
  by_cases hqF : q % F = 1
  · simp only [hqF, ↓reduceIte]
    exact val_sigma_of_mod_one hF hF2 hq hqF
  · simp only [hqF, ↓reduceIte]
    refine Nat.factorization_eq_zero_of_not_dvd fun h => hqF ?_
    exact mod_one_of_dvd_sigma_even hF hFk hq ha h

/-- Local valuation at the Euler prime `p` (exponent `α ≡ 1 [4]`) at a Fermat prime `F`. -/
theorem val_sigma_term_euler {F k p α : ℕ} (hF : F.Prime) (hF2 : F ≠ 2)
    (hFk : F = 2 ^ k + 1) (hp : p.Prime) (hα : α % 4 = 1) :
    (σ 1 (p ^ α)).factorization F =
      (if p % F = F - 1 then (p + 1).factorization F else 0) +
        (if p % F = 1 ∨ p % F = F - 1 then (α + 1).factorization F else 0) := by
  have hF3 : 3 ≤ F := by have := hF.two_le; omega
  have hαo : Odd α := ⟨α / 2, by omega⟩
  by_cases h1 : p % F = 1
  · have hne : ¬ (1 = F - 1) := by omega
    simp only [h1, hne, true_or, ↓reduceIte, zero_add]
    exact val_sigma_of_mod_one hF hF2 hp h1
  · by_cases h2 : p % F = F - 1
    · simp only [h2, ↓reduceIte, or_true]
      exact val_sigma_of_mod_neg_one hF hF2 hp h2 hαo
    · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
      refine Nat.factorization_eq_zero_of_not_dvd fun h => ?_
      rcases mod_one_or_neg_of_dvd_sigma_euler hF hFk hp hα h with h3 | h3
      · exact h1 h3
      · exact h2 h3

/-- **C2 (Fermat-prime flux law)**: for a Fermat prime `F = 2 ^ k + 1` and an odd perfect number
`n` with Euler data `P`,
`v_F n = [p ≡ -1 (F)] v_F(p+1) + [p ≡ ±1 (F)] v_F(α+1) + ∑_{q ≠ p, q ≡ 1 (F)} v_F(a_q + 1)`. -/
theorem fermat_flux_law {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k) :
    n.factorization F =
      (if P.p % F = F - 1 then (P.p + 1).factorization F else 0) +
      (if P.p % F = 1 ∨ P.p % F = F - 1 then (P.α + 1).factorization F else 0) +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % F = 1),
        (n.factorization q + 1).factorization F := by
  have hF2 : F ≠ 2 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hcons := valuation_conservation hodd hperf hF hF2
  have hpS : P.p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, euler_n_ne_zero P⟩
    have : P.p ∣ P.p ^ P.α * P.m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self P.p (by
      have := P.hα4
      omega)) _
    rwa [← P.hn_eq] at this
  rw [← hcons, ← Finset.add_sum_erase _ _ hpS, factorization_euler_prime P,
    val_sigma_term_euler hF hF2 hFk P.hp_prime P.hα4]
  congr 1
  have hsum : ∑ q ∈ n.primeFactors.erase P.p, (σ 1 (q ^ n.factorization q)).factorization F =
      ∑ q ∈ n.primeFactors.erase P.p,
        if q % F = 1 then (n.factorization q + 1).factorization F else 0 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqne, hqS⟩ := Finset.mem_erase.mp hq
    exact val_sigma_term_non_euler hF hF2 hFk (Nat.prime_of_mem_primeFactors hqS)
      (even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hqS) hqne)
  rw [hsum, ← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

end Strategy.Proofs
