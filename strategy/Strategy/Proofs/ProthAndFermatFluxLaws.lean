module

public import Strategy.Proofs.FermatFluxBounds
public import Assumptions.Helpers

/-!
# `ℓ`-Proth and Fermat-prime flux laws, universal Fermat dichotomy, and `F₄ = 65537` records

* `eulerProthContrib`, `proth_flux_law`, `three_proth_flux_law`: exact valuation conservation
  at any `ℓ`-Proth prime `r = ℓ * 2 ^ k + 1` (`ℓ` odd prime, `k > 0`).
* `proth_fermat_collapse_bounds`, `three_proth_forced_phi3_source`: Fermat-type collapse when
  `∀ q ∣ n, ¬ ℓ ∣ a_q + 1`, and forced `Φ₃` source for `3`-Proth primes.
* `fermat_size_bound_sharp_not_neg_one`, `fermat_universal_dichotomy`: sharp bounds without
  `P.p % F ≠ 1`, and unconditional dichotomy with zero hypotheses on `P.p`.
* `fermat_65537_sharp_bounds`, `fermat_65537_euler_eq_bounds`: `F₄ = 65537` records via
  `q₁ = 917519` (`10 ^ 781449 < n`, `Ω n ≥ 131075`; `10 ^ 390720 < n` for `P.p = 65537`).
* `descartes_proth_flux_filter`: anti-spoof certification on `descartesSpoof` at `r = 7, 13`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset Strategy
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

/-! ### Local arithmetic helpers -/

private theorem geom_sum_mul_pred {q m : ℕ} (hq : 1 ≤ q) :
    (∑ i ∈ range m, q ^ i) * (q - 1) = q ^ m - 1 := by
  have := geom_sum_mul (q : ℤ) m; zify [Nat.one_le_pow m q (by omega), hq]; rw [← this]
private theorem sigma_mul_pred {q : ℕ} (hq : q.Prime) (a : ℕ) : σ 1 (q ^ a) * (q - 1) = q ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hq]; exact geom_sum_mul_pred hq.one_le
private theorem not_dvd_of_dvd_pred {r x : ℕ} (hr : r.Prime) (hx : 1 ≤ x) (h : r ∣ x - 1) : ¬ r ∣ x := fun h' => by
  have h1 := Nat.dvd_sub h' h; rw [show x - (x - 1) = 1 by omega] at h1; exact hr.not_dvd_one h1
private theorem prime_fact_zero {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r ≠ p) : p.factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hr hp).not.mpr hne)
private theorem lte_fact {r x N : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : 1 < x)
    (hdvd : r ∣ x - 1) (hnd : ¬ r ∣ x) (hN : N ≠ 0) :
    (x ^ N - 1).factorization r = (x - 1).factorization r + N.factorization r := by
  have := Fact.mk hr; have h := Nat.multiplicity_pow_sub_pow (hr.odd_of_ne_two hr2) hx hdvd hnd hN
  rw [one_pow] at h; rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]; exact h
private theorem fermat_ge_three {F k : ℕ} (hFk : F = 2 ^ k + 1) (hk : 0 < k) : 3 ≤ F ∧ F ≠ 2 := by
  have : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk); omega
private theorem euler_prime_mem_primeFactors {n : ℕ} (P : OddPerfectParams n) : P.p ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, euler_n_ne_zero P⟩
  have hdvd : P.p ∣ P.p ^ P.α * P.m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self P.p (by have := P.hα4; omega)) _
  rwa [← P.hn_eq] at hdvd
private theorem cardFactors_le_of_dvd {a n : ℕ} (hn0 : n ≠ 0) (hdvd : a ∣ n) : cardFactors a ≤ cardFactors n := by
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, cardFactors_mul (fun h => hn0 (by rw [hc, h, zero_mul])) (fun h => hn0 (by rw [hc, h, mul_zero]))]
  exact Nat.le_add_right _ _

private theorem odd_prime_mod_one_form {n r q : ℕ} (hodd : Odd n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hqS : q ∈ n.primeFactors) (hq1 : q % r = 1) : ∃ j, 1 ≤ j ∧ q = r * (2 * j) + 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hqS; have hqodd := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hqS).2.1
  have hdm := Nat.div_add_mod q r; have hq' : q = r * (q / r) + 1 := by omega
  obtain ⟨j, hj⟩ := (Nat.even_mul.1 (by obtain ⟨c, hc⟩ := hqodd; exact ⟨c, by omega⟩ :
    Even (r * (q / r)))).resolve_left (Nat.not_even_iff_odd.2 (hr.odd_of_ne_two hr2))
  have hj1 : 1 ≤ j := by by_contra h; have hj0 : j = 0 := by omega
                         rw [hj, hj0] at hq'; have := hqp.one_lt; omega
  exact ⟨j, hj1, by rw [hq', hj]; ring⟩
private theorem prime_ge_two_mul_add_one_of_mod_one {n r q : ℕ} (hodd : Odd n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hqS : q ∈ n.primeFactors) (hq1 : q % r = 1) : 2 * r + 1 ≤ q := by
  obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form hodd hr hr2 hqS hq1
  have := Nat.mul_le_mul_left r (by omega : 2 ≤ 2 * j); omega
private theorem prime_ge_two_mul_sub_one_of_mod_neg {n r q : ℕ} (hodd : Odd n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hqS : q ∈ n.primeFactors) (hqneg : q % r = r - 1) : 2 * r - 1 ≤ q := by
  have hqodd := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hqS).2.1; have hdm := Nat.div_add_mod q r; have hr1 := hr.one_le
  have hq1 : q + 1 = r * (q / r + 1) := by rw [Nat.mul_add, mul_one]; omega
  obtain ⟨j, hj⟩ := (Nat.even_mul.1 (by rw [← hq1]; obtain ⟨c, hc⟩ := hqodd; exact ⟨c + 1, by omega⟩ :
    Even (r * (q / r + 1)))).resolve_left (Nat.not_even_iff_odd.2 (hr.odd_of_ne_two hr2))
  have hj1 : 1 ≤ j := by cases j with | zero => simp at hj | succ j => exact Nat.succ_pos j
  have := Nat.mul_le_mul_left r (by omega : 2 ≤ q / r + 1); omega

/-! ### `ℓ`-Proth flux law (`r = ℓ * 2 ^ k + 1`) -/

/-- Exact `r`-adic contribution of `p ^ α` at an `ℓ`-Proth prime `r`.
`p % r = 1` and `p % r = r - 1` precede the cyclotomic branches (`p ≡ -1 [r]` activates `r ∣ p ^ ℓ + 1`). -/
@[expose] def eulerProthContrib (r ℓ p α : ℕ) : ℕ :=
  if p % r = 1 then (α + 1).factorization r
  else if p % r = r - 1 then (p + 1).factorization r + (α + 1).factorization r
  else if r ∣ ∑ i ∈ range ℓ, p ^ i ∧ ℓ ∣ α + 1 then
    (∑ i ∈ range ℓ, p ^ i).factorization r + (α + 1).factorization r
  else if r ∣ p ^ ℓ + 1 ∧ ℓ ∣ α + 1 then
    (p ^ ℓ + 1).factorization r + (α + 1).factorization r
  else 0

private theorem val_sigma_of_dvd_geom_sum {r ℓ q a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hℓ : ℓ.Prime) (hrℓ : r ≠ ℓ) (hq : q.Prime) (hdvd_sum : r ∣ ∑ i ∈ range ℓ, q ^ i) (hℓa : ℓ ∣ a + 1) :
    (σ 1 (q ^ a)).factorization r = (∑ i ∈ range ℓ, q ^ i).factorization r + (a + 1).factorization r := by
  obtain ⟨t, ht⟩ := hℓa; have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hgeom : (∑ i ∈ range ℓ, q ^ i) * (q - 1) = q ^ ℓ - 1 := geom_sum_mul_pred hq.one_le
  have hdvd_pow : r ∣ q ^ ℓ - 1 := by rw [← hgeom]; exact Dvd.dvd.mul_right hdvd_sum _
  have hlt_pow := Nat.one_lt_pow hℓ.ne_zero hq.one_lt
  have hlte := lte_fact (N := t) hr hr2 hlt_pow hdvd_pow (not_dvd_of_dvd_pred hr hlt_pow.le hdvd_pow) ht0
  rw [← pow_mul, ← ht] at hlte
  have hq10 := Nat.sub_ne_zero_of_lt hq.one_lt
  have h1 := congrArg (fun x => x.factorization r) (sigma_mul_pred hq a)
  have h2 := congrArg (fun x => x.factorization r) hgeom
  rw [Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ hq.ne_zero)).ne' hq10, add_apply] at h1
  rw [Nat.factorization_mul (fun h0 => by rw [h0, zero_mul] at hgeom; omega) hq10, add_apply] at h2
  rw [ht, Nat.factorization_mul hℓ.ne_zero ht0, add_apply, prime_fact_zero hr hℓ hrℓ, zero_add]; omega

private theorem val_sigma_of_dvd_pow_add_one {r ℓ p α : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hrℓ : r ≠ ℓ) (hp : p.Prime)
    (hdvd_add : r ∣ p ^ ℓ + 1) (hℓα : ℓ ∣ α + 1) (hα : Odd α) :
    (σ 1 (p ^ α)).factorization r = (p ^ ℓ + 1).factorization r + (α + 1).factorization r := by
  obtain ⟨t, ht⟩ : 2 * ℓ ∣ α + 1 := ((Nat.coprime_primes Nat.prime_two hℓ).2 hℓ2.symm).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨c, hc⟩ := hα; exact ⟨c + 1, by omega⟩) hℓα
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have h1 := Nat.one_le_pow ℓ p hp.pos
  have hsq : p ^ (2 * ℓ) - 1 = (p ^ ℓ - 1) * (p ^ ℓ + 1) := by
    rw [show p ^ (2 * ℓ) = (p ^ ℓ) ^ 2 by rw [mul_comm, pow_mul]]
    zify [h1, Nat.one_le_pow 2 (p ^ ℓ) (pow_pos hp.pos _)]; ring
  have hdvd_pow : r ∣ p ^ (2 * ℓ) - 1 := by rw [hsq]; exact Dvd.dvd.mul_left hdvd_add _
  have hlt_pow := Nat.one_lt_pow (mul_ne_zero two_ne_zero hℓ.ne_zero) hp.one_lt
  have hlte := lte_fact (N := t) hr hr2 hlt_pow hdvd_pow (not_dvd_of_dvd_pred hr hlt_pow.le hdvd_pow) ht0
  rw [← pow_mul, ← ht] at hlte
  have hnd_sub : ¬ r ∣ p ^ ℓ - 1 := fun h => by
    have h2 := Nat.dvd_sub hdvd_add h; rw [show (p ^ ℓ + 1) - (p ^ ℓ - 1) = 2 by omega] at h2
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2)
  have hnd_p1 : ¬ r ∣ p - 1 := fun h =>
    hnd_sub (by rw [← geom_sum_mul_pred (m := ℓ) hp.one_le]; exact Dvd.dvd.mul_left h _)
  have hmul := congrArg (fun x => x.factorization r) (sigma_mul_pred hp α)
  rw [Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)).ne' (Nat.sub_ne_zero_of_lt hp.one_lt),
    add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_p1, add_zero, hlte, hsq,
    Nat.factorization_mul (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hℓ.ne_zero hp.one_lt)) (Nat.succ_ne_zero _),
    add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_sub, zero_add] at hmul
  rw [ht, mul_assoc, Nat.factorization_mul two_ne_zero (mul_ne_zero hℓ.ne_zero ht0), add_apply,
    prime_fact_zero hr Nat.prime_two hr2, zero_add, Nat.factorization_mul hℓ.ne_zero ht0,
    add_apply, prime_fact_zero hr hℓ hrℓ, zero_add]; exact hmul

private theorem proth_zmod_pow_dichotomy {r ℓ k q a : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hr_eq : r = ℓ * 2 ^ k + 1) (hq : q.Prime) (h : r ∣ σ 1 (q ^ a)) (h4 : ¬ 4 ∣ a + 1) :
    (q % r = 1 ∨ q % r = r - 1 ∨ (ℓ ∣ a + 1 ∧ (r ∣ ∑ i ∈ range ℓ, q ^ i ∨ r ∣ q ^ ℓ + 1))) ∧
    (Even a → q % r = 1 ∨ (ℓ ∣ a + 1 ∧ r ∣ ∑ i ∈ range ℓ, q ^ i)) := by
  have := Fact.mk hr
  have h0 : ((σ 1 (q ^ a) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h; rw [sigma_one_apply_prime_pow hq] at h0; push_cast at h0
  have hN : (q : ZMod r) ^ (a + 1) = 1 := sub_eq_zero.1 (by have := geom_sum_mul (q : ZMod r) (a + 1); rw [h0, zero_mul] at this; exact this.symm)
  have hx0 : (q : ZMod r) ≠ 0 := fun hx => by rw [hx, zero_pow (Nat.succ_ne_zero a)] at hN; exact zero_ne_one hN
  have hgd : (q : ZMod r) ^ (Nat.gcd (a + 1) (ℓ * 2 ^ k)) = 1 := pow_gcd_eq_one.mpr ⟨hN, by
    have hf := ZMod.pow_card_sub_one_eq_one hx0; rwa [show r - 1 = ℓ * 2 ^ k by omega] at hf⟩
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right (a + 1) (ℓ * 2 ^ k))
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hv
  have hu_dvd : u ∣ a + 1 := (by rw [← huv]; exact dvd_mul_right u v : u ∣ _).trans (Nat.gcd_dvd_left _ _)
  have hv_dvd : v ∣ a + 1 := (by rw [← huv]; exact dvd_mul_left v u : v ∣ _).trans (Nat.gcd_dvd_left _ _)
  have hcast1 : (q : ZMod r) = 1 → q % r = 1 := fun h1 => by rw [(ZMod.natCast_eq_natCast_iff' q 1 r).1 (by rw [Nat.cast_one]; exact h1), Nat.mod_eq_of_lt hr.one_lt]
  have hpowℓ : (q : ZMod r) ^ ℓ = 1 → q % r = 1 ∨ r ∣ ∑ i ∈ range ℓ, q ^ i := fun hℓ1 => by
    rcases mul_eq_zero.1 (by rw [geom_sum_mul, hℓ1, sub_self] : (∑ i ∈ range ℓ, (q : ZMod r) ^ i) * ((q : ZMod r) - 1) = 0) with hs | hq1
    · exact Or.inr ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hs))
    · exact Or.inl (hcast1 (sub_eq_zero.1 hq1))
  constructor
  · have hj1 : j ≤ 1 := by by_contra hgt; exact h4 ((show 4 ∣ v by rw [hj]; exact (by norm_num : (4 : ℕ) = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ j)).trans hv_dvd)
    obtain ⟨c, hc⟩ : v ∣ 2 := by rw [hj]; interval_cases j <;> simp
    rcases (Nat.dvd_prime hℓ).1 hu with rfl | huℓ
    · rw [one_mul] at huv; have hsq : (q : ZMod r) ^ 2 = 1 := by rw [hc, pow_mul, huv, hgd, one_pow]
      rcases mul_eq_zero.1 (by rw [show ((q : ZMod r) - 1) * ((q : ZMod r) + 1) = (q : ZMod r) ^ 2 - 1 by ring, hsq, sub_self]) with h1 | hneg
      · exact Or.inl (hcast1 (sub_eq_zero.1 h1))
      · obtain ⟨t, ht⟩ : r ∣ q + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hneg)
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega : t ≠ 0)
        exact Or.inr (Or.inl (by rw [show q = r * t' + (r - 1) by rw [Nat.mul_succ] at ht; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hr.one_lt; omega)]))
    · rw [huℓ] at huv hu_dvd; have h2ℓ : (q : ZMod r) ^ (2 * ℓ) = 1 := by rw [show 2 * ℓ = ℓ * v * c by rw [hc]; ring, pow_mul, huv, hgd, one_pow]
      rcases mul_eq_zero.1 (by rw [show ((q : ZMod r) ^ ℓ - 1) * ((q : ZMod r) ^ ℓ + 1) = (q : ZMod r) ^ (2 * ℓ) - 1 by rw [mul_comm 2 ℓ, pow_mul]; ring, h2ℓ, sub_self]) with h1 | hneg
      · rcases hpowℓ (sub_eq_zero.1 h1) with hq1 | hsum <;> [exact Or.inl hq1; exact Or.inr (Or.inr ⟨hu_dvd, Or.inl hsum⟩)]
      · exact Or.inr (Or.inr ⟨hu_dvd, Or.inr ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hneg))⟩)
  · intro hev
    have hj0 : j = 0 := by by_contra hne; exact (by obtain ⟨c, hc⟩ := hev; omega : ¬ 2 ∣ a + 1) ((show 2 ∣ v by rw [hj]; exact (by norm_num : (2 : ℕ) = 2 ^ 1) ▸ pow_dvd_pow 2 (by omega : 1 ≤ j)).trans hv_dvd)
    rw [hj0, pow_zero] at hj; rw [hj, mul_one] at huv
    rcases (Nat.dvd_prime hℓ).1 hu with rfl | huℓ
    · rw [← huv, pow_one] at hgd; exact Or.inl (hcast1 hgd)
    · rw [huℓ] at huv hu_dvd; rw [← huv] at hgd; rcases hpowℓ hgd with hq1 | hsum <;> [exact Or.inl hq1; exact Or.inr ⟨hu_dvd, hsum⟩]

private theorem proth_r_gt_ℓ {r ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) (hr_eq : r = ℓ * 2 ^ k + 1) :
    r ≠ 2 ∧ r ≠ ℓ ∧ ℓ < r := by
  have := hℓ.two_le; have := Nat.mul_le_mul_left ℓ (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)); omega
private theorem val_sigma_proth_euler {r ℓ k p α : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hr_eq : r = ℓ * 2 ^ k + 1) (hp : p.Prime) (hα : α % 4 = 1) :
    (σ 1 (p ^ α)).factorization r = eulerProthContrib r ℓ p α := by
  obtain ⟨hr2, hrℓ, -⟩ := proth_r_gt_ℓ hℓ hk hr_eq; have hαo : Odd α := ⟨α / 2, by omega⟩
  unfold eulerProthContrib; split_ifs with h1 h2 h3 h4'
  · exact val_sigma_of_mod_one hr hr2 hp h1
  · exact val_sigma_of_mod_neg_one hr hr2 hp h2 hαo
  · exact val_sigma_of_dvd_geom_sum hr hr2 hℓ hrℓ hp h3.1 h3.2
  · exact val_sigma_of_dvd_pow_add_one hr hr2 hℓ hℓ2 hrℓ hp h4'.1 h4'.2 hαo
  · refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
    rcases (proth_zmod_pow_dichotomy hr hℓ hr_eq hp hdvd (by omega)).1 with
      hm | hm | ⟨hℓd, hs | ha⟩ <;> [exact h1 hm; exact h2 hm; exact h3 ⟨hs, hℓd⟩; exact h4' ⟨ha, hℓd⟩]
private theorem val_sigma_proth_non_euler {r ℓ k q a : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hk : 0 < k) (hr_eq : r = ℓ * 2 ^ k + 1) (hq : q.Prime) (ha : Even a) :
    (σ 1 (q ^ a)).factorization r = (if q % r = 1 then (a + 1).factorization r else 0) +
      (if r ∣ ∑ i ∈ range ℓ, q ^ i ∧ ℓ ∣ a + 1 then (∑ i ∈ range ℓ, q ^ i).factorization r + (a + 1).factorization r else 0) := by
  obtain ⟨hr2, hrℓ, hℓlt⟩ := proth_r_gt_ℓ hℓ hk hr_eq
  by_cases h1 : q % r = 1
  · have hnd : ¬ r ∣ ∑ i ∈ range ℓ, q ^ i := fun hdvd => by
      have := Fact.mk hr; have h0 : ((∑ i ∈ range ℓ, q ^ i : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      push_cast at h0
      have hq1 : (q : ZMod r) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 r).2 (by rw [h1, Nat.mod_eq_of_lt hr.one_lt]) |> fun h => by rwa [Nat.cast_one] at h
      simp only [hq1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
      have := Nat.le_of_dvd hℓ.pos ((ZMod.natCast_eq_zero_iff ℓ r).1 h0); omega
    simp only [h1, hnd, false_and, ↓reduceIte, add_zero]; exact val_sigma_of_mod_one hr hr2 hq h1
  · by_cases h2 : r ∣ ∑ i ∈ range ℓ, q ^ i ∧ ℓ ∣ a + 1
    · simp only [h1, h2, ↓reduceIte, zero_add]; exact val_sigma_of_dvd_geom_sum hr hr2 hℓ hrℓ hq h2.1 h2.2
    · simp only [h1, h2, ↓reduceIte, add_zero]
      refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
      rcases (proth_zmod_pow_dichotomy hr hℓ hr_eq hq hdvd (by obtain ⟨c, hc⟩ := ha; omega)).2 ha with
        hm | ⟨hℓd, hs⟩ <;> [exact h1 hm; exact h2 ⟨hs, hℓd⟩]

/-- **Exact `ℓ`-Proth flux law**: valuation conservation at any `ℓ`-Proth prime `r = ℓ * 2 ^ k + 1`. -/
theorem proth_flux_law {n r ℓ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hr_eq : r = ℓ * 2 ^ k + 1) :
    n.factorization r = eulerProthContrib r ℓ P.p P.α +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ ∑ i ∈ range ℓ, q ^ i ∧ ℓ ∣ n.factorization q + 1),
        ((∑ i ∈ range ℓ, q ^ i).factorization r + (n.factorization q + 1).factorization r) := by
  obtain ⟨hr2, -, -⟩ := proth_r_gt_ℓ hℓ hk hr_eq
  rw [← valuation_conservation hodd hperf hr hr2, ← Finset.add_sum_erase _ _ (euler_prime_mem_primeFactors P),
    factorization_euler_prime P, val_sigma_proth_euler hr hℓ hℓ2 hk hr_eq P.hp_prime P.hα4, add_assoc]
  congr 1
  rw [Finset.sum_congr rfl fun q hq => by
      obtain ⟨hqne, hqS⟩ := Finset.mem_erase.mp hq
      exact val_sigma_proth_non_euler hr hℓ hk hr_eq (Nat.prime_of_mem_primeFactors hqS)
        (even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hqS) hqne),
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1 <;> (congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto)

/-- **Exact `3`-Proth flux law**: specialization of `proth_flux_law` to `r = 3 * 2 ^ k + 1`. -/
theorem three_proth_flux_law {n r k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r.Prime) (hk : 0 < k) (hr_eq : r = 3 * 2 ^ k + 1) :
    n.factorization r = eulerProthContrib r 3 P.p P.α +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ q ^ 2 + q + 1 ∧ 3 ∣ n.factorization q + 1),
        ((q ^ 2 + q + 1).factorization r + (n.factorization q + 1).factorization r) := by
  have hsum3 : ∀ q : ℕ, ∑ i ∈ range 3, q ^ i = q ^ 2 + q + 1 := fun q => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]; ring
  have h := proth_flux_law hodd hperf P hr Nat.prime_three (by decide) hk hr_eq; simp_rw [hsum3] at h; exact h

/-! ### Collapsed flux machinery, Proth collapse, and forced `Φ₃` source -/

private theorem sharp_bounds_of_collapsed_flux {n r B : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrp : r ≠ P.p)
    (hflux : n.factorization r = (if P.p % r = 1 then (P.α + 1).factorization r else 0) +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r)
    (hB : ∀ q ∈ n.primeFactors, q % r = 1 → B ≤ q) :
    r ^ 2 * B ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n := by
  have hn0 := euler_n_ne_zero P; have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hsq := sq_dvd_of_ne_euler P hr hrn hrp; have hpS := euler_prime_mem_primeFactors P
  by_cases hcase : P.p % r = 1 ∧ r ∣ P.α + 1
  · have hleα : 2 * r - 1 ≤ P.α := by
      have := Nat.le_of_dvd (Nat.succ_pos _) (((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm).mul_dvd_of_dvd_of_dvd
        (by have := P.hα4; omega) hcase.2); omega
    have hdvd : r ^ 2 * P.p ^ (2 * r - 1) ∣ n :=
      (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hr P.hp_prime).2 hrp)).mul_dvd_of_dvd_of_dvd hsq
        ((pow_dvd_pow P.p (by rw [factorization_euler_prime P]; exact hleα)).trans (Nat.ordProj_dvd n P.p))
    have hΩ := cardFactors_le_of_dvd hn0 hdvd
    rw [cardFactors_mul (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ P.hp_prime.ne_zero),
      cardFactors_apply_prime_pow hr, cardFactors_apply_prime_pow P.hp_prime] at hΩ
    exact ⟨le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (hB P.p hpS hcase.1) _)
      (Nat.pow_le_pow_right P.hp_prime.pos (by omega)))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd), by omega⟩
  · rw [show (if P.p % r = 1 then (P.α + 1).factorization r else 0) = 0 by
      split_ifs with h1; · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hcase ⟨h1, hd⟩
      · rfl, zero_add] at hflux
    have hdvd_pr : P.p * r ^ 2 ∣ n := (Nat.Coprime.pow_right 2 ((Nat.coprime_primes P.hp_prime hr).2 hrp.symm)).mul_dvd_of_dvd_of_dvd (Nat.mem_primeFactors.mp hpS).2.1 hsq
    let T := n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1)
    let f : ℕ → ℕ := fun q => (n.factorization q + 1).factorization r
    have hsum2 : 2 ≤ ∑ q ∈ T, f q := by
      show 2 ≤ ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r
      rw [← hflux]; exact (hr.pow_dvd_iff_le_factorization hn0).1 hsq
    have cop_pr : ∀ {q e : ℕ}, q.Prime → q ≠ P.p → q % r = 1 → Nat.Coprime (P.p * r ^ 2) (q ^ e) := fun {q _} hqp hne hqr =>
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P.hp_prime hqp).2 hne.symm)).mul_left (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hr hqp).2 (by rintro rfl; simp at hqr)))
    have finish : ∀ {X : ℕ}, Nat.Coprime (P.p * r ^ 2) X → X ∣ n → X ≠ 0 → B ^ (2 * (r - 1)) ≤ X → 2 * (r - 1) ≤ cardFactors X →
        r ^ 2 * B ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n := fun {X} hcop hX hX0 hBX hΩX => by
      have hdvd : P.p * r ^ 2 * X ∣ n := hcop.mul_dvd_of_dvd_of_dvd hdvd_pr hX
      have hΩ := cardFactors_le_of_dvd hn0 hdvd
      rw [cardFactors_mul (mul_ne_zero P.hp_prime.ne_zero (pow_ne_zero _ hr.ne_zero)) hX0,
        cardFactors_mul P.hp_prime.ne_zero (pow_ne_zero _ hr.ne_zero), cardFactors_apply_prime P.hp_prime, cardFactors_apply_prime_pow hr] at hΩ
      refine ⟨?_, by omega⟩
      calc r ^ 2 * B ^ (2 * (r - 1)) ≤ 1 * (r ^ 2 * X) := by rw [one_mul]; exact Nat.mul_le_mul_left _ hBX
        _ ≤ P.p * (r ^ 2 * X) := Nat.mul_le_mul_right _ P.hp_prime.one_le
        _ = P.p * r ^ 2 * X := (mul_assoc _ _ _).symm
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    by_cases hex : ∃ q ∈ T, 2 ≤ f q
    · obtain ⟨q, hqT, hfq⟩ := hex; obtain ⟨hqS, hqp, hqr⟩ := Finset.mem_filter.mp hqT
      have hqp' := Nat.prime_of_mem_primeFactors hqS
      have hr2le := Nat.le_of_dvd (Nat.succ_pos _) ((hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).2 hfq)
      have h2rm1 : 2 * (r - 1) ≤ n.factorization q := by
        have : r ^ 2 = (r - 1) ^ 2 + 2 * (r - 1) + 1 := by (conv_lhs => rw [(Nat.sub_add_cancel hr.one_le).symm]); ring
        omega
      exact finish (cop_pr hqp' hqp hqr) ((pow_dvd_pow q h2rm1).trans (Nat.ordProj_dvd n q))
        (pow_ne_zero _ hqp'.ne_zero) (Nat.pow_le_pow_left (hB q hqS hqr) _) (by rw [cardFactors_apply_prime_pow hqp'])
    · have hle1 : ∀ q ∈ T, f q ≤ 1 := fun q hq => by by_contra h; exact hex ⟨q, hq, by omega⟩
      let T₁ := T.filter (fun q => 1 ≤ f q)
      have hsum_card : ∑ q ∈ T, f q = T₁.card := by
        rw [Finset.card_eq_sum_ones, show ∑ _x ∈ T₁, 1 = ∑ x ∈ T, if 1 ≤ f x then 1 else 0 from Finset.sum_filter _ _]
        exact Finset.sum_congr rfl fun q hq => by have := hle1 q hq; split_ifs <;> omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T₁.card)
      have ⟨hq₁T, hfq₁⟩ := Finset.mem_filter.mp hq₁; have ⟨hq₂T, hfq₂⟩ := Finset.mem_filter.mp hq₂
      have ⟨hq₁S, hq₁p, hq₁r⟩ := Finset.mem_filter.mp hq₁T; have ⟨hq₂S, hq₂p, hq₂r⟩ := Finset.mem_filter.mp hq₂T
      have hq₁p' := Nat.prime_of_mem_primeFactors hq₁S; have hq₂p' := Nat.prime_of_mem_primeFactors hq₂S
      have hpow : ∀ {q : ℕ}, 1 ≤ f q → q ^ (r - 1) ∣ n := fun {q} hfq => by
        have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hfq))
        exact (pow_dvd_pow q (by omega : r - 1 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)
      exact finish ((cop_pr hq₁p' hq₁p hq₁r).mul_right (cop_pr hq₂p' hq₂p hq₂r))
        ((Nat.Coprime.pow (r - 1) (r - 1) ((Nat.coprime_primes hq₁p' hq₂p').2 hne12)).mul_dvd_of_dvd_of_dvd (hpow hfq₁) (hpow hfq₂))
        (mul_ne_zero (pow_ne_zero _ hq₁p'.ne_zero) (pow_ne_zero _ hq₂p'.ne_zero))
        (by rw [two_mul, pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (hB q₁ hq₁S hq₁r) _) (Nat.pow_le_pow_left (hB q₂ hq₂S hq₂r) _))
        (by rw [cardFactors_mul (pow_ne_zero _ hq₁p'.ne_zero) (pow_ne_zero _ hq₂p'.ne_zero), cardFactors_apply_prime_pow hq₁p', cardFactors_apply_prime_pow hq₂p']; omega)

/-- **Proth-to-Fermat collapse**: if `r = ℓ * 2 ^ k + 1 ∣ n` and `∀ q ∣ n, ¬ ℓ ∣ a_q + 1`,
forces `q ≥ 2r - 1 > r` and sharp `a_r ≥ 2` bounds whenever `r ≠ P.p` and `P.p % r ≠ r - 1`. -/
theorem proth_fermat_collapse_bounds {n r ℓ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hr_eq : r = ℓ * 2 ^ k + 1) (hrn : r ∣ n)
    (hnoℓ : ∀ q ∈ n.primeFactors, ¬ ℓ ∣ n.factorization q + 1) :
    (∃ q ∈ n.primeFactors, 2 * r - 1 ≤ q ∧ r < q) ∧
    (r ≠ P.p → P.p % r ≠ r - 1 → r ^ 2 * (2 * r + 1) ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n) := by
  obtain ⟨hr2, -, -⟩ := proth_r_gt_ℓ hℓ hk hr_eq; have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpS := euler_prime_mem_primeFactors P
  have hnoα : ¬ ℓ ∣ P.α + 1 := by have := hnoℓ P.p hpS; rwa [factorization_euler_prime P] at this
  have hflux := proth_flux_law hodd hperf P hr hℓ hℓ2 hk hr_eq
  have hsum2 : ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ ∑ i ∈ range ℓ, q ^ i ∧ ℓ ∣ n.factorization q + 1),
      ((∑ i ∈ range ℓ, q ^ i).factorization r + (n.factorization q + 1).factorization r) = 0 :=
    Finset.sum_eq_zero fun q hq => absurd (Finset.mem_filter.mp hq).2.2.2 (hnoℓ q (Finset.mem_filter.mp hq).1)
  rw [hsum2, add_zero] at hflux
  constructor
  · by_cases h1 : P.p % r = 1
    · have := prime_ge_two_mul_add_one_of_mod_one hodd hr hr2 hpS h1; exact ⟨P.p, hpS, by omega, by omega⟩
    · by_cases hneg : P.p % r = r - 1
      · have := prime_ge_two_mul_sub_one_of_mod_neg hodd hr hr2 hpS hneg; exact ⟨P.p, hpS, this, by omega⟩
      · rw [show eulerProthContrib r ℓ P.p P.α = 0 by unfold eulerProthContrib; simp only [h1, hneg, hnoα, and_false, ↓reduceIte], zero_add] at hflux
        obtain ⟨q, hqF, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hflux]; exact (hr.factorization_pos_of_dvd (euler_n_ne_zero P) hrn).ne')
        obtain ⟨hqS, -, hq1⟩ := Finset.mem_filter.mp hqF
        have := prime_ge_two_mul_add_one_of_mod_one hodd hr hr2 hqS hq1; exact ⟨q, hqS, by omega, by omega⟩
  · intro hrp hne_neg
    rw [show eulerProthContrib r ℓ P.p P.α = if P.p % r = 1 then (P.α + 1).factorization r else 0 by
      unfold eulerProthContrib; simp only [hne_neg, hnoα, and_false, ↓reduceIte]] at hflux
    exact sharp_bounds_of_collapsed_flux P hr hr2 hrn hrp hflux (fun q hqS hq1 => prime_ge_two_mul_add_one_of_mod_one hodd hr hr2 hqS hq1)

/-- **Forced `Φ₃` source for `3`-Proth primes**: if `r = 3 * 2 ^ k + 1 ∣ n`, the Euler term
vanishes, and no non-Euler `q ≡ 1 [r]` has `r ∣ a_q + 1`, forces `q ≠ P.p` with `3 ∣ a_q + 1`,
`r ∣ q² + q + 1`, and `4r - 3 ≤ (2q + 1)²`. -/
theorem three_proth_forced_phi3_source {n r k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r.Prime) (hk : 0 < k) (hr_eq : r = 3 * 2 ^ k + 1)
    (hrn : r ∣ n) (heuler : eulerProthContrib r 3 P.p P.α = 0)
    (hno1 : ∀ q ∈ n.primeFactors, q ≠ P.p → q % r = 1 → ¬ r ∣ n.factorization q + 1) :
    ∃ q ∈ n.primeFactors, q ≠ P.p ∧ 3 ∣ n.factorization q + 1 ∧
      r ∣ q ^ 2 + q + 1 ∧ 4 * r - 3 ≤ (2 * q + 1) ^ 2 := by
  have hflux := three_proth_flux_law hodd hperf P hr hk hr_eq
  rw [heuler, Finset.sum_eq_zero fun q hq => by
      obtain ⟨hqS, hqp, hqr⟩ := Finset.mem_filter.mp hq
      exact Nat.factorization_eq_zero_of_not_dvd (hno1 q hqS hqp hqr), zero_add, zero_add] at hflux
  obtain ⟨q, hqF, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hflux]; exact (hr.factorization_pos_of_dvd (euler_n_ne_zero P) hrn).ne')
  obtain ⟨hqS, hqp, hqdiv, h3q⟩ := Finset.mem_filter.mp hqF
  have := Nat.le_of_dvd (by positivity) hqdiv; have : 4 * (q ^ 2 + q + 1) = (2 * q + 1) ^ 2 + 3 := by ring
  exact ⟨q, hqS, hqp, h3q, hqdiv, by omega⟩

/-! ### Sharp Fermat bounds without `p % F ≠ 1` & universal Fermat dichotomy -/

private theorem fermat_prime_ge_six_mul_add_one {n F k q : ℕ} (hodd : Odd n) (hF : F.Prime)
    (hFk : F = 2 ^ k + 1) (hk : 0 < k) (h17 : 17 ≤ F) (hqS : q ∈ n.primeFactors) (hqF : q % F = 1) : 6 * F + 1 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqS
  obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form hodd hF (by omega) hqS hqF
  obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) hk.ne' (hFk ▸ hF)
  have hm2 : 2 ≤ m := by by_contra h; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp only [pow_zero, pow_one] at hm <;> subst hm <;> omega
  obtain ⟨t, ht⟩ : 4 ∣ k := by rw [hm]; exact (by norm_num : (4 : ℕ) = 2 ^ 2) ▸ pow_dvd_pow 2 hm2
  have h15 : F % 15 = 2 := by
    have : 2 ^ k % 15 = 1 := by rw [ht, pow_mul]; norm_num [Nat.pow_mod]
    omega
  by_contra hlt; have hj3 : 2 * j < 6 := Nat.lt_of_mul_lt_mul_left (by omega : F * (2 * j) < F * 6)
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
    [rcases hqp.eq_one_or_self_of_dvd 5 (by omega) with h | h <;> omega;
     rcases hqp.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega]

/-- **Sharp Fermat bounds without `P.p % F ≠ 1`**: for any Fermat prime `F = 2 ^ k + 1 ∣ n`
with `F ≠ P.p` and `P.p % F ≠ F - 1`, yields `F² * (2F + 1) ^ (2(F - 1)) ≤ n`, `2F + 1 ≤ Ω n`,
and (`17 ≤ F`) `F² * (6F + 1) ^ (2(F - 1)) ≤ n`. -/
theorem fermat_size_bound_sharp_not_neg_one {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp_ne_neg : P.p % F ≠ F - 1) (hFp : F ≠ P.p) :
    F ^ 2 * (2 * F + 1) ^ (2 * (F - 1)) ≤ n ∧ 2 * F + 1 ≤ cardFactors n ∧
      (17 ≤ F → F ^ 2 * (6 * F + 1) ^ (2 * (F - 1)) ≤ n) := by
  have hF2 := (fermat_ge_three hFk hk).2; have hflux := fermat_flux_law hodd hperf P hF hFk hk
  simp only [hp_ne_neg, or_false, ↓reduceIte, zero_add] at hflux
  obtain ⟨h2F, hΩ⟩ := sharp_bounds_of_collapsed_flux P hF hF2 hFn hFp hflux
    (fun q hqS hq1 => prime_ge_two_mul_add_one_of_mod_one hodd hF hF2 hqS hq1)
  exact ⟨h2F, hΩ, fun h17 => (sharp_bounds_of_collapsed_flux P hF hF2 hFn hFp hflux
    (fun q hqS hq1 => fermat_prime_ge_six_mul_add_one hodd hF hFk hk h17 hqS hq1)).1⟩

private theorem single_support_fermat_bounds {n F q B : ℕ} (P : OddPerfectParams n)
    (hF : F.Prime) (hFn : F ∣ n) (hqS : q ∈ n.primeFactors) (hqF : q % F = 1)
    (hdiv : F ∣ n.factorization q + 1) (hB : B ≤ q) : F * B ^ (F - 1) ≤ n ∧ F ≤ cardFactors n := by
  have hn0 := euler_n_ne_zero P; have hqp := Nat.prime_of_mem_primeFactors hqS; have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hdvd : F * q ^ (F - 1) ∣ n := (Nat.Coprime.pow_right _ ((Nat.coprime_primes hF hqp).2 (by rintro rfl; simp at hqF))).mul_dvd_of_dvd_of_dvd
    hFn ((pow_dvd_pow q (by omega : F - 1 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q))
  have hΩ := cardFactors_le_of_dvd hn0 hdvd
  rw [cardFactors_mul hF.ne_zero (pow_ne_zero _ hqp.ne_zero), cardFactors_apply_prime hF, cardFactors_apply_prime_pow hqp] at hΩ
  have := hF.one_le
  exact ⟨le_trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_left hB _)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd), by omega⟩

/-- **Universal Fermat dichotomy**: for ANY odd perfect `n` with Euler data `P` and ANY Fermat
prime `F = 2 ^ k + 1 ∣ n` (ZERO hypotheses on `P.p`), either `F ≠ P.p` with even
`v_F(P.p + 1) ≥ 2` and `¬ F ∣ P.α + 1`, or `F * (2F + 1) ^ (F - 1) ≤ n`, `F ≤ Ω n`, and
(`17 ≤ F`) `F * (6F + 1) ^ (F - 1) ≤ n`. -/
theorem fermat_universal_dichotomy {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k) (hFn : F ∣ n) :
    (F ≠ P.p ∧ F ^ 2 ∣ P.p + 1 ∧ Even ((P.p + 1).factorization F) ∧ ¬ F ∣ P.α + 1) ∨
    (F * (2 * F + 1) ^ (F - 1) ≤ n ∧ F ≤ cardFactors n ∧ (17 ≤ F → F * (6 * F + 1) ^ (F - 1) ≤ n)) := by
  obtain ⟨hF3, hF2⟩ := fermat_ge_three hFk hk
  have from_support : ∀ q ∈ n.primeFactors, q % F = 1 → F ∣ n.factorization q + 1 →
      F * (2 * F + 1) ^ (F - 1) ≤ n ∧ F ≤ cardFactors n ∧ (17 ≤ F → F * (6 * F + 1) ^ (F - 1) ≤ n) :=
    fun q hqS hqF hdiv =>
      let ⟨h1, hΩ⟩ := single_support_fermat_bounds P hF hFn hqS hqF hdiv (prime_ge_two_mul_add_one_of_mod_one hodd hF hF2 hqS hqF)
      ⟨h1, hΩ, fun h17 => (single_support_fermat_bounds P hF hFn hqS hqF hdiv (fermat_prime_ge_six_mul_add_one hodd hF hFk hk h17 hqS hqF)).1⟩
  by_cases hFp : F = P.p
  · right
    obtain ⟨q, hqS, -, hqF, hdiv⟩ := fermat_support hodd hperf P hF hFk hk hFn (by rw [← hFp, Nat.mod_self]; omega)
    exact from_support q hqS hqF hdiv
  · by_cases hneg : P.p % F = F - 1
    · by_cases hdivα : F ∣ P.α + 1
      · right; have hn0 := euler_n_ne_zero P
        have hα_ge : 2 * F - 1 ≤ P.α := by
          have := Nat.le_of_dvd (Nat.succ_pos _) (((Nat.coprime_primes Nat.prime_two hF).2 hF2.symm).mul_dvd_of_dvd_of_dvd (by have := P.hα4; omega) hdivα); omega
        have hp_ge := prime_ge_two_mul_sub_one_of_mod_neg hodd hF hF2 (euler_prime_mem_primeFactors P) hneg
        have hdvd : F ^ 2 * P.p ^ P.α ∣ n := (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hF P.hp_prime).2 hFp)).mul_dvd_of_dvd_of_dvd
          (sq_dvd_of_ne_euler P hF hFn hFp) (by rw [← factorization_euler_prime P]; exact Nat.ordProj_dvd n P.p)
        have h6le : 6 * F + 1 ≤ (2 * F - 1) ^ 2 := by
          have hsq : (2 * F) ^ 2 = (2 * F - 1) ^ 2 + 2 * (2 * F - 1) + 1 := by (conv_lhs => rw [show 2 * F = (2 * F - 1) + 1 by omega]); ring
          have := Nat.mul_le_mul_right F (Nat.mul_le_mul_left 4 hF3); have : (2 * F) ^ 2 = 4 * F * F := by ring
          omega
        have hbound6 : F * (6 * F + 1) ^ (F - 1) ≤ n :=
          calc F * (6 * F + 1) ^ (F - 1)
              ≤ F ^ 2 * ((2 * F - 1) ^ 2) ^ (F - 1) := Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_self F) (Nat.pow_le_pow_left h6le _)
            _ = F ^ 2 * (2 * F - 1) ^ (2 * (F - 1)) := by rw [← pow_mul]
            _ ≤ F ^ 2 * P.p ^ P.α := Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hp_ge _) (Nat.pow_le_pow_right P.hp_prime.pos (by omega)))
            _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have hΩ := cardFactors_le_of_dvd hn0 hdvd
        rw [cardFactors_mul (pow_ne_zero _ hF.ne_zero) (pow_ne_zero _ P.hp_prime.ne_zero), cardFactors_apply_prime_pow hF, cardFactors_apply_prime_pow P.hp_prime] at hΩ
        exact ⟨le_trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_left (by omega) _)) hbound6, by omega, fun _ => hbound6⟩
      · by_cases hev : Even ((P.p + 1).factorization F)
        · left
          have hFdvd : F ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hneg, Nat.mod_eq_of_lt hF.one_lt, show F - 1 + 1 = F by omega, Nat.mod_self])
          have hpos := hF.factorization_pos_of_dvd (by omega : P.p + 1 ≠ 0) hFdvd
          obtain ⟨c, hc⟩ := hev; have h2le : 2 ≤ (P.p + 1).factorization F := by omega
          exact ⟨hFp, (hF.pow_dvd_iff_le_factorization (by omega)).2 h2le, ⟨c, hc⟩, hdivα⟩
        · right; have hflux := fermat_flux_law hodd hperf P hF hFk hk
          simp only [hneg, or_true, ↓reduceIte, Nat.factorization_eq_zero_of_not_dvd hdivα, add_zero] at hflux
          have hne : ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % F = 1), (n.factorization q + 1).factorization F ≠ 0 := fun hs0 => by
            rw [hs0, add_zero] at hflux; have := even_val_of_ne_euler P hF hFp; rw [hflux] at this; exact hev this
          obtain ⟨q, hqT, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          exact from_support q (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2 (Nat.dvd_of_factorization_pos hqne)
    · right
      obtain ⟨h2F, hΩ, h6F⟩ := fermat_size_bound_sharp_not_neg_one hodd hperf P hF hFk hk hFn hneg hFp
      have hle_base : ∀ B : ℕ, 1 ≤ B → F * B ^ (F - 1) ≤ F ^ 2 * B ^ (2 * (F - 1)) := fun B hB =>
        Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_self F) (Nat.pow_le_pow_right hB (by omega))
      exact ⟨le_trans (hle_base _ (by omega)) h2F, by omega, fun h17 => le_trans (hle_base _ (by omega)) (h6F h17)⟩

/-! ### Record lower bounds for `F₄ = 65537` (`q₁ = 917519`) -/

private theorem prime_ge_917519_of_mod_65537 {n q : ℕ} (hodd : Odd n)
    (hqS : q ∈ n.primeFactors) (hqF : q % 65537 = 1) : 917519 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqS
  obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form hodd (by norm_num) (by norm_num) hqS hqF
  by_contra hlt; have hj7 : j < 7 := by omega
  interval_cases j
  · rcases hqp.eq_one_or_self_of_dvd 5 ⟨26215, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨87383, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 67 ⟨5869, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 17 ⟨30841, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨218457, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 5 ⟨157289, by omega⟩ with h | h <;> omega

private theorem bound_of_pow_lt {A B C D E F : ℕ} (h1 : A < B) (h2 : C < D) (hC : 0 < C)
    (k : ℕ) (hL : E = A * C ^ k) (hR : F = B * D ^ k) : E < F := by
  rw [hL, hR]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hC k)) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h2.le k))
private theorem pow_1024_bound_917519 : 10 ^ 6105 < 917519 ^ 1024 := by
  have h10 : (0 : ℕ) < 10 := (by norm_num); have h1 : 63632959 * 10 ^ 183 < 917519 ^ 32 := (by norm_num)
  have h2 : 10 ^ 249 < 63632959 ^ 32 := by norm_num
  calc 10 ^ 6105 = 10 ^ 249 * (10 ^ 183) ^ 32 := by rw [← pow_mul, ← pow_add, show 249 + 183 * 32 = 6105 by norm_num]
    _ < 63632959 ^ 32 * (10 ^ 183) ^ 32 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (pow_pos h10 183) 32)
    _ = (63632959 * 10 ^ 183) ^ 32 := (mul_pow _ _ _).symm
    _ ≤ (917519 ^ 32) ^ 32 := Nat.pow_le_pow_left h1.le 32
    _ = 917519 ^ 1024 := by rw [← pow_mul, show 32 * 32 = 1024 by norm_num]

/-- **Record sharp bounds for `F₄ = 65537`**: if `65537 ∣ n`, `65537 ≠ P.p`, and
`P.p % 65537 ≠ 65536`, then `65537² * 917519 ^ 131072 ≤ n`, `10 ^ 781449 < n`, `131075 ≤ Ω n`. -/
theorem fermat_65537_sharp_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hFn : 65537 ∣ n) (hp_ne_neg : P.p % 65537 ≠ 65536) (hFp : 65537 ≠ P.p) :
    65537 ^ 2 * 917519 ^ 131072 ≤ n ∧ 10 ^ 781449 < n ∧ 131075 ≤ cardFactors n := by
  have hF : Nat.Prime 65537 := by norm_num
  have hflux := fermat_flux_law (k := 16) hodd hperf P hF (by norm_num) (by norm_num)
  have hne : P.p % 65537 ≠ 65537 - 1 := hp_ne_neg; simp only [hne, or_false, ↓reduceIte, zero_add] at hflux
  obtain ⟨hb, hΩ⟩ := sharp_bounds_of_collapsed_flux (B := 917519) P hF (by norm_num) hFn hFp hflux
    (fun q hqS hq1 => prime_ge_917519_of_mod_65537 hodd hqS hq1)
  rw [show 2 * (65537 - 1) = 131072 by norm_num] at hb; rw [show 2 * 65537 + 1 = 131075 by norm_num] at hΩ
  exact ⟨hb, lt_of_lt_of_le (bound_of_pow_lt (by norm_num : 10 ^ 9 < 65537 ^ 2) pow_1024_bound_917519
    (pow_pos (by norm_num : (0 : ℕ) < 10) 6105) 128
    (by rw [← pow_mul, ← pow_add, show 9 + 6105 * 128 = 781449 by norm_num])
    (by rw [← pow_mul, show 1024 * 128 = 131072 by norm_num])) hb, hΩ⟩

/-- **Record Euler-prime bounds for `P.p = 65537`**: if `P.p = 65537`, then
`65537 * 917519 ^ 65536 ≤ n`, `10 ^ 390720 < n`, and `65537 ≤ Ω n`. -/
theorem fermat_65537_euler_eq_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hFp : P.p = 65537) :
    65537 * 917519 ^ 65536 ≤ n ∧ 10 ^ 390720 < n ∧ 65537 ≤ cardFactors n := by
  have hF : Nat.Prime 65537 := by norm_num
  have hFn : 65537 ∣ n := hFp ▸ (Nat.mem_primeFactors.mp (euler_prime_mem_primeFactors P)).2.1
  obtain ⟨q, hqS, -, hqF, hdiv⟩ := fermat_support (k := 16) hodd hperf P hF (by norm_num) (by norm_num) hFn (by rw [hFp]; norm_num)
  obtain ⟨hb, hΩ⟩ := single_support_fermat_bounds P hF hFn hqS hqF hdiv (prime_ge_917519_of_mod_65537 hodd hqS hqF)
  rw [show 65537 - 1 = 65536 by norm_num] at hb
  exact ⟨hb, lt_of_lt_of_le (bound_of_pow_lt (by norm_num : 1 < 65537) pow_1024_bound_917519
    (pow_pos (by norm_num : (0 : ℕ) < 10) 6105) 64
    (by rw [one_mul, ← pow_mul, show 6105 * 64 = 390720 by norm_num])
    (by rw [← pow_mul, show 1024 * 64 = 65536 by norm_num])) hb, hΩ⟩

/-! ### Anti-spoof certification on Descartes' spoof (`r = 7, 13`) -/

private theorem not_perfect_of_prime_dvd_not_dvd {n m p q : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime m p) (hn : n = m * p) (hq : 2 * q = p + 1) (hnd : ¬ q ∣ n) : ¬ Nat.Perfect n := fun hperf => by
  have hsig : σ 1 n = 2 * n := by have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf; rwa [sigma_one_apply]
  have h2q : 2 * q ∣ 2 * n := by
    rw [← hsig, hn, isMultiplicative_sigma.map_mul_of_coprime hcop, show σ 1 p = p + 1 from by
      rw [← pow_one p, sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]; ring, ← hq]
    exact dvd_mul_left _ _
  exact hnd (Nat.dvd_of_mul_dvd_mul_left two_pos h2q)

/-- **Anti-spoof `3`-Proth flux filter on `descartesSpoof`**: on `D = 198585576189`,
`eulerProthContrib 7 3 61 1 = 0`, `eulerProthContrib 13 3 61 1 = 0`, the true `3`-Proth flux sums
to `1 < 2 = v_r D` at both `r = 7` and `r = 13`, and `¬ Nat.Perfect D`. -/
theorem descartes_proth_flux_filter :
    let D := (spoofValue descartesSpoof).natAbs
    D = 198585576189 ∧ eulerProthContrib 7 3 61 1 = 0 ∧ eulerProthContrib 13 3 61 1 = 0 ∧
    D.factorization 7 = 2 ∧
    (∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ q % 7 = 1), (D.factorization q + 1).factorization 7) +
      (∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ 7 ∣ q ^ 2 + q + 1 ∧ 3 ∣ D.factorization q + 1),
        ((q ^ 2 + q + 1).factorization 7 + (D.factorization q + 1).factorization 7)) = 1 ∧
    D.factorization 13 = 2 ∧
    (∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ q % 13 = 1), (D.factorization q + 1).factorization 13) +
      (∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ 13 ∣ q ^ 2 + q + 1 ∧ 3 ∣ D.factorization q + 1),
        ((q ^ 2 + q + 1).factorization 13 + (D.factorization q + 1).factorization 13)) = 1 ∧
    ¬ Nat.Perfect D := by
  dsimp only
  have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by unfold descartesSpoof spoofValue; norm_num
  rw [hD]
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by norm_num
  have hp3 : Nat.Prime 3 := (by norm_num); have hp7 : Nat.Prime 7 := (by norm_num)
  have hp11 : Nat.Prime 11 := (by norm_num); have hp13 : Nat.Prime 13 := (by norm_num)
  have hp19 : Nat.Prime 19 := (by norm_num); have hp61 : Nat.Prime 61 := (by norm_num)
  have hpfD : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
    have hpp : ∀ {p : ℕ}, p.Prime → (p ^ 2).primeFactors = {p} := fun hp => by rw [Nat.primeFactors_pow _ two_ne_zero, hp.primeFactors]
    rw [hfact, Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_mul (by positivity) (by positivity), hpp hp3, hpp hp7, hpp hp11, hpp hp13, hpp hp19, hp61.primeFactors]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hfac : ∀ q : ℕ, (198585576189 : ℕ).factorization q = (if q = 3 then 2 else 0) + (if q = 7 then 2 else 0) +
      (if q = 11 then 2 else 0) + (if q = 13 then 2 else 0) + (if q = 19 then 2 else 0) + (if q = 61 then 1 else 0) := fun q => by
    rw [hfact, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity),
      hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow, hp13.factorization_pow, hp19.factorization_pow, hp61.factorization]
    simp only [add_apply, Finsupp.single_apply]
  have hno1 : ∀ {r : ℕ}, (∀ q ∈ ({3, 7, 11, 13, 19, 61} : Finset ℕ), q ≠ 61 → q % r ≠ 1) →
      ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ q % r = 1) = ∅ := fun h => Finset.filter_eq_empty_iff.mpr fun q hq ⟨h1, h2⟩ => h q hq h1 h2
  refine ⟨rfl, ?_, ?_, by rw [hfac 7]; norm_num, ?_, by rw [hfac 13]; norm_num, ?_, ?_⟩
  · simp only [eulerProthContrib, show ¬ (61 % 7 = 1) by norm_num, show ¬ (61 % 7 = 7 - 1) by norm_num, show ¬ (3 ∣ 1 + 1) by norm_num, and_false, ↓reduceIte]
  · simp only [eulerProthContrib, show ¬ (61 % 13 = 1) by norm_num, show ¬ (61 % 13 = 13 - 1) by norm_num, show ¬ (3 ∣ 1 + 1) by norm_num, and_false, ↓reduceIte]
  · rw [hpfD, hno1 (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]
    have hf2 : ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ 7 ∣ q ^ 2 + q + 1 ∧ 3 ∣ (198585576189 : ℕ).factorization q + 1) = {11} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hq, h1, h2, _⟩ => ?_, fun hq => by subst hq; rw [hfac 11]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num, by norm_num, by norm_num⟩⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h1 | norm_num at h2
    rw [hf2, Finset.sum_empty, zero_add, Finset.sum_singleton, hfac 11, show (11 ^ 2 + 11 + 1 : ℕ) = 7 * 19 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply, hp7.factorization_self, prime_fact_zero hp7 hp19 (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  · rw [hpfD, hno1 (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]
    have hf2 : ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ 13 ∣ q ^ 2 + q + 1 ∧ 3 ∣ (198585576189 : ℕ).factorization q + 1) = {3} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hq, h1, h2, _⟩ => ?_, fun hq => by subst hq; rw [hfac 3]; exact ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num⟩⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h1 | norm_num at h2
    rw [hf2, Finset.sum_empty, zero_add, Finset.sum_singleton, hfac 3, show (3 ^ 2 + 3 + 1 : ℕ) = 13 by norm_num, hp13.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  · have hcop : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) 61 := by
      have c := fun {p : ℕ} (hp : p.Prime) (hne : p ≠ 61) => Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hp61).2 hne)
      exact ((((c hp3 (by norm_num)).mul_left (c hp7 (by norm_num))).mul_left (c hp11 (by norm_num))).mul_left (c hp13 (by norm_num))).mul_left (c hp19 (by norm_num))
    refine not_perfect_of_prime_dvd_not_dvd hp61 hcop hfact (by norm_num : 2 * 31 = 61 + 1) fun h31 => ?_
    have hm : 31 ∈ (198585576189 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h31, by norm_num⟩
    rw [hpfD] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h | h | h | h <;> norm_num at h

end Strategy.Proofs
