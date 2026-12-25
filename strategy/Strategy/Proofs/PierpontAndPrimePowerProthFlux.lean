module

public import Strategy.Proofs.ProthAndFermatFluxLaws
public import Strategy.Proofs.PrimePowerCyclotomicConservation
public import Strategy.Proofs.SigmaPowerResidueOrientation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `ℓ^m`-Proth & Pierpont Flux Laws, General `ℓ`-Adic Orientation, and `r = 209953` Records

1. `phiTwoPrimePow`, `orderOf` characterizations (`r ≠ ℓ`), LTE valuations (`Φ_{ℓ^j}`, `Φ_{2ℓ^j}`).
2. Orthogonal `eulerEllPowProthContrib`, `ellPowProth_flux_law`, `pierpont_flux_law`.
3. `ellPowProth_s_level_collapse`, `pierpont_no_nine_collapse_to_phi3`,
   `ellPowProth_full_collapse_universal_dichotomy`, `pierpont_full_collapse_four_mul_upgrade`.
4. General `ℓ`-adic `σ`-graph orientation (`sigma_edge_ell_power_residue`,
   `ell_nonresidue_forces_pow_dvd`, `sigma_ell_adic_filtration_cut`) and obstructions (`109, 37, 101`).
5. Pierpont records at `r = 209953 = 3^8 · 2^5 + 1` (`10^2798474 < n`, `419907 ≤ Ω n`) and
   `descartes_pierpont_flux_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset Strategy
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

/-! ### Local arithmetic helpers -/

private theorem geom_sum_mul_pred' {q m : ℕ} (hq : 1 ≤ q) : (∑ i ∈ range m, q ^ i) * (q - 1) = q ^ m - 1 := by
  have := geom_sum_mul (q : ℤ) m; zify [Nat.one_le_pow m q (by omega), hq]; rw [← this]
private theorem prime_fact_zero' {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r ≠ p) : p.factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hr hp).not.mpr hne)
private theorem euler_mem_pf' {n : ℕ} (P : OddPerfectParams n) : P.p ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, euler_n_ne_zero P⟩
  have h : P.p ∣ P.p ^ P.α * P.m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self P.p (by have := P.hα4; omega)) _
  rwa [← P.hn_eq] at h
private theorem cardFactors_le_of_dvd' {a n : ℕ} (hn0 : n ≠ 0) (hdvd : a ∣ n) : cardFactors a ≤ cardFactors n := by
  obtain ⟨c, hc⟩ := hdvd; rw [hc, cardFactors_mul (fun h => hn0 (by rw [hc, h, zero_mul])) (fun h => hn0 (by rw [hc, h, mul_zero]))]; exact Nat.le_add_right _ _
private theorem odd_prime_mod_one_form' {n r q : ℕ} (hodd : Odd n) (hr : r.Prime) (hr2 : r ≠ 2) (hqS : q ∈ n.primeFactors) (hq1 : q % r = 1) : ∃ j, 1 ≤ j ∧ q = r * (2 * j) + 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hqS; have hqodd := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hqS).2.1
  have hdm := Nat.div_add_mod q r; have hq' : q = r * (q / r) + 1 := by omega
  obtain ⟨j, hj⟩ := (Nat.even_mul.1 (by obtain ⟨c, hc⟩ := hqodd; exact ⟨c, by omega⟩ : Even (r * (q / r)))).resolve_left (Nat.not_even_iff_odd.2 (hr.odd_of_ne_two hr2))
  have hj1 : 1 ≤ j := by by_contra h; have hj0 : j = 0 := (by omega); rw [hj, hj0] at hq'; have := hqp.one_lt; omega
  exact ⟨j, hj1, by rw [hq', hj]; ring⟩
private theorem prime_ge_2r_sub_1 {n r q : ℕ} (hodd : Odd n) (hr : r.Prime) (hr2 : r ≠ 2) (hqS : q ∈ n.primeFactors) (hqneg : q % r = r - 1) : 2 * r - 1 ≤ q := by
  have hqodd := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hqS).2.1; have hdm := Nat.div_add_mod q r; have hr1 := hr.one_le
  have hq1 : q + 1 = r * (q / r + 1) := by rw [Nat.mul_add, mul_one]; omega
  obtain ⟨j, hj⟩ := (Nat.even_mul.1 (by rw [← hq1]; obtain ⟨c, hc⟩ := hqodd; exact ⟨c + 1, by omega⟩ : Even (r * (q / r + 1)))).resolve_left (Nat.not_even_iff_odd.2 (hr.odd_of_ne_two hr2))
  have hj1 : 1 ≤ j := by cases j with | zero => simp at hj | succ j => exact Nat.succ_pos j
  have := Nat.mul_le_mul_left r (by omega : 2 ≤ q / r + 1); omega
private theorem neg_one_ne_one_zmod' {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) : (-1 : ZMod r) ≠ 1 := fun h =>
  hr2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp (by
    have h11 : (1 : ZMod r) + 1 = 0 := (congrArg (· + 1) h.symm).trans (neg_add_cancel 1); simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11)))
private theorem orderOf_eq_one_iff_mod_one {r q : ℕ} (hr : r.Prime) : orderOf (q : ZMod r) = 1 ↔ q % r = 1 := by
  have : Fact r.Prime := ⟨hr⟩; rw [orderOf_eq_one_iff, ← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.one_lt]
private theorem orderOf_eq_two_iff_mod_neg_one {r q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : orderOf (q : ZMod r) = 2 ↔ q % r = r - 1 := by
  have : Fact r.Prime := ⟨hr⟩; have hr1 := hr.one_lt
  have hneg : (q : ZMod r) = -1 ↔ q % r = r - 1 := ⟨fun h => by
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (q + 1) r).mp (by push_cast; rw [h, neg_add_cancel])
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega : t ≠ 0)
    rw [show q = r * t' + (r - 1) by rw [Nat.mul_succ] at ht; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)],
    fun h => eq_neg_of_add_eq_zero_left (by
      have h0 : ((q + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h, Nat.mod_eq_of_lt hr1, show r - 1 + 1 = r by omega, Nat.mod_self]))
      push_cast at h0; exact h0)⟩
  rw [← hneg]
  exact ⟨fun h => (sq_eq_one_iff.mp (by rw [← h]; exact pow_orderOf_eq_one _)).resolve_left (fun h1 => absurd (orderOf_eq_one_iff.mpr h1) (by omega)),
    fun hm1 => ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one (by rw [hm1, neg_one_sq]))).resolve_left (fun h1 => neg_one_ne_one_zmod' hr2 (hm1.symm.trans (orderOf_eq_one_iff.mp h1)))⟩
private theorem pow_eq_one_of_dvd_sigma {r q a : ℕ} (hr : r.Prime) (hq : q.Prime) (h : r ∣ σ 1 (q ^ a)) : (q : ZMod r) ^ (a + 1) = 1 ∧ (q : ZMod r) ≠ 0 := by
  have : Fact r.Prime := ⟨hr⟩; have h0 : ((σ 1 (q ^ a) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [sigma_one_apply_prime_pow hq] at h0; push_cast at h0
  have hN : (q : ZMod r) ^ (a + 1) = 1 := sub_eq_zero.mp (by have hg := geom_sum_mul (q : ZMod r) (a + 1); rw [h0, zero_mul] at hg; exact hg.symm)
  exact ⟨hN, fun hx => by rw [hx, zero_pow (Nat.succ_ne_zero a)] at hN; exact zero_ne_one hN⟩
private theorem val_sigma_of_dvd_pow_sub {r q d a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hq : q.Prime)
    (hd0 : d ≠ 0) (hdvd : r ∣ q ^ d - 1) (hnd_q1 : ¬ r ∣ q - 1) (hda : d ∣ a + 1) (hdf : d.factorization r = 0) :
    (σ 1 (q ^ a)).factorization r = (q ^ d - 1).factorization r + (a + 1).factorization r := by
  have := Fact.mk hr; obtain ⟨t, ht⟩ := hda; have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hlt : 1 < q ^ d := Nat.one_lt_pow hd0 hq.one_lt
  have hnd : ¬ r ∣ q ^ d := fun h => hr.not_dvd_one (by have h1 := Nat.dvd_sub h hdvd; rwa [show q ^ d - (q ^ d - 1) = 1 by omega] at h1)
  have hlte := Nat.multiplicity_pow_sub_pow (hr.odd_of_ne_two hr2) hlt hdvd hnd ht0
  rw [one_pow, ← pow_mul, ← ht, ← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr] at hlte
  have h1 := congrArg (fun x => x.factorization r) (by rw [sigma_one_apply_prime_pow hq]; exact geom_sum_mul_pred' hq.one_le : σ 1 (q ^ a) * (q - 1) = q ^ (a + 1) - 1)
  rw [Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ hq.ne_zero)).ne' (Nat.sub_ne_zero_of_lt hq.one_lt), add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_q1, add_zero, hlte] at h1
  rw [h1, ht, Nat.factorization_mul hd0 ht0, add_apply, hdf, zero_add]

/-! ### Block 1 — `phiTwoPrimePow`, `orderOf` characterization, and LTE valuations -/

/-- Pure-`ℕ` cyclotomic factor `Φ_{2·ℓ^j}(q) = (q ^ (ℓ ^ j) + 1) / (q ^ (ℓ ^ (j - 1)) + 1)`. -/
@[expose] def phiTwoPrimePow (ℓ j q : ℕ) : ℕ := (q ^ (ℓ ^ j) + 1) / (q ^ (ℓ ^ (j - 1)) + 1)
private theorem int_mul_alt_geom_sum {ℓ j q : ℕ} (hℓ : Odd ℓ) (hj : 1 ≤ j) :
    ((q ^ (ℓ ^ (j - 1)) + 1 : ℕ) : ℤ) * (∑ i ∈ range ℓ, (-(q ^ (ℓ ^ (j - 1)) : ℤ)) ^ i) = ((q ^ (ℓ ^ j) + 1 : ℕ) : ℤ) := by
  set A : ℕ := q ^ (ℓ ^ (j - 1)); have hAℓ : A ^ ℓ = q ^ (ℓ ^ j) := by dsimp only [A]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]
  have hg := geom_sum_mul (-(A : ℤ)) ℓ; rw [hℓ.neg_pow] at hg
  have h1 : ((A : ℤ) + 1) * ∑ i ∈ range ℓ, (-(A : ℤ)) ^ i = (A : ℤ) ^ ℓ + 1 := by linarith
  simpa [A, ← hAℓ] using h1
/-- Exact product identity `(q ^ (ℓ ^ (j - 1)) + 1) * Φ_{2·ℓ^j}(q) = q ^ (ℓ ^ j) + 1`. -/
theorem mul_phiTwoPrimePow {ℓ j q : ℕ} (hℓ : Odd ℓ) (hj : 1 ≤ j) : (q ^ (ℓ ^ (j - 1)) + 1) * phiTwoPrimePow ℓ j q = q ^ (ℓ ^ j) + 1 :=
  Nat.mul_div_cancel' (Int.ofNat_dvd.mp ⟨_, (int_mul_alt_geom_sum hℓ hj).symm⟩)
/-- Exact `ℤ`-cast alternating sum identity for `Φ_{2·ℓ^j}(q)`. -/
theorem intCast_phiTwoPrimePow {ℓ j q : ℕ} (hℓ : Odd ℓ) (hj : 1 ≤ j) : (phiTwoPrimePow ℓ j q : ℤ) = ∑ i ∈ range ℓ, (-(q ^ (ℓ ^ (j - 1)) : ℤ)) ^ i :=
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by rw [← Nat.cast_mul, mul_phiTwoPrimePow hℓ hj, int_mul_alt_geom_sum hℓ hj])

/-- Exact `orderOf` characterization for `Φ_{ℓ^j}(q)` (requires `r ≠ ℓ`). -/
theorem dvd_phiPrimePow_iff_orderOf {r ℓ j q : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime) (hrℓ : r ≠ ℓ) (hj : 1 ≤ j) :
    r ∣ phiPrimePow ℓ j q ↔ orderOf (q : ZMod r) = ℓ ^ j := by
  have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r); set A : ZMod r := x ^ (ℓ ^ (j - 1))
  have hAℓ : A ^ ℓ = x ^ (ℓ ^ j) := by rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]
  have hcast : ((phiPrimePow ℓ j q : ℕ) : ZMod r) = ∑ i ∈ range ℓ, A ^ i := by rw [phiPrimePow_eq_geom_sum, Nat.cast_sum]; simp only [Nat.cast_pow, x, A]
  have hlt : ℓ ^ (j - 1) < ℓ ^ j := Nat.pow_lt_pow_right hℓ.one_lt (by omega)
  rw [← ZMod.natCast_eq_zero_iff, hcast]
  refine ⟨fun hsum => ?_, fun hord => ?_⟩
  · have hpow : x ^ (ℓ ^ j) = 1 := sub_eq_zero.mp (by have hg := geom_sum_mul A ℓ; rw [hsum, zero_mul, hAℓ] at hg; exact hg.symm)
    have hA1 : A ≠ 1 := fun h1 => by rw [h1] at hsum; simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum; exact hrℓ ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp ((ZMod.natCast_eq_zero_iff ℓ r).mp hsum))
    obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one hpow)
    have htj : t = j := by by_contra hne; exact hA1 (orderOf_dvd_iff_pow_eq_one.mp (ht_eq ▸ pow_dvd_pow ℓ (by omega : t ≤ j - 1)))
    rw [ht_eq, htj]
  · rcases mul_eq_zero.mp (by rw [geom_sum_mul, hAℓ, ← hord, pow_orderOf_eq_one, sub_self] : (∑ i ∈ range ℓ, A ^ i) * (A - 1) = 0) with hs | hA1
    · exact hs
    · exact absurd (Nat.le_of_dvd (pow_pos hℓ.pos _) (hord ▸ orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hA1))) (by omega)

/-- Exact `orderOf` characterization for `Φ_{2·ℓ^j}(q)` (requires `r ≠ 2`, `ℓ ≠ 2`, `r ≠ ℓ`). -/
theorem dvd_phiTwoPrimePow_iff_orderOf {r ℓ j q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hrℓ : r ≠ ℓ) (hj : 1 ≤ j) :
    r ∣ phiTwoPrimePow ℓ j q ↔ orderOf (q : ZMod r) = 2 * ℓ ^ j := by
  have : Fact r.Prime := ⟨hr⟩; have hℓodd := hℓ.odd_of_ne_two hℓ2; set x : ZMod r := (q : ZMod r); set A : ZMod r := x ^ (ℓ ^ (j - 1))
  have hAℓ : A ^ ℓ = x ^ (ℓ ^ j) := by rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]
  have hcast : ((phiTwoPrimePow ℓ j q : ℕ) : ZMod r) = ∑ i ∈ range ℓ, (-A) ^ i := by rw [← Int.cast_natCast (R := ZMod r), intCast_phiTwoPrimePow hℓodd hj]; push_cast; simp only [x, A]
  have hgeom : (∑ i ∈ range ℓ, (-A) ^ i) * (A + 1) = x ^ (ℓ ^ j) + 1 := by
    have hg := geom_sum_mul (-A) ℓ; rw [hℓodd.neg_pow, hAℓ] at hg
    have h1 : (∑ i ∈ range ℓ, (-A) ^ i) * (-(A + 1)) = -(x ^ (ℓ ^ j) + 1) := by rw [show -(A + 1) = -A - 1 by ring, hg]; ring
    rw [mul_neg] at h1; exact neg_inj.mp h1
  have hlt : ℓ ^ (j - 1) < ℓ ^ j := Nat.pow_lt_pow_right hℓ.one_lt (by omega); have hℓpos := pow_pos hℓ.pos (j - 1)
  rw [← ZMod.natCast_eq_zero_iff, hcast]
  refine ⟨fun hsum => ?_, fun hord => ?_⟩
  · have hpow : x ^ (ℓ ^ j) = -1 := by rw [hsum, zero_mul] at hgeom; exact eq_neg_of_add_eq_zero_left hgeom.symm
    have hAneg : A ≠ -1 := fun h1 => by rw [h1, neg_neg] at hsum; simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum; exact hrℓ ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp ((ZMod.natCast_eq_zero_iff ℓ r).mp hsum))
    have hord_dvd : orderOf x ∣ 2 * ℓ ^ j := orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hpow, neg_one_sq])
    obtain ⟨d, hd⟩ : 2 ∣ orderOf x := by by_contra hnd; exact neg_one_ne_one_zmod' hr2 (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hord_dvd)))
    obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hℓ).mp ((mul_dvd_mul_iff_left two_ne_zero).mp (hd ▸ hord_dvd))
    have htj : t = j := by
      by_contra hne
      rcases sq_eq_one_iff.mp (show A ^ 2 = 1 by rw [← pow_mul, mul_comm]; exact orderOf_dvd_iff_pow_eq_one.mp (hd ▸ ht_eq ▸ mul_dvd_mul_left 2 (pow_dvd_pow ℓ (by omega : t ≤ j - 1)))) with hA1 | hAm1
      · exact neg_one_ne_one_zmod' hr2 (hpow.symm.trans (by rw [← hAℓ, hA1, one_pow]))
      · exact hAneg hAm1
    rw [hd, ht_eq, htj]
  · have hpow : x ^ (ℓ ^ j) = -1 := (sq_eq_one_iff.mp (by rw [← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one])).resolve_left fun h1 => by
      have := Nat.le_of_dvd (pow_pos hℓ.pos _) (hord ▸ orderOf_dvd_of_pow_eq_one h1); have := pow_pos hℓ.pos j; omega
    rw [hpow, neg_add_cancel] at hgeom
    rcases mul_eq_zero.mp hgeom with hs | hA1
    · exact hs
    · have := Nat.le_of_dvd (by omega : 0 < 2 * ℓ ^ (j - 1)) (hord ▸ orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul]; change A ^ 2 = 1; rw [eq_neg_of_add_eq_zero_left hA1, neg_one_sq])); omega

/-- LTE `r`-adic valuation of `σ 1 (q ^ a)` at `r ∣ Φ_{ℓ^j}(q)` with `ℓ ^ j ∣ a + 1`. -/
theorem val_sigma_of_dvd_phiPrimePow {r ℓ j q a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hℓ : ℓ.Prime)
    (hrℓ : r ≠ ℓ) (hj : 1 ≤ j) (hq : q.Prime) (hdiv : r ∣ phiPrimePow ℓ j q) (hℓa : ℓ ^ j ∣ a + 1) :
    (σ 1 (q ^ a)).factorization r = (phiPrimePow ℓ j q).factorization r + (a + 1).factorization r := by
  have : Fact r.Prime := ⟨hr⟩; have hord := (dvd_phiPrimePow_iff_orderOf hr hℓ hrℓ hj).mp hdiv
  set A : ℕ := q ^ (ℓ ^ (j - 1)); have hA1 : 1 < A := Nat.one_lt_pow (pow_ne_zero _ hℓ.ne_zero) hq.one_lt
  have hgeom : phiPrimePow ℓ j q * (A - 1) = q ^ (ℓ ^ j) - 1 := by rw [phiPrimePow_eq_geom_sum, geom_sum_mul_pred' hA1.le]; congr 1; dsimp only [A]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]
  have hnd_A1 : ¬ r ∣ A - 1 := fun h => by
    have h0 : ((A - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h; rw [Nat.cast_sub hA1.le, Nat.cast_one] at h0
    have := Nat.le_of_dvd (pow_pos hℓ.pos _) (hord ▸ orderOf_dvd_of_pow_eq_one (by simpa [A, Nat.cast_pow] using sub_eq_zero.mp h0))
    have := Nat.pow_lt_pow_right hℓ.one_lt (by omega : j - 1 < j); omega
  have hnd_q1 : ¬ r ∣ q - 1 := fun h => hnd_A1 (by rw [← geom_sum_mul_pred' (m := ℓ ^ (j - 1)) hq.one_le]; exact Dvd.dvd.mul_left h _)
  have hdf : (ℓ ^ j).factorization r = 0 := by rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, prime_fact_zero' hr hℓ hrℓ, mul_zero]
  rw [val_sigma_of_dvd_pow_sub hr hr2 hq (pow_ne_zero j hℓ.ne_zero) (hgeom ▸ Dvd.dvd.mul_right hdiv _) hnd_q1 hℓa hdf,
    ← hgeom, Nat.factorization_mul (phiPrimePow_pos hℓ.pos).ne' (Nat.sub_ne_zero_of_lt hA1), add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_A1, add_zero]

/-- LTE `r`-adic valuation of `σ 1 (p ^ α)` at `r ∣ Φ_{2·ℓ^j}(p)` with `ℓ ^ j ∣ α + 1` and `Odd α`. -/
theorem val_sigma_of_dvd_phiTwoPrimePow {r ℓ j p α : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hrℓ : r ≠ ℓ) (hj : 1 ≤ j) (hp : p.Prime) (hdiv : r ∣ phiTwoPrimePow ℓ j p) (hℓα : ℓ ^ j ∣ α + 1) (hα : Odd α) :
    (σ 1 (p ^ α)).factorization r = (phiTwoPrimePow ℓ j p).factorization r + (α + 1).factorization r := by
  have : Fact r.Prime := ⟨hr⟩; have hord := (dvd_phiTwoPrimePow_iff_orderOf hr hr2 hℓ hℓ2 hrℓ hj).mp hdiv
  have h2ℓα : 2 * ℓ ^ j ∣ α + 1 := (((Nat.coprime_primes Nat.prime_two hℓ).mpr hℓ2.symm).pow_right j).mul_dvd_of_dvd_of_dvd (by obtain ⟨c, hc⟩ := hα; exact ⟨c + 1, by omega⟩) hℓα
  set A : ℕ := p ^ (ℓ ^ (j - 1)); set B : ℕ := p ^ (ℓ ^ j); have hB1 : 1 < B := Nat.one_lt_pow (pow_ne_zero j hℓ.ne_zero) hp.one_lt
  have hsq : p ^ (2 * ℓ ^ j) - 1 = (B - 1) * (B + 1) := by rw [show p ^ (2 * ℓ ^ j) = B ^ 2 by dsimp only [B]; rw [← pow_mul, mul_comm]]; zify [hB1.le, Nat.one_le_pow 2 B (by omega)]; ring
  have hBadd : (A + 1) * phiTwoPrimePow ℓ j p = B + 1 := mul_phiTwoPrimePow (hℓ.odd_of_ne_two hℓ2) hj
  have hdvd_Badd : r ∣ B + 1 := hBadd ▸ Dvd.dvd.mul_left hdiv _
  have hnd_Bsub : ¬ r ∣ B - 1 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (by have h2 := Nat.dvd_sub hdvd_Badd h; rwa [show (B + 1) - (B - 1) = 2 by omega] at h2))
  have hnd_p1 : ¬ r ∣ p - 1 := fun h => hnd_Bsub (by rw [← geom_sum_mul_pred' (m := ℓ ^ j) hp.one_le]; exact Dvd.dvd.mul_left h _)
  have hnd_Aadd : ¬ r ∣ A + 1 := fun h => by
    have h0 : ((A + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h; push_cast at h0
    have hAm1 : (p : ZMod r) ^ (ℓ ^ (j - 1)) = -1 := by simpa [A] using eq_neg_of_add_eq_zero_left h0
    have := Nat.le_of_dvd (mul_pos two_pos (pow_pos hℓ.pos _)) (hord ▸ orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hAm1, neg_one_sq]))
    have := Nat.pow_lt_pow_right hℓ.one_lt (by omega : j - 1 < j); omega
  have hphi_ne0 : phiTwoPrimePow ℓ j p ≠ 0 := fun h0 => by rw [h0, mul_zero] at hBadd; omega
  have hdf : (2 * ℓ ^ j).factorization r = 0 := by rw [Nat.factorization_mul two_ne_zero (pow_ne_zero j hℓ.ne_zero), add_apply, prime_fact_zero' hr Nat.prime_two hr2, Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, prime_fact_zero' hr hℓ hrℓ, mul_zero, add_zero]
  rw [val_sigma_of_dvd_pow_sub hr hr2 hp (mul_ne_zero two_ne_zero (pow_ne_zero j hℓ.ne_zero)) (hsq ▸ Dvd.dvd.mul_left hdvd_Badd _) hnd_p1 h2ℓα hdf,
    hsq, Nat.factorization_mul (Nat.sub_ne_zero_of_lt hB1) (by omega), add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_Bsub, zero_add,
    ← hBadd, Nat.factorization_mul (by omega) hphi_ne0, add_apply, Nat.factorization_eq_zero_of_not_dvd hnd_Aadd, zero_add]

/-! ### Block 2 — Orthogonal `eulerEllPowProthContrib` & `ℓ^m`-Proth / Pierpont flux laws -/

/-- Orthogonal `r`-adic contribution of `p ^ α` at an `ℓ^m`-Proth prime `r = ℓ ^ m * 2 ^ k + 1`. -/
@[expose] def eulerEllPowProthContrib (r ℓ m p α : ℕ) : ℕ :=
  (if p % r = 1 then (α + 1).factorization r else 0) + (if p % r = r - 1 then (p + 1).factorization r + (α + 1).factorization r else 0) +
  (∑ j ∈ Icc 1 m, if r ∣ phiPrimePow ℓ j p ∧ ℓ ^ j ∣ α + 1 then (phiPrimePow ℓ j p).factorization r + (α + 1).factorization r else 0) +
  (∑ j ∈ Icc 1 m, if r ∣ phiTwoPrimePow ℓ j p ∧ ℓ ^ j ∣ α + 1 then (phiTwoPrimePow ℓ j p).factorization r + (α + 1).factorization r else 0)

private theorem ellPowProth_params {r ℓ m k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = ℓ ^ m * 2 ^ k + 1) : r ≠ 2 ∧ r ≠ ℓ ∧ 7 ≤ r := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have := Nat.mul_le_mul (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hℓ.pos hm)) (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)); omega
private theorem ellPowProth_orderOf_cases {r ℓ m k q a : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hq : q.Prime) (hdvd : r ∣ σ 1 (q ^ a)) (h4 : ¬ 4 ∣ a + 1) :
    (orderOf (q : ZMod r) = 1 ∨ orderOf (q : ZMod r) = 2 ∨ (∃ j ∈ Icc 1 m, (orderOf (q : ZMod r) = ℓ ^ j ∨ orderOf (q : ZMod r) = 2 * ℓ ^ j) ∧ ℓ ^ j ∣ a + 1)) ∧
    (Even a → orderOf (q : ZMod r) = 1 ∨ ∃ j ∈ Icc 1 m, orderOf (q : ZMod r) = ℓ ^ j ∧ ℓ ^ j ∣ a + 1) := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨hN, hq0⟩ := pow_eq_one_of_dvd_sigma hr hq hdvd; have hord_a := orderOf_dvd_of_pow_eq_one hN
  have hord_r : orderOf (q : ZMod r) ∣ ℓ ^ m * 2 ^ k := by have := ZMod.orderOf_dvd_card_sub_one hq0; rwa [show r - 1 = ℓ ^ m * 2 ^ k by omega] at this
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hord_r; obtain ⟨j, hjm, hj⟩ := (Nat.dvd_prime_pow hℓ).mp hu; obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  have hu_a : ℓ ^ j ∣ a + 1 := (hj ▸ (huv ▸ dvd_mul_right u v)).trans hord_a; have hv_a : 2 ^ e ∣ a + 1 := (he ▸ (huv ▸ dvd_mul_left v u)).trans hord_a
  refine ⟨?_, fun hev => ?_⟩
  · have he1 : e ≤ 1 := by by_contra hgt; exact h4 ((show 4 ∣ 2 ^ e from (by norm_num : (4 : ℕ) = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega)).trans hv_a)
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> (rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1)
    · exact Or.inl (by rw [← huv, hj, he]; simp)
    · exact Or.inr (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, Or.inl (by rw [← huv, hj, he]; simp), hu_a⟩)
    · exact Or.inr (Or.inl (by rw [← huv, hj, he]; simp))
    · exact Or.inr (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, Or.inr (by rw [← huv, hj, he]; ring), hu_a⟩)
  · have he0 : e = 0 := by by_contra hne; have := ((pow_one 2 ▸ pow_dvd_pow 2 (by omega : 1 ≤ e)).trans hv_a); obtain ⟨c, hc⟩ := hev; omega
    rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · exact Or.inl (by rw [← huv, hj, he, he0]; simp)
    · exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, by rw [← huv, hj, he, he0]; simp, hu_a⟩
private theorem sum_ite_eq_zero' {s : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {g : ℕ → ℕ} (h : ∀ j ∈ s, ¬ P j) : ∑ j ∈ s, (if P j then g j else 0) = 0 :=
  Finset.sum_eq_zero fun j hj => by simp only [h j hj, ↓reduceIte]
private theorem sum_ite_eq_single' {s : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {g : ℕ → ℕ} {j₀ : ℕ}
    (hj₀ : j₀ ∈ s) (hP : P j₀) (huniq : ∀ j ∈ s, P j → j = j₀) : ∑ j ∈ s, (if P j then g j else 0) = g j₀ := by
  rw [Finset.sum_eq_single j₀ (fun j hj hne => by simp only [show ¬ P j from fun hp => hne (huniq j hj hp), ↓reduceIte]) (fun h => absurd hj₀ h)]; simp only [hP, ↓reduceIte]

private theorem val_sigma_ellPowProth_euler {r ℓ m k p α : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hp : p.Prime) (hα : α % 4 = 1) :
    (σ 1 (p ^ α)).factorization r = eulerEllPowProthContrib r ℓ m p α := by
  obtain ⟨hr2, hrℓ, hr7⟩ := ellPowProth_params hℓ hℓ2 hm hk hr_eq; have hαo : Odd α := ⟨α / 2, by omega⟩
  have h1 := orderOf_eq_one_iff_mod_one (q := p) hr; have h2 := orderOf_eq_two_iff_mod_neg_one (q := p) hr hr2
  have hp1 : ∀ j ∈ Icc 1 m, r ∣ phiPrimePow ℓ j p ↔ orderOf (p : ZMod r) = ℓ ^ j := fun j hj => dvd_phiPrimePow_iff_orderOf hr hℓ hrℓ (Finset.mem_Icc.mp hj).1
  have hp2 : ∀ j ∈ Icc 1 m, r ∣ phiTwoPrimePow ℓ j p ↔ orderOf (p : ZMod r) = 2 * ℓ ^ j := fun j hj => dvd_phiTwoPrimePow_iff_orderOf hr hr2 hℓ hℓ2 hrℓ (Finset.mem_Icc.mp hj).1
  have hgt2 : ∀ j, 1 ≤ j → 2 < ℓ ^ j := fun j hj => lt_of_lt_of_le (by rw [pow_one]; have := hℓ.two_le; omega : 2 < ℓ ^ 1) (Nat.pow_le_pow_right hℓ.pos hj)
  have hℓinj : ∀ {a b}, ℓ ^ a = ℓ ^ b → a = b := fun h => Nat.pow_right_injective hℓ.two_le h
  unfold eulerEllPowProthContrib
  by_cases hc1 : p % r = 1
  · have ho := h1.mpr hc1
    rw [sum_ite_eq_zero' (fun j hj h => by have := (hp1 j hj).mp h.1; have := hgt2 j (Finset.mem_Icc.mp hj).1; omega), sum_ite_eq_zero' (fun j hj h => by have := (hp2 j hj).mp h.1; have := hgt2 j (Finset.mem_Icc.mp hj).1; omega)]
    simp only [hc1, show ¬ (1 = r - 1) by omega, ↓reduceIte, add_zero]; exact val_sigma_of_mod_one hr hr2 hp hc1
  · by_cases hc2 : p % r = r - 1
    · have ho := h2.mpr hc2
      rw [sum_ite_eq_zero' (fun j hj h => by have := (hp1 j hj).mp h.1; have := hgt2 j (Finset.mem_Icc.mp hj).1; omega), sum_ite_eq_zero' (fun j hj h => by have := (hp2 j hj).mp h.1; have := hgt2 j (Finset.mem_Icc.mp hj).1; omega)]
      simp only [hc2, show ¬ (r - 1 = 1) by omega, ↓reduceIte, zero_add, add_zero]; exact val_sigma_of_mod_neg_one hr hr2 hp hc2 hαo
    · by_cases hc3 : ∃ j ∈ Icc 1 m, r ∣ phiPrimePow ℓ j p ∧ ℓ ^ j ∣ α + 1
      · obtain ⟨j₀, hj₀, hdvd₀, hℓ₀⟩ := hc3; have ho := (hp1 j₀ hj₀).mp hdvd₀
        rw [sum_ite_eq_single' hj₀ ⟨hdvd₀, hℓ₀⟩ (fun j hj h => hℓinj (((hp1 j hj).mp h.1).symm.trans ho)), sum_ite_eq_zero' (fun j hj h => by have := (hp2 j hj).mp h.1; obtain ⟨c, hc⟩ : Odd (ℓ ^ j₀) := (hℓ.odd_of_ne_two hℓ2).pow; omega)]
        simp only [hc1, hc2, ↓reduceIte, zero_add, add_zero]; exact val_sigma_of_dvd_phiPrimePow hr hr2 hℓ hrℓ (Finset.mem_Icc.mp hj₀).1 hp hdvd₀ hℓ₀
      · by_cases hc4 : ∃ j ∈ Icc 1 m, r ∣ phiTwoPrimePow ℓ j p ∧ ℓ ^ j ∣ α + 1
        · obtain ⟨j₀, hj₀, hdvd₀, hℓ₀⟩ := hc4; have ho := (hp2 j₀ hj₀).mp hdvd₀
          rw [sum_ite_eq_zero' (fun j hj h => hc3 ⟨j, hj, h⟩), sum_ite_eq_single' hj₀ ⟨hdvd₀, hℓ₀⟩ (fun j hj h => hℓinj (Nat.eq_of_mul_eq_mul_left two_pos (((hp2 j hj).mp h.1).symm.trans ho)))]
          simp only [hc1, hc2, ↓reduceIte, zero_add]; exact val_sigma_of_dvd_phiTwoPrimePow hr hr2 hℓ hℓ2 hrℓ (Finset.mem_Icc.mp hj₀).1 hp hdvd₀ hℓ₀ hαo
        · rw [sum_ite_eq_zero' (fun j hj h => hc3 ⟨j, hj, h⟩), sum_ite_eq_zero' (fun j hj h => hc4 ⟨j, hj, h⟩)]; simp only [hc1, hc2, ↓reduceIte, add_zero]
          refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
          rcases (ellPowProth_orderOf_cases hr hℓ hr_eq hp hdvd (by omega)).1 with ho1 | ho2 | ⟨j, hj, ho1 | ho2, hℓj⟩ <;> [exact hc1 (h1.mp ho1); exact hc2 (h2.mp ho2); exact hc3 ⟨j, hj, (hp1 j hj).mpr ho1, hℓj⟩; exact hc4 ⟨j, hj, (hp2 j hj).mpr ho2, hℓj⟩]

private theorem val_sigma_ellPowProth_non_euler {r ℓ m k q a : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hq : q.Prime) (ha : Even a) :
    (σ 1 (q ^ a)).factorization r = (if q % r = 1 then (a + 1).factorization r else 0) +
      ∑ j ∈ Icc 1 m, if r ∣ phiPrimePow ℓ j q ∧ ℓ ^ j ∣ a + 1 then (phiPrimePow ℓ j q).factorization r + (a + 1).factorization r else 0 := by
  obtain ⟨hr2, hrℓ, -⟩ := ellPowProth_params hℓ hℓ2 hm hk hr_eq; have h1 := orderOf_eq_one_iff_mod_one (q := q) hr
  have hp1 : ∀ j ∈ Icc 1 m, r ∣ phiPrimePow ℓ j q ↔ orderOf (q : ZMod r) = ℓ ^ j := fun j hj => dvd_phiPrimePow_iff_orderOf hr hℓ hrℓ (Finset.mem_Icc.mp hj).1
  by_cases hc1 : q % r = 1
  · have ho := h1.mpr hc1; rw [sum_ite_eq_zero' (fun j hj h => by have := (hp1 j hj).mp h.1; have := one_lt_pow₀ hℓ.one_lt (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0); omega)]
    simp only [hc1, ↓reduceIte, add_zero]; exact val_sigma_of_mod_one hr hr2 hq hc1
  · by_cases hc3 : ∃ j ∈ Icc 1 m, r ∣ phiPrimePow ℓ j q ∧ ℓ ^ j ∣ a + 1
    · obtain ⟨j₀, hj₀, hdvd₀, hℓ₀⟩ := hc3; have ho := (hp1 j₀ hj₀).mp hdvd₀
      rw [sum_ite_eq_single' hj₀ ⟨hdvd₀, hℓ₀⟩ (fun j hj h => Nat.pow_right_injective hℓ.two_le (((hp1 j hj).mp h.1).symm.trans ho))]
      simp only [hc1, ↓reduceIte, zero_add]; exact val_sigma_of_dvd_phiPrimePow hr hr2 hℓ hrℓ (Finset.mem_Icc.mp hj₀).1 hq hdvd₀ hℓ₀
    · rw [sum_ite_eq_zero' (fun j hj h => hc3 ⟨j, hj, h⟩)]; simp only [hc1, ↓reduceIte, add_zero]
      refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
      rcases (ellPowProth_orderOf_cases hr hℓ hr_eq hq hdvd (by obtain ⟨c, hc⟩ := ha; omega)).2 ha with ho1 | ⟨j, hj, ho, hℓj⟩ <;> [exact hc1 (h1.mp ho1); exact hc3 ⟨j, hj, (hp1 j hj).mpr ho, hℓj⟩]

/-- **Exact `ℓ^m`-Proth flux law** at any prime `r = ℓ ^ m * 2 ^ k + 1` (`ℓ` odd prime, `1 ≤ m, k`). -/
theorem ellPowProth_flux_law {n r ℓ m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = ℓ ^ m * 2 ^ k + 1) :
    n.factorization r = eulerEllPowProthContrib r ℓ m P.p P.α +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ j ∈ Icc 1 m, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ phiPrimePow ℓ j q ∧ ℓ ^ j ∣ n.factorization q + 1), ((phiPrimePow ℓ j q).factorization r + (n.factorization q + 1).factorization r) := by
  obtain ⟨hr2, -, -⟩ := ellPowProth_params hℓ hℓ2 hm hk hr_eq
  rw [← valuation_conservation hodd hperf hr hr2, ← Finset.add_sum_erase _ _ (euler_mem_pf' P), factorization_euler_prime P, val_sigma_ellPowProth_euler hr hℓ hℓ2 hm hk hr_eq P.hp_prime P.hα4, add_assoc]
  congr 1
  rw [Finset.sum_congr rfl fun q hq => by obtain ⟨hqne, hqS⟩ := Finset.mem_erase.mp hq; exact val_sigma_ellPowProth_non_euler hr hℓ hℓ2 hm hk hr_eq (Nat.prime_of_mem_primeFactors hqS) (even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hqS) hqne),
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm]
  congr 1
  · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  · refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_filter]; congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto

/-- **Exact Pierpont flux law**: specialization of `ellPowProth_flux_law` to `r = 3 ^ m * 2 ^ k + 1`. -/
theorem pierpont_flux_law {n r m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = 3 ^ m * 2 ^ k + 1) :
    n.factorization r = eulerEllPowProthContrib r 3 m P.p P.α +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ j ∈ Icc 1 m, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ phiPrimePow 3 j q ∧ 3 ^ j ∣ n.factorization q + 1), ((phiPrimePow 3 j q).factorization r + (n.factorization q + 1).factorization r) :=
  ellPowProth_flux_law hodd hperf P hr Nat.prime_three (by decide) hm hk hr_eq

/-! ### Block 3 — Multi-level collapses, universal dichotomy, and `4r + 1` Pierpont upgrade -/

/-- **Multi-level `s`-collapse**: if `1 ≤ s ≤ m` and `∀ q ∣ n, ¬ ℓ^s ∣ a_q + 1`, all strata `j ≥ s` vanish. -/
theorem ellPowProth_s_level_collapse {n r ℓ m k s : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hs1 : 1 ≤ s) (hsm : s ≤ m) (hnos : ∀ q ∈ n.primeFactors, ¬ ℓ ^ s ∣ n.factorization q + 1) :
    n.factorization r = eulerEllPowProthContrib r ℓ (s - 1) P.p P.α +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ j ∈ Icc 1 (s - 1), ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ phiPrimePow ℓ j q ∧ ℓ ^ j ∣ n.factorization q + 1), ((phiPrimePow ℓ j q).factorization r + (n.factorization q + 1).factorization r) := by
  have hnoα : ¬ ℓ ^ s ∣ P.α + 1 := by have := hnos P.p (euler_mem_pf' P); rwa [factorization_euler_prime P] at this
  have hsub : Icc 1 (s - 1) ⊆ Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
  have heul : eulerEllPowProthContrib r ℓ m P.p P.α = eulerEllPowProthContrib r ℓ (s - 1) P.p P.α := by
    unfold eulerEllPowProthContrib
    have hkill : ∀ (f : ℕ → Prop) [DecidablePred f] (g : ℕ → ℕ), ∑ j ∈ Icc 1 m, (if f j ∧ ℓ ^ j ∣ P.α + 1 then g j else 0) = ∑ j ∈ Icc 1 (s - 1), (if f j ∧ ℓ ^ j ∣ P.α + 1 then g j else 0) :=
      fun f _ g => (Finset.sum_subset hsub fun j hj hnot => by have hnd : ¬ (f j ∧ ℓ ^ j ∣ P.α + 1) := fun h => hnoα ((pow_dvd_pow ℓ (by simp only [Finset.mem_Icc] at hj hnot; omega)).trans h.2); simp only [hnd, ↓reduceIte]).symm
    rw [hkill _ _, hkill _ _]
  rw [ellPowProth_flux_law hodd hperf P hr hℓ hℓ2 hm hk hr_eq, heul, (Finset.sum_subset hsub fun j hj hnot =>
    Finset.sum_eq_zero fun q hq => absurd ((pow_dvd_pow ℓ (by simp only [Finset.mem_Icc] at hj hnot; omega)).trans (Finset.mem_filter.mp hq).2.2.2) (hnos q (Finset.mem_filter.mp hq).1)).symm]

/-- **Pierpont `¬ 9 ∣ a_q + 1` collapse to `Φ₃`**: excluding `9 ∣ a_q + 1` reduces any Pierpont flux law to `Φ₃`/`Φ₆`. -/
theorem pierpont_no_nine_collapse_to_phi3 {n r m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = 3 ^ m * 2 ^ k + 1)
    (hno9 : ∀ q ∈ n.primeFactors, ¬ 9 ∣ n.factorization q + 1) :
    n.factorization r = eulerEllPowProthContrib r 3 1 P.p P.α + ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ q ^ 2 + q + 1 ∧ 3 ∣ n.factorization q + 1), ((q ^ 2 + q + 1).factorization r + (n.factorization q + 1).factorization r) := by
  have hphi3 : ∀ q : ℕ, phiPrimePow 3 1 q = q ^ 2 + q + 1 := fun q => by unfold phiPrimePow; simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_one, zero_add]; ring
  have h1 : n.factorization r = eulerEllPowProthContrib r 3 1 P.p P.α + ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r +
      ∑ j ∈ Icc 1 1, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ r ∣ phiPrimePow 3 j q ∧ 3 ^ j ∣ n.factorization q + 1), ((phiPrimePow 3 j q).factorization r + (n.factorization q + 1).factorization r) := by
    by_cases hm2 : 2 ≤ m
    · exact ellPowProth_s_level_collapse (s := 2) hodd hperf P hr Nat.prime_three (by decide) hm hk hr_eq (by omega) hm2 (by simpa only [show (3 : ℕ) ^ 2 = 9 by norm_num] using hno9)
    · have hm1 : m = 1 := (by omega); subst hm1; exact pierpont_flux_law hodd hperf P hr le_rfl hk hr_eq
  rw [h1, Finset.Icc_self, Finset.sum_singleton]; simp_rw [hphi3, pow_one]

private theorem collapsed_flux_sharp_bounds {n r B : ℕ} (P : OddPerfectParams n) (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrp : r ≠ P.p)
    (hflux : n.factorization r = (if P.p % r = 1 then (P.α + 1).factorization r else 0) + ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r)
    (hB : ∀ q ∈ n.primeFactors, q % r = 1 → B ≤ q) : r ^ 2 * B ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n := by
  have hn0 := euler_n_ne_zero P; have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hsq := sq_dvd_of_ne_euler P hr hrn hrp; have hpS := euler_mem_pf' P
  by_cases hcase : P.p % r = 1 ∧ r ∣ P.α + 1
  · have hleα : 2 * r - 1 ≤ P.α := by have := Nat.le_of_dvd (Nat.succ_pos _) (((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm).mul_dvd_of_dvd_of_dvd (by have := P.hα4; omega) hcase.2); omega
    have hdvd : r ^ 2 * P.p ^ (2 * r - 1) ∣ n := (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hr P.hp_prime).2 hrp)).mul_dvd_of_dvd_of_dvd hsq ((pow_dvd_pow P.p (by rw [factorization_euler_prime P]; exact hleα)).trans (Nat.ordProj_dvd n P.p))
    have hΩ := cardFactors_le_of_dvd' hn0 hdvd; rw [cardFactors_mul (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ P.hp_prime.ne_zero), cardFactors_apply_prime_pow hr, cardFactors_apply_prime_pow P.hp_prime] at hΩ
    exact ⟨le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (hB P.p hpS hcase.1) _) (Nat.pow_le_pow_right P.hp_prime.pos (by omega)))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd), by omega⟩
  · have heul0 : (if P.p % r = 1 then (P.α + 1).factorization r else 0) = 0 := by
      by_cases h1 : P.p % r = 1
      · simp only [h1, ↓reduceIte]; exact Nat.factorization_eq_zero_of_not_dvd fun hd => hcase ⟨h1, hd⟩
      · simp only [h1, ↓reduceIte]
    rw [heul0, zero_add] at hflux
    have hdvd_pr : P.p * r ^ 2 ∣ n := (Nat.Coprime.pow_right 2 ((Nat.coprime_primes P.hp_prime hr).2 hrp.symm)).mul_dvd_of_dvd_of_dvd (Nat.mem_primeFactors.mp hpS).2.1 hsq
    let T := n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1); let f : ℕ → ℕ := fun q => (n.factorization q + 1).factorization r
    have hsum2 : 2 ≤ ∑ q ∈ T, f q := by show 2 ≤ ∑ q ∈ T, f q; rw [← hflux]; exact (hr.pow_dvd_iff_le_factorization hn0).1 hsq
    have cop_pr : ∀ {q e : ℕ}, q.Prime → q ≠ P.p → q % r = 1 → Nat.Coprime (P.p * r ^ 2) (q ^ e) := fun {q _} hqp hne hqr => (Nat.Coprime.pow_right _ ((Nat.coprime_primes P.hp_prime hqp).2 hne.symm)).mul_left (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hr hqp).2 (by rintro rfl; simp at hqr)))
    have finish : ∀ {X : ℕ}, Nat.Coprime (P.p * r ^ 2) X → X ∣ n → X ≠ 0 → B ^ (2 * (r - 1)) ≤ X → 2 * (r - 1) ≤ cardFactors X → r ^ 2 * B ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n := fun {X} hcop hX hX0 hBX hΩX => by
      have hdvd := hcop.mul_dvd_of_dvd_of_dvd hdvd_pr hX; have hΩ := cardFactors_le_of_dvd' hn0 hdvd
      rw [cardFactors_mul (mul_ne_zero P.hp_prime.ne_zero (pow_ne_zero _ hr.ne_zero)) hX0, cardFactors_mul P.hp_prime.ne_zero (pow_ne_zero _ hr.ne_zero), cardFactors_apply_prime P.hp_prime, cardFactors_apply_prime_pow hr] at hΩ
      exact ⟨calc r ^ 2 * B ^ (2 * (r - 1)) ≤ 1 * (r ^ 2 * X) := by rw [one_mul]; exact Nat.mul_le_mul_left _ hBX
        _ ≤ P.p * (r ^ 2 * X) := Nat.mul_le_mul_right _ P.hp_prime.one_le
        _ = P.p * r ^ 2 * X := (mul_assoc _ _ _).symm
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd, by omega⟩
    by_cases hex : ∃ q ∈ T, 2 ≤ f q
    · obtain ⟨q, hqT, hfq⟩ := hex; obtain ⟨hqS, hqp, hqr⟩ := Finset.mem_filter.mp hqT; have hqp' := Nat.prime_of_mem_primeFactors hqS
      have hr2le := Nat.le_of_dvd (Nat.succ_pos _) ((hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).2 hfq)
      have h2rm1 : 2 * (r - 1) ≤ n.factorization q := by have : r ^ 2 = (r - 1) ^ 2 + 2 * (r - 1) + 1 := (by (conv_lhs => rw [(Nat.sub_add_cancel hr.one_le).symm]); ring); omega
      exact finish (cop_pr hqp' hqp hqr) ((pow_dvd_pow q h2rm1).trans (Nat.ordProj_dvd n q)) (pow_ne_zero _ hqp'.ne_zero) (Nat.pow_le_pow_left (hB q hqS hqr) _) (by rw [cardFactors_apply_prime_pow hqp'])
    · have hle1 : ∀ q ∈ T, f q ≤ 1 := fun q hq => by by_contra h; exact hex ⟨q, hq, by omega⟩
      let T₁ := T.filter (fun q => 1 ≤ f q)
      have hsum_card : ∑ q ∈ T, f q = T₁.card := by rw [Finset.card_eq_sum_ones, show ∑ _x ∈ T₁, 1 = ∑ x ∈ T, if 1 ≤ f x then 1 else 0 from Finset.sum_filter _ _]; exact Finset.sum_congr rfl fun q hq => by have := hle1 q hq; split_ifs <;> omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T₁.card)
      have ⟨hq₁T, hfq₁⟩ := Finset.mem_filter.mp hq₁; have ⟨hq₂T, hfq₂⟩ := Finset.mem_filter.mp hq₂
      have ⟨hq₁S, hq₁p, hq₁r⟩ := Finset.mem_filter.mp hq₁T; have ⟨hq₂S, hq₂p, hq₂r⟩ := Finset.mem_filter.mp hq₂T
      have hq₁p' := Nat.prime_of_mem_primeFactors hq₁S; have hq₂p' := Nat.prime_of_mem_primeFactors hq₂S
      have hpow : ∀ {q : ℕ}, 1 ≤ f q → q ^ (r - 1) ∣ n := fun {q} hfq => (pow_dvd_pow q (by have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hfq)); omega)).trans (Nat.ordProj_dvd n q)
      exact finish ((cop_pr hq₁p' hq₁p hq₁r).mul_right (cop_pr hq₂p' hq₂p hq₂r)) ((Nat.Coprime.pow (r - 1) (r - 1) ((Nat.coprime_primes hq₁p' hq₂p').2 hne12)).mul_dvd_of_dvd_of_dvd (hpow hfq₁) (hpow hfq₂))
        (mul_ne_zero (pow_ne_zero _ hq₁p'.ne_zero) (pow_ne_zero _ hq₂p'.ne_zero)) (by rw [two_mul, pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (hB q₁ hq₁S hq₁r) _) (Nat.pow_le_pow_left (hB q₂ hq₂S hq₂r) _))
        (by rw [cardFactors_mul (pow_ne_zero _ hq₁p'.ne_zero) (pow_ne_zero _ hq₂p'.ne_zero), cardFactors_apply_prime_pow hq₁p', cardFactors_apply_prime_pow hq₂p']; omega)
private theorem single_support_bounds' {n r q B : ℕ} (P : OddPerfectParams n) (hr : r.Prime) (hrn : r ∣ n)
    (hqS : q ∈ n.primeFactors) (hqr : q % r = 1) (hdiv : r ∣ n.factorization q + 1) (hB : B ≤ q) : r * B ^ (r - 1) ≤ n ∧ r ≤ cardFactors n := by
  have hn0 := euler_n_ne_zero P; have hqp := Nat.prime_of_mem_primeFactors hqS; have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hdvd : r * q ^ (r - 1) ∣ n := (Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hqp).2 (by rintro rfl; simp at hqr))).mul_dvd_of_dvd_of_dvd hrn ((pow_dvd_pow q (by omega : r - 1 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q))
  have hΩ := cardFactors_le_of_dvd' hn0 hdvd; rw [cardFactors_mul hr.ne_zero (pow_ne_zero _ hqp.ne_zero), cardFactors_apply_prime hr, cardFactors_apply_prime_pow hqp] at hΩ
  have := hr.one_le; exact ⟨le_trans (Nat.mul_le_mul_left r (Nat.pow_le_pow_left hB _)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd), by omega⟩
private theorem collapsed_flux_dichotomy {n r B : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hr : r.Prime) (hr2 : r ≠ 2) (hr7 : 7 ≤ r) (hrn : r ∣ n)
    (hflux : n.factorization r = (if P.p % r = 1 then (P.α + 1).factorization r else 0) + (if P.p % r = r - 1 then (P.p + 1).factorization r + (P.α + 1).factorization r else 0) +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r)
    (hB1 : 1 ≤ B) (hBsq : B ≤ (2 * r - 1) ^ 2) (hB : ∀ q ∈ n.primeFactors, q % r = 1 → B ≤ q) :
    (r ≠ P.p ∧ r ^ 2 ∣ P.p + 1 ∧ Even ((P.p + 1).factorization r) ∧ ¬ r ∣ P.α + 1) ∨ (r * B ^ (r - 1) ≤ n ∧ r ≤ cardFactors n) := by
  by_cases hrp : r = P.p
  · right; simp only [show P.p % r = 0 by rw [← hrp, Nat.mod_self], show ¬ (0 = 1) by omega, show ¬ (0 = r - 1) by omega, ↓reduceIte, zero_add] at hflux
    obtain ⟨q, hqT, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hflux]; exact (hr.factorization_pos_of_dvd (euler_n_ne_zero P) hrn).ne')
    exact single_support_bounds' P hr hrn (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2 (Nat.dvd_of_factorization_pos hqne) (hB q (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2)
  · by_cases hneg : P.p % r = r - 1
    · by_cases hdivα : r ∣ P.α + 1
      · right; have hn0 := euler_n_ne_zero P; have hp_ge := prime_ge_2r_sub_1 hodd hr hr2 (euler_mem_pf' P) hneg
        have hα_ge : 2 * r - 1 ≤ P.α := by have := Nat.le_of_dvd (Nat.succ_pos _) (((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm).mul_dvd_of_dvd_of_dvd (by have := P.hα4; omega) hdivα); omega
        have hdvd : r ^ 2 * P.p ^ P.α ∣ n := (Nat.Coprime.pow 2 _ ((Nat.coprime_primes hr P.hp_prime).2 hrp)).mul_dvd_of_dvd_of_dvd (sq_dvd_of_ne_euler P hr hrn hrp) (by rw [← factorization_euler_prime P]; exact Nat.ordProj_dvd n P.p)
        have hΩ := cardFactors_le_of_dvd' hn0 hdvd; rw [cardFactors_mul (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ P.hp_prime.ne_zero), cardFactors_apply_prime_pow hr, cardFactors_apply_prime_pow P.hp_prime] at hΩ
        refine ⟨calc r * B ^ (r - 1) ≤ r ^ 2 * ((2 * r - 1) ^ 2) ^ (r - 1) := Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_self r) (Nat.pow_le_pow_left hBsq _)
          _ = r ^ 2 * (2 * r - 1) ^ (2 * (r - 1)) := by rw [← pow_mul]
          _ ≤ r ^ 2 * P.p ^ P.α := Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hp_ge _) (Nat.pow_le_pow_right P.hp_prime.pos (by omega)))
          _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd, by omega⟩
      · by_cases hev : Even ((P.p + 1).factorization r)
        · left; have hrdvd : r ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hneg, Nat.mod_eq_of_lt hr.one_lt, show r - 1 + 1 = r by omega, Nat.mod_self])
          have hpos := hr.factorization_pos_of_dvd (by omega : P.p + 1 ≠ 0) hrdvd; obtain ⟨c, hc⟩ := hev; exact ⟨hrp, (hr.pow_dvd_iff_le_factorization (by omega)).2 (by omega), ⟨c, hc⟩, hdivα⟩
        · right; simp only [hneg, show ¬ (r - 1 = 1) by omega, ↓reduceIte, zero_add, Nat.factorization_eq_zero_of_not_dvd hdivα, add_zero] at hflux
          have hne : ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r ≠ 0 := fun hs0 => by rw [hs0, add_zero] at hflux; have := even_val_of_ne_euler P hr hrp; rw [hflux] at this; exact hev this
          obtain ⟨q, hqT, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          exact single_support_bounds' P hr hrn (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2 (Nat.dvd_of_factorization_pos hqne) (hB q (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2)
    · right; simp only [hneg, ↓reduceIte, add_zero] at hflux; obtain ⟨hb, hΩ⟩ := collapsed_flux_sharp_bounds P hr hr2 hrn hrp hflux hB
      exact ⟨le_trans (Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_self r) (Nat.pow_le_pow_right hB1 (by omega))) hb, by omega⟩
private theorem full_collapse_flux_eq {n r ℓ m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hnoℓ : ∀ q ∈ n.primeFactors, ¬ ℓ ∣ n.factorization q + 1) :
    n.factorization r = (if P.p % r = 1 then (P.α + 1).factorization r else 0) + (if P.p % r = r - 1 then (P.p + 1).factorization r + (P.α + 1).factorization r else 0) +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % r = 1), (n.factorization q + 1).factorization r := by
  simpa only [Nat.sub_self, eulerEllPowProthContrib, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero] using
    ellPowProth_s_level_collapse (s := 1) hodd hperf P hr hℓ hℓ2 hm hk hr_eq le_rfl hm (by simpa only [pow_one] using hnoℓ)
private theorem four_r_le_sq {r : ℕ} (hr7 : 7 ≤ r) : 4 * r + 1 ≤ (2 * r - 1) ^ 2 := by
  have h1 : (2 * r) ^ 2 = (2 * r - 1) ^ 2 + 2 * (2 * r - 1) + 1 := (by (conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega]); ring)
  have h2 := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 hr7); have h3 : (2 * r) ^ 2 = 4 * r * r := (by ring); omega

/-- **Universal full-collapse dichotomy for `ℓ^m`-Proth primes** (ZERO hypotheses on `P.p`). -/
theorem ellPowProth_full_collapse_universal_dichotomy {n r ℓ m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr_eq : r = ℓ ^ m * 2 ^ k + 1) (hrn : r ∣ n) (hnoℓ : ∀ q ∈ n.primeFactors, ¬ ℓ ∣ n.factorization q + 1) :
    (r ≠ P.p ∧ r ^ 2 ∣ P.p + 1 ∧ Even ((P.p + 1).factorization r) ∧ ¬ r ∣ P.α + 1) ∨ (r * (2 * r + 1) ^ (r - 1) ≤ n ∧ r ≤ cardFactors n) := by
  obtain ⟨hr2, -, hr7⟩ := ellPowProth_params hℓ hℓ2 hm hk hr_eq
  exact collapsed_flux_dichotomy hodd P hr hr2 hr7 hrn (full_collapse_flux_eq hodd hperf P hr hℓ hℓ2 hm hk hr_eq hnoℓ) (by omega)
    (le_trans (by omega) (four_r_le_sq hr7)) fun q hqS hq1 => by obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form' hodd hr hr2 hqS hq1; have := Nat.mul_le_mul_left r (by omega : 2 ≤ 2 * j); omega

/-- **Pierpont `4r + 1` upgrade**: `3 ∣ 2r + 1` upgrades every `q ≡ 1 [r]` to `4r + 1 ≤ q`. -/
theorem pierpont_full_collapse_four_mul_upgrade {n r m k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr_eq : r = 3 ^ m * 2 ^ k + 1) (hrn : r ∣ n)
    (hno3 : ∀ q ∈ n.primeFactors, ¬ 3 ∣ n.factorization q + 1) :
    (∀ q ∈ n.primeFactors, q % r = 1 → 4 * r + 1 ≤ q) ∧
    (r ≠ P.p → P.p % r ≠ r - 1 → r ^ 2 * (4 * r + 1) ^ (2 * (r - 1)) ≤ n ∧ 2 * r + 1 ≤ cardFactors n) ∧
    ((r ≠ P.p ∧ r ^ 2 ∣ P.p + 1 ∧ Even ((P.p + 1).factorization r) ∧ ¬ r ∣ P.α + 1) ∨ (r * (4 * r + 1) ^ (r - 1) ≤ n ∧ r ≤ cardFactors n)) := by
  obtain ⟨hr2, -, hr7⟩ := ellPowProth_params Nat.prime_three (by decide) hm hk hr_eq
  have hr3mod : r % 3 = 1 := by obtain ⟨t, ht⟩ : 3 ∣ 3 ^ m * 2 ^ k := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _; rw [hr_eq, ht, Nat.mul_add_mod]
  have h4r : ∀ q ∈ n.primeFactors, q % r = 1 → 4 * r + 1 ≤ q := fun q hqS hq1 => by
    have hqp := Nat.prime_of_mem_primeFactors hqS; obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form' hodd hr hr2 hqS hq1
    have hj2 : 2 ≤ j := by by_contra hlt; have hj1' : j = 1 := (by omega); have hq2r : q = 2 * r + 1 := (by rw [hqj, hj1']; ring); rcases hqp.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
    have := Nat.mul_le_mul_left r (by omega : 4 ≤ 2 * j); omega
  have hflux := full_collapse_flux_eq hodd hperf P hr Nat.prime_three (by decide) hm hk hr_eq hno3
  refine ⟨h4r, fun hrp hneg => ?_, collapsed_flux_dichotomy hodd P hr hr2 hr7 hrn hflux (by omega) (four_r_le_sq hr7) h4r⟩
  simp only [hneg, ↓reduceIte, add_zero] at hflux; exact collapsed_flux_sharp_bounds P hr hr2 hrn hrp hflux h4r

/-! ### Block 4 — General `ℓ`-adic `σ`-graph orientation (NO collapse assumption) -/

/-- **General `ℓ`-adic power-residue orientation of a `σ`-edge** (NO collapse assumption). -/
theorem sigma_edge_ell_power_residue {q r ℓ a : ℕ} (hq : q.Prime) (hr : r.Prime) (hℓ : ℓ.Prime) (hdvd : r ∣ σ 1 (q ^ a)) :
    (orderOf (q : ZMod r)).factorization ℓ ≤ (a + 1).factorization ℓ ∧
    (∃ y : ZMod r, y ^ (ℓ ^ ((r - 1).factorization ℓ - (a + 1).factorization ℓ)) = (q : ZMod r)) ∧
    (¬ ℓ ∣ a + 1 → ∀ t : ℕ, ∃ y : ZMod r, y ^ (ℓ ^ t) = (q : ZMod r)) := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨hN, hq0⟩ := pow_eq_one_of_dvd_sigma hr hq hdvd
  have hord_a := orderOf_dvd_of_pow_eq_one hN; have hord_ne0 := ne_zero_of_dvd_ne_zero (by omega : a + 1 ≠ 0) hord_a
  have hle := (Nat.factorization_le_iff_dvd hord_ne0 (by omega : a + 1 ≠ 0)).mpr hord_a ℓ
  refine ⟨hle, ?_, fun hnd t => ?_⟩
  · let qu : (ZMod r)ˣ := Units.mk0 (q : ZMod r) hq0; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    have hord_g : orderOf g = r - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨c, hc⟩ := mem_powers_iff_mem_zpowers.mpr (hg qu); dsimp only at hc
    by_cases hc0 : c = 0
    · exact ⟨1, by rw [one_pow]; have := congrArg Units.val hc; simpa [qu, hc0] using this⟩
    · have hv := (Nat.factorization_le_iff_dvd (Nat.sub_ne_zero_of_lt hr.one_lt) (mul_ne_zero hc0 hord_ne0)).mpr (hord_g ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hc]; exact Units.ext (by simp [qu]))) ℓ
      rw [Nat.factorization_mul hc0 hord_ne0, add_apply] at hv
      obtain ⟨c', hc'⟩ : ℓ ^ ((r - 1).factorization ℓ - (a + 1).factorization ℓ) ∣ c := (hℓ.pow_dvd_iff_le_factorization hc0).mpr (by omega)
      exact ⟨((g ^ c' : (ZMod r)ˣ) : ZMod r), by rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hc', hc]; rfl⟩
  · obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime ((hℓ.coprime_iff_not_dvd.mpr fun h => hnd (h.trans hord_a)).pow_left t); exact ⟨(q : ZMod r) ^ u, by rwa [pow_right_comm]⟩

/-- **Non-residue forcing**: if `r ∣ σ 1 (q ^ a)` and `q` is not an `ℓ ^ s`-th power mod `r`, then `ℓ ^ (v_ℓ(r - 1) - s + 1) ∣ a + 1`. -/
theorem ell_nonresidue_forces_pow_dvd {q r ℓ a s : ℕ} (hq : q.Prime) (hr : r.Prime) (hℓ : ℓ.Prime)
    (hdvd : r ∣ σ 1 (q ^ a)) (hs1 : 1 ≤ s) (hsv : s ≤ (r - 1).factorization ℓ) (hnonres : ¬ ∃ y : ZMod r, y ^ (ℓ ^ s) = (q : ZMod r)) : ℓ ^ ((r - 1).factorization ℓ - s + 1) ∣ a + 1 := by
  obtain ⟨-, ⟨y, hy⟩, -⟩ := sigma_edge_ell_power_residue hq hr hℓ hdvd
  refine (hℓ.pow_dvd_iff_le_factorization (by omega : a + 1 ≠ 0)).mpr (by_contra fun hlt => hnonres ⟨y ^ (ℓ ^ ((r - 1).factorization ℓ - (a + 1).factorization ℓ - s)), ?_⟩)
  rw [← pow_mul, ← pow_add, show (r - 1).factorization ℓ - (a + 1).factorization ℓ - s + s = (r - 1).factorization ℓ - (a + 1).factorization ℓ by omega]; exact hy

/-- **`ℓ`-adic filtration cut** (NO collapse assumption) for proper nonempty `V_m = {r ∣ n : ℓ^m ∣ r - 1}`. -/
theorem sigma_ell_adic_filtration_cut {n ℓ m : ℕ} (hperf : Nat.Perfect n) (hℓ : ℓ.Prime)
    (hne : (n.primeFactors.filter fun r => ℓ ^ m ∣ r - 1).Nonempty) (hproper : n.primeFactors.filter (fun r => ℓ ^ m ∣ r - 1) ≠ n.primeFactors) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, ¬ (ℓ ^ m ∣ q - 1) ∧ ℓ ^ m ∣ r - 1 ∧ sigmaEdge n q r ∧
      (∃ y : ZMod r, y ^ (ℓ ^ (m - (n.factorization q + 1).factorization ℓ)) = (q : ZMod r)) ∧ (¬ ℓ ∣ n.factorization q + 1 → ∃ y : ZMod r, y ^ (ℓ ^ m) = (q : ZMod r)) := by
  set V := n.primeFactors.filter fun r => ℓ ^ m ∣ r - 1; set C := n.primeFactors \ V
  have hCne : C.Nonempty := Finset.sdiff_nonempty.mpr fun h => hproper (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
  have hCneq : C ≠ n.primeFactors := fun hEq => by obtain ⟨v, hv⟩ := hne; exact (Finset.mem_sdiff.mp (hEq.symm ▸ Finset.filter_subset _ _ hv)).2 hv
  have hσ : σ 1 n = 2 * n := by rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  obtain ⟨q, hqC, r, hrS, hrNotC, hedge⟩ : ∃ q ∈ C, ∃ r ∈ n.primeFactors, r ∉ C ∧ sigmaEdge n q r := by
    by_contra h; push Not at h; exact hCneq (closed_eq_primeFactors hperf.2.ne' hσ Finset.sdiff_subset hCne fun q hq r hr hdvd => by_contra fun hrC => h q hq r hr hrC ⟨Finset.sdiff_subset hq, hr, hdvd⟩)
  obtain ⟨hqS, hqNotV⟩ := Finset.mem_sdiff.mp hqC; have hrp := Nat.prime_of_mem_primeFactors hrS
  have hr_div : ℓ ^ m ∣ r - 1 := (Finset.mem_filter.mp (by_contra fun h => hrNotC (Finset.mem_sdiff.mpr ⟨hrS, h⟩))).2
  have hmv : m ≤ (r - 1).factorization ℓ := (hℓ.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hrp.one_lt)).mp hr_div
  obtain ⟨-, ⟨y, hy⟩, hnd⟩ := sigma_edge_ell_power_residue (Nat.prime_of_mem_primeFactors hqS) hrp hℓ hedge.2.2
  refine ⟨q, hqS, r, hrS, fun h => hqNotV (Finset.mem_filter.mpr ⟨hqS, h⟩), hr_div, hedge,
    ⟨y ^ (ℓ ^ (((r - 1).factorization ℓ - (n.factorization q + 1).factorization ℓ) - (m - (n.factorization q + 1).factorization ℓ))), ?_⟩, fun h => hnd h m⟩
  rw [← pow_mul, ← pow_add, show (r - 1).factorization ℓ - (n.factorization q + 1).factorization ℓ - (m - (n.factorization q + 1).factorization ℓ) + (m - (n.factorization q + 1).factorization ℓ) = (r - 1).factorization ℓ - (n.factorization q + 1).factorization ℓ by omega]; exact hy

private theorem ell_nonres_obstruction_four {q r ℓ v a : ℕ} (hq : q.Prime) (hr : r.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hdvd : r ∣ σ 1 (q ^ a)) (hrm1 : r - 1 = 2 ^ 2 * ℓ ^ v) (hv1 : 1 ≤ v) (hq0 : (q : ZMod r) ≠ 0) (hne : (q : ZMod r) ^ ((r - 1) / ℓ) ≠ 1) : ℓ ^ v ∣ a + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hv : (r - 1).factorization ℓ = v := by rw [hrm1, Nat.factorization_mul (by norm_num) (pow_ne_zero v hℓ.ne_zero), add_apply, Nat.prime_two.factorization_pow, hℓ.factorization_pow, Finsupp.single_eq_of_ne hℓ2, Finsupp.single_eq_same, zero_add]
  have hdiv : ℓ ∣ r - 1 := hrm1 ▸ Dvd.dvd.mul_left (dvd_pow_self ℓ (by omega)) _
  have hnr : ¬ ∃ y : ZMod r, y ^ (ℓ ^ 1) = (q : ZMod r) := by
    rintro ⟨y, hy⟩; rw [pow_one] at hy
    have h1 := ZMod.pow_card_sub_one_eq_one (fun h0 => hq0 (by rw [← hy, h0, zero_pow hℓ.ne_zero]) : y ≠ 0); rw [← Nat.mul_div_cancel' hdiv, pow_mul, hy] at h1; exact hne h1
  simpa only [hv, Nat.sub_add_cancel hv1] using ell_nonresidue_forces_pow_dvd hq hr hℓ hdvd le_rfl (by omega) hnr

/-- Concrete odd-order obstruction: `109 ∣ σ 1 (3 ^ a) → 27 ∣ a + 1`. -/
theorem sigma_pow_three_dvd_109 {a : ℕ} (h : 109 ∣ σ 1 (3 ^ a)) : 27 ∣ a + 1 :=
  ell_nonres_obstruction_four (ℓ := 3) (v := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) (by decide) (by decide)
/-- Concrete odd-order obstruction: `37 ∣ σ 1 (7 ^ a) → 9 ∣ a + 1`. -/
theorem sigma_pow_seven_dvd_37 {a : ℕ} (h : 37 ∣ σ 1 (7 ^ a)) : 9 ∣ a + 1 :=
  ell_nonres_obstruction_four (ℓ := 3) (v := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) (by decide) (by decide)
/-- Concrete odd-order obstruction: `101 ∣ σ 1 (5 ^ a) → 25 ∣ a + 1`. -/
theorem sigma_pow_five_dvd_101 {a : ℕ} (h : 101 ∣ σ 1 (5 ^ a)) : 25 ∣ a + 1 :=
  ell_nonres_obstruction_four (ℓ := 5) (v := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) (by decide) (by decide)

/-! ### Block 5 — Record Pierpont `r = 209953 = 3^8 · 2^5 + 1` & anti-spoof Descartes filter -/

private theorem prime_ge_4618967_of_mod_209953 {n q : ℕ} (hodd : Odd n) (hqS : q ∈ n.primeFactors) (hqr : q % 209953 = 1) : 4618967 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqS; obtain ⟨j, hj1, hqj⟩ := odd_prime_mod_one_form' hodd (by norm_num) (by norm_num) hqS hqr
  by_contra hlt; have hj11 : j < 11 := by omega
  interval_cases j
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨139969, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 13 ⟨64601, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 19 ⟨66301, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨559875, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 7 ⟨299933, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 541 ⟨4657, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨979781, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 317 ⟨10597, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 5 ⟨755831, by omega⟩ with h | h <;> omega
  · rcases hqp.eq_one_or_self_of_dvd 3 ⟨1399687, by omega⟩ with h | h <;> omega
private theorem pow_ladder {a b c e f k m n p : ℕ} (h1 : a * 10 ^ e < b ^ k) (h2 : c * 10 ^ f < a ^ m) (hsum : n = f + e * m) (hprod : p = k * m) : c * 10 ^ n < b ^ p := by
  rw [hprod]
  calc c * 10 ^ n = (c * 10 ^ f) * (10 ^ e) ^ m := by rw [hsum, pow_add, pow_mul, mul_assoc]
    _ < a ^ m * (10 ^ e) ^ m := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (pow_pos (by norm_num) e) m)
    _ = (a * 10 ^ e) ^ m := (mul_pow a (10 ^ e) m).symm
    _ ≤ (b ^ k) ^ m := Nat.pow_le_pow_left h1.le m
    _ = b ^ (k * m) := (pow_mul b k m).symm
private theorem pow_6561_bound_4618967 : 10 ^ 43726 < 4618967 ^ 6561 := by
  have hstep : 30507093 * 10 ^ 1612 < 4618967 ^ 243 := pow_ladder (by norm_num : 87641783 * 10 ^ 172 < 4618967 ^ 27) (by norm_num : 30507093 * 10 ^ 64 < 87641783 ^ 9) (by norm_num) (by norm_num)
  simpa only [one_mul] using pow_ladder (n := 43726) (p := 6561) hstep (by norm_num : 1 * 10 ^ 202 < 30507093 ^ 27) (by norm_num) (by norm_num)
private theorem bound_of_pow_lt' {A B C D E F : ℕ} (h1 : A < B) (h2 : C < D) (hC : 0 < C) (k : ℕ) (hL : E = A * C ^ k) (hR : F = B * D ^ k) : E < F := by
  rw [hL, hR]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hC k)) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h2.le k))

/-- **Record sharp Pierpont bounds at `r = 209953 = 3^8 · 2^5 + 1`**: `209953^2 * 4618967^419904 ≤ n`, `10^2798474 < n`, `419907 ≤ Ω n`. -/
theorem pierpont_209953_sharp_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hrn : 209953 ∣ n) (hno3 : ∀ q ∈ n.primeFactors, ¬ 3 ∣ n.factorization q + 1) (hrp : 209953 ≠ P.p) (hp_ne_neg : P.p % 209953 ≠ 209952) :
    209953 ^ 2 * 4618967 ^ 419904 ≤ n ∧ 10 ^ 2798474 < n ∧ 419907 ≤ cardFactors n := by
  have hr : Nat.Prime 209953 := (by norm_num); have hne : P.p % 209953 ≠ 209953 - 1 := hp_ne_neg
  have hflux := full_collapse_flux_eq (m := 8) (k := 5) hodd hperf P hr Nat.prime_three (by decide) (by norm_num) (by norm_num) (by norm_num) hno3
  simp only [hne, ↓reduceIte, add_zero] at hflux
  obtain ⟨hb, hΩ⟩ := collapsed_flux_sharp_bounds (B := 4618967) P hr (by norm_num) hrn hrp hflux (fun q hqS hq1 => prime_ge_4618967_of_mod_209953 hodd hqS hq1)
  rw [show 2 * (209953 - 1) = 419904 by norm_num] at hb; rw [show 2 * 209953 + 1 = 419907 by norm_num] at hΩ
  exact ⟨hb, lt_of_lt_of_le (bound_of_pow_lt' (by norm_num : 10 ^ 10 < 209953 ^ 2) pow_6561_bound_4618967 (pow_pos (by norm_num : (0 : ℕ) < 10) 43726) 64
    (by rw [← pow_mul, ← pow_add, show 10 + 43726 * 64 = 2798474 by norm_num]) (by rw [← pow_mul, show 6561 * 64 = 419904 by norm_num])) hb, hΩ⟩

/-- **Record Euler-prime Pierpont bounds at `P.p = 209953`**: `209953 * 4618967^209952 ≤ n`, `10^1399237 < n`, `209953 ≤ Ω n`. -/
theorem pierpont_209953_euler_eq_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hno3 : ∀ q ∈ n.primeFactors, ¬ 3 ∣ n.factorization q + 1) (hrp : P.p = 209953) :
    209953 * 4618967 ^ 209952 ≤ n ∧ 10 ^ 1399237 < n ∧ 209953 ≤ cardFactors n := by
  have hr : Nat.Prime 209953 := (by norm_num); have hrn : 209953 ∣ n := hrp ▸ (Nat.mem_primeFactors.mp (euler_mem_pf' P)).2.1
  have hflux := full_collapse_flux_eq (m := 8) (k := 5) hodd hperf P hr Nat.prime_three (by decide) (by norm_num) (by norm_num) (by norm_num) hno3
  simp only [hrp, Nat.mod_self, show ¬ (0 = 1) by decide, show ¬ (0 = 209953 - 1) by decide, ↓reduceIte, zero_add] at hflux
  obtain ⟨q, hqT, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hflux]; exact (hr.factorization_pos_of_dvd (euler_n_ne_zero P) hrn).ne')
  obtain ⟨hb, hΩ⟩ := single_support_bounds' P hr hrn (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2 (Nat.dvd_of_factorization_pos hqne) (prime_ge_4618967_of_mod_209953 hodd (Finset.mem_filter.mp hqT).1 (Finset.mem_filter.mp hqT).2.2)
  rw [show 209953 - 1 = 209952 by norm_num] at hb
  exact ⟨hb, lt_of_lt_of_le (bound_of_pow_lt' (by norm_num : 10 ^ 5 < 209953) pow_6561_bound_4618967 (pow_pos (by norm_num : (0 : ℕ) < 10) 43726) 32
    (by rw [← pow_mul, ← pow_add, show 5 + 43726 * 32 = 1399237 by norm_num]) (by rw [← pow_mul, show 6561 * 32 = 209952 by norm_num])) hb, hΩ⟩

/-- **Anti-spoof Pierpont flux filter on `descartesSpoof`**: exact balance at `r = 19` (`2 = 1 + 1`), deficits at `r = 7, 13` (`1 < 2`), and `¬ Nat.Perfect D`. -/
theorem descartes_pierpont_flux_filter :
    let D := (spoofValue descartesSpoof).natAbs
    let pierpontRHS (r m : ℕ) := eulerEllPowProthContrib r 3 m 61 1 +
      (∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ q % r = 1), (D.factorization q + 1).factorization r) +
      ∑ j ∈ Icc 1 m, ∑ q ∈ D.primeFactors.filter (fun q => q ≠ 61 ∧ r ∣ phiPrimePow 3 j q ∧ 3 ^ j ∣ D.factorization q + 1), ((phiPrimePow 3 j q).factorization r + (D.factorization q + 1).factorization r)
    D = 198585576189 ∧ D.factorization 19 = 2 ∧ pierpontRHS 19 2 = 2 ∧
    D.factorization 7 = 2 ∧ pierpontRHS 7 1 = 1 ∧ D.factorization 13 = 2 ∧ pierpontRHS 13 1 = 1 ∧ ¬ Nat.Perfect D := by
  dsimp only; obtain ⟨hD, -, -, h7v, h7s, h13v, h13s, hnp⟩ := descartes_proth_flux_filter; rw [hD] at h7v h7s h13v h13s hnp ⊢
  have hphi3 : ∀ q : ℕ, phiPrimePow 3 1 q = q ^ 2 + q + 1 := fun q => by unfold phiPrimePow; simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_one, zero_add]; ring
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := (by norm_num)
  have hp3 : Nat.Prime 3 := (by norm_num); have hp7 : Nat.Prime 7 := (by norm_num); have hp11 : Nat.Prime 11 := (by norm_num); have hp13 : Nat.Prime 13 := (by norm_num); have hp19 : Nat.Prime 19 := (by norm_num); have hp61 : Nat.Prime 61 := (by norm_num)
  have hpfD : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
    have hpp : ∀ {p : ℕ}, p.Prime → (p ^ 2).primeFactors = {p} := fun hp => by rw [Nat.primeFactors_pow _ two_ne_zero, hp.primeFactors]
    rw [hfact, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), hpp hp3, hpp hp7, hpp hp11, hpp hp13, hpp hp19, hp61.primeFactors]; decide
  have hfac : ∀ q : ℕ, (198585576189 : ℕ).factorization q = (if q = 3 then 2 else 0) + (if q = 7 then 2 else 0) + (if q = 11 then 2 else 0) + (if q = 13 then 2 else 0) + (if q = 19 then 2 else 0) + (if q = 61 then 1 else 0) := fun q => by
    rw [hfact, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow, hp13.factorization_pow, hp19.factorization_pow, hp61.factorization]
    simp only [add_apply, Finsupp.single_apply]
  have heul0 : ∀ r m, 61 % r ≠ 1 → 61 % r ≠ r - 1 → eulerEllPowProthContrib r 3 m 61 1 = 0 := fun r m h1 h2 => by
    unfold eulerEllPowProthContrib
    have hnd : ∀ j ∈ Icc 1 m, ¬ (3 ^ j ∣ 1 + 1) := fun j hj h3 => by have : 3 ∣ 2 := (dvd_pow_self 3 (by have := (Finset.mem_Icc.mp hj).1; omega)).trans h3; omega
    rw [sum_ite_eq_zero' (fun j hj h => hnd j hj h.2), sum_ite_eq_zero' (fun j hj h => hnd j hj h.2)]; simp only [h1, h2, ↓reduceIte, add_zero]
  refine ⟨rfl, by rw [hfac 19]; norm_num, ?_, h7v, ?_, h13v, ?_, hnp⟩
  · have hfac_mem : ∀ q ∈ ({3, 7, 11, 13, 19, 61} : Finset ℕ), (198585576189 : ℕ).factorization q = if q = 61 then 1 else 2 := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hfac]; norm_num)
    have hf21 : ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ 19 ∣ phiPrimePow 3 1 q ∧ 3 ^ 1 ∣ (198585576189 : ℕ).factorization q + 1) = {7, 11} := by rw [Finset.filter_congr fun q hq => by rw [hphi3, hfac_mem q hq]]; decide
    have hf22 : ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ 19 ∣ phiPrimePow 3 2 q ∧ 3 ^ 2 ∣ (198585576189 : ℕ).factorization q + 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun q hq ⟨_, _, h9⟩ => by rw [hfac_mem q hq] at h9; split_ifs at h9 <;> omega
    have h7f : (198585576189 : ℕ).factorization 7 = 2 := by simpa using hfac_mem 7 (by decide)
    have h11f : (198585576189 : ℕ).factorization 11 = 2 := by simpa using hfac_mem 11 (by decide)
    rw [heul0 19 2 (by norm_num) (by norm_num), zero_add, hpfD, show ({3, 7, 11, 13, 19, 61} : Finset ℕ).filter (fun q => q ≠ 61 ∧ q % 19 = 1) = ∅ by decide,
      Finset.sum_empty, zero_add, show Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hf21, hf22, Finset.sum_empty, add_zero,
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 11), hphi3 7, hphi3 11, h7f, h11f, show (7 ^ 2 + 7 + 1 : ℕ) = 3 * 19 by norm_num,
      show (11 ^ 2 + 11 + 1 : ℕ) = 7 * 19 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, add_apply, hp19.factorization_self, prime_fact_zero' hp19 hp3 (by norm_num), prime_fact_zero' hp19 hp7 (by norm_num)]
    norm_num
  · rw [heul0 7 1 (by norm_num) (by norm_num), zero_add, Finset.Icc_self, Finset.sum_singleton]; simpa only [hphi3, pow_one] using h7s
  · rw [heul0 13 1 (by norm_num) (by norm_num), zero_add, Finset.Icc_self, Finset.sum_singleton]; simpa only [hphi3, pow_one] using h13s

end Strategy.Proofs
