module

public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.Proofs.DrisNarrowBandTight
import Strategy.Proofs.CanonicalForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Record `63 * P₁(n)³ < 127 * n`, `127 ≤ q`, `10^102 < n`, and 5-Smooth Annihilation

Unconditional Lean 4 proof (zero `ℝ`, zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance`):
- **Block 1**: prime-exponent rigidity (`sigma_even_pow_eq_prime_pow_not_mod_one`, `sigma_even_pow_eq_prime_pow_prime_index`).
- **Block 2**: Weierstrass & geometric tail engine on `ℚ` (`weierstrass_prod_ge`, `geom_tail_sum_inv_lt`, `narrow_band_abundancy_lb`, `narrow_band_contra_of_split`).
- **Block 3–4**: annihilation of all 5-smooth generators (`narrow_band_no_five_smooth_pred`) and all primes `< 127` (`narrow_band_q_ge_127`).
- **Block 5**: `dris_narrow_band_record_127_and_10_pow_102`, `alpha_one_euler_prime_lt_m_of_small_or_five_smooth_gen`, `alpha_one_sixty_three_mul_p_sq_lt_127_mul_m_sq`, `odd_perfect_sixty_three_mul_largest_prime_cube_lt_127_mul_n`, and `descartesSpoof_violates_63_127`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Prime-exponent rigidity -/

private theorem geom_sum_mul_split_nb1 (R d t : ℕ) :
    ∑ i ∈ range (d * t), R ^ i = (∑ j ∈ range d, R ^ j) * ∑ i ∈ range t, (R ^ d) ^ i := by
  induction t with
  | zero => simp only [mul_zero, range_zero, sum_empty]
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]; congr 1; rw [sum_mul]
    exact sum_congr rfl fun j _ ↦ by rw [pow_add, pow_mul, mul_comm]

private theorem geom_sum_ge_one_add_nb1 {R m : ℕ} (hm2 : 2 ≤ m) : 1 + R ≤ ∑ i ∈ range m, R ^ i := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ range m := fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ R ^ i) hsub fun _ _ _ ↦ Nat.zero_le _
  rwa [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle

private theorem geom_sum_not_dvd_prime_pow_of_mod_one_nb1 {q R m c : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hR2 : 2 ≤ R) (hRq : R % q = 1) (hm2 : 2 ≤ m)
    (hdvd : (∑ i ∈ range m, R ^ i) ∣ q ^ c) : False := by
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hsum_gt1 : 1 < ∑ i ∈ range m, R ^ i := lt_of_lt_of_le (by omega) (geom_sum_ge_one_add_nb1 hm2)
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at ha; omega
  have hmod_sum : ∀ n : ℕ, (∑ i ∈ range n, R ^ i) % q = n % q := by
    have hpow : ∀ i : ℕ, R ^ i % q = 1 := fun i ↦ by
      induction i with
      | zero => rw [pow_zero]; exact Nat.mod_eq_of_lt hq.one_lt
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hRq, mul_one]; exact Nat.mod_eq_of_lt hq.one_lt
    intro n; induction n with
    | zero => simp only [range_zero, sum_empty]
    | succ n ih => rw [sum_range_succ, Nat.add_mod, ih, hpow n]; conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hq.one_lt]
  rcases Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum m]; exact Nat.mod_eq_zero_of_dvd (ha ▸ dvd_pow_self q (by omega))) with ⟨u, rfl⟩
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq).mp (dvd_trans (dvd_mul_right _ _) (geom_sum_mul_split_nb1 R q u ▸ hdvd))
  let k : ℕ := R / q
  have hR_eq : R = 1 + k * q := by have hdm := Nat.div_add_mod R q; rw [hRq, mul_comm q (R / q)] at hdm; change k * q + 1 = R at hdm; omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, add_zero] at hR_eq; omega
  have hsq_exp : ∀ n : ℕ, ∃ M : ℕ, ∑ j ∈ range n, (1 + k * q) ^ j = n + (∑ j ∈ range n, j) * k * q + M * q ^ 2 := by
    have hpow : ∀ j : ℕ, ∃ m : ℕ, (1 + k * q) ^ j = 1 + j * k * q + m * q ^ 2 := fun j ↦ by
      induction j with
      | zero => exact ⟨0, by simp only [pow_zero, zero_mul, add_zero]⟩
      | succ j ih => rcases ih with ⟨m, hm⟩; exact ⟨j * k ^ 2 + m + m * k * q, by rw [pow_succ, hm]; ring⟩
    intro n; induction n with
    | zero => exact ⟨0, by simp only [range_zero, sum_empty, zero_mul, add_zero]⟩
    | succ n ih => rcases ih with ⟨M, hM⟩; rcases hpow n with ⟨m, hm⟩; exact ⟨M + m, by rw [sum_range_succ, sum_range_succ, hM, hm]; ring⟩
  rcases hsq_exp q with ⟨M, hM⟩; rw [← hR_eq] at hM; obtain ⟨s, hs⟩ := hq_odd
  have htri : ∑ j ∈ range q, j = q * s := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by have h2 := sum_range_id_mul_two q; rw [show q - 1 = 2 * s by omega] at h2; rw [h2]; ring)
  have hq2_ndvd : ¬ (q ^ 2 ∣ ∑ j ∈ range q, R ^ j) := fun hdiv ↦ by
    rw [show ∑ j ∈ range q, R ^ j = q + (s * k + M) * q ^ 2 by rw [hM, htri]; ring] at hdiv
    have hle := Nat.le_of_dvd hq.pos ((Nat.dvd_add_left (dvd_mul_left (q ^ 2) (s * k + M))).mp hdiv)
    have hgt : q < q ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hq.pos hq.one_lt
    omega
  have hb_le1 : b ≤ 1 := by by_contra hb2; exact hq2_ndvd (hb ▸ Nat.pow_dvd_pow q (by omega))
  have hT_le_q : ∑ j ∈ range q, R ^ j ≤ q := by rw [hb]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le1 with rfl | rfl <;> simp only [pow_zero, pow_one] <;> omega
  have := geom_sum_ge_one_add_nb1 (R := R) (m := q) (by omega); have := Nat.mul_le_mul_right q hk1; omega

/-- **[Block 1 — T1]** `σ 1 (r ^ (2 * f)) = q ^ c` forces `r % q ≠ 1`. -/
theorem sigma_even_pow_eq_prime_pow_not_mod_one {q r f c : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hr : r.Prime) (hf : 1 ≤ f) (_hc : 1 ≤ c)
    (hσ : σ 1 (r ^ (2 * f)) = q ^ c) : r % q ≠ 1 := fun hrq ↦
  geom_sum_not_dvd_prime_pow_of_mod_one_nb1 hq hq_odd hr.two_le hrq (by omega) (dvd_of_eq (sigma_one_prime_pow hr (2 * f) ▸ hσ))

/-- **[Block 1 — T2]** Prime-exponent rigidity for `σ 1 (r ^ (2 * f)) = q ^ c`. -/
theorem sigma_even_pow_eq_prime_pow_prime_index {q r f c : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hr : r.Prime) (hr_odd : Odd r) (hf : 1 ≤ f) (hc : 1 ≤ c)
    (hσ : σ 1 (r ^ (2 * f)) = q ^ c) :
    (2 * f + 1).Prime ∧ (2 * f + 1) ∣ q - 1 ∧ 2 * q ^ c < 3 * r ^ (2 * f) ∧ r ^ (2 * f) < q ^ c := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hrq_ne1 : r % q ≠ 1 := sigma_even_pow_eq_prime_pow_not_mod_one hq hq_odd hr hf hc hσ
  have hσ_sum : ∑ i ∈ range (2 * f + 1), r ^ i = q ^ c := by rwa [sigma_one_prime_pow hr] at hσ
  obtain ⟨d, hd_prime, t, ht⟩ := Nat.exists_prime_and_dvd (by omega : 2 * f + 1 ≠ 1)
  have hsplit := geom_sum_mul_split_nb1 r d t; rw [← ht, hσ_sum] at hsplit
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp ⟨_, hsplit⟩
  have hA_gt1 : 1 < ∑ j ∈ range d, r ^ j := lt_of_lt_of_le (by omega) (geom_sum_ge_one_add_nb1 hd_prime.two_le)
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at ha; omega
  have hrd_mod1 : r ^ d % q = 1 := by
    have hrd_eq : 1 + (r - 1) * ∑ j ∈ range d, r ^ j = r ^ d := by have h := sigma_one_prime_pow_geom_eq hr (d - 1); rwa [sigma_one_prime_pow hr, Nat.sub_add_cancel hd_prime.one_le] at h
    rcases (ha ▸ dvd_pow_self q (by omega) : q ∣ ∑ j ∈ range d, r ^ j) with ⟨w, hw⟩
    rw [← hrd_eq, hw, show (r - 1) * (q * w) = q * ((r - 1) * w) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]
  have ht_eq1 : t = 1 := by
    by_contra ht_ne1; have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have hrd2 : 2 ≤ r ^ d := le_trans hr.two_le (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hr.pos hd_prime.one_le))
    exact geom_sum_not_dvd_prime_pow_of_mod_one_nb1 (m := t) hq hq_odd hrd2 hrd_mod1 (by omega) ⟨_, by rw [mul_comm]; exact hsplit⟩
  have h2f1_eq_d : 2 * f + 1 = d := by rw [ht, ht_eq1, mul_one]
  have h2f1_dvd : (2 * f + 1) ∣ q - 1 := by
    rw [h2f1_eq_d]; have : Fact q.Prime := ⟨hq⟩
    have hxd : (r : ZMod q) ^ d = 1 := by simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (r ^ d) 1 q).mpr (by rw [hrd_mod1, Nat.mod_eq_of_lt hq.one_lt])
    have hx_ne1 : (r : ZMod q) ≠ 1 := fun h1 ↦ by have hm := (ZMod.natCast_eq_natCast_iff' r 1 q).mp (by simpa only [Nat.cast_one] using h1); rw [Nat.mod_eq_of_lt hq.one_lt] at hm; exact hrq_ne1 hm
    have hx_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hd_prime.ne_zero] at hxd; exact zero_ne_one hxd
    by_contra hndvd; have hgcd := (pow_gcd_eq_one (M := ZMod q)).mpr ⟨hxd, ZMod.pow_card_sub_one_eq_one hx_ne0⟩
    rw [(hd_prime.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one, pow_one] at hgcd; exact hx_ne1 hgcd
  have hlt_qc : r ^ (2 * f) < q ^ c := by rw [← hσ_sum, sum_range_succ]; have hpos : 0 < ∑ i ∈ range (2 * f), r ^ i := sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
  have h2qc_lt : 2 * q ^ c < 3 * r ^ (2 * f) := by
    have hgeom := sigma_one_prime_pow_geom_eq hr (2 * f); rw [hσ, pow_succ'] at hgeom; have h1 : (r - 1) * q ^ c < r * r ^ (2 * f) := by omega
    exact Nat.lt_of_mul_lt_mul_left <| by
      calc (r - 1) * (2 * q ^ c) = 2 * ((r - 1) * q ^ c) := by ring
        _ < 2 * (r * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ ≤ (3 * (r - 1)) * r ^ (2 * f) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = (r - 1) * (3 * r ^ (2 * f)) := by ring
  exact ⟨h2f1_eq_d ▸ hd_prime, h2f1_dvd, h2qc_lt, hlt_qc⟩

/-! ### Block 2 — Weierstrass product, geometric tail on `ℚ`, and `R_cut` certificate engine -/

/-- **[Block 2 — T1]** Weierstrass product lower bound on `ℚ`. -/
theorem weierstrass_prod_ge {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ S, 0 ≤ a x ∧ a x < 1) : 1 - ∑ x ∈ S, a x ≤ ∏ x ∈ S, (1 - a x) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, sub_zero, le_refl]
  | insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]; have hax := ha x (mem_insert_self x s); have hih := ih fun y hy ↦ ha y (mem_insert_of_mem hy)
    have hmul := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - a x)
    have hprod_nn : 0 ≤ a x * ∑ y ∈ s, a y := mul_nonneg hax.1 (sum_nonneg fun y hy ↦ (ha y (mem_insert_of_mem hy)).1)
    linarith

/-- **[Block 2 — T2]** Geometric tail sum bound on `ℚ`. -/
theorem geom_tail_sum_inv_lt {S : Finset ℕ} {q ℓ c₀ A M N : ℕ} {k : ℕ → ℕ}
    (_hℓ : 2 ≤ ℓ) (hA_pos : 0 < A) (hN_pos : 0 < N) (hNM : N < M)
    (hA : 3 * A ^ (ℓ - 1) ≤ 2 * q ^ c₀) (hMN : M ^ (ℓ - 1) ≤ q ^ 2 * N ^ (ℓ - 1))
    (hinj : Set.InjOn k (S : Set ℕ)) (hpos : ∀ r ∈ S, 0 < r)
    (hlb : ∀ r ∈ S, 2 * q ^ (c₀ + 2 * k r) < 3 * r ^ (ℓ - 1)) :
    ∑ r ∈ S, (1 : ℚ) / r < (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) := by
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA_pos
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN_pos
  have hMq : (0 : ℚ) < M := by exact_mod_cast (by omega : 0 < M)
  have hNMq : (N : ℚ) < M := by exact_mod_cast hNM
  have hterm : ∀ r ∈ S, (1 : ℚ) / r ≤ (1 / (A : ℚ)) * ((N : ℚ) / M) ^ (k r) := fun r hr ↦ by
    set j := k r
    have hnat : A * M ^ j < r * N ^ j := lt_of_pow_lt_pow_left₀ (ℓ - 1) (Nat.zero_le _) <| Nat.lt_of_mul_lt_mul_left (a := 3) <| by
      calc 3 * (A * M ^ j) ^ (ℓ - 1) = (3 * A ^ (ℓ - 1)) * (M ^ (ℓ - 1)) ^ j := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]; ring
        _ ≤ (2 * q ^ c₀) * (q ^ 2 * N ^ (ℓ - 1)) ^ j := Nat.mul_le_mul hA (Nat.pow_le_pow_left hMN j)
        _ = (2 * q ^ (c₀ + 2 * j)) * (N ^ j) ^ (ℓ - 1) := by rw [mul_pow, ← pow_mul q 2 j, ← pow_mul N (ℓ - 1) j, mul_comm (ℓ - 1) j, pow_mul N j (ℓ - 1), pow_add q c₀ (2 * j)]; ring
        _ < (3 * r ^ (ℓ - 1)) * (N ^ j) ^ (ℓ - 1) := Nat.mul_lt_mul_of_pos_right (hlb r hr) (pow_pos (pow_pos hN_pos j) (ℓ - 1))
        _ = 3 * (r * N ^ j) ^ (ℓ - 1) := by rw [mul_pow]; ring
    have hq_lt : (A : ℚ) * (M : ℚ) ^ j < (r : ℚ) * (N : ℚ) ^ j := by exact_mod_cast hnat
    have hrq : (0 : ℚ) < r := by exact_mod_cast hpos r hr
    rw [div_pow, one_div_mul_eq_div, div_div, div_le_div_iff₀ hrq (by positivity)]; linarith
  set K := (S.image k).sup id + 1; set x : ℚ := (N : ℚ) / M
  have hsub : S.image k ⊆ range K := fun j hj ↦ by rw [mem_range]; have hle : j ≤ (S.image k).sup id := Finset.le_sup (f := id) hj; omega
  have h1x : 0 < 1 - x := by dsimp only [x]; rw [sub_pos, div_lt_one hMq]; exact hNMq
  have hgeom_lt : ∑ j ∈ range K, x ^ j < 1 / (1 - x) := by have hge := geom_sum_mul_neg x K; have hxK : 0 < x ^ K := pow_pos (by positivity) K; rw [lt_div_iff₀ h1x]; linarith
  calc ∑ r ∈ S, (1 : ℚ) / r ≤ ∑ r ∈ S, (1 / (A : ℚ)) * x ^ (k r) := sum_le_sum hterm
    _ = (1 / (A : ℚ)) * ∑ j ∈ S.image k, x ^ j := by rw [← mul_sum, sum_image fun a ha b hb h ↦ hinj ha hb h]
    _ ≤ (1 / (A : ℚ)) * ∑ j ∈ range K, x ^ j := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ < (1 / (A : ℚ)) * (1 / (1 - x)) := mul_lt_mul_of_pos_left hgeom_lt (by positivity)
    _ = (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) := by dsimp only [x]; field_simp [hAq.ne', hMq.ne', show (M : ℚ) - N ≠ 0 by linarith]

private theorem narrow_band_generator_eq_nb2 {n q q' : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hq'_mem : q' ∈ P.m.primeFactors)
    (hu : P.u = q ^ P.m.factorization q) (hu' : P.u = q' ^ P.m.factorization q') : q = q' := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he1 : 1 ≤ P.m.factorization q := (hq_pr.dvd_iff_one_le_factorization (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  exact (Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors hq'_mem)).mp (hq_pr.dvd_of_dvd_pow (by rw [← hu', hu]; exact dvd_pow_self q (by omega)))

/-- **[Block 2 — T3]** Sharp abundancy lower bound on `P.v` in the Dris narrow band. -/
theorem narrow_band_abundancy_lb (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1) < ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := by
  obtain ⟨hs1, _, _, _, _, _, _, _, q', hq'_mem, hq'7, he'2, _, hu'_eq, _, hp'_eq, _, hcop_q'v, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := narrow_band_generator_eq_nb2 P hq_mem hq'_mem hu_eq hu'_eq
  subst hqq'; set e : ℕ := P.m.factorization q; have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_eq : P.m = q ^ e * P.v := by change P.s * P.u * P.v = q ^ e * P.v; rw [hs1, hu_eq, one_mul]
  have hmpf : P.m.primeFactors = insert q P.v.primeFactors := by rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero _ hq_pr.ne_zero) P.hv_pos.ne', Nat.primeFactors_prime_pow (by omega) hq_pr, singleton_union]
  have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦ (hq_pr.coprime_iff_not_dvd.mp hcop_q'v) (Nat.dvd_of_mem_primeFactors hqv)
  obtain ⟨hnpf_m, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
  have h2_lt : (2 : ℚ) < ∏ r ∈ n.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := by
    have hden_pos : (0 : ℚ) < ∏ r ∈ n.primeFactors, ((r : ℚ) - 1) := prod_pos fun r hr ↦ by have : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); linarith
    have hcast_q : ((2 * ∏ r ∈ n.primeFactors, (r - 1) : ℕ) : ℚ) < ((∏ r ∈ n.primeFactors, r : ℕ) : ℚ) := by exact_mod_cast (abundancy_radical_totient_bound n hperf).2
    push_cast at hcast_q
    rw [show ∏ r ∈ n.primeFactors, ((r - 1 : ℕ) : ℚ) = ∏ r ∈ n.primeFactors, ((r : ℚ) - 1) from prod_congr rfl fun r hr ↦ by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hr).one_le, Nat.cast_one]] at hcast_q
    rw [prod_div_distrib, lt_div_iff₀ hden_pos]; exact hcast_q
  rw [hnpf_m, prod_insert hp_not_m, hmpf, prod_insert hq_not_v] at h2_lt
  have hp_ge : 49 * q + 1 ≤ P.p := by
    have he2 : 2 ≤ e := he'2
    have hq4_lt : q ^ 4 < P.p := by
      rw [hp'_eq]; have := Nat.pow_le_pow_right hq_pr.pos (show 4 ≤ 2 * e by omega)
      have h2 : q ^ (2 * e) < σ 1 (q ^ (2 * e)) := by rw [sigma_one_prime_pow hq_pr, sum_range_succ]; have hpos : 0 < ∑ i ∈ range (2 * e), q ^ i := sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
      omega
    have h343 : 343 * q ≤ q ^ 4 := by rw [show q ^ 4 = q ^ 3 * q by ring]; exact Nat.mul_le_mul_right q (le_trans (by decide) (Nat.pow_le_pow_left hq'7 3))
    omega
  have hqq : (7 : ℚ) ≤ q := by exact_mod_cast hq'7
  have hpq : (49 * (q : ℚ) + 1) ≤ P.p := by exact_mod_cast hp_ge
  have hp_rat : (P.p : ℚ) / ((P.p : ℚ) - 1) ≤ (49 * (q : ℚ) + 1) / (49 * (q : ℚ)) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hv_nn : 0 ≤ ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := prod_nonneg fun r hr ↦ by have : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); exact div_nonneg (by linarith) (by linarith)
  have hstep : ((P.p : ℚ) / ((P.p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤ (49 * (q : ℚ) + 1) / (49 * ((q : ℚ) - 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hp_rat (div_nonneg (by linarith : (0 : ℚ) ≤ q) (by linarith : (0 : ℚ) ≤ (q : ℚ) - 1))
    rwa [show (49 * (q : ℚ) + 1) / (49 * (q : ℚ)) * ((q : ℚ) / ((q : ℚ) - 1)) = (49 * (q : ℚ) + 1) / (49 * ((q : ℚ) - 1)) by field_simp [show (q : ℚ) ≠ 0 by linarith, show (q : ℚ) - 1 ≠ 0 by linarith]] at hmul
  have hprod_lt : (2 : ℚ) < ((49 * (q : ℚ) + 1) / (49 * ((q : ℚ) - 1))) * ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := by rw [← mul_assoc] at h2_lt; exact lt_of_lt_of_le h2_lt (mul_le_mul_of_nonneg_right hstep hv_nn)
  rw [div_lt_iff₀ (by linarith)]; have hpos : (0 : ℚ) < 49 * ((q : ℚ) - 1) := by linarith
  have h := mul_lt_mul_of_pos_right hprod_lt hpos
  rw [show (49 * (q : ℚ) + 1) / (49 * ((q : ℚ) - 1)) * (∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1)) * (49 * ((q : ℚ) - 1)) = (49 * (q : ℚ) + 1) * ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) by field_simp [hpos.ne', show (q : ℚ) - 1 ≠ 0 by linarith]] at h; linarith

/-- **[Block 2 — T4]** Contradiction from a reciprocal sum bound on `P.v.primeFactors`. -/
theorem narrow_band_contra_of_split (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) (B : ℚ) (hB1 : B < 1)
    (hsum : ∑ r ∈ P.v.primeFactors, (1 : ℚ) / r ≤ B) (hbd : 1 / (1 - B) ≤ (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1)) : False := by
  have hlb := narrow_band_abundancy_lb n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hW : 1 - B ≤ ∏ r ∈ P.v.primeFactors, (1 - (1 : ℚ) / r) := by
    have := weierstrass_prod_ge P.v.primeFactors (fun r ↦ (1 : ℚ) / r) fun r hr ↦ by have hr2 : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    linarith
  have hprod_one : (∏ r ∈ P.v.primeFactors, (1 - (1 : ℚ) / r)) * (∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1)) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun r hr ↦ by have hr2 : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); field_simp [show (r : ℚ) ≠ 0 by linarith, show (r : ℚ) - 1 ≠ 0 by linarith]
  have hv_nn : 0 ≤ ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := prod_nonneg fun r hr ↦ by have : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); exact div_nonneg (by linarith) (by linarith)
  have hprod_le : ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) ≤ 1 / (1 - B) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - B)]; exact le_trans (mul_le_mul_of_nonneg_left hW hv_nn) (by rw [mul_comm, hprod_one])
  linarith

/-! #### Private certificate engine -/

private def cExp {n : ℕ} (P : OddPerfectParams n) (q r : ℕ) : ℕ := (σ 1 (r ^ (2 * P.v.factorization r))).factorization q
private def VInfo {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : Prop :=
  ∀ r ∈ P.v.primeFactors, r.Prime ∧ Odd r ∧ 1 ≤ P.v.factorization r ∧ (2 * P.v.factorization r + 1).Prime ∧ (2 * P.v.factorization r + 1) ∣ q - 1 ∧
    1 ≤ cExp P q r ∧ Odd (cExp P q r) ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ cExp P q r ∧ 2 * q ^ cExp P q r < 3 * r ^ (2 * P.v.factorization r) ∧ r ^ (2 * P.v.factorization r) < q ^ cExp P q r
private def TailSpec (q ℓ c₀ A M N : ℕ) : Prop := 3 ≤ ℓ ∧ c₀ % 2 = 1 ∧ 0 < A ∧ 0 < N ∧ N < M ∧ 3 * A ^ (ℓ - 1) ≤ 2 * q ^ c₀ ∧ M ^ (ℓ - 1) ≤ q ^ 2 * N ^ (ℓ - 1)
private def CutSpec (q ℓ c₀ R : ℕ) : Prop := c₀ = 1 ∨ (q ^ (c₀ - 2) ≤ R ^ (ℓ - 1) ∧ ∀ r, r.Prime → Odd r → r < R → ∀ c, 1 ≤ c → Odd c → σ 1 (r ^ (ℓ - 1)) ≠ q ^ c)

private theorem sigma_strictMono_nb {r₁ r₂ k : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hk : 1 ≤ k) (hlt : r₁ < r₂) : σ 1 (r₁ ^ k) < σ 1 (r₂ ^ k) := by
  rw [sigma_one_prime_pow hr₁, sigma_one_prime_pow hr₂]; exact sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ⟨1, mem_range.mpr (by omega), by simpa only [pow_one] using hlt⟩

private theorem nb_v_info {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p)
    (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) : q.Prime ∧ Odd q ∧ 7 ≤ q ∧ VInfo P q := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, hq'7, _, _, hu'_eq, _, _, _, _, _, hcomp'⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := narrow_band_generator_eq_nb2 P hq_mem hq'_mem hu_eq hu'_eq
  subst hqq'; have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem; have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  refine ⟨hq_pr, hq_odd, hq'7, fun r hr ↦ ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd_n : r ∣ n := by conv_rhs => rw [P.hn_eq]
                              exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _) (by decide)) _
  have hr_odd : Odd r := Odd.of_dvd_nat hodd hr_dvd_n
  have hf1 : 1 ≤ P.v.factorization r := (hr_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨c, hc1, hc_odd, hc_eq⟩ := hcomp' r hr
  have hfact : cExp P q r = c := by dsimp only [cExp]; rw [hc_eq, hq_pr.factorization_pow, Finsupp.single_eq_same]
  obtain ⟨hℓp, hℓd, h2qc, hrlt⟩ := sigma_even_pow_eq_prime_pow_prime_index hq_pr hq_odd hr_pr hr_odd hf1 hc1 hc_eq
  exact ⟨hr_pr, hr_odd, hf1, hℓp, hℓd, hfact ▸ hc1, hfact ▸ hc_odd, hfact ▸ hc_eq, hfact ▸ h2qc, hfact ▸ hrlt⟩

private theorem nb_tail_bucket_lt {n q ℓ c₀ A M N : ℕ} {T : Finset ℕ} (P : OddPerfectParams n) (hts : TailSpec q ℓ c₀ A M N)
    (hT : ∀ r ∈ T, r.Prime ∧ 2 * P.v.factorization r + 1 = ℓ ∧ c₀ ≤ cExp P q r ∧ Odd (cExp P q r) ∧
      σ 1 (r ^ (2 * P.v.factorization r)) = q ^ cExp P q r ∧ 2 * q ^ cExp P q r < 3 * r ^ (2 * P.v.factorization r)) :
    ∑ r ∈ T, (1 : ℚ) / r < (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) := by
  obtain ⟨hℓ3, hc₀2, hA_pos, hN_pos, hNM, hA, hMN⟩ := hts; let kfun : ℕ → ℕ := fun r ↦ (cExp P q r - c₀) / 2
  have hinj : Set.InjOn kfun (T : Set ℕ) := fun r₁ hr₁ r₂ hr₂ hk_eq ↦ by
    obtain ⟨hr₁_pr, hℓ₁, hc₁_ge, hc₁_odd, hσ₁, _⟩ := hT r₁ hr₁; obtain ⟨hr₂_pr, hℓ₂, hc₂_ge, hc₂_odd, hσ₂, _⟩ := hT r₂ hr₂
    have hc_eq : cExp P q r₁ = cExp P q r₂ := by have := Nat.odd_iff.mp hc₁_odd; have := Nat.odd_iff.mp hc₂_odd; dsimp only [kfun] at hk_eq; omega
    have hσ_eq : σ 1 (r₁ ^ (2 * P.v.factorization r₁)) = σ 1 (r₂ ^ (2 * P.v.factorization r₁)) := by rw [hσ₁, hc_eq, show 2 * P.v.factorization r₁ = 2 * P.v.factorization r₂ by omega, ← hσ₂]
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact absurd hσ_eq (sigma_strictMono_nb hr₁_pr hr₂_pr (by omega) hlt).ne
    · exact heq
    · exact absurd hσ_eq.symm (sigma_strictMono_nb hr₂_pr hr₁_pr (by omega) hgt).ne
  refine geom_tail_sum_inv_lt (by omega) hA_pos hN_pos hNM hA hMN hinj (fun r hr ↦ (hT r hr).1.pos) fun r hr ↦ ?_
  obtain ⟨_, hℓr, hc_ge, hc_odd, _, h2qc⟩ := hT r hr
  have hc_split : c₀ + 2 * kfun r = cExp P q r := by have := Nat.odd_iff.mp hc_odd; dsimp only [kfun]; omega
  rw [hc_split, show ℓ - 1 = 2 * P.v.factorization r by omega]; exact h2qc

private theorem km {q ℓ r c : ℕ} (hr : r.Prime) (hc : 1 ≤ c) (h : 1 < q ∧ 1 ≤ ℓ ∧ r ^ ℓ % q ≠ 1) (hσ : σ 1 (r ^ (ℓ - 1)) = q ^ c) : False := by
  have hgeom := sigma_one_prime_pow_geom_eq hr (ℓ - 1); rw [Nat.sub_add_cancel h.2.1, hσ] at hgeom
  rcases dvd_pow_self q (by omega : c ≠ 0) with ⟨w, hw⟩
  exact h.2.2 (by rw [← hgeom, hw, show (r - 1) * (q * w) = q * ((r - 1) * w) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1])

private theorem kb {q ℓ r c : ℕ} (c_lo : ℕ) (hr : r.Prime) (hr_odd : Odd r) (hc1 : 1 ≤ c) (hc_odd : Odd c)
    (h : q.Prime ∧ q % 2 = 1 ∧ ℓ % 2 = 1 ∧ 3 ≤ ℓ ∧ c_lo % 2 = 1 ∧ q ^ c_lo < r ^ (ℓ - 1) ∧ 3 * r ^ (ℓ - 1) ≤ 2 * q ^ (c_lo + 2)) (hσ : σ 1 (r ^ (ℓ - 1)) = q ^ c) : False := by
  obtain ⟨hq, hq2, hℓ2, hℓ3, hlo2, hlo, hhi⟩ := h; obtain ⟨f, hf⟩ := Nat.odd_iff.mpr hℓ2; have hfe : ℓ - 1 = 2 * f := by omega
  rw [hfe] at hlo hhi hσ; obtain ⟨_, _, h2qc, hrlt⟩ := sigma_even_pow_eq_prime_pow_prime_index hq (Nat.odd_iff.mpr hq2) hr hr_odd (by omega) hc1 hσ
  rcases (show c ≤ c_lo ∨ c_lo + 2 ≤ c by have := Nat.odd_iff.mp hc_odd; omega) with hle | hge
  · exact absurd (lt_of_lt_of_le hrlt (Nat.pow_le_pow_right hq.pos hle)) (not_lt.mpr hlo.le)
  · have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq.pos hge); omega

private theorem nb_bucket_rcut_lt {n q ℓ c₀ A M N R : ℕ} (P : OddPerfectParams n) (hq_pr : q.Prime) (hv_info : VInfo P q)
    (hts : TailSpec q ℓ c₀ A M N) (hcut : CutSpec q ℓ c₀ R) :
    ∑ r ∈ P.v.primeFactors.filter (fun r ↦ 2 * P.v.factorization r + 1 = ℓ), (1 : ℚ) / r < (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) := by
  refine nb_tail_bucket_lt P hts fun r hr ↦ ?_; obtain ⟨hrv, hℓr⟩ := mem_filter.mp hr; obtain ⟨hrp, hrodd, _, _, _, hc1, hcodd, hσ, h2qc, hrlt⟩ := hv_info r hrv
  refine ⟨hrp, hℓr, ?_, hcodd, hσ, h2qc⟩; rcases hcut with rfl | ⟨hR, hkill⟩
  · exact hc1
  · by_contra hlt; have := hts.2.1; have hle : cExp P q r ≤ c₀ - 2 := by have := Nat.odd_iff.mp hcodd; omega
    have hr_pow_lt : r ^ (ℓ - 1) < R ^ (ℓ - 1) := by rw [show ℓ - 1 = 2 * P.v.factorization r by omega] at hR ⊢; exact lt_of_lt_of_le hrlt (le_trans (Nat.pow_le_pow_right hq_pr.pos hle) hR)
    exact hkill r hrp hrodd (lt_of_pow_lt_pow_left₀ (ℓ - 1) (Nat.zero_le R) hr_pow_lt) _ hc1 hcodd (by rwa [show ℓ - 1 = 2 * P.v.factorization r by omega])

private theorem nb_one_branch {n q : ℕ} (a ℓ c₀ A M N R : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q)
    (hc : q - 1 = 2 ^ a * ℓ ∧ ℓ.Prime ∧ TailSpec q ℓ c₀ A M N ∧ (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) < 1 ∧
      1 / (1 - (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N))) ≤ (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1)) (hcut : CutSpec q ℓ c₀ R) : False := by
  obtain ⟨hq_pr, _, _, hv_info⟩ := nb_v_info hodd hperf P hα1 hm_lt hq_mem hu_eq; obtain ⟨hq_sub, hℓ_pr, hts, hB1, hbd⟩ := hc
  have hlt := nb_bucket_rcut_lt (ℓ := ℓ) (c₀ := c₀) (A := A) (M := M) (N := N) (R := R) P hq_pr hv_info hts hcut
  have hsub : P.v.primeFactors ⊆ P.v.primeFactors.filter (fun r ↦ 2 * P.v.factorization r + 1 = ℓ) := fun r hr ↦ by
    obtain ⟨_, _, _, hℓp, hℓd, _⟩ := hv_info r hr
    have hcop : Nat.Coprime (2 * P.v.factorization r + 1) (2 ^ a) := (hℓp.coprime_iff_not_dvd.mpr fun h2 ↦ by have := Nat.le_of_dvd (by decide) h2; omega).pow_right a
    exact mem_filter.mpr ⟨hr, (Nat.prime_dvd_prime_iff_eq hℓp hℓ_pr).mp (hcop.dvd_of_dvd_mul_left (hq_sub ▸ hℓd))⟩
  exact narrow_band_contra_of_split n hodd hperf P hα1 hm_lt q hq_mem hu_eq _ hB1 (le_trans (sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (1 : ℚ) / r) hsub fun _ _ _ ↦ by positivity) hlt.le) hbd

private theorem nb_two_branch {n q : ℕ} (a ℓ₁ c₁ A₁ M₁ N₁ R₁ ℓ₂ c₂ A₂ M₂ N₂ R₂ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q)
    (hc : q - 1 = 2 ^ a * (ℓ₁ * ℓ₂) ∧ ℓ₁.Prime ∧ ℓ₂.Prime ∧ TailSpec q ℓ₁ c₁ A₁ M₁ N₁ ∧ TailSpec q ℓ₂ c₂ A₂ M₂ N₂ ∧
      (M₁ : ℚ) / ((A₁ : ℚ) * ((M₁ : ℚ) - N₁)) + (M₂ : ℚ) / ((A₂ : ℚ) * ((M₂ : ℚ) - N₂)) < 1 ∧
      1 / (1 - ((M₁ : ℚ) / ((A₁ : ℚ) * ((M₁ : ℚ) - N₁)) + (M₂ : ℚ) / ((A₂ : ℚ) * ((M₂ : ℚ) - N₂)))) ≤ (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1))
    (hcut₁ : CutSpec q ℓ₁ c₁ R₁) (hcut₂ : CutSpec q ℓ₂ c₂ R₂) : False := by
  obtain ⟨hq_pr, _, _, hv_info⟩ := nb_v_info hodd hperf P hα1 hm_lt hq_mem hu_eq; obtain ⟨hq_sub, hℓ₁_pr, hℓ₂_pr, hb1, hb2, hB1, hbd⟩ := hc
  let S₁ := P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ₁; let S₂ := P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ₂
  have h1 := nb_bucket_rcut_lt (ℓ := ℓ₁) (c₀ := c₁) (A := A₁) (M := M₁) (N := N₁) (R := R₁) P hq_pr hv_info hb1 hcut₁
  have h2 := nb_bucket_rcut_lt (ℓ := ℓ₂) (c₀ := c₂) (A := A₂) (M := M₂) (N := N₂) (R := R₂) P hq_pr hv_info hb2 hcut₂
  have hsub : P.v.primeFactors ⊆ S₁ ∪ S₂ := fun r hr ↦ by
    obtain ⟨_, _, _, hℓp, hℓd, _⟩ := hv_info r hr; rw [mem_union]
    have hcop : Nat.Coprime (2 * P.v.factorization r + 1) (2 ^ a) := (hℓp.coprime_iff_not_dvd.mpr fun h2 ↦ by have := Nat.le_of_dvd (by decide) h2; omega).pow_right a
    rcases hℓp.dvd_mul.mp (hcop.dvd_of_dvd_mul_left (hq_sub ▸ hℓd)) with h | h
    · exact Or.inl (mem_filter.mpr ⟨hr, (Nat.prime_dvd_prime_iff_eq hℓp hℓ₁_pr).mp h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hr, (Nat.prime_dvd_prime_iff_eq hℓp hℓ₂_pr).mp h⟩)
  have hu := sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun r : ℕ ↦ (1 : ℚ) / r); have hnn : 0 ≤ ∑ r ∈ S₁ ∩ S₂, (1 : ℚ) / r := sum_nonneg fun _ _ ↦ by positivity
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (1 : ℚ) / r) hsub fun _ _ _ ↦ by positivity
  exact narrow_band_contra_of_split n hodd hperf P hα1 hm_lt q hq_mem hu_eq ((M₁ : ℚ) / ((A₁ : ℚ) * ((M₁ : ℚ) - N₁)) + (M₂ : ℚ) / ((A₂ : ℚ) * ((M₂ : ℚ) - N₂))) hB1 (by linarith) hbd

/-! ### Block 3 — Annihilation of ALL shifted 5-smooth primes `q = 2^a 3^b 5^c + 1` -/

private theorem nb_c1_le {n q ℓ R₀ : ℕ} (P : OddPerfectParams n) (hv_info : VInfo P q) (hℓ3 : 3 ≤ ℓ) (hR₀ : 0 < R₀)
    (hmin : ∀ r, r.Prime → Odd r → σ 1 (r ^ (ℓ - 1)) = q → R₀ ≤ r) :
    ∑ r ∈ (P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ).filter (fun r ↦ cExp P q r = 1), (1 : ℚ) / r ≤ 1 / (R₀ : ℚ) := by
  set T := (P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ).filter (fun r ↦ cExp P q r = 1)
  have hT : ∀ r ∈ T, r.Prime ∧ σ 1 (r ^ (ℓ - 1)) = q ∧ R₀ ≤ r := fun r hr ↦ by
    obtain ⟨hrℓ, hc1⟩ := mem_filter.mp hr; obtain ⟨hrv, hℓr⟩ := mem_filter.mp hrℓ; obtain ⟨hrp, hro, _, _, _, _, _, hσ, _, _⟩ := hv_info r hrv
    rw [hc1, pow_one, show 2 * P.v.factorization r = ℓ - 1 by omega] at hσ; exact ⟨hrp, hσ, hmin r hrp hro hσ⟩
  by_cases he : T = ∅
  · rw [he, sum_empty]; exact div_nonneg zero_le_one (by exact_mod_cast hR₀.le)
  · obtain ⟨r₀, hr₀⟩ := ne_empty_iff_nonempty.mp he
    have hTeq : T = {r₀} := by
      ext r; simp only [mem_singleton]; refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ hr₀⟩
      obtain ⟨hrp, hσr, _⟩ := hT r hr; obtain ⟨hr₀p, hσr₀, _⟩ := hT r₀ hr₀
      rcases lt_trichotomy r r₀ with hlt | heq | hgt
      · exact absurd (hσr.trans hσr₀.symm) (sigma_strictMono_nb hrp hr₀p (by omega) hlt).ne
      · exact heq
      · exact absurd (hσr₀.trans hσr.symm) (sigma_strictMono_nb hr₀p hrp (by omega) hgt).ne
    rw [hTeq, sum_singleton]; exact one_div_le_one_div_of_le (by exact_mod_cast hR₀) (by exact_mod_cast (hT r₀ hr₀).2.2)

private theorem no_lt3 {q ℓ : ℕ} : ∀ r, r.Prime → Odd r → r < 3 → ∀ c, 1 ≤ c → Odd c → σ 1 (r ^ (ℓ - 1)) ≠ q ^ c :=
  fun _ hr hro hlt _ _ _ _ ↦ by have := hr.two_le; have := Nat.odd_iff.mp hro; omega

/-- **[Block 3 — Main Theorem]** Annihilation of all shifted 5-smooth prime generators `q = 2^a 3^b 5^c + 1`. -/
theorem narrow_band_no_five_smooth_pred (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors)
    (hu_eq : P.u = q ^ P.m.factorization q) (h5 : ∀ ℓ, ℓ.Prime → Odd ℓ → ℓ ∣ q - 1 → ℓ = 3 ∨ ℓ = 5) : False := by
  obtain ⟨hq_pr, hq_odd, hq7, hv_info⟩ := nb_v_info hodd hperf P hα1 hm_lt hq_mem hu_eq
  let S3 := P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = 3; let S5 := P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = 5
  let S3_1 := S3.filter fun r ↦ cExp P q r = 1; let S3_t := S3.filter fun r ↦ ¬ cExp P q r = 1
  let S5_1 := S5.filter fun r ↦ cExp P q r = 1; let S5_t := S5.filter fun r ↦ ¬ cExp P q r = 1
  have hsplit : ∑ r ∈ P.v.primeFactors, (1 : ℚ) / r ≤ (∑ r ∈ S3_1, (1 : ℚ) / r) + (∑ r ∈ S3_t, (1 : ℚ) / r) + (∑ r ∈ S5_1, (1 : ℚ) / r) + (∑ r ∈ S5_t, (1 : ℚ) / r) := by
    have hsub : P.v.primeFactors ⊆ S3 ∪ S5 := fun r hr ↦ by
      obtain ⟨_, _, _, hℓp, hℓd, _⟩ := hv_info r hr; rw [mem_union]
      rcases h5 _ hℓp ⟨P.v.factorization r, rfl⟩ hℓd with h | h
      · exact Or.inl (mem_filter.mpr ⟨hr, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hr, h⟩)
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (1 : ℚ) / r) hsub fun _ _ _ ↦ by positivity
    have h2 := sum_union_inter (s₁ := S3) (s₂ := S5) (f := fun r : ℕ ↦ (1 : ℚ) / r); have hnn : 0 ≤ ∑ r ∈ S3 ∩ S5, (1 : ℚ) / r := sum_nonneg fun _ _ ↦ by positivity
    have h3 := sum_filter_add_sum_filter_not S3 (fun r ↦ cExp P q r = 1) (fun r : ℕ ↦ (1 : ℚ) / r); have h4 := sum_filter_add_sum_filter_not S5 (fun r ↦ cExp P q r = 1) (fun r : ℕ ↦ (1 : ℚ) / r); linarith
  have htail_ge : ∀ q₀ ℓ A M N, q₀ ≤ q → TailSpec q₀ ℓ 3 A M N →
      ∑ r ∈ (P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ).filter (fun r ↦ ¬ cExp P q r = 1), (1 : ℚ) / r < (M : ℚ) / ((A : ℚ) * ((M : ℚ) - N)) :=
    fun q₀ ℓ A M N hq₀ ⟨hℓ3, hc3, hAp, hNp, hNM, hA, hMN⟩ ↦ nb_tail_bucket_lt P
      ⟨hℓ3, hc3, hAp, hNp, hNM, le_trans hA (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq₀ 3)), le_trans hMN (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq₀ 2))⟩ fun r hr ↦ by
      obtain ⟨hrℓ, hne1⟩ := mem_filter.mp hr; obtain ⟨hrv, hℓr⟩ := mem_filter.mp hrℓ; obtain ⟨hrp, _, _, _, _, hc1, hcodd, hσ, h2qc, _⟩ := hv_info r hrv; have := Nat.odd_iff.mp hcodd; exact ⟨hrp, hℓr, by omega, hcodd, hσ, h2qc⟩
  by_cases hq17 : 17 ≤ q
  · have hrhs17 : (1 : ℚ) / (1 - 7 / 15) ≤ (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1) := by
      have hqq : (17 : ℚ) ≤ q := (by exact_mod_cast hq17); rw [show (1 : ℚ) / (1 - 7 / 15) = 15 / 8 by norm_num, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    by_cases hq781 : q < 781
    · have hS3_1 : ∑ r ∈ S3_1, (1 : ℚ) / r ≤ 1 / 5 := nb_c1_le (ℓ := 3) (R₀ := 5) P hv_info (by decide) (by decide) fun r hrp hro hσ ↦ by
        by_contra hlt; have hr3 : r = 3 := by have := hrp.two_le; have := Nat.odd_iff.mp hro; omega
        rw [hr3, sigma_one_prime_pow Nat.prime_three] at hσ; norm_num [sum_range_succ] at hσ; omega
      have hS5_1_e : S5_1 = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
        obtain ⟨hr5, hc1⟩ := mem_filter.mp hr; obtain ⟨hrv, hℓ5⟩ := mem_filter.mp hr5; obtain ⟨hrp, hro, _, _, _, _, _, hσ, _, _⟩ := hv_info r hrv
        rw [hc1, pow_one, show 2 * P.v.factorization r = 4 by omega] at hσ
        by_cases hr5_ge : 5 ≤ r
        · have h5 : σ 1 (5 ^ 4) = 781 := by rw [sigma_one_prime_pow (by norm_num)]; norm_num [sum_range_succ]
          rcases eq_or_lt_of_le hr5_ge with rfl | hgt
          · omega
          · have := sigma_strictMono_nb (by norm_num) hrp (by decide : 1 ≤ 4) hgt; omega
        · have hr3 : r = 3 := by have := hrp.two_le; have := Nat.odd_iff.mp hro; omega
          rw [hr3, sigma_one_prime_pow Nat.prime_three] at hσ; norm_num [sum_range_succ] at hσ; exact (by norm_num : ¬ Nat.Prime 121) (hσ ▸ hq_pr)
      have hS3_t : ∑ r ∈ S3_t, (1 : ℚ) / r < 17 / 912 := lt_of_lt_of_le (htail_ge 17 3 57 17 1 hq17 (by unfold TailSpec; norm_num)) (by norm_num)
      have hS5_t : ∑ r ∈ S5_t, (1 : ℚ) / r < 4 / 21 := lt_of_lt_of_le (htail_ge 17 5 7 4 1 hq17 (by unfold TailSpec; norm_num)) (by norm_num)
      rw [hS5_1_e, sum_empty] at hsplit; exact narrow_band_contra_of_split n hodd hperf P hα1 hm_lt q hq_mem hu_eq (7 / 15) (by norm_num) (by linarith) hrhs17
    · have hq781_ge : 781 ≤ q := by omega
      have hS3_1 : ∑ r ∈ S3_1, (1 : ℚ) / r ≤ 1 / 23 := nb_c1_le (ℓ := 3) (R₀ := 23) P hv_info (by decide) (by decide) fun r hrp _ hσ ↦ by
        by_contra hlt; have hσ2 : σ 1 (r ^ 2) = 1 + r + r ^ 2 := by rw [sigma_one_prime_pow hrp]; simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one]
        change σ 1 (r ^ 2) = q at hσ; have hsq : r ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2; norm_num at hsq; omega
      have hS5_1 : ∑ r ∈ S5_1, (1 : ℚ) / r ≤ 1 / 5 := nb_c1_le (ℓ := 5) (R₀ := 5) P hv_info (by decide) (by decide) fun r hrp hro hσ ↦ by
        by_contra hlt; have hr3 : r = 3 := by have := hrp.two_le; have := Nat.odd_iff.mp hro; omega
        rw [hr3, sigma_one_prime_pow Nat.prime_three] at hσ; norm_num [sum_range_succ] at hσ; omega
      have hS3_t : ∑ r ∈ S3_t, (1 : ℚ) / r < 1 / 50 := lt_of_lt_of_le (htail_ge 781 3 100 2 1 hq781_ge (by unfold TailSpec; norm_num)) (by norm_num)
      have hS5_t : ∑ r ∈ S5_t, (1 : ℚ) / r < 1 / 96 := lt_of_lt_of_le (htail_ge 781 5 100 25 1 hq781_ge (by unfold TailSpec; norm_num)) (by norm_num)
      exact narrow_band_contra_of_split n hodd hperf P hα1 hm_lt q hq_mem hu_eq (7 / 15) (by norm_num) (by linarith) hrhs17
  · have hq_small : q = 7 ∨ q = 11 ∨ q = 13 := by have h9 : q ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hq_pr); have h15 : q ≠ 15 := fun h ↦ (by decide : ¬ Nat.Prime 15) (h ▸ hq_pr); have := Nat.odd_iff.mp hq_odd; omega
    rcases hq_small with rfl | rfl | rfl
    · exact nb_one_branch 1 3 3 15 7 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩)
    · exact nb_one_branch 1 5 3 5 3 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩)
    · have hS5_e : S5 = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr ↦ by obtain ⟨hrv, hℓ5⟩ := mem_filter.mp hr; have := (hv_info r hrv).2.2.2.2.1; rw [hℓ5] at this; exact absurd this (by decide)
      have hS3_1 : ∑ r ∈ S3_1, (1 : ℚ) / r ≤ 1 / 3 := nb_c1_le (ℓ := 3) (R₀ := 3) P hv_info (by decide) (by decide) fun _ hrp hro _ ↦ by have := hrp.two_le; have := Nat.odd_iff.mp hro; omega
      have hS3_t : ∑ r ∈ S3_t, (1 : ℚ) / r < 13 / 456 := lt_of_lt_of_le (htail_ge 13 3 38 13 1 le_rfl (by unfold TailSpec; norm_num)) (by norm_num)
      rw [show S5_1 = ∅ by dsimp only [S5_1]; rw [hS5_e]; rfl, show S5_t = ∅ by dsimp only [S5_t]; rw [hS5_e]; rfl, sum_empty] at hsplit
      exact narrow_band_contra_of_split n hodd hperf P hα1 hm_lt 13 hq_mem hu_eq (1 / 3 + 13 / 456) (by norm_num) (by linarith) (by norm_num)

/-! ### Block 4 — Annihilation of all 14 non-5-smooth primes `< 127` (`⇒ 127 ≤ q`) -/

private theorem prime_lt_127_cases_nb {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hq127 : q < 127) :
    q ∈ ([23, 29, 43, 47, 53, 59, 67, 71, 79, 83, 89, 103, 107, 113] : List ℕ) ∨ (∀ ℓ, ℓ.Prime → Odd ℓ → ℓ ∣ q - 1 → ℓ = 3 ∨ ℓ = 5) := by
  have h1 : (List.range 127).all (fun x ↦ decide (x < 7) || ([2, 3, 5, 7, 11] : List ℕ).any (fun d ↦ decide (d < x) && (x % d == 0)) ||
      (x ∈ ([23, 29, 43, 47, 53, 59, 67, 71, 79, 83, 89, 103, 107, 113] : List ℕ)) ||
      (x ∈ ([7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 97, 101, 109] : List ℕ))) = true := by decide
  have hx := List.all_eq_true.mp h1 q (List.mem_range.mpr hq127)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ((h | ⟨d, hd, hdx, hmod⟩) | hns) | hs
  · omega
  · exfalso; have hd2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega
  · exact Or.inl hns
  · right; intro ℓ hℓ hℓo hℓd
    have h2 : ([7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 97, 101, 109] : List ℕ).all (fun x ↦ (List.range x).all fun d ↦
        decide (d < 7) || decide ((x - 1) % d ≠ 0) || (d % 2 == 0) || (d % 3 == 0) || (d % 5 == 0)) = true := by decide
    by_contra hne; have hℓ7 : 7 ≤ ℓ := by have := hℓ.two_le; have := Nat.odd_iff.mp hℓo; omega
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h2 q hs) ℓ (List.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hℓd) (by omega)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hmod0 : (q - 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hℓd; have hℓ2 : ℓ % 2 ≠ 0 := by have := Nat.odd_iff.mp hℓo; omega
    have hℓ3 : ℓ % 3 ≠ 0 := fun h3 ↦ hne (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp (Nat.dvd_of_mod_eq_zero h3)).symm)
    have hℓ5 : ℓ % 5 ≠ 0 := fun h5 ↦ hne (Or.inr ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hℓ).mp (Nat.dvd_of_mod_eq_zero h5)).symm)
    rcases hc with (((h | h) | h) | h) | h <;> omega

private theorem odd_prime_lt_17_nb {r : ℕ} (hr : r.Prime) (hro : Odd r) (hlt : r < 17) : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 := by
  have h9 : r ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hr); have h15 : r ≠ 15 := fun h ↦ (by decide : ¬ Nat.Prime 15) (h ▸ hr); have := hr.two_le; have := Nat.odd_iff.mp hro; omega

private theorem km3 {q ℓ : ℕ} (h : 1 < q ∧ 1 ≤ ℓ ∧ 3 ^ ℓ % q ≠ 1) : ∀ r, r.Prime → Odd r → r < 5 → ∀ c, 1 ≤ c → Odd c → σ 1 (r ^ (ℓ - 1)) ≠ q ^ c :=
  fun r hr hro hlt c hc1 _ hσ ↦ by have h3 : r = 3 := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
                                   exact km (h3 ▸ hr) hc1 h (h3 ▸ hσ)

/-- **[Block 4 — Main Theorem]** Unconditional `127 ≤ q` in the Dris narrow band. -/
theorem narrow_band_q_ge_127 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) : 127 ≤ q := by
  by_contra hlt127; obtain ⟨hq_pr, _, hq7, _⟩ := nb_v_info hodd hperf P hα1 hm_lt hq_mem hu_eq
  rcases prime_lt_127_cases_nb hq_pr hq7 (by omega) with hns | h5
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hns
    rcases hns with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact nb_one_branch 1 11 7 8 3 2 5 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 hco hσ ↦ by
        have h3 : r = 3 := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
        exact kb 3 (h3 ▸ hr) (h3 ▸ hro) hc1 hco (by norm_num) (h3 ▸ hσ)⟩)
    · exact nb_one_branch 2 7 3 5 3 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩)
    · exact nb_two_branch 1 3 1 5 43 1 3 7 3 6 3 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inl rfl) (Or.inr ⟨by norm_num, no_lt3⟩)
    · exact nb_one_branch 1 23 13 9 4 3 7 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 hco hσ ↦ by
        rcases (show r = 3 ∨ r = 5 by have := hr.two_le; have := Nat.odd_iff.mp hro; omega) with rfl | rfl
        · exact kb 5 hr hro hc1 hco (by norm_num) hσ
        · exact km hr hc1 (by norm_num) hσ⟩)
    · exact nb_one_branch 2 13 5 5 7 4 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩)
    · exact nb_one_branch 1 29 17 11 4 3 11 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 hco hσ ↦ by
        rcases odd_prime_lt_17_nb hr hro (by omega) with rfl | rfl | rfl | h
        · exact kb 7 hr hro hc1 hco (by norm_num) hσ
        · exact kb 11 hr hro hc1 hco (by norm_num) hσ
        · exact kb 13 hr hro hc1 hco (by norm_num) hσ
        · rcases h with rfl | rfl <;> omega⟩)
    · exact nb_two_branch 1 3 1 6 67 1 3 11 5 7 2 1 5 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inl rfl) (Or.inr ⟨by norm_num, km3 (by norm_num)⟩)
    · exact nb_two_branch 1 5 3 22 8 1 3 7 3 7 4 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩) (Or.inr ⟨by norm_num, no_lt3⟩)
    · exact nb_two_branch 1 3 1 7 79 1 3 13 7 12 2 1 7 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inl rfl) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 _ hσ ↦ by
        rcases (show r = 3 ∨ r = 5 by have := hr.two_le; have := Nat.odd_iff.mp hro; omega) with rfl | rfl <;> exact km hr hc1 (by norm_num) hσ⟩)
    · exact nb_one_branch 1 41 23 12 11 9 11 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 hco hσ ↦ by
        rcases odd_prime_lt_17_nb hr hro (by omega) with rfl | rfl | rfl | h
        · exact kb 9 hr hro hc1 hco (by norm_num) hσ
        · exact km hr hc1 (by norm_num) hσ
        · exact kb 17 hr hro hc1 hco (by norm_num) hσ
        · rcases h with rfl | rfl <;> omega⟩)
    · exact nb_one_branch 3 11 5 9 2 1 5 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, km3 (by norm_num)⟩)
    · exact nb_two_branch 1 3 1 8 103 1 3 17 7 7 5 3 5 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inl rfl) (Or.inr ⟨by norm_num, km3 (by norm_num)⟩)
    · exact nb_one_branch 1 53 31 16 7 6 17 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, fun r hr hro hlt c hc1 hco hσ ↦ by
        rcases odd_prime_lt_17_nb hr hro hlt with rfl | rfl | rfl | rfl | rfl
        · exact kb 11 hr hro hc1 hco (by norm_num) hσ
        · exact km hr hc1 (by norm_num) hσ
        · exact km hr hc1 (by norm_num) hσ
        · exact kb 25 hr hro hc1 hco (by norm_num) hσ
        · exact kb 27 hr hro hc1 hco (by norm_num) hσ⟩)
    · exact nb_one_branch 4 7 3 9 4 1 3 hodd hperf P hα1 hm_lt hq_mem hu_eq (by unfold TailSpec; norm_num) (Or.inr ⟨by norm_num, no_lt3⟩)
  · exact narrow_band_no_five_smooth_pred n hodd hperf P hα1 hm_lt q hq_mem hu_eq h5

/-! ### Block 5 — Headline World-Record Theorems & Anti-Spoof Filter -/

/-- **[Block 5 — T1]** Narrow-band record: `127 ≤ q`, `137 ^ 8 ≤ P.u`, `137 ^ 16 ≤ P.index`, `137 ^ 16 < P.p`, `10 ^ 102 < n`. -/
theorem dris_narrow_band_record_127_and_10_pow_102 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    137 ^ 8 ≤ P.u ∧ 137 ^ 16 ≤ P.index ∧ 137 ^ 16 < P.p ∧ 10 ^ 102 < n ∧
    ∃ q ∈ P.m.primeFactors, 127 ≤ q ∧ P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧ P.p = σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hs1 : P.s = 1 := (dris_narrow_band_characterization n hodd hperf P hα1 hm_lt).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, hq_mem, _, he8, _, _, hu_eq, hd_eq, hp_eq, h2v2, _, _, _, _, hbranch3⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hq127 : 127 ≤ q := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hu137 : 137 ^ 8 ≤ P.u := by
    rw [hu_eq]; rcases (show q % 4 = 1 ∨ q % 4 = 3 by have := Nat.odd_iff.mp (hq_pr.odd_of_ne_two (by omega)); omega) with h1 | h3
    · have hq137 : 137 ≤ q := by have h129 : q ≠ 129 := fun h ↦ (by norm_num : ¬ Nat.Prime 129) (h ▸ hq_pr); have h133 : q ≠ 133 := fun h ↦ (by norm_num : ¬ Nat.Prime 133) (h ▸ hq_pr); omega
      exact le_trans (Nat.pow_le_pow_left hq137 8) (Nat.pow_le_pow_right hq_pr.pos he8)
    · exact le_trans (by norm_num : 137 ^ 8 ≤ 127 ^ 11) (le_trans (Nat.pow_le_pow_left hq127 11) (Nat.pow_le_pow_right hq_pr.pos (hbranch3 h3).2.1))
  have hd137 : 137 ^ 16 ≤ P.index := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul, show 137 ^ 16 = (137 ^ 8) ^ 2 by rw [← pow_mul]]; exact Nat.pow_le_pow_left hu137 2
  have hp137 : 137 ^ 16 < P.p := lt_of_le_of_lt hd137 <| by rw [hd_eq, hp_eq, sigma_one_prime_pow hq_pr, sum_range_succ]; have hpos : 0 < ∑ i ∈ range (2 * P.m.factorization q), q ^ i := sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
  have hn102 : 10 ^ 102 < n := by
    have h2n_eq : 2 * n = P.p * P.index * (P.p + 1) := by conv_lhs => rw [P.hn_eq]
                                                          change 2 * (P.p ^ P.α * (P.s * P.u * P.v) ^ 2) = P.p * (P.s * P.u ^ 2) * (P.p + 1); rw [hα1, pow_one, hs1, one_mul, one_mul, ← h2v2]; ring
    have h2n_gt : 137 ^ 48 < 2 * n := by
      rw [h2n_eq]; have h1 : 137 ^ 16 * 137 ^ 16 < P.p * P.index := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hp137 (by positivity)) (Nat.mul_le_mul_left P.p hd137)
      rw [show 137 ^ 48 = (137 ^ 16 * 137 ^ 16) * 137 ^ 16 by ring]; exact Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)
    have hchain : 2 * 10 ^ 102 < 137 ^ 48 := by
      calc 2 * 10 ^ 102 = (2 * 10 ^ 12) * (10 ^ 15) ^ 6 := by rw [← pow_mul, mul_assoc, ← pow_add]
        _ < (124 * 10 ^ 15) ^ 6 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ ≤ 137 ^ 48 := by rw [show 137 ^ 48 = (137 ^ 8) ^ 6 by rw [← pow_mul]]; exact Nat.pow_le_pow_left (by norm_num) 6
    omega
  exact ⟨hu137, hd137, hp137, hn102, q, hq_mem, hq127, hu_eq, hd_eq, hp_eq⟩

/-- **[Block 5 — T2]** Full Dris `P.p < P.m` when `P.α = 1` and `q < 127` or `q - 1` is 5-smooth. -/
theorem alpha_one_euler_prime_lt_m_of_small_or_five_smooth_gen (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) (hgen : q < 127 ∨ ∀ ℓ, ℓ.Prime → Odd ℓ → ℓ ∣ q - 1 → ℓ = 3 ∨ ℓ = 5) : P.p < P.m := by
  by_contra hle; have hne : P.p ≠ P.m := by have := euler_power_ne_square_root n P; rwa [hα1, pow_one] at this
  have hm_lt : P.m < P.p := by omega
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, _, _, hu'_eq, _, hp'_eq, _, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hqq' : q = q' := (huniq q hq_mem hp_dvd).trans (huniq q' hq'_mem (hp'_eq ▸ dvd_rfl)).symm; subst hqq'
  rcases hgen with hlt | h5
  · exact absurd (narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu'_eq) (by omega)
  · exact narrow_band_no_five_smooth_pred n hodd hperf P hα1 hm_lt q hq_mem hu'_eq h5

/-- **[Block 5 — T3]** Sharp `α = 1` world record: `63 * P.p ^ 2 < 127 * P.m ^ 2`. -/
theorem alpha_one_sixty_three_mul_p_sq_lt_127_mul_m_sq (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) : 63 * P.p ^ 2 < 127 * P.m ^ 2 := by
  by_cases hpm : P.p < P.m
  · have := Nat.pow_lt_pow_left hpm (by decide : 2 ≠ 0); omega
  · have hne : P.p ≠ P.m := by have := euler_power_ne_square_root n P; rwa [hα1, pow_one] at this
    have hm_lt : P.m < P.p := by omega
    obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, _, _, _, hu_eq, hd_eq, hp_eq, h2v2, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
    have hq127 : 127 ≤ q := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq
    have h1 : (q - 1) * P.p < q * P.u ^ 2 := by
      have hgeom := sigma_one_prime_pow_geom_eq (Nat.prime_of_mem_primeFactors hq_mem) (2 * P.m.factorization q)
      rw [← hp_eq, pow_succ', ← hd_eq, show P.index = P.u ^ 2 by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]] at hgeom; omega
    have hprod : (q - 1) * P.p ^ 2 < 2 * q * P.m ^ 2 := by
      rw [show P.m = P.u * P.v by dsimp only [OddPerfectParams.m]; rw [hs1, one_mul], show (q - 1) * P.p ^ 2 = ((q - 1) * P.p) * P.p by ring, show 2 * q * (P.u * P.v) ^ 2 = (q * P.u ^ 2) * (2 * P.v ^ 2) by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)
    exact Nat.lt_of_mul_lt_mul_left <| by
      calc (q - 1) * (63 * P.p ^ 2) = 63 * ((q - 1) * P.p ^ 2) := by ring
        _ < (63 * (2 * q)) * P.m ^ 2 := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ ≤ (q - 1) * (127 * P.m ^ 2) := by rw [show (q - 1) * (127 * P.m ^ 2) = (127 * (q - 1)) * P.m ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)

/-- **[Block 5 — T4 (GLOBAL WORLD RECORD)]** Every odd perfect number `n` (arbitrary `α`) satisfies
`63 * P₁(n) ^ 3 < 127 * n` and `63 * r ^ 3 < 127 * n` for all `r ∈ n.primeFactors`. -/
theorem odd_perfect_sixty_three_mul_largest_prime_cube_lt_127_mul_n (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    63 * (nthLargestPrimeFactor n 1) ^ 3 < 127 * n ∧ ∀ r ∈ n.primeFactors, 63 * r ^ 3 < 127 * n := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hall : ∀ r ∈ n.primeFactors, 63 * r ^ 3 < 127 * n := fun r hr ↦ by
    by_cases hrp : r = P.p
    · subst hrp; rcases (show P.α = 1 ∨ 5 ≤ P.α by have := P.hα4; omega) with hα1 | hα5
      · have hsq := alpha_one_sixty_three_mul_p_sq_lt_127_mul_m_sq n hodd hperf P hα1
        calc 63 * P.p ^ 3 = P.p * (63 * P.p ^ 2) := by ring
          _ < P.p * (127 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hsq P.hp_prime.pos
          _ = 127 * n := by rw [show P.p * (127 * P.m ^ 2) = 127 * (P.p ^ P.α * P.m ^ 2) by rw [hα1, pow_one]; ring, ← P.hn_eq]
      · have hp5 : P.p ^ 5 ≤ n := Nat.le_of_dvd hperf.2 <| by conv_rhs => rw [P.hn_eq]
                                                              exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
        have : P.p ^ 3 < P.p ^ 5 := by rw [show P.p ^ 5 = P.p ^ 3 * P.p ^ 2 by ring]; exact lt_mul_of_one_lt_right (pow_pos P.hp_prime.pos 3) (lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_left P.hp_prime.two_le 2))
        omega
    · have hr4 : r ^ 4 < n := non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr hrp
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have : r ^ 3 < r ^ 4 := by rw [show r ^ 4 = r ^ 3 * r by ring]; exact lt_mul_of_one_lt_right (pow_pos hr_pr.pos 3) hr_pr.one_lt
      omega
  have hp_dvd : P.p ∣ n := by conv_rhs => rw [P.hn_eq]
                              exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega : P.α ≠ 0)) _
  exact ⟨hall _ (nthLargestPrimeFactor_one_mem_primeFactors ⟨P.p, Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd, hperf.2.ne'⟩⟩), hall⟩

/-- **[Block 5 — T5 (Anti-spoof filter)]** Descartes's odd spoof `22021 * 3003 ^ 2` violates `63 * p ^ 2 < 127 * m ^ 2`. -/
theorem descartesSpoof_violates_63_127 :
    127 * 3003 ^ 2 < 63 * 22021 ^ 2 ∧ IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 :=
  ⟨by norm_num, descartesSpoof_isSpoofPerfect, fun hp ↦ by rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by decide⟩ with h | h <;> omega⟩

end Strategy.Proofs
