module

public import Strategy.Proofs.AlphaOneNarrowBandAndLargestPrimeRecord
public import Strategy.Proofs.KthPrimeFourOverEightKAddThree
import Strategy.Proofs.CanonicalForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Gap `P₁³ < n ∨ 2n < P₁³`, `μ_ℓ` Hensel Lift, Pure-`ℚ` Sub-2 Totient, Zero-Table `4 ≤ ω_odd(q - 1)`, and Stratified Radical Family

Pure-`ℕ`/`ℤ`/`ℚ` (**0 `ℝ`**, **0 `sorry`**, **0 `axiom`**, **0 `native_decide`**, **0 global `instance`**):
Block 1: exact spectral gap `P₁³ < n ∨ 2n < P₁³` & triple equivalence; Block 2: `μ_ℓ` Hensel lift, bucket gap `2 * q ^ c₁ + r₁ ≤ r₂`, & tail bounds;
Block 3: pure-`ℚ` sub-2 totient `∏_{r ∣ v} r/(r - 1) < 2`; Block 4: modular cascade (`3,5,7,17`), zero-table `4 ≤ ω_odd(q - 1)`, `2311/4621 ≤ q`,
`1155 * P₁³ < 2311 * n`, `10^175 < n`; Block 5: Euler-rank stratified radical records & Descartes anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Block 1 — Exact Spectral Gap (`P₁(n)³ / n`) -/

private theorem params_dvd_nb4 {n : ℕ} (P : OddPerfectParams n) : P.p ∣ n ∧ (5 ≤ P.α → P.p ^ 5 ∣ n) ∧ ∀ r ∈ P.v.primeFactors, r ∣ n :=
  ⟨by conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _,
   fun h5 ↦ by conv_rhs => rw [P.hn_eq]
               exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p h5) _,
   fun r hr ↦ by conv_rhs => rw [P.hn_eq]
                 exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _) (by decide)) _⟩

private theorem prime_le_largest_nb4 {n r : ℕ} (hω : 1 ≤ omega n) (hr : r ∈ n.primeFactors) : r ≤ nthLargestPrimeFactor n 1 := by
  set L := n.primeFactors.sort (· ≥ ·); have hlen : L.length = omega n := Finset.length_sort (· ≥ ·); have h0 : 0 < L.length := by omega
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by unfold nthLargestPrimeFactor; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hr); rw [hP1]
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (Finset.pairwise_sort n.primeFactors (· ≥ ·))) 0 i h0 hi hip

private theorem spectral_gap_dichotomy_nb4 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (nthLargestPrimeFactor n 1) ^ 3 < n ∨ (nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧ P.m < P.p) := by
  set P₁ := nthLargestPrimeFactor n 1
  have hP₁_mem := nthLargestPrimeFactor_one_mem_primeFactors ⟨P.p, Nat.mem_primeFactors.mpr ⟨P.hp_prime, (params_dvd_nb4 P).1, hperf.2.ne'⟩⟩
  by_cases hP₁p : P₁ = P.p
  · rcases (show P.α = 1 ∨ 5 ≤ P.α by have := P.hα4; omega) with hα1 | hα5
    · by_cases hpm : P.p < P.m
      · left; rw [hP₁p]; calc P.p ^ 3 = P.p * P.p ^ 2 := by ring
          _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpm (by decide)) P.hp_prime.pos
          _ = n := by conv_rhs => rw [P.hn_eq]; rw [hα1, pow_one]
      · have hne : P.p ≠ P.m := (by have := euler_power_ne_square_root n P; rwa [hα1, pow_one] at this); exact Or.inr ⟨hP₁p, hα1, by omega⟩
    · left; rw [hP₁p]; exact lt_of_lt_of_le (Nat.pow_lt_pow_right P.hp_prime.one_lt (by decide : 3 < 5)) (Nat.le_of_dvd hperf.2 ((params_dvd_nb4 P).2.1 hα5))
  · left; exact lt_trans (Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hP₁_mem).one_lt (by decide : 3 < 4)) (non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁p)

/-- **[Block 1 — T1]** Exact spectral gap: `P₁(n) ^ 3 < n ∨ 2 * n < P₁(n) ^ 3`. -/
theorem odd_perfect_largest_prime_cube_spectral_gap (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1) ^ 3 < n ∨ 2 * n < (nthLargestPrimeFactor n 1) ^ 3 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  rcases spectral_gap_dichotomy_nb4 hodd hperf P with hlt | ⟨hP₁p, hα1, hm_lt⟩
  · exact Or.inl hlt
  · right; rw [hP₁p]; obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, _, he2, _, hu_eq, _, hp_eq, h2v2, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
    set e := P.m.factorization q; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
    have hq2e_add2 : q ^ (2 * e) + 2 ≤ P.p := by
      rw [hp_eq, sigma_one_prime_pow hq_pr, sum_range_succ]
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (2 * e) := fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ q ^ i) hsub fun _ _ _ ↦ Nat.zero_le _; rw [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle; omega
    have hq2e_lt : q ^ (2 * e) * (P.p + 1) < P.p ^ 2 := by have : (q ^ (2 * e) + 2) * P.p ≤ P.p ^ 2 := (by rw [sq]; exact Nat.mul_le_mul_right P.p hq2e_add2); nlinarith
    have h2n : 2 * n = P.p * (q ^ (2 * e) * (P.p + 1)) := by conv_lhs => rw [P.hn_eq]
                                                             rw [hα1, pow_one, hs1, one_mul, hu_eq, mul_pow, ← pow_mul, mul_comm e 2, show 2 * (P.p * (q ^ (2 * e) * P.v ^ 2)) = P.p * (q ^ (2 * e) * (2 * P.v ^ 2)) by ring, h2v2]
    rw [h2n, show P.p ^ 3 = P.p * P.p ^ 2 by ring]; exact Nat.mul_lt_mul_of_pos_left hq2e_lt P.hp_prime.pos

/-- **[Block 1 — T2]** Triple equivalence `(∀ OPN, P₁³ < 2n) ↔ (∀ OPN, P₁³ < n) ↔ (∀ OPN, α = 1 → p < m)`. -/
theorem largest_prime_cube_lt_two_mul_iff_no_narrow_band :
    ((∀ n, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < 2 * n) ↔ (∀ n, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < n)) ∧
    ((∀ n, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < n) ↔ (∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.p < P.m)) := by
  refine ⟨⟨fun h n ho hp ↦ (odd_perfect_largest_prime_cube_spectral_gap n ho hp).resolve_right (by have := h n ho hp; omega), fun h n ho hp ↦ by have := h n ho hp; omega⟩, ⟨fun h n ho hp P hα1 ↦ ?_, fun h n ho hp ↦ ?_⟩⟩
  · by_contra hle; have hne : P.p ≠ P.m := (by have := euler_power_ne_square_root n P; rwa [hα1, pow_one] at this)
    have hp_le := prime_le_largest_nb4 (by have := kuhnel_omega_ge_six n ho hp; omega) (Nat.mem_primeFactors.mpr ⟨P.hp_prime, (params_dvd_nb4 P).1, hp.2.ne'⟩)
    have hlt_n : n < P.p ^ 3 := calc n = P.p * P.m ^ 2 := by conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one]
      _ < P.p * P.p ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) P.hp_prime.pos
      _ = P.p ^ 3 := by ring
    have := h n ho hp; have := Nat.pow_le_pow_left hp_le 3; omega
  · obtain ⟨P⟩ := canonical_decomposition n ho hp; exact (spectral_gap_dichotomy_nb4 ho hp P).elim id fun ⟨_, hα1, hm_lt⟩ ↦ absurd (h n ho hp P hα1) (by omega)

/-! ### Block 2 — `μ_ℓ` Hensel Lift on `ℤ`, Bucket Gap, and Geometric Tail -/

/-- **[Block 2 — T1]** One-step Hensel lifting for `μ_ℓ` roots on `ℤ`. -/
theorem mu_ell_hensel_lift {q ℓ c : ℕ} {a b : ℤ} (hq : q.Prime) (hℓ1 : 1 ≤ ℓ) (hndvd_ℓ : ¬ (q ∣ ℓ)) (hndvd_b : ¬ ((q : ℤ) ∣ b))
    (hab_q : (q : ℤ) ∣ a - b) (hpow : (q : ℤ) ^ c ∣ a ^ ℓ - b ^ ℓ) : (q : ℤ) ^ c ∣ a - b := by
  have : Fact q.Prime := ⟨hq⟩; set S : ℤ := ∑ i ∈ range ℓ, a ^ i * b ^ (ℓ - 1 - i)
  have hq_ndvd_S : ¬ ((q : ℤ) ∣ S) := fun hdiv ↦ by
    have hSz := (ZMod.intCast_zmod_eq_zero_iff_dvd S q).mpr hdiv
    have habz : (a : ZMod q) = (b : ZMod q) := sub_eq_zero.mp <| by simpa only [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) q).mpr hab_q
    have hSval : (S : ZMod q) = (ℓ : ZMod q) * (b : ZMod q) ^ (ℓ - 1) := by dsimp only [S]; push_cast; rw [sum_congr rfl fun i hi ↦ by rw [habz, ← pow_add, show i + (ℓ - 1 - i) = ℓ - 1 by rw [mem_range] at hi; omega], sum_const, card_range, nsmul_eq_mul]
    exact (mul_eq_zero.mp (hSval ▸ hSz)).elim (fun hℓ0 ↦ hndvd_ℓ ((ZMod.natCast_eq_zero_iff ℓ q).mp hℓ0)) fun hb0 ↦ hndvd_b ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp (eq_zero_of_pow_eq_zero hb0))
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hdiv : ∀ k (x : ℤ), (q : ℤ) ^ k ∣ S * x → (q : ℤ) ^ k ∣ x := fun k ↦ by
    induction k with
    | zero => intro x _; simp only [pow_zero, one_dvd]
    | succ k ih => intro x hk; rcases (hq_int.dvd_or_dvd (dvd_trans (dvd_pow_self (q : ℤ) (Nat.succ_ne_zero k)) hk)).resolve_left hq_ndvd_S with ⟨t, rfl⟩; rw [pow_succ', show S * ((q : ℤ) * t) = (q : ℤ) * (S * t) by ring] at hk; rw [pow_succ']; exact mul_dvd_mul_left (q : ℤ) (ih t ((mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero)).mp hk))
  exact hdiv c (a - b) (geom_sum₂_mul a b ℓ ▸ hpow)

/-- **[Block 2 — T2]** Miracle of the `μ_ℓ` bucket gap: `c₁ < c₂`, `q ^ c₁ < r₂`, `c₁ * (ℓ - 1) + 1 ≤ c₂`, and `2 * q ^ c₁ + r₁ ≤ r₂`. -/
theorem sigma_even_pow_bucket_gap {q ℓ r₁ r₂ c₁ c₂ : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hℓ_dvd : ℓ ∣ q - 1)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁) (hr₂ : r₂.Prime) (hr₂_odd : Odd r₂) (h12 : r₁ < r₂)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hσ₁ : σ 1 (r₁ ^ (ℓ - 1)) = q ^ c₁) (hσ₂ : σ 1 (r₂ ^ (ℓ - 1)) = q ^ c₂) :
    c₁ < c₂ ∧ q ^ c₁ < r₂ ∧ c₁ * (ℓ - 1) + 1 ≤ c₂ ∧ 2 * q ^ c₁ + r₁ ≤ r₂ := by
  have hℓ3 : 3 ≤ ℓ := (by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega); have hq3 : 3 ≤ q := (by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega)
  have hc12 : c₁ < c₂ := (Nat.pow_lt_pow_iff_right hq.one_lt).mp <| by rw [← hσ₁, ← hσ₂, sigma_one_prime_pow hr₁, sigma_one_prime_pow hr₂]; exact sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left h12.le i) ⟨1, mem_range.mpr (by omega), by simpa only [pow_one] using h12⟩
  have hfe : ℓ - 1 = 2 * ((ℓ - 1) / 2) := (by have := Nat.odd_iff.mp hℓ_odd; omega); have : Fact q.Prime := ⟨hq⟩
  have hroot : ∀ r c, r.Prime → 1 ≤ c → σ 1 (r ^ (ℓ - 1)) = q ^ c → r ^ (ℓ - 1) < q ^ c ∧ (r : ℤ) ^ ℓ - 1 = ((r - 1 : ℕ) : ℤ) * (q : ℤ) ^ c ∧ (r : ZMod q) ^ ℓ = 1 ∧ (r : ZMod q) ≠ 1 := fun r c hr hc hσ ↦ by
    have hlt : r ^ (ℓ - 1) < q ^ c := by rw [← hσ, sigma_one_prime_pow hr, sum_range_succ]; have : 0 < ∑ i ∈ range (ℓ - 1), r ^ i := sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
    have hgz : (r : ℤ) ^ ℓ - 1 = ((r - 1 : ℕ) : ℤ) * (q : ℤ) ^ c := by have h := sigma_one_prime_pow_geom_eq hr (ℓ - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ), hσ] at h; have hz : ((1 + (r - 1) * q ^ c : ℕ) : ℤ) = ((r ^ ℓ : ℕ) : ℤ) := (by exact_mod_cast h); push_cast at hz; linarith
    have hpow : (r : ZMod q) ^ ℓ = 1 := by have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((r : ℤ) ^ ℓ - 1) q).mpr (dvd_trans (dvd_pow_self (q : ℤ) (show c ≠ 0 by omega)) ⟨((r - 1 : ℕ) : ℤ), by rw [hgz, mul_comm]⟩); push_cast at hz; exact sub_eq_zero.mp hz
    exact ⟨hlt, hgz, hpow, fun h1 ↦ sigma_even_pow_eq_prime_pow_not_mod_one hq hq_odd hr (by omega) hc (hfe ▸ hσ) <| by have hm := (ZMod.natCast_eq_natCast_iff' r 1 q).mp (by simpa only [Nat.cast_one] using h1); rwa [Nat.mod_eq_of_lt hq.one_lt] at hm⟩
  obtain ⟨hr₁_lt, hr₁_geom, hx₁_pow, hx₁_ne1⟩ := hroot r₁ c₁ hr₁ hc₁ hσ₁; obtain ⟨hr₂_lt, hr₂_geom, hx₂_pow, hx₂_ne1⟩ := hroot r₂ c₂ hr₂ hc₂ hσ₂
  have hx₁_ne0 : (r₁ : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hx₁_pow; exact zero_ne_one hx₁_pow
  set R : Finset (ZMod q) := (range ℓ).image (fun j ↦ (r₁ : ZMod q) ^ j)
  have hinj : Set.InjOn (fun j ↦ (r₁ : ZMod q) ^ j) (range ℓ : Set ℕ) := fun a ha b hb heq ↦ by
    simp only [mem_coe, mem_range] at ha hb
    have hord : ∀ u v, u < v → v < ℓ → (r₁ : ZMod q) ^ u = (r₁ : ZMod q) ^ v → False := fun u v huv hv heq' ↦ by
      have hdiff : (r₁ : ZMod q) ^ (v - u) = 1 := mul_left_cancel₀ (pow_ne_zero u hx₁_ne0) <| by rw [← pow_add, Nat.add_sub_cancel' huv.le, mul_one]; exact heq'.symm
      have hgcd := (pow_gcd_eq_one (M := ZMod q)).mpr ⟨hdiff, hx₁_pow⟩; rw [(hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm.gcd_eq_one, pow_one] at hgcd; exact hx₁_ne1 hgcd
    exact lt_trichotomy a b |>.elim (fun h ↦ absurd heq (hord a b h hb)) fun h ↦ h.elim id fun h ↦ absurd heq.symm (hord b a h ha)
  have hx₂_mem : (r₂ : ZMod q) ∈ R := by
    by_contra hnot; set Ppoly : (ZMod q)[X] := X ^ ℓ - 1
    have hP_ne0 : Ppoly ≠ 0 := fun h0 ↦ one_ne_zero <| by simpa only [Ppoly, coeff_sub, coeff_X_pow, ite_true, coeff_one, show ℓ ≠ 0 by omega, ite_false, sub_zero, coeff_zero] using congrArg (fun p : (ZMod q)[X] ↦ p.coeff ℓ) h0
    have hsub : insert (r₂ : ZMod q) R ⊆ Ppoly.roots.toFinset := fun y hy ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot.def]; simp only [Ppoly, eval_sub, eval_pow, eval_X, eval_one]
      rcases mem_insert.mp hy with rfl | hyR
      · rw [hx₂_pow, sub_self]
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hyR; rw [← pow_mul, mul_comm, pow_mul, hx₁_pow, one_pow, sub_self]
    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_range] at hle
    have := le_trans hle (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' Ppoly) (le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le ℓ) (by simp only [natDegree_one]; omega))))); omega
  obtain ⟨j, hj_lt, hj_eq⟩ := mem_image.mp hx₂_mem; rw [mem_range] at hj_lt; have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0, pow_zero] at hj_eq; exact hx₂_ne1 hj_eq.symm
  have hlift : (q : ℤ) ^ c₁ ∣ (r₂ : ℤ) - ((r₁ ^ j : ℕ) : ℤ) := mu_ell_hensel_lift (ℓ := ℓ) hq (by omega)
    (fun hd ↦ by have := Nat.le_of_dvd (by omega) hℓ_dvd; have := Nat.le_of_dvd (by omega) hd; omega)
    (fun hd ↦ hx₁_ne0 (eq_zero_of_pow_eq_zero (by have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd; push_cast at hz; exact hz)))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hj_eq, sub_self])) (by
      have h1 : (q : ℤ) ^ c₁ ∣ (r₂ : ℤ) ^ ℓ - 1 := by rw [hr₂_geom]; exact dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hc12.le) _
      have h2 : (q : ℤ) ^ c₁ ∣ ((r₁ : ℤ) ^ ℓ) ^ j - 1 := dvd_trans (⟨((r₁ - 1 : ℕ) : ℤ), by rw [hr₁_geom, mul_comm]⟩ : (q : ℤ) ^ c₁ ∣ (r₁ : ℤ) ^ ℓ - 1) (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((r₁ : ℤ) ^ ℓ) 1 j)
      rw [show (r₂ : ℤ) ^ ℓ - (((r₁ ^ j : ℕ) : ℤ)) ^ ℓ = ((r₂ : ℤ) ^ ℓ - 1) - (((r₁ : ℤ) ^ ℓ) ^ j - 1) by push_cast; rw [← pow_mul, ← pow_mul, mul_comm j ℓ]; ring]; exact dvd_sub h1 h2)
  have hr₁j_lt : r₁ ^ j < q ^ c₁ := lt_of_le_of_lt (Nat.pow_le_pow_right hr₁.pos (by omega : j ≤ ℓ - 1)) hr₁_lt
  have hqc₁_lt_r₂ : q ^ c₁ < r₂ := by
    by_contra hle; have hr₂_lt_q : r₂ < q ^ c₁ := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ by have hz : (r₂ : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff r₂ q).mpr (heq ▸ dvd_pow_self q (by omega)); rw [hz, zero_pow (by omega)] at hx₂_pow; exact zero_ne_one hx₂_pow
    rcases hlift with ⟨k, hk⟩; have hr₂z : (r₂ : ℤ) < (q : ℤ) ^ c₁ := (by exact_mod_cast hr₂_lt_q); have hr₁jz : ((r₁ ^ j : ℕ) : ℤ) < (q : ℤ) ^ c₁ := (by exact_mod_cast hr₁j_lt)
    have hk0 : k = 0 := by by_contra hkne; have hqp := pow_pos (show (0 : ℤ) < q by omega) c₁; rcases lt_or_gt_of_ne hkne with _ | _ <;> nlinarith
    rw [hk0, mul_zero] at hk; have heq_nat : r₂ = r₁ ^ j := by omega
    by_cases hj_eq1 : j = 1
    · rw [hj_eq1, pow_one] at heq_nat; omega
    · have hlt1 : r₁ < r₂ := (by rw [heq_nat]; simpa only [pow_one] using Nat.pow_lt_pow_right hr₁.one_lt (by omega : 1 < j)); exact (hr₂.eq_one_or_self_of_dvd r₁ (heq_nat ▸ dvd_pow_self r₁ (by omega))).elim hr₁.ne_one fun h ↦ by omega
  have h2qc₁_r₁ : 2 * q ^ c₁ + r₁ ≤ r₂ := by
    have hd_nat : q ^ c₁ ∣ r₂ - r₁ ^ j := Int.natCast_dvd_natCast.mp <| by simpa only [Nat.cast_sub (le_of_lt (lt_trans hr₁j_lt hqc₁_lt_r₂)), Nat.cast_pow] using hlift
    have hev : 2 ∣ r₂ - r₁ ^ j := Nat.dvd_of_mod_eq_zero <| by have := Nat.odd_iff.mp hr₂_odd; have := Nat.odd_iff.mp (hr₁_odd.pow (n := j)); omega
    have hle := Nat.le_of_dvd (by omega) ((hq_odd.coprime_two_left.pow_right c₁).mul_dvd_of_dvd_of_dvd hev hd_nat); have hr₁_le : r₁ ≤ r₁ ^ j := (by simpa only [pow_one] using Nat.pow_le_pow_right hr₁.pos hj1); omega
  exact ⟨hc12, hqc₁_lt_r₂, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right hq.one_lt).mp (by rw [pow_mul]; exact lt_trans (Nat.pow_lt_pow_left hqc₁_lt_r₂ (by omega)) hr₂_lt)), h2qc₁_r₁⟩

private theorem list_tail_inv_sum_le_nb4 {q : ℕ} (hq : 2 ≤ q) : ∀ (M : List ℕ) (k : ℕ),
    (∀ i (hi : i < M.length), 2 * q ^ (2 * (k + i) + 1) < M[i]'hi) → (M.map fun r : ℕ ↦ (1 : ℚ) / (r : ℚ)).sum ≤ (1 / (2 * (q : ℚ) ^ (2 * k + 1))) * ∑ i ∈ range M.length, (1 / (q : ℚ) ^ 2) ^ i
  | [], _, _ => by simp only [List.map_nil, List.sum_nil, List.length_nil, range_zero, sum_empty, mul_zero, le_refl]
  | a :: tl, k, h => by
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have ha_le : (1 : ℚ) / (a : ℚ) ≤ 1 / (2 * (q : ℚ) ^ (2 * k + 1)) := one_div_le_one_div_of_le (by positivity) (by have h0 := h 0 (by simp only [List.length_cons]; omega); simp only [add_zero, List.getElem_cons_zero] at h0; exact_mod_cast h0.le)
    have hih := list_tail_inv_sum_le_nb4 hq tl (k + 1) fun i hi ↦ by have hi' := h (i + 1) (by simp only [List.length_cons]; omega); simp only [List.getElem_cons_succ] at hi'; rwa [show k + (i + 1) = k + 1 + i by omega] at hi'
    simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [sum_range_succ', pow_zero, mul_add, mul_one]
    have hshift : (1 / (2 * (q : ℚ) ^ (2 * (k + 1) + 1))) * ∑ i ∈ range tl.length, (1 / (q : ℚ) ^ 2) ^ i = (1 / (2 * (q : ℚ) ^ (2 * k + 1))) * ∑ i ∈ range tl.length, (1 / (q : ℚ) ^ 2) ^ (i + 1) := by
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [pow_succ (1 / (q : ℚ) ^ 2), show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; field_simp [hq_pos.ne']
    linarith

private theorem bucket_tail_sum_k_lt_nb4 {S : Finset ℕ} {q ℓ r₀ k₀ : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hℓ_dvd : ℓ ∣ q - 1) (hr₀_mem : r₀ ∈ S) (hr₀_min : ∀ r ∈ S, r₀ ≤ r)
    (hS : ∀ r ∈ S, r.Prime ∧ Odd r ∧ ∃ c, 1 ≤ c ∧ σ 1 (r ^ (ℓ - 1)) = q ^ c) (hc₀ : ∃ c₀, 2 * k₀ + 1 ≤ c₀ ∧ σ 1 (r₀ ^ (ℓ - 1)) = q ^ c₀) :
    ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) < (q : ℚ) ^ 2 / (2 * (q : ℚ) ^ (2 * k₀ + 1) * ((q : ℚ) ^ 2 - 1)) := by
  have hq3 : 3 ≤ q := (by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega); have hℓ3 : 3 ≤ ℓ := (by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega)
  have hq_pos : (0 : ℚ) < q := (by exact_mod_cast hq.pos); have hq3q : (3 : ℚ) ≤ q := (by exact_mod_cast hq3); set L := S.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·))) i j hi hj hij) ((List.pairwise_iff_getElem.mp (Finset.sort_nodup S (· ≤ ·))) i j hi hj hij)
  have hL_mem : ∀ i (hi : i < L.length), L[i]'hi ∈ S := fun i hi ↦ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hL_pos : 0 < L.length := by rw [Finset.length_sort]; exact Finset.card_pos.mpr ⟨r₀, hr₀_mem⟩
  have hL0 : L[0]'hL_pos = r₀ := le_antisymm (by obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hr₀_mem); rw [← hjeq]; rcases Nat.eq_zero_or_pos j with rfl | hjp; exact le_rfl; exact (List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·))) 0 j hL_pos hj hjp) (hr₀_min _ (hL_mem 0 hL_pos))
  let cfun : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (ℓ - 1))).factorization q
  have hc_prop : ∀ r ∈ S, 1 ≤ cfun r ∧ σ 1 (r ^ (ℓ - 1)) = q ^ cfun r := fun r hr ↦ by obtain ⟨_, _, c, hc1, hσ⟩ := hS r hr; have heq : cfun r = c := (by dsimp only [cfun]; rw [hσ, hq.factorization_pow, Finsupp.single_eq_same]); exact ⟨heq ▸ hc1, heq ▸ hσ⟩
  have hc_lb : ∀ i (hi : i < L.length), 2 * (k₀ + i) + 1 ≤ cfun (L[i]'hi) := fun i ↦ by
    induction i with
    | zero => intro hi; rw [hL0]; obtain ⟨c₀, hc0, hσ0⟩ := hc₀; have : cfun r₀ = c₀ := (by dsimp only [cfun]; rw [hσ0, hq.factorization_pow, Finsupp.single_eq_same]); omega
    | succ k ih => intro hi; have hk : k < L.length := (by omega); have h1 := hS _ (hL_mem k hk); have h2 := hS _ (hL_mem (k + 1) hi); have hc1 := hc_prop _ (hL_mem k hk); have hc2 := hc_prop _ (hL_mem (k + 1) hi); have hgap := (sigma_even_pow_bucket_gap hq hq_odd hℓ hℓ_odd hℓ_dvd h1.1 h1.2.1 h2.1 h2.2.1 ((List.pairwise_iff_getElem.mp hL_lt) k (k + 1) hk hi (by omega)) hc1.1 hc2.1 hc1.2 hc2.2).2.2.1; have := ih hk; have := Nat.mul_le_mul_left (cfun (L[k]'hk)) (show 2 ≤ ℓ - 1 by omega); omega
  have hS_sum : ∑ r ∈ S, (1 : ℚ) / (r : ℚ) = (L.map fun r : ℕ ↦ (1 : ℚ) / (r : ℚ)).sum := by rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList S, Multiset.map_coe, Multiset.sum_coe]; exact (((Finset.sort_perm_toList S (· ≤ ·)).map (fun r : ℕ ↦ (1 : ℚ) / (r : ℚ))).sum_eq).symm
  rcases hL_eq : L with _ | ⟨hd, tl⟩
  · simp only [hL_eq, List.length_nil] at hL_pos; omega
  · have hhd : hd = r₀ := (by simpa only [hL_eq, List.getElem_cons_zero] using hL0); have hadd := Finset.add_sum_erase S (fun r : ℕ ↦ (1 : ℚ) / (r : ℚ)) hr₀_mem; rw [hS_sum, hL_eq, List.map_cons, List.sum_cons, hhd] at hadd
    have htl_lb : ∀ i (hi : i < tl.length), 2 * q ^ (2 * (k₀ + i) + 1) < tl[i]'hi := fun i hi ↦ by
      have hi0 : i < L.length := (by rw [hL_eq, List.length_cons]; omega); have hi1 : i + 1 < L.length := (by rw [hL_eq, List.length_cons]; omega)
      have h1 := hS _ (hL_mem i hi0); have h2 := hS _ (hL_mem (i + 1) hi1); have hc1 := hc_prop _ (hL_mem i hi0); have hc2 := hc_prop _ (hL_mem (i + 1) hi1)
      have h2q := (sigma_even_pow_bucket_gap hq hq_odd hℓ hℓ_odd hℓ_dvd h1.1 h1.2.1 h2.1 h2.2.1 ((List.pairwise_iff_getElem.mp hL_lt) i (i + 1) hi0 hi1 (by omega)) hc1.1 hc2.1 hc1.2 hc2.2).2.2.2
      have hpos1 : 0 < L[i]'hi0 := h1.1.pos; have hlt' : 2 * q ^ (2 * (k₀ + i) + 1) < L[i + 1]'hi1 := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq.pos (hc_lb i hi0))) (by omega); simpa only [hL_eq, List.getElem_cons_succ] using hlt'
    set x : ℚ := 1 / (q : ℚ) ^ 2; have h1x : 0 < 1 - x := (by dsimp only [x]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith)
    have hgeom : ∑ i ∈ range tl.length, x ^ i < 1 / (1 - x) := by have hge := geom_sum_mul_neg x tl.length; have : 0 < x ^ tl.length := pow_pos (by dsimp only [x]; positivity) _; rw [lt_div_iff₀ h1x]; linarith
    calc ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) = (tl.map fun r : ℕ ↦ (1 : ℚ) / (r : ℚ)).sum := by linarith
      _ ≤ (1 / (2 * (q : ℚ) ^ (2 * k₀ + 1))) * ∑ i ∈ range tl.length, x ^ i := list_tail_inv_sum_le_nb4 hq.two_le tl k₀ htl_lb
      _ < (1 / (2 * (q : ℚ) ^ (2 * k₀ + 1))) * (1 / (1 - x)) := mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = (q : ℚ) ^ 2 / (2 * (q : ℚ) ^ (2 * k₀ + 1) * ((q : ℚ) ^ 2 - 1)) := by dsimp only [x]; field_simp [hq_pos.ne', show (q : ℚ) ^ 2 - 1 ≠ 0 by nlinarith]

/-- **[Block 2 — T3]** Bucket tail reciprocal sum bounds: `< q / (2 * (q² - 1))`, `< q / (q² - 1)`, and `< 1 / (q * (q² - 1))` if `3 ≤ c₁`. -/
theorem narrow_band_bucket_tail_sum_lt {S : Finset ℕ} {q ℓ r₀ : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hℓ_dvd : ℓ ∣ q - 1) (hr₀_mem : r₀ ∈ S) (hr₀_min : ∀ r ∈ S, r₀ ≤ r) (hS : ∀ r ∈ S, r.Prime ∧ Odd r ∧ ∃ c, 1 ≤ c ∧ σ 1 (r ^ (ℓ - 1)) = q ^ c) :
    ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) < (q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)) ∧ ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) < (q : ℚ) / ((q : ℚ) ^ 2 - 1) ∧
    ((∃ c₁, 3 ≤ c₁ ∧ σ 1 (r₀ ^ (ℓ - 1)) = q ^ c₁) → ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) < 1 / ((q : ℚ) * ((q : ℚ) ^ 2 - 1))) := by
  have hq3 : (3 : ℚ) ≤ q := (by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; exact_mod_cast (show 3 ≤ q by omega)); have hq_ne : (q : ℚ) ≠ 0 := (by linarith); have hq2_ne : (q : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hhalf : ∑ r ∈ S.erase r₀, (1 : ℚ) / (r : ℚ) < (q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)) := by have h0 := bucket_tail_sum_k_lt_nb4 (k₀ := 0) hq hq_odd hℓ hℓ_odd hℓ_dvd hr₀_mem hr₀_min hS (hS r₀ hr₀_mem).2.2; rwa [show (q : ℚ) ^ 2 / (2 * (q : ℚ) ^ (2 * 0 + 1) * ((q : ℚ) ^ 2 - 1)) = (q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)) by rw [mul_zero, zero_add, pow_one]; field_simp [hq_ne, hq2_ne]] at h0
  refine ⟨hhalf, lt_trans hhalf (by have hpos : (0 : ℚ) < (q : ℚ) / ((q : ℚ) ^ 2 - 1) := div_pos (by linarith) (by nlinarith); have : (q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)) = (1 / 2) * ((q : ℚ) / ((q : ℚ) ^ 2 - 1)) := (by field_simp [hq2_ne]); linarith), fun hc3 ↦ ?_⟩
  have h1 := bucket_tail_sum_k_lt_nb4 (k₀ := 1) hq hq_odd hℓ hℓ_odd hℓ_dvd hr₀_mem hr₀_min hS hc3; have hpos1 : (0 : ℚ) < 1 / ((q : ℚ) * ((q : ℚ) ^ 2 - 1)) := div_pos zero_lt_one (by nlinarith)
  have heq1 : (q : ℚ) ^ 2 / (2 * (q : ℚ) ^ (2 * 1 + 1) * ((q : ℚ) ^ 2 - 1)) = (1 / 2) * (1 / ((q : ℚ) * ((q : ℚ) ^ 2 - 1))) := (by field_simp [hq_ne, hq2_ne]); linarith

/-! ### Block 3 — Pure-`ℚ` Sub-2 Totient Theorem (`∏_{r ∣ v} r / (r - 1) < 2`) -/

private theorem rat_bernoulli_sub_nb4 (y : ℚ) (hy1 : y ≤ 1) (n : ℕ) : 1 - (n : ℚ) * y ≤ (1 - y) ^ n := by
  induction n with | zero => simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, le_refl] | succ n ih => rw [pow_succ, Nat.cast_add, Nat.cast_one]; have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - y); have : 0 ≤ (n : ℚ) * y ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg y); linarith

/-- **[Block 3 — T1]** Pure-`ℚ` exponential comparison: `(1 + x / q) ^ (3 * q) ≤ (1 + x) ^ 4` for `x ∈ [0, 1/2]`. -/
theorem rat_one_add_pow_three_q_le_pow_four {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {q : ℕ} (hq : 1 ≤ q) : (1 + x / (q : ℚ)) ^ (3 * q) ≤ (1 + x) ^ 4 := by
  have hq_pos : (0 : ℚ) < q := (by exact_mod_cast hq); have hq1 : (1 : ℚ) ≤ q := (by exact_mod_cast hq); set u : ℚ := x / (q : ℚ); have hu0 : 0 ≤ u := div_nonneg hx0 hq_pos.le; have hu1 : u ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by nlinarith)
  have hstep1 : (1 + u) * (1 - u / 4) ^ 4 ≤ 1 := by have : 1 - (1 + u) * (1 - u / 4) ^ 4 = u ^ 2 * ((160 - 80 * u) + u ^ 2 * (15 - u)) / 256 := (by ring); have : 0 ≤ u ^ 2 * ((160 - 80 * u) + u ^ 2 * (15 - u)) / 256 := div_nonneg (mul_nonneg (sq_nonneg u) (add_nonneg (by linarith) (mul_nonneg (sq_nonneg u) (by linarith)))) (by norm_num); linarith
  have hpowq : (1 + u) ^ q * ((1 - u / 4) ^ q) ^ 4 ≤ 1 := by have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) 4)) hstep1 q; rwa [mul_pow, one_pow, ← pow_mul, mul_comm 4 q, pow_mul] at h1
  have hbern : (4 - x) / 4 ≤ (1 - u / 4) ^ q := by have h := rat_bernoulli_sub_nb4 (u / 4) (by linarith) q; rw [show (q : ℚ) * (u / 4) = x / 4 by dsimp only [u]; field_simp [hq_pos.ne']] at h; linarith
  have h4x_pos : (0 : ℚ) < (4 - x) / 4 := (by linarith); have h3q_bd : (1 + u) ^ (3 * q) * (((4 - x) / 4) ^ 3) ^ 4 ≤ 1 := by have h := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith) q) (pow_nonneg h4x_pos.le 4)) (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4x_pos.le hbern 4) (pow_nonneg (by linarith) q)) hpowq) 3; rw [show ((1 + u) ^ q * ((4 - x) / 4) ^ 4) ^ 3 = (1 + u) ^ (3 * q) * (((4 - x) / 4) ^ 3) ^ 4 by rw [mul_pow, ← pow_mul, mul_comm q 3, ← pow_mul, ← pow_mul], one_pow] at h; exact h
  have hcubic : 64 ≤ (1 + x) * (4 - x) ^ 3 := by have : (1 + x) * (4 - x) ^ 3 - 64 = x * ((1 - 2 * x) * (16 - 4 * x) + x ^ 2 * (3 - x)) := (by ring); have : 0 ≤ x * ((1 - 2 * x) * (16 - 4 * x) + x ^ 2 * (3 - x)) := mul_nonneg hx0 (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (sq_nonneg x) (by linarith))); linarith
  have hcub4 : 1 ≤ (1 + x) ^ 4 * (((4 - x) / 4) ^ 3) ^ 4 := by have h := pow_le_pow_left₀ zero_le_one (show 1 ≤ (1 + x) * ((4 - x) / 4) ^ 3 by rw [div_pow, show (4 : ℚ) ^ 3 = 64 by norm_num]; linarith) 4; rwa [one_pow, mul_pow] at h
  exact le_of_mul_le_mul_right (le_trans h3q_bd hcub4) (pow_pos (pow_pos h4x_pos 3) 4)

/-- **[Block 3 — T2]** Order-4 binomial truncation: `(1 + 1 / q) ^ (3 * q) > 16` for `34 ≤ q`. -/
theorem rat_one_add_inv_pow_three_q_gt_sixteen {q : ℕ} (hq : 34 ≤ q) : (16 : ℚ) < (1 + 1 / (q : ℚ)) ^ (3 * q) := by
  set n : ℕ := 3 * q; have hq_pos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hbinom : ∑ k ∈ range 5, (1 / (q : ℚ)) ^ k * (n.choose k : ℚ) ≤ (1 + 1 / (q : ℚ)) ^ n := by rw [add_comm, add_pow]; exact le_trans (le_of_eq (sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one])) (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr (by rw [mem_range] at hk; omega)) fun _ _ _ ↦ by positivity)
  have hc2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by have h := Nat.choose_succ_right_eq n 1; rw [Nat.choose_one_right] at h; have hz : ((n.choose 2 * 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := (by exact_mod_cast h); push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hz; linarith
  have hc3 : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by have hz : ((n.choose 3 * 3 : ℕ) : ℚ) = ((n.choose 2 * (n - 2) : ℕ) : ℚ) := (by exact_mod_cast Nat.choose_succ_right_eq n 2); push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at hz; rw [hc2] at hz; linarith
  have hc4 : (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by have hz : ((n.choose 4 * 4 : ℕ) : ℚ) = ((n.choose 3 * (n - 3) : ℕ) : ℚ) := (by exact_mod_cast Nat.choose_succ_right_eq n 3); push_cast [Nat.cast_sub (by omega : 3 ≤ n)] at hz; rw [hc3] at hz; linarith
  have hsum5 : ∑ k ∈ range 5, (1 / (q : ℚ)) ^ k * (n.choose k : ℚ) = 1 + (n : ℚ) / q + (n.choose 2 : ℚ) / (q : ℚ) ^ 2 + (n.choose 3 : ℚ) / (q : ℚ) ^ 3 + (n.choose 4 : ℚ) / (q : ℚ) ^ 4 := by simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, Nat.choose_one_right, one_div_pow]; ring
  rw [hsum5, hc2, hc3, hc4] at hbinom; have hq34 : (34 : ℚ) ≤ q := (by exact_mod_cast hq); set u : ℚ := (q : ℚ) - 34; have hu0 : 0 ≤ u := by linarith
  have hdiff : (1 + (n : ℚ) / q + (n : ℚ) * ((n : ℚ) - 1) / 2 / (q : ℚ) ^ 2 + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 / (q : ℚ) ^ 3 + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 / (q : ℚ) ^ 4) - 16 = (3 * u ^ 3 + 204 * u ^ 2 + 3509 * u + 1388) / (8 * (q : ℚ) ^ 3) := by rw [show (n : ℚ) = 3 * (q : ℚ) by dsimp only [n]; push_cast; ring]; field_simp [hq_pos.ne']; rw [show (q : ℚ) = 34 + u by linarith]; ring
  have hpos : (0 : ℚ) < (3 * u ^ 3 + 204 * u ^ 2 + 3509 * u + 1388) / (8 * (q : ℚ) ^ 3) := (by positivity); linarith

private theorem nb_gen_eq_nb4 {n q q' : ℕ} (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) (hq' : q' ∈ P.m.primeFactors) (hu : P.u = q ^ P.m.factorization q) (hu' : P.u = q' ^ P.m.factorization q') : q = q' := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq; have he1 : 1 ≤ P.m.factorization q := (hq_pr.dvd_iff_one_le_factorization (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  exact (Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors hq')).mp (hq_pr.dvd_of_dvd_pow (by rw [← hu', hu]; exact dvd_pow_self q (by omega)))

private theorem sigma_sq_div_eq_prod_nb4 {v : ℕ} (hv : 0 < v) : (σ 1 (v ^ 2) : ℚ) / ((v ^ 2 : ℕ) : ℚ) = ∏ r ∈ v.primeFactors, (σ 1 (r ^ (2 * v.factorization r)) : ℚ) / ((r ^ (2 * v.factorization r) : ℕ) : ℚ) := by
  have h1 : σ 1 (v ^ 2) = ∏ r ∈ v.primeFactors, σ 1 (r ^ (2 * v.factorization r)) := by rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hv.ne'), Nat.primeFactors_pow v (by decide)]; exact prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have h2 : v ^ 2 = ∏ r ∈ v.primeFactors, r ^ (2 * v.factorization r) := by have hs := Nat.prod_factorization_pow_eq_self hv.ne'; rw [Finsupp.prod, Nat.support_factorization] at hs; calc v ^ 2 = (∏ r ∈ v.primeFactors, r ^ v.factorization r) ^ 2 := by rw [hs]
    _ = ∏ r ∈ v.primeFactors, (r ^ v.factorization r) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ r ∈ v.primeFactors, r ^ (2 * v.factorization r) := prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
  rw [h1, h2, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- **[Block 3 — T3 (Pure-`ℚ` Sub-2 Totient Theorem)]** Sharp lower bound on `σ(v²)/v²` and `∏_{r ∣ v} r/(r - 1) < 2`. -/
theorem narrow_band_v_totient_prod_lt_two (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    (2 * (q : ℚ) * ((q : ℚ) - 1)) / ((q : ℚ) ^ 2 + 1) < (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ) ∧ ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) < 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, he'2, _, hu'_eq, _, hp'_eq, h2v2', _, hσv2', hcomp'⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' := nb_gen_eq_nb4 P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; set e := P.m.factorization q; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq127 := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have hq127q : (127 : ℚ) ≤ q := (by exact_mod_cast hq127)
  have hq_pos : (0 : ℚ) < q := (by linarith); have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := (by linarith); have hq2_pos : (0 : ℚ) < (q : ℚ) - 2 := (by linarith)
  have hv2_pos : (0 : ℚ) < (P.v : ℚ) ^ 2 := (by have : (0 : ℚ) < P.v := (by exact_mod_cast P.hv_pos); positivity); have hden_pos : (0 : ℚ) < (q : ℚ) ^ (2 * e + 1) + ((q : ℚ) - 2) := by positivity
  have hp1_q : ((q : ℚ) - 1) * ((P.p : ℚ) + 1) = (q : ℚ) ^ (2 * e + 1) + ((q : ℚ) - 2) := by
    have hp1_rel : (q - 1) * (P.p + 1) = q ^ (2 * e + 1) + (q - 2) := by have hg := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e); rw [← hp'_eq] at hg; have : (q - 1) * (P.p + 1) = (q - 1) * P.p + (q - 1) := (by ring); omega
    have hz : (((q - 1) * (P.p + 1) : ℕ) : ℚ) = ((q ^ (2 * e + 1) + (q - 2) : ℕ) : ℚ) := (by exact_mod_cast hp1_rel); push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hz; exact hz
  have h2v2_q : (2 : ℚ) * (P.v : ℚ) ^ 2 = (P.p : ℚ) + 1 := (by have hz : ((2 * P.v ^ 2 : ℕ) : ℚ) = ((P.p + 1 : ℕ) : ℚ) := (by exact_mod_cast h2v2'); push_cast at hz; exact hz)
  have hI_eq : (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ) = 2 * (q : ℚ) ^ (2 * e) * ((q : ℚ) - 1) / ((q : ℚ) ^ (2 * e + 1) + ((q : ℚ) - 2)) := by
    rw [hσv2']; push_cast; rw [div_eq_div_iff hv2_pos.ne' hden_pos.ne']; calc (q : ℚ) ^ (2 * e) * ((q : ℚ) ^ (2 * e + 1) + ((q : ℚ) - 2)) = (q : ℚ) ^ (2 * e) * (((q : ℚ) - 1) * ((P.p : ℚ) + 1)) := by rw [← hp1_q]
      _ = (q : ℚ) ^ (2 * e) * (((q : ℚ) - 1) * (2 * (P.v : ℚ) ^ 2)) := by rw [← h2v2_q]
      _ = 2 * (q : ℚ) ^ (2 * e) * ((q : ℚ) - 1) * (P.v : ℚ) ^ 2 := by ring
  have hlb : (2 * (q : ℚ) * ((q : ℚ) - 1)) / ((q : ℚ) ^ 2 + 1) < (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ) := by
    rw [hI_eq, div_lt_div_iff₀ (by positivity) hden_pos]; have hq2_lt : (q : ℚ) ^ 2 < (q : ℚ) ^ (2 * e) := (by exact_mod_cast Nat.pow_lt_pow_right hq_pr.one_lt (by omega : 2 < 2 * e))
    have : 2 * (q : ℚ) ^ (2 * e) * ((q : ℚ) - 1) * ((q : ℚ) ^ 2 + 1) - 2 * (q : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * e + 1) + ((q : ℚ) - 2)) = 2 * ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * e) - (q : ℚ) ^ 2 + 2 * (q : ℚ)) := (by rw [pow_succ]; ring); nlinarith
  have hub : (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ) < 2 * ((q : ℚ) - 1) / (q : ℚ) := by rw [hI_eq, div_lt_div_iff₀ hden_pos hq_pos, pow_succ]; nlinarith
  set T : ℚ := ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1); have hT_pos : 0 < T := prod_pos fun r hr ↦ by have : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); exact div_pos (by linarith) (by linarith)
  have hT_eq : T = ((σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ)) * ∏ r ∈ P.v.primeFactors, (1 + 1 / (((r : ℚ) - 1) * (q : ℚ) ^ ((σ 1 (r ^ (2 * P.v.factorization r))).factorization q))) := by
    rw [sigma_sq_div_eq_prod_nb4 P.hv_pos, ← Finset.prod_mul_distrib]; refine prod_congr rfl fun r hr ↦ ?_
    have hr_pr := Nat.prime_of_mem_primeFactors hr; obtain ⟨c, _, _, hc_eq⟩ := hcomp' r hr; have hcf : (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = c := (by rw [hc_eq, hq_pr.factorization_pow, Finsupp.single_eq_same])
    have hgeom_q : 1 + ((r : ℚ) - 1) * (q : ℚ) ^ c = (r : ℚ) * (r : ℚ) ^ (2 * P.v.factorization r) := by have hz : ((1 + (r - 1) * q ^ c : ℕ) : ℚ) = ((r ^ (2 * P.v.factorization r + 1) : ℕ) : ℚ) := (by exact_mod_cast (hc_eq ▸ one_add_pred_mul_sigma_one_prime_pow hr_pr (2 * P.v.factorization r))); push_cast [Nat.cast_sub hr_pr.one_le] at hz; rwa [pow_succ'] at hz
    have hr_ge2 : (2 : ℚ) ≤ r := (by exact_mod_cast hr_pr.two_le); rw [hcf, hc_eq]; push_cast; field_simp [show (r : ℚ) - 1 ≠ 0 by linarith, show (r : ℚ) ≠ 0 by linarith, hq_pos.ne']; linarith
  have hT_pow : T ^ (3 * q) < (2 * ((q : ℚ) - 1) / (q : ℚ)) ^ (3 * q) * T ^ 4 := by
    have hfac_pos : ∀ r ∈ P.v.primeFactors, (0 : ℚ) < 1 + 1 / (((r : ℚ) - 1) * (q : ℚ) ^ ((σ 1 (r ^ (2 * P.v.factorization r))).factorization q)) := fun r hr ↦ by have hr2 : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); have : (0 : ℚ) < (r : ℚ) - 1 := (by linarith); positivity
    have hprod_le : (∏ r ∈ P.v.primeFactors, (1 + 1 / (((r : ℚ) - 1) * (q : ℚ) ^ ((σ 1 (r ^ (2 * P.v.factorization r))).factorization q)))) ^ (3 * q) ≤ T ^ 4 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]; refine Finset.prod_le_prod₀ (fun r hr ↦ pow_nonneg (hfac_pos r hr).le _) fun r hr ↦ ?_
      have hr_pr := Nat.prime_of_mem_primeFactors hr; have hr3q : (3 : ℚ) ≤ r := (by exact_mod_cast (show 3 ≤ r by have := hr_pr.two_le; have := Nat.odd_iff.mp (Odd.of_dvd_nat hodd ((params_dvd_nb4 P).2.2 r hr)); omega)); have hr1_ge2 : (2 : ℚ) ≤ (r : ℚ) - 1 := by linarith
      obtain ⟨c, hc1, _, hc_eq⟩ := hcomp' r hr; rw [show (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = c by rw [hc_eq, hq_pr.factorization_pow, Finsupp.single_eq_same]]
      have hq_le_qc : (q : ℚ) ≤ (q : ℚ) ^ c := (by exact_mod_cast (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos hc1)); have hbase_le : 1 + 1 / (((r : ℚ) - 1) * (q : ℚ) ^ c) ≤ 1 + (1 / ((r : ℚ) - 1)) / (q : ℚ) := (by rw [div_div]; gcongr); have h1x : (1 : ℚ) + 1 / ((r : ℚ) - 1) = (r : ℚ) / ((r : ℚ) - 1) := (by field_simp [show (r : ℚ) - 1 ≠ 0 by linarith]; ring)
      exact le_trans (pow_le_pow_left₀ (by positivity) hbase_le (3 * q)) (h1x ▸ rat_one_add_pow_three_q_le_pow_four (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) hq_pr.one_le)
    have hI_pow := pow_lt_pow_left₀ hub (by positivity : 0 ≤ (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ)) (Nat.mul_ne_zero (by decide : 3 ≠ 0) hq_pr.ne_zero)
    conv_lhs => rw [hT_eq, mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hI_pow (pow_pos (prod_pos hfac_pos) _)) (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hT_sub : T ^ (3 * q - 4) < 2 ^ (3 * q - 4) := by
    have hq_inv : (16 : ℚ) < ((q : ℚ) / ((q : ℚ) - 1)) ^ (3 * q) := lt_trans (rat_one_add_inv_pow_three_q_gt_sixteen (by omega)) (pow_lt_pow_left₀ (by rw [one_add_div hq_pos.ne', div_lt_div_iff₀ hq_pos hq1_pos]; nlinarith) (by positivity) (Nat.mul_ne_zero (by decide : 3 ≠ 0) hq_pr.ne_zero))
    have hdiv : (2 * ((q : ℚ) - 1) / (q : ℚ)) ^ (3 * q) < 2 ^ (3 * q - 4) := by have heq : (2 * ((q : ℚ) - 1) / (q : ℚ)) ^ (3 * q) * ((q : ℚ) / ((q : ℚ) - 1)) ^ (3 * q) = 2 ^ (3 * q - 4) * 16 := (by rw [← mul_pow, show 2 * ((q : ℚ) - 1) / (q : ℚ) * ((q : ℚ) / ((q : ℚ) - 1)) = 2 by field_simp [hq_pos.ne', hq1_pos.ne'], show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]); exact lt_of_mul_lt_mul_right (heq.symm ▸ mul_lt_mul_of_pos_left hq_inv (by positivity)) (by positivity)
    exact lt_trans (lt_of_mul_lt_mul_right (by rwa [← pow_add, Nat.sub_add_cancel (by omega)]) (by positivity)) hdiv
  exact ⟨hlb, by by_contra hge; exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) (3 * q - 4)) hT_sub⟩

/-! ### Block 4 — Modular Cascade (`3, 5, 7, 17`) & Zero-Table Palier 1 (`4 ≤ ω_odd(q - 1)`, `1155/2311`, `10^175`) -/

/-- Number of distinct odd prime factors of `m`. -/
@[expose] def omegaOdd (m : ℕ) : ℕ := (m.primeFactors.erase 2).card

/-- Divisor sum of a prime power modulo `m` when `q ≡ 1 (mod m)`. -/
theorem sigma_one_prime_pow_mod_of_mod_one {q m : ℕ} (hq : q.Prime) (hm : 1 < m) (hqm : q % m = 1) (k : ℕ) : σ 1 (q ^ k) % m = (k + 1) % m := by
  have hpow : ∀ i, q ^ i % m = 1 := fun i ↦ by induction i with | zero => exact Nat.mod_eq_of_lt hm | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hqm, mul_one]; exact Nat.mod_eq_of_lt hm
  rw [sigma_one_prime_pow hq]; have hsum : ∀ t, (∑ i ∈ range t, q ^ i) % m = t % m := fun t ↦ by induction t with | zero => simp only [range_zero, sum_empty] | succ t ih => rw [sum_range_succ, Nat.add_mod, ih, hpow t]; conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hm]
  exact hsum (k + 1)

private theorem fermat_odd_pow_mod_one_nb4 {p q c t : ℕ} (hp : p.Prime) (hp2 : p - 1 = 2 ^ t) (hc : Odd c) (hq_ndvd : ¬ (p ∣ q)) (hpow : q ^ c % p = 1) : q % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩; have hxc : (q : ZMod p) ^ c = 1 := by simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (q ^ c) 1 p).mpr (by rw [hpow, Nat.mod_eq_of_lt hp.one_lt])
  have hgcd := (pow_gcd_eq_one (M := ZMod p)).mpr ⟨hxc, ZMod.pow_card_sub_one_eq_one (fun h0 ↦ hq_ndvd ((ZMod.natCast_eq_zero_iff q p).mp h0))⟩
  have hcop : Nat.Coprime c (p - 1) := (by rw [hp2]; exact hc.coprime_two_left.symm.pow_right t); rw [hcop.gcd_eq_one, pow_one] at hgcd
  have hm := (ZMod.natCast_eq_natCast_iff' q 1 p).mp (by simpa only [Nat.cast_one] using hgcd); rwa [Nat.mod_eq_of_lt hp.one_lt] at hm

/-- **[Block 4 — T1]** Small-prime modular cascade in the Dris narrow band (`3, 5, 7, 17`). -/
theorem narrow_band_small_prime_mod_cascade (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    (3 ∈ P.v.primeFactors → q % 12 = 1 ∧ 8 ∣ P.m.factorization q) ∧ (5 ∈ P.v.primeFactors → q % 5 = 1 ∧ 5 ∣ P.m.factorization q + 1) ∧
    (7 ∈ P.v.primeFactors → q % 7 = 1 ∧ 7 ∣ P.m.factorization q + 1) ∧ (17 ∈ P.v.primeFactors → q % 17 = 1 ∧ 17 ∣ P.m.factorization q + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, hq'7, he'2, _, hu'_eq, _, hp_eq, h2v2, _, _, hcomp⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' := nb_gen_eq_nb4 P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; set e := P.m.factorization q; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem; have hq127 := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have he_dvd : ∀ r, r.Prime → Odd r → r ∈ P.v.primeFactors → q % r = 1 → r ∣ e + 1 := fun r hr hro hrv hqr ↦ by
    have hr_p1 : (P.p + 1) % r = 0 := Nat.mod_eq_zero_of_dvd (h2v2 ▸ dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hrv) (by decide)) 2)
    have hpr : P.p % r = (2 * e + 1) % r := hp_eq ▸ sigma_one_prime_pow_mod_of_mod_one hq_pr hr.one_lt hqr (2 * e)
    exact hro.coprime_two_left.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by rw [show 2 * (e + 1) = (2 * e + 1) + 1 by ring, Nat.add_mod, ← hpr, ← Nat.add_mod]; exact hr_p1))
  have hσ_mod1 : ∀ r, r.Prime → r ∈ P.v.primeFactors → ∃ c, Odd c ∧ q ^ c % r = 1 := fun r hr hrv ↦ by
    obtain ⟨c, _, hco, hc_eq⟩ := hcomp r hrv; refine ⟨c, hco, ?_⟩
    rw [← hc_eq, sigma_one_prime_pow hr, sum_range_succ', pow_zero]; rcases Finset.dvd_sum fun i _ ↦ dvd_pow_self r (Nat.succ_ne_zero i) with ⟨w, hw⟩; rw [hw, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.one_lt]
  have hfermat : ∀ p t, p.Prime → Odd p → p < 127 → p - 1 = 2 ^ t → p ∈ P.v.primeFactors → q % p = 1 ∧ p ∣ e + 1 := fun p t hp hpo hplt hp2 hpv ↦ by
    obtain ⟨c, hco, hpow⟩ := hσ_mod1 p hp hpv; have hqp := fermat_odd_pow_mod_one_nb4 hp hp2 hco (fun hd ↦ (hq_pr.eq_one_or_self_of_dvd p hd).elim hp.ne_one fun h ↦ by omega) hpow; exact ⟨hqp, he_dvd p hp hpo hpv hqp⟩
  have h3 : 3 ∈ P.v.primeFactors → q % 12 = 1 ∧ 8 ∣ e := fun h3v ↦ by have hobs := dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp_eq h2v2 hq'7 he'2 hcomp; have h3n := hobs.2.1.mpr h3v; exact ⟨(hobs.2.2 h3n).1, (hobs.2.2 h3n).2.2.1⟩
  have h7 : 7 ∈ P.v.primeFactors → q % 7 = 1 ∧ 7 ∣ e + 1 := fun h7v ↦ by
    obtain ⟨c, hco, hpow⟩ := hσ_mod1 7 (by decide) h7v
    have hx3 : (q : ZMod 7) ^ 3 = 1 := by
      have : Fact (Nat.Prime 7) := ⟨by decide⟩; have hnd : ¬ (7 ∣ q) := fun hd ↦ by rcases hq_pr.eq_one_or_self_of_dvd 7 hd with h | h <;> omega
      have hgcd := (pow_gcd_eq_one (M := ZMod 7)).mpr ⟨by simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (q ^ c) 1 7).mpr hpow, ZMod.pow_card_sub_one_eq_one (fun h0 ↦ hnd ((ZMod.natCast_eq_zero_iff q 7).mp h0))⟩
      rcases (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ (Nat.not_even_iff_odd.mpr hco) (even_iff_two_dvd.mpr (dvd_trans h2 (Nat.gcd_dvd_left c 6)))).symm.dvd_of_dvd_mul_left (show c.gcd 6 ∣ 2 * 3 from Nat.gcd_dvd_right c 6) with ⟨k, hk⟩; rw [hk, pow_mul, hgcd, one_pow]
    have hq3_mod : (q % 7) ^ 3 % 7 = 1 := by rw [← Nat.pow_mod]; exact (ZMod.natCast_eq_natCast_iff' (q ^ 3) 1 7).mp (by simpa only [Nat.cast_pow, Nat.cast_one] using hx3)
    have hq_cases : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4 := by rcases (show q % 7 = 0 ∨ q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 by omega) with h | h | h | h | h | h | h <;> rw [h] at hq3_mod <;> first | exact absurd hq3_mod (by decide) | omega
    have hp7 : (P.p : ZMod 7) = -1 := eq_neg_of_add_eq_zero_left <| by simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (P.p + 1) 7).mpr (h2v2 ▸ dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h7v) (by decide)) 2)
    have hrel : (2 : ZMod 7) - (q : ZMod 7) = (q : ZMod 7) ^ ((2 * e + 1) % 3) := by
      have hg : ((1 + (q - 1) * P.p : ℕ) : ZMod 7) = ((q ^ (2 * e + 1) : ℕ) : ZMod 7) := by rw [hp_eq, one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e)]
      push_cast [Nat.cast_sub hq_pr.one_le] at hg; rw [hp7] at hg; have hmod3 : (q : ZMod 7) ^ (2 * e + 1) = (q : ZMod 7) ^ ((2 * e + 1) % 3) := (by conv_lhs => rw [← Nat.div_add_mod (2 * e + 1) 3, pow_add, pow_mul, hx3, one_pow, one_mul]); rw [← hmod3, ← hg]; ring
    have hq7 : q % 7 = 1 := by
      rcases hq_cases with h | h | h
      · exact h
      · exfalso; rw [show (q : ZMod 7) = 2 by rw [← ZMod.natCast_mod q 7, h]; rfl] at hrel; rcases (show (2 * e + 1) % 3 = 0 ∨ (2 * e + 1) % 3 = 1 ∨ (2 * e + 1) % 3 = 2 by omega) with hm | hm | hm <;> rw [hm] at hrel <;> exact absurd hrel (by decide)
      · exfalso; rw [show (q : ZMod 7) = 4 by rw [← ZMod.natCast_mod q 7, h]; rfl] at hrel; rcases (show (2 * e + 1) % 3 = 0 ∨ (2 * e + 1) % 3 = 1 ∨ (2 * e + 1) % 3 = 2 by omega) with hm | hm | hm <;> rw [hm] at hrel <;> exact absurd hrel (by decide)
    exact ⟨hq7, he_dvd 7 (by decide) (by decide) h7v hq7⟩
  exact ⟨h3, hfermat 5 2 (by decide) (by decide) (by decide) (by decide), h7, hfermat 17 4 (by norm_num) (by decide) (by decide) (by decide)⟩

/-- Pure-`Finset` totient exchange: `H.card ≤ B.card`, `B ⊆ [2, M]`, `H \ B ⊆ [M, ∞)` implies `∏_{H} r/(r-1) ≤ ∏_{B} b/(b-1)`. -/
theorem finset_totient_prod_le_of_card {H B : Finset ℕ} {M : ℕ} (hM : 2 ≤ M) (hcard : H.card ≤ B.card) (hB : ∀ b ∈ B, 2 ≤ b ∧ b ≤ M) (hH : ∀ r ∈ H \ B, M ≤ r) :
    ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ ∏ b ∈ B, (b : ℚ) / ((b : ℚ) - 1) := by
  let f : ℕ → ℚ := fun x ↦ (x : ℚ) / ((x : ℚ) - 1)
  have hf_anti : ∀ {x y : ℕ}, 2 ≤ x → x ≤ y → f y ≤ f x := fun {x y} hx hxy ↦ by dsimp only [f]; have hx' : (2 : ℚ) ≤ x := (by exact_mod_cast hx); have hxy' : (x : ℚ) ≤ y := (by exact_mod_cast hxy); rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hf_nn : ∀ {x : ℕ}, 2 ≤ x → 0 ≤ f x := fun {x} hx ↦ by dsimp only [f]; have : (2 : ℚ) ≤ x := (by exact_mod_cast hx); exact div_nonneg (by linarith) (by linarith)
  have hfM1 : 1 ≤ f M := by dsimp only [f]; have : (2 : ℚ) ≤ M := (by exact_mod_cast hM); rw [one_le_div (by linarith)]; linarith
  have hdH : Disjoint (H \ B) (H ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  have hdB : Disjoint (B \ H) (H ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have huB : B \ H ∪ H ∩ B = B := by rw [inter_comm]; exact sdiff_union_inter B H
  have hcd : (H \ B).card ≤ (B \ H).card := by have c1 := card_union_of_disjoint hdH; rw [sdiff_union_inter] at c1; have c2 := card_union_of_disjoint hdB; rw [huB] at c2; omega
  have hdiff : ∏ r ∈ H \ B, f r ≤ ∏ b ∈ B \ H, f b := calc ∏ r ∈ H \ B, f r ≤ ∏ _ ∈ H \ B, f M := Finset.prod_le_prod₀ (fun r hr ↦ hf_nn (le_trans hM (hH r hr))) fun r hr ↦ hf_anti hM (hH r hr)
    _ = (f M) ^ (H \ B).card := Finset.prod_const (f M)
    _ ≤ (f M) ^ (B \ H).card := pow_le_pow_right₀ hfM1 hcd
    _ = ∏ _ ∈ B \ H, f M := (Finset.prod_const (f M)).symm
    _ ≤ ∏ b ∈ B \ H, f b := Finset.prod_le_prod₀ (fun _ _ ↦ hf_nn hM) fun b hb ↦ hf_anti (hB b (mem_sdiff.mp hb).1).1 (hB b (mem_sdiff.mp hb).1).2
  change ∏ r ∈ H, f r ≤ ∏ b ∈ B, f b; conv_lhs => rw [← sdiff_union_inter H B, Finset.prod_union hdH]
  conv_rhs => rw [← huB, Finset.prod_union hdB]
  exact mul_le_mul_of_nonneg_right hdiff (prod_nonneg fun x hx ↦ hf_nn (hB x (mem_inter.mp hx).2).1)

/-- Pure-`Finset` prime-product lower bound: `B.card ≤ S.card`, `B ⊆ [0, M]`, `S \ B ⊆ [M, ∞)` implies `∏_{B} b ≤ ∏_{S} r`. -/
theorem finset_prod_ge_of_card {S B : Finset ℕ} {M : ℕ} (hM : 1 ≤ M) (hcard : B.card ≤ S.card) (hB : ∀ b ∈ B, b ≤ M) (hS : ∀ r ∈ S \ B, M ≤ r) : ∏ b ∈ B, b ≤ ∏ r ∈ S, r := by
  have hdB : Disjoint (B \ S) (S ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have hdS : Disjoint (S \ B) (S ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  have huB : B \ S ∪ S ∩ B = B := by rw [inter_comm]; exact sdiff_union_inter B S
  have hcd : (B \ S).card ≤ (S \ B).card := by have c1 := card_union_of_disjoint hdB; rw [huB] at c1; have c2 := card_union_of_disjoint hdS; rw [sdiff_union_inter] at c2; omega
  have hdiff : ∏ b ∈ B \ S, b ≤ ∏ r ∈ S \ B, r := calc ∏ b ∈ B \ S, b ≤ ∏ _ ∈ B \ S, M := Finset.prod_le_prod fun b hb ↦ hB b (mem_sdiff.mp hb).1
    _ = M ^ (B \ S).card := Finset.prod_const M
    _ ≤ M ^ (S \ B).card := Nat.pow_le_pow_right hM hcd
    _ = ∏ _ ∈ S \ B, M := (Finset.prod_const M).symm
    _ ≤ ∏ r ∈ S \ B, r := Finset.prod_le_prod fun r hr ↦ hS r hr
  conv_lhs => rw [← huB, Finset.prod_union hdB]
  conv_rhs => rw [← sdiff_union_inter S B, Finset.prod_union hdS]
  exact Nat.mul_le_mul_right _ hdiff

/-- Divisibility of `m` by `2` (or `4`) times the product of all its odd prime factors. -/
theorem two_mul_odd_primeFactors_prod_dvd {m : ℕ} (h2 : 2 ∣ m) : 2 * (∏ p ∈ m.primeFactors.erase 2, p) ∣ m ∧ (4 ∣ m → 4 * (∏ p ∈ m.primeFactors.erase 2, p) ∣ m) := by
  set S := m.primeFactors.erase 2
  have hP : ∏ p ∈ S, p ∣ m := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (erase_subset 2 m.primeFactors)) (Nat.prod_primeFactors_dvd m)
  have hcop2 : Nat.Coprime 2 (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr fun p hp ↦ ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1).coprime_two_left
  exact ⟨hcop2.mul_dvd_of_dvd_of_dvd h2 hP, fun h4 ↦ (hcop2.pow_left 2).mul_dvd_of_dvd_of_dvd h4 hP⟩

private theorem nb_split_rat_contra {q q₀ k : ℕ} {U I PH PT WT ST : ℚ}
    (hq₀3 : 3 ≤ q₀) (hq₀q : q₀ ≤ q) (hI_lb : (2 * (q : ℚ) * ((q : ℚ) - 1)) / ((q : ℚ) ^ 2 + 1) < I) (hI_le : I ≤ PH * PT)
    (hPH_nn : 0 ≤ PH) (hPH_le : PH ≤ U) (hPT_nn : 0 ≤ PT) (hWT_mul : WT * PT = 1) (hW : 1 - ST ≤ WT)
    (hST_le : ST ≤ (k : ℚ) * ((q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)))) (hk_lt : (k : ℚ) * q₀ < 2 * ((q₀ : ℚ) ^ 2 - 1))
    (hbd : U * (((q₀ : ℚ) ^ 2 + 1) * (2 * ((q₀ : ℚ) ^ 2 - 1))) ≤ 2 * (q₀ : ℚ) * ((q₀ : ℚ) - 1) * (2 * ((q₀ : ℚ) ^ 2 - 1) - (k : ℚ) * q₀)) : False := by
  have hq₀3q : (3 : ℚ) ≤ q₀ := (by exact_mod_cast hq₀3); have hq₀qq : (q₀ : ℚ) ≤ q := by exact_mod_cast hq₀q
  have hlb_mono : (2 * (q₀ : ℚ) * ((q₀ : ℚ) - 1)) / ((q₀ : ℚ) ^ 2 + 1) ≤ (2 * (q : ℚ) * ((q : ℚ) - 1)) / ((q : ℚ) ^ 2 + 1) := by rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; have heq : 2 * (q : ℚ) * ((q : ℚ) - 1) * ((q₀ : ℚ) ^ 2 + 1) - 2 * (q₀ : ℚ) * ((q₀ : ℚ) - 1) * ((q : ℚ) ^ 2 + 1) = 2 * ((q : ℚ) - q₀) * ((q : ℚ) * q₀ + (q : ℚ) + q₀ - 1) := (by ring); have hnn : 0 ≤ 2 * ((q : ℚ) - q₀) * ((q : ℚ) * q₀ + (q : ℚ) + q₀ - 1) := mul_nonneg (by linarith) (by nlinarith); linarith
  have htail_mono : (q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1)) ≤ (q₀ : ℚ) / (2 * ((q₀ : ℚ) ^ 2 - 1)) := by rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; have heq : (q₀ : ℚ) * (2 * ((q : ℚ) ^ 2 - 1)) - (q : ℚ) * (2 * ((q₀ : ℚ) ^ 2 - 1)) = 2 * ((q : ℚ) - q₀) * ((q : ℚ) * q₀ + 1) := (by ring); have hnn : 0 ≤ 2 * ((q : ℚ) - q₀) * ((q : ℚ) * q₀ + 1) := mul_nonneg (by linarith) (by nlinarith); linarith
  set Bq : ℚ := (k : ℚ) * ((q₀ : ℚ) / (2 * ((q₀ : ℚ) ^ 2 - 1))); have h1B_pos : 0 < 1 - Bq := (by dsimp only [Bq]; rw [sub_pos, mul_div_assoc', div_lt_one (by nlinarith)]; linarith)
  have hST_Bq : ST ≤ Bq := le_trans hST_le (mul_le_mul_of_nonneg_left htail_mono (Nat.cast_nonneg k)); have hPT_le : PT ≤ 1 / (1 - Bq) := by rw [le_div_iff₀ h1B_pos]; exact le_trans (mul_le_mul_of_nonneg_left (show 1 - Bq ≤ WT by linarith) hPT_nn) (by rw [mul_comm, hWT_mul])
  have hstrict : (2 * (q₀ : ℚ) * ((q₀ : ℚ) - 1)) / ((q₀ : ℚ) ^ 2 + 1) < U / (1 - Bq) := lt_of_le_of_lt hlb_mono (lt_of_lt_of_le (lt_of_lt_of_le hI_lb hI_le) (by rw [div_eq_mul_one_div]; exact mul_le_mul hPH_le hPT_le hPT_nn (le_trans hPH_nn hPH_le)))
  rw [div_lt_div_iff₀ (by nlinarith) h1B_pos] at hstrict; have h1B_eq : 1 - Bq = (2 * ((q₀ : ℚ) ^ 2 - 1) - (k : ℚ) * q₀) / (2 * ((q₀ : ℚ) ^ 2 - 1)) := (by dsimp only [Bq]; field_simp [show (q₀ : ℚ) ^ 2 - 1 ≠ 0 by nlinarith]); rw [h1B_eq, mul_div_assoc', div_lt_iff₀ (by nlinarith : (0 : ℚ) < 2 * ((q₀ : ℚ) ^ 2 - 1))] at hstrict; linarith

/-- Reusable bucket-head split engine in the Dris narrow band (for `ω_odd(q - 1)` tiers). -/
theorem narrow_band_head_split {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    ∃ H : Finset ℕ, H ⊆ P.v.primeFactors ∧ H.card ≤ omegaOdd (q - 1) ∧
      (∀ r ∈ P.v.primeFactors, r ≤ 2 * q → r ∈ H) ∧ (∀ r ∈ H, r.Prime ∧ Odd r ∧ 3 ≤ r) ∧ ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) < 2 ∧
      (∀ (q₀ k : ℕ) (U : ℚ), 3 ≤ q₀ → q₀ ≤ q → omegaOdd (q - 1) ≤ k → ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ U → (k : ℚ) * q₀ < 2 * ((q₀ : ℚ) ^ 2 - 1) →
        U * (((q₀ : ℚ) ^ 2 + 1) * (2 * ((q₀ : ℚ) ^ 2 - 1))) ≤ 2 * (q₀ : ℚ) * ((q₀ : ℚ) - 1) * (2 * ((q₀ : ℚ) ^ 2 - 1) - (k : ℚ) * q₀) → False) := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, _, _, hu'_eq, _, _, _, _, _, hcomp⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' := nb_gen_eq_nb4 P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq127 := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  have hrv_info : ∀ r ∈ P.v.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ (2 * P.v.factorization r + 1).Prime ∧ (2 * P.v.factorization r + 1) ∣ q - 1 ∧ ∃ c, 1 ≤ c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c := fun r hr ↦ by
    have hr_pr := Nat.prime_of_mem_primeFactors hr; have hr_od := Odd.of_dvd_nat hodd ((params_dvd_nb4 P).2.2 r hr)
    have hf1 : 1 ≤ P.v.factorization r := (hr_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨c, hc1, _, hc_eq⟩ := hcomp r hr; obtain ⟨hℓp, hℓd, _, _⟩ := sigma_even_pow_eq_prime_pow_prime_index hq_pr hq_odd hr_pr hr_od hf1 hc1 hc_eq
    exact ⟨hr_pr, hr_od, by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega, hℓp, hℓd, c, hc1, hc_eq⟩
  have hrat_v : ∀ r ∈ P.v.primeFactors, (2 : ℚ) ≤ r ∧ (0 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) ∧ (1 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := fun r hr ↦ by have h2 : (2 : ℚ) ≤ r := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le); exact ⟨h2, div_nonneg (by linarith) (by linarith), by rw [one_le_div (by linarith)]; linarith⟩
  set Lset := (q - 1).primeFactors.erase 2; let B : ℕ → Finset ℕ := fun ℓ ↦ P.v.primeFactors.filter fun r ↦ 2 * P.v.factorization r + 1 = ℓ
  set Lne := Lset.filter fun ℓ ↦ (B ℓ).Nonempty; have hLne_ne : ∀ x : Lne, (B x.1).Nonempty := fun x ↦ (mem_filter.mp x.2).2
  set H : Finset ℕ := Lne.attach.image fun x ↦ (B x.1).min' (hLne_ne x)
  have hH_sub : H ⊆ P.v.primeFactors := fun r hr ↦ by obtain ⟨x, _, rfl⟩ := mem_image.mp hr; exact (mem_filter.mp (min'_mem _ _)).1
  have hH_card : H.card ≤ omegaOdd (q - 1) := le_trans card_image_le (by rw [card_attach]; exact card_filter_le Lset _)
  have hH_small : ∀ r ∈ P.v.primeFactors, r ≤ 2 * q → r ∈ H := fun r hr hr2q ↦ by
    set ℓ := 2 * P.v.factorization r + 1; obtain ⟨hrp, hro, _, hℓp, hℓd, c, hc1, hσ⟩ := hrv_info r hr
    have hℓ_Lne : ℓ ∈ Lne := mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, by omega⟩⟩, ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩⟩
    set r₀ := (B ℓ).min' (hLne_ne ⟨ℓ, hℓ_Lne⟩)
    rcases eq_or_lt_of_le (min'_le (B ℓ) r (mem_filter.mpr ⟨hr, rfl⟩)) with heq | hlt
    · exact mem_image.mpr ⟨⟨ℓ, hℓ_Lne⟩, mem_attach _ _, heq⟩
    · exfalso; obtain ⟨hr₀v, hℓ₀⟩ := mem_filter.mp (min'_mem (B ℓ) (hLne_ne ⟨ℓ, hℓ_Lne⟩)); have hℓ₀' : 2 * P.v.factorization r₀ + 1 = ℓ := hℓ₀; obtain ⟨hr₀p, hr₀o, _, _, _, c₀, hc₀1, hσ₀⟩ := hrv_info r₀ hr₀v
      have h2q := (sigma_even_pow_bucket_gap hq_pr hq_odd hℓp ⟨P.v.factorization r, rfl⟩ hℓd hr₀p hr₀o hrp hro hlt hc₀1 hc1 (by rwa [show ℓ - 1 = 2 * P.v.factorization r₀ by omega]) (by rwa [show ℓ - 1 = 2 * P.v.factorization r by omega])).2.2.2
      have : q ≤ q ^ c₀ := (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos hc₀1); have := hr₀p.pos; omega
  obtain ⟨hlb_I, hT_lt2⟩ := narrow_band_v_totient_prod_lt_two n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hH_lt2 : ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) < 2 := lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le₀ hH_sub (fun r hr ↦ (hrat_v r (hH_sub hr)).2.1) fun r hr _ ↦ (hrat_v r hr).2.2) hT_lt2
  refine ⟨H, hH_sub, hH_card, hH_small, fun r hr ↦ let ⟨a, b, c, _⟩ := hrv_info r (hH_sub hr); ⟨a, b, c⟩, hH_lt2, ?_⟩
  intro q₀ k U hq₀3 hq₀q hk hHU hk_lt hbd; set T := P.v.primeFactors \ H
  have hT_sub : T ⊆ Lne.attach.biUnion fun x ↦ (B x.1).erase ((B x.1).min' (hLne_ne x)) := fun r hr ↦ by
    obtain ⟨hrv, hrnH⟩ := mem_sdiff.mp hr; set ℓ := 2 * P.v.factorization r + 1; obtain ⟨_, _, _, hℓp, hℓd, _⟩ := hrv_info r hrv
    have hℓ_Lne : ℓ ∈ Lne := mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, by omega⟩⟩, ⟨r, mem_filter.mpr ⟨hrv, rfl⟩⟩⟩
    exact mem_biUnion.mpr ⟨⟨ℓ, hℓ_Lne⟩, mem_attach _ _, mem_erase.mpr ⟨fun heq ↦ hrnH (mem_image.mpr ⟨⟨ℓ, hℓ_Lne⟩, mem_attach _ _, heq.symm⟩), mem_filter.mpr ⟨hrv, rfl⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (Lne.attach : Set Lne) fun x ↦ (B x.1).erase ((B x.1).min' (hLne_ne x)) := fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun r hrx hry ↦ hxy (Subtype.ext ((mem_filter.mp (mem_erase.mp hrx).2).2.symm.trans (mem_filter.mp (mem_erase.mp hry).2).2))
  have htail_sum : ∑ r ∈ T, (1 : ℚ) / (r : ℚ) ≤ (k : ℚ) * ((q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1))) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (1 : ℚ) / (r : ℚ)) hT_sub fun _ _ _ ↦ (by positivity)
    rw [Finset.sum_biUnion hdisj] at h1
    have h3 : ∑ x ∈ Lne.attach, ∑ r ∈ (B x.1).erase ((B x.1).min' (hLne_ne x)), (1 : ℚ) / (r : ℚ) ≤ (Lne.card : ℚ) * ((q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1))) := by
      rw [show (Lne.card : ℚ) * ((q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1))) = ∑ _ ∈ Lne.attach, ((q : ℚ) / (2 * ((q : ℚ) ^ 2 - 1))) by rw [sum_const, card_attach, nsmul_eq_mul]]
      refine sum_le_sum fun ⟨ℓ, hℓ⟩ _ ↦ le_of_lt ?_; have hℓL := (mem_filter.mp hℓ).1; have hℓp := Nat.prime_of_mem_primeFactors (mem_erase.mp hℓL).2; have hℓd := Nat.dvd_of_mem_primeFactors (mem_erase.mp hℓL).2; have hℓo := hℓp.odd_of_ne_two (mem_erase.mp hℓL).1
      exact (narrow_band_bucket_tail_sum_lt hq_pr hq_odd hℓp hℓo hℓd (min'_mem _ _) (fun r hr ↦ min'_le _ r hr) fun r hr ↦ by obtain ⟨hrv, hℓr⟩ := mem_filter.mp hr; have hℓr' : 2 * P.v.factorization r + 1 = ℓ := hℓr; obtain ⟨hrp, hro, _, _, _, c, hc1, hσ⟩ := hrv_info r hrv; exact ⟨hrp, hro, c, hc1, by have hsub1 : ℓ - 1 = 2 * P.v.factorization r := (by omega); rwa [hsub1]⟩).1
    have hq_ge3 : (3 : ℚ) ≤ q := (by exact_mod_cast (show 3 ≤ q by omega)); have hcard_le : (Lne.card : ℚ) ≤ k := (by exact_mod_cast le_trans (card_filter_le Lset _) hk); exact le_trans (le_trans h1 h3) (mul_le_mul_of_nonneg_right hcard_le (div_nonneg (by linarith) (by nlinarith)))
  have hI_le_prod : (σ 1 (P.v ^ 2) : ℚ) / ((P.v ^ 2 : ℕ) : ℚ) ≤ (∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1)) * ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) := by
    rw [mul_comm, Finset.prod_sdiff hH_sub, sigma_sq_div_eq_prod_nb4 P.hv_pos]; refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ le_of_lt ?_
    have hr_pr := Nat.prime_of_mem_primeFactors hr; have hr2 := (hrat_v r hr).1; have hg : (r - 1) * σ 1 (r ^ (2 * P.v.factorization r)) < r * r ^ (2 * P.v.factorization r) := (by have := one_add_pred_mul_sigma_one_prime_pow hr_pr (2 * P.v.factorization r); rw [pow_succ'] at this; omega)
    have hgq : ((r : ℚ) - 1) * (σ 1 (r ^ (2 * P.v.factorization r)) : ℚ) < (r : ℚ) * ((r ^ (2 * P.v.factorization r) : ℕ) : ℚ) := (by have hz : (((r - 1) * σ 1 (r ^ (2 * P.v.factorization r)) : ℕ) : ℚ) < ((r * r ^ (2 * P.v.factorization r) : ℕ) : ℚ) := (by exact_mod_cast hg); push_cast [Nat.cast_sub hr_pr.one_le] at hz; exact_mod_cast hz); rw [div_lt_div_iff₀ (by exact_mod_cast pow_pos hr_pr.pos _) (by linarith)]; linarith
  have hW := weierstrass_prod_ge T (fun r ↦ (1 : ℚ) / (r : ℚ)) fun r hr ↦ by have hr2 := (hrat_v r (mem_sdiff.mp hr).1).1; exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hT_inv : (∏ r ∈ T, (1 - (1 : ℚ) / (r : ℚ))) * (∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1)) = 1 := by rw [← prod_mul_distrib]; exact prod_eq_one fun r hr ↦ by have hr2 := (hrat_v r (mem_sdiff.mp hr).1).1; field_simp [show (r : ℚ) ≠ 0 by linarith, show (r : ℚ) - 1 ≠ 0 by linarith]
  exact nb_split_rat_contra hq₀3 hq₀q hlb_I hI_le_prod (prod_nonneg fun r hr ↦ (hrat_v r (hH_sub hr)).2.1) hHU (prod_nonneg fun r hr ↦ (hrat_v r (mem_sdiff.mp hr).1).2.1) hT_inv hW htail_sum hk_lt hbd

/-- **[Block 4 — T2 (ZERO TABLE)]** In the Dris narrow band: `4 ≤ ω_odd(q - 1)`, `2311 ≤ q`, `q % 4 = 1 → 4621 ≤ q`, `4621 ≤ q`, and `¬(3 ∣ n) → 7 ≤ ω_odd(q - 1) ∧ 9699691 ≤ q`. -/
theorem narrow_band_omega_odd_q_sub_one_ge_four (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    4 ≤ ((q - 1).primeFactors.erase 2).card ∧ 2311 ≤ q ∧ (q % 4 = 1 → 4621 ≤ q) ∧ 4621 ≤ q ∧ (¬ (3 ∣ n) → 7 ≤ ((q - 1).primeFactors.erase 2).card ∧ 9699691 ≤ q) := by
  obtain ⟨H, hH_sub, hH_card, hH_small, hH_info, hH_lt2, hcontra⟩ := narrow_band_head_split hodd hperf P hα1 hm_lt hq_mem hu_eq
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, hq'7, he'2, _, hu'_eq, _, hp_eq, h2v2, _, _, hcomp⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' := nb_gen_eq_nb4 P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq127 := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have h2_dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp (hq_pr.odd_of_ne_two (by omega)); omega)
  have hcas := narrow_band_small_prime_mod_cascade n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have hnp9 : ¬ Nat.Prime 9 := (by decide); have hnp15 : ¬ Nat.Prime 15 := by decide
  have hno3_6 : ¬ (3 ∣ n) → ∀ q₀ k, q₀ ≤ q → omegaOdd (q - 1) ≤ k → ((q₀ = 127 ∧ k = 3) ∨ (q₀ = 2311 ∧ k = 6)) → False := fun hnot3 q₀ k hq₀ hk hqk ↦ by
    have h3nH : 3 ∉ H := fun h3H ↦ hnot3 ((params_dvd_nb4 P).2.2 3 (hH_sub h3H))
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcontra 127 3 (77 / 48) (by decide) hq₀ hk (le_trans (finset_totient_prod_le_of_card (B := {5, 7, 11}) (M := 11) (by decide) (by rw [show ({5, 7, 11} : Finset ℕ).card = 3 by decide]; omega) (by decide) fun r hr ↦ by obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hH_info r hrH; simp only [mem_insert, mem_singleton, not_or] at hrnB; have : r ≠ 3 := fun h ↦ h3nH (h ▸ hrH); have : r ≠ 9 := fun h ↦ hnp9 (h ▸ rp); have := Nat.odd_iff.mp ro; omega) (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)) (by norm_num) (by norm_num)
    · exact hcontra 2311 6 (195 / 100) (by decide) hq₀ hk (le_trans (finset_totient_prod_le_of_card (B := {5, 7, 11, 13, 17, 19}) (M := 19) (by decide) (by rw [show ({5, 7, 11, 13, 17, 19} : Finset ℕ).card = 6 by decide]; omega) (by decide) fun r hr ↦ by obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hH_info r hrH; simp only [mem_insert, mem_singleton, not_or] at hrnB; have : r ≠ 3 := fun h ↦ h3nH (h ▸ hrH); have : r ≠ 9 := fun h ↦ hnp9 (h ▸ rp); have : r ≠ 15 := fun h ↦ hnp15 (h ▸ rp); have := Nat.odd_iff.mp ro; omega) (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)) (by norm_num) (by norm_num)
  have hω4 : 4 ≤ omegaOdd (q - 1) := by
    by_contra hlt; have hk3 : omegaOdd (q - 1) ≤ 3 := by omega
    by_cases h3n : 3 ∣ n
    · have h3v := (dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp_eq h2v2 hq'7 he'2 hcomp).2.1.mp h3n; have h3H : 3 ∈ H := hH_small 3 h3v (by omega)
      by_cases h5H : 5 ∈ H
      · have hq12 := (hcas.1 h3v).1; have hq5 := (hcas.2.1 (hH_sub h5H)).1
        have hq421 : 421 ≤ q := by
          have hex7 : ∃ ℓ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ q - 1 ∧ 7 ≤ ℓ := by by_contra hno; push Not at hno; exact narrow_band_no_five_smooth_pred n hodd hperf P hα1 hm_lt q hq_mem hu_eq fun ℓ hℓ hℓo hℓd ↦ by have := hno ℓ hℓ hℓo hℓd; have := hℓ.two_le; have := Nat.odd_iff.mp hℓo; omega
          obtain ⟨ℓ, hℓp, _, hℓd, hℓ7⟩ := hex7
          have hcop : Nat.Coprime 60 ℓ := (hℓp.coprime_iff_not_dvd.mpr fun hd ↦ (hℓp.dvd_mul.mp (show ℓ ∣ 4 * (3 * 5) from hd)).elim (fun h4 ↦ by have := Nat.le_of_dvd (by decide) h4; omega) fun h15 ↦ (hℓp.dvd_mul.mp h15).elim (fun h3 ↦ by have := Nat.le_of_dvd (by decide) h3; omega) fun h5 ↦ by have := Nat.le_of_dvd (by decide) h5; omega).symm
          have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hℓd); have := Nat.mul_le_mul_left 60 hℓ7; omega
        have h35_ge17 : ∀ r ∈ H, r ≠ 3 → r ≠ 5 → 17 ≤ r := fun r hr hne3 hne5 ↦ by
          obtain ⟨rp, ro, r3⟩ := hH_info r hr; by_contra hlt17; have : r ≠ 15 := fun h ↦ hnp15 (h ▸ rp); have hr13 : r ≤ 13 := by have := Nat.odd_iff.mp ro; omega
          have hsub3 : ({3, 5, r} : Finset ℕ) ⊆ H := fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exact h3H; exact h5H; exact hr
          have hge := prod_le_prod_of_subset_of_one_le₀ (f := fun x : ℕ ↦ (x : ℚ) / ((x : ℚ) - 1)) hsub3 (fun x hx ↦ by have : (2 : ℚ) ≤ x := (by exact_mod_cast (hH_info x (hsub3 hx)).1.two_le); exact div_nonneg (by linarith) (by linarith)) (fun x hx _ ↦ by have : (2 : ℚ) ≤ x := (by exact_mod_cast (hH_info x hx).1.two_le); rw [one_le_div (by linarith)]; linarith)
          rw [prod_insert (by simp only [mem_insert, mem_singleton]; omega), prod_pair hne5.symm] at hge
          have hx13 : (13 : ℚ) / (12 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := (by have : (r : ℚ) ≤ 13 := (by exact_mod_cast hr13); have : (3 : ℚ) ≤ r := (by exact_mod_cast r3); rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)
          have h35 : ((3 : ℚ) / (3 - 1)) * ((5 : ℚ) / (5 - 1)) * ((13 : ℚ) / 12) = 65 / 32 := (by norm_num); have hmul := mul_le_mul_of_nonneg_left hx13 (by norm_num : (0 : ℚ) ≤ ((3 : ℚ) / (3 - 1)) * ((5 : ℚ) / (5 - 1))); have hge' : ((3 : ℚ) / (3 - 1)) * ((5 : ℚ) / (5 - 1)) * ((r : ℚ) / ((r : ℚ) - 1)) ≤ ∏ x ∈ H, (x : ℚ) / ((x : ℚ) - 1) := (by push_cast at hge; linarith); linarith
        by_cases h17H : 17 ∈ H
        · have hq17 := (hcas.2.2.2 (hH_sub h17H)).1
          exact hcontra 1021 3 (255 / 128) (by decide) (by omega) hk3 (le_trans (finset_totient_prod_le_of_card (B := {3, 5, 17}) (M := 17) (by decide) (by rw [show ({3, 5, 17} : Finset ℕ).card = 3 by decide]; omega) (by decide) fun r hr ↦ by obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; simp only [mem_insert, mem_singleton, not_or] at hrnB; exact h35_ge17 r hrH hrnB.1 hrnB.2.1) (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)) (by norm_num) (by norm_num)
        · exact hcontra 421 3 (95 / 48) (by decide) hq421 hk3 (le_trans (finset_totient_prod_le_of_card (B := {3, 5, 19}) (M := 19) (by decide) (by rw [show ({3, 5, 19} : Finset ℕ).card = 3 by decide]; omega) (by decide) fun r hr ↦ by obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; simp only [mem_insert, mem_singleton, not_or] at hrnB; have h17 := h35_ge17 r hrH hrnB.1 hrnB.2.1; have : r ≠ 17 := fun h ↦ h17H (h ▸ hrH); have := Nat.odd_iff.mp (hH_info r hrH).2.1; omega) (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)) (by norm_num) (by norm_num)
      · exact hcontra 127 3 (77 / 40) (by decide) hq127 hk3 (le_trans (finset_totient_prod_le_of_card (B := {3, 7, 11}) (M := 11) (by decide) (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; omega) (by decide) fun r hr ↦ by obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hH_info r hrH; simp only [mem_insert, mem_singleton, not_or] at hrnB; have : r ≠ 5 := fun h ↦ h5H (h ▸ hrH); have : r ≠ 9 := fun h ↦ hnp9 (h ▸ rp); have := Nat.odd_iff.mp ro; omega) (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)) (by norm_num) (by norm_num)
    · exact hno3_6 h3n 127 3 hq127 hk3 (Or.inl ⟨rfl, rfl⟩)
  have hprod_dvd := two_mul_odd_primeFactors_prod_dvd h2_dvd
  have hP4 : 1155 ≤ ∏ p ∈ (q - 1).primeFactors.erase 2, p := le_trans (by decide : 1155 ≤ ∏ b ∈ ({3, 5, 7, 11} : Finset ℕ), b) (finset_prod_ge_of_card (M := 11) (by decide) (by rw [show ({3, 5, 7, 11} : Finset ℕ).card = 4 by decide]; exact hω4) (by decide) fun r hr ↦ by obtain ⟨hrS, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨hr2, hrf⟩ := mem_erase.mp hrS; have rp := Nat.prime_of_mem_primeFactors hrf; simp only [mem_insert, mem_singleton, not_or] at hrnB; have : r ≠ 9 := fun h ↦ hnp9 (h ▸ rp); have := Nat.odd_iff.mp (rp.odd_of_ne_two hr2); have := rp.two_le; omega)
  have hq2311 : 2311 ≤ q := (by have := Nat.le_of_dvd (by omega) hprod_dvd.1; omega); have hq4621_mod : q % 4 = 1 → 4621 ≤ q := fun hq4 ↦ by have := Nat.le_of_dvd (by omega) (hprod_dvd.2 (Nat.dvd_of_mod_eq_zero (by omega))); omega
  have hnot3 : ¬ (3 ∣ n) → 7 ≤ omegaOdd (q - 1) ∧ 9699691 ≤ q := fun h3n ↦ by
    have hω7 : 7 ≤ omegaOdd (q - 1) := by by_contra hlt; exact hno3_6 h3n 2311 6 hq2311 (by omega) (Or.inr ⟨rfl, rfl⟩)
    have hP7 : 4849845 ≤ ∏ p ∈ (q - 1).primeFactors.erase 2, p := le_trans (by decide : 4849845 ≤ ∏ b ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), b) (finset_prod_ge_of_card (M := 19) (by decide) (by rw [show ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ).card = 7 by decide]; exact hω7) (by decide) fun r hr ↦ by obtain ⟨hrS, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨hr2, hrf⟩ := mem_erase.mp hrS; have rp := Nat.prime_of_mem_primeFactors hrf; simp only [mem_insert, mem_singleton, not_or] at hrnB; have : r ≠ 9 := fun h ↦ hnp9 (h ▸ rp); have : r ≠ 15 := fun h ↦ hnp15 (h ▸ rp); have := Nat.odd_iff.mp (rp.odd_of_ne_two hr2); have := rp.two_le; omega)
    have := Nat.le_of_dvd (by omega) hprod_dvd.1; exact ⟨hω7, by omega⟩
  exact ⟨hω4, hq2311, hq4621_mod, if h3n : 3 ∣ n then hq4621_mod (by have h3v := (dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp_eq h2v2 hq'7 he'2 hcomp).2.1.mp h3n; have := (hcas.1 h3v).1; omega) else le_trans (by decide) (hnot3 h3n).2, hnot3⟩

/-- **[Block 4 — T3 (ZERO TABLE)]** Palier-1 narrow-band record: `4621 ^ 8 ≤ P.u` and `10 ^ 175 < n`. -/
theorem dris_narrow_band_record_4621_and_10_pow_175 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    4621 ^ 8 ≤ P.u ∧ 10 ^ 175 < n ∧ ∃ q ∈ P.m.primeFactors, 4 ≤ ((q - 1).primeFactors.erase 2).card ∧ 2311 ≤ q ∧ 4621 ≤ q ∧ P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧ P.p = σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hs1 : P.s = 1 := (dris_narrow_band_characterization n hodd hperf P hα1 hm_lt).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, hq_mem, _, he8, _, _, hu_eq, hd_eq, hp_eq, h2v2, _, _, _, _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  obtain ⟨hω4, hq2311, _, hq4621, _⟩ := narrow_band_omega_odd_q_sub_one_ge_four n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem; have hu4621 : 4621 ^ 8 ≤ P.u := (by rw [hu_eq]; exact le_trans (Nat.pow_le_pow_left hq4621 8) (Nat.pow_le_pow_right hq_pr.pos he8))
  have hn175 : 10 ^ 175 < n := by
    have hp_gt : P.u ^ 2 < P.p := by have hd_u2 : P.index = P.u ^ 2 := (by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]); rw [← hd_u2, hd_eq, hp_eq, sigma_one_prime_pow hq_pr, sum_range_succ]; have : 0 < ∑ i ∈ range (2 * P.m.factorization q), q ^ i := sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
    have h2n_eq : 2 * n = P.p * P.u ^ 2 * (P.p + 1) := by conv_lhs => rw [P.hn_eq]
                                                          rw [hα1, pow_one, hs1, one_mul]; calc 2 * (P.p * (P.u * P.v) ^ 2) = P.p * P.u ^ 2 * (2 * P.v ^ 2) := by ring
                                                            _ = P.p * P.u ^ 2 * (P.p + 1) := by rw [h2v2]
    have h2n_gt : P.u ^ 6 < 2 * n := by rw [h2n_eq, show P.u ^ 6 = (P.u ^ 2 * P.u ^ 2) * P.u ^ 2 by ring]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right hp_gt (pow_pos P.hu_pos 2)) (by omega)
    have hchain : 2 * 10 ^ 175 < (4621 ^ 8) ^ 6 := calc 2 * 10 ^ 175 = (2 * 10) * (10 ^ 29) ^ 6 := by rw [← pow_mul, mul_assoc, ← pow_succ']
      _ < (2 * 10 ^ 29) ^ 6 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ (4621 ^ 8) ^ 6 := Nat.pow_le_pow_left (by norm_num) 6
    have := Nat.pow_le_pow_left hu4621 6; omega
  exact ⟨hu4621, hn175, q, hq_mem, hω4, hq2311, hq4621, hu_eq, hd_eq, hp_eq⟩

/-- Generic lift from a narrow-band generator bound `2 * K + 1 ≤ q` to the global bound `K * P₁(n)³ < (2 * K + 1) * n`. -/
theorem odd_perfect_largest_prime_cube_of_q_lb {K : ℕ} (hK : 1 ≤ K)
    (hnb : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → ∀ q ∈ P.m.primeFactors, P.u = q ^ P.m.factorization q → 2 * K + 1 ≤ q)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) : K * (nthLargestPrimeFactor n 1) ^ 3 < (2 * K + 1) * n ∧ ∀ r ∈ n.primeFactors, K * r ^ 3 < (2 * K + 1) * n := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf; have hlt_K : ∀ x, x < n → K * x < (2 * K + 1) * n := fun x hx ↦ lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx hK) (Nat.mul_le_mul_right n (by omega))
  have hall : ∀ r ∈ n.primeFactors, K * r ^ 3 < (2 * K + 1) * n := fun r hr ↦ by
    by_cases hrp : r = P.p
    · subst hrp; rcases (show P.α = 1 ∨ 5 ≤ P.α by have := P.hα4; omega) with hα1 | hα5
      · by_cases hpm : P.p < P.m
        · exact hlt_K _ <| calc P.p ^ 3 = P.p * P.p ^ 2 := by ring
            _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpm (by decide)) P.hp_prime.pos
            _ = n := by conv_rhs => rw [P.hn_eq]; rw [hα1, pow_one]
        · have hne : P.p ≠ P.m := (by have := euler_power_ne_square_root n P; rwa [hα1, pow_one] at this)
          obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, _, _, _, hu_eq, hd_eq, hp_eq, h2v2, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 (by omega)
          have hqK := hnb n hodd hperf P hα1 (by omega) q hq_mem hu_eq
          have h1 : (q - 1) * P.p < q * P.u ^ 2 := by have hg := sigma_one_prime_pow_geom_eq (Nat.prime_of_mem_primeFactors hq_mem) (2 * P.m.factorization q); rw [← hp_eq, pow_succ', ← hd_eq, show P.index = P.u ^ 2 by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]] at hg; omega
          have hprod : (q - 1) * P.p ^ 2 < 2 * q * P.m ^ 2 := by rw [show P.m = P.u * P.v by dsimp only [OddPerfectParams.m]; rw [hs1, one_mul], show (q - 1) * P.p ^ 2 = ((q - 1) * P.p) * P.p by ring, show 2 * q * (P.u * P.v) ^ 2 = (q * P.u ^ 2) * (2 * P.v ^ 2) by ring]; exact Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)
          have hKq : K * (2 * q) ≤ (2 * K + 1) * (q - 1) := by obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩; simp only [Nat.add_sub_cancel]; nlinarith
          have hsq : K * P.p ^ 2 < (2 * K + 1) * P.m ^ 2 := Nat.lt_of_mul_lt_mul_left (a := q - 1) <| calc (q - 1) * (K * P.p ^ 2) = K * ((q - 1) * P.p ^ 2) := by ring
            _ < (K * (2 * q)) * P.m ^ 2 := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hprod hK
            _ ≤ (q - 1) * ((2 * K + 1) * P.m ^ 2) := by rw [show (q - 1) * ((2 * K + 1) * P.m ^ 2) = ((2 * K + 1) * (q - 1)) * P.m ^ 2 by ring]; exact Nat.mul_le_mul_right _ hKq
          calc K * P.p ^ 3 = P.p * (K * P.p ^ 2) := by ring
            _ < P.p * ((2 * K + 1) * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hsq P.hp_prime.pos
            _ = (2 * K + 1) * n := by conv_rhs => rw [P.hn_eq]; rw [hα1, pow_one]
                                      change P.p * ((2 * K + 1) * (P.s * P.u * P.v) ^ 2) = _; ring
      · exact hlt_K _ (lt_of_lt_of_le (Nat.pow_lt_pow_right P.hp_prime.one_lt (by decide : 3 < 5)) (Nat.le_of_dvd hperf.2 ((params_dvd_nb4 P).2.1 hα5)))
    · exact hlt_K _ (lt_trans (Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hr).one_lt (by decide : 3 < 4)) (non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr hrp))
  exact ⟨hall _ (nthLargestPrimeFactor_one_mem_primeFactors ⟨P.p, Nat.mem_primeFactors.mpr ⟨P.hp_prime, (params_dvd_nb4 P).1, hperf.2.ne'⟩⟩), hall⟩

/-- **[Block 4 — T4 (ZERO-TABLE WORLD RECORD)]** Every odd perfect number `n` satisfies `1155 * P₁(n)³ < 2311 * n` and `2310 * P₁(n)³ < 4621 * n`. -/
theorem odd_perfect_largest_prime_cube_record_2311 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    1155 * (nthLargestPrimeFactor n 1) ^ 3 < 2311 * n ∧ (∀ r ∈ n.primeFactors, 1155 * r ^ 3 < 2311 * n) ∧ 2310 * (nthLargestPrimeFactor n 1) ^ 3 < 4621 * n ∧ ∀ r ∈ n.primeFactors, 2310 * r ^ 3 < 4621 * n :=
  let h1 := odd_perfect_largest_prime_cube_of_q_lb (K := 1155) (by decide) (fun m hm hp P hα1 hlt q hq hu ↦ (narrow_band_omega_odd_q_sub_one_ge_four m hm hp P hα1 hlt q hq hu).2.1) n hodd hperf
  let h2 := odd_perfect_largest_prime_cube_of_q_lb (K := 2310) (by decide) (fun m hm hp P hα1 hlt q hq hu ↦ (narrow_band_omega_odd_q_sub_one_ge_four m hm hp P hα1 hlt q hq hu).2.2.2.1) n hodd hperf
  ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ### Block 5 — Euler-Rank Stratified Radical Family & Anti-Spoof Filter -/

/-- **[Block 5 — T1]** Euler-rank stratified radical world records (pure `ℕ`). -/
theorem odd_perfect_radical_rank_stratified_records (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (P.p ≠ nthLargestPrimeFactor n 1 → 10 ^ 45 * (radical n) ^ 42 < n ^ 25) ∧ (P.p ≤ nthLargestPrimeFactor n 3 → 10 ^ 59 * (radical n) ^ 54 < n ^ 31) ∧
    (P.p ≤ nthLargestPrimeFactor n 4 → 10 ^ 68 * (radical n) ^ 70 < n ^ 39) ∧ (∀ k, 3 ≤ k → k ≤ omega n → P.p ≤ nthLargestPrimeFactor n k → (radical n) ^ (16 * k + 6) < n ^ (8 * k + 7)) := by
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := le_trans (Nat.mul_le_mul_right ((radical n) ^ 2) (by simpa only [mul_one] using Nat.mul_le_mul_left 225 (Nat.one_le_pow (P.α - 1) P.p P.hp_prime.pos))) (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hlift : ∀ {E C c : ℕ}, 0 < C → P.p ^ E < C * n ^ 4 → C * 10 ^ c ≤ 225 ^ E → 10 ^ c * (radical n) ^ (2 * E) < n ^ (E + 4) := fun {E C c} hC hP hconst ↦ by
    have hE := Nat.pow_le_pow_left h225 E; rw [mul_pow, ← pow_mul, mul_pow] at hE
    exact Nat.lt_of_mul_lt_mul_left (a := C) <| calc C * (10 ^ c * (radical n) ^ (2 * E)) = (C * 10 ^ c) * (radical n) ^ (2 * E) := by ring
      _ ≤ 225 ^ E * (radical n) ^ (2 * E) := Nat.mul_le_mul_right _ hconst
      _ ≤ P.p ^ E * n ^ E := hE
      _ < (C * n ^ 4) * n ^ E := Nat.mul_lt_mul_of_pos_right hP (pow_pos hperf.2 E)
      _ = C * n ^ (E + 4) := by rw [mul_assoc, ← pow_add, add_comm 4 E]
  have hp_le_P2 : P.p ≠ nthLargestPrimeFactor n 1 → P.p ≤ nthLargestPrimeFactor n 2 := fun hne ↦ by
    have hω2 : 2 ≤ omega n := (by have := kuhnel_omega_ge_six n hodd hperf; omega); set L := n.primeFactors.sort (· ≥ ·); have hlen : L.length = omega n := Finset.length_sort (· ≥ ·); have h0 : 0 < L.length := (by omega); have h1 : 1 < L.length := by omega
    have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := (by unfold nthLargestPrimeFactor; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some])
    have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := (by unfold nthLargestPrimeFactor; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some])
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr (Nat.mem_primeFactors.mpr ⟨P.hp_prime, (params_dvd_nb4 P).1, hperf.2.ne'⟩)); rw [hP2, ← heq]
    rcases i with _ | i
    · rw [hP1] at hne; exact absurd heq.symm hne
    · rcases i with _ | j; exact le_rfl; exact (List.pairwise_iff_getElem.mp (Finset.pairwise_sort n.primeFactors (· ≥ ·))) 1 (j + 2) h1 hi (by omega)
  have h225_k : ∀ k, 3 ≤ k → (2 * k + 2) ^ 14 ≤ 225 ^ (8 * k + 3) := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; induction d with
    | zero => norm_num
    | succ d ih => calc (2 * (3 + (d + 1)) + 2) ^ 14 ≤ (2 * (2 * (3 + d) + 2)) ^ 14 := Nat.pow_le_pow_left (by omega) 14
        _ = 2 ^ 14 * (2 * (3 + d) + 2) ^ 14 := mul_pow _ _ 14
        _ ≤ 225 ^ 8 * 225 ^ (8 * (3 + d) + 3) := Nat.mul_le_mul (by norm_num) ih
        _ = 225 ^ (8 * (3 + (d + 1)) + 3) := by rw [← pow_add]; congr 1; ring
  refine ⟨fun hne ↦ hlift (by decide) (lt_of_le_of_lt (Nat.pow_le_pow_left (hp_le_P2 hne) 21) (odd_perfect_second_prime_pow_twentyone_lt n hodd hperf)) (by norm_num),
    fun hle ↦ hlift (by decide) (lt_of_le_of_lt (Nat.pow_le_pow_left hle 27) (odd_perfect_third_prime_pow_twentyseven_lt n hodd hperf)) (by norm_num),
    fun hle ↦ hlift (by positivity) (lt_of_le_of_lt (Nat.pow_le_pow_left hle 35) (odd_perfect_fourth_prime_pow_thirtyfive_lt n hodd hperf)) (by norm_num),
    fun k hk3 hkω hle ↦ by have h := hlift (c := 0) (by positivity) (lt_of_le_of_lt (Nat.pow_le_pow_left hle (8 * k + 3)) (odd_perfect_kth_prime_pow_eight_k_add_three_lt n k hodd hperf hk3 hkω)) (by simpa only [pow_zero, mul_one] using h225_k k hk3); simpa only [pow_zero, one_mul, show 2 * (8 * k + 3) = 16 * k + 6 by ring, show 8 * k + 3 + 4 = 8 * k + 7 by ring] using h⟩

/-- **[Block 5 — T2 (Anti-spoof filter)]** Descartes's odd spoof `22021 * (3 * 7 * 11 * 13)²` violates `∏ r/(r - 1) < 2` (`1001 / 480 > 2`). -/
theorem descartesSpoof_sub_two_totient_filter :
    ∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) = 1001 / 480 ∧ (2 : ℚ) < ∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) ∧ IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 := by
  have hval : ∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) = 1001 / 480 := by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num
  exact ⟨hval, by rw [hval]; norm_num, descartesSpoof_isSpoofPerfect, fun hp ↦ by rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by decide⟩ with h | h <;> omega⟩

end Strategy.Proofs
