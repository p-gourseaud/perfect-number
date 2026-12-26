module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.RadicalWallHalfZeroPolyHirzebruch
public import Strategy.Proofs.TargetDSliceClosureBreakthrough
public import Strategy.Proofs.TierCFinalThreeSlicesDawn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice (iii) Case 1b `3 ∣ n` Gap-Cutoff Closure (`SliceIIICase1bThreeDvdGapCutoff`)

This module establishes **Second-Wind Attack 1** for Exact Tier C (`n ≤ (radical n) ^ 2`,
`P.α = 1`) Slice (iii) Case 1b (`q₀ % 3 = 2`, `P.m.factorization q₀ = 1`, `r ∈ P.m.primeFactors`,
`P.m.factorization r = 2`, `q₀ ^ 2 ∣ σ 1 (r ^ 4)`), achieving **100% zero-`Poly`
`EffectiveABC`-only finiteness** for ALL bounded `|S₁₁| ≤ M` and ALL bounded `e₃ ≤ E₃`:

1. **`slice_iii_case1b_exact_balance_and_S11_card_le`** (100% unconditional, pure `ℕ`):
   proves `7 ≤ r`, `¬ (3 ∣ u)`, `¬ (q₀ ∣ u)`, `¬ (r ∣ u)` (where `u = σ 1 (r ^ 4) / q₀ ^ 2`),
   the exact reduced balance equation, and the `3`-adic valuation bound `S₁₁.card ≤ 2 * e₃`.
2. **`slice_iii_case1b_three_dvd_gap_cutoff_r_lt`** (100% unconditional, pure `ℕ`):
   when `3 ∣ n` and `¬ (r ∣ P.v)`, any shell gap `(T, 2 * T ^ 2]` avoiding `S₁₁` above
   `max L₀ 2` forces **`r < 2 * T ^ 2`** via the `1625 > 1404` divisor-density contradiction.
3. **`slice_iii_case1b_three_dvd_bounded_S11_and_e3_zero_poly_finite`** and corollary
   **`slice_iii_case1b_bounded_e3_zero_poly_finite`** (zero-`Poly`, `EffectiveABC` alone):
   pigeonhole across `M + 1` shells `(T_j, 2 * T_j ^ 2]` combined with the `3 ∤ n` and `r ∣ P.v`
   zero-`Poly` closures yields `∃ B, n ≤ B` for ALL Slice (iii) Case 1b OPNs with `|S₁₁| ≤ M`
   (and hence for all `e₃ ≤ E₃`, forcing `E₃ < e₃ ∧ 2 * E₃ < |S₁₁|` above `B`).
4. **`descartes_and_voight_slice_iii_gap_cutoff_filter`**:
   anti-spoof filter (`descartesSpoof`, Voight `-127`) and exact integer constant certificates
   (`5 * 2801 < 6 * 2401`, `432 * 53 < 52 * 441`, `18 * 78 < 13 * 125`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Shared Pure-`ℕ` Helpers -/

private theorem m_pos_gc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_gc {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq; rwa [hα, pow_one] at h

private theorem p_add_one_eq_gc {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * (P.s * P.v ^ 2) := by
  have h1 := P.hsigma_p
  rw [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1
  linarith

private theorem odd_of_dvd_odd_gc {a b : ℕ} (hb : Odd b) (hd : a ∣ b) : Odd a := by
  rcases hd with ⟨k, rfl⟩; exact (Nat.odd_mul.mp hb).1

private theorem m_odd_gc {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2 : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left (P.m ^ 2) _
  exact odd_of_dvd_odd_gc hodd (dvd_trans (dvd_pow_self P.m (by decide)) hm2)

private theorem sigma_one_prime_pow_gc {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]; rfl

private theorem sigma_one_prime_sq_gc {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow_gc hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_ge_self_gc {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

private theorem sigma_one_prod_prime_pow_gc (S : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ S, r.Prime) :
    σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [sigma_one_apply]; decide
  | @insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow _ _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem no_prime_mod3_eq2_dvd_geom_sq_gc {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (r : ℕ) : ¬ (q ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) = 0 := by
    have hc : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hc; exact hc
  have hr_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0] at hzero; norm_num at hzero
  have hr_ne1 : (r : ZMod q) ≠ 1 := fun h1 ↦ by
    rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hzero
    have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp h3)
    omega
  have hr3 : (r : ZMod q) ^ 3 = 1 :=
    sub_eq_zero.mp (by linear_combination ((r : ZMod q) - 1) * hzero)
  let u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
  have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hr_ne1 (by have := congrArg Units.val h1; simpa [u] using this)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hd := orderOf_dvd_card (x := u); rwa [hord3, hcard] at hd
  have hq2_le := hq.two_le; omega

private theorem not_three_dvd_geom_four_gc {r : ℕ} (hr : r % 3 ≠ 0) :
    ¬ (3 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by
  intro hd
  set k := r / 3
  rcases (by omega : r = 3 * k + 1 ∨ r = 3 * k + 2) with h1 | h2
  · have heq : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 =
        3 * (27 * k ^ 4 + 45 * k ^ 3 + 30 * k ^ 2 + 10 * k + 1) + 2 := by rw [h1]; ring
    rw [heq] at hd; omega
  · have heq : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 =
        3 * (27 * k ^ 4 + 81 * k ^ 3 + 93 * k ^ 2 + 49 * k + 10) + 1 := by rw [h2]; ring
    rw [heq] at hd; omega

private theorem geom_sq_lt_two_sq_gc {w T : ℕ} (h2 : 2 ≤ T) (hw : w ≤ T) :
    w ^ 2 + w + 1 < 2 * T ^ 2 := by nlinarith

private theorem five_mul_geom_four_lt_gc {r : ℕ} (hr : 7 ≤ r) :
    5 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) < 6 * r ^ 4 := by
  have h1 : 7 * r ^ 3 ≤ r ^ 4 := by
    calc 7 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right _ hr
      _ = r ^ 4 := by ring
  have h2 : 14 * r ^ 2 ≤ 2 * r ^ 3 := by
    calc 14 * r ^ 2 ≤ (2 * r) * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * r ^ 3 := by ring
  have h3 : 5 * r + 5 < 9 * r ^ 2 := by nlinarith
  omega

private theorem fifty_h_lt_26_q0_sq_gc {q₀ g h : ℕ} (hq53 : 53 ≤ q₀) (hg : 0 < g)
    (h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g) : 50 * h < 26 * q₀ ^ 2 := by
  have h2h_le : 2 * h ≤ q₀ ^ 2 + q₀ + 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ hg
    nlinarith
  nlinarith

private theorem sigma_one_sq_div_lt_two_mul_gc {n d : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hd_pos : 0 < d) (hd_dvd : d ∣ P.m) (hd_cop : Nat.Coprime d (P.m / d)) :
    σ 1 (d ^ 2) < 2 * d ^ 2 := by
  have hd2_pos : 0 < d ^ 2 := pow_pos hd_pos 2
  have hd2_dvd : d ^ 2 ∣ n := by
    conv_rhs => rw [n_eq_alpha_one_gc P hα1]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd_dvd 2) P.p
  have hq_eq : n / d ^ 2 = P.p * (P.m / d) ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left hd2_pos ?_
    rw [Nat.mul_div_cancel' hd2_dvd]
    calc n = P.p * P.m ^ 2 := n_eq_alpha_one_gc P hα1
      _ = P.p * (d * (P.m / d)) ^ 2 := by rw [Nat.mul_div_cancel' hd_dvd]
      _ = d ^ 2 * (P.p * (P.m / d) ^ 2) := by ring
  have hcop : Nat.Coprime (d ^ 2) (n / d ^ 2) := by
    rw [hq_eq]
    exact (((P.hcop.coprime_dvd_right hd_dvd).symm).mul_right (hd_cop.pow_right 2)).pow_left 2
  have hd2_lt : d ^ 2 < n := lt_of_le_of_ne (Nat.le_of_dvd hperf.2 hd2_dvd) fun heq ↦ by
    have hp_dvd : P.p ∣ d ^ 2 := by
      rw [heq]
      conv_rhs => rw [n_eq_alpha_one_gc P hα1]
      exact dvd_mul_right P.p (P.m ^ 2)
    exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (dvd_trans (P.hp_prime.dvd_of_dvd_pow hp_dvd) hd_dvd)
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hq_gt1 : 1 < n / d ^ 2 := by
    have hm : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' hd2_dvd
    by_contra hle; have : n / d ^ 2 ≤ 1 := by omega
    have : d ^ 2 * (n / d ^ 2) ≤ d ^ 2 * 1 := Nat.mul_le_mul_left _ this
    omega
  have hσq_gt : n / d ^ 2 < σ 1 (n / d ^ 2) := by
    rw [sigma_one_apply]
    have hsub : ({1, n / d ^ 2} : Finset ℕ) ⊆ (n / d ^ 2).divisors := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
    have hle := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [Finset.sum_pair (by omega : 1 ≠ n / d ^ 2)] at hle; simp only [id] at hle; omega
  have hσd_pos : 0 < σ 1 (d ^ 2) := lt_of_lt_of_le hd2_pos (sigma_one_ge_self_gc hd2_pos)
  have hmul : σ 1 (d ^ 2) * (n / d ^ 2) < (2 * d ^ 2) * (n / d ^ 2) := by
    calc σ 1 (d ^ 2) * (n / d ^ 2) < σ 1 (d ^ 2) * σ 1 (n / d ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hσq_gt hσd_pos
      _ = σ 1 (d ^ 2 * (n / d ^ 2)) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = 2 * (d ^ 2 * (n / d ^ 2)) := by rw [Nat.mul_div_cancel' hd2_dvd, hσn]
      _ = (2 * d ^ 2) * (n / d ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem nonGeneratorExcess_eq_prod_S2_gc {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos := m_pos_gc P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hrad_fact : ∀ r ∈ P.m.primeFactors, (radical P.m).factorization r = 1 := fun r hr ↦ by
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]; simp only [hr, ↓reduceIte]
  have hK_fact : ∀ r ∈ P.m.primeFactors, K.factorization r = P.m.factorization r - 1 := fun r hr ↦ by
    have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact r hr] at hmul; omega
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hsub : K.primeFactors ⊆ P.m.primeFactors := fun r hr ↦
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors hr,
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨radical P.m, hKm.symm⟩⟩
    have h1 := (Nat.prod_factorization_pow_eq_self hK_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h1; rw [h1]
    have h2 : ∏ r ∈ K.primeFactors, r ^ K.factorization r =
        ∏ r ∈ P.m.primeFactors, r ^ K.factorization r :=
      Finset.prod_subset hsub fun r hr hnot ↦ by
        have h0 : K.factorization r = 0 := by
          by_contra hne
          have hr_pr := Nat.prime_of_mem_primeFactors hr
          exact hnot ((Nat.mem_primeFactors_of_ne_zero hK_pos.ne').mpr
            ⟨hr_pr, (hr_pr.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)⟩)
        rw [h0, pow_zero]
    rw [h2]; exact Finset.prod_congr rfl fun r hr ↦ by rw [hK_fact r hr]
  have hK_split : K = q₀ ^ (P.m.factorization q₀ - 1) *
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
    rw [hK_prod, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀]
    congr 1; symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    have hle1 : P.m.factorization r ≤ 1 := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    rw [show P.m.factorization r - 1 = 0 by omega, pow_zero]
  unfold nonGeneratorExcess
  change K / q₀ ^ (P.m.factorization q₀ - 1) = _
  rw [hK_split, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primeFactors hq₀).pos _)]

/-! ### Section 1 — Exact Reduced Balance & `|S₁₁| ≤ 2 * e₃` -/

/-- **[Theorem 1 (100% Unconditional, Pure `ℕ`)]**:
In Exact Tier C Slice (iii) Case 1b, letting `u := σ 1 (r ^ 4) / q₀ ^ 2`,
`S₁₁`, `S₁₂`, `S₂o`, `T₃`, `M₁₁`, `M₁₂`, `M₂o` be the canonical prime-factor partition of `P.m`:
1. `7 ≤ r ∧ ¬ (3 ∣ u) ∧ ¬ (q₀ ∣ u) ∧ ¬ (r ∣ u)`;
2. `(P.s * P.v ^ 2) * g * σ(T₃²) * σ(M₁₁²) * σ(M₁₂²) * u * σ(M₂o²) = T₃² * M₁₁² * M₁₂² * r⁴ * M₂o²`;
3. `S₁₁.card ≤ 2 * P.m.factorization 3`. -/
theorem slice_iii_case1b_exact_balance_and_S11_card_le
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hq₀_mod3 : q₀ % 3 = 2)
    (hr : r ∈ P.m.primeFactors) (hr2 : P.m.factorization r = 2)
    (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4)) :
    let u := σ 1 (r ^ 4) / q₀ ^ 2
    let S₁₁ := (P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)
    let S₁₂ := (P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 2)
    let S₂o := (P.m.primeFactors \ {q₀, r}).filter (fun q ↦ 2 ≤ P.m.factorization q)
    let T₃ := if P.m.factorization 3 = 1 then 3 else 1
    let M₁₁ := ∏ q ∈ S₁₁, q
    let M₁₂ := ∏ q ∈ S₁₂, q
    let M₂o := ∏ q ∈ S₂o, q ^ P.m.factorization q
    (7 ≤ r ∧ ¬ (3 ∣ u) ∧ ¬ (q₀ ∣ u) ∧ ¬ (r ∣ u)) ∧
    ((P.s * P.v ^ 2) * eulerGeneratorCofactor P q₀ * σ 1 (T₃ ^ 2) *
      σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2) =
      T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2) ∧
    S₁₁.card ≤ 2 * P.m.factorization 3 := by
  intro u S₁₁ S₁₂ S₂o T₃ M₁₁ M₁₂ M₂o
  have hm_pos := m_pos_gc P
  have hm_odd := m_odd_gc hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have hr_odd := odd_of_dvd_odd_gc hm_odd (Nat.dvd_of_mem_primeFactors hr)
  have hana := slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
  have he1 : P.m.factorization q₀ = 1 := hana.1
  have hq₀_ge53 : 53 ≤ q₀ := hana.2.2.2.2.2.2.2.2.1
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by subst h; omega
  -- Step 1: `7 ≤ r`, `¬ (3 ∣ u)`, `¬ (r ∣ u)`.
  have hσr4_eq : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
    rw [sigma_one_prime_pow_gc hr_pr 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hr_ge7 : 7 ≤ r := by
    have hq2_geom : q₀ ^ 2 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := hσr4_eq ▸ hq2_dvd
    have hr_ne3 : r ≠ 3 := fun h3 ↦ by
      rw [h3] at hq2_geom
      have h121 : q₀ ^ 2 ≤ 121 := Nat.le_of_dvd (by decide) hq2_geom
      have h53_sq : 53 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge53 2
      omega
    have hr_ne5 : r ≠ 5 := fun h5 ↦ by
      rw [h5] at hq2_geom
      have h781 : q₀ ^ 2 ≤ 781 := Nat.le_of_dvd (by decide) hq2_geom
      have h53_sq : 53 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge53 2
      omega
    rcases hr_odd with ⟨t, ht⟩; have := hr_pr.two_le; omega
  have hu_mul : q₀ ^ 2 * u = σ 1 (r ^ 4) := Nat.mul_div_cancel' hq2_dvd
  have h3_ndvd_u : ¬ (3 ∣ u) := fun h3u ↦ by
    have h3σ : 3 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [← hσr4_eq, ← hu_mul]; exact dvd_mul_of_dvd_right h3u _
    have hr_ne3 : r % 3 ≠ 0 := fun h0 ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    exact not_three_dvd_geom_four_gc hr_ne3 h3σ
  have hr_ndvd_u : ¬ (r ∣ u) := fun hru ↦ by
    have hrσ : r ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [← hσr4_eq, ← hu_mul]; exact dvd_mul_of_dvd_right hru _
    have hdiv : r ∣ r ^ 4 + r ^ 3 + r ^ 2 + r :=
      dvd_add (dvd_add (dvd_add (dvd_pow_self r (by decide)) (dvd_pow_self r (by decide)))
        (dvd_pow_self r (by decide))) dvd_rfl
    exact hr_pr.not_dvd_one ((Nat.dvd_add_right hdiv).mp hrσ)
  -- Step 2: Partition `P.m.primeFactors.erase q₀ = S₃ ∪ S₁₁ ∪ S₁₂ ∪ {r} ∪ S₂o`.
  set S₃ := if P.m.factorization 3 = 1 then ({3} : Finset ℕ) else ∅
  have hprod_S₃ : ∏ q ∈ S₃, q ^ P.m.factorization q = T₃ := by
    dsimp only [S₃, T₃]; split_ifs with h3
    · simp only [Finset.prod_singleton, h3, pow_one]
    · simp only [Finset.prod_empty]
  have hS₃_pr : ∀ q ∈ S₃, q.Prime := fun q hq ↦ by
    dsimp only [S₃] at hq; split_ifs at hq
    · rw [Finset.mem_singleton.mp hq]; exact Nat.prime_three
    · exact absurd hq (Finset.notMem_empty q)
  have hS₁₁_pr : ∀ q ∈ S₁₁, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hS₁₂_pr : ∀ q ∈ S₁₂, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hS₂o_pr : ∀ q ∈ S₂o, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hd3_11 : Disjoint S₃ S₁₁ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    dsimp only [S₃] at h1; split_ifs at h1
    · rw [Finset.mem_singleton.mp h1] at h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (by simp)
    · exact Finset.notMem_empty q h1
  have hd311_12 : Disjoint (S₃ ∪ S₁₁) S₁₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have h2m := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h3 | h11
    · dsimp only [S₃] at h3; split_ifs at h3
      · rw [Finset.mem_singleton.mp h3] at h2m; omega
      · exact Finset.notMem_empty q h3
    · have := (Finset.mem_filter.mp h11).2.2; omega
  have hd1_r : Disjoint (S₃ ∪ S₁₁ ∪ S₁₂) {r} := Finset.disjoint_right.mpr fun q hq ↦ by
    rw [Finset.mem_singleton.mp hq]
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h12
    · rcases Finset.mem_union.mp h1 with h3 | h11
      · dsimp only [S₃] at h3; split_ifs at h3
        · have := Finset.mem_singleton.mp h3; omega
        · exact Finset.notMem_empty r h3
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h11).1).2 (by simp)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h12).1).2 (by simp)
  have hd_S2o : Disjoint (S₃ ∪ S₁₁ ∪ S₁₂ ∪ {r}) S₂o := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have h2e := (Finset.mem_filter.mp h2).2
    have h2nd := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
    rcases Finset.mem_union.mp h1 with h1' | hrq
    · rcases Finset.mem_union.mp h1' with h1'' | h12
      · rcases Finset.mem_union.mp h1'' with h3 | h11
        · dsimp only [S₃] at h3; split_ifs at h3 with h3e
          · rw [Finset.mem_singleton.mp h3] at h2e; omega
          · exact Finset.notMem_empty q h3
        · have := (Finset.mem_filter.mp h11).2.1; omega
      · have := (Finset.mem_filter.mp h12).2.1; omega
    · rw [Finset.mem_singleton.mp hrq] at h2nd; exact h2nd (by simp)
  have herase : P.m.primeFactors.erase q₀ = S₃ ∪ S₁₁ ∪ S₁₂ ∪ {r} ∪ S₂o := by
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, S₁₁, S₁₂, S₂o,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hq_neq, hq_m⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hq_m
      have he1q : 1 ≤ P.m.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
      by_cases hqr : q = r
      · exact Or.inl (Or.inr hqr)
      · by_cases h2 : 2 ≤ P.m.factorization q
        · exact Or.inr ⟨⟨hq_m, by push Not; exact ⟨hq_neq, hqr⟩⟩, h2⟩
        · have heq1 : P.m.factorization q = 1 := by omega
          have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2m
          · have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp
              (Nat.dvd_of_mod_eq_zero h0)).symm
            subst hq3
            exact Or.inl (Or.inl (Or.inl (Or.inl (by dsimp only [S₃]; simp [heq1]))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr
              ⟨⟨hq_m, by push Not; exact ⟨hq_neq, hqr, by omega⟩⟩, heq1, h1⟩)))
          · exact Or.inl (Or.inl (Or.inr
              ⟨⟨hq_m, by push Not; exact ⟨hq_neq, hqr, by omega⟩⟩, heq1, h2m⟩))
    · rintro ((((h3 | ⟨⟨hqm, hnd⟩, _⟩) | ⟨⟨hqm, hnd⟩, _⟩) | rfl) | ⟨⟨hqm, hnd⟩, _⟩)
      · dsimp only [S₃] at h3; split_ifs at h3 with h3e
        · rw [Finset.mem_singleton.mp h3]
          exact ⟨hq₀_ne3.symm, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
            ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩⟩
        · exact absurd h3 (Finset.notMem_empty q)
      · push Not at hnd; exact ⟨hnd.1, hqm⟩
      · push Not at hnd; exact ⟨hnd.1, hqm⟩
      · exact ⟨hr_ne_q₀, hr⟩
      · push Not at hnd; exact ⟨hnd.1, hqm⟩
  -- Step 3: Factor `P.m` and `σ 1 (P.m ^ 2)`, deduce exact reduced balance.
  have hprod_S₁₁ : ∏ q ∈ S₁₁, q ^ P.m.factorization q = M₁₁ :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, pow_one]
  have hprod_S₁₂ : ∏ q ∈ S₁₂, q ^ P.m.factorization q = M₁₂ :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, pow_one]
  have hm_eq : P.m = q₀ * T₃ * M₁₁ * M₁₂ * r ^ 2 * M₂o := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀,
      he1, pow_one, herase, Finset.prod_union hd_S2o, Finset.prod_union hd1_r,
      Finset.prod_union hd311_12, Finset.prod_union hd3_11, Finset.prod_singleton, hr2,
      hprod_S₃, hprod_S₁₁, hprod_S₁₂] at hfac
    change P.m = q₀ * (T₃ * M₁₁ * M₁₂ * r ^ 2 * M₂o) at hfac
    rw [hfac]; ring
  have hσm2 : σ 1 (P.m ^ 2) =
      σ 1 (q₀ ^ 2) * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂o ^ 2) := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hm2_prod : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
      conv_lhs => rw [hfac]
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
    rw [hm2_prod, sigma_one_prod_prime_pow_gc _ _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq,
      ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, he1, mul_one, herase,
      Finset.prod_union hd_S2o, Finset.prod_union hd1_r, Finset.prod_union hd311_12,
      Finset.prod_union hd3_11, Finset.prod_singleton, hr2]
    have h1 : ∏ q ∈ S₃, σ 1 (q ^ (2 * P.m.factorization q)) = σ 1 (T₃ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_gc S₃ _ hS₃_pr]
      congr 1; rw [← hprod_S₃, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
    have h2 : ∏ q ∈ S₁₁, σ 1 (q ^ (2 * P.m.factorization q)) = σ 1 (M₁₁ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_gc S₁₁ _ hS₁₁_pr]
      congr 1; rw [show M₁₁ ^ 2 = ∏ q ∈ S₁₁, q ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm]
      exact Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, mul_one]
    have h3 : ∏ q ∈ S₁₂, σ 1 (q ^ (2 * P.m.factorization q)) = σ 1 (M₁₂ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_gc S₁₂ _ hS₁₂_pr]
      congr 1; rw [show M₁₂ ^ 2 = ∏ q ∈ S₁₂, q ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm]
      exact Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, mul_one]
    have h4 : ∏ q ∈ S₂o, σ 1 (q ^ (2 * P.m.factorization q)) = σ 1 (M₂o ^ 2) := by
      rw [← sigma_one_prod_prime_pow_gc S₂o _ hS₂o_pr]
      congr 1; dsimp only [M₂o]; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
    rw [h1, h2, h3, h4]; ring
  set g := eulerGeneratorCofactor P q₀
  have hpg : P.p * g = σ 1 (q₀ ^ 2) := by
    have h := (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.1
    rwa [he1, mul_one] at h
  have hbal_full : (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) *
      σ 1 (r ^ 4) * σ 1 (M₂o ^ 2) = q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 2) P.hp_prime.pos) ?_
    have hL : 2 * P.p * ((P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) *
        σ 1 (r ^ 4) * σ 1 (M₂o ^ 2)) = σ 1 n := by
      conv_rhs =>
        rw [n_eq_alpha_one_gc P hα1, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm,
          p_add_one_eq_gc P hα1, hσm2, ← hpg]
      ring
    have hR : 2 * P.p * (q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2) = 2 * n := by
      conv_rhs => rw [n_eq_alpha_one_gc P hα1]
      rw [hm_eq]; ring
    rw [hL, hR, hσn]
  have hbal : (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2) =
      T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hq₀_pr.pos 2) ?_
    calc q₀ ^ 2 * ((P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2))
          = (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) *
              (q₀ ^ 2 * u) * σ 1 (M₂o ^ 2) := by ring
      _ = q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := by rw [hu_mul]; exact hbal_full
      _ = q₀ ^ 2 * (T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2) := by ring
  -- Step 4: `¬ (q₀ ∣ u)` directly from `u ∣ T₃² * M₁₁² * M₁₂² * r⁴ * M₂o²`.
  have hq₀_ndvd_u : ¬ (q₀ ∣ u) := fun hqu ↦ by
    have hq_dvd_rhs : q₀ ∣ (T₃ * M₁₁ * M₁₂ * r ^ 2 * M₂o) ^ 2 := by
      have hrhs : (T₃ * M₁₁ * M₁₂ * r ^ 2 * M₂o) ^ 2 = T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := by ring
      rw [hrhs, ← hbal]
      exact dvd_trans hqu ⟨(P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (M₂o ^ 2), by ring⟩
    have hq_dvd_base := hq₀_pr.dvd_of_dvd_pow hq_dvd_rhs
    have hcop_T3 : Nat.Coprime q₀ T₃ := by
      dsimp only [T₃]; split_ifs
      · exact (Nat.coprime_primes hq₀_pr Nat.prime_three).mpr hq₀_ne3
      · exact Nat.coprime_one_right q₀
    have hcop_M11 : Nat.Coprime q₀ M₁₁ := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hq₀_pr (hS₁₁_pr q hq)).mpr fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (by simp [h])
    have hcop_M12 : Nat.Coprime q₀ M₁₂ := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hq₀_pr (hS₁₂_pr q hq)).mpr fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (by simp [h])
    have hcop_r2 : Nat.Coprime q₀ (r ^ 2) :=
      ((Nat.coprime_primes hq₀_pr hr_pr).mpr hr_ne_q₀.symm).pow_right 2
    have hcop_M2o : Nat.Coprime q₀ M₂o := Nat.Coprime.prod_right fun q hq ↦
      ((Nat.coprime_primes hq₀_pr (hS₂o_pr q hq)).mpr fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (by simp [h])).pow_right _
    exact hq₀_pr.not_dvd_one ((((hcop_T3.mul_right hcop_M11).mul_right hcop_M12).mul_right hcop_r2).mul_right hcop_M2o
      |>.dvd_of_dvd_mul_right (dvd_mul_of_dvd_right hq_dvd_base 1))
  -- Step 5: `S₁₁.card ≤ 2 * P.m.factorization 3` via `3 ^ S₁₁.card ∣ σ 1 (M₁₁ ^ 2) ∣ P.m ^ 2`.
  have hS₁₁_card : S₁₁.card ≤ 2 * P.m.factorization 3 := by
    have h3_dvd_σ11 : 3 ^ S₁₁.card ∣ σ 1 (M₁₁ ^ 2) := by
      have hσ11 : σ 1 (M₁₁ ^ 2) = ∏ q ∈ S₁₁, (q ^ 2 + q + 1) := by
        rw [show M₁₁ ^ 2 = ∏ q ∈ S₁₁, q ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm,
          sigma_one_prod_prime_pow_gc S₁₁ (fun _ ↦ 2) hS₁₁_pr]
        exact Finset.prod_congr rfl fun q hq ↦ sigma_one_prime_sq_gc (hS₁₁_pr q hq)
      rw [hσ11, ← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
      have hq1 := (Finset.mem_filter.mp hq).2.2
      refine ⟨3 * (q / 3) ^ 2 + 3 * (q / 3) + 1, ?_⟩
      have hq_eq : q = 3 * (q / 3) + 1 := by omega
      conv_lhs => rw [hq_eq]
      ring
    have hσ11_dvd_m2 : σ 1 (M₁₁ ^ 2) ∣ P.m ^ 2 := by
      have hrhs_dvd : T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 ∣ P.m ^ 2 :=
        ⟨q₀ ^ 2, by rw [hm_eq]; ring⟩
      refine dvd_trans ?_ hrhs_dvd
      rw [← hbal]
      exact ⟨(P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2), by ring⟩
    have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp
      (dvd_trans h3_dvd_σ11 hσ11_dvd_m2)
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv
  exact ⟨⟨hr_ge7, h3_ndvd_u, hq₀_ndvd_u, hr_ndvd_u⟩, hbal, hS₁₁_card⟩

/-! ### Section 2 — Unconditional `3 ∣ n` Gap-Cutoff Bound (`r < 2 * T ^ 2`) -/

/-- **[Theorem 2 (100% Unconditional, Pure `ℕ`)]**:
In Exact Tier C Slice (iii) Case 1b with `3 ∣ n` and `¬ (r ∣ P.v)`, let
`L₀ := max (eulerGeneratorCofactor P q₀) (13 * σ 1 (M₂o ^ 2))`.
For ANY cutoff `T : ℕ` with `max L₀ 2 ≤ T` and `∀ w ∈ S₁₁, ¬ (T < w ∧ w ≤ 2 * T ^ 2)`,
we have **`r < 2 * T ^ 2`**! -/
theorem slice_iii_case1b_three_dvd_gap_cutoff_r_lt
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hq₀_mod3 : q₀ % 3 = 2)
    (hr : r ∈ P.m.primeFactors) (hr2 : P.m.factorization r = 2)
    (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4))
    (h3 : 3 ∣ n) (hr_ndvd_v : ¬ (r ∣ P.v)) :
    let S₁₁ := (P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)
    let S₂o := (P.m.primeFactors \ {q₀, r}).filter (fun q ↦ 2 ≤ P.m.factorization q)
    let M₂o := ∏ q ∈ S₂o, q ^ P.m.factorization q
    let L₀ := max (eulerGeneratorCofactor P q₀) (13 * σ 1 (M₂o ^ 2))
    ∀ T : ℕ, max L₀ 2 ≤ T → (∀ w ∈ S₁₁, ¬ (T < w ∧ w ≤ 2 * T ^ 2)) → r < 2 * T ^ 2 := by
  intro S₁₁ S₂o M₂o L₀ T hT_ge hgap
  have hm_pos := m_pos_gc P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have hL₀_le_T : L₀ ≤ T := le_trans (le_max_left _ _) hT_ge
  have h2_le_T : 2 ≤ T := le_trans (le_max_right _ _) hT_ge
  by_cases hr_le_L₀ : r ≤ L₀
  · have hT_lt : T < 2 * T ^ 2 := lt_of_le_of_lt (by omega : T ≤ T ^ 2 + T + 1)
      (geom_sq_lt_two_sq_gc h2_le_T le_rfl)
    omega
  have hL₀_lt_r : L₀ < r := by omega
  set g := eulerGeneratorCofactor P q₀
  set u := σ 1 (r ^ 4) / q₀ ^ 2
  set S₁₂ := (P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 2)
  set T₃ := if P.m.factorization 3 = 1 then 3 else 1
  set M₁₁ := ∏ q ∈ S₁₁, q
  set M₁₂ := ∏ q ∈ S₁₂, q
  have hex := slice_iii_case1b_exact_balance_and_S11_card_le hodd hperf htierC P hα1 hq₀ hp_dvd
    hq₀_mod3 hr hr2 hq2_dvd
  have hr_ge7 : 7 ≤ r := hex.1.1
  have hr_ndvd_u : ¬ (r ∣ u) := hex.1.2.2.2
  have hbal : (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2) =
      T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := hex.2.1
  have hana := slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
  have he1 : P.m.factorization q₀ = 1 := hana.1
  have hq₀_ge53 : 53 ≤ q₀ := hana.2.2.2.2.2.2.2.2.1
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hpg : P.p * g = σ 1 (q₀ ^ 2) := by
    have h := (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.1
    rwa [he1, mul_one] at h
  -- Step 1: Partition `S₁ = S₁₁ ∪ S₁₂ = C ⊔ B` at cutoff `T`.
  set S₁ := S₁₁ ∪ S₁₂
  set C := S₁.filter (· ≤ T)
  set B := S₁.filter (T < ·)
  have hS₁_pr : ∀ q ∈ S₁, q.Prime := fun q hq ↦ by
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
  have hd11_12 : Disjoint S₁₁ S₁₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hdCB : Disjoint C B := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hCB_eq : C ∪ B = S₁ := by
    ext q; simp only [C, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
      fun h ↦ by by_cases hq : q ≤ T; exact Or.inl ⟨h, hq⟩; exact Or.inr ⟨h, by omega⟩⟩
  set M_C := ∏ q ∈ C, q
  set M_B := ∏ q ∈ B, q
  have hM_prod : M₁₁ * M₁₂ = M_C * M_B := by
    dsimp only [M₁₁, M₁₂, M_C, M_B]
    rw [← Finset.prod_union hd11_12]
    change (∏ x ∈ S₁, x) = _
    rw [← hCB_eq, Finset.prod_union hdCB]
  have hσ_MC : σ 1 (M_C ^ 2) = ∏ q ∈ C, (q ^ 2 + q + 1) := by
    rw [show M_C ^ 2 = ∏ q ∈ C, q ^ 2 from (Finset.prod_pow C 2 id).symm,
      sigma_one_prod_prime_pow_gc C (fun _ ↦ 2) fun q hq ↦ hS₁_pr q (Finset.mem_filter.mp hq).1]
    exact Finset.prod_congr rfl fun q hq ↦ sigma_one_prime_sq_gc (hS₁_pr q (Finset.mem_filter.mp hq).1)
  have hσ_MB : σ 1 (M_B ^ 2) = ∏ q ∈ B, (q ^ 2 + q + 1) := by
    rw [show M_B ^ 2 = ∏ q ∈ B, q ^ 2 from (Finset.prod_pow B 2 id).symm,
      sigma_one_prod_prime_pow_gc B (fun _ ↦ 2) fun q hq ↦ hS₁_pr q (Finset.mem_filter.mp hq).1]
    exact Finset.prod_congr rfl fun q hq ↦ sigma_one_prime_sq_gc (hS₁_pr q (Finset.mem_filter.mp hq).1)
  have hσ_prod : σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) = σ 1 (M_C ^ 2) * σ 1 (M_B ^ 2) := by
    have h11 : σ 1 (M₁₁ ^ 2) = ∏ q ∈ S₁₁, (q ^ 2 + q + 1) := by
      rw [show M₁₁ ^ 2 = ∏ q ∈ S₁₁, q ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm,
        sigma_one_prod_prime_pow_gc S₁₁ (fun _ ↦ 2) fun q hq ↦ hS₁_pr q (Finset.mem_union_left _ hq)]
      exact Finset.prod_congr rfl fun q hq ↦ sigma_one_prime_sq_gc (hS₁_pr q (Finset.mem_union_left _ hq))
    have h12 : σ 1 (M₁₂ ^ 2) = ∏ q ∈ S₁₂, (q ^ 2 + q + 1) := by
      rw [show M₁₂ ^ 2 = ∏ q ∈ S₁₂, q ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm,
        sigma_one_prod_prime_pow_gc S₁₂ (fun _ ↦ 2) fun q hq ↦ hS₁_pr q (Finset.mem_union_right _ hq)]
      exact Finset.prod_congr rfl fun q hq ↦ sigma_one_prime_sq_gc (hS₁_pr q (Finset.mem_union_right _ hq))
    rw [h11, h12, hσ_MC, hσ_MB, ← Finset.prod_union hd11_12]
    change (∏ x ∈ S₁, (x ^ 2 + x + 1)) = _
    rw [← hCB_eq, Finset.prod_union hdCB]
  have hbal_CB : (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M_C ^ 2) * σ 1 (M_B ^ 2) * u * σ 1 (M₂o ^ 2) =
      T₃ ^ 2 * M_C ^ 2 * M_B ^ 2 * r ^ 4 * M₂o ^ 2 := by
    calc (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M_C ^ 2) * σ 1 (M_B ^ 2) * u * σ 1 (M₂o ^ 2)
          = (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * (σ 1 (M_C ^ 2) * σ 1 (M_B ^ 2)) * u * σ 1 (M₂o ^ 2) := by ring
      _ = (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * u * σ 1 (M₂o ^ 2) := by
            rw [← hσ_prod]; ring
      _ = T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂o ^ 2 := hbal
      _ = T₃ ^ 2 * (M₁₁ * M₁₂) ^ 2 * r ^ 4 * M₂o ^ 2 := by ring
      _ = T₃ ^ 2 * M_C ^ 2 * M_B ^ 2 * r ^ 4 * M₂o ^ 2 := by rw [hM_prod]; ring
  -- Step 2: Coprimality of `M_B` with `g`, `σ(T₃²) * σ(M₂o²)`, and `σ(M_C²)`.
  have hM₂o_pos : 0 < M₂o := Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).pos _
  have hσM₂o_pos : 0 < σ 1 (M₂o ^ 2) :=
    lt_of_lt_of_le (pow_pos hM₂o_pos 2) (sigma_one_ge_self_gc (pow_pos hM₂o_pos 2))
  have hσT₃_le13 : σ 1 (T₃ ^ 2) ≤ 13 := by
    dsimp only [T₃]; split_ifs
    · rw [sigma_one_prime_sq_gc Nat.prime_three]; decide
    · rw [one_pow, sigma_one_apply]; decide
  have hσT₃_pos : 0 < σ 1 (T₃ ^ 2) := by
    dsimp only [T₃]; split_ifs
    · rw [sigma_one_prime_sq_gc Nat.prime_three]; decide
    · rw [one_pow, sigma_one_apply]; decide
  have hprod_TM_le_L₀ : σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2) ≤ L₀ :=
    le_trans (Nat.mul_le_mul_right _ hσT₃_le13) (le_max_right _ _)
  have hg_le_L₀ : g ≤ L₀ := le_max_left _ _
  have hcop_MB : Nat.Coprime (M_B ^ 2) (g * (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) * σ 1 (M_C ^ 2)) := by
    refine (Nat.Coprime.prod_left fun q hq ↦ ?_).pow_left 2
    have hq_S1 := (Finset.mem_filter.mp hq).1
    have hq_gt_T : T < q := (Finset.mem_filter.mp hq).2
    have hq_pr := hS₁_pr q hq_S1
    have hc_g : Nat.Coprime q g := hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd hg_pos hd; omega
    have hc_TM : Nat.Coprime q (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) := hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (mul_pos hσT₃_pos hσM₂o_pos) hd; omega
    have hc_MC : Nat.Coprime q (σ 1 (M_C ^ 2)) := by
      rw [hσ_MC]
      refine Nat.Coprime.prod_right fun w hw ↦ hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases Finset.mem_union.mp hq_S1 with hq11 | hq12
      · have hw_le : w ≤ T := (Finset.mem_filter.mp hw).2
        have hq_le : q ≤ w ^ 2 + w + 1 := Nat.le_of_dvd (by positivity) hd
        have hle_2T2 : q ≤ 2 * T ^ 2 := le_trans hq_le (geom_sq_lt_two_sq_gc h2_le_T hw_le).le
        exact hgap q hq11 ⟨hq_gt_T, hle_2T2⟩
      · exact no_prime_mod3_eq2_dvd_geom_sq_gc hq_pr (Finset.mem_filter.mp hq12).2.2 w hd
    exact (hc_g.mul_right hc_TM).mul_right hc_MC
  -- Step 3: Sharp pure-`ℕ` inequalities `50 * h < 26 * q₀ ^ 2`, `5 * q₀ ^ 2 * u < 6 * r ^ 4` ⇒ `125 * h * u < 78 * r ^ 4`.
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hu_pos : 0 < u := by
    have hσ_pos := lt_of_lt_of_le (pow_pos hr_pr.pos 4) (sigma_one_ge_self_gc (pow_pos hr_pr.pos 4))
    have hmul : q₀ ^ 2 * u = σ 1 (r ^ 4) := Nat.mul_div_cancel' hq2_dvd
    rcases Nat.eq_zero_or_pos u with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  have h50h_lt : 50 * h < 26 * q₀ ^ 2 := by
    have h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g := by
      calc 2 * g * h = g * (P.p + 1) := by rw [p_add_one_eq_gc P hα1]; ring
        _ = P.p * g + g := by ring
        _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg, sigma_one_prime_sq_gc hq₀_pr]
    exact fifty_h_lt_26_q0_sq_gc hq₀_ge53 hg_pos h2gh
  have h5q2u_lt : 5 * (q₀ ^ 2 * u) < 6 * r ^ 4 := by
    have hu_mul : q₀ ^ 2 * u = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [Nat.mul_div_cancel' hq2_dvd, sigma_one_prime_pow_gc hr_pr 4]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rw [hu_mul]; exact five_mul_geom_four_lt_gc hr_ge7
  have h125hu_lt : 125 * (h * u) < 78 * r ^ 4 := by
    have h25h : 25 * h < 13 * q₀ ^ 2 := by omega
    have hmul : (25 * h) * (5 * (q₀ ^ 2 * u)) < (13 * q₀ ^ 2) * (6 * r ^ 4) :=
      Nat.mul_lt_mul_of_lt_of_le' h25h h5q2u_lt.le (by positivity)
    refine Nat.lt_of_mul_lt_mul_left (a := q₀ ^ 2) ?_
    calc q₀ ^ 2 * (125 * (h * u)) = (25 * h) * (5 * (q₀ ^ 2 * u)) := by ring
      _ < (13 * q₀ ^ 2) * (6 * r ^ 4) := hmul
      _ = q₀ ^ 2 * (78 * r ^ 4) := by ring
  -- Step 4: `13 * σ 1 (M_B ^ 2) < 18 * M_B ^ 2` using `3 ∣ n` ⇒ `3 ∣ P.m`.
  have hM_B_pos : 0 < M_B := Finset.prod_pos fun q hq ↦ (hS₁_pr q (Finset.mem_filter.mp hq).1).pos
  have h3_dvd_m : 3 ∣ P.m := by
    have h3_dvd : 3 ∣ P.p * P.m ^ 2 := by rwa [← n_eq_alpha_one_gc P hα1]
    rcases Nat.prime_three.dvd_mul.mp h3_dvd with h3p | h3m2
    · have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
      have := P.hp4; omega
    · exact Nat.prime_three.dvd_of_dvd_pow h3m2
  have he3_ge1 : 1 ≤ P.m.factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mp h3_dvd_m
  have h13_σMB_lt : 13 * σ 1 (M_B ^ 2) < 18 * M_B ^ 2 := by
    set e₃ := P.m.factorization 3
    have hcop_3_MB : Nat.Coprime (3 ^ e₃) M_B := (Nat.Coprime.prod_right fun q hq ↦ by
      have hq_S1 := (Finset.mem_filter.mp hq).1
      have hq_pr := hS₁_pr q hq_S1
      have hne3 : 3 ≠ q := fun h ↦ by
        rcases Finset.mem_union.mp hq_S1 with h11 | h12
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h11).1).2 (by simp [h])
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h12).1).2 (by simp [h])
      exact (Nat.coprime_primes Nat.prime_three hq_pr).mpr hne3).pow_left e₃
    have hMB_dvd_m : M_B ∣ P.m := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [hfac]
      have hsub : B ⊆ P.m.primeFactors := fun q hq ↦ by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with h11 | h12
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h11).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h12).1).1
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
      have heq1 : P.m.factorization q = 1 := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with h11 | h12
        · exact (Finset.mem_filter.mp h11).2.1
        · exact (Finset.mem_filter.mp h12).2.1
      rw [heq1, pow_one]
    have hbase_dvd_m : 3 ^ e₃ * M_B ∣ P.m :=
      hcop_3_MB.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd P.m 3) hMB_dvd_m
    have hbase_cop_quot : Nat.Coprime (3 ^ e₃ * M_B) (P.m / (3 ^ e₃ * M_B)) := by
      refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun q hq ↦ ?_)
      · refine (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd3 ↦ ?_).pow_left e₃
        have h3_dvd' : 3 ^ (e₃ + 1) ∣ P.m := by
          conv_rhs => rw [← Nat.mul_div_cancel' hbase_dvd_m]
          rw [pow_succ]; exact mul_dvd_mul (dvd_mul_right _ _) hd3
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hm_pos.ne').mp h3_dvd'
        omega
      · have hq_S1 := (Finset.mem_filter.mp hq).1
        have hq_pr := hS₁_pr q hq_S1
        have heq1 : P.m.factorization q = 1 := by
          rcases Finset.mem_union.mp hq_S1 with h11 | h12
          · exact (Finset.mem_filter.mp h11).2.1
          · exact (Finset.mem_filter.mp h12).2.1
        refine hq_pr.coprime_iff_not_dvd.mpr fun hdq ↦ ?_
        have hq2' : q ^ 2 ∣ P.m := by
          conv_rhs => rw [← Nat.mul_div_cancel' hbase_dvd_m]
          rw [sq]
          exact mul_dvd_mul (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _) hdq
        have := (hq_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2'
        omega
    have hσd_lt : σ 1 (3 ^ (2 * e₃)) * σ 1 (M_B ^ 2) < 2 * (3 ^ (2 * e₃) * M_B ^ 2) := by
      have h1 := sigma_one_sq_div_lt_two_mul_gc hperf P hα1
        (mul_pos (pow_pos (by decide : 0 < 3) _) hM_B_pos) hbase_dvd_m hbase_cop_quot
      have hpow_eq : (3 ^ e₃ * M_B) ^ 2 = 3 ^ (2 * e₃) * M_B ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm e₃ 2]
      have hcop2 : Nat.Coprime (3 ^ (2 * e₃)) (M_B ^ 2) := by
        rw [mul_comm 2 e₃, pow_mul]; exact hcop_3_MB.pow 2 2
      rwa [hpow_eq, isMultiplicative_sigma.map_mul_of_coprime hcop2] at h1
    have h13_le_9σ : 13 * 3 ^ (2 * e₃) ≤ 9 * σ 1 (3 ^ (2 * e₃)) := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
      have h9_le : 9 ≤ 3 ^ (2 * e₃) := le_trans (by decide : 9 ≤ 3 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2 * e₃))
      have hpow : 3 ^ (2 * e₃ + 1) = 3 * 3 ^ (2 * e₃) := by rw [pow_succ, mul_comm]
      omega
    refine Nat.lt_of_mul_lt_mul_left (a := 3 ^ (2 * e₃)) ?_
    calc 3 ^ (2 * e₃) * (13 * σ 1 (M_B ^ 2))
          = (13 * 3 ^ (2 * e₃)) * σ 1 (M_B ^ 2) := by ring
      _ ≤ (9 * σ 1 (3 ^ (2 * e₃))) * σ 1 (M_B ^ 2) := Nat.mul_le_mul_right _ h13_le_9σ
      _ = 9 * (σ 1 (3 ^ (2 * e₃)) * σ 1 (M_B ^ 2)) := by ring
      _ < 9 * (2 * (3 ^ (2 * e₃) * M_B ^ 2)) := Nat.mul_lt_mul_of_pos_left hσd_lt (by decide)
      _ = 3 ^ (2 * e₃) * (18 * M_B ^ 2) := by ring
  -- Step 5: `δ = h.factorization r ≤ 1` and `¬ (r ^ (4 - δ) ∣ σ 1 (M_B ^ 2))` via `1625 > 1404`.
  set δ := h.factorization r
  have hδ_le1 : δ ≤ 1 := by
    have hfac : δ = P.s.factorization r + 2 * P.v.factorization r := by
      dsimp only [δ, h]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hv0 : P.v.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_ndvd_v
    have hs_le1 : P.s.factorization r ≤ 1 := by
      by_contra hgt
      have hr2_s : r ^ 2 ∣ P.s := (hr_pr.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
      exact hr_pr.not_isUnit (P.hs_squarefree r (by rwa [sq] at hr2_s))
    omega
  have hr_ndvd_MB : ¬ (r ∣ M_B) := fun hd ↦ by
    obtain ⟨q, hq, hrq⟩ := hr_pr.prime.exists_mem_finset_dvd hd
    have hq_S1 := (Finset.mem_filter.mp hq).1
    have hq_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr (hS₁_pr q hq_S1)).mp hrq
    subst hq_eq
    rcases Finset.mem_union.mp hq_S1 with h11 | h12
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h11).1).2 (by simp)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h12).1).2 (by simp)
  have hσMB_pos : 0 < σ 1 (M_B ^ 2) :=
    lt_of_lt_of_le (pow_pos hM_B_pos 2) (sigma_one_ge_self_gc (pow_pos hM_B_pos 2))
  have hnot_r4δ_dvd : ¬ (r ^ (4 - δ) ∣ σ 1 (M_B ^ 2)) := fun hr_dvd_σB ↦ by
    set h' := h / r ^ δ
    have hh_eq : r ^ δ * h' = h := Nat.mul_div_cancel' (Nat.ordProj_dvd h r)
    have hMB2_dvd_prod : M_B ^ 2 ∣ h * u * σ 1 (M_B ^ 2) := by
      have hdvd_lhs : M_B ^ 2 ∣ (h * u * σ 1 (M_B ^ 2)) *
          (g * (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) * σ 1 (M_C ^ 2)) := by
        have heq : (h * u * σ 1 (M_B ^ 2)) *
            (g * (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) * σ 1 (M_C ^ 2)) =
            T₃ ^ 2 * M_C ^ 2 * M_B ^ 2 * r ^ 4 * M₂o ^ 2 := by rw [← hbal_CB]; dsimp only [h]; ring
        rw [heq]; exact ⟨T₃ ^ 2 * M_C ^ 2 * r ^ 4 * M₂o ^ 2, by ring⟩
      exact hcop_MB.dvd_of_dvd_mul_right hdvd_lhs
    have hcop_MB_r : Nat.Coprime (M_B ^ 2) (r ^ δ) :=
      ((hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_MB).symm).pow 2 δ
    have hMB2_dvd_h' : M_B ^ 2 ∣ h' * u * σ 1 (M_B ^ 2) := by
      have : M_B ^ 2 ∣ r ^ δ * (h' * u * σ 1 (M_B ^ 2)) := by rwa [← mul_assoc, ← mul_assoc, hh_eq]
      exact hcop_MB_r.dvd_of_dvd_mul_left this
    have hcop_MB_r4δ : Nat.Coprime (M_B ^ 2) (r ^ (4 - δ)) :=
      ((hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_MB).symm).pow 2 (4 - δ)
    have hboth : M_B ^ 2 * r ^ (4 - δ) ∣ h' * u * σ 1 (M_B ^ 2) :=
      hcop_MB_r4δ.mul_dvd_of_dvd_of_dvd hMB2_dvd_h' (dvd_mul_of_dvd_right hr_dvd_σB _)
    have hh'_pos : 0 < h' := by
      rcases Nat.eq_zero_or_pos h' with h0 | hp
      · rw [h0, mul_zero] at hh_eq; omega
      · exact hp
    have hle := Nat.le_of_dvd (mul_pos (mul_pos hh'_pos hu_pos) hσMB_pos) hboth
    have hr4_split : r ^ δ * r ^ (4 - δ) = r ^ 4 := by rw [← pow_add, show δ + (4 - δ) = 4 by omega]
    have hcontra : 1625 * (M_B ^ 2 * r ^ 4) < 1404 * (M_B ^ 2 * r ^ 4) := by
      calc 1625 * (M_B ^ 2 * r ^ 4)
            = 1625 * r ^ δ * (M_B ^ 2 * r ^ (4 - δ)) := by
                have : 1625 * r ^ δ * (M_B ^ 2 * r ^ (4 - δ)) = 1625 * (M_B ^ 2 * (r ^ δ * r ^ (4 - δ))) := by ring
                rw [this, hr4_split]
        _ ≤ 1625 * r ^ δ * (h' * u * σ 1 (M_B ^ 2)) := Nat.mul_le_mul_left _ hle
        _ = (125 * ((r ^ δ * h') * u)) * (13 * σ 1 (M_B ^ 2)) := by ring
        _ = (125 * (h * u)) * (13 * σ 1 (M_B ^ 2)) := by rw [hh_eq]
        _ < (78 * r ^ 4) * (18 * M_B ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_le' h125hu_lt h13_σMB_lt.le (by positivity)
        _ = 1404 * (M_B ^ 2 * r ^ 4) := by ring
    have hlt_const : 1625 < 1404 := Nat.lt_of_mul_lt_mul_right hcontra
    omega
  -- Step 6: Since `L₀ < r`, `r ∣ σ 1 (M_C ^ 2)` ⇒ `∃ w ∈ C, r ∣ w² + w + 1` ⇒ `r < 2 * T²`.
  have hM_C_pos : 0 < M_C := Finset.prod_pos fun q hq ↦ (hS₁_pr q (Finset.mem_filter.mp hq).1).pos
  have hσMC_pos : 0 < σ 1 (M_C ^ 2) :=
    lt_of_lt_of_le (pow_pos hM_C_pos 2) (sigma_one_ge_self_gc (pow_pos hM_C_pos 2))
  have hr_dvd_σMC : r ∣ σ 1 (M_C ^ 2) := by
    have hr4_dvd_lhs : r ^ 4 ∣
        (h * σ 1 (M_B ^ 2) * σ 1 (M_C ^ 2)) * (g * (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) * u) := by
      have heq : (h * σ 1 (M_B ^ 2) * σ 1 (M_C ^ 2)) * (g * (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) * u) =
          T₃ ^ 2 * M_C ^ 2 * M_B ^ 2 * r ^ 4 * M₂o ^ 2 := by rw [← hbal_CB]; dsimp only [h]; ring
      rw [heq]; exact ⟨T₃ ^ 2 * M_C ^ 2 * M_B ^ 2 * M₂o ^ 2, by ring⟩
    have hc_g : Nat.Coprime r g := hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd hg_pos hd; omega
    have hc_TM : Nat.Coprime r (σ 1 (T₃ ^ 2) * σ 1 (M₂o ^ 2)) := hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (mul_pos hσT₃_pos hσM₂o_pos) hd; omega
    have hc_u : Nat.Coprime r u := hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_u
    have hr4_dvd := (((hc_g.mul_right hc_TM).mul_right hc_u).pow_left 4).dvd_of_dvd_mul_right hr4_dvd_lhs
    have hv := (hr_pr.pow_dvd_iff_le_factorization
      (mul_ne_zero (mul_ne_zero hh_pos.ne' hσMB_pos.ne') hσMC_pos.ne')).mp hr4_dvd
    rw [Nat.factorization_mul (mul_ne_zero hh_pos.ne' hσMB_pos.ne') hσMC_pos.ne', add_apply,
      Nat.factorization_mul hh_pos.ne' hσMB_pos.ne', add_apply] at hv
    have hvB_lt : (σ 1 (M_B ^ 2)).factorization r < 4 - δ := by
      by_contra hge
      exact hnot_r4δ_dvd ((hr_pr.pow_dvd_iff_le_factorization hσMB_pos.ne').mpr (by omega))
    exact (hr_pr.dvd_iff_one_le_factorization hσMC_pos.ne').mpr (by omega)
  rw [hσ_MC] at hr_dvd_σMC
  obtain ⟨w, hw, hr_dvd_w⟩ := hr_pr.prime.exists_mem_finset_dvd hr_dvd_σMC
  have hw_le : w ≤ T := (Finset.mem_filter.mp hw).2
  have hr_le : r ≤ w ^ 2 + w + 1 := Nat.le_of_dvd (by positivity) hr_dvd_w
  exact lt_of_le_of_lt hr_le (geom_sq_lt_two_sq_gc h2_le_T hw_le)

/-! ### Section 3 — Zero-`Poly` `EffectiveABC`-Only Bounded-`|S₁₁|` & Bounded-`e₃` Finiteness -/

private def gapSeq (T₀ : ℕ) : ℕ → ℕ
  | 0 => T₀
  | j + 1 => 2 * (gapSeq T₀ j) ^ 2

private theorem gapSeq_ge_two {T₀ : ℕ} (hT₀ : 2 ≤ T₀) : ∀ j, 2 ≤ gapSeq T₀ j
  | 0 => hT₀
  | j + 1 => by
      have ih := gapSeq_ge_two hT₀ j
      dsimp only [gapSeq]; nlinarith

private theorem gapSeq_strictMono {T₀ : ℕ} (hT₀ : 2 ≤ T₀) : StrictMono (gapSeq T₀) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hj := gapSeq_ge_two hT₀ j
  dsimp only [gapSeq]; nlinarith

private theorem two_mul_gapSeq (T₀ : ℕ) : ∀ j, 2 * gapSeq T₀ j = (2 * T₀) ^ (2 ^ j)
  | 0 => by simp [gapSeq]
  | j + 1 => by
      have ih := two_mul_gapSeq T₀ j
      calc 2 * gapSeq T₀ (j + 1) = (2 * gapSeq T₀ j) ^ 2 := by dsimp only [gapSeq]; ring
        _ = ((2 * T₀) ^ (2 ^ j)) ^ 2 := by rw [ih]
        _ = (2 * T₀) ^ (2 ^ (j + 1)) := by rw [← pow_mul, pow_succ]

private theorem exists_empty_gap_shell {S : Finset ℕ} {T₀ M : ℕ}
    (hT₀ : 2 ≤ T₀) (hcard : S.card ≤ M) :
    ∃ j < M + 1, ∀ w ∈ S, ¬ (gapSeq T₀ j < w ∧ w ≤ 2 * (gapSeq T₀ j) ^ 2) := by
  classical
  by_contra hnone
  push Not at hnone
  let shell : ℕ → Finset ℕ := fun j ↦ S.filter (fun w ↦ gapSeq T₀ j < w ∧ w ≤ gapSeq T₀ (j + 1))
  have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) shell := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj ↦ ?_
    have hi := (Finset.mem_filter.mp hwi).2
    have hj := (Finset.mem_filter.mp hwj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : gapSeq T₀ (i + 1) ≤ gapSeq T₀ j := (gapSeq_strictMono hT₀).monotone (by omega)
      omega
    · have hle : gapSeq T₀ (j + 1) ≤ gapSeq T₀ i := (gapSeq_strictMono hT₀).monotone (by omega)
      omega
  have hne : ∀ j ∈ Finset.range (M + 1), 1 ≤ (shell j).card := fun j hj ↦ by
    obtain ⟨w, hwS, hw1, hw2⟩ := hnone j (Finset.mem_range.mp hj)
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hw1, hw2⟩⟩
  have hsub : (Finset.range (M + 1)).biUnion shell ⊆ S :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hsum : M + 1 ≤ S.card := by
    calc M + 1 = ∑ _j ∈ Finset.range (M + 1), 1 := by simp
      _ ≤ ∑ j ∈ Finset.range (M + 1), (shell j).card := Finset.sum_le_sum hne
      _ = ((Finset.range (M + 1)).biUnion shell).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

private theorem slice_iii_case1b_M2o_sigma_lt_gc
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hq₀_mod3 : q₀ % 3 = 2)
    (hr : r ∈ P.m.primeFactors) (hr2 : P.m.factorization r = 2)
    (_hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4)) :
    let K₁ := (P.m / radical P.m) / r
    let S₂o := (P.m.primeFactors \ {q₀, r}).filter (fun q ↦ 2 ≤ P.m.factorization q)
    let M₂o := ∏ q ∈ S₂o, q ^ P.m.factorization q
    σ 1 (M₂o ^ 2) < 2 * K₁ ^ 4 := by
  intro K₁ S₂o M₂o
  have hm_pos := m_pos_gc P
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have hana := slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
  have he1 : P.m.factorization q₀ = 1 := hana.1
  have hK_eq_K' : P.m / radical P.m = nonGeneratorExcess P q₀ := hana.2.2.1
  have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by subst h; omega
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s)
  have hr_S2 : r ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne_q₀, hr⟩, by omega⟩
  have hS₂o_eq : S₂o = S₂.erase r := by
    ext q
    simp only [S₂o, S₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hqm, hnd⟩, h2⟩; push Not at hnd; exact ⟨hnd.2, ⟨hnd.1, hqm⟩, h2⟩
    · rintro ⟨hqr, ⟨hqq, hqm⟩, h2⟩; exact ⟨⟨hqm, by push Not; exact ⟨hqq, hqr⟩⟩, h2⟩
  have hK₁_eq : K₁ = ∏ q ∈ S₂o, q ^ (P.m.factorization q - 1) := by
    have hK_prod : P.m / radical P.m = ∏ s ∈ S₂, s ^ (P.m.factorization s - 1) := by
      rw [hK_eq_K', nonGeneratorExcess_eq_prod_S2_gc P hq₀]
    dsimp only [K₁]
    rw [hK_prod, ← Finset.mul_prod_erase S₂ _ hr_S2, hr2,
      show 2 - 1 = 1 by decide, pow_one, Nat.mul_div_cancel_left _ hr_pr.pos, ← hS₂o_eq]
  have hS₂o_pr : ∀ q ∈ S₂o, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hM₂o_le : M₂o ≤ K₁ ^ 2 := by
    rw [hK₁_eq, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have he2 := (Finset.mem_filter.mp hq).2
    rw [← pow_mul]; exact Nat.pow_le_pow_right (hS₂o_pr q hq).pos (by omega)
  have hM₂o_pos : 0 < M₂o := Finset.prod_pos fun q hq ↦ pow_pos (hS₂o_pr q hq).pos _
  have hM₂o_dvd_m : M₂o ∣ P.m := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    conv_rhs => rw [hfac]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun q hq ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hM₂o_cop_quot : Nat.Coprime M₂o (P.m / M₂o) := by
    refine Nat.Coprime.prod_left fun q hq ↦ ?_
    have hq_pr := hS₂o_pr q hq
    refine (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left _
    have hpow : q ^ (P.m.factorization q + 1) ∣ P.m := by
      conv_rhs => rw [← Nat.mul_div_cancel' hM₂o_dvd_m]
      rw [pow_succ]; exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun x ↦ x ^ P.m.factorization x) hq) hd
    have := (hq_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hpow; omega
  calc σ 1 (M₂o ^ 2) < 2 * M₂o ^ 2 :=
        sigma_one_sq_div_lt_two_mul_gc hperf P hα1 hM₂o_pos hM₂o_dvd_m hM₂o_cop_quot
    _ ≤ 2 * (K₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂o_le 2)
    _ = 2 * K₁ ^ 4 := by ring

/-- **[Theorem 3 (ZERO-`Poly`, `EffectiveABC` ALONE — ALL Bounded `|S₁₁| ≤ M`)]**:
Under `EffectiveABCConjectureStmt K_abc` alone, for EVERY `M : ℕ`:
1. In the surviving `3 ∣ n ∧ ¬ (r ∣ P.v)` pocket with `|S₁₁| ≤ M`, setting `D = 2 ^ (M + 1)`,
   `ε = 1 / (40 * D)`, and `M_abc = max 1 (K_abc ε)`, we have
   **`(q₀ : ℝ) ^ (1 / 3) < M_abc * (208 * M_abc ^ 4) ^ (2 * D)`**;
2. **`∃ B : ℕ`** such that EVERY Exact Tier C Slice (iii) Case 1b OPN (both `3 ∤ n` and `3 ∣ n`)
   with `|S₁₁| ≤ M` satisfies **`n ≤ B`**! -/
theorem slice_iii_case1b_three_dvd_bounded_S11_and_e3_zero_poly_finite
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) (M : ℕ) :
    let D : ℕ := 2 ^ (M + 1)
    let ε : ℝ := 1 / (40 * (D : ℝ))
    let M_abc : ℝ := max 1 (K_abc ε)
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        3 ∣ n → ¬ (r ∣ P.v) →
        ((P.m.primeFactors \ {q₀, r, 3}).filter
          (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card ≤ M →
        (q₀ : ℝ) ^ ((1 : ℝ) / 3) < M_abc * (208 * M_abc ^ 4) ^ (2 * D)) ∧
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        ((P.m.primeFactors \ {q₀, r, 3}).filter
          (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card ≤ M →
        n ≤ B) := by
  intro D ε M_abc
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 80 := by
    dsimp only [ε]
    have hD2_r : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM1 : (1 : ℝ) ≤ M_abc := le_max_left _ _
  have hM_pos : (0 : ℝ) < M_abc := lt_of_lt_of_le zero_lt_one hM1
  have hKM : K_abc ε ≤ M_abc := le_max_right _ _
  have hK_pos : 0 < K_abc ε := (hABC ε hε_pos).1
  have hpart1 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        3 ∣ n → ¬ (r ∣ P.v) →
        ((P.m.primeFactors \ {q₀, r, 3}).filter
          (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card ≤ M →
        (q₀ : ℝ) ^ ((1 : ℝ) / 3) < M_abc * (208 * M_abc ^ 4) ^ (2 * D) := by
    intro n q₀ r hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd h3 hr_ndvd_v hcard
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    set g := eulerGeneratorCofactor P q₀
    set K₁ := (P.m / radical P.m) / r
    set S₁₁ := (P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)
    set S₂o := (P.m.primeFactors \ {q₀, r}).filter (fun q ↦ 2 ≤ P.m.factorization q)
    set M₂o := ∏ q ∈ S₂o, q ^ P.m.factorization q
    set L₀ := max g (13 * σ 1 (M₂o ^ 2))
    set T₀ := max L₀ 2
    have hT₀_ge2 : 2 ≤ T₀ := le_max_right _ _
    obtain ⟨j, hj_lt, hgap_j⟩ := exists_empty_gap_shell hT₀_ge2 hcard
    have hTj_ge : max L₀ 2 ≤ gapSeq T₀ j :=
      (gapSeq_strictMono hT₀_ge2).monotone (Nat.zero_le j)
    have hr_lt_shell : r < 2 * (gapSeq T₀ j) ^ 2 :=
      slice_iii_case1b_three_dvd_gap_cutoff_r_lt hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3
        hr hr2 hq2_dvd h3 hr_ndvd_v (gapSeq T₀ j) hTj_ge hgap_j
    have hr_lt_pow : r < (2 * T₀) ^ D := by
      have h1 : 2 * r < 2 * gapSeq T₀ (j + 1) := by dsimp only [gapSeq]; omega
      rw [two_mul_gapSeq] at h1
      have h2 : (2 * T₀) ^ (2 ^ (j + 1)) ≤ (2 * T₀) ^ D :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ M + 1))
      omega
    have hg_pos : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
    obtain ⟨_, _, hK₁_ge3, h1b⟩ :=
      slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    have hσM₂o_lt : σ 1 (M₂o ^ 2) < 2 * K₁ ^ 4 :=
      slice_iii_case1b_M2o_sigma_lt_gc hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    have h2T₀_le : 2 * T₀ ≤ 52 * (g * K₁ ^ 2) ^ 2 := by
      have hgK_ge1 : 1 ≤ g * K₁ ^ 2 := mul_pos hg_pos (pow_pos (by omega) 2)
      have hT₀_le : T₀ ≤ 26 * (g * K₁ ^ 2) ^ 2 := by
        dsimp only [T₀, L₀]
        refine max_le (max_le ?_ ?_) ?_
        · have hg_le : g ≤ g ^ 2 * K₁ ^ 4 := by
            calc g ≤ g * g := Nat.le_mul_of_pos_right g hg_pos
              _ = g ^ 2 := (sq g).symm
              _ ≤ g ^ 2 * K₁ ^ 4 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 4)
          calc g ≤ (g * K₁ ^ 2) ^ 2 := by rwa [mul_pow, ← pow_mul]
            _ ≤ 26 * (g * K₁ ^ 2) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
        · calc 13 * σ 1 (M₂o ^ 2) ≤ 13 * (2 * K₁ ^ 4) := Nat.mul_le_mul_left 13 hσM₂o_lt.le
            _ = 26 * K₁ ^ 4 := by ring
            _ ≤ 26 * (g ^ 2 * K₁ ^ 4) := Nat.mul_le_mul_left 26 (Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2))
            _ = 26 * (g * K₁ ^ 2) ^ 2 := by ring
        · exact le_trans (by decide : 2 ≤ 26 * 1 ^ 2) (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_left hgK_ge1 2))
      omega
    obtain ⟨hstep1, hstep2⟩ := h1b K_abc hABC ε hε_pos
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
    have hstep1M : (q₀ : ℝ) ^ (1 + ε) < M_abc * (r : ℝ) ^ (1 + 6 * ε) :=
      lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_right hKM (by positivity))
    have hgK1_lt : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * M_abc ^ 2 * (q₀ : ℝ) ^ (10 * ε) :=
      lt_of_lt_of_le hstep2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK_pos.le hKM 2) (by norm_num)) (by positivity))
    set A : ℝ := 208 * M_abc ^ 4
    have hA_ge1 : (1 : ℝ) ≤ A := by
      have : (1 : ℝ) ≤ M_abc ^ 4 := one_le_pow₀ hM1
      dsimp only [A]; linarith
    have hT₀_r : ((2 * T₀ : ℕ) : ℝ) < A * (q₀ : ℝ) ^ (20 * ε) := by
      calc ((2 * T₀ : ℕ) : ℝ)
            ≤ 52 * ((g * K₁ ^ 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2T₀_le
        _ < 52 * (2 * M_abc ^ 2 * (q₀ : ℝ) ^ (10 * ε)) ^ 2 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgK1_lt (Nat.cast_nonneg _) (by decide)) (by norm_num)
        _ = A * (q₀ : ℝ) ^ (20 * ε) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2,
              ← Real.rpow_mul hq_pos.le, show 10 * ε * ((2 : ℕ) : ℝ) = 20 * ε by push_cast; ring]
            dsimp only [A]; ring
    have hr_r : (r : ℝ) < A ^ D * (q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
      have h20D : 20 * ε * (D : ℝ) = (1 : ℝ) / 2 := by
        dsimp only [ε]; field_simp [hD_pos_r.ne']; norm_num
      calc (r : ℝ) < ((2 * T₀ : ℕ) : ℝ) ^ D := by exact_mod_cast hr_lt_pow
        _ < (A * (q₀ : ℝ) ^ (20 * ε)) ^ D :=
            pow_lt_pow_left₀ hT₀_r (Nat.cast_nonneg _) (by omega)
        _ = A ^ D * (q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) D, ← Real.rpow_mul hq_pos.le, h20D]
    have hr_pow : (r : ℝ) ^ (1 + 6 * ε) < A ^ (2 * D) * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε) := by
      calc (r : ℝ) ^ (1 + 6 * ε)
            < (A ^ D * (q₀ : ℝ) ^ ((1 : ℝ) / 2)) ^ (1 + 6 * ε) :=
              Real.rpow_lt_rpow hr_pos.le hr_r (by linarith)
        _ = (A ^ D) ^ (1 + 6 * ε) * ((q₀ : ℝ) ^ ((1 : ℝ) / 2)) ^ (1 + 6 * ε) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = A ^ ((D : ℝ) * (1 + 6 * ε)) * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε) := by
              rw [← Real.rpow_natCast A D, ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul hq_pos.le, show ((1 : ℝ) / 2) * (1 + 6 * ε) = 1 / 2 + 3 * ε by ring]
        _ ≤ A ^ (2 * D) * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [← Real.rpow_natCast A (2 * D)]
              refine Real.rpow_le_rpow_of_exponent_le hA_ge1 ?_
              push_cast; nlinarith
    have hq_exp : (q₀ : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) < M_abc * A ^ (2 * D) := by
      refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((1 : ℝ) / 2 + 3 * ε)).le
      have hL : (q₀ : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε) =
          (q₀ : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [hL, mul_assoc]
      exact lt_trans hstep1M (mul_lt_mul_of_pos_left hr_pow hM_pos)
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)) hq_exp
  -- Part 2: Combine `3 ∤ n`, `r ∣ P.v`, and `3 ∣ n ∧ ¬ (r ∣ P.v)` into a single uniform `B`.
  refine ⟨hpart1, ?_⟩
  obtain ⟨_, ⟨B₁, hB₁⟩⟩ := slice_iii_case1b_not_three_dvd_total_finite_zero_poly K_abc hABC
  obtain ⟨_, ⟨B₂, hB₂⟩⟩ := slice_iii_case1b_r_dvd_v_finite_zero_poly K_abc hABC
  set Q₀ : ℕ := max (Nat.floor ((M_abc * (208 * M_abc ^ 4) ^ (2 * D)) ^ 3)) 1
  set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
  set B₃ : ℕ := (R ^ R) ^ 2
  refine ⟨max (max B₁ B₂) B₃, fun n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 hcard ↦ ?_⟩
  by_cases h3 : 3 ∣ n
  · by_cases hrv : r ∣ P.v
    · exact le_trans (hB₂ n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2, hrv⟩)
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
      have hbd := hpart1 hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2 h3 hrv hcard
      have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).pos
      have hq_cube : (q₀ : ℝ) < (M_abc * (208 * M_abc ^ 4) ^ (2 * D)) ^ 3 := by
        have h3p := pow_lt_pow_left₀ hbd (by positivity) (by decide : 3 ≠ 0)
        rwa [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 3, ← Real.rpow_mul hq_pos.le,
          show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3p
      exact le_trans (alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd
        (le_trans (Nat.le_floor hq_cube.le) (le_max_left _ _)) he1.le) (le_max_right _ _)
  · exact le_trans (hB₁ n hodd hperf h3 htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2⟩)
      (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **[Corollary (ZERO-`Poly`, `EffectiveABC` ALONE — ALL Bounded `e₃ ≤ E₃`)]**:
Under `EffectiveABCConjectureStmt K_abc` alone, for EVERY `E₃ : ℕ`, `∃ B : ℕ` such that:
1. Every Exact Tier C Slice (iii) Case 1b OPN with `P.m.factorization 3 ≤ E₃` satisfies `n ≤ B`;
2. Every Exact Tier C Slice (iii) Case 1b OPN with `B < n` satisfies
   **`E₃ < P.m.factorization 3 ∧ 2 * E₃ < S₁₁.card`**! -/
theorem slice_iii_case1b_bounded_e3_zero_poly_finite
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) (E₃ : ℕ) :
    ∃ B : ℕ,
      (∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
          P.m.factorization 3 ≤ E₃ → n ≤ B) ∧
      (∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 → B < n →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
          E₃ < P.m.factorization 3 ∧
          2 * E₃ < ((P.m.primeFactors \ {q₀, r, 3}).filter
            (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card) := by
  obtain ⟨_, ⟨B, hB⟩⟩ := slice_iii_case1b_three_dvd_bounded_S11_and_e3_zero_poly_finite K_abc hABC (2 * E₃)
  refine ⟨B, fun n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 he3 ↦ ?_,
    fun n hodd hperf htierC hBn P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 ↦ ?_⟩
  · have hcard := (slice_iii_case1b_exact_balance_and_S11_card_le hodd hperf htierC P hα1
      hq₀ hp_dvd hq₀_mod3 hr hr2 hq2).2.2
    exact hB n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 (le_trans hcard (by omega))
  · have hcard := (slice_iii_case1b_exact_balance_and_S11_card_le hodd hperf htierC P hα1
      hq₀ hp_dvd hq₀_mod3 hr hr2 hq2).2.2
    have hgt : 2 * E₃ < ((P.m.primeFactors \ {q₀, r, 3}).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card := by
      by_contra hle
      exact not_le_of_gt hBn (hB n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 (by omega))
    exact ⟨by omega, hgt⟩

/-! ### Section 4 — Anti-Spoof Filter & Exact Integer Constant Certificates -/

/-- **[Theorem 4 (Anti-Spoof Filter & Gap-Cutoff Constant Certificates)]**:
Certifies Descartes' spoof (`descartesSpoof`), Voight's negative spoof (`voightSpoof`, `-127 + 1 < 0`),
and the three sharp integer constant certificates driving the unconditional gap-cutoff contradiction:
`5 * 2801 < 6 * 2401` (`r ≥ 7`), `432 * 53 < 52 * 441` (`q₀ ≥ 53, K ≥ 21`),
and `18 * 78 < 13 * 125` (`1404 < 1625`). -/
theorem descartes_and_voight_slice_iii_gap_cutoff_filter :
    let N : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Perfect N ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    5 * 2801 < 6 * 2401 ∧
    432 * 53 < 52 * 441 ∧
    18 * 78 < 13 * 125 := by
  have hF := descartes_and_voight_slice_closure_filter
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
    by decide, by decide, by decide⟩

end Strategy.Proofs
