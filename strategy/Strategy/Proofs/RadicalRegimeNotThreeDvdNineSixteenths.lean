module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `3 ∤ N` Radical Breakthrough: `7/12` and `9/16 = 0.5625 < 4/7`

Proves unconditionally in pure `ℕ` (zero `sorry`, zero `axiom`, zero `native_decide`, zero new
global `instance`) for every odd perfect number `n` with `¬ (3 ∣ n)`:

1. `odd_perfect_not_three_dvd_euler_prime_lt_two_mul_K_pow_four`:
   `p < 2 * (m / radical m) ^ 4` via universal `M₁ / M_ge2` decoupling (killing Cases `C1` & `C2`);
2. `odd_perfect_not_three_dvd_radical_pow_twelve_lt_24_mul_pow_seven`:
   `(radical n) ^ 12 < 24 * n ^ 7` (`7/12 = 0.583333`);
3. `odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp`:
   exact Tier C `(radical n) ^ 2 < n` for every odd perfect number with composite `2 * e_q + 1 ≥ 15`;
4. Phase 2B 4-line mod-`r` resultants (`not3_H22a_mod_r_resultant`: `p ^ 2 ≤ 48 * r ^ 7`;
   `not3_H22b_mod_r_resultant`: `p ≤ 8 * r ^ 7`) and Track 1 all-positive `Φ₅` resultants;
5. `odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9`:
   full 11-branch unconditional proof of `(radical n) ^ 16 < 2 ^ 24 * n ^ 9` (`9/16 = 0.562500`);
6. `odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao`:
   constant-`1` `(radical n) ^ 7 < n ^ 4` for `10 ^ 1500 ≤ n`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Section 1 — Elementary Arithmetic, `ZMod` Order Lemma & `OddPerfectParams` Helpers -/

private theorem m_pos_n3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_n3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_n3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_n3 hodd hqdvd

private theorem ge_five_of_mem_m_not3 {n q : ℕ} (hodd : Odd n) (hnot3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) : 5 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqodd : Odd q := odd_of_mem_m_primeFactors_n3 hodd P hq
  have hqne3 : q ≠ 3 := by
    intro h3
    apply hnot3
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (h3 ▸ Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  have := hqp.two_le
  have := Nat.odd_iff.mp hqodd
  omega

private theorem alpha_one_basic_eqs_n3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    change n = P.p ^ P.α * P.m ^ 2 at h
    rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem params_unique_alpha_one_n3 {n p m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    ∃ P : OddPerfectParams n, P.p = p ∧ P.α = 1 ∧ P.m = m := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [zero_pow (by decide), mul_zero] at hn; omega
    · exact hpos
  have hPm_pos : 0 < P.m := m_pos_n3 P
  have hfact_p : n.factorization p = 1 := by
    rw [hn, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
      hp.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop), mul_zero, add_zero]
  have hfact_P : ∀ q : ℕ, n.factorization q =
      (if q = P.p then P.α else 0) + 2 * P.m.factorization q := by
    intro q
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hPm_pos.ne'),
      add_apply, P.hp_prime.factorization_pow, Finsupp.single_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hPp_eq : P.p = p := by
    have hfp := hfact_P p
    rw [hfact_p] at hfp
    by_contra hne
    simp only [Ne.symm hne, ↓reduceIte, zero_add] at hfp
    omega
  have hα1 : P.α = 1 := by
    have hfp := hfact_P p
    rw [hfact_p, hPp_eq] at hfp
    simp only [↓reduceIte] at hfp
    have hα4 := P.hα4
    omega
  have hPm_eq : P.m = m := by
    have h1 : p * P.m ^ 2 = p * m ^ 2 := by
      have h := P.hn_eq
      change n = P.p ^ P.α * P.m ^ 2 at h
      rw [hPp_eq, hα1, pow_one] at h
      omega
    have hsq : P.m ^ 2 = m ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos h1
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨P, hPp_eq, hα1, hPm_eq⟩

/-- Elementary `ZMod` order lemma: no prime `x ≡ 2 [MOD 3]` divides `y^2 + y + 1`. -/
private theorem prime_mod_three_eq_two_not_dvd_phi3 {x y : ℕ}
    (hx : x.Prime) (hx3 : x % 3 = 2) : ¬ (x ∣ y ^ 2 + y + 1) := by
  intro hdvd
  have : Fact x.Prime := ⟨hx⟩
  have h0 : ((y : ZMod x) ^ 2 + (y : ZMod x) + 1) = 0 := by
    have hcast : ((y ^ 2 + y + 1 : ℕ) : ZMod x) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    exact hcast
  have hy_ne0 : (y : ZMod x) ≠ 0 := by
    intro hzero
    rw [hzero] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at h0
    exact one_ne_zero h0
  have hy_ne1 : (y : ZMod x) ≠ 1 := by
    intro hone
    rw [hone] at h0
    have h3z : ((3 : ℕ) : ZMod x) = 0 := by
      push_cast
      linear_combination h0
    have h3dvd : x ∣ 3 := (ZMod.natCast_eq_zero_iff 3 x).mp h3z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3dvd with rfl | rfl <;> omega
  set u : (ZMod x)ˣ := Units.mk0 (y : ZMod x) hy_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    change (y : ZMod x) ^ 3 = 1
    have hsub : (y : ZMod x) ^ 3 - 1 = ((y : ZMod x) - 1) * ((y : ZMod x) ^ 2 + (y : ZMod x) + 1) := by
      ring
    rw [h0, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hy_ne1
    exact congrArg Units.val h1
  have hord : orderOf u = 3 := by
    have hd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card (ZMod x)ˣ := hord ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hx] at hdvd_card
  obtain ⟨t, ht⟩ := hdvd_card
  have hx2 : 2 ≤ x := hx.two_le
  omega

private theorem sigma_prime_pow_pos_n3 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_one_prime_sq_n3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_four_n3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_lt_two_mul_n3 {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (e : ℕ) :
    σ 1 (r ^ e) < 2 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have h1 : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have h2 : r ≤ 2 * (r - 1) := by omega
  have hmul : (r - 1) * σ 1 (r ^ e) < (r - 1) * (2 * r ^ e) := by
    calc (r - 1) * σ 1 (r ^ e) < r * r ^ e := h1
      _ ≤ (2 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ h2
      _ = (r - 1) * (2 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem four_mul_sigma_prime_pow_lt_five_mul_n3 {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (e : ℕ) : 4 * σ 1 (r ^ e) < 5 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have h1 : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have h2 : 4 * r ≤ 5 * (r - 1) := by omega
  have hmul : (r - 1) * (4 * σ 1 (r ^ e)) < (r - 1) * (5 * r ^ e) := by
    calc (r - 1) * (4 * σ 1 (r ^ e)) = 4 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 4 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = (4 * r) * r ^ e := by ring
      _ ≤ (5 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ h2
      _ = (r - 1) * (5 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem twentyfive_mul_phi3_le_31_n3 {r : ℕ} (hr5 : 5 ≤ r) :
    25 * (r ^ 2 + r + 1) ≤ 31 * r ^ 2 := by nlinarith

private theorem phi3_lt_two_mul_sq_n3 {r : ℕ} (hr3 : 3 ≤ r) :
    r ^ 2 + r + 1 < 2 * r ^ 2 := by nlinarith

private theorem sigma_prime_four_not_sq_n3 {r q : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) :
    σ 1 (r ^ 4) ≠ q ^ 2 := by
  intro heq
  rw [sigma_one_prime_four_n3 hr] at heq
  have h4q : (2 * q) ^ 2 = 4 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by
    calc (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      _ = 4 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by rw [← heq]
  have hlo : (2 * r ^ 2 + r) ^ 2 < (2 * q) ^ 2 := by nlinarith
  have hhi : (2 * q) ^ 2 < (2 * r ^ 2 + r + 1) ^ 2 := by nlinarith
  have h1 : 2 * r ^ 2 + r < 2 * q := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlo
  have h2 : 2 * q < 2 * r ^ 2 + r + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hhi
  omega

private theorem gcd_mul_eq_mul_gcd_of_coprime {h a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd h (a * b) = Nat.gcd h a * Nat.gcd h b := by
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right h (a * b))
    have hd₁_h : d₁ ∣ h := dvd_trans ⟨d₂, hmul.symm⟩ (Nat.gcd_dvd_left h (a * b))
    have hd₂_h : d₂ ∣ h := dvd_trans ⟨d₁, by rw [mul_comm d₂ d₁, hmul]⟩ (Nat.gcd_dvd_left h (a * b))
    rw [← hmul]
    exact mul_dvd_mul (Nat.dvd_gcd hd₁_h hd₁) (Nat.dvd_gcd hd₂_h hd₂)
  · have hcop_g : Nat.Coprime (Nat.gcd h a) (Nat.gcd h b) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right h a)).coprime_dvd_right (Nat.gcd_dvd_right h b)
    exact Nat.dvd_gcd
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left h a) (Nat.gcd_dvd_left h b))
      (mul_dvd_mul (Nat.gcd_dvd_right h a) (Nat.gcd_dvd_right h b))

private theorem prime_dvd_finset_prod {r : ℕ} (hr : r.Prime) {S : Finset ℕ} {f : ℕ → ℕ}
    (hdvd : r ∣ ∏ s ∈ S, f s) : ∃ s ∈ S, r ∣ f s := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hrb⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hrb⟩

private theorem q_dvd_h_contra_n3 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_n3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_n3 hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_n3 hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_n3 hq_prime, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k :=
    le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos)
  have hadd : q ^ 3 + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ 3 + ((q - 1) * k - 1) = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right (dvd_pow_self q (by decide))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hqh _)
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      have hsub1 : (q - 1) * k - 1 + 1 = (q - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q - 1 + 1 = q := by omega
      calc ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
        _ = (q - 1) * k + k := by rw [hsub1]
        _ = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have hp_lt_q : P.p < q := by
    have hquad_lt : q ^ 2 + q + 1 < (2 * q - 1) * q := by
      have h1 : (2 * q - 1) * q + q = 2 * q ^ 2 := by
        calc (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = 2 * q * q := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    by_contra hle
    have h1 : (2 * q - 1) * q ≤ k * P.p := Nat.mul_le_mul (by omega) (Nat.le_of_not_lt hle)
    omega
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh
    omega
  omega

/-- Master reduction for `9/16`: if `p ^ (8 * M) < C ^ M * n ^ M * K ^ (16 * M)`,
then `(radical n) ^ 16 < C * n ^ 9`. -/
private theorem rad_pow16_lt_of_p_pow_8M
    {n p m K C M : ℕ} (_hK_pos : 0 < K) (hM_pos : 0 < M)
    (hn1 : n = p * m ^ 2) (hrad_eq : radical n = p * radical m) (hK_eq : K * radical m = m)
    (hbound : p ^ (8 * M) < C ^ M * n ^ M * K ^ (16 * M)) :
    (radical n) ^ 16 < C * n ^ 9 := by
  have hid : K ^ 2 * (radical n) ^ 2 = p * n := by
    calc K ^ 2 * (radical n) ^ 2 = p * (p * (K * radical m) ^ 2) := by rw [hrad_eq]; ring
      _ = p * (p * m ^ 2) := by rw [hK_eq]
      _ = p * n := by rw [← hn1]
  have hpow := congrArg (fun x ↦ x ^ (8 * M)) hid
  have hlt : K ^ (16 * M) * ((radical n) ^ 16) ^ M < K ^ (16 * M) * (C * n ^ 9) ^ M := by
    calc K ^ (16 * M) * ((radical n) ^ 16) ^ M
        = (K ^ 2 * (radical n) ^ 2) ^ (8 * M) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
      _ = (p * n) ^ (8 * M) := hpow
      _ = p ^ (8 * M) * n ^ (8 * M) := mul_pow p n (8 * M)
      _ < (C ^ M * n ^ M * K ^ (16 * M)) * n ^ (8 * M) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · have h0 : 0 < C ^ M * 0 ^ M * K ^ (16 * M) := lt_of_le_of_lt (Nat.zero_le _) hbound
            rw [zero_pow hM_pos.ne', mul_zero, zero_mul] at h0
            omega
          · exact Nat.mul_lt_mul_of_pos_right hbound (pow_pos hn_pos _)
      _ = K ^ (16 * M) * (C * n ^ 9) ^ M := by
          rw [mul_pow, ← pow_mul]
          have h9 : n ^ M * n ^ (8 * M) = n ^ (9 * M) := by rw [← pow_add]; congr 1; omega
          calc C ^ M * n ^ M * K ^ (16 * M) * n ^ (8 * M)
              = K ^ (16 * M) * (C ^ M * (n ^ M * n ^ (8 * M))) := by ring
            _ = K ^ (16 * M) * (C ^ M * n ^ (9 * M)) := by rw [h9]
  have hpow_lt : ((radical n) ^ 16) ^ M < (C * n ^ 9) ^ M :=
    Nat.lt_of_mul_lt_mul_left hlt
  exact lt_of_pow_lt_pow_left₀ M (Nat.zero_le _) hpow_lt

/-! ### Section 2 — Universal `M₁ / M₂` Decoupling, `p < 2 * K ^ 4`, `7/12`, and Composite `2e+1 ≥ 15` Tier C -/

private structure M1M2Decomp {n : ℕ} (P : OddPerfectParams n) where
  S₁ : Finset ℕ
  S₂ : Finset ℕ
  M₁ : ℕ
  M₂ : ℕ
  K : ℕ
  h : ℕ
  h₁ : ℕ
  h₂ : ℕ
  hS₁_def : S₁ = P.m.primeFactors.filter (fun r ↦ P.m.factorization r = 1)
  hS₂_def : S₂ = P.m.primeFactors.filter (fun r ↦ 2 ≤ P.m.factorization r)
  hM₁_def : M₁ = ∏ r ∈ S₁, r
  hM₂_def : M₂ = ∏ r ∈ S₂, r ^ P.m.factorization r
  hK_def : K = P.m / radical P.m
  hh_def : h = P.s * P.v ^ 2
  hM₁_pos : 0 < M₁
  hM₂_pos : 0 < M₂
  hK_pos : 0 < K
  hh_pos : 0 < h
  hh₁_pos : 0 < h₁
  hh₂_pos : 0 < h₂
  hm_eq : P.m = M₁ * M₂
  hcop_M : Nat.Coprime M₁ M₂
  hK_eq : K * radical P.m = P.m
  hK_prod : K = ∏ r ∈ S₂, r ^ (P.m.factorization r - 1)
  hM₂_le_K2 : M₂ ≤ K ^ 2
  hh_eq : h = h₁ * h₂
  hh₁_dvd : h₁ ∣ M₁ ^ 2
  hh₂_dvd : h₂ ∣ M₂ ^ 2
  hcop_h : Nat.Coprime h₁ h₂
  hS₁_mod3 : ∀ r ∈ S₁, r.Prime ∧ 5 ≤ r ∧ r % 3 = 2
  hcop_σM₁_M₁ : Nat.Coprime (σ 1 (M₁ ^ 2)) M₁
  hσM₁_prod : σ 1 (M₁ ^ 2) = ∏ r ∈ S₁, (r ^ 2 + r + 1)
  hσM₂_prod : σ 1 (M₂ ^ 2) = ∏ r ∈ S₂, σ 1 (r ^ (2 * P.m.factorization r))
  hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M₁ ^ 2) * σ 1 (M₂ ^ 2)
  hM₁_fact : ∀ r : ℕ, M₁.factorization r = if r ∈ S₁ then 1 else 0
  hM₁_sq_le_σ : M₁ ^ 2 ≤ σ 1 (M₁ ^ 2)

private theorem build_m1m2_decomp {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hnot3 : ¬ (3 ∣ n)) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    Nonempty (M1M2Decomp P) := by
  have hm_pos : 0 < P.m := m_pos_n3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨_, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_n3 P hα1
  set S₁ : Finset ℕ := P.m.primeFactors.filter (fun r ↦ P.m.factorization r = 1)
  set S₂ : Finset ℕ := P.m.primeFactors.filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁ : ℕ := ∏ r ∈ S₁, r
  set M₂ : ℕ := ∏ r ∈ S₂, r ^ P.m.factorization r
  set K : ℕ := P.m / radical P.m
  set h : ℕ := P.s * P.v ^ 2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    omega
  have hunion : S₁ ∪ S₂ = P.m.primeFactors := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hge1 : 1 ≤ P.m.factorization r :=
        (hrp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hr)
      by_cases h1 : P.m.factorization r = 1
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, by omega⟩
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hm_eq : P.m = M₁ * M₂ := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization, ← hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2, pow_one]
  have hcop_M : Nat.Coprime M₁ M₂ := by
    refine Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun s hs ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hsp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1
    have hne : r ≠ s := fun heq ↦ Finset.disjoint_left.mp hdisj hr (heq ▸ hs)
    exact ((Nat.coprime_primes hrp hsp).mpr hne).pow_right _
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hK_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hK_eq; omega
    · exact hp
  have hK_prod : K = ∏ r ∈ S₂, r ^ (P.m.factorization r - 1) := by
    have hmul : (∏ r ∈ S₂, r ^ (P.m.factorization r - 1)) * radical P.m = K * radical P.m := by
      have hrad_split : radical P.m = (∏ r ∈ S₁, r) * (∏ r ∈ S₂, r) := by
        unfold radical
        rw [← hunion, Finset.prod_union hdisj]
      rw [hK_eq, hrad_split]
      conv_rhs => rw [hm_eq]
      have hS₂_id : (∏ r ∈ S₂, r ^ (P.m.factorization r - 1)) * (∏ r ∈ S₂, r) = M₂ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hge2 := (Finset.mem_filter.mp hr).2
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc (∏ r ∈ S₂, r ^ (P.m.factorization r - 1)) * ((∏ r ∈ S₁, r) * (∏ r ∈ S₂, r))
          = (∏ r ∈ S₁, r) * ((∏ r ∈ S₂, r ^ (P.m.factorization r - 1)) * (∏ r ∈ S₂, r)) := by ring
        _ = M₁ * M₂ := by rw [hS₂_id]
    exact (Nat.eq_of_mul_eq_mul_right hrad_pos hmul).symm
  have hM₂_le_K2 : M₂ ≤ K ^ 2 := by
    rw [hK_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hge2 := (Finset.mem_filter.mp hr).2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hrp.pos (by omega)
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  set h₁ : ℕ := Nat.gcd h (M₁ ^ 2)
  set h₂ : ℕ := Nat.gcd h (M₂ ^ 2)
  have hh_dvd_m2 : h ∣ M₁ ^ 2 * M₂ ^ 2 := by
    rw [← mul_pow, ← hm_eq, hm2_eq]; exact dvd_mul_right h P.index
  have hh_eq : h = h₁ * h₂ := by
    have h1 : Nat.gcd h (M₁ ^ 2 * M₂ ^ 2) = h := Nat.gcd_eq_left hh_dvd_m2
    rw [← h1]
    exact gcd_mul_eq_mul_gcd_of_coprime (hcop_M.pow 2 2)
  have hh₁_pos : 0 < h₁ := by
    rcases Nat.eq_zero_or_pos h₁ with h0 | hp
    · rw [h0, zero_mul] at hh_eq; omega
    · exact hp
  have hh₂_pos : 0 < h₂ := by
    rcases Nat.eq_zero_or_pos h₂ with h0 | hp
    · rw [h0, mul_zero] at hh_eq; omega
    · exact hp
  have hh₁_dvd : h₁ ∣ M₁ ^ 2 := Nat.gcd_dvd_right h (M₁ ^ 2)
  have hh₂_dvd : h₂ ∣ M₂ ^ 2 := Nat.gcd_dvd_right h (M₂ ^ 2)
  have hcop_h : Nat.Coprime h₁ h₂ := (hcop_M.pow 2 2).coprime_dvd_left hh₁_dvd |>.coprime_dvd_right hh₂_dvd
  have hS₁_mod3 : ∀ r ∈ S₁, r.Prime ∧ 5 ≤ r ∧ r % 3 = 2 := by
    intro r hr
    have hrm := (Finset.mem_filter.mp hr).1
    have hr1 := (Finset.mem_filter.mp hr).2
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hr5 := ge_five_of_mem_m_not3 hodd hnot3 P hrm
    refine ⟨hrp, hr5, ?_⟩
    have hne0 : r % 3 ≠ 0 := by
      intro h0
      have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r
      omega
    have hne1 : r % 3 ≠ 1 := by
      intro h1
      have h3_dvd_phi : 3 ∣ r ^ 2 + r + 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        rw [Nat.add_mod, Nat.add_mod (r ^ 2), Nat.pow_mod, h1]
      have hσ_dvd : σ 1 (r ^ 2) ∣ σ 1 (P.m ^ 2) := by
        have hr_pow : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hrm) 2
        have hcop_rest : Nat.Coprime (r ^ 2) (P.m ^ 2 / r ^ 2) := by
          have hfact_r : (P.m ^ 2).factorization r = 2 := by
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hr1]
          have hndvd : ¬ (r ∣ P.m ^ 2 / r ^ 2) := by
            intro hd
            have h3 : r ^ 3 ∣ P.m ^ 2 := by
              have := mul_dvd_mul_left (r ^ 2) hd
              rw [Nat.mul_div_cancel' hr_pow] at this
              simpa only [pow_succ] using this
            have := (hrp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)).mp h3
            omega
          exact (hrp.coprime_iff_not_dvd.mpr hndvd).pow_left 2
        have hmul_eq : r ^ 2 * (P.m ^ 2 / r ^ 2) = P.m ^ 2 := Nat.mul_div_cancel' hr_pow
        rw [← hmul_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_rest]
        exact dvd_mul_right _ _
      have h3_dvd_2n : 3 ∣ 2 * n := by
        have hσn : σ 1 n = 2 * n := by
          rw [sigma_one_apply]
          exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
        have hσm_dvd_σn : σ 1 (P.m ^ 2) ∣ σ 1 n := by
          conv_rhs => rw [P.hn_eq]
          rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow P.α 2)]
          exact dvd_mul_left _ _
        rw [hσn] at hσm_dvd_σn
        exact dvd_trans h3_dvd_phi (dvd_trans (sigma_one_prime_sq_n3 hrp ▸ hσ_dvd) hσm_dvd_σn)
      exact hnot3 ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ (3 ∣ 2))).dvd_of_dvd_mul_left h3_dvd_2n)
    omega
  have hM₁_fact : ∀ r : ℕ, M₁.factorization r = if r ∈ S₁ then 1 else 0 := by
    intro r
    dsimp only [M₁]
    rw [Nat.factorization_prod_apply fun s hs ↦ (hS₁_mod3 s hs).1.ne_zero]
    have hsum : ∑ s ∈ S₁, s.factorization r = ∑ s ∈ S₁, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(hS₁_mod3 s hs).1.factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hM₁_pf : M₁.primeFactors = S₁ := by
    ext r
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hM₁_fact r]
    split_ifs with hr <;> simp [hr]
  have hM₂_fact : ∀ r ∈ S₂, M₂.factorization r = P.m.factorization r := by
    intro r hr
    have h1 : P.m.factorization r = M₁.factorization r + M₂.factorization r := by
      rw [hm_eq, Nat.factorization_mul hM₁_pos.ne' hM₂_pos.ne', add_apply]
    have h0 : M₁.factorization r = 0 := by
      rw [hM₁_fact r]
      have hnot : r ∉ S₁ := fun h ↦ Finset.disjoint_left.mp hdisj h hr
      simp only [hnot, ↓reduceIte]
    omega
  have hM₂_pf : M₂.primeFactors = S₂ := by
    ext r
    constructor
    · intro hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hdvd : r ∣ M₂ := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨s, hs, hrs⟩ := prime_dvd_finset_prod hrp hdvd
      have hsp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1
      have heq := (Nat.prime_dvd_prime_iff_eq hrp hsp).mp (hrp.dvd_of_dvd_pow hrs)
      exact heq ▸ hs
    · intro hr
      have hrm := (Finset.mem_filter.mp hr).1
      have hge2 := (Finset.mem_filter.mp hr).2
      have hrp := Nat.prime_of_mem_primeFactors hrm
      refine Nat.mem_primeFactors.mpr ⟨hrp, ?_, hM₂_pos.ne'⟩
      exact dvd_trans (dvd_pow_self r (by omega)) (Finset.dvd_prod_of_mem _ hr)
  have hσM₁_prod : σ 1 (M₁ ^ 2) = ∏ r ∈ S₁, (r ^ 2 + r + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hM₁_pos.ne'), Nat.primeFactors_pow M₁ (by decide),
      hM₁_pf]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hM₁_fact r]
    simp only [hr, ↓reduceIte, mul_one]
    exact sigma_one_prime_sq_n3 (hS₁_mod3 r hr).1
  have hσM₂_prod : σ 1 (M₂ ^ 2) = ∏ r ∈ S₂, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hM₂_pos.ne'), Nat.primeFactors_pow M₂ (by decide),
      hM₂_pf]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hM₂_fact r hr]
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M₁ ^ 2) * σ 1 (M₂ ^ 2) := by
    rw [hm_eq, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop_M.pow 2 2)
  have hcop_σM₁_M₁ : Nat.Coprime (σ 1 (M₁ ^ 2)) M₁ := by
    rw [hσM₁_prod]
    refine Nat.Coprime.prod_left fun y _ ↦ Nat.Coprime.prod_right fun x hx ↦ ?_
    obtain ⟨hxp, _, hx3⟩ := hS₁_mod3 x hx
    exact (hxp.coprime_iff_not_dvd.mpr (prime_mod_three_eq_two_not_dvd_phi3 hxp hx3)).symm
  have hM₁_sq_le_σ : M₁ ^ 2 ≤ σ 1 (M₁ ^ 2) := by
    rw [hσM₁_prod, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun r _ ↦ by nlinarith
  exact ⟨{
    S₁ := S₁, S₂ := S₂, M₁ := M₁, M₂ := M₂, K := K, h := h, h₁ := h₁, h₂ := h₂
    hS₁_def := rfl, hS₂_def := rfl, hM₁_def := rfl, hM₂_def := rfl, hK_def := rfl, hh_def := rfl
    hM₁_pos := hM₁_pos, hM₂_pos := hM₂_pos, hK_pos := hK_pos, hh_pos := hh_pos
    hh₁_pos := hh₁_pos, hh₂_pos := hh₂_pos, hm_eq := hm_eq, hcop_M := hcop_M
    hK_eq := hK_eq, hK_prod := hK_prod, hM₂_le_K2 := hM₂_le_K2, hh_eq := hh_eq
    hh₁_dvd := hh₁_dvd, hh₂_dvd := hh₂_dvd, hcop_h := hcop_h, hS₁_mod3 := hS₁_mod3
    hcop_σM₁_M₁ := hcop_σM₁_M₁, hσM₁_prod := hσM₁_prod, hσM₂_prod := hσM₂_prod
    hσ_mul := hσ_mul, hM₁_fact := hM₁_fact, hM₁_sq_le_σ := hM₁_sq_le_σ
  }⟩

/-- Splitting `S₂` into a subset `T ⊆ S₂` and its complement `S₂ \ T` yields `M₂ = B * W`,
`K = KB * KW`, `W ≤ KW ^ 2`, and `h₂ = h₂B * h₂W` with `h₂B ∣ B ^ 2`, `h₂W ∣ W ^ 2`. -/
private theorem split_M2_subset {n : ℕ} {P : OddPerfectParams n} (D : M1M2Decomp P)
    (T : Finset ℕ) (hT : T ⊆ D.S₂) :
    let B := ∏ x ∈ T, x ^ P.m.factorization x
    let W := ∏ x ∈ D.S₂ \ T, x ^ P.m.factorization x
    let KB := ∏ x ∈ T, x ^ (P.m.factorization x - 1)
    let KW := ∏ x ∈ D.S₂ \ T, x ^ (P.m.factorization x - 1)
    let h₂B := Nat.gcd D.h₂ (B ^ 2)
    let h₂W := Nat.gcd D.h₂ (W ^ 2)
    0 < B ∧ 0 < W ∧ 0 < KB ∧ 0 < KW ∧ 0 < h₂B ∧ 0 < h₂W ∧
    D.M₂ = B * W ∧ D.K = KB * KW ∧ Nat.Coprime B W ∧
    W ≤ KW ^ 2 ∧ D.h₂ = h₂B * h₂W ∧ h₂B ∣ B ^ 2 ∧ h₂W ∣ W ^ 2 ∧ h₂W ≤ W ^ 2 := by
  intro B W KB KW h₂B h₂W
  have hunion : T ∪ (D.S₂ \ T) = D.S₂ := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (D.S₂ \ T) := disjoint_sdiff_self_right
  have hS₂_prime : ∀ x ∈ D.S₂, x.Prime ∧ 2 ≤ P.m.factorization x := fun x hx ↦ by
    rw [D.hS₂_def] at hx
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hB_pos : 0 < B := Finset.prod_pos fun x hx ↦ pow_pos (hS₂_prime x (hT hx)).1.pos _
  have hW_pos : 0 < W := Finset.prod_pos fun x hx ↦
    pow_pos (hS₂_prime x (Finset.mem_sdiff.mp hx).1).1.pos _
  have hKB_pos : 0 < KB := Finset.prod_pos fun x hx ↦ pow_pos (hS₂_prime x (hT hx)).1.pos _
  have hKW_pos : 0 < KW := Finset.prod_pos fun x hx ↦
    pow_pos (hS₂_prime x (Finset.mem_sdiff.mp hx).1).1.pos _
  have hM₂_eq : D.M₂ = B * W := by
    rw [D.hM₂_def, ← hunion, Finset.prod_union hdisj]
  have hK_eq : D.K = KB * KW := by
    rw [D.hK_prod, ← hunion, Finset.prod_union hdisj]
  have hcop_BW : Nat.Coprime B W := by
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hxp := (hS₂_prime x (hT hx)).1
    have hyp := (hS₂_prime y (Finset.mem_sdiff.mp hy).1).1
    have hne : x ≠ y := fun heq ↦ Finset.disjoint_left.mp hdisj hx (heq ▸ hy)
    exact ((Nat.coprime_primes hxp hyp).mpr hne).pow _ _
  have hW_le : W ≤ KW ^ 2 := by
    dsimp only [W, KW]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun x hx ↦ ?_
    obtain ⟨hxp, hge2⟩ := hS₂_prime x (Finset.mem_sdiff.mp hx).1
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hxp.pos (by omega)
  have hh₂_dvd_BW : D.h₂ ∣ B ^ 2 * W ^ 2 := by
    rw [← mul_pow, ← hM₂_eq]; exact D.hh₂_dvd
  have hh₂_eq : D.h₂ = h₂B * h₂W := by
    have h1 : Nat.gcd D.h₂ (B ^ 2 * W ^ 2) = D.h₂ := Nat.gcd_eq_left hh₂_dvd_BW
    rw [← h1]
    exact gcd_mul_eq_mul_gcd_of_coprime (hcop_BW.pow 2 2)
  have hh₂B_pos : 0 < h₂B := by
    rcases Nat.eq_zero_or_pos h₂B with h0 | hp
    · rw [h0, zero_mul] at hh₂_eq; have := D.hh₂_pos; omega
    · exact hp
  have hh₂W_pos : 0 < h₂W := by
    rcases Nat.eq_zero_or_pos h₂W with h0 | hp
    · rw [h0, mul_zero] at hh₂_eq; have := D.hh₂_pos; omega
    · exact hp
  have hh₂B_dvd : h₂B ∣ B ^ 2 := Nat.gcd_dvd_right D.h₂ (B ^ 2)
  have hh₂W_dvd : h₂W ∣ W ^ 2 := Nat.gcd_dvd_right D.h₂ (W ^ 2)
  exact ⟨hB_pos, hW_pos, hKB_pos, hKW_pos, hh₂B_pos, hh₂W_pos, hM₂_eq, hK_eq, hcop_BW,
    hW_le, hh₂_eq, hh₂B_dvd, hh₂W_dvd, Nat.le_of_dvd (pow_pos hW_pos 2) hh₂W_dvd⟩

/-- In `H1` (`q ∈ S₂`), `σ(M₁²) * h₂ ∣ M₂²` and `M₁² * h₂ ≤ M₂²`. -/
private theorem h1_sigma_M1_mul_h2_dvd {n : ℕ} {P : OddPerfectParams n} (hα1 : P.α = 1)
    (D : M1M2Decomp P) {q : ℕ} (hq : q ∈ D.S₂)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    σ 1 (D.M₁ ^ 2) * D.h₂ ∣ D.M₂ ^ 2 ∧ D.M₁ ^ 2 * D.h₂ ≤ D.M₂ ^ 2 := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_n3 P hα1
  have hp_dvd_σM₂ : P.p ∣ σ 1 (D.M₂ ^ 2) := by
    rw [D.hσM₂_prod]
    exact dvd_trans hp_dvd (Finset.dvd_prod_of_mem _ hq)
  obtain ⟨D₂, hD₂⟩ := hp_dvd_σM₂
  obtain ⟨U₁, hU₁⟩ := D.hh₁_dvd
  obtain ⟨U₂, hU₂⟩ := D.hh₂_dvd
  have hmain : σ 1 (D.M₁ ^ 2) * D₂ = U₁ * U₂ := by
    have hmul : P.p * (D.h₁ * D.h₂) * (σ 1 (D.M₁ ^ 2) * D₂) = P.p * (D.h₁ * D.h₂) * (U₁ * U₂) := by
      calc P.p * (D.h₁ * D.h₂) * (σ 1 (D.M₁ ^ 2) * D₂)
          = (D.h₁ * D.h₂) * (σ 1 (D.M₁ ^ 2) * (P.p * D₂)) := by ring
        _ = D.h * σ 1 (P.m ^ 2) := by rw [← hD₂, ← D.hσ_mul, ← D.hh_eq]
        _ = P.p * (D.h * P.index) := by rw [hσm_eq]; ring
        _ = P.p * P.m ^ 2 := by rw [D.hh_def, ← hm2_eq]
        _ = P.p * ((D.h₁ * U₁) * (D.h₂ * U₂)) := by rw [← hU₁, ← hU₂, D.hm_eq, mul_pow]
        _ = P.p * (D.h₁ * D.h₂) * (U₁ * U₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos P.hp_prime.pos (Nat.mul_pos D.hh₁_pos D.hh₂_pos)) hmul
  have hcop_U₁ : Nat.Coprime (σ 1 (D.M₁ ^ 2)) U₁ :=
    (D.hcop_σM₁_M₁.pow_right 2).coprime_dvd_right ⟨D.h₁, by rw [hU₁, mul_comm]⟩
  have hσ_dvd_U₂ : σ 1 (D.M₁ ^ 2) ∣ U₂ := hcop_U₁.dvd_of_dvd_mul_left ⟨D₂, hmain.symm⟩
  have hdvd : σ 1 (D.M₁ ^ 2) * D.h₂ ∣ D.M₂ ^ 2 := by
    rw [hU₂, mul_comm D.h₂ U₂]
    exact mul_dvd_mul_right hσ_dvd_U₂ D.h₂
  have hle : D.M₁ ^ 2 * D.h₂ ≤ D.M₂ ^ 2 :=
    le_trans (Nat.mul_le_mul_right D.h₂ D.hM₁_sq_le_σ) (Nat.le_of_dvd (pow_pos D.hM₂_pos 2) hdvd)
  exact ⟨hdvd, hle⟩

/-- In `H2` (`q ∈ S₁`), `q ∤ h`, `q^2 * h₁ ≤ M₁²`, `M₁² * h₂ ≤ q^2 * M₂²`, and `q^2 ∣ σ(M₂²)`. -/
private theorem h2_decoupling_bounds {n : ℕ} (hodd : Odd n) {P : OddPerfectParams n} (hα1 : P.α = 1)
    (D : M1M2Decomp P) {q : ℕ} (hq : q ∈ D.S₁)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    ¬ (q ∣ D.h) ∧ q ^ 2 * D.h₁ ≤ D.M₁ ^ 2 ∧
    D.M₁ ^ 2 * D.h₂ ≤ q ^ 2 * D.M₂ ^ 2 ∧ q ^ 2 ∣ σ 1 (D.M₂ ^ 2) := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_n3 P hα1
  have hq_m : q ∈ P.m.primeFactors := by rw [D.hS₁_def] at hq; exact (Finset.mem_filter.mp hq).1
  have hqe1 : P.m.factorization q = 1 := by rw [D.hS₁_def] at hq; exact (Finset.mem_filter.mp hq).2
  have hq_prime : q.Prime := (D.hS₁_mod3 q hq).1
  have hq_ndvd_h : ¬ (q ∣ D.h) := fun hqh ↦
    q_dvd_h_contra_n3 hodd P hα1 hq_m hqe1 hp_dvd (D.hh_def ▸ hqh)
  have hq_ndvd_h₁ : ¬ (q ∣ D.h₁) := fun h ↦ hq_ndvd_h (D.hh_eq ▸ dvd_mul_of_dvd_left h D.h₂)
  set M₁' : ℕ := ∏ r ∈ D.S₁.erase q, r
  have hM₁_eq : D.M₁ = q * M₁' := by
    rw [D.hM₁_def]; exact (Finset.mul_prod_erase D.S₁ (fun r ↦ r) hq).symm
  have hM₁'_pos : 0 < M₁' := Finset.prod_pos fun r hr ↦
    (D.hS₁_mod3 r (Finset.mem_of_mem_erase hr)).1.pos
  have hcop_q_M₁' : Nat.Coprime q M₁' := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    exact (Nat.coprime_primes hq_prime (D.hS₁_mod3 r (Finset.mem_of_mem_erase hr)).1).mpr
      (Finset.mem_erase.mp hr).1.symm
  have hh₁_dvd_M₁' : D.h₁ ∣ M₁' ^ 2 := by
    have hcop_q2_h₁ : Nat.Coprime (q ^ 2) D.h₁ := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h₁).pow_left 2
    have h1 : D.h₁ ∣ q ^ 2 * M₁' ^ 2 := by rw [← mul_pow, ← hM₁_eq]; exact D.hh₁_dvd
    exact hcop_q2_h₁.symm.dvd_of_dvd_mul_left h1
  have hq2h₁_le : q ^ 2 * D.h₁ ≤ D.M₁ ^ 2 := by
    rw [hM₁_eq, mul_pow]
    exact Nat.mul_le_mul_left (q ^ 2) (Nat.le_of_dvd (pow_pos hM₁'_pos 2) hh₁_dvd_M₁')
  have hσM₁_eq : σ 1 (D.M₁ ^ 2) = (q ^ 2 + q + 1) * ∏ r ∈ D.S₁.erase q, (r ^ 2 + r + 1) := by
    rw [D.hσM₁_prod]
    exact (Finset.mul_prod_erase D.S₁ (fun r ↦ r ^ 2 + r + 1) hq).symm
  set Sprod' : ℕ := ∏ r ∈ D.S₁.erase q, (r ^ 2 + r + 1)
  have hM₁'_sq_le : M₁' ^ 2 ≤ Sprod' := by
    dsimp only [M₁', Sprod']
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun r _ ↦ by nlinarith
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [hqe1, mul_one, sigma_one_prime_sq_n3 hq_prime] at hp_dvd
  obtain ⟨k, hk⟩ := hp_dvd_quad
  obtain ⟨U₁', hU₁'⟩ := hh₁_dvd_M₁'
  obtain ⟨U₂, hU₂⟩ := D.hh₂_dvd
  have hmain : k * Sprod' * σ 1 (D.M₂ ^ 2) = q ^ 2 * U₁' * U₂ := by
    have hmul : P.p * (D.h₁ * D.h₂) * (k * Sprod' * σ 1 (D.M₂ ^ 2)) =
        P.p * (D.h₁ * D.h₂) * (q ^ 2 * U₁' * U₂) := by
      calc P.p * (D.h₁ * D.h₂) * (k * Sprod' * σ 1 (D.M₂ ^ 2))
          = (D.h₁ * D.h₂) * (((P.p * k) * Sprod') * σ 1 (D.M₂ ^ 2)) := by ring
        _ = D.h * σ 1 (P.m ^ 2) := by rw [← hk, ← hσM₁_eq, ← D.hσ_mul, ← D.hh_eq]
        _ = P.p * (D.h * P.index) := by rw [hσm_eq]; ring
        _ = P.p * P.m ^ 2 := by rw [D.hh_def, ← hm2_eq]
        _ = P.p * ((q ^ 2 * (D.h₁ * U₁')) * (D.h₂ * U₂)) := by
            rw [← hU₁', ← hU₂, D.hm_eq, hM₁_eq]; ring
        _ = P.p * (D.h₁ * D.h₂) * (q ^ 2 * U₁' * U₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos P.hp_prime.pos (Nat.mul_pos D.hh₁_pos D.hh₂_pos)) hmul
  have hcop_Sprod'_M₁ : Nat.Coprime Sprod' D.M₁ :=
    D.hcop_σM₁_M₁.coprime_dvd_left ⟨q ^ 2 + q + 1, by rw [hσM₁_eq, mul_comm]⟩
  have hcop_Sprod'_qU : Nat.Coprime Sprod' (q ^ 2 * U₁') := by
    have hqU_dvd : q ^ 2 * U₁' ∣ D.M₁ ^ 2 := by
      rw [hM₁_eq, mul_pow, hU₁']; exact ⟨D.h₁, by ring⟩
    exact (hcop_Sprod'_M₁.pow_right 2).coprime_dvd_right hqU_dvd
  have hSprod'_dvd_U₂ : Sprod' ∣ U₂ := hcop_Sprod'_qU.dvd_of_dvd_mul_left ⟨k * σ 1 (D.M₂ ^ 2), by
    rw [← hmain]; ring⟩
  have hM₁_h₂_le : D.M₁ ^ 2 * D.h₂ ≤ q ^ 2 * D.M₂ ^ 2 := by
    have hU₂_pos : 0 < U₂ := by
      rcases Nat.eq_zero_or_pos U₂ with h0 | hp
      · rw [h0, mul_zero] at hU₂; have := pow_pos D.hM₂_pos 2; omega
      · exact hp
    have h1 : M₁' ^ 2 * D.h₂ ≤ D.M₂ ^ 2 := by
      rw [hU₂, mul_comm D.h₂ U₂]
      exact Nat.mul_le_mul_right D.h₂ (le_trans hM₁'_sq_le (Nat.le_of_dvd hU₂_pos hSprod'_dvd_U₂))
    rw [hM₁_eq, mul_pow]
    calc q ^ 2 * M₁' ^ 2 * D.h₂ = q ^ 2 * (M₁' ^ 2 * D.h₂) := by ring
      _ ≤ q ^ 2 * D.M₂ ^ 2 := Nat.mul_le_mul_left (q ^ 2) h1
  have hcop_q_k : Nat.Coprime q k := by
    have hcop_quad : Nat.Coprime q (q ^ 2 + q + 1) := by
      rw [← sigma_one_prime_sq_n3 hq_prime]
      exact coprime_prime_sigma_one_prime_pow hq_prime 2
    exact hcop_quad.coprime_dvd_right ⟨P.p, by rw [hk, mul_comm]⟩
  have hcop_q_Sprod' : Nat.Coprime q Sprod' :=
    (hcop_Sprod'_M₁.coprime_dvd_right ⟨M₁', hM₁_eq⟩).symm
  have hq2_dvd_σM₂ : q ^ 2 ∣ σ 1 (D.M₂ ^ 2) := by
    have hcop_q2 : Nat.Coprime (q ^ 2) (k * Sprod') := (hcop_q_k.mul_right hcop_q_Sprod').pow_left 2
    exact hcop_q2.dvd_of_dvd_mul_left ⟨U₁' * U₂, by rw [hmain]; ring⟩
  exact ⟨hq_ndvd_h, hq2h₁_le, hM₁_h₂_le, hq2_dvd_σM₂⟩

/-- **[Headline Theorem 1 — Universal `3 ∤ N` Euler-Prime / `K` Decoupling]**:
For every odd perfect number `n = p * m^2` (`α = 1`) with `¬ (3 ∣ n)`, we have unconditionally
`p < 2 * (m / radical m) ^ 4`. -/
theorem odd_perfect_not_three_dvd_euler_prime_lt_two_mul_K_pow_four
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (hp : p.Prime) (hcop : Nat.Coprime p m) (_hp4 : p % 4 = 1) (hn : n = p * m ^ 2) :
    p < 2 * (m / radical m) ^ 4 := by
  obtain ⟨P, hPp, hα1, hPm⟩ := params_unique_alpha_one_n3 hodd hperf hp hcop hn
  subst hPp
  obtain ⟨D⟩ := build_m1m2_decomp hodd hperf hnot3 P hα1
  obtain ⟨q, hq_mem, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  rw [← hPm, ← D.hK_def]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq5 : 5 ≤ q := ge_five_of_mem_m_not3 hodd hnot3 P hq_mem
  have hqe1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization (m_pos_n3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  by_cases hq_e2 : 2 ≤ P.m.factorization q
  · have hqS₂ : q ∈ D.S₂ := by rw [D.hS₂_def]; exact Finset.mem_filter.mpr ⟨hq_mem, hq_e2⟩
    have hp_lt_σ : P.p < 2 * q ^ (2 * P.m.factorization q) :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hq_prime) hp_dvd)
        (sigma_prime_pow_lt_two_mul_n3 hq_prime (by omega) _)
    have hqK : q ^ (P.m.factorization q - 1) ≤ D.K := by
      rw [D.hK_prod]
      exact Nat.le_of_dvd (D.hK_prod ▸ D.hK_pos) (Finset.dvd_prod_of_mem _ hqS₂)
    have hexp : 2 * P.m.factorization q ≤ 4 * (P.m.factorization q - 1) := by omega
    calc P.p < 2 * q ^ (2 * P.m.factorization q) := hp_lt_σ
      _ ≤ 2 * q ^ (4 * (P.m.factorization q - 1)) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq_prime.pos hexp)
      _ = 2 * (q ^ (P.m.factorization q - 1)) ^ 4 := by rw [mul_comm 4, pow_mul]
      _ ≤ 2 * D.K ^ 4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqK 4)
  · have hqe_eq1 : P.m.factorization q = 1 := by omega
    have hqS₁ : q ∈ D.S₁ := by rw [D.hS₁_def]; exact Finset.mem_filter.mpr ⟨hq_mem, hqe_eq1⟩
    obtain ⟨_, hq2h₁, hM₁h₂, _⟩ := h2_decoupling_bounds hodd hα1 D hqS₁ hp_dvd
    obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
    have hh_le : D.h ≤ D.M₂ ^ 2 := by
      have hmul : (q ^ 2 * D.M₁ ^ 2) * D.h ≤ (q ^ 2 * D.M₁ ^ 2) * D.M₂ ^ 2 := by
        calc (q ^ 2 * D.M₁ ^ 2) * D.h = (q ^ 2 * D.h₁) * (D.M₁ ^ 2 * D.h₂) := by rw [D.hh_eq]; ring
          _ ≤ D.M₁ ^ 2 * (q ^ 2 * D.M₂ ^ 2) := Nat.mul_le_mul hq2h₁ hM₁h₂
          _ = (q ^ 2 * D.M₁ ^ 2) * D.M₂ ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos D.hM₁_pos 2))
    have hM₂_sq_le : D.M₂ ^ 2 ≤ D.K ^ 4 := by
      calc D.M₂ ^ 2 ≤ (D.K ^ 2) ^ 2 := Nat.pow_le_pow_left D.hM₂_le_K2 2
        _ = D.K ^ 4 := by ring
    have hp1' : P.p + 1 = 2 * D.h := D.hh_def ▸ hp1
    omega

/-- **[Headline Theorem 2 — 5-Line Unconditional `7/12` Bound for `3 ∤ N`]**:
Every odd perfect number `n` with `¬ (3 ∣ n)` satisfies `(radical n) ^ 12 < 24 * n ^ 7`. -/
theorem odd_perfect_not_three_dvd_radical_pow_twelve_lt_24_mul_pow_seven
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    (radical n) ^ 12 < 24 * n ^ 7 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  by_cases hα5 : 5 ≤ P.α
  · have hrad2 := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5 |>.1
    have hrad_pos : 0 < radical n := (radical_dvd_self hn_pos.ne').2
    have hlt2 : (radical n) ^ 2 < n := by
      have : 1 * (radical n) ^ 2 < 968877 * (radical n) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hrad_pos 2)
      omega
    calc (radical n) ^ 12 = ((radical n) ^ 2) ^ 6 := by ring
      _ < n ^ 6 := Nat.pow_lt_pow_left hlt2 (by decide)
      _ ≤ n ^ 7 := Nat.pow_le_pow_right hn_pos (by decide)
      _ ≤ 24 * n ^ 7 := Nat.le_mul_of_pos_left _ (by decide)
  · have hα1 : P.α = 1 := by have := P.hα4; omega
    obtain ⟨hn1, _, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
    have hp_lt_2K4 : P.p < 2 * (P.m / radical P.m) ^ 4 :=
      odd_perfect_not_three_dvd_euler_prime_lt_two_mul_K_pow_four n P.p P.m hodd hperf hnot3
        P.hp_prime P.hcop P.hp4 hn1
    set K := P.m / radical P.m
    have hK_eq : K * radical P.m = P.m :=
      Nat.div_mul_cancel (radical_dvd_self (m_pos_n3 P).ne').1
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hp
      · rw [h0, zero_mul] at hK_eq; have := m_pos_n3 P; omega
      · exact hp
    have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hK2rad2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
      calc K ^ 2 * (radical n) ^ 2 = P.p * (P.p * (K * radical P.m) ^ 2) := by rw [hrad_eq]; ring
        _ = P.p * (P.p * P.m ^ 2) := by rw [hK_eq]
        _ = P.p * n := by rw [← hn1]
    have hrad4 : (radical n) ^ 4 < 2 * P.p * n ^ 2 := by
      have hmul : K ^ 4 * (radical n) ^ 4 < K ^ 4 * (2 * P.p * n ^ 2) := by
        calc K ^ 4 * (radical n) ^ 4 = (K ^ 2 * (radical n) ^ 2) ^ 2 := by ring
          _ = (P.p * n) ^ 2 := by rw [hK2rad2]
          _ = P.p * (P.p * n ^ 2) := by ring
          _ < (2 * K ^ 4) * (P.p * n ^ 2) :=
              Nat.mul_lt_mul_of_pos_right hp_lt_2K4 (Nat.mul_pos P.hp_prime.pos (pow_pos hn_pos 2))
          _ = K ^ 4 * (2 * P.p * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp_mem : P.p ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self P.p P.m.primeFactors
    have hp3 : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem
    calc (radical n) ^ 12 = ((radical n) ^ 4) ^ 3 := by ring
      _ < (2 * P.p * n ^ 2) ^ 3 := Nat.pow_lt_pow_left hrad4 (by decide)
      _ = 8 * P.p ^ 3 * n ^ 6 := by ring
      _ < 8 * (3 * n) * n ^ 6 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hn_pos 6)
      _ = 24 * n ^ 7 := by ring

-- Note: `odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp` (exact Tier C `(radical n)^2 < n`
-- for composite `2 * e + 1 ≥ 15`) is exported directly via `public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes`.

/-! ### Section 3 — Phase 2B 4-Line Mod-`r` Resultants, `t ≥ 1` Lemmas, `Φ₅` Resultants, & `f_q ≥ 1` -/

/-- **[Phase 2B — `H2-2a` 4-Line Mod-`r` Resultant]**:
For prime `r ≥ 5`, prime `q ≥ 5`, `q^2 + q + 1 = k * p`, `A₂ * q^2 = σ(r^4)`, and `r^a ∣ p + 1`
(`1 ≤ a ≤ 4`), we have:
1. `(r^a : ℤ) ∣ (((r - 1) * A₂ * (k + 1) - 1) ^ 2 + (r - 1) * A₂)`
2. `p ^ 2 < 32 * r ^ 7` (hence `p ^ 2 ≤ 48 * r ^ 7`). -/
theorem not3_H22a_mod_r_resultant
    {p q r k A₂ a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hA₂1 : 1 ≤ A₂) (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hk : q ^ 2 + q + 1 = k * p) (hA₂ : A₂ * q ^ 2 = σ 1 (r ^ 4)) (hra : r ^ a ∣ p + 1) :
    ((r : ℤ) ^ a ∣ ((((r : ℤ) - 1) * (A₂ : ℤ) * ((k : ℤ) + 1) - 1) ^ 2 + ((r : ℤ) - 1) * (A₂ : ℤ))) ∧
    p ^ 2 < 32 * r ^ 7 ∧ p ^ 2 ≤ 48 * r ^ 7 := by
  set X : ℤ := ((r : ℤ) - 1) * (A₂ : ℤ)
  have hQ1 : (r : ℤ) ^ a ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have h1 : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [h1]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hra) (k : ℤ)
  have hXq2 : (r : ℤ) ^ a ∣ X * (q : ℤ) ^ 2 + 1 := by
    have hgeom : 1 + (r - 1) * (A₂ * q ^ 2) = r ^ 5 := by
      have h := one_add_pred_mul_sigma_one_prime_pow hr 4
      rwa [← hA₂] at h
    have hgeomZ : X * (q : ℤ) ^ 2 + 1 = (r : ℤ) ^ 5 := by
      have hz : (1 : ℤ) + ((r : ℤ) - 1) * ((A₂ : ℤ) * (q : ℤ) ^ 2) = (r : ℤ) ^ 5 := by
        have h1 : (r - 1 : ℕ) = (r : ℤ) - 1 := Nat.cast_sub hr.one_le
        have hcast : (1 + (r - 1) * (A₂ * q ^ 2) : ℕ) = (r ^ 5 : ℕ) := hgeom
        have := congrArg (Nat.cast (R := ℤ)) hcast
        push_cast at this
        rw [Nat.cast_sub hr.one_le] at this
        simpa only [Nat.cast_one] using this
      dsimp only [X]; linarith
    rw [hgeomZ]
    exact pow_dvd_pow (r : ℤ) (by omega : a ≤ 5)
  have hLin : (r : ℤ) ^ a ∣ X * (q : ℤ) + (X * ((k : ℤ) + 1) - 1) := by
    have hid : X * (q : ℤ) + (X * ((k : ℤ) + 1) - 1) =
        X * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) - (X * (q : ℤ) ^ 2 + 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hQ1 X) hXq2
  have hRes : (r : ℤ) ^ a ∣ (X * ((k : ℤ) + 1) - 1) ^ 2 + X := by
    have hid : (X * ((k : ℤ) + 1) - 1) ^ 2 + X =
        (X * (q : ℤ) + (X * ((k : ℤ) + 1) - 1)) * (X * ((k : ℤ) + 1) - 1 - X * (q : ℤ)) +
        X * (X * (q : ℤ) ^ 2 + 1) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hLin _) (dvd_mul_of_dvd_right hXq2 X)
  -- Mod r reduction: A₂^2*(k+1)^2 + A₂*(2*k+1) + 1 ≡ 0 (mod r)
  have hr_dvd_R0 : r ∣ A₂ ^ 2 * (k + 1) ^ 2 + A₂ * (2 * k + 1) + 1 := by
    suffices hZ : (r : ℤ) ∣ ((A₂ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 + (A₂ : ℤ) * (2 * (k : ℤ) + 1) + 1) by
      exact_mod_cast hZ
    have h1 : (r : ℤ) ∣ (X * ((k : ℤ) + 1) - 1) ^ 2 + X :=
      dvd_trans (dvd_pow_self (r : ℤ) (by omega)) hRes
    have hdiff : ((X * ((k : ℤ) + 1) - 1) ^ 2 + X) -
        ((A₂ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 + (A₂ : ℤ) * (2 * (k : ℤ) + 1) + 1) =
        (r : ℤ) * ((r : ℤ) * (A₂ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 -
          2 * (A₂ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 - (A₂ : ℤ) * (2 * (k : ℤ) + 1)) := by
      dsimp only [X]; ring
    have hsub : (r : ℤ) ∣ ((X * ((k : ℤ) + 1) - 1) ^ 2 + X) -
        ((A₂ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 + (A₂ : ℤ) * (2 * (k : ℤ) + 1) + 1) :=
      ⟨_, hdiff⟩
    exact (dvd_sub_right h1).mp hsub
  have hr_le : r ≤ 12 * A₂ ^ 2 * k ^ 2 := by
    have hle1 : r ≤ A₂ ^ 2 * (k + 1) ^ 2 + A₂ * (2 * k + 1) + 1 :=
      Nat.le_of_dvd (by positivity) hr_dvd_R0
    have h1 : A₂ * (2 * k + 1) + 1 ≤ 2 * A₂ ^ 2 * (k + 1) ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    nlinarith
  have hA2q2 : 4 * (A₂ * q ^ 2) < 5 * r ^ 4 := by
    rw [hA₂]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hr hr5 4
  have hkp : 4 * (k * p) < 5 * q ^ 2 := by
    rw [← hk, ← sigma_one_prime_sq_n3 hq]
    exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 2
  have hA2kp : 16 * (A₂ * k * p) < 25 * r ^ 4 := by
    have hmul : q ^ 2 * (16 * (A₂ * k * p)) < q ^ 2 * (25 * r ^ 4) := by
      calc q ^ 2 * (16 * (A₂ * k * p)) = (4 * (A₂ * q ^ 2)) * (4 * (k * p)) := by ring
        _ < (5 * r ^ 4) * (5 * q ^ 2) := Nat.mul_lt_mul'' hA2q2 hkp
        _ = q ^ 2 * (25 * r ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp2_lt : p ^ 2 < 32 * r ^ 7 := by
    have hsq := Nat.pow_lt_pow_left hA2kp (by decide : 2 ≠ 0)
    have hmul : (256 * r) * p ^ 2 < (256 * r) * (32 * r ^ 7) := by
      calc (256 * r) * p ^ 2 = 256 * p ^ 2 * r := by ring
        _ ≤ 256 * p ^ 2 * (12 * A₂ ^ 2 * k ^ 2) := Nat.mul_le_mul_left _ hr_le
        _ = 12 * (16 * (A₂ * k * p)) ^ 2 := by ring
        _ < 12 * (25 * r ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 7500 * r ^ 8 := by ring
        _ < 8192 * r ^ 8 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hr.pos 8)
        _ = (256 * r) * (32 * r ^ 7) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hRes, hp2_lt, by omega⟩

/-- At `a = 3` in `H2-2a`, `t ≥ 1` ALWAYS holds (since `σ(r^4)` is never a square for `r ≥ 5`),
yielding `p < 4 * r ^ 3`. -/
private theorem not3_H22a_a3_bound
    {p q r k A₂ : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hA₂1 : 1 ≤ A₂)
    (hk : q ^ 2 + q + 1 = k * p) (hA₂ : A₂ * q ^ 2 = σ 1 (r ^ 4)) (hr3 : r ^ 3 ∣ p + 1) :
    p < 4 * r ^ 3 := by
  have hRes := (not3_H22a_mod_r_resultant hq hq5 hr hr5 hk1 hA₂1 (by decide) (by decide) hk hA₂ hr3).1
  set X : ℤ := ((r : ℤ) - 1) * (A₂ : ℤ)
  have hpos : 0 < (X * ((k : ℤ) + 1) - 1) ^ 2 + X := by
    have hr1_pos : (0 : ℤ) < (r : ℤ) - 1 := by omega
    have hA2_posZ : (0 : ℤ) < (A₂ : ℤ) := by exact_mod_cast hA₂1
    have hX : 0 < X := mul_pos hr1_pos hA2_posZ
    nlinarith [sq_nonneg (X * ((k : ℤ) + 1) - 1)]
  obtain ⟨mZ, hmZ⟩ := hRes
  have hm_pos : 0 < mZ := by
    have hr3_pos : (0 : ℤ) < (r : ℤ) ^ 3 := by positivity
    nlinarith
  have hm_mod : ((r : ℤ) - 1) ∣ mZ - 1 := by
    have hr1 : (r : ℤ) ^ 3 - 1 = ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) := by ring
    have hdiff : ((r : ℤ) ^ 3 * (mZ - 1)) =
        ((X * ((k : ℤ) + 1) - 1) ^ 2 + X - 1) - ((r : ℤ) ^ 3 - 1) := by linarith
    have hd1 : ((r : ℤ) - 1) ∣ (X * ((k : ℤ) + 1) - 1) ^ 2 + X - 1 := by
      refine ⟨(A₂ : ℤ) * (((r : ℤ) - 1) * (A₂ : ℤ) * ((k : ℤ) + 1) ^ 2 - 2 * ((k : ℤ) + 1) + 1), ?_⟩
      dsimp only [X]; ring
    have hd2 : ((r : ℤ) - 1) ∣ (r : ℤ) ^ 3 - 1 := ⟨_, hr1⟩
    have hd3 : ((r : ℤ) - 1) ∣ (r : ℤ) ^ 3 * (mZ - 1) := hdiff ▸ dvd_sub hd1 hd2
    have hcop : IsCoprime ((r : ℤ) - 1) ((r : ℤ) ^ 3) := by
      have h1 : IsCoprime ((r : ℤ) - 1) (r : ℤ) := ⟨-1, 1, by ring⟩
      exact h1.pow_right
    exact hcop.dvd_of_dvd_mul_left hd3
  have hm_ne1 : mZ ≠ 1 := by
    intro hm1
    rw [hm1, mul_one] at hmZ
    have hcancel : ((r : ℤ) - 1) * ((A₂ : ℤ) *
        (((r : ℤ) - 1) * (A₂ : ℤ) * ((k : ℤ) + 1) ^ 2 - 2 * ((k : ℤ) + 1) + 1)) =
        ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) := by
      have : ((X * ((k : ℤ) + 1) - 1) ^ 2 + X) - 1 = (r : ℤ) ^ 3 - 1 := by linarith
      dsimp only [X] at this; linarith
    have heq : (A₂ : ℤ) * (((r : ℤ) - 1) * (A₂ : ℤ) * ((k : ℤ) + 1) ^ 2 - 2 * ((k : ℤ) + 1) + 1) =
        (r : ℤ) ^ 2 + (r : ℤ) + 1 :=
      mul_left_cancel₀ (by omega : (r : ℤ) - 1 ≠ 0) hcancel
    have hA2_dvd_phi3 : A₂ ∣ r ^ 2 + r + 1 := by
      have hZ : (A₂ : ℤ) ∣ ((r ^ 2 + r + 1 : ℕ) : ℤ) := by
        push_cast; exact ⟨_, heq.symm⟩
      exact_mod_cast hZ
    have hA2_dvd_phi5 : A₂ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 :=
      ⟨q ^ 2, by rw [← sigma_one_prime_four_n3 hr, ← hA₂]⟩
    have hA2_dvd_r3r1 : A₂ ∣ r ^ 3 * (r + 1) := by
      have hsum : (r ^ 2 + r + 1) + r ^ 3 * (r + 1) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by ring
      exact (Nat.dvd_add_right hA2_dvd_phi3).mp (hsum.symm ▸ hA2_dvd_phi5)
    have hcop_A2_r : Nat.Coprime A₂ r :=
      ((coprime_prime_sigma_one_prime_pow hr 4).symm).coprime_dvd_left ⟨q ^ 2, hA₂.symm⟩
    have hA2_dvd_r1 : A₂ ∣ r + 1 := (hcop_A2_r.pow_right 3).dvd_of_dvd_mul_left hA2_dvd_r3r1
    have hA2_dvd_1 : A₂ ∣ 1 := by
      have hsum : r * (r + 1) + 1 = r ^ 2 + r + 1 := by ring
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hA2_dvd_r1 r)).mp (hsum.symm ▸ hA2_dvd_phi3)
    have hA2_eq1 : A₂ = 1 := Nat.dvd_one.mp hA2_dvd_1
    rw [hA2_eq1, one_mul] at hA₂
    exact sigma_prime_four_not_sq_n3 hr hr5 hA₂.symm
  have hm_ge_r : (r : ℤ) ≤ mZ := by
    obtain ⟨t, ht⟩ := hm_mod
    have ht_ge1 : 1 ≤ t := by
      by_contra hlt
      have ht0 : t ≤ 0 := by omega
      rcases lt_or_eq_of_le ht0 with hneg | rfl
      · nlinarith
      · rw [mul_zero] at ht; omega
    nlinarith
  have hX_ge : (r : ℤ) ^ 2 < X * ((k : ℤ) + 1) := by
    have h1 : (r : ℤ) ^ 4 ≤ (X * ((k : ℤ) + 1) - 1) ^ 2 + X := by
      have : (r : ℤ) ^ 4 ≤ (r : ℤ) ^ 3 * mZ := by
        calc (r : ℤ) ^ 4 = (r : ℤ) ^ 3 * (r : ℤ) := by ring
          _ ≤ (r : ℤ) ^ 3 * mZ := mul_le_mul_of_nonneg_left hm_ge_r (by positivity)
      linarith
    have h2 : (X * ((k : ℤ) + 1) - 1) ^ 2 + X < (X * ((k : ℤ) + 1)) ^ 2 := by
      have hX4 : 4 ≤ X := by dsimp only [X]; nlinarith
      nlinarith
    have hsq : ((r : ℤ) ^ 2) ^ 2 < (X * ((k : ℤ) + 1)) ^ 2 := by linarith
    have hposR : 0 ≤ X * ((k : ℤ) + 1) := by
      have hr1_nn : (0 : ℤ) ≤ (r : ℤ) - 1 := by omega
      have hA2_nn : (0 : ℤ) ≤ (A₂ : ℤ) := by positivity
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
      exact mul_nonneg (mul_nonneg hr1_nn hA2_nn) hk_nn
    nlinarith
  have hA2k_gt : r < 2 * A₂ * k := by
    have hr1Z : (1 : ℤ) ≤ (r : ℤ) := by omega
    have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    have hA2Z : (1 : ℤ) ≤ (A₂ : ℤ) := by exact_mod_cast hA₂1
    have h1 : (r : ℤ) ^ 2 < (r : ℤ) * ((A₂ : ℤ) * (2 * (k : ℤ))) := by
      have hA2k : X * ((k : ℤ) + 1) ≤ (r : ℤ) * ((A₂ : ℤ) * (2 * (k : ℤ))) := by
        calc X * ((k : ℤ) + 1) = ((r : ℤ) - 1) * (A₂ : ℤ) * ((k : ℤ) + 1) := rfl
          _ ≤ ((r : ℤ) * (A₂ : ℤ)) * (2 * (k : ℤ)) :=
              mul_le_mul (by nlinarith) (by omega) (by omega) (by positivity)
          _ = (r : ℤ) * ((A₂ : ℤ) * (2 * (k : ℤ))) := by ring
      linarith
    have h2 : (r : ℤ) < 2 * (A₂ : ℤ) * (k : ℤ) := by nlinarith
    exact_mod_cast h2
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp'
    · rw [mul_zero] at hk; nlinarith
    · exact hp'
  have hA2q2 : 4 * (A₂ * q ^ 2) < 5 * r ^ 4 := by
    rw [hA₂]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hr hr5 4
  have hkp : 4 * (k * p) < 5 * q ^ 2 := by
    rw [← hk, ← sigma_one_prime_sq_n3 hq]
    exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 2
  have hA2kp : 16 * (A₂ * k * p) < 25 * r ^ 4 := by
    have hmul : q ^ 2 * (16 * (A₂ * k * p)) < q ^ 2 * (25 * r ^ 4) := by
      calc q ^ 2 * (16 * (A₂ * k * p)) = (4 * (A₂ * q ^ 2)) * (4 * (k * p)) := by ring
        _ < (5 * r ^ 4) * (5 * q ^ 2) := Nat.mul_lt_mul'' hA2q2 hkp
        _ = q ^ 2 * (25 * r ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hmul : (8 * r) * p < (8 * r) * (4 * r ^ 3) := by
    calc (8 * r) * p = 8 * p * r := by ring
      _ < 8 * p * (2 * A₂ * k) := Nat.mul_lt_mul_of_pos_left hA2k_gt (Nat.mul_pos (by decide) hp_pos)
      _ = 16 * (A₂ * k * p) := by ring
      _ < 25 * r ^ 4 := hA2kp
      _ < 32 * r ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hr.pos 4)
      _ = (8 * r) * (4 * r ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Phase 2B — Unified `H2-2b` / `H2-1` 4-Line Mod-`r` Resultant (General `f ≥ 2`)]**:
For prime `r ≥ 5`, prime `q ≥ 5`, `f ≥ 2`, `1 ≤ a ≤ 2 * f`, `q^2 + q + 1 = k * p`,
`A * q = σ(r^(2*f))`, and `r^a ∣ p + 1`:
1. `(r^a : ℤ) ∣ ((r - 1)^2 * A^2 * (k + 1) - (r - 1) * A + 1)`
2. `p < 8 * r ^ (4 * f - 1)` (at `f = 2`: `p ≤ 8 * r ^ 7`; at `f = 3`: `p < 8 * r ^ 11`)
3. If `2 ≤ a`, `p < 4 * r ^ (4 * f + 2 - a)` (at `f = 3, a = 6`: `p < 4 * r ^ 8`). -/
theorem not3_H22b_general_resultant
    {p q r k A f a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (hf2 : 2 ≤ f) (ha1 : 1 ≤ a) (haf : a ≤ 2 * f)
    (hk : q ^ 2 + q + 1 = k * p) (hA : A * q = σ 1 (r ^ (2 * f))) (hra : r ^ a ∣ p + 1) :
    ((r : ℤ) ^ a ∣ (((r : ℤ) - 1) ^ 2 * (A : ℤ) ^ 2 * ((k : ℤ) + 1) - ((r : ℤ) - 1) * (A : ℤ) + 1)) ∧
    p < 8 * r ^ (4 * f - 1) ∧
    (2 ≤ a → p < 4 * r ^ (4 * f + 2 - a)) := by
  set X : ℤ := ((r : ℤ) - 1) * (A : ℤ)
  have hQ1 : (r : ℤ) ^ a ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have h1 : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [h1]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hra) (k : ℤ)
  have hXq : (r : ℤ) ^ a ∣ X * (q : ℤ) + 1 := by
    have hgeom : 1 + (r - 1) * (A * q) = r ^ (2 * f + 1) := by
      have h := one_add_pred_mul_sigma_one_prime_pow hr (2 * f)
      rwa [← hA] at h
    have hgeomZ : X * (q : ℤ) + 1 = (r : ℤ) ^ (2 * f + 1) := by
      have := congrArg (Nat.cast (R := ℤ)) hgeom
      push_cast at this
      rw [Nat.cast_sub hr.one_le, Nat.cast_one] at this
      dsimp only [X]; linarith
    rw [hgeomZ]
    exact pow_dvd_pow (r : ℤ) (by omega : a ≤ 2 * f + 1)
  have hRes : (r : ℤ) ^ a ∣ X ^ 2 * ((k : ℤ) + 1) - X + 1 := by
    have hid : X ^ 2 * ((k : ℤ) + 1) - X + 1 =
        X ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
        (X * (q : ℤ) + 1) * (X * (q : ℤ) + X - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hXq _)
  -- Common upper bound: 64 * A^2 * k * p < 125 * r^(4*f)
  have hAq : 4 * (A * q) < 5 * r ^ (2 * f) := by
    rw [hA]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hr hr5 (2 * f)
  have hkp : 4 * (k * p) < 5 * q ^ 2 := by
    rw [← hk, ← sigma_one_prime_sq_n3 hq]
    exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 2
  have hA2kp : 64 * (A ^ 2 * k * p) < 125 * r ^ (4 * f) := by
    have hsq := Nat.pow_lt_pow_left hAq (by decide : 2 ≠ 0)
    have hmul : q ^ 2 * (64 * (A ^ 2 * k * p)) < q ^ 2 * (125 * r ^ (4 * f)) := by
      calc q ^ 2 * (64 * (A ^ 2 * k * p)) = (4 * (A * q)) ^ 2 * (4 * (k * p)) := by ring
        _ < (5 * r ^ (2 * f)) ^ 2 * (5 * q ^ 2) := Nat.mul_lt_mul'' hsq hkp
        _ = q ^ 2 * (125 * r ^ (4 * f)) := by
            rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 2: Mod r reduction -> A^2*(k+1) + A + 1 ≡ 0 (mod r) -> p < 8 * r^(4f - 1)
  have hr_dvd_R0 : r ∣ A ^ 2 * (k + 1) + A + 1 := by
    suffices hZ : (r : ℤ) ∣ ((A : ℤ) ^ 2 * ((k : ℤ) + 1) + (A : ℤ) + 1) by exact_mod_cast hZ
    have h1 : (r : ℤ) ∣ X ^ 2 * ((k : ℤ) + 1) - X + 1 :=
      dvd_trans (dvd_pow_self (r : ℤ) (by omega)) hRes
    have hdiff : (X ^ 2 * ((k : ℤ) + 1) - X + 1) -
        ((A : ℤ) ^ 2 * ((k : ℤ) + 1) + (A : ℤ) + 1) =
        (r : ℤ) * ((r : ℤ) * (A : ℤ) ^ 2 * ((k : ℤ) + 1) -
          2 * (A : ℤ) ^ 2 * ((k : ℤ) + 1) - (A : ℤ)) := by
      dsimp only [X]; ring
    exact (dvd_sub_right h1).mp ⟨_, hdiff⟩
  have hr_le : r ≤ 4 * A ^ 2 * k := by
    have hle1 : r ≤ A ^ 2 * (k + 1) + A + 1 := Nat.le_of_dvd (by positivity) hr_dvd_R0
    have h1 : A + 1 ≤ A ^ 2 * (k + 1) := by nlinarith
    have h2 : k + 1 ≤ 2 * k := by omega
    nlinarith
  have hp_lt_8 : p < 8 * r ^ (4 * f - 1) := by
    have hmul : (16 * r) * p < (16 * r) * (8 * r ^ (4 * f - 1)) := by
      have hpow : r * r ^ (4 * f - 1) = r ^ (4 * f) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc (16 * r) * p = 16 * p * r := by ring
        _ ≤ 16 * p * (4 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le
        _ = 64 * (A ^ 2 * k * p) := by ring
        _ < 125 * r ^ (4 * f) := hA2kp
        _ < 128 * r ^ (4 * f) := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hr.pos _)
        _ = (16 * r) * (8 * r ^ (4 * f - 1)) := by rw [← hpow]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 3: Direct m ≥ 1 -> (r-1)^2*A^2*(k+1) ≥ r^a -> p < 4 * r^(4f + 2 - a)
  have hp_lt_4 : 2 ≤ a → p < 4 * r ^ (4 * f + 2 - a) := by
    intro ha2
    have hpos : 0 < X ^ 2 * ((k : ℤ) + 1) - X + 1 := by
      have hX : 4 ≤ X := by dsimp only [X]; nlinarith
      nlinarith
    have hle_ra : (r : ℤ) ^ a ≤ X ^ 2 * ((k : ℤ) + 1) - X + 1 := Int.le_of_dvd hpos hRes
    have hX_ge1 : 1 ≤ X := by dsimp only [X]; nlinarith
    have hA2k_gt : r ^ (a - 2) < 2 * A ^ 2 * k := by
      have h1 : (r : ℤ) ^ a ≤ (r : ℤ) ^ 2 * ((A : ℤ) ^ 2 * ((k : ℤ) + 1)) := by
        have : X ^ 2 * ((k : ℤ) + 1) ≤ (r : ℤ) ^ 2 * ((A : ℤ) ^ 2 * ((k : ℤ) + 1)) := by
          have : X ^ 2 ≤ ((r : ℤ) * (A : ℤ)) ^ 2 := by dsimp only [X]; nlinarith
          nlinarith
        linarith
      have h2 : (r : ℤ) ^ 2 * (r : ℤ) ^ (a - 2) = (r : ℤ) ^ a := by
        rw [← pow_add, Nat.add_sub_of_le ha2]
      have h3 : (r : ℤ) ^ (a - 2) < 2 * (A : ℤ) ^ 2 * (k : ℤ) := by
        have hstrict : X ^ 2 < ((r : ℤ) * (A : ℤ)) ^ 2 := by dsimp only [X]; nlinarith
        have hlt : (r : ℤ) ^ a < (r : ℤ) ^ 2 * ((A : ℤ) ^ 2 * (2 * (k : ℤ))) := by nlinarith
        rw [← h2] at hlt
        have := lt_of_mul_lt_mul_left hlt (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ 2)
        linarith
      exact_mod_cast h3
    have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp'
      · rw [mul_zero] at hk; nlinarith
      · exact hp'
    have hmul : (32 * r ^ (a - 2)) * p < (32 * r ^ (a - 2)) * (4 * r ^ (4 * f + 2 - a)) := by
      have hpow : r ^ (a - 2) * r ^ (4 * f + 2 - a) = r ^ (4 * f) := by
        rw [← pow_add]; congr 1; omega
      calc (32 * r ^ (a - 2)) * p = 32 * p * r ^ (a - 2) := by ring
        _ < 32 * p * (2 * A ^ 2 * k) := Nat.mul_lt_mul_of_pos_left hA2k_gt (Nat.mul_pos (by decide) hp_pos)
        _ = 64 * (A ^ 2 * k * p) := by ring
        _ < 125 * r ^ (4 * f) := hA2kp
        _ < 128 * r ^ (4 * f) := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hr.pos _)
        _ = (32 * r ^ (a - 2)) * (4 * r ^ (4 * f + 2 - a)) := by rw [← hpow]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨by dsimp only [X] at hRes; convert hRes using 2; ring, hp_lt_8, hp_lt_4⟩

/-- **[Phase 2B — `H2-2b` Mod-`r` Resultant Headline]** (`f = 2`, `1 ≤ a ≤ 4`): `p ≤ 8 * r ^ 7`. -/
theorem not3_H22b_mod_r_resultant
    {p q r k A a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hk : q ^ 2 + q + 1 = k * p) (hA : A * q = σ 1 (r ^ 4)) (hra : r ^ a ∣ p + 1) :
    p ≤ 8 * r ^ 7 :=
  le_of_lt (not3_H22b_general_resultant (f := 2) hq hq5 hr hr5 hk1 hA1 (by decide) ha1 ha4 hk hA hra).2.1

/-- At `f = 2` and `a ∈ {3, 4}` in `H2-2b`, `t ≥ 1` ALWAYS holds (using `A ∣ σ(r^4) ∧ A ∣ (r^a-1)/(r-1) ⇒ A = 1`
and composite `Φ₅(5) = 781 = 11 * 71`), yielding `p < 4 * r ^ (9 - a)`. -/
private theorem not3_H22b_a3_a4_bound
    {p q r k A a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (ha34 : a = 3 ∨ a = 4)
    (hk : q ^ 2 + q + 1 = k * p) (hA : A * q = σ 1 (r ^ 4)) (hra : r ^ a ∣ p + 1) :
    p < 4 * r ^ (9 - a) := by
  have ha1 : 1 ≤ a := by omega
  have ha4 : a ≤ 4 := by omega
  have hRes := (not3_H22b_general_resultant (f := 2) hq hq5 hr hr5 hk1 hA1 (by decide) ha1 ha4 hk hA hra).1
  set X : ℤ := ((r : ℤ) - 1) * (A : ℤ)
  have hRes' : (r : ℤ) ^ a ∣ X ^ 2 * ((k : ℤ) + 1) - X + 1 := by
    convert hRes using 1; dsimp only [X]; ring
  have hpos : 0 < X ^ 2 * ((k : ℤ) + 1) - X + 1 := by
    have hX : 4 ≤ X := by dsimp only [X]; nlinarith
    nlinarith
  obtain ⟨mZ, hmZ⟩ := hRes'
  have hm_pos : 0 < mZ := by
    have : (0 : ℤ) < (r : ℤ) ^ a := by positivity
    nlinarith
  have hm_mod : ((r : ℤ) - 1) ∣ mZ - 1 := by
    have hdiff : (r : ℤ) ^ a * (mZ - 1) = (X ^ 2 * ((k : ℤ) + 1) - X) - ((r : ℤ) ^ a - 1) := by
      linarith
    have hd1 : ((r : ℤ) - 1) ∣ X ^ 2 * ((k : ℤ) + 1) - X := by
      refine ⟨(A : ℤ) * (((r : ℤ) - 1) * (A : ℤ) * ((k : ℤ) + 1) - 1), ?_⟩
      dsimp only [X]; ring
    have hd2 : ((r : ℤ) - 1) ∣ (r : ℤ) ^ a - 1 := by
      rcases ha34 with rfl | rfl
      · exact ⟨(r : ℤ) ^ 2 + (r : ℤ) + 1, by ring⟩
      · exact ⟨(r : ℤ) ^ 3 + (r : ℤ) ^ 2 + (r : ℤ) + 1, by ring⟩
    have hd3 : ((r : ℤ) - 1) ∣ (r : ℤ) ^ a * (mZ - 1) := hdiff ▸ dvd_sub hd1 hd2
    have h1 : IsCoprime ((r : ℤ) - 1) (r : ℤ) := ⟨-1, 1, by ring⟩
    have hcop : IsCoprime ((r : ℤ) - 1) ((r : ℤ) ^ a) := h1.pow_right
    exact hcop.dvd_of_dvd_mul_left hd3
  have hcop_A_r : Nat.Coprime A r :=
    ((coprime_prime_sigma_one_prime_pow hr 4).symm).coprime_dvd_left ⟨q, hA.symm⟩
  have hA_dvd_phi5 : A ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 :=
    ⟨q, by rw [← sigma_one_prime_four_n3 hr, ← hA]⟩
  have hm_ne1 : mZ ≠ 1 := by
    intro hm1
    rw [hm1, mul_one] at hmZ
    rcases ha34 with rfl | rfl
    · have hcancel : ((r : ℤ) - 1) * ((A : ℤ) * (((r : ℤ) - 1) * (A : ℤ) * ((k : ℤ) + 1) - 1)) =
          ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) := by
        dsimp only [X] at hmZ; linarith
      have heq : (A : ℤ) * (((r : ℤ) - 1) * (A : ℤ) * ((k : ℤ) + 1) - 1) = (r : ℤ) ^ 2 + (r : ℤ) + 1 :=
        mul_left_cancel₀ (by omega : (r : ℤ) - 1 ≠ 0) hcancel
      have hA_dvd_phi3 : A ∣ r ^ 2 + r + 1 := by
        have hZ : (A : ℤ) ∣ ((r ^ 2 + r + 1 : ℕ) : ℤ) := by push_cast; exact ⟨_, heq.symm⟩
        exact_mod_cast hZ
      have hA_dvd_r3r1 : A ∣ r ^ 3 * (r + 1) := by
        have hsum : (r ^ 2 + r + 1) + r ^ 3 * (r + 1) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by ring
        exact (Nat.dvd_add_right hA_dvd_phi3).mp (hsum.symm ▸ hA_dvd_phi5)
      have hA_dvd_r1 : A ∣ r + 1 := (hcop_A_r.pow_right 3).dvd_of_dvd_mul_left hA_dvd_r3r1
      have hA_eq1 : A = 1 := Nat.dvd_one.mp <| by
        have hsum : r * (r + 1) + 1 = r ^ 2 + r + 1 := by ring
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hA_dvd_r1 r)).mp (hsum.symm ▸ hA_dvd_phi3)
      rw [hA_eq1, Nat.cast_one, one_mul, mul_one] at heq
      have hr1_dvd4 : ((r : ℤ) - 1) ∣ 4 := by
        refine ⟨((k : ℤ) + 1) - ((r : ℤ) + 2), ?_⟩; linarith
      have hr_le5 : r - 1 ≤ 4 := by
        have hnat : r - 1 ∣ 4 := by
          have : ((r - 1 : ℕ) : ℤ) ∣ (4 : ℤ) := by rw [Nat.cast_sub hr.one_le]; exact hr1_dvd4
          exact_mod_cast this
        exact Nat.le_of_dvd (by decide) hnat
      have hr_eq5 : r = 5 := by omega
      rw [hA_eq1, one_mul, hr_eq5, sigma_one_prime_four_n3 (by norm_num)] at hA
      have hq781 : q = 781 := by norm_num at hA; exact hA
      exact absurd (hq781 ▸ hq) (by norm_num)
    · have hcancel : ((r : ℤ) - 1) * ((A : ℤ) * (((r : ℤ) - 1) * (A : ℤ) * ((k : ℤ) + 1) - 1)) =
          ((r : ℤ) - 1) * ((r : ℤ) ^ 3 + (r : ℤ) ^ 2 + (r : ℤ) + 1) := by
        dsimp only [X] at hmZ; linarith
      have heq : (A : ℤ) * (((r : ℤ) - 1) * (A : ℤ) * ((k : ℤ) + 1) - 1) =
          (r : ℤ) ^ 3 + (r : ℤ) ^ 2 + (r : ℤ) + 1 :=
        mul_left_cancel₀ (by omega : (r : ℤ) - 1 ≠ 0) hcancel
      have hA_dvd_phi4 : A ∣ r ^ 3 + r ^ 2 + r + 1 := by
        have hZ : (A : ℤ) ∣ ((r ^ 3 + r ^ 2 + r + 1 : ℕ) : ℤ) := by push_cast; exact ⟨_, heq.symm⟩
        exact_mod_cast hZ
      have hA_dvd_r4 : A ∣ r ^ 4 := by
        have hsum : (r ^ 3 + r ^ 2 + r + 1) + r ^ 4 = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by ring
        exact (Nat.dvd_add_right hA_dvd_phi4).mp (hsum.symm ▸ hA_dvd_phi5)
      have hA_eq1 : A = 1 := Nat.dvd_one.mp ((hcop_A_r.pow_right 4).dvd_of_dvd_mul_left (by rw [mul_one]; exact hA_dvd_r4))
      rw [hA_eq1, Nat.cast_one, one_mul, mul_one] at heq
      have hr1_dvd5 : ((r : ℤ) - 1) ∣ 5 := by
        refine ⟨((k : ℤ) + 1) - ((r : ℤ) ^ 2 + 2 * (r : ℤ) + 3), ?_⟩; linarith
      have hnat : r - 1 ∣ 5 := by
        have : ((r - 1 : ℕ) : ℤ) ∣ (5 : ℤ) := by rw [Nat.cast_sub hr.one_le]; exact hr1_dvd5
        exact_mod_cast this
      have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      have h2_dvd : 2 ∣ 5 := dvd_trans ⟨(r - 1) / 2, by omega⟩ hnat
      exact absurd h2_dvd (by decide)
  have hm_ge_r : (r : ℤ) ≤ mZ := by
    obtain ⟨t, ht⟩ := hm_mod
    have ht_ge1 : 1 ≤ t := by
      by_contra hlt
      have ht0 : t ≤ 0 := by omega
      rcases lt_or_eq_of_le ht0 with hneg | rfl
      · nlinarith
      · rw [mul_zero] at ht; omega
    nlinarith
  have hA2k_gt : r ^ (a - 1) < 2 * A ^ 2 * k := by
    have h1 : (r : ℤ) ^ (a + 1) ≤ X ^ 2 * ((k : ℤ) + 1) - X + 1 := by
      calc (r : ℤ) ^ (a + 1) = (r : ℤ) ^ a * (r : ℤ) := by ring
        _ ≤ (r : ℤ) ^ a * mZ := mul_le_mul_of_nonneg_left hm_ge_r (by positivity)
        _ = X ^ 2 * ((k : ℤ) + 1) - X + 1 := hmZ.symm
    have hX_ge1 : 1 ≤ X := by dsimp only [X]; nlinarith
    have hstrict : X ^ 2 < ((r : ℤ) * (A : ℤ)) ^ 2 := by dsimp only [X]; nlinarith
    have hlt : (r : ℤ) ^ (a + 1) < (r : ℤ) ^ 2 * ((A : ℤ) ^ 2 * (2 * (k : ℤ))) := by nlinarith
    have hpow : (r : ℤ) ^ 2 * (r : ℤ) ^ (a - 1) = (r : ℤ) ^ (a + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [← hpow] at hlt
    have h3 : (r : ℤ) ^ (a - 1) < 2 * (A : ℤ) ^ 2 * (k : ℤ) := by
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ 2)
      linarith
    exact_mod_cast h3
  have hAq : 4 * (A * q) < 5 * r ^ 4 := by
    rw [hA]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hr hr5 4
  have hkp : 4 * (k * p) < 5 * q ^ 2 := by
    rw [← hk, ← sigma_one_prime_sq_n3 hq]
    exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 2
  have hA2kp : 64 * (A ^ 2 * k * p) < 125 * r ^ 8 := by
    have hsq := Nat.pow_lt_pow_left hAq (by decide : 2 ≠ 0)
    have hmul : q ^ 2 * (64 * (A ^ 2 * k * p)) < q ^ 2 * (125 * r ^ 8) := by
      calc q ^ 2 * (64 * (A ^ 2 * k * p)) = (4 * (A * q)) ^ 2 * (4 * (k * p)) := by ring
        _ < (5 * r ^ 4) ^ 2 * (5 * q ^ 2) := Nat.mul_lt_mul'' hsq hkp
        _ = q ^ 2 * (125 * r ^ 8) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hmul : (32 * r ^ (a - 1)) * p < (32 * r ^ (a - 1)) * (4 * r ^ (9 - a)) := by
    have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp'
      · rw [mul_zero] at hk; nlinarith
      · exact hp'
    have hpow : r ^ (a - 1) * r ^ (9 - a) = r ^ 8 := by rw [← pow_add]; congr 1; omega
    calc (32 * r ^ (a - 1)) * p = 32 * p * r ^ (a - 1) := by ring
      _ < 32 * p * (2 * A ^ 2 * k) := Nat.mul_lt_mul_of_pos_left hA2k_gt (Nat.mul_pos (by decide) hp_pos)
      _ = 64 * (A ^ 2 * k * p) := by ring
      _ < 125 * r ^ 8 := hA2kp
      _ < 128 * r ^ 8 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hr.pos 8)
      _ = (32 * r ^ (a - 1)) * (4 * r ^ (9 - a)) := by rw [← hpow]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Track 1 — All-Positive `Φ₅` Modular Resultant (`m = 1`, mod `r`)]**:
From `σ(q^4) = k * p`, `r^2 + r + 1 = c * q`, and `r ∣ p + 1`, we get `p < 32 * r ^ 7`. -/
theorem phi5_resultant_m1_mod_r
    {p q r k c : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c)
    (hk : σ 1 (q ^ 4) = k * p) (hc : r ^ 2 + r + 1 = c * q) (hrp : r ∣ p + 1) :
    p < 32 * r ^ 7 := by
  have hdvd : r ∣ c ^ 4 * (k + 1) + c ^ 3 + c ^ 2 + c + 1 := by
    suffices hZ : (r : ℤ) ∣ ((c : ℤ) ^ 4 * ((k : ℤ) + 1) + (c : ℤ) ^ 3 + (c : ℤ) ^ 2 + (c : ℤ) + 1) by
      exact_mod_cast hZ
    have hPhi : (r : ℤ) ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      have hkz : (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by
        rw [sigma_one_prime_four_n3 hq] at hk; exact_mod_cast hk
      have h1 : (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) =
          (k : ℤ) * ((p : ℤ) + 1) := by linarith
      rw [h1]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hrp) _
    have hcq : (r : ℤ) ∣ (c : ℤ) * (q : ℤ) - 1 := by
      have hcz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hc
      exact ⟨(r : ℤ) + 1, by linarith⟩
    have hid : (c : ℤ) ^ 4 * ((k : ℤ) + 1) + (c : ℤ) ^ 3 + (c : ℤ) ^ 2 + (c : ℤ) + 1 =
        (c : ℤ) ^ 4 * ((q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
        ((c : ℤ) * (q : ℤ) - 1) * (((c : ℤ) * (q : ℤ)) ^ 3 + ((c : ℤ) * (q : ℤ)) ^ 2 * ((c : ℤ) + 1) +
          ((c : ℤ) * (q : ℤ)) * ((c : ℤ) ^ 2 + (c : ℤ) + 1) + ((c : ℤ) ^ 3 + (c : ℤ) ^ 2 + (c : ℤ) + 1)) := by
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hPhi _) (dvd_mul_of_dvd_left hcq _)
  have hr_le : r ≤ 6 * c ^ 4 * k := by
    have h1 : r ≤ c ^ 4 * (k + 1) + c ^ 3 + c ^ 2 + c + 1 := Nat.le_of_dvd (by positivity) hdvd
    have hc2 : c ≤ c ^ 2 := by nlinarith
    have hc3 : c ^ 2 ≤ c ^ 3 := by nlinarith
    have hc4 : c ^ 3 ≤ c ^ 4 := by nlinarith
    have hsum : c ^ 3 + c ^ 2 + c + 1 ≤ 4 * c ^ 4 := by nlinarith
    nlinarith
  have hcq : 25 * (c * q) ≤ 31 * r ^ 2 := by rw [← hc]; exact twentyfive_mul_phi3_le_31_n3 hr5
  have hkp : 4 * (k * p) < 5 * q ^ 4 := by
    rw [← hk]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 4
  have hchain : (25 ^ 4 * 4) * (c ^ 4 * k * p) < (31 ^ 4 * 5) * r ^ 8 := by
    have hpow := Nat.pow_le_pow_left hcq 4
    have hmul : q ^ 4 * ((25 ^ 4 * 4) * (c ^ 4 * k * p)) < q ^ 4 * ((31 ^ 4 * 5) * r ^ 8) := by
      calc q ^ 4 * ((25 ^ 4 * 4) * (c ^ 4 * k * p))
          = (25 * (c * q)) ^ 4 * (4 * (k * p)) := by ring
        _ < (31 * r ^ 2) ^ 4 * (5 * q ^ 4) :=
            Nat.mul_lt_mul_of_le_of_lt hpow hkp (by positivity)
        _ = q ^ 4 * ((31 ^ 4 * 5) * r ^ 8) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcoef : 6 * (31 ^ 4 * 5) ≤ 32 * (25 ^ 4 * 4) := by norm_num
  have hmul : ((25 ^ 4 * 4) * r) * p < ((25 ^ 4 * 4) * r) * (32 * r ^ 7) := by
    calc ((25 ^ 4 * 4) * r) * p = (25 ^ 4 * 4) * p * r := by ring
      _ ≤ (25 ^ 4 * 4) * p * (6 * c ^ 4 * k) := Nat.mul_le_mul_left _ hr_le
      _ = 6 * ((25 ^ 4 * 4) * (c ^ 4 * k * p)) := by ring
      _ < 6 * ((31 ^ 4 * 5) * r ^ 8) := Nat.mul_lt_mul_of_pos_left hchain (by decide)
      _ = (6 * (31 ^ 4 * 5)) * r ^ 8 := by ring
      _ ≤ (32 * (25 ^ 4 * 4)) * r ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = ((25 ^ 4 * 4) * r) * (32 * r ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Algebraic core of Track 1's all-positive `Φ₅` resultant at `m = 3` (mod `r^v`, `v ∈ {1, 2}`):
gives exact `ℤ`-divisibility `(r^v : ℤ) ∣ Res_q(Φ₅(q) + k, c * q^3 - (r + 1))`. -/
private theorem phi5_resultant_m3_dvd
    {p q r k c v : ℕ} (hq : q.Prime)
    (hk : σ 1 (q ^ 4) = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 3)
    (hv2 : v ≤ 2) (hrv : r ^ v ∣ p + 1) :
    let s : ℤ := (r : ℤ) + 1
    let B : ℤ := (c : ℤ) + s
    let C : ℤ := (c : ℤ) * ((k : ℤ) + 1) + s
    (r : ℤ) ^ v ∣ ((c : ℤ) * s - C * B) ^ 2 - ((c : ℤ) * C - B ^ 2) * (B * s - C ^ 2) := by
  intro s B C
  have hPhi : (r : ℤ) ^ v ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hkz : (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by
      rw [sigma_one_prime_four_n3 hq] at hk; exact_mod_cast hk
    have h1 : (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) =
        (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [h1]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hrv) _
  have hcq3 : (r : ℤ) ^ v ∣ (c : ℤ) * (q : ℤ) ^ 3 - s := by
    have hcz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (c : ℤ) * (q : ℤ) ^ 3 := by exact_mod_cast hc
    have h1 : (c : ℤ) * (q : ℤ) ^ 3 - s = (r : ℤ) ^ 2 := by dsimp only [s]; linarith
    rw [h1]
    exact pow_dvd_pow (r : ℤ) hv2
  set P₁ : ℤ := (c : ℤ) * (q : ℤ) ^ 2 + B * (q : ℤ) + C
  set P₂ : ℤ := B * (q : ℤ) ^ 2 + C * (q : ℤ) + s
  have hP₁ : (r : ℤ) ^ v ∣ P₁ := by
    have hid : P₁ = (c : ℤ) * ((q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
        ((q : ℤ) + 1) * ((c : ℤ) * (q : ℤ) ^ 3 - s) := by dsimp only [P₁, B, C]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hPhi _) (dvd_mul_of_dvd_right hcq3 _)
  have hP₂ : (r : ℤ) ^ v ∣ P₂ := by
    have hid : P₂ = (q : ℤ) * P₁ - ((c : ℤ) * (q : ℤ) ^ 3 - s) := by dsimp only [P₁, P₂]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hP₁ _) hcq3
  set U : ℤ := (c : ℤ) * C - B ^ 2
  set V : ℤ := B * C - (c : ℤ) * s
  have hLin : (r : ℤ) ^ v ∣ U * (q : ℤ) - V := by
    have hid : U * (q : ℤ) - V = (c : ℤ) * P₂ - B * P₁ := by dsimp only [U, V, P₁, P₂]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hP₂ _) (dvd_mul_of_dvd_right hP₁ _)
  have hc_mul : (r : ℤ) ^ v ∣ (c : ℤ) * (((c : ℤ) * s - C * B) ^ 2 - U * (B * s - C ^ 2)) := by
    have hid : (c : ℤ) * (((c : ℤ) * s - C * B) ^ 2 - U * (B * s - C ^ 2)) =
        U ^ 2 * P₁ - (U * (q : ℤ) - V) * ((c : ℤ) * (U * (q : ℤ) + V) + B * U) := by
      dsimp only [U, V, P₁]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hP₁ _) (dvd_mul_of_dvd_left hLin _)
  have hcop : IsCoprime ((r : ℤ) ^ v) (c : ℤ) := by
    have hcz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (c : ℤ) * (q : ℤ) ^ 3 := by exact_mod_cast hc
    have h1 : IsCoprime (r : ℤ) (c : ℤ) := ⟨-((r : ℤ) + 1), (q : ℤ) ^ 3, by linarith⟩
    exact h1.pow_left
  exact hcop.dvd_of_dvd_mul_left hc_mul

/-- **[Track 1 — All-Positive `Φ₅` Modular Resultant (`m = 3`, mod `r`)]**:
From `σ(q^4) = k * p`, `r^2 + r + 1 = c * q^3`, and `r ∣ p + 1`, we get `p ^ 3 < 128 * r ^ 7`. -/
theorem phi5_resultant_m3_mod_r
    {p q r k c : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c)
    (hk : σ 1 (q ^ 4) = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 3) (hrp : r ∣ p + 1) :
    p ^ 3 < 128 * r ^ 7 := by
  have hdvd_raw := phi5_resultant_m3_dvd hq hk hc (v := 1) (by decide) (by simpa only [pow_one] using hrp)
  dsimp only at hdvd_raw
  rw [pow_one] at hdvd_raw
  set R₀ : ℕ := c ^ 4 * (k + 1) ^ 3 + 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 + c ^ 2 + c + 1
  have hr_dvd_R₀ : r ∣ R₀ := by
    suffices hZ : (r : ℤ) ∣ (R₀ : ℤ) by exact_mod_cast hZ
    have hdiff : (((c : ℤ) * ((r : ℤ) + 1) - ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) * ((c : ℤ) + ((r : ℤ) + 1))) ^ 2 -
        ((c : ℤ) * ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) - ((c : ℤ) + ((r : ℤ) + 1)) ^ 2) *
          (((c : ℤ) + ((r : ℤ) + 1)) * ((r : ℤ) + 1) - ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) ^ 2)) - (R₀ : ℤ) =
        (r : ℤ) * (3 * (c : ℤ) ^ 3 * (k : ℤ) ^ 2 + 3 * (c : ℤ) ^ 3 * (k : ℤ) + (c : ℤ) ^ 3 +
          2 * (c : ℤ) ^ 2 + 3 * (c : ℤ) + 4 +
          (r : ℤ) * ((c : ℤ) ^ 2 + 3 * (c : ℤ) + 6 + (r : ℤ) * ((c : ℤ) + 4 + (r : ℤ)))) := by
      dsimp only [R₀]; push_cast; ring
    exact (dvd_sub_right hdvd_raw).mp ⟨_, hdiff⟩
  have hr_le : r ≤ 18 * c ^ 4 * k ^ 3 := by
    have h1 : r ≤ R₀ := Nat.le_of_dvd (by dsimp only [R₀]; positivity) hr_dvd_R₀
    have hc2 : c ≤ c ^ 2 := by nlinarith
    have hc3 : c ^ 2 ≤ c ^ 3 := by nlinarith
    have hc4 : c ^ 3 ≤ c ^ 4 := by nlinarith
    have hk2 : k ≤ k ^ 2 := by nlinarith
    have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
    have hkp3 : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by nlinarith
    have h3 : 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 ≤ 7 * c ^ 4 * k ^ 3 := by nlinarith
    have h4 : c ^ 2 + c + 1 ≤ 3 * c ^ 4 * k ^ 3 := by nlinarith
    have h5 : c ^ 4 * (k + 1) ^ 3 ≤ 8 * c ^ 4 * k ^ 3 := by
      calc c ^ 4 * (k + 1) ^ 3 ≤ c ^ 4 * (8 * k ^ 3) := Nat.mul_le_mul_left _ hkp3
        _ = 8 * c ^ 4 * k ^ 3 := by ring
    dsimp only [R₀] at h1
    linarith
  have hcq : 25 * (c * q ^ 3) ≤ 31 * r ^ 2 := by rw [← hc]; exact twentyfive_mul_phi3_le_31_n3 hr5
  have hkp : 4 * (k * p) < 5 * q ^ 4 := by
    rw [← hk]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 4
  have hchain : (25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3) < (31 ^ 4 * 5 ^ 3) * r ^ 8 := by
    have hpowc := Nat.pow_le_pow_left hcq 4
    have hpowk := Nat.pow_lt_pow_left hkp (by decide : 3 ≠ 0)
    have hmul : q ^ 12 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3)) <
        q ^ 12 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := by
      calc q ^ 12 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3))
          = (25 * (c * q ^ 3)) ^ 4 * (4 * (k * p)) ^ 3 := by ring
        _ < (31 * r ^ 2) ^ 4 * (5 * q ^ 4) ^ 3 :=
            Nat.mul_lt_mul_of_le_of_lt hpowc hpowk (by positivity)
        _ = q ^ 12 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcoef : 18 * (31 ^ 4 * 5 ^ 3) ≤ 128 * (25 ^ 4 * 4 ^ 3) := by norm_num
  have hmul : ((25 ^ 4 * 4 ^ 3) * r) * p ^ 3 < ((25 ^ 4 * 4 ^ 3) * r) * (128 * r ^ 7) := by
    calc ((25 ^ 4 * 4 ^ 3) * r) * p ^ 3 = (25 ^ 4 * 4 ^ 3) * p ^ 3 * r := by ring
      _ ≤ (25 ^ 4 * 4 ^ 3) * p ^ 3 * (18 * c ^ 4 * k ^ 3) := Nat.mul_le_mul_left _ hr_le
      _ = 18 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3)) := by ring
      _ < 18 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := Nat.mul_lt_mul_of_pos_left hchain (by decide)
      _ = (18 * (31 ^ 4 * 5 ^ 3)) * r ^ 8 := by ring
      _ ≤ (128 * (25 ^ 4 * 4 ^ 3)) * r ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = ((25 ^ 4 * 4 ^ 3) * r) * (128 * r ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Track 1 — All-Positive `Φ₅` Modular Resultant (`m = 3`, mod `r^2`)]**:
From `σ(q^4) = k * p`, `r^2 + r + 1 = c * q^3`, and `r^2 ∣ p + 1`, we obtain
`p ^ 3 < 256 * r ^ 6 ∨ p ^ 2 * q < 128 * r ^ 5`. -/
theorem phi5_resultant_m3_mod_r_sq
    {p q r k c : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c)
    (hk : σ 1 (q ^ 4) = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 3) (hr2p : r ^ 2 ∣ p + 1) :
    p ^ 3 < 256 * r ^ 6 ∨ p ^ 2 * q < 128 * r ^ 5 := by
  have hdvd_raw := phi5_resultant_m3_dvd hq hk hc (v := 2) (by decide) hr2p
  dsimp only at hdvd_raw
  set R₀ : ℕ := c ^ 4 * (k + 1) ^ 3 + 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 + c ^ 2 + c + 1
  set R₁ : ℕ := 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 + 2 * c ^ 2 + 3 * c + 4
  have hr2_dvd : r ^ 2 ∣ R₀ + R₁ * r := by
    suffices hZ : (r : ℤ) ^ 2 ∣ ((R₀ : ℤ) + (R₁ : ℤ) * (r : ℤ)) by exact_mod_cast hZ
    have hdiff : (((c : ℤ) * ((r : ℤ) + 1) - ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) * ((c : ℤ) + ((r : ℤ) + 1))) ^ 2 -
        ((c : ℤ) * ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) - ((c : ℤ) + ((r : ℤ) + 1)) ^ 2) *
          (((c : ℤ) + ((r : ℤ) + 1)) * ((r : ℤ) + 1) - ((c : ℤ) * ((k : ℤ) + 1) + ((r : ℤ) + 1)) ^ 2)) -
        ((R₀ : ℤ) + (R₁ : ℤ) * (r : ℤ)) =
        (r : ℤ) ^ 2 * ((c : ℤ) ^ 2 + 3 * (c : ℤ) + 6 + (r : ℤ) * ((c : ℤ) + 4 + (r : ℤ))) := by
      dsimp only [R₀, R₁]; push_cast; ring
    exact (dvd_sub_right hdvd_raw).mp ⟨_, hdiff⟩
  have hr2_le : r ^ 2 ≤ R₀ + R₁ * r := Nat.le_of_dvd (by dsimp only [R₀]; positivity) hr2_dvd
  have hcq : 25 * (c * q ^ 3) ≤ 31 * r ^ 2 := by rw [← hc]; exact twentyfive_mul_phi3_le_31_n3 hr5
  have hkp : 4 * (k * p) < 5 * q ^ 4 := by
    rw [← hk]; exact four_mul_sigma_prime_pow_lt_five_mul_n3 hq hq5 4
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hc3 : c ^ 2 ≤ c ^ 3 := by nlinarith
  have hc4 : c ^ 3 ≤ c ^ 4 := by nlinarith
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  by_cases hsplit : R₁ * r ≤ R₀
  · left
    have hr2_le_2R₀ : r ^ 2 ≤ 36 * c ^ 4 * k ^ 3 := by
      have hkp3 : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by nlinarith
      have h3 : 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 ≤ 7 * c ^ 4 * k ^ 3 := by nlinarith
      have h4 : c ^ 2 + c + 1 ≤ 3 * c ^ 4 * k ^ 3 := by nlinarith
      have h5 : c ^ 4 * (k + 1) ^ 3 ≤ 8 * c ^ 4 * k ^ 3 := by
        calc c ^ 4 * (k + 1) ^ 3 ≤ c ^ 4 * (8 * k ^ 3) := Nat.mul_le_mul_left _ hkp3
          _ = 8 * c ^ 4 * k ^ 3 := by ring
      have hR₀ : R₀ ≤ 18 * c ^ 4 * k ^ 3 := by dsimp only [R₀]; linarith
      linarith
    have hchain : (25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3) < (31 ^ 4 * 5 ^ 3) * r ^ 8 := by
      have hpowc := Nat.pow_le_pow_left hcq 4
      have hpowk := Nat.pow_lt_pow_left hkp (by decide : 3 ≠ 0)
      have hmul : q ^ 12 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3)) <
          q ^ 12 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := by
        calc q ^ 12 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3))
            = (25 * (c * q ^ 3)) ^ 4 * (4 * (k * p)) ^ 3 := by ring
          _ < (31 * r ^ 2) ^ 4 * (5 * q ^ 4) ^ 3 :=
              Nat.mul_lt_mul_of_le_of_lt hpowc hpowk (by positivity)
          _ = q ^ 12 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcoef : 36 * (31 ^ 4 * 5 ^ 3) ≤ 256 * (25 ^ 4 * 4 ^ 3) := by norm_num
    have hmul : ((25 ^ 4 * 4 ^ 3) * r ^ 2) * p ^ 3 < ((25 ^ 4 * 4 ^ 3) * r ^ 2) * (256 * r ^ 6) := by
      calc ((25 ^ 4 * 4 ^ 3) * r ^ 2) * p ^ 3 = (25 ^ 4 * 4 ^ 3) * p ^ 3 * r ^ 2 := by ring
        _ ≤ (25 ^ 4 * 4 ^ 3) * p ^ 3 * (36 * c ^ 4 * k ^ 3) := Nat.mul_le_mul_left _ hr2_le_2R₀
        _ = 36 * ((25 ^ 4 * 4 ^ 3) * (c ^ 4 * k ^ 3 * p ^ 3)) := by ring
        _ < 36 * ((31 ^ 4 * 5 ^ 3) * r ^ 8) := Nat.mul_lt_mul_of_pos_left hchain (by decide)
        _ = (36 * (31 ^ 4 * 5 ^ 3)) * r ^ 8 := by ring
        _ ≤ (256 * (25 ^ 4 * 4 ^ 3)) * r ^ 8 := Nat.mul_le_mul_right _ hcoef
        _ = ((25 ^ 4 * 4 ^ 3) * r ^ 2) * (256 * r ^ 6) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · right
    have hr_le_2R₁ : r ≤ 32 * c ^ 3 * k ^ 2 := by
      have h1 : r ^ 2 < 2 * (R₁ * r) := by omega
      have h2 : r < 2 * R₁ := by
        have : r * r < r * (2 * R₁) := by linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hR₁ : R₁ ≤ 16 * c ^ 3 * k ^ 2 := by
        dsimp only [R₁]
        have ha : 3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 ≤ 7 * c ^ 3 * k ^ 2 := by nlinarith
        have hb : 2 * c ^ 2 + 3 * c + 4 ≤ 9 * c ^ 3 * k ^ 2 := by nlinarith
        linarith
      linarith
    have hchain : (25 ^ 3 * 4 ^ 2) * (c ^ 3 * k ^ 2 * p ^ 2 * q) < (31 ^ 3 * 5 ^ 2) * r ^ 6 := by
      have hpowc := Nat.pow_le_pow_left hcq 3
      have hpowk := Nat.pow_lt_pow_left hkp (by decide : 2 ≠ 0)
      have hmul : q ^ 8 * ((25 ^ 3 * 4 ^ 2) * (c ^ 3 * k ^ 2 * p ^ 2 * q)) <
          q ^ 8 * ((31 ^ 3 * 5 ^ 2) * r ^ 6) := by
        calc q ^ 8 * ((25 ^ 3 * 4 ^ 2) * (c ^ 3 * k ^ 2 * p ^ 2 * q))
            = (25 * (c * q ^ 3)) ^ 3 * (4 * (k * p)) ^ 2 := by ring
          _ < (31 * r ^ 2) ^ 3 * (5 * q ^ 4) ^ 2 :=
              Nat.mul_lt_mul_of_le_of_lt hpowc hpowk (by positivity)
          _ = q ^ 8 * ((31 ^ 3 * 5 ^ 2) * r ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcoef : 32 * (31 ^ 3 * 5 ^ 2) ≤ 128 * (25 ^ 3 * 4 ^ 2) := by norm_num
    have hmul : ((25 ^ 3 * 4 ^ 2) * r) * (p ^ 2 * q) <
        ((25 ^ 3 * 4 ^ 2) * r) * (128 * r ^ 5) := by
      calc ((25 ^ 3 * 4 ^ 2) * r) * (p ^ 2 * q) = (25 ^ 3 * 4 ^ 2) * (p ^ 2 * q) * r := by ring
        _ ≤ (25 ^ 3 * 4 ^ 2) * (p ^ 2 * q) * (32 * c ^ 3 * k ^ 2) := Nat.mul_le_mul_left _ hr_le_2R₁
        _ = 32 * ((25 ^ 3 * 4 ^ 2) * (c ^ 3 * k ^ 2 * p ^ 2 * q)) := by ring
        _ < 32 * ((31 ^ 3 * 5 ^ 2) * r ^ 6) := Nat.mul_lt_mul_of_pos_left hchain (by decide)
        _ = (32 * (31 ^ 3 * 5 ^ 2)) * r ^ 6 := by ring
        _ ≤ (128 * (25 ^ 3 * 4 ^ 2)) * r ^ 6 := Nat.mul_le_mul_right _ hcoef
        _ = ((25 ^ 3 * 4 ^ 2) * r) * (128 * r ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Pure-`ℕ` `f_q ≥ 1` Bound in `H1` (`q^fq ∣ h`)]**:
If `q ≥ 5` is prime, `1 ≤ fq ≤ 2 * e`, `q^fq ∣ p + 1`, and `p ∣ σ(q^(2*e))`, then
`3 * p < 5 * q ^ (2 * e - fq)` (hence `p < 2 * q ^ (2 * e - fq)`). -/
private theorem h1_fq_ge_one_p_bound
    {p q e fq : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (_hfq1 : 1 ≤ fq) (hfq_le : fq ≤ 2 * e)
    (hp_dvd : p ∣ σ 1 (q ^ (2 * e))) (hq_p1 : q ^ fq ∣ p + 1) :
    3 * p < 5 * q ^ (2 * e - fq) ∧ p < 2 * q ^ (2 * e - fq) := by
  obtain ⟨k, hk⟩ := hp_dvd
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [mul_zero] at hk; have := sigma_prime_pow_pos_n3 hq (e := 2 * e); omega
    · exact hp
  have hgeom : 1 + (q - 1) * (p * k) = q ^ (2 * e + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    rwa [hk] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k := le_trans (by omega) (Nat.mul_le_mul (by omega : 4 ≤ q - 1) hk_pos)
  have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (p + 1) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc q ^ (2 * e + 1) + ((q - 1) * k - 1)
        = (1 + (q - 1) * (p * k)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (p * k) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (p * k) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (p + 1) := by ring
  have hqfq_dvd : q ^ fq ∣ (q - 1) * k - 1 := by
    have hd1 : q ^ fq ∣ q ^ (2 * e + 1) := pow_dvd_pow q (by omega)
    have hd2 : q ^ fq ∣ (q - 1) * k * (p + 1) := dvd_mul_of_dvd_right hq_p1 _
    exact (Nat.dvd_add_right hd1).mp (hadd.symm ▸ hd2)
  obtain ⟨t, ht⟩ := hqfq_dvd
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hp
    · rw [mul_zero] at ht
      have hlt : 1 < (q - 1) * k := le_trans (by omega : 2 ≤ 4 * 1) (Nat.mul_le_mul (by omega) hk_pos)
      omega
    · exact hp
  have ht_ge : q - 2 ≤ t := by
    have hmod_q : q ^ fq % (q - 1) = 1 := by
      have h1 : q % (q - 1) = 1 := by
        have hq_eq : q = (q - 1) * 1 + 1 := by omega
        conv_lhs => arg 1; rw [hq_eq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q - 1)]
      rw [Nat.pow_mod, h1, one_pow, Nat.mod_eq_of_lt (by omega : 1 < q - 1)]
    have hteq : q ^ fq * t + 1 = (q - 1) * k := by omega
    have hmod0 : (q ^ fq * t + 1) % (q - 1) = 0 := by rw [hteq, Nat.mul_mod_right]
    have hmodt : (t + 1) % (q - 1) = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hmod_q, one_mul, Nat.mod_mod, ← Nat.add_mod] at hmod0
      exact hmod0
    have hdvd : q - 1 ∣ t + 1 := Nat.dvd_of_mod_eq_zero hmodt
    have hle : q - 1 ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) hdvd
    omega
  have hqk_ge : (q - 2) * q ^ fq ≤ (q - 1) * k := by
    have : (q - 2) * q ^ fq ≤ q ^ fq * t := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ ht_ge
    omega
  have h3p : 3 * p < 5 * q ^ (2 * e - fq) := by
    have hq_ratio : 3 * q ≤ 5 * (q - 2) := by omega
    have hpow : q ^ fq * q ^ (2 * e - fq) = q ^ (2 * e) := by rw [← pow_add, Nat.add_sub_of_le hfq_le]
    have hmul : ((q - 2) * q ^ fq) * (3 * p) < ((q - 2) * q ^ fq) * (5 * q ^ (2 * e - fq)) := by
      calc ((q - 2) * q ^ fq) * (3 * p) = 3 * ((q - 2) * q ^ fq * p) := by ring
        _ ≤ 3 * (((q - 1) * k) * p) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right p hqk_ge)
        _ = 3 * ((q - 1) * (p * k)) := by ring
        _ < 3 * q ^ (2 * e + 1) := by omega
        _ = (3 * q) * q ^ (2 * e) := by rw [pow_succ']; ring
        _ ≤ (5 * (q - 2)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hq_ratio
        _ = ((q - 2) * q ^ fq) * (5 * q ^ (2 * e - fq)) := by rw [← hpow]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h3p, by omega⟩

/-! ### Section 4 — Exhaustive `H1` (`2 ≤ e_q`) Closure to `9/16` (`< 2 ^ 24 * n ^ 9`) -/

/-- Master power-of-2 scaled reduction to `(radical n) ^ 16 < 2 ^ 24 * n ^ 9`. -/
private theorem rad_pow16_lt_2p24_of_scaled
    {n p m K Nval Kval M S extra : ℕ}
    (hK_pos : 0 < K) (hM_pos : 0 < M) (hn_pos : 0 < n) (hextra : 0 < extra)
    (hn1 : n = p * m ^ 2) (hrad_eq : radical n = p * radical m) (hK_eq : K * radical m = m)
    (hN : n = Nval) (hK : K = Kval) (hS : S < 24 * M)
    (hbound : p ^ (8 * M) * extra ≤ 2 ^ S * (Nval ^ M * Kval ^ (16 * M) * extra)) :
    (radical n) ^ 16 < 2 ^ 24 * n ^ 9 := by
  rw [← hN, ← hK] at hbound
  have h1 : p ^ (8 * M) ≤ 2 ^ S * (n ^ M * K ^ (16 * M)) := by
    have hmul : p ^ (8 * M) * extra ≤ (2 ^ S * (n ^ M * K ^ (16 * M))) * extra := by
      simpa only [mul_assoc] using hbound
    exact Nat.le_of_mul_le_mul_right hmul hextra
  have h2 : 2 ^ S < (2 ^ 24) ^ M := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hS
  have h3 : p ^ (8 * M) < (2 ^ 24) ^ M * n ^ M * K ^ (16 * M) := by
    calc p ^ (8 * M) ≤ 2 ^ S * (n ^ M * K ^ (16 * M)) := h1
      _ < (2 ^ 24) ^ M * (n ^ M * K ^ (16 * M)) :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos (pow_pos hn_pos M) (pow_pos hK_pos _))
      _ = (2 ^ 24) ^ M * n ^ M * K ^ (16 * M) := by ring
  exact rad_pow16_lt_of_p_pow_8M hK_pos hM_pos hn1 hrad_eq hK_eq h3

/-- Two distinct roots `x < y` of `X^2 + X + 1 ≡ 0 [MOD q]` satisfy `q < 2 * y`. -/
private theorem two_phi3_roots_lt {q x y : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hxy : x < y)
    (hx : q ∣ x ^ 2 + x + 1) (hy : q ∣ y ^ 2 + y + 1) : q < 2 * y := by
  have hsub : (y - x) * (x + y + 1) + (x ^ 2 + x + 1) = y ^ 2 + y + 1 := by
    zify [le_of_lt hxy]; ring
  have hdvd : q ∣ (y - x) * (x + y + 1) := (Nat.dvd_add_left hx).mp (hsub.symm ▸ hy)
  rcases hq.dvd_mul.mp hdvd with h1 | h2
  · have hle : q ≤ y - x := Nat.le_of_dvd (by omega) h1
    omega
  · have hle : q ≤ x + y + 1 := Nat.le_of_dvd (by omega) h2
    -- Note x < y; if x + 1 = y, then x + y + 1 = 2 * y = q? Impossible since q is odd (Wait: what if q = 2? q ≥ 5 below, or x + y + 1 = 2*y contradicts q ∣ 2*y for odd q!)
    by_cases h2y : x + y + 1 < 2 * y
    · omega
    · have hxy1 : y = x + 1 := by omega
      have h2ydvd : q ∣ 2 * y := by rwa [show x + y + 1 = 2 * y by omega] at h2
      rcases hq.dvd_mul.mp h2ydvd with hq2 | hqy
      · have : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
        omega
      · have h1 : q ∣ y ^ 2 + y := dvd_mul_of_dvd_right hqy (y + 1) |> fun h ↦ by
          convert h using 1; ring
        have hq1 : q ∣ 1 := (Nat.dvd_add_right h1).mp hy
        exact absurd hq1 hq.not_dvd_one

/-- Three distinct roots `x < y < z` of `X^2 + X + 1 ≡ 0 [MOD q]` satisfy `q < z`. -/
private theorem three_phi3_roots_lt {q x y z : ℕ} (hq : q.Prime) (hxy : x < y) (hyz : y < z)
    (hx : q ∣ x ^ 2 + x + 1) (hy : q ∣ y ^ 2 + y + 1) (hz : q ∣ z ^ 2 + z + 1) : q < z := by
  have hx_pos : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    subst hx0
    exact hq.not_dvd_one (by simpa using hx)
  have hdvd_pair : ∀ a b : ℕ, a < b → q ∣ a ^ 2 + a + 1 → q ∣ b ^ 2 + b + 1 →
      q ∣ b - a ∨ q ∣ a + b + 1 := fun a b hab ha hb ↦ by
    have hsub : (b - a) * (a + b + 1) + (a ^ 2 + a + 1) = b ^ 2 + b + 1 := by
      zify [le_of_lt hab]; ring
    exact hq.dvd_mul.mp ((Nat.dvd_add_left ha).mp (hsub.symm ▸ hb))
  rcases hdvd_pair x y hxy hx hy with h1 | h1
  · have : q ≤ y - x := Nat.le_of_dvd (by omega) h1; omega
  · rcases hdvd_pair x z (lt_trans hxy hyz) hx hz with h2 | h2
    · have : q ≤ z - x := Nat.le_of_dvd (by omega) h2; omega
    · have hdiff : (x + y + 1) + (z - y) = x + z + 1 := by omega
      have hzy : q ∣ z - y := (Nat.dvd_add_right h1).mp (hdiff.symm ▸ h2)
      have : q ≤ z - y := Nat.le_of_dvd (by omega) hzy
      omega

/-- Zero-Nagell-Ljunggren 4-line elimination for `H1 (e = 2, f_q = 0)`:
if `q^4 ∣ (r₁^2+r₁+1)*(r₂^2+r₂+1)` (`q, r₁, r₂ ≥ 5`) and `2 * h₁ ≤ p + 1 ≤ σ(q^4) + 1`,
then `¬ (r₁ ^ 2 * r₂ ^ 2 ∣ h₁)`. -/
private theorem not_r1_sq_r2_sq_dvd_h1_n3
    {p q r₁ r₂ h₁ : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr₁5 : 5 ≤ r₁) (hr₂5 : 5 ≤ r₂)
    (hh₁_pos : 0 < h₁) (hp_le : p ≤ σ 1 (q ^ 4)) (h2h₁ : 2 * h₁ ≤ p + 1)
    (hq4_dvd : q ^ 4 ∣ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) :
    ¬ (r₁ ^ 2 * r₂ ^ 2 ∣ h₁) := by
  intro hdvd
  have hle_h₁ : r₁ ^ 2 * r₂ ^ 2 ≤ h₁ := Nat.le_of_dvd hh₁_pos hdvd
  have h1 : 25 * (r₁ ^ 2 + r₁ + 1) ≤ 31 * r₁ ^ 2 := twentyfive_mul_phi3_le_31_n3 hr₁5
  have h2 : 25 * (r₂ ^ 2 + r₂ + 1) ≤ 31 * r₂ ^ 2 := twentyfive_mul_phi3_le_31_n3 hr₂5
  have hq4_le : 625 * q ^ 4 ≤ 961 * (r₁ ^ 2 * r₂ ^ 2) := by
    have hprod_le : q ^ 4 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) :=
      Nat.le_of_dvd (by positivity) hq4_dvd
    calc 625 * q ^ 4 ≤ 625 * ((r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) := Nat.mul_le_mul_left 625 hprod_le
      _ = (25 * (r₁ ^ 2 + r₁ + 1)) * (25 * (r₂ ^ 2 + r₂ + 1)) := by ring
      _ ≤ (31 * r₁ ^ 2) * (31 * r₂ ^ 2) := Nat.mul_le_mul h1 h2
      _ = 961 * (r₁ ^ 2 * r₂ ^ 2) := by ring
  have h625h₁ : 625 * h₁ ≤ 391 * q ^ 4 := by
    rw [sigma_one_prime_four_n3 hq] at hp_le
    have hq_poly : 625 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 2) ≤ 782 * q ^ 4 := by
      have hq2 : 5 * q ≤ q ^ 2 := by nlinarith
      have hq3 : 5 * q ^ 2 ≤ q ^ 3 := by nlinarith
      have hq4 : 5 * q ^ 3 ≤ q ^ 4 := by nlinarith
      have h2le : 2 * 625 ≤ 2 * q ^ 4 := by nlinarith
      nlinarith
    omega
  have hcontra : 390625 * q ^ 4 ≤ 375751 * q ^ 4 := by
    calc 390625 * q ^ 4 = 625 * (625 * q ^ 4) := by ring
      _ ≤ 625 * (961 * (r₁ ^ 2 * r₂ ^ 2)) := Nat.mul_le_mul_left 625 hq4_le
      _ = 961 * (625 * (r₁ ^ 2 * r₂ ^ 2)) := by ring
      _ ≤ 961 * (625 * h₁) := Nat.mul_le_mul_left 961 (Nat.mul_le_mul_left 625 hle_h₁)
      _ ≤ 961 * (391 * q ^ 4) := Nat.mul_le_mul_left 961 h625h₁
      _ = 375751 * q ^ 4 := by ring
  have hq4_pos : 0 < q ^ 4 := pow_pos hq.pos 4
  omega

/-- Zero-Nagell-Ljunggren 4-line elimination for partition `(4)`: `¬ (r ^ 2 ∣ h₁)`. -/
private theorem not_r_sq_dvd_h1_part4_n3
    {p q r h₁ : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r)
    (hh₁_pos : 0 < h₁) (hp_le : p ≤ σ 1 (q ^ 4)) (h2h₁ : 2 * h₁ ≤ p + 1)
    (hq4_dvd : q ^ 4 ∣ r ^ 2 + r + 1) : ¬ (r ^ 2 ∣ h₁) := by
  intro hdvd
  have hle_h₁ : r ^ 2 ≤ h₁ := Nat.le_of_dvd hh₁_pos hdvd
  have hq4_le : 25 * q ^ 4 ≤ 31 * r ^ 2 := by
    have h1 : q ^ 4 ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by positivity) hq4_dvd
    have h2 : 25 * (r ^ 2 + r + 1) ≤ 31 * r ^ 2 := twentyfive_mul_phi3_le_31_n3 hr5
    omega
  have h625h₁ : 625 * h₁ ≤ 391 * q ^ 4 := by
    rw [sigma_one_prime_four_n3 hq] at hp_le
    have hq2 : 5 * q ≤ q ^ 2 := by nlinarith
    have hq3 : 5 * q ^ 2 ≤ q ^ 3 := by nlinarith
    have hq4 : 5 * q ^ 3 ≤ q ^ 4 := by nlinarith
    have hq_poly : 625 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 2) ≤ 782 * q ^ 4 := by nlinarith
    omega
  have hcontra : 15625 * q ^ 4 ≤ 12121 * q ^ 4 := by
    calc 15625 * q ^ 4 = 625 * (25 * q ^ 4) := by ring
      _ ≤ 625 * (31 * r ^ 2) := Nat.mul_le_mul_left 625 hq4_le
      _ = 31 * (625 * r ^ 2) := by ring
      _ ≤ 31 * (625 * h₁) := Nat.mul_le_mul_left 31 (Nat.mul_le_mul_left 625 hle_h₁)
      _ ≤ 31 * (391 * q ^ 4) := Nat.mul_le_mul_left 31 h625h₁
      _ = 12121 * q ^ 4 := by ring
  have hq4_pos : 0 < q ^ 4 := pow_pos hq.pos 4
  omega

/-- Elementary partition of `∑ r ∈ S, f r = 4` (`∀ r ∈ S, 1 ≤ f r`) into the 5 partitions of 4. -/
private theorem sum_eq_four_partitions {S : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ r ∈ S, 1 ≤ f r) (hsum : ∑ r ∈ S, f r = 4) :
    (∃ r ∈ S, f r = 4) ∨
    (∃ r₁ ∈ S, ∃ r₂ ∈ S, r₁ ≠ r₂ ∧ f r₁ = 2 ∧ f r₂ = 2) ∨
    (∃ r₁ ∈ S, ∃ r₂ ∈ S, r₁ ≠ r₂ ∧ f r₁ = 3 ∧ f r₂ = 1) ∨
    (∃ r₁ ∈ S, ∃ r₂ ∈ S, ∃ r₃ ∈ S, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ f r₁ = 2 ∧ f r₂ = 1 ∧ f r₃ = 1) ∨
    (∃ r₁ ∈ S, ∃ r₂ ∈ S, ∃ r₃ ∈ S, ∃ r₄ ∈ S, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄) := by
  have hcard_le : S.card ≤ 4 := by
    have : S.card ≤ ∑ r ∈ S, f r := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hpos
    omega
  have hcard_pos : 1 ≤ S.card := by
    by_contra h0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum; omega
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · left
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at hsum
    exact ⟨r, Finset.mem_singleton_self r, hsum⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    rw [Finset.sum_pair hab] at hsum
    have ha := hpos a (Finset.mem_insert_self a {b})
    have hb := hpos b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hsplit : (f a = 2 ∧ f b = 2) ∨ (f a = 3 ∧ f b = 1) ∨ (f a = 1 ∧ f b = 3) := by omega
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; left
      exact ⟨a, by simp, b, by simp, hab, h1, h2⟩
    · right; right; left
      exact ⟨a, by simp, b, by simp, hab, h1, h2⟩
    · right; right; left
      exact ⟨b, by simp, a, by simp, hab.symm, h2, h1⟩
  · right; right; right; left
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    have ha_mem : a ∈ ({a, b, c} : Finset ℕ) := by simp
    have hb_mem : b ∈ ({a, b, c} : Finset ℕ) := by simp
    have hc_mem : c ∈ ({a, b, c} : Finset ℕ) := by simp
    have hsum3 : f a + f b + f c = 4 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
      omega
    have ha := hpos a ha_mem; have hb := hpos b hb_mem; have hc := hpos c hc_mem
    have hsplit : (f a = 2 ∧ f b = 1 ∧ f c = 1) ∨ (f b = 2 ∧ f a = 1 ∧ f c = 1) ∨
        (f c = 2 ∧ f a = 1 ∧ f b = 1) := by omega
    rcases hsplit with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨a, ha_mem, b, hb_mem, c, hc_mem, hab, hac, hbc, h1, h2, h3⟩
    · exact ⟨b, hb_mem, a, ha_mem, c, hc_mem, hab.symm, hbc, hac, h1, h2, h3⟩
    · exact ⟨c, hc_mem, a, ha_mem, b, hb_mem, hac.symm, hbc.symm, hab, h1, h2, h3⟩
  · right; right; right; right
    have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
    set r₁ := S.min' hne0
    have hr₁ : r₁ ∈ S := Finset.min'_mem S hne0
    set S' := S.erase r₁
    have hcard1 : S'.card = 3 := by rw [Finset.card_erase_of_mem hr₁, hc4]
    have hne1 : S'.Nonempty := Finset.card_pos.mp (by omega)
    set r₂ := S'.min' hne1
    have hr₂' : r₂ ∈ S' := Finset.min'_mem S' hne1
    have hr₂ : r₂ ∈ S := Finset.mem_of_mem_erase hr₂'
    have h12 : r₁ < r₂ := lt_of_le_of_ne (Finset.min'_le S r₂ hr₂) (Finset.mem_erase.mp hr₂').1.symm
    set S'' := S'.erase r₂
    have hcard2 : S''.card = 2 := by rw [Finset.card_erase_of_mem hr₂', hcard1]
    have hne2 : S''.Nonempty := Finset.card_pos.mp (by omega)
    set r₃ := S''.min' hne2
    have hr₃'' : r₃ ∈ S'' := Finset.min'_mem S'' hne2
    have hr₃' : r₃ ∈ S' := Finset.mem_of_mem_erase hr₃''
    have hr₃ : r₃ ∈ S := Finset.mem_of_mem_erase hr₃'
    have h23 : r₂ < r₃ := lt_of_le_of_ne (Finset.min'_le S' r₃ hr₃') (Finset.mem_erase.mp hr₃'').1.symm
    set S''' := S''.erase r₃
    have hcard3 : S'''.card = 1 := by rw [Finset.card_erase_of_mem hr₃'', hcard2]
    obtain ⟨r₄, hr₄_eq⟩ := Finset.card_eq_one.mp hcard3
    have hr₄''' : r₄ ∈ S''' := hr₄_eq ▸ Finset.mem_singleton_self r₄
    have hr₄'' : r₄ ∈ S'' := Finset.mem_of_mem_erase hr₄'''
    have hr₄' : r₄ ∈ S' := Finset.mem_of_mem_erase hr₄''
    have hr₄ : r₄ ∈ S := Finset.mem_of_mem_erase hr₄'
    have h34 : r₃ < r₄ := lt_of_le_of_ne (Finset.min'_le S'' r₄ hr₄'') (Finset.mem_erase.mp hr₄''').1.symm
    exact ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, r₄, hr₄, h12, h23, h34⟩

/-- Helper for `H1 (e = 2, f_q = 0, c = 4, part (3, 1))`: extracts the exact `h₁`-valuation bounds
for two distinct primes `r₁, r₂ ∈ D.S₁`. -/
private theorem h1_two_prime_val_bounds {n : ℕ} {P : OddPerfectParams n} (D : M1M2Decomp P)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ D.S₁) (hr₂ : r₂ ∈ D.S₁) (hne : r₁ ≠ r₂) :
    let v₁ := D.h₁.factorization r₁
    let v₂ := D.h₁.factorization r₂
    v₁ ≤ 2 ∧ v₂ ≤ 2 ∧
    r₁ ^ v₁ * r₂ ^ v₂ ∣ D.h₁ ∧
    r₁ ^ v₁ * r₂ ^ v₂ ≤ D.h₁ ∧
    r₁ ^ (2 - v₁) * r₂ ^ (2 - v₂) * D.h₁ ≤ D.M₁ ^ 2 ∧
    r₁ * r₂ ≤ D.M₁ := by
  intro v₁ v₂
  have hr₁p : r₁.Prime := (D.hS₁_mod3 r₁ hr₁).1
  have hr₂p : r₂.Prime := (D.hS₁_mod3 r₂ hr₂).1
  have hM₁_2 : (D.M₁ ^ 2).factorization r₁ = 2 ∧ (D.M₁ ^ 2).factorization r₂ = 2 := by
    constructor <;> (rw [Nat.factorization_pow, smul_apply, smul_eq_mul, D.hM₁_fact]; simp [hr₁, hr₂])
  have hle_all : ∀ x, D.h₁.factorization x ≤ (D.M₁ ^ 2).factorization x :=
    (Nat.factorization_le_iff_dvd D.hh₁_pos.ne' (pow_ne_zero 2 D.hM₁_pos.ne')).mpr D.hh₁_dvd
  have hv₁ : v₁ ≤ 2 := by have := hle_all r₁; omega
  have hv₂ : v₂ ≤ 2 := by have := hle_all r₂; omega
  have hdvd₁ : r₁ ^ v₁ ∣ D.h₁ := Nat.ordProj_dvd D.h₁ r₁
  have hdvd₂ : r₂ ^ v₂ ∣ D.h₁ := Nat.ordProj_dvd D.h₁ r₂
  have hcop : Nat.Coprime (r₁ ^ v₁) (r₂ ^ v₂) :=
    ((Nat.coprime_primes hr₁p hr₂p).mpr hne).pow v₁ v₂
  have hmul_dvd : r₁ ^ v₁ * r₂ ^ v₂ ∣ D.h₁ := hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
  have hmul_le : r₁ ^ v₁ * r₂ ^ v₂ ≤ D.h₁ := Nat.le_of_dvd D.hh₁_pos hmul_dvd
  have hcomp_dvd : r₁ ^ (2 - v₁) * r₂ ^ (2 - v₂) * D.h₁ ∣ D.M₁ ^ 2 := by
    have hne_pow : r₁ ^ (2 - v₁) * r₂ ^ (2 - v₂) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hr₁p.ne_zero) (pow_ne_zero _ hr₂p.ne_zero)
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hne_pow D.hh₁_pos.ne') (pow_ne_zero 2 D.hM₁_pos.ne')]
    intro x
    rw [Nat.factorization_mul hne_pow D.hh₁_pos.ne', add_apply,
      Nat.factorization_mul (pow_ne_zero _ hr₁p.ne_zero) (pow_ne_zero _ hr₂p.ne_zero), add_apply,
      hr₁p.factorization_pow, hr₂p.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hx1 : x = r₁
    · subst hx1
      simp only [↓reduceIte, hne, add_zero]
      have := hM₁_2.1; dsimp only [v₁]; omega
    · by_cases hx2 : x = r₂
      · subst hx2
        simp only [hx1, ↓reduceIte, zero_add]
        have := hM₁_2.2; dsimp only [v₂]; omega
      · simp only [hx1, hx2, ↓reduceIte, zero_add]
        exact hle_all x
  have hpair_dvd : r₁ * r₂ ∣ D.M₁ := by
    have hsub : ({r₁, r₂} : Finset ℕ) ⊆ D.S₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [D.hM₁_def]
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub
    rwa [Finset.prod_pair hne] at h1
  exact ⟨hv₁, hv₂, hmul_dvd, hmul_le, Nat.le_of_dvd (pow_pos D.hM₁_pos 2) hcomp_dvd,
    Nat.le_of_dvd D.hM₁_pos hpair_dvd⟩

/-- Exhaustive `H1` (`e_q ≥ 2`) branch closure to `(radical n) ^ 16 < 2 ^ 24 * n ^ 9`. -/
private theorem not3_branch_H1_nine_sixteenths
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (D : M1M2Decomp P)
    {q : ℕ} (hqS₂ : q ∈ D.S₂) (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (radical n) ^ 16 < 2 ^ 24 * n ^ 9 := by
  have hn_pos : 0 < n := hperf.2
  obtain ⟨hn1, hp1, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_m : q ∈ P.m.primeFactors := by rw [D.hS₂_def] at hqS₂; exact (Finset.mem_filter.mp hqS₂).1
  have hqe2 : 2 ≤ P.m.factorization q := by rw [D.hS₂_def] at hqS₂; exact (Finset.mem_filter.mp hqS₂).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have hq5 : 5 ≤ q := ge_five_of_mem_m_not3 hodd hnot3 P hq_m
  set e : ℕ := P.m.factorization q
  -- Split M₂ = q^e * W, K = q^(e-1) * KW, h₂ = h₂B * h₂W
  have hsplit := split_M2_subset D {q} (Finset.singleton_subset_iff.mpr hqS₂)
  dsimp only at hsplit
  simp only [Finset.prod_singleton] at hsplit
  rcases hsplit with ⟨_, hW_pos, _, hKW_pos, hh₂B_pos, hh₂W_pos, hM₂_eq, hK_eq_split, hcop_qW,
    hW_le_KW2, hh₂_eq, hh₂B_dvd, hh₂W_dvd, hh₂W_le⟩
  set W : ℕ := ∏ x ∈ D.S₂ \ {q}, x ^ P.m.factorization x
  set KW : ℕ := ∏ x ∈ D.S₂ \ {q}, x ^ (P.m.factorization x - 1)
  set h₂B : ℕ := Nat.gcd D.h₂ ((q ^ e) ^ 2)
  set h₂W : ℕ := Nat.gcd D.h₂ (W ^ 2)
  change D.M₂ = q ^ e * W at hM₂_eq
  change D.K = q ^ (e - 1) * KW at hK_eq_split
  have hM₁p : 0 < D.M₁ := D.hM₁_pos
  have hh₁p : 0 < D.h₁ := D.hh₁_pos
  have hqp : 0 < q := hq_prime.pos
  have hpp : 0 < P.p := P.hp_prime.pos
  have hN_eq : n = P.p * D.M₁ ^ 2 * q ^ (2 * e) * W ^ 2 := by
    calc n = P.p * P.m ^ 2 := hn1
      _ = P.p * (D.M₁ * (q ^ e * W)) ^ 2 := by rw [D.hm_eq, hM₂_eq]
      _ = P.p * D.M₁ ^ 2 * (q ^ e) ^ 2 * W ^ 2 := by ring
      _ = P.p * D.M₁ ^ 2 * q ^ (2 * e) * W ^ 2 := by rw [← pow_mul, mul_comm e 2]
  have hK_eq2 : D.K = q ^ (e - 1) * KW := hK_eq_split
  have hp_lt_2q : P.p < 2 * q ^ (2 * e) :=
    lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hq_prime) hp_dvd)
      (sigma_prime_pow_lt_two_mul_n3 hq_prime (by omega) _)
  have hp_le_2h : P.p ≤ 2 * (D.h₁ * h₂B * h₂W) := by
    have : P.p + 1 = 2 * (D.h₁ * h₂B * h₂W) := by
      rw [← D.hh_def, D.hh_eq, hh₂_eq] at hp1; linarith
    omega
  have hh₁_le : D.h₁ ≤ D.M₁ ^ 2 := Nat.le_of_dvd (pow_pos D.hM₁_pos 2) D.hh₁_dvd
  obtain ⟨hσM₁_dvd_raw, hM₁_h₂_le⟩ := h1_sigma_M1_mul_h2_dvd hα1 D hqS₂ hp_dvd
  -- Extract fq such that h₂B = q ^ fq with fq ≤ 2 * e
  have hh₂B_dvd_q2e : h₂B ∣ q ^ (2 * e) := by
    have : (q ^ e) ^ 2 = q ^ (2 * e) := by rw [← pow_mul, mul_comm]
    rwa [← this]
  obtain ⟨fq, hfq_le, hfq_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hh₂B_dvd_q2e
  have hqfq_dvd_p1 : q ^ fq ∣ P.p + 1 := by
    have hd1 : q ^ fq ∣ D.h₂ := hfq_eq ▸ ⟨h₂W, hh₂_eq⟩
    have hd2 : D.h₂ ∣ D.h := ⟨D.h₁, by rw [mul_comm, D.hh_eq]⟩
    exact dvd_trans (dvd_trans hd1 hd2) ⟨2, by rw [mul_comm, D.hh_def]; exact hp1⟩
  -- Branch 2a: 4 ≤ e (3-line uniform proof!)
  by_cases he4 : 4 ≤ e
  · refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos (by positivity : 0 < 1)
      hn1 hrad_eq D.hK_eq hN_eq hK_eq2 (S := 7) (by decide) ?_
    rw [mul_one, pow_one, mul_one, mul_one, mul_one]
    have hp7 : P.p ^ 7 ≤ (2 * q ^ (2 * e)) ^ 7 := Nat.pow_le_pow_left (le_of_lt hp_lt_2q) 7
    have hqpow : q ^ (14 * e) ≤ q ^ (2 * e) * q ^ (16 * (e - 1)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hq_prime.pos (by omega)
    have hM1W : 1 ≤ D.M₁ ^ 2 * W ^ 2 * KW ^ 16 := Nat.succ_le_of_lt (by positivity)
    calc P.p ^ 8 = P.p ^ 7 * P.p := by ring
      _ ≤ (2 * q ^ (2 * e)) ^ 7 * P.p := Nat.mul_le_mul_right P.p hp7
      _ = 2 ^ 7 * q ^ (14 * e) * P.p := by rw [mul_pow, ← pow_mul, show 2 * e * 7 = 14 * e by ring]
      _ ≤ 2 ^ 7 * (q ^ (2 * e) * q ^ (16 * (e - 1))) * P.p :=
          Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left (2 ^ 7) hqpow)
      _ = 2 ^ 7 * (P.p * q ^ (2 * e) * (q ^ (e - 1)) ^ 16) * 1 := by
          rw [← pow_mul, mul_comm (e - 1) 16]; ring
      _ ≤ 2 ^ 7 * (P.p * q ^ (2 * e) * (q ^ (e - 1)) ^ 16) * (D.M₁ ^ 2 * W ^ 2 * KW ^ 16) :=
          Nat.mul_le_mul_left _ hM1W
      _ = 2 ^ 7 * (P.p * D.M₁ ^ 2 * q ^ (2 * e) * W ^ 2 * (q ^ (e - 1) * KW) ^ 16) := by ring
  · by_cases he3 : e = 3
    · -- Branch 2b/2c: e = 3
      have hN3 : n = P.p * D.M₁ ^ 2 * q ^ 6 * W ^ 2 := by
        calc n = P.p * D.M₁ ^ 2 * q ^ (2 * e) * W ^ 2 := hN_eq
          _ = P.p * D.M₁ ^ 2 * q ^ 6 * W ^ 2 := by rw [he3]
      have hK3 : D.K = q ^ 2 * KW := by rw [hK_eq2, he3]
      by_cases hfq0 : fq = 0
      · -- e = 3, fq = 0 (M = 3, S = 21 < 72)
        have hh₂B1 : h₂B = 1 := by rw [hfq_eq, hfq0, pow_zero]
        have hp_h : P.p ≤ 2 * (D.h₁ * h₂W) := by simpa only [hh₂B1, mul_one] using hp_le_2h
        have hp_q6 : P.p ≤ 2 * q ^ 6 := by rw [he3] at hp_lt_2q; exact le_of_lt hp_lt_2q
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
          (extra := D.h₁ ^ 2 * h₂W ^ 2) (by positivity) hn1 hrad_eq D.hK_eq hN3 hK3 (S := 21) (by decide) ?_
        have h1 := Nat.pow_le_pow_left hp_q6 19
        have h2 := Nat.pow_le_pow_left hh₁_le 2
        have h3 := Nat.pow_le_pow_left hh₂W_le 2
        have h4 := Nat.pow_le_pow_left hp_h 2
        have hslack : 1 ≤ D.M₁ ^ 2 * W ^ 2 * KW ^ 48 := Nat.succ_le_of_lt (by positivity)
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        calc P.p ^ (8 * 3) * (D.h₁ ^ 2 * h₂W ^ 2)
            = P.p ^ 19 * D.h₁ ^ 2 * h₂W ^ 2 * P.p ^ 2 * P.p ^ 3 := by ring
          _ ≤ (2 * q ^ 6) ^ 19 * (D.M₁ ^ 2) ^ 2 * (W ^ 2) ^ 2 * (2 * (D.h₁ * h₂W)) ^ 2 * P.p ^ 3 :=
              Nat.mul_le_mul_right (P.p ^ 3) hcomb
          _ = 2 ^ 21 * (P.p ^ 3 * D.M₁ ^ 4 * q ^ 114 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2)) * 1 := by ring
          _ ≤ 2 ^ 21 * (P.p ^ 3 * D.M₁ ^ 4 * q ^ 114 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2)) *
                (D.M₁ ^ 2 * W ^ 2 * KW ^ 48) := Nat.mul_le_mul_left _ hslack
          _ = 2 ^ 21 * ((P.p * D.M₁ ^ 2 * q ^ 6 * W ^ 2) ^ 3 * (q ^ 2 * KW) ^ (16 * 3) *
                (D.h₁ ^ 2 * h₂W ^ 2)) := by ring
      · -- e = 3, fq ≥ 1 (M = 1, S = 7 < 24)
        have hfq1 : 1 ≤ fq := by omega
        have hp_q5 : P.p ≤ 2 * q ^ 5 := by
          have h := (h1_fq_ge_one_p_bound hq_prime hq5 hfq1 hfq_le hp_dvd hqfq_dvd_p1).2
          exact le_of_lt (lt_of_lt_of_le h (Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right hq_prime.pos (by omega))))
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos (by positivity : 0 < 1)
          hn1 hrad_eq D.hK_eq hN3 hK3 (S := 7) (by decide) ?_
        rw [mul_one, pow_one, mul_one, mul_one, mul_one]
        have h1 := Nat.pow_le_pow_left hp_q5 7
        have hslack : 1 ≤ D.M₁ ^ 2 * W ^ 2 * q ^ 3 * KW ^ 16 := Nat.succ_le_of_lt (by positivity)
        calc P.p ^ 8 = P.p ^ 7 * P.p := by ring
          _ ≤ (2 * q ^ 5) ^ 7 * P.p := Nat.mul_le_mul_right P.p h1
          _ = 2 ^ 7 * (P.p * q ^ 35) * 1 := by ring
          _ ≤ 2 ^ 7 * (P.p * q ^ 35) * (D.M₁ ^ 2 * W ^ 2 * q ^ 3 * KW ^ 16) :=
              Nat.mul_le_mul_left _ hslack
          _ = 2 ^ 7 * (P.p * D.M₁ ^ 2 * q ^ 6 * W ^ 2 * (q ^ 2 * KW) ^ 16) := by ring
    · -- Remaining case: e = 2!
      have he2 : e = 2 := by omega
      have hN2 : n = P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 := by
        calc n = P.p * D.M₁ ^ 2 * q ^ (2 * e) * W ^ 2 := hN_eq
          _ = P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 := by rw [he2]
      have hK2 : D.K = q * KW := by rw [hK_eq2, he2, show 2 - 1 = 1 by decide, pow_one]
      have hp_q4 : P.p ≤ 2 * q ^ 4 := by rw [he2] at hp_lt_2q; exact le_of_lt hp_lt_2q
      have hM₁_h₂W_le : D.M₁ ^ 2 * h₂W ≤ q ^ (4 - fq) * W ^ 2 := by
        have hmul : q ^ fq * (D.M₁ ^ 2 * h₂W) ≤ q ^ fq * (q ^ (4 - fq) * W ^ 2) := by
          have hpow : q ^ fq * q ^ (4 - fq) = q ^ 4 := by rw [← pow_add]; congr 1; omega
          calc q ^ fq * (D.M₁ ^ 2 * h₂W) = D.M₁ ^ 2 * (h₂B * h₂W) := by rw [hfq_eq]; ring
            _ = D.M₁ ^ 2 * D.h₂ := by rw [← hh₂_eq]
            _ ≤ D.M₂ ^ 2 := hM₁_h₂_le
            _ = q ^ 4 * W ^ 2 := by rw [hM₂_eq, he2]; ring
            _ = q ^ fq * (q ^ (4 - fq) * W ^ 2) := by rw [← hpow]; ring
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos hq_prime.pos fq)
      by_cases hfq2 : 2 ≤ fq
      · -- Branch 3a: e = 2, fq ≥ 2 (exact Tier C up to const, M = 1, S = 8 < 24)
        have hp_q2 : P.p ≤ 2 * q ^ 2 := by
          have h := (h1_fq_ge_one_p_bound hq_prime hq5 (by omega) hfq_le hp_dvd hqfq_dvd_p1).2
          exact le_of_lt (lt_of_lt_of_le h (Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right hq_prime.pos (by omega))))
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos (by positivity : 0 < 1)
          hn1 hrad_eq D.hK_eq hN2 hK2 (S := 8) (by decide) ?_
        rw [mul_one, pow_one, mul_one, mul_one, mul_one]
        have h1 := Nat.pow_le_pow_left hp_q2 8
        have hslack : 1 ≤ P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * KW ^ 16 := Nat.succ_le_of_lt (by positivity)
        calc P.p ^ 8 ≤ (2 * q ^ 2) ^ 8 := h1
          _ = 2 ^ 8 * q ^ 16 * 1 := by ring
          _ ≤ 2 ^ 8 * q ^ 16 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * KW ^ 16) :=
              Nat.mul_le_mul_left _ hslack
          _ = 2 ^ 8 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16) := by ring
      · by_cases hfq1 : fq = 1
        · -- Branch 3b: e = 2, fq = 1 (M = 2, S = 14 < 48)
          have hh₂Bq : h₂B = q := by rw [hfq_eq, hfq1, pow_one]
          have hp_h : P.p ≤ 2 * (D.h₁ * q * h₂W) := by simpa only [hh₂Bq] using hp_le_2h
          have hp_q3 : P.p ≤ 2 * q ^ 3 := by
            have h := (h1_fq_ge_one_p_bound hq_prime hq5 (by omega) hfq_le hp_dvd hqfq_dvd_p1).2
            rw [he2, hfq1] at h; exact le_of_lt h
          refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 2) hn_pos
            (extra := D.h₁ * h₂W) (by positivity) hn1 hrad_eq D.hK_eq hN2 hK2 (S := 14) (by decide) ?_
          have h1 := Nat.pow_le_pow_left hp_q3 13
          have hslack : 1 ≤ D.M₁ ^ 2 * W ^ 2 * KW ^ 32 := Nat.succ_le_of_lt (by positivity)
          have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hh₁_le) hh₂W_le) hp_h
          calc P.p ^ (8 * 2) * (D.h₁ * h₂W)
              = P.p ^ 13 * D.h₁ * h₂W * P.p * P.p ^ 2 := by ring
            _ ≤ (2 * q ^ 3) ^ 13 * D.M₁ ^ 2 * W ^ 2 * (2 * (D.h₁ * q * h₂W)) * P.p ^ 2 :=
                Nat.mul_le_mul_right (P.p ^ 2) hcomb
            _ = 2 ^ 14 * (P.p ^ 2 * D.M₁ ^ 2 * q ^ 40 * W ^ 2 * (D.h₁ * h₂W)) * 1 := by ring
            _ ≤ 2 ^ 14 * (P.p ^ 2 * D.M₁ ^ 2 * q ^ 40 * W ^ 2 * (D.h₁ * h₂W)) *
                  (D.M₁ ^ 2 * W ^ 2 * KW ^ 32) := Nat.mul_le_mul_left _ hslack
            _ = 2 ^ 14 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 2 * (q * KW) ^ (16 * 2) *
                  (D.h₁ * h₂W)) := by ring
        · -- Branch 3c / 3d / 3e: e = 2, fq = 0 (q ∤ h₂, so h₂ = h₂W ≤ W^2)!
          have hfq0 : fq = 0 := by omega
          have hh₂B1 : h₂B = 1 := by rw [hfq_eq, hfq0, pow_zero]
          have hh₂_eqW : D.h₂ = h₂W := by rw [hh₂_eq, hh₂B1, one_mul]
          have hp_h : P.p ≤ 2 * (D.h₁ * h₂W) := by simpa only [hh₂B1, mul_one] using hp_le_2h
          have hM₁h₂W_4 : D.M₁ ^ 2 * h₂W ≤ q ^ 4 * W ^ 2 := by simpa only [hfq0] using hM₁_h₂W_le
          have hσM₁_dvd : σ 1 (D.M₁ ^ 2) * h₂W ∣ q ^ 4 * W ^ 2 := by
            rw [hh₂_eqW, hM₂_eq, he2, mul_pow, ← pow_mul] at hσM₁_dvd_raw
            exact hσM₁_dvd_raw
          have hσM₁_pos : 0 < σ 1 (D.M₁ ^ 2) := lt_of_lt_of_le (pow_pos D.hM₁_pos 2) D.hM₁_sq_le_σ
          have hq_ndvd_W : ¬ (q ∣ W) := by
            intro hqW
            have hcop_q : Nat.Coprime q W := hcop_qW.coprime_dvd_left (dvd_pow_self q (by omega))
            exact hq_prime.not_dvd_one (hcop_q.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqW)
          have hq_ndvd_h₂W : ¬ (q ∣ h₂W) := fun h ↦
            hq_ndvd_W (hq_prime.dvd_of_dvd_pow (dvd_trans h hh₂W_dvd))
          set c : ℕ := (σ 1 (D.M₁ ^ 2)).factorization q
          have hc_le4 : c ≤ 4 := by
            have hle := (Nat.factorization_le_iff_dvd (Nat.mul_pos hσM₁_pos hh₂W_pos).ne'
              (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos hW_pos 2)).ne').mpr hσM₁_dvd q
            rw [Nat.factorization_mul hσM₁_pos.ne' hh₂W_pos.ne', add_apply,
              Nat.factorization_mul (pow_pos hq_prime.pos 4).ne' (pow_pos hW_pos 2).ne', add_apply,
              hq_prime.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_pow, smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hq_ndvd_W] at hle
            dsimp only [c]; omega
          by_cases hc3 : c ≤ 3
          · -- Branch 3c: c ≤ 3 (M = 1, S = 7 < 24)
            have hσM₁_dvd3 : σ 1 (D.M₁ ^ 2) * h₂W ∣ q ^ 3 * W ^ 2 := by
              rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hσM₁_pos hh₂W_pos).ne'
                (Nat.mul_pos (pow_pos hq_prime.pos 3) (pow_pos hW_pos 2)).ne']
              intro x
              have hle4 := (Nat.factorization_le_iff_dvd (Nat.mul_pos hσM₁_pos hh₂W_pos).ne'
                (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos hW_pos 2)).ne').mpr hσM₁_dvd x
              by_cases hxq : x = q
              · subst hxq
                rw [Nat.factorization_mul hσM₁_pos.ne' hh₂W_pos.ne', add_apply,
                  Nat.factorization_eq_zero_of_not_dvd hq_ndvd_h₂W, add_zero,
                  Nat.factorization_mul (pow_pos hq_prime.pos 3).ne' (pow_pos hW_pos 2).ne',
                  add_apply, hq_prime.factorization_pow, Finsupp.single_eq_same]
                dsimp only [c] at hc3; omega
              · have hq0 : ∀ k, (q ^ k).factorization x = 0 := fun k ↦ by
                  rw [hq_prime.factorization_pow, Finsupp.single_apply]
                  simp only [hxq, ↓reduceIte]
                rw [Nat.factorization_mul (pow_pos hq_prime.pos 3).ne' (pow_pos hW_pos 2).ne',
                  add_apply, hq0 3]
                rw [Nat.factorization_mul (pow_pos hq_prime.pos 4).ne' (pow_pos hW_pos 2).ne',
                  add_apply, hq0 4] at hle4
                exact hle4
            have hM₁_3 : D.M₁ ^ 2 * h₂W ≤ q ^ 3 * W ^ 2 :=
              le_trans (Nat.mul_le_mul_right h₂W D.hM₁_sq_le_σ)
                (Nat.le_of_dvd (Nat.mul_pos (pow_pos hq_prime.pos 3) (pow_pos hW_pos 2)) hσM₁_dvd3)
            refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
              (extra := D.h₁ ^ 5 * h₂W ^ 5 * D.M₁ ^ 8 * W ^ 8) (by positivity)
              hn1 hrad_eq D.hK_eq hN2 hK2 (S := 7) (by decide) ?_
            rw [mul_one, pow_one, mul_one]
            have h1 := Nat.pow_le_pow_left hp_q4 2
            have h2 := Nat.pow_le_pow_left hh₁_le 5
            have h3 := Nat.pow_le_pow_left hM₁_3 4
            have h4 := Nat.pow_le_pow_left hW_le_KW2 8
            have h5 := Nat.pow_le_pow_left hp_h 5
            have hcomb := Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hh₂W_le) h4) h5
            calc P.p ^ 8 * (D.h₁ ^ 5 * h₂W ^ 5 * D.M₁ ^ 8 * W ^ 8)
                = P.p ^ 2 * D.h₁ ^ 5 * (D.M₁ ^ 2 * h₂W) ^ 4 * h₂W * W ^ 8 * P.p ^ 5 * P.p := by ring
              _ ≤ (2 * q ^ 4) ^ 2 * (D.M₁ ^ 2) ^ 5 * (q ^ 3 * W ^ 2) ^ 4 * W ^ 2 *
                    (KW ^ 2) ^ 8 * (2 * (D.h₁ * h₂W)) ^ 5 * P.p :=
                  Nat.mul_le_mul_right P.p hcomb
              _ = 2 ^ 7 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16 *
                    (D.h₁ ^ 5 * h₂W ^ 5 * D.M₁ ^ 8 * W ^ 8)) := by ring
          · -- Branch 3d / 3e: c = 4! Partition of 4 across S_q!
            have hc4 : c = 4 := by omega
            set S_q : Finset ℕ := D.S₁.filter (fun r ↦ 1 ≤ (r ^ 2 + r + 1).factorization q)
            have hsum4 : ∑ r ∈ S_q, (r ^ 2 + r + 1).factorization q = 4 := by
              have hall : ∑ r ∈ D.S₁, (r ^ 2 + r + 1).factorization q = 4 := by
                have h1 : (σ 1 (D.M₁ ^ 2)).factorization q =
                    ∑ r ∈ D.S₁, (r ^ 2 + r + 1).factorization q := by
                  rw [D.hσM₁_prod]
                  exact Nat.factorization_prod_apply fun r _ ↦ by positivity
                dsimp only [c] at hc4; omega
              have hsub_eq : ∑ r ∈ S_q, (r ^ 2 + r + 1).factorization q =
                  ∑ r ∈ D.S₁, (r ^ 2 + r + 1).factorization q := by
                refine Finset.sum_subset (Finset.filter_subset _ D.S₁) fun r hr hnot ↦ ?_
                have hlt : ¬ (1 ≤ (r ^ 2 + r + 1).factorization q) := fun h ↦
                  hnot (Finset.mem_filter.mpr ⟨hr, h⟩)
                omega
              rw [hsub_eq, hall]
            have hS_q_pos : ∀ r ∈ S_q, 1 ≤ (r ^ 2 + r + 1).factorization q := fun r hr ↦
              (Finset.mem_filter.mp hr).2
            have hp_le_σ4 : P.p ≤ σ 1 (q ^ 4) := by
              rw [he2] at hp_dvd; exact Nat.le_of_dvd (sigma_prime_pow_pos_n3 hq_prime) hp_dvd
            have h2h₁_le : 2 * D.h₁ ≤ P.p + 1 := by
              have : 2 * D.h₁ ≤ 2 * (D.h₁ * D.h₂) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right D.h₁ D.hh₂_pos)
              rw [← D.hh_eq, D.hh_def] at this; omega
            rcases sum_eq_four_partitions hS_q_pos hsum4 with
              ⟨r, hr, hfr4⟩ | ⟨r₁, hr₁, r₂, hr₂, hne12, hf1, hf2⟩ |
              ⟨r₁, hr₁, r₂, hr₂, hne12, hf1, hf2⟩ |
              ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23, hf1, hf2, hf3⟩ |
              ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, r₄, hr₄, h12, h23, h34⟩
            · -- Partition (4): q^4 ∣ r^2 + r + 1
              have hrS₁ : r ∈ D.S₁ := (Finset.mem_filter.mp hr).1
              obtain ⟨hrp, hr5, _⟩ := D.hS₁_mod3 r hrS₁
              have hq4_dvd : q ^ 4 ∣ r ^ 2 + r + 1 :=
                (hq_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
              have hnr2 : ¬ (r ^ 2 ∣ D.h₁) :=
                not_r_sq_dvd_h1_part4_n3 hq_prime hq5 hr5 D.hh₁_pos hp_le_σ4 h2h₁_le hq4_dvd
              have hr_h₁_le : r * D.h₁ ≤ D.M₁ ^ 2 := by
                have hv_le1 : D.h₁.factorization r ≤ 1 := by
                  by_contra h2
                  exact hnr2 ((hrp.pow_dvd_iff_le_factorization D.hh₁_pos.ne').mpr (by omega))
                have hdvd : r * D.h₁ ∣ D.M₁ ^ 2 := by
                  rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hrp.pos D.hh₁_pos).ne'
                    (pow_ne_zero 2 D.hM₁_pos.ne')]
                  intro x
                  have hle := (Nat.factorization_le_iff_dvd D.hh₁_pos.ne'
                    (pow_ne_zero 2 D.hM₁_pos.ne')).mpr D.hh₁_dvd x
                  rw [Nat.factorization_mul hrp.ne_zero D.hh₁_pos.ne', add_apply, hrp.factorization,
                    Finsupp.single_apply]
                  by_cases hrx : x = r
                  · subst hrx
                    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, D.hM₁_fact]
                    simp only [hrS₁, ↓reduceIte, mul_one]; omega
                  · simp only [hrx, ↓reduceIte, zero_add]; exact hle
                exact Nat.le_of_dvd (pow_pos D.hM₁_pos 2) hdvd
              have hq4_lt_2r2 : q ^ 4 ≤ 2 * r ^ 2 :=
                le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq4_dvd)
                  (phi3_lt_two_mul_sq_n3 (by omega)))
              have hh₁2_q4 : D.h₁ ^ 2 * q ^ 4 ≤ 2 * D.M₁ ^ 4 := by
                have hsq := Nat.pow_le_pow_left hr_h₁_le 2
                have hmul : r ^ 2 * (D.h₁ ^ 2 * q ^ 4) ≤ r ^ 2 * (2 * D.M₁ ^ 4) := by
                  calc r ^ 2 * (D.h₁ ^ 2 * q ^ 4) = (r * D.h₁) ^ 2 * q ^ 4 := by ring
                    _ ≤ (D.M₁ ^ 2) ^ 2 * (2 * r ^ 2) := Nat.mul_le_mul hsq hq4_lt_2r2
                    _ = r ^ 2 * (2 * D.M₁ ^ 4) := by ring
                exact Nat.le_of_mul_le_mul_left hmul (pow_pos hrp.pos 2)
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
                (extra := D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 2 * h₂W ^ 2 * q ^ 4) (by positivity)
                hn1 hrad_eq D.hK_eq hN2 hK2 (S := 8) (by decide) ?_
              rw [mul_one, pow_one, mul_one]
              have h1 := Nat.pow_le_pow_left hp_q4 5
              have h2 := Nat.pow_le_pow_left hW_le_KW2 2
              have h3 := Nat.pow_le_pow_left hp_h 2
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 hM₁h₂W_4) hh₂W_le) h2) hh₁2_q4) h3
              calc P.p ^ 8 * (D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 2 * h₂W ^ 2 * q ^ 4)
                  = P.p ^ 5 * (D.M₁ ^ 2 * h₂W) * h₂W * W ^ 2 * (D.h₁ ^ 2 * q ^ 4) * P.p ^ 2 * P.p := by ring
                _ ≤ (2 * q ^ 4) ^ 5 * (q ^ 4 * W ^ 2) * W ^ 2 * (KW ^ 2) ^ 2 * (2 * D.M₁ ^ 4) *
                      (2 * (D.h₁ * h₂W)) ^ 2 * P.p := Nat.mul_le_mul_right P.p hcomb
                _ = 2 ^ 8 * (P.p * D.M₁ ^ 4 * W ^ 4 * D.h₁ ^ 2 * h₂W ^ 2 * q ^ 24 * KW ^ 4) * 1 := by ring
                _ ≤ 2 ^ 8 * (P.p * D.M₁ ^ 4 * W ^ 4 * D.h₁ ^ 2 * h₂W ^ 2 * q ^ 24 * KW ^ 4) * KW ^ 12 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 8 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16 *
                      (D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 2 * h₂W ^ 2 * q ^ 4)) := by ring
            · -- Partition (2, 2): q^2 ∣ r₁^2 + r₁ + 1 and q^2 ∣ r₂^2 + r₂ + 1
              have hr₁S₁ : r₁ ∈ D.S₁ := (Finset.mem_filter.mp hr₁).1
              have hr₂S₁ : r₂ ∈ D.S₁ := (Finset.mem_filter.mp hr₂).1
              obtain ⟨hr₁p, hr₁5, _⟩ := D.hS₁_mod3 r₁ hr₁S₁
              obtain ⟨hr₂p, hr₂5, _⟩ := D.hS₁_mod3 r₂ hr₂S₁
              have hq2_r₁ : q ^ 2 ∣ r₁ ^ 2 + r₁ + 1 :=
                (hq_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
              have hq2_r₂ : q ^ 2 ∣ r₂ ^ 2 + r₂ + 1 :=
                (hq_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
              have hq4_prod : q ^ 4 ∣ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
                have := mul_dvd_mul hq2_r₁ hq2_r₂; rwa [← pow_add] at this
              have hnr12 : ¬ (r₁ ^ 2 * r₂ ^ 2 ∣ D.h₁) :=
                not_r1_sq_r2_sq_dvd_h1_n3 hq_prime hq5 hr₁5 hr₂5 D.hh₁_pos hp_le_σ4 h2h₁_le hq4_prod
              have hval := h1_two_prime_val_bounds D hr₁S₁ hr₂S₁ hne12
              dsimp only at hval
              rcases hval with ⟨hv₁, hv₂, hmul_dvd, _, hcomp_le, _⟩
              have hnot_both2 : ¬ (D.h₁.factorization r₁ = 2 ∧ D.h₁.factorization r₂ = 2) := by
                rintro ⟨h1, h2⟩; rw [h1, h2] at hmul_dvd; exact hnr12 hmul_dvd
              have hh₁2_q2 : D.h₁ ^ 2 * q ^ 2 ≤ 2 * D.M₁ ^ 4 := by
                by_cases h1lt : D.h₁.factorization r₁ ≤ 1
                · have hr₁_h₁ : r₁ * D.h₁ ≤ D.M₁ ^ 2 := by
                    have h1 : r₁ ≤ r₁ ^ (2 - D.h₁.factorization r₁) * r₂ ^ (2 - D.h₁.factorization r₂) := by
                      calc r₁ = r₁ ^ 1 * 1 := by ring
                        _ ≤ r₁ ^ (2 - D.h₁.factorization r₁) * r₂ ^ (2 - D.h₁.factorization r₂) :=
                            Nat.mul_le_mul (Nat.pow_le_pow_right hr₁p.pos (by omega))
                              (Nat.one_le_pow _ _ hr₂p.pos)
                    exact le_trans (Nat.mul_le_mul_right D.h₁ h1) hcomp_le
                  have hq2_lt : q ^ 2 ≤ 2 * r₁ ^ 2 :=
                    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq2_r₁)
                      (phi3_lt_two_mul_sq_n3 (by omega)))
                  have hmul : r₁ ^ 2 * (D.h₁ ^ 2 * q ^ 2) ≤ r₁ ^ 2 * (2 * D.M₁ ^ 4) := by
                    calc r₁ ^ 2 * (D.h₁ ^ 2 * q ^ 2) = (r₁ * D.h₁) ^ 2 * q ^ 2 := by ring
                      _ ≤ (D.M₁ ^ 2) ^ 2 * (2 * r₁ ^ 2) := Nat.mul_le_mul (Nat.pow_le_pow_left hr₁_h₁ 2) hq2_lt
                      _ = r₁ ^ 2 * (2 * D.M₁ ^ 4) := by ring
                  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hr₁p.pos 2)
                · have h2lt : D.h₁.factorization r₂ ≤ 1 := by omega
                  have hr₂_h₁ : r₂ * D.h₁ ≤ D.M₁ ^ 2 := by
                    have h1 : r₂ ≤ r₁ ^ (2 - D.h₁.factorization r₁) * r₂ ^ (2 - D.h₁.factorization r₂) := by
                      calc r₂ = 1 * r₂ ^ 1 := by ring
                        _ ≤ r₁ ^ (2 - D.h₁.factorization r₁) * r₂ ^ (2 - D.h₁.factorization r₂) :=
                            Nat.mul_le_mul (Nat.one_le_pow _ _ hr₁p.pos)
                              (Nat.pow_le_pow_right hr₂p.pos (by omega))
                    exact le_trans (Nat.mul_le_mul_right D.h₁ h1) hcomp_le
                  have hq2_lt : q ^ 2 ≤ 2 * r₂ ^ 2 :=
                    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq2_r₂)
                      (phi3_lt_two_mul_sq_n3 (by omega)))
                  have hmul : r₂ ^ 2 * (D.h₁ ^ 2 * q ^ 2) ≤ r₂ ^ 2 * (2 * D.M₁ ^ 4) := by
                    calc r₂ ^ 2 * (D.h₁ ^ 2 * q ^ 2) = (r₂ * D.h₁) ^ 2 * q ^ 2 := by ring
                      _ ≤ (D.M₁ ^ 2) ^ 2 * (2 * r₂ ^ 2) := Nat.mul_le_mul (Nat.pow_le_pow_left hr₂_h₁ 2) hq2_lt
                      _ = r₂ ^ 2 * (2 * D.M₁ ^ 4) := by ring
                  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hr₂p.pos 2)
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
                (extra := D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 4) (by positivity)
                hn1 hrad_eq D.hK_eq hN2 hK2 (S := 9) (by decide) ?_
              rw [mul_one, pow_one, mul_one]
              have h1 := Nat.pow_le_pow_left hp_q4 3
              have h2 := Nat.pow_le_pow_left hM₁h₂W_4 3
              have h3 := Nat.pow_le_pow_left hW_le_KW2 6
              have h4 := Nat.pow_le_pow_left hh₁2_q2 2
              have h5 := Nat.pow_le_pow_left hp_h 4
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hh₂W_le) h3) h4) h5
              calc P.p ^ 8 * (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 4)
                  = P.p ^ 3 * (D.M₁ ^ 2 * h₂W) ^ 3 * h₂W * W ^ 6 * (D.h₁ ^ 2 * q ^ 2) ^ 2 * P.p ^ 4 * P.p := by ring
                _ ≤ (2 * q ^ 4) ^ 3 * (q ^ 4 * W ^ 2) ^ 3 * W ^ 2 * (KW ^ 2) ^ 6 * (2 * D.M₁ ^ 4) ^ 2 *
                      (2 * (D.h₁ * h₂W)) ^ 4 * P.p := Nat.mul_le_mul_right P.p hcomb
                _ = 2 ^ 9 * (P.p * D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 24 * KW ^ 12) * 1 := by ring
                _ ≤ 2 ^ 9 * (P.p * D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 24 * KW ^ 12) * KW ^ 4 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 9 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16 *
                      (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 4)) := by ring
            · -- Partition (3, 1): Track 1 all-positive Φ₅ resultants (10 subcases, all ≤ 151/272 < 9/16!)
              have hr₁S₁ : r₁ ∈ D.S₁ := (Finset.mem_filter.mp hr₁).1
              have hr₂S₁ : r₂ ∈ D.S₁ := (Finset.mem_filter.mp hr₂).1
              obtain ⟨hr₁p, hr₁5, _⟩ := D.hS₁_mod3 r₁ hr₁S₁
              obtain ⟨hr₂p, hr₂5, _⟩ := D.hS₁_mod3 r₂ hr₂S₁
              have hr₁pos : 0 < r₁ := hr₁p.pos
              have hr₂pos : 0 < r₂ := hr₂p.pos
              have hq3_r₁ : q ^ 3 ∣ r₁ ^ 2 + r₁ + 1 :=
                (hq_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
              have hq1_r₂ : q ∣ r₂ ^ 2 + r₂ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
              have hq4_prod : q ^ 4 ∣ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
                have := mul_dvd_mul hq3_r₁ hq1_r₂; rwa [← pow_succ] at this
              have hnr12 : ¬ (r₁ ^ 2 * r₂ ^ 2 ∣ D.h₁) :=
                not_r1_sq_r2_sq_dvd_h1_n3 hq_prime hq5 hr₁5 hr₂5 D.hh₁_pos hp_le_σ4 h2h₁_le hq4_prod
              have hq3_le : q ^ 3 ≤ 2 * r₁ ^ 2 :=
                le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq3_r₁)
                  (phi3_lt_two_mul_sq_n3 (by omega)))
              have hq1_le : q ≤ 2 * r₂ ^ 2 :=
                le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq1_r₂)
                  (phi3_lt_two_mul_sq_n3 (by omega)))
              have hp_dvd4 : P.p ∣ σ 1 (q ^ 4) := by rwa [he2] at hp_dvd
              obtain ⟨k, hk_raw⟩ := hp_dvd4
              have hk_eq : σ 1 (q ^ 4) = k * P.p := by rw [mul_comm]; exact hk_raw
              have hk1 : 1 ≤ k := by
                rcases Nat.eq_zero_or_pos k with rfl | hp'
                · rw [zero_mul] at hk_eq; have := sigma_prime_pow_pos_n3 hq_prime (e := 4); omega
                · exact hp'
              obtain ⟨c₁, hc₁_raw⟩ := hq3_r₁
              have hc₁_eq : r₁ ^ 2 + r₁ + 1 = c₁ * q ^ 3 := by rw [mul_comm]; exact hc₁_raw
              have hc₁1 : 1 ≤ c₁ := by
                rcases Nat.eq_zero_or_pos c₁ with rfl | hp'; · simp at hc₁_eq
                · exact hp'
              obtain ⟨c₂, hc₂_raw⟩ := hq1_r₂
              have hc₂_eq : r₂ ^ 2 + r₂ + 1 = c₂ * q := by rw [mul_comm]; exact hc₂_raw
              have hc₂1 : 1 ≤ c₂ := by
                rcases Nat.eq_zero_or_pos c₂ with rfl | hp'; · simp at hc₂_eq
                · exact hp'
              have hval := h1_two_prime_val_bounds D hr₁S₁ hr₂S₁ hne12
              dsimp only at hval
              rcases hval with ⟨hv₁_le, hv₂_le, hmul_dvd, hmul_le, hcomp_le, hr₁r₂_le⟩
              have hdvd_p1 : ∀ x, x ∣ D.h₁ → x ∣ P.p + 1 := fun x hx ↦
                dvd_trans hx (dvd_trans ⟨D.h₂, D.hh_eq⟩ ⟨2, by rw [mul_comm, D.hh_def]; exact hp1⟩)
              set v₁ := D.h₁.factorization r₁
              set v₂ := D.h₁.factorization r₂
              interval_cases hv1 : v₁ <;> interval_cases hv2 : v₂
              · -- (0, 0): M = 1, S = 9
                simp only [Nat.sub_zero] at hcomp_le
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
                  (extra := D.h₁ * h₂W * q ^ 4 * r₁ ^ 2 * r₂ ^ 2) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 9) (by decide) ?_
                rw [mul_one, pow_one, mul_one]
                have h1 := Nat.pow_le_pow_left hp_q4 6
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul h1 hh₂W_le) hq3_le) hq1_le) hcomp_le) hp_h
                calc P.p ^ 8 * (D.h₁ * h₂W * q ^ 4 * r₁ ^ 2 * r₂ ^ 2)
                    = P.p ^ 6 * h₂W * q ^ 3 * q * (r₁ ^ 2 * r₂ ^ 2 * D.h₁) * P.p * P.p := by ring
                  _ ≤ (2 * q ^ 4) ^ 6 * W ^ 2 * (2 * r₁ ^ 2) * (2 * r₂ ^ 2) * D.M₁ ^ 2 *
                        (2 * (D.h₁ * h₂W)) * P.p := Nat.mul_le_mul_right P.p hcomb
                  _ = 2 ^ 9 * (P.p * D.M₁ ^ 2 * q ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 4 * r₁ ^ 2 * r₂ ^ 2)) * 1 := by ring
                  _ ≤ 2 ^ 9 * (P.p * D.M₁ ^ 2 * q ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 4 * r₁ ^ 2 * r₂ ^ 2)) * KW ^ 16 :=
                      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 9 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16 *
                        (D.h₁ * h₂W * q ^ 4 * r₁ ^ 2 * r₂ ^ 2)) := by ring
              · -- (0, 1): M = 25, S = 219 < 600
                simp only [Nat.sub_zero, show 2 - 1 = 1 by decide, pow_one] at hcomp_le
                have hr₂_p1 : r₂ ∣ P.p + 1 := hdvd_p1 r₂ (by simpa only [pow_zero, pow_one, one_mul] using hmul_dvd)
                have hp_r2 : P.p ≤ 2 ^ 5 * r₂ ^ 7 := le_of_lt (phi5_resultant_m1_mod_r hq_prime hq5 hr₂5 hk1 hc₂1 hk_eq hc₂_eq hr₂_p1)
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 25) hn_pos
                  (extra := D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 84 * r₁ ^ 56 * r₂ ^ 28) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 219) (by decide) ?_
                have h1 := Nat.pow_le_pow_left hp_q4 143
                have h2 := Nat.pow_le_pow_left hM₁h₂W_4 3
                have h3 := Nat.pow_le_pow_left hh₂W_le 25
                have h4 := Nat.pow_le_pow_left hW_le_KW2 6
                have h5 := Nat.pow_le_pow_left hq3_le 28
                have h6 := Nat.pow_le_pow_left hcomp_le 28
                have h7 := Nat.pow_le_pow_left hp_r2 4
                have h8 := Nat.pow_le_pow_left hp_h 28
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
                calc P.p ^ (8 * 25) * (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 84 * r₁ ^ 56 * r₂ ^ 28)
                    = P.p ^ 143 * (D.M₁ ^ 2 * h₂W) ^ 3 * h₂W ^ 25 * W ^ 6 * (q ^ 3) ^ 28 *
                        (r₁ ^ 2 * r₂ * D.h₁) ^ 28 * P.p ^ 4 * P.p ^ 28 * P.p ^ 25 := by ring
                  _ ≤ (2 * q ^ 4) ^ 143 * (q ^ 4 * W ^ 2) ^ 3 * (W ^ 2) ^ 25 * (KW ^ 2) ^ 6 *
                        (2 * r₁ ^ 2) ^ 28 * (D.M₁ ^ 2) ^ 28 * (2 ^ 5 * r₂ ^ 7) ^ 4 *
                        (2 * (D.h₁ * h₂W)) ^ 28 * P.p ^ 25 := Nat.mul_le_mul_right (P.p ^ 25) hcomb
                  _ = 2 ^ 219 * (P.p ^ 25 * D.M₁ ^ 56 * W ^ 56 * D.h₁ ^ 28 * h₂W ^ 28 *
                        q ^ 584 * r₁ ^ 56 * r₂ ^ 28 * KW ^ 12) * 1 := by ring
                  _ ≤ 2 ^ 219 * (P.p ^ 25 * D.M₁ ^ 56 * W ^ 56 * D.h₁ ^ 28 * h₂W ^ 28 *
                        q ^ 584 * r₁ ^ 56 * r₂ ^ 28 * KW ^ 12) * KW ^ 388 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 219 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 25 * (q * KW) ^ (16 * 25) *
                        (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 84 * r₁ ^ 56 * r₂ ^ 28)) := by ring
              · -- (0, 2): M = 3, S = 25 < 72
                simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one] at hcomp_le
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
                  (extra := D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 12 * r₁ ^ 8) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 25) (by decide) ?_
                have h1 := Nat.pow_le_pow_left hp_q4 17
                have h2 := Nat.pow_le_pow_left hh₂W_le 3
                have h3 := Nat.pow_le_pow_left hW_le_KW2 2
                have h4 := Nat.pow_le_pow_left hq3_le 4
                have h5 := Nat.pow_le_pow_left hcomp_le 4
                have h6 := Nat.pow_le_pow_left hp_h 4
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hM₁h₂W_4) h2) h3) h4) h5) h6
                calc P.p ^ (8 * 3) * (D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 12 * r₁ ^ 8)
                    = P.p ^ 17 * (D.M₁ ^ 2 * h₂W) * h₂W ^ 3 * W ^ 2 * (q ^ 3) ^ 4 *
                        (r₁ ^ 2 * D.h₁) ^ 4 * P.p ^ 4 * P.p ^ 3 := by ring
                  _ ≤ (2 * q ^ 4) ^ 17 * (q ^ 4 * W ^ 2) * (W ^ 2) ^ 3 * (KW ^ 2) ^ 2 *
                        (2 * r₁ ^ 2) ^ 4 * (D.M₁ ^ 2) ^ 4 * (2 * (D.h₁ * h₂W)) ^ 4 * P.p ^ 3 :=
                      Nat.mul_le_mul_right (P.p ^ 3) hcomb
                  _ = 2 ^ 25 * (P.p ^ 3 * D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 72 * r₁ ^ 8 * KW ^ 4) * 1 := by ring
                  _ ≤ 2 ^ 25 * (P.p ^ 3 * D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 72 * r₁ ^ 8 * KW ^ 4) * KW ^ 44 :=
                      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 25 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 3 * (q * KW) ^ (16 * 3) *
                        (D.M₁ ^ 2 * W ^ 2 * D.h₁ ^ 4 * h₂W ^ 4 * q ^ 12 * r₁ ^ 8)) := by ring
              · -- (1, 0): M = 19, S = 177 < 456
                simp only [Nat.sub_zero, show 2 - 1 = 1 by decide, pow_one] at hcomp_le
                have hr₁_p1 : r₁ ∣ P.p + 1 := hdvd_p1 r₁ (by simpa only [pow_zero, pow_one, mul_one] using hmul_dvd)
                have hp3_r1 : P.p ^ 3 ≤ 2 ^ 7 * r₁ ^ 7 := le_of_lt (phi5_resultant_m3_mod_r hq_prime hq5 hr₁5 hk1 hc₁1 hk_eq hc₁_eq hr₁_p1)
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 19) hn_pos
                  (extra := D.M₁ ^ 18 * W ^ 18 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 28 * r₁ ^ 28 * r₂ ^ 56) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 177) (by decide) ?_
                have h1 := Nat.pow_le_pow_left hp_q4 93
                have h2 := Nat.pow_le_pow_left hM₁h₂W_4 9
                have h3 := Nat.pow_le_pow_left hh₂W_le 19
                have h4 := Nat.pow_le_pow_left hW_le_KW2 18
                have h5 := Nat.pow_le_pow_left hq1_le 28
                have h6 := Nat.pow_le_pow_left hcomp_le 28
                have h7 := Nat.pow_le_pow_left hp3_r1 4
                have h8 := Nat.pow_le_pow_left hp_h 28
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
                calc P.p ^ (8 * 19) * (D.M₁ ^ 18 * W ^ 18 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 28 * r₁ ^ 28 * r₂ ^ 56)
                    = P.p ^ 93 * (D.M₁ ^ 2 * h₂W) ^ 9 * h₂W ^ 19 * W ^ 18 * q ^ 28 *
                        (r₁ * r₂ ^ 2 * D.h₁) ^ 28 * (P.p ^ 3) ^ 4 * P.p ^ 28 * P.p ^ 19 := by ring
                  _ ≤ (2 * q ^ 4) ^ 93 * (q ^ 4 * W ^ 2) ^ 9 * (W ^ 2) ^ 19 * (KW ^ 2) ^ 18 *
                        (2 * r₂ ^ 2) ^ 28 * (D.M₁ ^ 2) ^ 28 * (2 ^ 7 * r₁ ^ 7) ^ 4 *
                        (2 * (D.h₁ * h₂W)) ^ 28 * P.p ^ 19 := Nat.mul_le_mul_right (P.p ^ 19) hcomb
                  _ = 2 ^ 177 * (P.p ^ 19 * D.M₁ ^ 56 * W ^ 56 * D.h₁ ^ 28 * h₂W ^ 28 *
                        q ^ 408 * r₁ ^ 28 * r₂ ^ 56 * KW ^ 36) * 1 := by ring
                  _ ≤ 2 ^ 177 * (P.p ^ 19 * D.M₁ ^ 56 * W ^ 56 * D.h₁ ^ 28 * h₂W ^ 28 *
                        q ^ 408 * r₁ ^ 28 * r₂ ^ 56 * KW ^ 36) * KW ^ 268 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 177 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 19 * (q * KW) ^ (16 * 19) *
                        (D.M₁ ^ 18 * W ^ 18 * D.h₁ ^ 28 * h₂W ^ 28 * q ^ 28 * r₁ ^ 28 * r₂ ^ 56)) := by ring
              · -- (1, 1): M = 4, S = 36 < 96
                simp only [show 2 - 1 = 1 by decide, pow_one] at hcomp_le
                have hr₁_p1 : r₁ ∣ P.p + 1 := hdvd_p1 r₁ (dvd_trans (by simpa only [pow_one] using dvd_mul_right r₁ r₂) hmul_dvd)
                have hr₂_p1 : r₂ ∣ P.p + 1 := hdvd_p1 r₂ (dvd_trans (by simpa only [pow_one] using dvd_mul_left r₂ r₁) hmul_dvd)
                have hp3_r1 : P.p ^ 3 ≤ 2 ^ 7 * r₁ ^ 7 := le_of_lt (phi5_resultant_m3_mod_r hq_prime hq5 hr₁5 hk1 hc₁1 hk_eq hc₁_eq hr₁_p1)
                have hp_r2 : P.p ≤ 2 ^ 5 * r₂ ^ 7 := le_of_lt (phi5_resultant_m1_mod_r hq_prime hq5 hr₂5 hk1 hc₂1 hk_eq hc₂_eq hr₂_p1)
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 4) hn_pos
                  (extra := D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7 * r₂ ^ 7) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 36) (by decide) ?_
                have h1 := Nat.pow_le_pow_left hp_q4 17
                have h2 := Nat.pow_le_pow_left hM₁h₂W_4 3
                have h3 := Nat.pow_le_pow_left hh₂W_le 4
                have h4 := Nat.pow_le_pow_left hW_le_KW2 6
                have h5 := Nat.pow_le_pow_left hcomp_le 7
                have h6 := Nat.pow_le_pow_left hp_h 7
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) hp3_r1) hp_r2) h6
                calc P.p ^ (8 * 4) * (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7 * r₂ ^ 7)
                    = P.p ^ 17 * (D.M₁ ^ 2 * h₂W) ^ 3 * h₂W ^ 4 * W ^ 6 * (r₁ * r₂ * D.h₁) ^ 7 *
                        P.p ^ 3 * P.p * P.p ^ 7 * P.p ^ 4 := by ring
                  _ ≤ (2 * q ^ 4) ^ 17 * (q ^ 4 * W ^ 2) ^ 3 * (W ^ 2) ^ 4 * (KW ^ 2) ^ 6 *
                        (D.M₁ ^ 2) ^ 7 * (2 ^ 7 * r₁ ^ 7) * (2 ^ 5 * r₂ ^ 7) *
                        (2 * (D.h₁ * h₂W)) ^ 7 * P.p ^ 4 := Nat.mul_le_mul_right (P.p ^ 4) hcomb
                  _ = 2 ^ 36 * (P.p ^ 4 * D.M₁ ^ 14 * W ^ 14 * D.h₁ ^ 7 * h₂W ^ 7 *
                        q ^ 80 * r₁ ^ 7 * r₂ ^ 7 * KW ^ 12) * 1 := by ring
                  _ ≤ 2 ^ 36 * (P.p ^ 4 * D.M₁ ^ 14 * W ^ 14 * D.h₁ ^ 7 * h₂W ^ 7 *
                        q ^ 80 * r₁ ^ 7 * r₂ ^ 7 * KW ^ 12) * KW ^ 52 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 36 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 4 * (q * KW) ^ (16 * 4) *
                        (D.M₁ ^ 6 * W ^ 6 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7 * r₂ ^ 7)) := by ring
              · -- (1, 2): M = 3, S = 25 < 72
                simp only [show 2 - 1 = 1 by decide, Nat.sub_self, pow_one, pow_zero, mul_one] at hcomp_le
                have hr₁_p1 : r₁ ∣ P.p + 1 := hdvd_p1 r₁ (dvd_trans (by simpa only [pow_one] using dvd_mul_right r₁ (r₂ ^ 2)) hmul_dvd)
                have hp3_r1 : P.p ^ 3 ≤ 2 ^ 7 * r₁ ^ 7 := le_of_lt (phi5_resultant_m3_mod_r hq_prime hq5 hr₁5 hk1 hc₁1 hk_eq hc₁_eq hr₁_p1)
                refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
                  (extra := D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7) (by positivity)
                  hn1 hrad_eq D.hK_eq hN2 hK2 (S := 25) (by decide) ?_
                have h1 := Nat.pow_le_pow_left hp_q4 11
                have h2 := Nat.pow_le_pow_left hM₁h₂W_4 4
                have h3 := Nat.pow_le_pow_left hh₂W_le 3
                have h4 := Nat.pow_le_pow_left hW_le_KW2 8
                have h5 := Nat.pow_le_pow_left hcomp_le 7
                have h6 := Nat.pow_le_pow_left hp_h 7
                have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) hp3_r1) h6
                calc P.p ^ (8 * 3) * (D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7)
                    = P.p ^ 11 * (D.M₁ ^ 2 * h₂W) ^ 4 * h₂W ^ 3 * W ^ 8 * (r₁ * D.h₁) ^ 7 *
                        P.p ^ 3 * P.p ^ 7 * P.p ^ 3 := by ring
                  _ ≤ (2 * q ^ 4) ^ 11 * (q ^ 4 * W ^ 2) ^ 4 * (W ^ 2) ^ 3 * (KW ^ 2) ^ 8 *
                        (D.M₁ ^ 2) ^ 7 * (2 ^ 7 * r₁ ^ 7) * (2 * (D.h₁ * h₂W)) ^ 7 * P.p ^ 3 :=
                      Nat.mul_le_mul_right (P.p ^ 3) hcomb
                  _ = 2 ^ 25 * (P.p ^ 3 * D.M₁ ^ 14 * W ^ 14 * D.h₁ ^ 7 * h₂W ^ 7 *
                        q ^ 60 * r₁ ^ 7 * KW ^ 16) * 1 := by ring
                  _ ≤ 2 ^ 25 * (P.p ^ 3 * D.M₁ ^ 14 * W ^ 14 * D.h₁ ^ 7 * h₂W ^ 7 *
                        q ^ 60 * r₁ ^ 7 * KW ^ 16) * KW ^ 32 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                  _ = 2 ^ 25 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 3 * (q * KW) ^ (16 * 3) *
                        (D.M₁ ^ 8 * W ^ 8 * D.h₁ ^ 7 * h₂W ^ 7 * r₁ ^ 7)) := by ring
              · -- (2, 0): split on mod-r₁^2 Φ₅ resultant!
                simp only [Nat.sub_self, Nat.sub_zero, pow_zero, one_mul] at hcomp_le
                have hr₁2_le : r₁ ^ 2 ≤ D.h₁ := by simpa only [pow_zero, mul_one] using hmul_le
                have hr₁2_p1 : r₁ ^ 2 ∣ P.p + 1 := hdvd_p1 (r₁ ^ 2) (by simpa only [pow_zero, mul_one] using hmul_dvd)
                rcases phi5_resultant_m3_mod_r_sq hq_prime hq5 hr₁5 hk1 hc₁1 hk_eq hc₁_eq hr₁2_p1 with hp3_r1 | hp2q_r1
                · -- b0: p^3 ≤ 2^8 * r₁^6 (M = 3, S = 38 < 72)
                  refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
                    (extra := D.M₁ ^ 18 * W ^ 12 * D.h₁ ^ 9 * h₂W ^ 9 * q ^ 12 * r₁ ^ 6 * r₂ ^ 24) (by positivity)
                    hn1 hrad_eq D.hK_eq hN2 hK2 (S := 38) (by decide) ?_
                  have h1 := Nat.pow_le_pow_left hp_q4 9
                  have h2 := Nat.pow_le_pow_left hM₁h₂W_4 9
                  have h3 := Nat.pow_le_pow_left hW_le_KW2 12
                  have h4 := Nat.pow_le_pow_left hr₁r₂_le 6
                  have h5 := Nat.pow_le_pow_left hq1_le 12
                  have h6 := Nat.pow_le_pow_left hcomp_le 9
                  have h7 := Nat.pow_le_pow_left hp_h 9
                  have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) (le_of_lt hp3_r1)) h7
                  calc P.p ^ (8 * 3) * (D.M₁ ^ 18 * W ^ 12 * D.h₁ ^ 9 * h₂W ^ 9 * q ^ 12 * r₁ ^ 6 * r₂ ^ 24)
                      = P.p ^ 9 * (D.M₁ ^ 2 * h₂W) ^ 9 * W ^ 12 * (r₁ * r₂) ^ 6 * q ^ 12 *
                          (r₂ ^ 2 * D.h₁) ^ 9 * P.p ^ 3 * P.p ^ 9 * P.p ^ 3 := by ring
                    _ ≤ (2 * q ^ 4) ^ 9 * (q ^ 4 * W ^ 2) ^ 9 * (KW ^ 2) ^ 12 * D.M₁ ^ 6 *
                          (2 * r₂ ^ 2) ^ 12 * (D.M₁ ^ 2) ^ 9 * (2 ^ 8 * r₁ ^ 6) *
                          (2 * (D.h₁ * h₂W)) ^ 9 * P.p ^ 3 := Nat.mul_le_mul_right (P.p ^ 3) hcomb
                    _ = 2 ^ 38 * (P.p ^ 3 * D.M₁ ^ 24 * W ^ 18 * D.h₁ ^ 9 * h₂W ^ 9 *
                          q ^ 72 * r₁ ^ 6 * r₂ ^ 24 * KW ^ 24) * 1 := by ring
                    _ ≤ 2 ^ 38 * (P.p ^ 3 * D.M₁ ^ 24 * W ^ 18 * D.h₁ ^ 9 * h₂W ^ 9 *
                          q ^ 72 * r₁ ^ 6 * r₂ ^ 24 * KW ^ 24) * KW ^ 24 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                    _ = 2 ^ 38 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 3 * (q * KW) ^ (16 * 3) *
                          (D.M₁ ^ 18 * W ^ 12 * D.h₁ ^ 9 * h₂W ^ 9 * q ^ 12 * r₁ ^ 6 * r₂ ^ 24)) := by ring
                · -- b1: p^2 * q ≤ 2^7 * r₁^5 (M = 5, S = 67 < 120)
                  refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 5) hn_pos
                    (extra := D.M₁ ^ 34 * W ^ 24 * D.h₁ ^ 22 * h₂W ^ 17 * q ^ 24 * r₁ ^ 10 * r₂ ^ 44) (by positivity)
                    hn1 hrad_eq D.hK_eq hN2 hK2 (S := 67) (by decide) ?_
                  have h1 := Nat.pow_le_pow_left hp_q4 14
                  have h2 := Nat.pow_le_pow_left hM₁h₂W_4 17
                  have h3 := Nat.pow_le_pow_left hW_le_KW2 24
                  have h4 := Nat.pow_le_pow_left hq1_le 22
                  have h5 := Nat.pow_le_pow_left hcomp_le 22
                  have h6 := Nat.pow_le_pow_left hr₁2_le 5
                  have h7 := Nat.pow_le_pow_left (le_of_lt hp2q_r1) 2
                  have h8 := Nat.pow_le_pow_left hp_h 17
                  have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
                  calc P.p ^ (8 * 5) * (D.M₁ ^ 34 * W ^ 24 * D.h₁ ^ 22 * h₂W ^ 17 * q ^ 24 * r₁ ^ 10 * r₂ ^ 44)
                      = P.p ^ 14 * (D.M₁ ^ 2 * h₂W) ^ 17 * W ^ 24 * q ^ 22 * (r₂ ^ 2 * D.h₁) ^ 22 *
                          (r₁ ^ 2) ^ 5 * (P.p ^ 2 * q) ^ 2 * P.p ^ 17 * P.p ^ 5 := by ring
                    _ ≤ (2 * q ^ 4) ^ 14 * (q ^ 4 * W ^ 2) ^ 17 * (KW ^ 2) ^ 24 * (2 * r₂ ^ 2) ^ 22 *
                          (D.M₁ ^ 2) ^ 22 * D.h₁ ^ 5 * (2 ^ 7 * r₁ ^ 5) ^ 2 *
                          (2 * (D.h₁ * h₂W)) ^ 17 * P.p ^ 5 := Nat.mul_le_mul_right (P.p ^ 5) hcomb
                    _ = 2 ^ 67 * (P.p ^ 5 * D.M₁ ^ 44 * W ^ 34 * D.h₁ ^ 22 * h₂W ^ 17 *
                          q ^ 124 * r₁ ^ 10 * r₂ ^ 44 * KW ^ 48) * 1 := by ring
                    _ ≤ 2 ^ 67 * (P.p ^ 5 * D.M₁ ^ 44 * W ^ 34 * D.h₁ ^ 22 * h₂W ^ 17 *
                          q ^ 124 * r₁ ^ 10 * r₂ ^ 44 * KW ^ 48) * KW ^ 32 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                    _ = 2 ^ 67 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 5 * (q * KW) ^ (16 * 5) *
                          (D.M₁ ^ 34 * W ^ 24 * D.h₁ ^ 22 * h₂W ^ 17 * q ^ 24 * r₁ ^ 10 * r₂ ^ 44)) := by ring
              · -- (2, 1): split on mod-r₁^2 Φ₅ resultant + m=1 mod r₂!
                simp only [Nat.sub_self, show 2 - 1 = 1 by decide, pow_zero, pow_one, one_mul] at hcomp_le
                have hr₁2r₂_le : r₁ ^ 2 * r₂ ≤ D.h₁ := by simpa only [pow_one] using hmul_le
                have hr₁2_p1 : r₁ ^ 2 ∣ P.p + 1 := hdvd_p1 (r₁ ^ 2) (dvd_trans (by simpa only [pow_one] using dvd_mul_right (r₁ ^ 2) r₂) hmul_dvd)
                have hr₂_p1 : r₂ ∣ P.p + 1 := hdvd_p1 r₂ (dvd_trans (by simpa only [pow_one] using dvd_mul_left r₂ (r₁ ^ 2)) hmul_dvd)
                have hp_r2 : P.p ≤ 2 ^ 5 * r₂ ^ 7 := le_of_lt (phi5_resultant_m1_mod_r hq_prime hq5 hr₂5 hk1 hc₂1 hk_eq hc₂_eq hr₂_p1)
                rcases phi5_resultant_m3_mod_r_sq hq_prime hq5 hr₁5 hk1 hc₁1 hk_eq hc₁_eq hr₁2_p1 with hp3_r1 | hp2q_r1
                · -- b0: M = 6, S = 101 < 144
                  refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 6) hn_pos
                    (extra := D.M₁ ^ 30 * W ^ 18 * r₁ ^ 42 * r₂ ^ 42) (by positivity)
                    hn1 hrad_eq D.hK_eq hN2 hK2 (S := 101) (by decide) ?_
                  have h1 := Nat.pow_le_pow_left hp_q4 15
                  have h2 := Nat.pow_le_pow_left hM₁h₂W_4 15
                  have h3 := Nat.pow_le_pow_left hW_le_KW2 18
                  have h4 := Nat.pow_le_pow_left hr₁r₂_le 42
                  have h5 := Nat.pow_le_pow_left (le_of_lt hp3_r1) 7
                  have h6 := Nat.pow_le_pow_left hp_r2 6
                  have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
                  calc P.p ^ (8 * 6) * (D.M₁ ^ 30 * W ^ 18 * r₁ ^ 42 * r₂ ^ 42)
                      ≤ P.p ^ (8 * 6) * (D.M₁ ^ 30 * W ^ 18 * r₁ ^ 42 * r₂ ^ 42) * h₂W ^ 15 :=
                        Nat.le_mul_of_pos_right _ (by positivity)
                    _ = P.p ^ 15 * (D.M₁ ^ 2 * h₂W) ^ 15 * W ^ 18 * (r₁ * r₂) ^ 42 *
                          (P.p ^ 3) ^ 7 * P.p ^ 6 * P.p ^ 6 := by ring
                    _ ≤ (2 * q ^ 4) ^ 15 * (q ^ 4 * W ^ 2) ^ 15 * (KW ^ 2) ^ 18 * D.M₁ ^ 42 *
                          (2 ^ 8 * r₁ ^ 6) ^ 7 * (2 ^ 5 * r₂ ^ 7) ^ 6 * P.p ^ 6 :=
                        Nat.mul_le_mul_right (P.p ^ 6) hcomb
                    _ = 2 ^ 101 * (P.p ^ 6 * D.M₁ ^ 42 * W ^ 30 * q ^ 120 * r₁ ^ 42 * r₂ ^ 42 * KW ^ 36) * 1 := by ring
                    _ ≤ 2 ^ 101 * (P.p ^ 6 * D.M₁ ^ 42 * W ^ 30 * q ^ 120 * r₁ ^ 42 * r₂ ^ 42 * KW ^ 36) * KW ^ 60 :=
                        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                    _ = 2 ^ 101 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 6 * (q * KW) ^ (16 * 6) *
                          (D.M₁ ^ 30 * W ^ 18 * r₁ ^ 42 * r₂ ^ 42)) := by ring
                · -- b1: M = 13, S = 311 < 312
                  refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 13) hn_pos
                    (extra := D.M₁ ^ 114 * W ^ 88 * D.h₁ ^ 70 * q ^ 28 * r₁ ^ 140 * r₂ ^ 140) (by positivity)
                    hn1 hrad_eq D.hK_eq hN2 hK2 (S := 311) (by decide) ?_
                  have h1 := Nat.pow_le_pow_left hp_q4 15
                  have h2 := Nat.pow_le_pow_left hM₁h₂W_4 57
                  have h3 := Nat.pow_le_pow_left hW_le_KW2 88
                  have h4 := Nat.pow_le_pow_left hcomp_le 70
                  have h5 := Nat.pow_le_pow_left hr₁2r₂_le 70
                  have h6 := Nat.pow_le_pow_left (le_of_lt hp2q_r1) 28
                  have h7 := Nat.pow_le_pow_left hp_r2 20
                  have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
                  calc P.p ^ (8 * 13) * (D.M₁ ^ 114 * W ^ 88 * D.h₁ ^ 70 * q ^ 28 * r₁ ^ 140 * r₂ ^ 140)
                      ≤ P.p ^ (8 * 13) * (D.M₁ ^ 114 * W ^ 88 * D.h₁ ^ 70 * q ^ 28 * r₁ ^ 140 * r₂ ^ 140) * h₂W ^ 57 :=
                        Nat.le_mul_of_pos_right _ (by positivity)
                    _ = P.p ^ 15 * (D.M₁ ^ 2 * h₂W) ^ 57 * W ^ 88 * (r₂ * D.h₁) ^ 70 *
                          (r₁ ^ 2 * r₂) ^ 70 * (P.p ^ 2 * q) ^ 28 * P.p ^ 20 * P.p ^ 13 := by ring
                    _ ≤ (2 * q ^ 4) ^ 15 * (q ^ 4 * W ^ 2) ^ 57 * (KW ^ 2) ^ 88 * (D.M₁ ^ 2) ^ 70 *
                          D.h₁ ^ 70 * (2 ^ 7 * r₁ ^ 5) ^ 28 * (2 ^ 5 * r₂ ^ 7) ^ 20 * P.p ^ 13 :=
                        Nat.mul_le_mul_right (P.p ^ 13) hcomb
                    _ = 2 ^ 311 * (P.p ^ 13 * D.M₁ ^ 140 * W ^ 114 * D.h₁ ^ 70 * q ^ 288 *
                          r₁ ^ 140 * r₂ ^ 140 * KW ^ 176) * 1 := by
                        have h2pow : 2 ^ 15 * (2 ^ 7) ^ 28 * (2 ^ 5) ^ 20 = 2 ^ 311 := by
                          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                        rw [mul_pow 2, mul_pow (2 ^ 7), mul_pow (2 ^ 5), ← h2pow]
                        generalize (2 ^ 15 : ℕ) = c1
                        generalize ((2 ^ 7) ^ 28 : ℕ) = c2
                        generalize ((2 ^ 5) ^ 20 : ℕ) = c3
                        ring
                    _ ≤ 2 ^ 311 * (P.p ^ 13 * D.M₁ ^ 140 * W ^ 114 * D.h₁ ^ 70 * q ^ 288 *
                          r₁ ^ 140 * r₂ ^ 140 * KW ^ 176) * KW ^ 32 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                    _ = 2 ^ 311 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 13 * (q * KW) ^ (16 * 13) *
                          (D.M₁ ^ 114 * W ^ 88 * D.h₁ ^ 70 * q ^ 28 * r₁ ^ 140 * r₂ ^ 140)) := by
                        generalize (2 ^ 311 : ℕ) = c0; ring
              · -- (2, 2): IMPOSSIBLE by 4-line zero-Nagell-Ljunggren!
                exact absurd hmul_dvd hnr12
            · -- Partition (2, 1, 1): q^5 ≤ 16 * M₁^2 (M = 1, S = 23 < 24)
              have hr₁S₁ : r₁ ∈ D.S₁ := (Finset.mem_filter.mp hr₁).1
              have hr₂S₁ : r₂ ∈ D.S₁ := (Finset.mem_filter.mp hr₂).1
              have hr₃S₁ : r₃ ∈ D.S₁ := (Finset.mem_filter.mp hr₃).1
              obtain ⟨_, hr₁5, _⟩ := D.hS₁_mod3 r₁ hr₁S₁
              obtain ⟨_, hr₂5, _⟩ := D.hS₁_mod3 r₂ hr₂S₁
              obtain ⟨_, hr₃5, _⟩ := D.hS₁_mod3 r₃ hr₃S₁
              have hq2_r₁ : q ^ 2 ∣ r₁ ^ 2 + r₁ + 1 :=
                (hq_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
              have hq1_r₂ : q ∣ r₂ ^ 2 + r₂ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
              have hq1_r₃ : q ∣ r₃ ^ 2 + r₃ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
              have hprod_le_M₁ : r₁ * r₂ * r₃ ≤ D.M₁ := by
                have hsub : ({r₁, r₂, r₃} : Finset ℕ) ⊆ D.S₁ := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub
                rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← D.hM₁_def] at h1
                have heq_mul : r₁ * (r₂ * r₃) = r₁ * r₂ * r₃ := by ring
                rw [heq_mul] at h1
                exact Nat.le_of_dvd D.hM₁_pos h1
              have hq5_le : q ^ 5 ≤ 2 ^ 4 * D.M₁ ^ 2 := by
                have h1 : q ^ 2 ≤ 2 * r₁ ^ 2 :=
                  le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq2_r₁)
                    (phi3_lt_two_mul_sq_n3 (by omega)))
                have h23_lt : q ^ 3 ≤ 8 * (r₂ ^ 2 * r₃ ^ 2) := by
                  rcases lt_or_gt_of_ne h23 with hlt | hgt
                  · have ha : q ≤ 2 * r₂ ^ 2 :=
                      le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq1_r₂)
                        (phi3_lt_two_mul_sq_n3 (by omega)))
                    have hb : q ≤ 2 * r₃ := le_of_lt (two_phi3_roots_lt hq_prime (by omega) hlt hq1_r₂ hq1_r₃)
                    have hb2 : q ^ 2 ≤ 4 * r₃ ^ 2 := by
                      calc q ^ 2 ≤ (2 * r₃) ^ 2 := Nat.pow_le_pow_left hb 2
                        _ = 4 * r₃ ^ 2 := by ring
                    calc q ^ 3 = q * q ^ 2 := by ring
                      _ ≤ (2 * r₂ ^ 2) * (4 * r₃ ^ 2) := Nat.mul_le_mul ha hb2
                      _ = 8 * (r₂ ^ 2 * r₃ ^ 2) := by ring
                  · have ha : q ≤ 2 * r₃ ^ 2 :=
                      le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq1_r₃)
                        (phi3_lt_two_mul_sq_n3 (by omega)))
                    have hb : q ≤ 2 * r₂ := le_of_lt (two_phi3_roots_lt hq_prime (by omega) hgt hq1_r₃ hq1_r₂)
                    have hb2 : q ^ 2 ≤ 4 * r₂ ^ 2 := by
                      calc q ^ 2 ≤ (2 * r₂) ^ 2 := Nat.pow_le_pow_left hb 2
                        _ = 4 * r₂ ^ 2 := by ring
                    calc q ^ 3 = q * q ^ 2 := by ring
                      _ ≤ (2 * r₃ ^ 2) * (4 * r₂ ^ 2) := Nat.mul_le_mul ha hb2
                      _ = 8 * (r₂ ^ 2 * r₃ ^ 2) := by ring
                calc q ^ 5 = q ^ 2 * q ^ 3 := by ring
                  _ ≤ (2 * r₁ ^ 2) * (8 * (r₂ ^ 2 * r₃ ^ 2)) := Nat.mul_le_mul h1 h23_lt
                  _ = 2 ^ 4 * (r₁ * r₂ * r₃) ^ 2 := by ring
                  _ ≤ 2 ^ 4 * D.M₁ ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod_le_M₁ 2)
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
                (extra := D.M₁ ^ 6 * W ^ 4 * q ^ 20) (by positivity)
                hn1 hrad_eq D.hK_eq hN2 hK2 (S := 23) (by decide) ?_
              rw [mul_one, pow_one, mul_one]
              have h1 := Nat.pow_le_pow_left hp_q4 7
              have h2 := Nat.pow_le_pow_left hM₁h₂W_4 3
              have h3 := Nat.pow_le_pow_left hW_le_KW2 4
              have h4 := Nat.pow_le_pow_left hq5_le 4
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
              calc P.p ^ 8 * (D.M₁ ^ 6 * W ^ 4 * q ^ 20)
                  ≤ P.p ^ 8 * (D.M₁ ^ 6 * W ^ 4 * q ^ 20) * h₂W ^ 3 :=
                    Nat.le_mul_of_pos_right _ (by positivity)
                _ = P.p ^ 7 * (D.M₁ ^ 2 * h₂W) ^ 3 * W ^ 4 * (q ^ 5) ^ 4 * P.p := by ring
                _ ≤ (2 * q ^ 4) ^ 7 * (q ^ 4 * W ^ 2) ^ 3 * (KW ^ 2) ^ 4 * (2 ^ 4 * D.M₁ ^ 2) ^ 4 * P.p :=
                    Nat.mul_le_mul_right P.p hcomb
                _ = 2 ^ 23 * (P.p * D.M₁ ^ 8 * W ^ 6 * q ^ 40 * KW ^ 8) * 1 := by ring
                _ ≤ 2 ^ 23 * (P.p * D.M₁ ^ 8 * W ^ 6 * q ^ 40 * KW ^ 8) * KW ^ 8 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 23 * (P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2 * (q * KW) ^ 16 *
                      (D.M₁ ^ 6 * W ^ 4 * q ^ 20)) := by ring
            · -- Partition (1, 1, 1, 1): q^7 ≤ 8 * M₁^2 (M = 3, S = 33 < 72)
              have hr₁S₁ : r₁ ∈ D.S₁ := (Finset.mem_filter.mp hr₁).1
              have hr₂S₁ : r₂ ∈ D.S₁ := (Finset.mem_filter.mp hr₂).1
              have hr₃S₁ : r₃ ∈ D.S₁ := (Finset.mem_filter.mp hr₃).1
              have hr₄S₁ : r₄ ∈ D.S₁ := (Finset.mem_filter.mp hr₄).1
              obtain ⟨_, hr₁5, _⟩ := D.hS₁_mod3 r₁ hr₁S₁
              have hq1_r₁ : q ∣ r₁ ^ 2 + r₁ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (Finset.mem_filter.mp hr₁).2
              have hq1_r₂ : q ∣ r₂ ^ 2 + r₂ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (Finset.mem_filter.mp hr₂).2
              have hq1_r₃ : q ∣ r₃ ^ 2 + r₃ + 1 :=
                (hq_prime.dvd_iff_one_le_factorization (by positivity)).mpr (Finset.mem_filter.mp hr₃).2
              have hprod_le_M₁ : r₁ * r₂ * r₃ * r₄ ≤ D.M₁ := by
                have hsub : ({r₁, r₂, r₃, r₄} : Finset ℕ) ⊆ D.S₁ := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub
                rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                  Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                  Finset.prod_pair (by omega), ← D.hM₁_def] at h1
                have heq_mul : r₁ * (r₂ * (r₃ * r₄)) = r₁ * r₂ * r₃ * r₄ := by ring
                rw [heq_mul] at h1
                exact Nat.le_of_dvd D.hM₁_pos h1
              have hq7_le : q ^ 7 ≤ 2 ^ 3 * D.M₁ ^ 2 := by
                have ha : q ≤ 2 * r₁ ^ 2 :=
                  le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hq1_r₁)
                    (phi3_lt_two_mul_sq_n3 (by omega)))
                have hb : q ^ 2 ≤ 4 * r₂ ^ 2 := by
                  have h := le_of_lt (two_phi3_roots_lt hq_prime (by omega) h12 hq1_r₁ hq1_r₂)
                  calc q ^ 2 ≤ (2 * r₂) ^ 2 := Nat.pow_le_pow_left h 2
                    _ = 4 * r₂ ^ 2 := by ring
                have hc : q ≤ r₃ := le_of_lt (three_phi3_roots_lt hq_prime h12 h23 hq1_r₁ hq1_r₂ hq1_r₃)
                have hd : q ≤ r₄ := by omega
                calc q ^ 7 = q * q ^ 2 * q ^ 2 * q ^ 2 := by ring
                  _ ≤ (2 * r₁ ^ 2) * (4 * r₂ ^ 2) * r₃ ^ 2 * r₄ ^ 2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.pow_le_pow_left hc 2))
                        (Nat.pow_le_pow_left hd 2)
                  _ = 2 ^ 3 * (r₁ * r₂ * r₃ * r₄) ^ 2 := by ring
                  _ ≤ 2 ^ 3 * D.M₁ ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod_le_M₁ 2)
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
                (extra := D.M₁ ^ 2 * q ^ 28) (by positivity)
                hn1 hrad_eq D.hK_eq hN2 hK2 (S := 33) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q4 21
              have h2 := Nat.pow_le_pow_left hq7_le 4
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul h1 hM₁h₂W_4) h2
              calc P.p ^ (8 * 3) * (D.M₁ ^ 2 * q ^ 28)
                  ≤ P.p ^ (8 * 3) * (D.M₁ ^ 2 * q ^ 28) * h₂W := Nat.le_mul_of_pos_right _ (by positivity)
                _ = P.p ^ 21 * (D.M₁ ^ 2 * h₂W) * (q ^ 7) ^ 4 * P.p ^ 3 := by ring
                _ ≤ (2 * q ^ 4) ^ 21 * (q ^ 4 * W ^ 2) * (2 ^ 3 * D.M₁ ^ 2) ^ 4 * P.p ^ 3 :=
                    Nat.mul_le_mul_right (P.p ^ 3) hcomb
                _ = 2 ^ 33 * (P.p ^ 3 * D.M₁ ^ 8 * W ^ 2 * q ^ 88) * 1 := by ring
                _ ≤ 2 ^ 33 * (P.p ^ 3 * D.M₁ ^ 8 * W ^ 2 * q ^ 88) * (KW ^ 48 * W ^ 4) :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 33 * ((P.p * D.M₁ ^ 2 * q ^ 4 * W ^ 2) ^ 3 * (q * KW) ^ (16 * 3) *
                      (D.M₁ ^ 2 * q ^ 28)) := by ring

/-! ### Section 5 — Exhaustive `H2` (`e_q = 1`) Closure to `9/16` (`< 2 ^ 24 * n ^ 9`) -/

/-- Ordered `H2-2b` (`r₁ ≠ r₂`, `f₁ = f₂ = 2`, `a₁ ≤ a₂`) closure across all 15 `(a₁, a₂)` pairs. -/
private theorem not3_branch_H22b_ordered
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (D : M1M2Decomp P)
    {q r₁ r₂ : ℕ} (hqS₁ : q ∈ D.S₁) (hp_dvd : P.p ∣ σ 1 (q ^ 2))
    (hr₁S₂ : r₁ ∈ D.S₂) (hr₂S₂ : r₂ ∈ D.S₂) (hne : r₁ ≠ r₂)
    (hf₁ : P.m.factorization r₁ = 2) (hf₂ : P.m.factorization r₂ = 2)
    (hq_dvd_r₁ : q ∣ σ 1 (r₁ ^ 4)) (hq_dvd_r₂ : q ∣ σ 1 (r₂ ^ 4))
    (ha_le : D.h₂.factorization r₁ ≤ D.h₂.factorization r₂) :
    (radical n) ^ 16 < 2 ^ 24 * n ^ 9 := by
  have hn_pos : 0 < n := hperf.2
  obtain ⟨hn1, hp1, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  obtain ⟨hq_prime, hq5, _⟩ := D.hS₁_mod3 q hqS₁
  have hr₁_m : r₁ ∈ P.m.primeFactors := by rw [D.hS₂_def] at hr₁S₂; exact (Finset.mem_filter.mp hr₁S₂).1
  have hr₂_m : r₂ ∈ P.m.primeFactors := by rw [D.hS₂_def] at hr₂S₂; exact (Finset.mem_filter.mp hr₂S₂).1
  have hr₁p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_m
  have hr₂p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_m
  have hr₁5 : 5 ≤ r₁ := ge_five_of_mem_m_not3 hodd hnot3 P hr₁_m
  have hr₂5 : 5 ≤ r₂ := ge_five_of_mem_m_not3 hodd hnot3 P hr₂_m
  have hM₁p : 0 < D.M₁ := D.hM₁_pos
  have hh₁p : 0 < D.h₁ := D.hh₁_pos
  have hqp : 0 < q := hq_prime.pos
  have hpp : 0 < P.p := P.hp_prime.pos
  have hr₁pos : 0 < r₁ := hr₁p.pos
  have hr₂pos : 0 < r₂ := hr₂p.pos
  -- Split M₂ = r₁^2 * r₂^2 * W, K = r₁ * r₂ * KW, h₂ = h₂B * h₂W
  have hT_sub : ({r₁, r₂} : Finset ℕ) ⊆ D.S₂ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsplit := split_M2_subset D {r₁, r₂} hT_sub
  dsimp only at hsplit
  rw [Finset.prod_pair hne, Finset.prod_pair hne, hf₁, hf₂] at hsplit
  simp only [show 2 - 1 = 1 by decide, pow_one] at hsplit
  rcases hsplit with ⟨_, hW_pos, _, hKW_pos, hh₂B_pos, hh₂W_pos, hM₂_eq, hK_eq_split, hcop_BW,
    _, hh₂_eq, hh₂B_dvd, hh₂W_dvd, hh₂W_le⟩
  set W : ℕ := ∏ x ∈ D.S₂ \ {r₁, r₂}, x ^ P.m.factorization x
  set KW : ℕ := ∏ x ∈ D.S₂ \ {r₁, r₂}, x ^ (P.m.factorization x - 1)
  set h₂B : ℕ := Nat.gcd D.h₂ ((r₁ ^ 2 * r₂ ^ 2) ^ 2)
  set h₂W : ℕ := Nat.gcd D.h₂ (W ^ 2)
  change D.M₂ = r₁ ^ 2 * r₂ ^ 2 * W at hM₂_eq
  change D.K = r₁ * r₂ * KW at hK_eq_split
  have hN_eq : n = P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 := by
    calc n = P.p * P.m ^ 2 := hn1
      _ = P.p * (D.M₁ * (r₁ ^ 2 * r₂ ^ 2 * W)) ^ 2 := by rw [D.hm_eq, hM₂_eq]
      _ = P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 := by ring
  -- Extract a₁, a₂ such that h₂B = r₁^a₁ * r₂^a₂ with a₁ ≤ a₂ ≤ 4
  set a₁ : ℕ := D.h₂.factorization r₁
  set a₂ : ℕ := D.h₂.factorization r₂
  have hr₁_ndvd_W : ¬ (r₁ ∣ W) := by
    intro hd
    have hcop : Nat.Coprime r₁ W :=
      hcop_BW.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r₁ (by decide)) _)
    exact hr₁p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hr₂_ndvd_W : ¬ (r₂ ∣ W) := by
    intro hd
    have hcop : Nat.Coprime r₂ W :=
      hcop_BW.coprime_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self r₂ (by decide)) _)
    exact hr₂p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hr₁_ndvd_h₂W : ¬ (r₁ ∣ h₂W) := fun h ↦ hr₁_ndvd_W (hr₁p.dvd_of_dvd_pow (dvd_trans h hh₂W_dvd))
  have hr₂_ndvd_h₂W : ¬ (r₂ ∣ h₂W) := fun h ↦ hr₂_ndvd_W (hr₂p.dvd_of_dvd_pow (dvd_trans h hh₂W_dvd))
  have hh₂B_dvd4 : h₂B ∣ r₁ ^ 4 * r₂ ^ 4 := by
    have : (r₁ ^ 2 * r₂ ^ 2) ^ 2 = r₁ ^ 4 * r₂ ^ 4 := by ring
    rwa [← this]
  have hh₂B_fact : ∀ x, h₂B.factorization x ≤ (r₁ ^ 4 * r₂ ^ 4).factorization x :=
    (Nat.factorization_le_iff_dvd hh₂B_pos.ne'
      (mul_ne_zero (pow_ne_zero 4 hr₁p.ne_zero) (pow_ne_zero 4 hr₂p.ne_zero))).mpr hh₂B_dvd4
  have ha₁_eq : h₂B.factorization r₁ = a₁ := by
    have := congrArg (fun z ↦ z.factorization r₁) hh₂_eq
    rw [Nat.factorization_mul hh₂B_pos.ne' hh₂W_pos.ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd hr₁_ndvd_h₂W, add_zero] at this
    exact this.symm
  have ha₂_eq : h₂B.factorization r₂ = a₂ := by
    have := congrArg (fun z ↦ z.factorization r₂) hh₂_eq
    rw [Nat.factorization_mul hh₂B_pos.ne' hh₂W_pos.ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd hr₂_ndvd_h₂W, add_zero] at this
    exact this.symm
  have ha₁_le4 : a₁ ≤ 4 := by
    have h := hh₂B_fact r₁
    rw [ha₁_eq, Nat.factorization_mul (pow_ne_zero 4 hr₁p.ne_zero) (pow_ne_zero 4 hr₂p.ne_zero),
      add_apply, hr₁p.factorization_pow, hr₂p.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_apply] at h
    simp only [hne, ↓reduceIte, add_zero] at h; exact h
  have ha₂_le4 : a₂ ≤ 4 := by
    have h := hh₂B_fact r₂
    rw [ha₂_eq, Nat.factorization_mul (pow_ne_zero 4 hr₁p.ne_zero) (pow_ne_zero 4 hr₂p.ne_zero),
      add_apply, hr₁p.factorization_pow, hr₂p.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_apply] at h
    simp only [Ne.symm hne, ↓reduceIte, zero_add] at h; exact h
  have hh₂B_eq : h₂B = r₁ ^ a₁ * r₂ ^ a₂ := by
    refine Nat.eq_of_factorization_eq hh₂B_pos.ne'
      (mul_ne_zero (pow_ne_zero a₁ hr₁p.ne_zero) (pow_ne_zero a₂ hr₂p.ne_zero)) fun x ↦ ?_
    rw [Nat.factorization_mul (pow_ne_zero a₁ hr₁p.ne_zero) (pow_ne_zero a₂ hr₂p.ne_zero),
      add_apply, hr₁p.factorization_pow, hr₂p.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hx1 : x = r₁
    · subst hx1; simp only [↓reduceIte, hne, add_zero]; exact ha₁_eq
    · by_cases hx2 : x = r₂
      · subst hx2; simp only [hx1, ↓reduceIte, zero_add]; exact ha₂_eq
      · simp only [hx1, hx2, ↓reduceIte, zero_add]
        have h := hh₂B_fact x
        rw [Nat.factorization_mul (pow_ne_zero 4 hr₁p.ne_zero) (pow_ne_zero 4 hr₂p.ne_zero),
          add_apply, hr₁p.factorization_pow, hr₂p.factorization_pow,
          Finsupp.single_apply, Finsupp.single_apply] at h
        simp only [hx1, hx2, ↓reduceIte, add_zero] at h
        omega
  -- Common inequalities for all 15 pairs
  have hq_e1 : P.m.factorization q = 1 := by
    rw [D.hS₁_def] at hqS₁; exact (Finset.mem_filter.mp hqS₁).2
  have hp_dvd_f : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    simpa only [hq_e1, mul_one] using hp_dvd
  obtain ⟨_, hq2h₁_le, _, _⟩ := h2_decoupling_bounds hodd hα1 D hqS₁ hp_dvd_f
  have hphi3_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [sigma_one_prime_sq_n3 hq_prime] at hp_dvd
  have hp_q2 : P.p ≤ 2 * q ^ 2 :=
    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hphi3_dvd) (phi3_lt_two_mul_sq_n3 (by omega)))
  have hq_r1 : q ≤ 2 * r₁ ^ 4 :=
    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hr₁p) hq_dvd_r₁)
      (sigma_prime_pow_lt_two_mul_n3 hr₁p (by omega) 4))
  have hq_r2 : q ≤ 2 * r₂ ^ 4 :=
    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hr₂p) hq_dvd_r₂)
      (sigma_prime_pow_lt_two_mul_n3 hr₂p (by omega) 4))
  have hp_h : P.p ≤ 2 * (D.h₁ * r₁ ^ a₁ * r₂ ^ a₂ * h₂W) := by
    have : P.p + 1 = 2 * (D.h₁ * r₁ ^ a₁ * r₂ ^ a₂ * h₂W) := by
      rw [← D.hh_def, D.hh_eq, hh₂_eq, hh₂B_eq] at hp1; linarith
    omega
  obtain ⟨k, hk_raw⟩ := hphi3_dvd
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk_raw
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp'; · simp at hk_eq
    · exact hp'
  obtain ⟨A₁, hA₁_raw⟩ := hq_dvd_r₁
  have hA₁_eq : A₁ * q = σ 1 (r₁ ^ 4) := by rw [mul_comm]; exact hA₁_raw.symm
  have hA₁1 : 1 ≤ A₁ := by
    rcases Nat.eq_zero_or_pos A₁ with rfl | hp'
    · rw [zero_mul] at hA₁_eq; have := sigma_prime_pow_pos_n3 hr₁p (e := 4); omega
    · exact hp'
  obtain ⟨A₂, hA₂_raw⟩ := hq_dvd_r₂
  have hA₂_eq : A₂ * q = σ 1 (r₂ ^ 4) := by rw [mul_comm]; exact hA₂_raw.symm
  have hA₂1 : 1 ≤ A₂ := by
    rcases Nat.eq_zero_or_pos A₂ with rfl | hp'
    · rw [zero_mul] at hA₂_eq; have := sigma_prime_pow_pos_n3 hr₂p (e := 4); omega
    · exact hp'
  have hh₂_dvd_p1 : D.h₂ ∣ P.p + 1 := by
    have hd2 : D.h₂ ∣ D.h := ⟨D.h₁, by rw [mul_comm, D.hh_eq]⟩
    have hd3 : D.h ∣ P.p + 1 := ⟨2, by rw [mul_comm, D.hh_def]; exact hp1⟩
    exact dvd_trans hd2 hd3
  have hr₁a₁_p1 : r₁ ^ a₁ ∣ P.p + 1 := by
    have hd1 : r₁ ^ a₁ ∣ h₂B := ⟨r₂ ^ a₂, hh₂B_eq⟩
    have hd2 : h₂B ∣ D.h₂ := ⟨h₂W, hh₂_eq⟩
    exact dvd_trans (dvd_trans hd1 hd2) hh₂_dvd_p1
  have hr₂a₂_p1 : r₂ ^ a₂ ∣ P.p + 1 := by
    have hd1 : r₂ ^ a₂ ∣ h₂B := ⟨r₁ ^ a₁, by rw [mul_comm, hh₂B_eq]⟩
    have hd2 : h₂B ∣ D.h₂ := ⟨h₂W, hh₂_eq⟩
    exact dvd_trans (dvd_trans hd1 hd2) hh₂_dvd_p1
  have hp_r1_8 : 1 ≤ a₁ → P.p ≤ 2 ^ 3 * r₁ ^ 7 := fun h1 ↦
    not3_H22b_mod_r_resultant hq_prime hq5 hr₁p hr₁5 hk1 hA₁1 h1 ha₁_le4 hk_eq hA₁_eq hr₁a₁_p1
  have hp_r2_8 : 1 ≤ a₂ → P.p ≤ 2 ^ 3 * r₂ ^ 7 := fun h2 ↦
    not3_H22b_mod_r_resultant hq_prime hq5 hr₂p hr₂5 hk1 hA₂1 h2 ha₂_le4 hk_eq hA₂_eq hr₂a₂_p1
  have hp_r1_t1 : a₁ = 3 ∨ a₁ = 4 → P.p ≤ 2 ^ 2 * r₁ ^ (9 - a₁) := fun h34 ↦
    le_of_lt (not3_H22b_a3_a4_bound hq_prime hq5 hr₁p hr₁5 hk1 hA₁1 h34 hk_eq hA₁_eq hr₁a₁_p1)
  have hp_r2_t1 : a₂ = 3 ∨ a₂ = 4 → P.p ≤ 2 ^ 2 * r₂ ^ (9 - a₂) := fun h34 ↦
    le_of_lt (not3_H22b_a3_a4_bound hq_prime hq5 hr₂p hr₂5 hk1 hA₂1 h34 hk_eq hA₂_eq hr₂a₂_p1)
  -- Exhaustive case split over the 15 ordered pairs 0 ≤ a₁ ≤ a₂ ≤ 4
  interval_cases ha1 : a₁ <;> interval_cases ha2 : a₂
  · -- (0, 0): M = 1, S = 17 < 24
    simp only [pow_zero, mul_one] at hp_h
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
      (extra := D.h₁ * h₂W * q ^ 12) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 17) (by decide) ?_
    rw [mul_one, pow_one, mul_one]
    have h1 := Nat.pow_le_pow_left hp_q2 6
    have h2 := Nat.pow_le_pow_left hq_r1 5
    have h3 := Nat.pow_le_pow_left hq_r2 5
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hq2h₁_le) hh₂W_le) hp_h
    calc P.p ^ 8 * (D.h₁ * h₂W * q ^ 12)
        = P.p ^ 6 * q ^ 5 * q ^ 5 * (q ^ 2 * D.h₁) * h₂W * P.p * P.p := by ring
      _ ≤ (2 * q ^ 2) ^ 6 * (2 * r₁ ^ 4) ^ 5 * (2 * r₂ ^ 4) ^ 5 * D.M₁ ^ 2 * W ^ 2 *
            (2 * (D.h₁ * h₂W)) * P.p := Nat.mul_le_mul_right P.p hcomb
      _ = 2 ^ 17 * (P.p * D.M₁ ^ 2 * r₁ ^ 20 * r₂ ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 12)) * 1 := by ring
      _ ≤ 2 ^ 17 * (P.p * D.M₁ ^ 2 * r₁ ^ 20 * r₂ ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 12)) * KW ^ 16 :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 17 * (P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 * (r₁ * r₂ * KW) ^ 16 *
            (D.h₁ * h₂W * q ^ 12)) := by ring
  · -- (0, 1): M = 7, S = 119 < 168
    simp only [pow_zero, pow_one, mul_one] at hp_h
    have hr2 := hp_r2_8 (by decide)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 7) hn_pos
      (extra := D.h₁ ^ 7 * h₂W ^ 7 * q ^ 46) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 119) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 23
    have h2 := Nat.pow_le_pow_left hq_r1 32
    have h3 := Nat.pow_le_pow_left hq2h₁_le 7
    have h4 := Nat.pow_le_pow_left hh₂W_le 7
    have h5 := Nat.pow_le_pow_left hr2 19
    have h6 := Nat.pow_le_pow_left hp_h 7
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 7) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 46)
        = P.p ^ 23 * q ^ 32 * (q ^ 2 * D.h₁) ^ 7 * h₂W ^ 7 * P.p ^ 19 * P.p ^ 7 * P.p ^ 7 := by ring
      _ ≤ (2 * q ^ 2) ^ 23 * (2 * r₁ ^ 4) ^ 32 * (D.M₁ ^ 2) ^ 7 * (W ^ 2) ^ 7 *
            (2 ^ 3 * r₂ ^ 7) ^ 19 * (2 * (D.h₁ * r₂ * h₂W)) ^ 7 * P.p ^ 7 :=
          Nat.mul_le_mul_right (P.p ^ 7) hcomb
      _ = 2 ^ 119 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 128 * r₂ ^ 140 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 46)) * 1 := by ring
      _ ≤ 2 ^ 119 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 128 * r₂ ^ 140 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 46)) * (KW ^ 112 * r₁ ^ 12) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 119 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 7 * (r₁ * r₂ * KW) ^ (16 * 7) *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 46)) := by ring
  · -- (0, 2): M = 7, S = 119 < 168
    simp only [pow_zero, mul_one] at hp_h
    have hr2 := hp_r2_8 (by decide)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 7) hn_pos
      (extra := D.h₁ ^ 7 * h₂W ^ 7 * q ^ 48) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 119) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 24
    have h2 := Nat.pow_le_pow_left hq_r1 34
    have h3 := Nat.pow_le_pow_left hq2h₁_le 7
    have h4 := Nat.pow_le_pow_left hh₂W_le 7
    have h5 := Nat.pow_le_pow_left hr2 18
    have h6 := Nat.pow_le_pow_left hp_h 7
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 7) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 48)
        = P.p ^ 24 * q ^ 34 * (q ^ 2 * D.h₁) ^ 7 * h₂W ^ 7 * P.p ^ 18 * P.p ^ 7 * P.p ^ 7 := by ring
      _ ≤ (2 * q ^ 2) ^ 24 * (2 * r₁ ^ 4) ^ 34 * (D.M₁ ^ 2) ^ 7 * (W ^ 2) ^ 7 *
            (2 ^ 3 * r₂ ^ 7) ^ 18 * (2 * (D.h₁ * r₂ ^ 2 * h₂W)) ^ 7 * P.p ^ 7 :=
          Nat.mul_le_mul_right (P.p ^ 7) hcomb
      _ = 2 ^ 119 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 136 * r₂ ^ 140 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 48)) * 1 := by ring
      _ ≤ 2 ^ 119 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 136 * r₂ ^ 140 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 48)) * (KW ^ 112 * r₁ ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 119 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 7 * (r₁ * r₂ * KW) ^ (16 * 7) *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 48)) := by ring
  · -- (0, 3): M = 6, S = 85 < 144
    simp only [pow_zero, mul_one] at hp_h
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 6 := hp_r2_t1 (Or.inl rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 6) hn_pos
      (extra := D.h₁ ^ 6 * h₂W ^ 6 * q ^ 38) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 85) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 19
    have h2 := Nat.pow_le_pow_left hq_r1 26
    have h3 := Nat.pow_le_pow_left hq2h₁_le 6
    have h4 := Nat.pow_le_pow_left hh₂W_le 6
    have h5 := Nat.pow_le_pow_left hr2 17
    have h6 := Nat.pow_le_pow_left hp_h 6
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 6) * (D.h₁ ^ 6 * h₂W ^ 6 * q ^ 38)
        = P.p ^ 19 * q ^ 26 * (q ^ 2 * D.h₁) ^ 6 * h₂W ^ 6 * P.p ^ 17 * P.p ^ 6 * P.p ^ 6 := by ring
      _ ≤ (2 * q ^ 2) ^ 19 * (2 * r₁ ^ 4) ^ 26 * (D.M₁ ^ 2) ^ 6 * (W ^ 2) ^ 6 *
            (2 ^ 2 * r₂ ^ 6) ^ 17 * (2 * (D.h₁ * r₂ ^ 3 * h₂W)) ^ 6 * P.p ^ 6 :=
          Nat.mul_le_mul_right (P.p ^ 6) hcomb
      _ = 2 ^ 85 * (P.p ^ 6 * D.M₁ ^ 12 * r₁ ^ 104 * r₂ ^ 120 * W ^ 12 *
            (D.h₁ ^ 6 * h₂W ^ 6 * q ^ 38)) * 1 := by ring
      _ ≤ 2 ^ 85 * (P.p ^ 6 * D.M₁ ^ 12 * r₁ ^ 104 * r₂ ^ 120 * W ^ 12 *
            (D.h₁ ^ 6 * h₂W ^ 6 * q ^ 38)) * (KW ^ 96 * r₁ ^ 16) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 85 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 6 * (r₁ * r₂ * KW) ^ (16 * 6) *
            (D.h₁ ^ 6 * h₂W ^ 6 * q ^ 38)) := by ring
  · -- (0, 4): M = 1, S = 15 < 24
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 5 := hp_r2_t1 (Or.inr rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
      (extra := q ^ 6) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 15) (by decide) ?_
    rw [mul_one, pow_one, mul_one]
    have h1 := Nat.pow_le_pow_left hp_q2 3
    have h2 := Nat.pow_le_pow_left hq_r1 4
    have h3 := Nat.pow_le_pow_left hr2 4
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hq2h₁_le) h3
    calc P.p ^ 8 * q ^ 6
        ≤ P.p ^ 8 * q ^ 6 * D.h₁ := Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p ^ 3 * q ^ 4 * (q ^ 2 * D.h₁) * P.p ^ 4 * P.p := by ring
      _ ≤ (2 * q ^ 2) ^ 3 * (2 * r₁ ^ 4) ^ 4 * D.M₁ ^ 2 * (2 ^ 2 * r₂ ^ 5) ^ 4 * P.p :=
          Nat.mul_le_mul_right P.p hcomb
      _ = 2 ^ 15 * (P.p * D.M₁ ^ 2 * r₁ ^ 16 * r₂ ^ 20 * q ^ 6) * 1 := by ring
      _ ≤ 2 ^ 15 * (P.p * D.M₁ ^ 2 * r₁ ^ 16 * r₂ ^ 20 * q ^ 6) * (KW ^ 16 * W ^ 2 * r₁ ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 15 * (P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 * (r₁ * r₂ * KW) ^ 16 * q ^ 6) := by ring
  · -- (1, 1): M = 5, S = 91 < 120
    simp only [pow_one] at hp_h
    have hr1 := hp_r1_8 (by decide)
    have hr2 := hp_r2_8 (by decide)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 5) hn_pos
      (extra := D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 91) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 5
    have h2 := Nat.pow_le_pow_left hq2h₁_le 5
    have h3 := Nat.pow_le_pow_left hh₂W_le 2
    have h4 := Nat.pow_le_pow_left hr1 14
    have h5 := Nat.pow_le_pow_left hr2 14
    have h6 := Nat.pow_le_pow_left hp_h 2
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 5) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)
        ≤ P.p ^ (8 * 5) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10) * D.h₁ ^ 3 :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p ^ 5 * (q ^ 2 * D.h₁) ^ 5 * h₂W ^ 2 * P.p ^ 14 * P.p ^ 14 * P.p ^ 2 * P.p ^ 5 := by ring
      _ ≤ (2 * q ^ 2) ^ 5 * (D.M₁ ^ 2) ^ 5 * (W ^ 2) ^ 2 * (2 ^ 3 * r₁ ^ 7) ^ 14 *
            (2 ^ 3 * r₂ ^ 7) ^ 14 * (2 * (D.h₁ * r₁ * r₂ * h₂W)) ^ 2 * P.p ^ 5 :=
          Nat.mul_le_mul_right (P.p ^ 5) hcomb
      _ = 2 ^ 91 * (P.p ^ 5 * D.M₁ ^ 10 * r₁ ^ 100 * r₂ ^ 100 * W ^ 4 *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) * 1 := by ring
      _ ≤ 2 ^ 91 * (P.p ^ 5 * D.M₁ ^ 10 * r₁ ^ 100 * r₂ ^ 100 * W ^ 4 *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) * (KW ^ 80 * W ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 91 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 5 * (r₁ * r₂ * KW) ^ (16 * 5) *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) := by ring
  · -- (1, 2): M = 14, S = 252 < 336
    simp only [pow_one] at hp_h
    have hr1 := hp_r1_8 (by decide)
    have hr2 := hp_r2_8 (by decide)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 14) hn_pos
      (extra := D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 252) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 14
    have h2 := Nat.pow_le_pow_left hq2h₁_le 14
    have h3 := Nat.pow_le_pow_left hh₂W_le 7
    have h4 := Nat.pow_le_pow_left hr1 39
    have h5 := Nat.pow_le_pow_left hr2 38
    have h6 := Nat.pow_le_pow_left hp_h 7
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 14) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28)
        ≤ P.p ^ (8 * 14) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28) * D.h₁ ^ 7 :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p ^ 14 * (q ^ 2 * D.h₁) ^ 14 * h₂W ^ 7 * P.p ^ 39 * P.p ^ 38 * P.p ^ 7 * P.p ^ 14 := by ring
      _ ≤ (2 * q ^ 2) ^ 14 * (D.M₁ ^ 2) ^ 14 * (W ^ 2) ^ 7 * (2 ^ 3 * r₁ ^ 7) ^ 39 *
            (2 ^ 3 * r₂ ^ 7) ^ 38 * (2 * (D.h₁ * r₁ * r₂ ^ 2 * h₂W)) ^ 7 * P.p ^ 14 :=
          Nat.mul_le_mul_right (P.p ^ 14) hcomb
      _ = 2 ^ 252 * (P.p ^ 14 * D.M₁ ^ 28 * r₁ ^ 280 * r₂ ^ 280 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28)) * 1 := by
          have h2pow : 2 ^ 14 * (2 ^ 3) ^ 39 * (2 ^ 3) ^ 38 * 2 ^ 7 = 2 ^ 252 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          rw [mul_pow 2, mul_pow (2 ^ 3), mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
          generalize (2 ^ 14 : ℕ) = c1; generalize ((2 ^ 3) ^ 39 : ℕ) = c2
          generalize ((2 ^ 3) ^ 38 : ℕ) = c3; generalize (2 ^ 7 : ℕ) = c4; ring
      _ ≤ 2 ^ 252 * (P.p ^ 14 * D.M₁ ^ 28 * r₁ ^ 280 * r₂ ^ 280 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28)) * (KW ^ 224 * W ^ 14) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 252 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 14 * (r₁ * r₂ * KW) ^ (16 * 14) *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 28)) := by generalize (2 ^ 252 : ℕ) = c0; ring
  · -- (1, 3): M = 21, S = 317 < 504
    simp only [pow_one] at hp_h
    have hr1 := hp_r1_8 (by decide)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 6 := hp_r2_t1 (Or.inl rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 21) hn_pos
      (extra := D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 317) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 21
    have h2 := Nat.pow_le_pow_left hq2h₁_le 21
    have h3 := Nat.pow_le_pow_left hh₂W_le 14
    have h4 := Nat.pow_le_pow_left hr1 58
    have h5 := Nat.pow_le_pow_left hr2 54
    have h6 := Nat.pow_le_pow_left hp_h 14
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 21) * (D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42)
        ≤ P.p ^ (8 * 21) * (D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42) * D.h₁ ^ 7 :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p ^ 21 * (q ^ 2 * D.h₁) ^ 21 * h₂W ^ 14 * P.p ^ 58 * P.p ^ 54 * P.p ^ 14 * P.p ^ 21 := by ring
      _ ≤ (2 * q ^ 2) ^ 21 * (D.M₁ ^ 2) ^ 21 * (W ^ 2) ^ 14 * (2 ^ 3 * r₁ ^ 7) ^ 58 *
            (2 ^ 2 * r₂ ^ 6) ^ 54 * (2 * (D.h₁ * r₁ * r₂ ^ 3 * h₂W)) ^ 14 * P.p ^ 21 :=
          Nat.mul_le_mul_right (P.p ^ 21) hcomb
      _ = 2 ^ 317 * (P.p ^ 21 * D.M₁ ^ 42 * r₁ ^ 420 * r₂ ^ 366 * W ^ 28 *
            (D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42)) * 1 := by
          have h2pow : 2 ^ 21 * (2 ^ 3) ^ 58 * (2 ^ 2) ^ 54 * 2 ^ 14 = 2 ^ 317 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          rw [mul_pow 2, mul_pow (2 ^ 3), mul_pow (2 ^ 2), mul_pow 2, ← h2pow]
          generalize (2 ^ 21 : ℕ) = c1; generalize ((2 ^ 3) ^ 58 : ℕ) = c2
          generalize ((2 ^ 2) ^ 54 : ℕ) = c3; generalize (2 ^ 14 : ℕ) = c4; ring
      _ ≤ 2 ^ 317 * (P.p ^ 21 * D.M₁ ^ 42 * r₁ ^ 420 * r₂ ^ 366 * W ^ 28 *
            (D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42)) * (KW ^ 336 * W ^ 14 * r₂ ^ 54) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 317 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 21 * (r₁ * r₂ * KW) ^ (16 * 21) *
            (D.h₁ ^ 14 * h₂W ^ 14 * q ^ 42)) := by generalize (2 ^ 317 : ℕ) = c0; ring
  · -- (1, 4): M = 7, S = 103 < 168
    simp only [pow_one] at hp_h
    have hr1 := hp_r1_8 (by decide)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 5 := hp_r2_t1 (Or.inr rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 7) hn_pos
      (extra := D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 103) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 7
    have h2 := Nat.pow_le_pow_left hq2h₁_le 7
    have h3 := Nat.pow_le_pow_left hh₂W_le 7
    have h4 := Nat.pow_le_pow_left hr1 19
    have h5 := Nat.pow_le_pow_left hr2 16
    have h6 := Nat.pow_le_pow_left hp_h 7
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 7) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)
        = P.p ^ 7 * (q ^ 2 * D.h₁) ^ 7 * h₂W ^ 7 * P.p ^ 19 * P.p ^ 16 * P.p ^ 7 * P.p ^ 7 := by ring
      _ ≤ (2 * q ^ 2) ^ 7 * (D.M₁ ^ 2) ^ 7 * (W ^ 2) ^ 7 * (2 ^ 3 * r₁ ^ 7) ^ 19 *
            (2 ^ 2 * r₂ ^ 5) ^ 16 * (2 * (D.h₁ * r₁ * r₂ ^ 4 * h₂W)) ^ 7 * P.p ^ 7 :=
          Nat.mul_le_mul_right (P.p ^ 7) hcomb
      _ = 2 ^ 103 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 140 * r₂ ^ 108 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) * 1 := by ring
      _ ≤ 2 ^ 103 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 140 * r₂ ^ 108 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) * (KW ^ 112 * r₂ ^ 32) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 103 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 7 * (r₁ * r₂ * KW) ^ (16 * 7) *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) := by ring
  · -- (2, 2): M = 3, S = 53 < 72
    have hr1 := hp_r1_8 (by decide)
    have hr2 := hp_r2_8 (by decide)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
      (extra := D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 53) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 3
    have h2 := Nat.pow_le_pow_left hq2h₁_le 3
    have h3 := Nat.pow_le_pow_left hh₂W_le 2
    have h4 := Nat.pow_le_pow_left hr1 8
    have h5 := Nat.pow_le_pow_left hr2 8
    have h6 := Nat.pow_le_pow_left hp_h 2
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 3) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)
        ≤ P.p ^ (8 * 3) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6) * D.h₁ :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p ^ 3 * (q ^ 2 * D.h₁) ^ 3 * h₂W ^ 2 * P.p ^ 8 * P.p ^ 8 * P.p ^ 2 * P.p ^ 3 := by ring
      _ ≤ (2 * q ^ 2) ^ 3 * (D.M₁ ^ 2) ^ 3 * (W ^ 2) ^ 2 * (2 ^ 3 * r₁ ^ 7) ^ 8 *
            (2 ^ 3 * r₂ ^ 7) ^ 8 * (2 * (D.h₁ * r₁ ^ 2 * r₂ ^ 2 * h₂W)) ^ 2 * P.p ^ 3 :=
          Nat.mul_le_mul_right (P.p ^ 3) hcomb
      _ = 2 ^ 53 * (P.p ^ 3 * D.M₁ ^ 6 * r₁ ^ 60 * r₂ ^ 60 * W ^ 4 *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) * 1 := by ring
      _ ≤ 2 ^ 53 * (P.p ^ 3 * D.M₁ ^ 6 * r₁ ^ 60 * r₂ ^ 60 * W ^ 4 *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) * (KW ^ 48 * W ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 53 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 3 * (r₁ * r₂ * KW) ^ (16 * 3) *
            (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) := by ring
  · -- (2, 3): M = 7, S = 102 < 168
    have hr1 := hp_r1_8 (by decide)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 6 := hp_r2_t1 (Or.inl rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 7) hn_pos
      (extra := D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 102) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hp_q2 7
    have h2 := Nat.pow_le_pow_left hq2h₁_le 7
    have h3 := Nat.pow_le_pow_left hh₂W_le 7
    have h4 := Nat.pow_le_pow_left hr1 18
    have h5 := Nat.pow_le_pow_left hr2 17
    have h6 := Nat.pow_le_pow_left hp_h 7
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    calc P.p ^ (8 * 7) * (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)
        = P.p ^ 7 * (q ^ 2 * D.h₁) ^ 7 * h₂W ^ 7 * P.p ^ 18 * P.p ^ 17 * P.p ^ 7 * P.p ^ 7 := by ring
      _ ≤ (2 * q ^ 2) ^ 7 * (D.M₁ ^ 2) ^ 7 * (W ^ 2) ^ 7 * (2 ^ 3 * r₁ ^ 7) ^ 18 *
            (2 ^ 2 * r₂ ^ 6) ^ 17 * (2 * (D.h₁ * r₁ ^ 2 * r₂ ^ 3 * h₂W)) ^ 7 * P.p ^ 7 :=
          Nat.mul_le_mul_right (P.p ^ 7) hcomb
      _ = 2 ^ 102 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 140 * r₂ ^ 123 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) * 1 := by ring
      _ ≤ 2 ^ 102 * (P.p ^ 7 * D.M₁ ^ 14 * r₁ ^ 140 * r₂ ^ 123 * W ^ 14 *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) * (KW ^ 112 * r₂ ^ 17) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 102 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 7 * (r₁ * r₂ * KW) ^ (16 * 7) *
            (D.h₁ ^ 7 * h₂W ^ 7 * q ^ 14)) := by ring
  · -- (2, 4): M = 7, S = 117 < 168
    have hr1 := hp_r1_8 (by decide)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 5 := hp_r2_t1 (Or.inr rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 7) hn_pos
      (extra := q ^ 2) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 117) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hr1 20
    have h2 := Nat.pow_le_pow_left hr2 28
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_q2 hq2h₁_le) h1) h2
    calc P.p ^ (8 * 7) * q ^ 2
        ≤ P.p ^ (8 * 7) * q ^ 2 * D.h₁ := Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p * (q ^ 2 * D.h₁) * P.p ^ 20 * P.p ^ 28 * P.p ^ 7 := by ring
      _ ≤ (2 * q ^ 2) * D.M₁ ^ 2 * (2 ^ 3 * r₁ ^ 7) ^ 20 * (2 ^ 2 * r₂ ^ 5) ^ 28 * P.p ^ 7 :=
          Nat.mul_le_mul_right (P.p ^ 7) hcomb
      _ = 2 ^ 117 * (P.p ^ 7 * D.M₁ ^ 2 * r₁ ^ 140 * r₂ ^ 140 * q ^ 2) * 1 := by ring
      _ ≤ 2 ^ 117 * (P.p ^ 7 * D.M₁ ^ 2 * r₁ ^ 140 * r₂ ^ 140 * q ^ 2) *
            (KW ^ 112 * D.M₁ ^ 12 * W ^ 14) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 117 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 7 * (r₁ * r₂ * KW) ^ (16 * 7) *
            q ^ 2) := by ring
  · -- (3, 3): M = 3, S = 41 < 72
    have hr1 : P.p ≤ 2 ^ 2 * r₁ ^ 6 := hp_r1_t1 (Or.inl rfl)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 6 := hp_r2_t1 (Or.inl rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
      (extra := q ^ 2) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 41) (by decide) ?_
    have h1 := Nat.pow_le_pow_left hr1 10
    have h2 := Nat.pow_le_pow_left hr2 10
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_q2 hq2h₁_le) h1) h2
    calc P.p ^ (8 * 3) * q ^ 2
        ≤ P.p ^ (8 * 3) * q ^ 2 * D.h₁ := Nat.le_mul_of_pos_right _ (by positivity)
      _ = P.p * (q ^ 2 * D.h₁) * P.p ^ 10 * P.p ^ 10 * P.p ^ 3 := by ring
      _ ≤ (2 * q ^ 2) * D.M₁ ^ 2 * (2 ^ 2 * r₁ ^ 6) ^ 10 * (2 ^ 2 * r₂ ^ 6) ^ 10 * P.p ^ 3 :=
          Nat.mul_le_mul_right (P.p ^ 3) hcomb
      _ = 2 ^ 41 * (P.p ^ 3 * D.M₁ ^ 2 * r₁ ^ 60 * r₂ ^ 60 * q ^ 2) * 1 := by ring
      _ ≤ 2 ^ 41 * (P.p ^ 3 * D.M₁ ^ 2 * r₁ ^ 60 * r₂ ^ 60 * q ^ 2) *
            (KW ^ 48 * D.M₁ ^ 4 * W ^ 6) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 41 * ((P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2) ^ 3 * (r₁ * r₂ * KW) ^ (16 * 3) *
            q ^ 2) := by ring
  · -- (3, 4): M = 1, S = 14 < 24
    have hr1 : P.p ≤ 2 ^ 2 * r₁ ^ 6 := hp_r1_t1 (Or.inl rfl)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 5 := hp_r2_t1 (Or.inr rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
      (extra := 1) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 14) (by decide) ?_
    rw [mul_one, pow_one, mul_one, mul_one, mul_one]
    have h1 := Nat.pow_le_pow_left hr1 3
    have h2 := Nat.pow_le_pow_left hr2 4
    have hcomb := Nat.mul_le_mul h1 h2
    calc P.p ^ 8 = P.p ^ 3 * P.p ^ 4 * P.p := by ring
      _ ≤ (2 ^ 2 * r₁ ^ 6) ^ 3 * (2 ^ 2 * r₂ ^ 5) ^ 4 * P.p := Nat.mul_le_mul_right P.p hcomb
      _ = 2 ^ 14 * (P.p * r₁ ^ 18 * r₂ ^ 20) * 1 := by ring
      _ ≤ 2 ^ 14 * (P.p * r₁ ^ 18 * r₂ ^ 20) * (KW ^ 16 * D.M₁ ^ 2 * W ^ 2 * r₁ ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 14 * (P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 * (r₁ * r₂ * KW) ^ 16) := by ring
  · -- (4, 4): M = 1, S = 16 < 24
    have hr1 : P.p ≤ 2 ^ 2 * r₁ ^ 5 := hp_r1_t1 (Or.inr rfl)
    have hr2 : P.p ≤ 2 ^ 2 * r₂ ^ 5 := hp_r2_t1 (Or.inr rfl)
    refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
      (extra := 1) (by positivity) hn1 hrad_eq D.hK_eq hN_eq hK_eq_split
      (S := 16) (by decide) ?_
    rw [mul_one, pow_one, mul_one, mul_one, mul_one]
    have h1 := Nat.pow_le_pow_left hr1 4
    have h2 := Nat.pow_le_pow_left hr2 4
    calc P.p ^ 8 = P.p ^ 4 * P.p ^ 4 := by ring
      _ ≤ (2 ^ 2 * r₁ ^ 5) ^ 4 * (2 ^ 2 * r₂ ^ 5) ^ 4 := Nat.mul_le_mul h1 h2
      _ = 2 ^ 16 * (r₁ ^ 20 * r₂ ^ 20) * 1 := by ring
      _ ≤ 2 ^ 16 * (r₁ ^ 20 * r₂ ^ 20) * (P.p * D.M₁ ^ 2 * W ^ 2 * KW ^ 16) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
      _ = 2 ^ 16 * (P.p * D.M₁ ^ 2 * r₁ ^ 4 * r₂ ^ 4 * W ^ 2 * (r₁ * r₂ * KW) ^ 16) := by ring

/-- Exhaustive `H2` (`e_q = 1`) branch closure (`H2-1`, `H2-2a`, `H2-2b`) to
`(radical n) ^ 16 < 2 ^ 24 * n ^ 9`. -/
private theorem not3_branch_H2_nine_sixteenths
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (D : M1M2Decomp P)
    {q : ℕ} (hqS₁ : q ∈ D.S₁) (hp_dvd : P.p ∣ σ 1 (q ^ 2)) :
    (radical n) ^ 16 < 2 ^ 24 * n ^ 9 := by
  have hn_pos : 0 < n := hperf.2
  obtain ⟨hn1, hp1, _, _⟩ := alpha_one_basic_eqs_n3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  obtain ⟨hq_prime, hq5, _⟩ := D.hS₁_mod3 q hqS₁
  have hM₁p : 0 < D.M₁ := D.hM₁_pos
  have hh₁p : 0 < D.h₁ := D.hh₁_pos
  have hh₂p : 0 < D.h₂ := D.hh₂_pos
  have hqp : 0 < q := hq_prime.pos
  have hpp : 0 < P.p := P.hp_prime.pos
  have hq_e1 : P.m.factorization q = 1 := by
    rw [D.hS₁_def] at hqS₁; exact (Finset.mem_filter.mp hqS₁).2
  have hp_dvd_f : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    simpa only [hq_e1, mul_one] using hp_dvd
  obtain ⟨_, hq2h₁_le, hM₁h₂_le, hq2_dvd_σM₂⟩ := h2_decoupling_bounds hodd hα1 D hqS₁ hp_dvd_f
  have hq_le_M₁ : q ≤ D.M₁ := by
    have hd : q ∣ D.M₁ := D.hM₁_def ▸ Finset.dvd_prod_of_mem _ hqS₁
    exact Nat.le_of_dvd D.hM₁_pos hd
  have hphi3_dvd : P.p ∣ q ^ 2 + q + 1 := by rwa [sigma_one_prime_sq_n3 hq_prime] at hp_dvd
  have hp_q2 : P.p ≤ 2 * q ^ 2 :=
    le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hphi3_dvd) (phi3_lt_two_mul_sq_n3 (by omega)))
  have hp_2h : P.p ≤ 2 * (D.h₁ * D.h₂) := by
    have : P.p + 1 = 2 * (D.h₁ * D.h₂) := by rw [← D.hh_def, D.hh_eq] at hp1; exact hp1
    omega
  obtain ⟨k, hk_raw⟩ := hphi3_dvd
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk_raw
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp'; · simp at hk_eq
    · exact hp'
  -- Partition `q^2 ∣ σ(M₂^2) = ∏_{r ∈ S₂} σ(r^(2 f_r))` across `S_M2`
  have hS₂_info : ∀ r ∈ D.S₂, r.Prime ∧ 5 ≤ r ∧ 2 ≤ P.m.factorization r := fun r hr ↦ by
    rw [D.hS₂_def] at hr
    have hrm := (Finset.mem_filter.mp hr).1
    exact ⟨Nat.prime_of_mem_primeFactors hrm, ge_five_of_mem_m_not3 hodd hnot3 P hrm,
      (Finset.mem_filter.mp hr).2⟩
  have hσM₂_pos : 0 < σ 1 (D.M₂ ^ 2) := by
    rw [D.hσM₂_prod]
    exact Finset.prod_pos fun r hr ↦ sigma_prime_pow_pos_n3 (hS₂_info r hr).1
  set S_M2 : Finset ℕ := D.S₂.filter (fun r ↦ 1 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q)
  have hsum_ge2 : 2 ≤ ∑ r ∈ S_M2, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
    have h2le : 2 ≤ (σ 1 (D.M₂ ^ 2)).factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hσM₂_pos.ne').mp hq2_dvd_σM₂
    have hprod_fact : (σ 1 (D.M₂ ^ 2)).factorization q =
        ∑ r ∈ D.S₂, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      rw [D.hσM₂_prod]
      exact Nat.factorization_prod_apply fun r hr ↦ (sigma_prime_pow_pos_n3 (hS₂_info r hr).1).ne'
    have hsub_eq : ∑ r ∈ S_M2, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q =
        ∑ r ∈ D.S₂, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      refine Finset.sum_subset (Finset.filter_subset _ D.S₂) fun r hr hnot ↦ ?_
      have hlt : ¬ (1 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q) := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨hr, h⟩)
      omega
    omega
  by_cases hH21 : ∃ r ∈ S_M2, 3 ≤ P.m.factorization r
  · -- Branch H2-1: ∃ r ∈ S_M2 with f_r ≥ 3
    obtain ⟨r, hrM, hf3⟩ := hH21
    have hrS₂ : r ∈ D.S₂ := (Finset.mem_filter.mp hrM).1
    obtain ⟨hrp, hr5, _⟩ := hS₂_info r hrS₂
    have hrpos : 0 < r := hrp.pos
    set f : ℕ := P.m.factorization r
    have hq_dvd_σr : q ∣ σ 1 (r ^ (2 * f)) :=
      (hq_prime.dvd_iff_one_le_factorization (sigma_prime_pow_pos_n3 hrp).ne').mpr
        (Finset.mem_filter.mp hrM).2
    have hq_lt_2r2f : q ≤ 2 * r ^ (2 * f) :=
      le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hrp) hq_dvd_σr)
        (sigma_prime_pow_lt_two_mul_n3 hrp (by omega) _))
    -- Split M₂ = r^f * W, K = r^(f-1) * KW, h₂ = h₂B * h₂W
    have hsplit := split_M2_subset D {r} (Finset.singleton_subset_iff.mpr hrS₂)
    dsimp only at hsplit
    simp only [Finset.prod_singleton] at hsplit
    rcases hsplit with ⟨_, hW_pos, _, hKW_pos, hh₂B_pos, hh₂W_pos, hM₂_eq, hK_eq_split, _,
      hW_le_KW2, hh₂_eq, hh₂B_dvd, _, hh₂W_le⟩
    set W : ℕ := ∏ x ∈ D.S₂ \ {r}, x ^ P.m.factorization x
    set KW : ℕ := ∏ x ∈ D.S₂ \ {r}, x ^ (P.m.factorization x - 1)
    set h₂B : ℕ := Nat.gcd D.h₂ ((r ^ f) ^ 2)
    set h₂W : ℕ := Nat.gcd D.h₂ (W ^ 2)
    change D.M₂ = r ^ f * W at hM₂_eq
    change D.K = r ^ (f - 1) * KW at hK_eq_split
    have hN_eq : n = P.p * D.M₁ ^ 2 * r ^ (2 * f) * W ^ 2 := by
      calc n = P.p * P.m ^ 2 := hn1
        _ = P.p * (D.M₁ * (r ^ f * W)) ^ 2 := by rw [D.hm_eq, hM₂_eq]
        _ = P.p * D.M₁ ^ 2 * (r ^ f) ^ 2 * W ^ 2 := by ring
        _ = P.p * D.M₁ ^ 2 * r ^ (2 * f) * W ^ 2 := by rw [← pow_mul, mul_comm f 2]
    by_cases hf4 : 4 ≤ f
    · -- Branch H2-1 (f ≥ 4): ONE uniform M = 1, S = 9 < 24 proof!
      have hM₁h₂_r : D.M₁ ^ 2 * D.h₂ ≤ q ^ 2 * (r ^ (2 * f) * W ^ 2) := by
        calc D.M₁ ^ 2 * D.h₂ ≤ q ^ 2 * D.M₂ ^ 2 := hM₁h₂_le
          _ = q ^ 2 * (r ^ f * W) ^ 2 := by rw [hM₂_eq]
          _ = q ^ 2 * ((r ^ f) ^ 2 * W ^ 2) := by ring
          _ = q ^ 2 * (r ^ (2 * f) * W ^ 2) := by rw [← pow_mul, mul_comm f 2]
      refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
        (extra := q ^ 14 * D.h₁ ^ 5 * D.M₁ ^ 10 * D.h₂ ^ 5 * W ^ 8) (by positivity)
        hn1 hrad_eq D.hK_eq hN_eq hK_eq_split (S := 9) (by decide) ?_
      rw [mul_one, pow_one, mul_one]
      have h1 := Nat.pow_le_pow_left hp_q2 2
      have h2 := Nat.pow_le_pow_left hq_lt_2r2f 2
      have h3 := Nat.pow_le_pow_left hq2h₁_le 6
      have h4 := Nat.pow_le_pow_left hM₁h₂_r 5
      have h5 := Nat.pow_le_pow_left hW_le_KW2 8
      have h6 := Nat.pow_le_pow_left hp_2h 5
      have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
      have hrpow : r ^ (14 * f) ≤ r ^ (2 * f) * (r ^ (f - 1)) ^ 16 := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right hrp.pos (by omega)
      calc P.p ^ 8 * (q ^ 14 * D.h₁ ^ 5 * D.M₁ ^ 10 * D.h₂ ^ 5 * W ^ 8)
          ≤ P.p ^ 8 * (q ^ 14 * D.h₁ ^ 5 * D.M₁ ^ 10 * D.h₂ ^ 5 * W ^ 8) * D.h₁ :=
            Nat.le_mul_of_pos_right _ (by positivity)
        _ = P.p ^ 2 * q ^ 2 * (q ^ 2 * D.h₁) ^ 6 * (D.M₁ ^ 2 * D.h₂) ^ 5 * W ^ 8 * P.p ^ 5 * P.p := by ring
        _ ≤ (2 * q ^ 2) ^ 2 * (2 * r ^ (2 * f)) ^ 2 * (D.M₁ ^ 2) ^ 6 *
              (q ^ 2 * (r ^ (2 * f) * W ^ 2)) ^ 5 * (KW ^ 2) ^ 8 *
              (2 * (D.h₁ * D.h₂)) ^ 5 * P.p := Nat.mul_le_mul_right P.p hcomb
        _ = 2 ^ 9 * (P.p * D.M₁ ^ 12 * W ^ 10 * KW ^ 16 * D.h₁ ^ 5 * D.h₂ ^ 5 * q ^ 14) *
              ((r ^ (2 * f)) ^ 2 * (r ^ (2 * f)) ^ 5) := by ring
        _ = 2 ^ 9 * (P.p * D.M₁ ^ 12 * W ^ 10 * KW ^ 16 * D.h₁ ^ 5 * D.h₂ ^ 5 * q ^ 14) *
              r ^ (14 * f) := by
            congr 1; rw [← pow_add, ← pow_mul]; congr 1; ring
        _ ≤ 2 ^ 9 * (P.p * D.M₁ ^ 12 * W ^ 10 * KW ^ 16 * D.h₁ ^ 5 * D.h₂ ^ 5 * q ^ 14) *
              (r ^ (2 * f) * (r ^ (f - 1)) ^ 16) := Nat.mul_le_mul_left _ hrpow
        _ = 2 ^ 9 * (P.p * D.M₁ ^ 2 * r ^ (2 * f) * W ^ 2 * (r ^ (f - 1) * KW) ^ 16 *
              (q ^ 14 * D.h₁ ^ 5 * D.M₁ ^ 10 * D.h₂ ^ 5 * W ^ 8)) := by ring
    · -- Branch H2-1 (f = 3)
      have hf_eq3 : f = 3 := by omega
      have hN3 : n = P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2 := by
        calc n = P.p * D.M₁ ^ 2 * r ^ (2 * f) * W ^ 2 := hN_eq
          _ = P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2 := by rw [hf_eq3]
      have hK3 : D.K = r ^ 2 * KW := by rw [hK_eq_split, hf_eq3]
      by_cases hq2_r6 : q ^ 2 ∣ σ 1 (r ^ 6)
      · -- f = 3, q^2 ∣ σ(r^6): M = 1, S = 13 < 24
        have hq2_le : q ^ 2 ≤ 2 * r ^ 6 :=
          le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hrp) hq2_r6)
            (sigma_prime_pow_lt_two_mul_n3 hrp (by omega) 6))
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
          (extra := q ^ 14) (by positivity) hn1 hrad_eq D.hK_eq hN3 hK3 (S := 13) (by decide) ?_
        rw [mul_one, pow_one, mul_one]
        have h1 := Nat.pow_le_pow_left hp_q2 7
        have h2 := Nat.pow_le_pow_left hq2_le 6
        have h3 := Nat.pow_le_pow_left hq_le_M₁ 2
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        calc P.p ^ 8 * q ^ 14 = P.p ^ 7 * (q ^ 2) ^ 6 * q ^ 2 * P.p := by ring
          _ ≤ (2 * q ^ 2) ^ 7 * (2 * r ^ 6) ^ 6 * D.M₁ ^ 2 * P.p := Nat.mul_le_mul_right P.p hcomb
          _ = 2 ^ 13 * (P.p * D.M₁ ^ 2 * r ^ 36 * q ^ 14) * 1 := by ring
          _ ≤ 2 ^ 13 * (P.p * D.M₁ ^ 2 * r ^ 36 * q ^ 14) * (KW ^ 16 * W ^ 2 * r ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
          _ = 2 ^ 13 * (P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2 * (r ^ 2 * KW) ^ 16 * q ^ 14) := by ring
      · -- f = 3, q ∥ σ(r^6): ∃ r' ∈ D.S₂ \ {r} with q ∣ σ(r'^(2 f')), so q ≤ 2 * W^2!
        have hq_r6 : q ≤ 2 * r ^ 6 := by simpa only [hf_eq3] using hq_lt_2r2f
        have hq_W2 : q ≤ 2 * W ^ 2 := by
          have hr_val1 : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q = 1 := by
            have h1 := (Finset.mem_filter.mp hrM).2
            have hlt2 : ¬ (2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q) := by
              intro h2
              have hd := (hq_prime.pow_dvd_iff_le_factorization (sigma_prime_pow_pos_n3 hrp).ne').mpr h2
              exact hq2_r6 (by simpa only [show P.m.factorization r = 3 from hf_eq3] using hd)
            omega
          have hsum_er : 1 ≤ ∑ x ∈ S_M2.erase r,
              (σ 1 (x ^ (2 * P.m.factorization x))).factorization q := by
            have := Finset.add_sum_erase S_M2
              (fun x ↦ (σ 1 (x ^ (2 * P.m.factorization x))).factorization q) hrM
            omega
          have hne_er : (S_M2.erase r).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_er; omega
          obtain ⟨r', hr'er⟩ := hne_er
          have hr'ne : r' ≠ r := (Finset.mem_erase.mp hr'er).1
          have hr'M : r' ∈ S_M2 := (Finset.mem_erase.mp hr'er).2
          have hr'S₂ : r' ∈ D.S₂ := (Finset.mem_filter.mp hr'M).1
          obtain ⟨hr'p, hr'5, _⟩ := hS₂_info r' hr'S₂
          have hq_dvd_r' : q ∣ σ 1 (r' ^ (2 * P.m.factorization r')) :=
            (hq_prime.dvd_iff_one_le_factorization (sigma_prime_pow_pos_n3 hr'p).ne').mpr
              (Finset.mem_filter.mp hr'M).2
          have hq_lt_r' : q ≤ 2 * r' ^ (2 * P.m.factorization r') :=
            le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hr'p) hq_dvd_r')
              (sigma_prime_pow_lt_two_mul_n3 hr'p (by omega) _))
          have hr'_dvd_W : r' ^ P.m.factorization r' ∣ W :=
            Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hr'S₂, by simp [hr'ne]⟩)
          have hr'_le_W2 : r' ^ (2 * P.m.factorization r') ≤ W ^ 2 := by
            rw [mul_comm, pow_mul]
            exact Nat.pow_le_pow_left (Nat.le_of_dvd hW_pos hr'_dvd_W) 2
          exact le_trans hq_lt_r' (Nat.mul_le_mul_left 2 hr'_le_W2)
        have hh₂B_dvd6 : h₂B ∣ r ^ 6 := by
          have : (r ^ f) ^ 2 = r ^ 6 := by rw [hf_eq3]; ring
          rwa [← this]
        obtain ⟨a, ha_le6, ha_eq⟩ := (Nat.dvd_prime_pow hrp).mp hh₂B_dvd6
        have hp_ha : P.p ≤ 2 * (D.h₁ * r ^ a * h₂W) := by
          have : P.p + 1 = 2 * (D.h₁ * r ^ a * h₂W) := by
            rw [← D.hh_def, D.hh_eq, hh₂_eq, ha_eq] at hp1; linarith
          omega
        have hra_p1 : r ^ a ∣ P.p + 1 := by
          have hd1 : r ^ a ∣ D.h₂ := by rw [← ha_eq]; exact ⟨h₂W, hh₂_eq⟩
          have hd2 : D.h₂ ∣ D.h := ⟨D.h₁, by rw [mul_comm, D.hh_eq]⟩
          have hd3 : D.h ∣ P.p + 1 := ⟨2, by rw [mul_comm, D.hh_def]; exact hp1⟩
          exact dvd_trans (dvd_trans hd1 hd2) hd3
        obtain ⟨A, hA_raw⟩ := hq_dvd_σr
        have hA_eq : A * q = σ 1 (r ^ 6) := by rw [hf_eq3] at hA_raw; rw [mul_comm]; exact hA_raw.symm
        have hA1 : 1 ≤ A := by
          rcases Nat.eq_zero_or_pos A with rfl | hp'
          · rw [zero_mul] at hA_eq; have := sigma_prime_pow_pos_n3 hrp (e := 6); omega
          · exact hp'
        by_cases ha0 : a = 0
        · -- f = 3, a = 0: M = 3, S = 51 < 72
          rw [ha0, pow_zero, mul_one] at hp_ha
          refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
            (extra := W ^ 22 * D.h₁ ^ 3 * h₂W ^ 3 * q ^ 36) (by positivity)
            hn1 hrad_eq D.hK_eq hN3 hK3 (S := 51) (by decide) ?_
          have h1 := Nat.pow_le_pow_left hp_q2 18
          have h2 := Nat.pow_le_pow_left hq_r6 19
          have h3 := Nat.pow_le_pow_left hq_W2 11
          have h4 := Nat.pow_le_pow_left hq2h₁_le 3
          have h5 := Nat.pow_le_pow_left hh₂W_le 3
          have h6 := Nat.pow_le_pow_left hW_le_KW2 22
          have h7 := Nat.pow_le_pow_left hp_ha 3
          have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
          calc P.p ^ (8 * 3) * (W ^ 22 * D.h₁ ^ 3 * h₂W ^ 3 * q ^ 36)
              = P.p ^ 18 * q ^ 19 * q ^ 11 * (q ^ 2 * D.h₁) ^ 3 * h₂W ^ 3 * W ^ 22 * P.p ^ 3 * P.p ^ 3 := by ring
            _ ≤ (2 * q ^ 2) ^ 18 * (2 * r ^ 6) ^ 19 * (2 * W ^ 2) ^ 11 * (D.M₁ ^ 2) ^ 3 *
                  (W ^ 2) ^ 3 * (KW ^ 2) ^ 22 * (2 * (D.h₁ * h₂W)) ^ 3 * P.p ^ 3 :=
                Nat.mul_le_mul_right (P.p ^ 3) hcomb
            _ = 2 ^ 51 * (P.p ^ 3 * D.M₁ ^ 6 * r ^ 114 * W ^ 28 * KW ^ 44 *
                  (D.h₁ ^ 3 * h₂W ^ 3 * q ^ 36)) * 1 := by ring
            _ ≤ 2 ^ 51 * (P.p ^ 3 * D.M₁ ^ 6 * r ^ 114 * W ^ 28 * KW ^ 44 *
                  (D.h₁ ^ 3 * h₂W ^ 3 * q ^ 36)) * KW ^ 4 :=
                Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
            _ = 2 ^ 51 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 3 * (r ^ 2 * KW) ^ (16 * 3) *
                  (W ^ 22 * D.h₁ ^ 3 * h₂W ^ 3 * q ^ 36)) := by ring
        · by_cases ha6 : a = 6
          · -- f = 3, a = 6: M = 4, S = 57 < 96 (using Part 3 of general resultant: p < 4 * r^8)
            have hp_r8 : P.p ≤ 2 ^ 2 * r ^ 8 := by
              have h := (not3_H22b_general_resultant (f := 3) hq_prime hq5 hrp hr5 hk1 hA1
                (by decide) (by omega) (by omega) hk_eq hA_eq hra_p1).2.2 (by omega)
              rw [ha6] at h
              exact le_of_lt h
            refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 4) hn_pos
              (extra := W ^ 12 * q ^ 18) (by positivity)
              hn1 hrad_eq D.hK_eq hN3 hK3 (S := 57) (by decide) ?_
            have h1 := Nat.pow_le_pow_left hp_q2 9
            have h2 := Nat.pow_le_pow_left hq_W2 10
            have h3 := Nat.pow_le_pow_left hq2h₁_le 4
            have h4 := Nat.pow_le_pow_left hW_le_KW2 12
            have h5 := Nat.pow_le_pow_left hp_r8 19
            have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
            calc P.p ^ (8 * 4) * (W ^ 12 * q ^ 18)
                ≤ P.p ^ (8 * 4) * (W ^ 12 * q ^ 18) * D.h₁ ^ 4 :=
                  Nat.le_mul_of_pos_right _ (by positivity)
              _ = P.p ^ 9 * q ^ 10 * (q ^ 2 * D.h₁) ^ 4 * W ^ 12 * P.p ^ 19 * P.p ^ 4 := by ring
              _ ≤ (2 * q ^ 2) ^ 9 * (2 * W ^ 2) ^ 10 * (D.M₁ ^ 2) ^ 4 * (KW ^ 2) ^ 12 *
                    (2 ^ 2 * r ^ 8) ^ 19 * P.p ^ 4 := Nat.mul_le_mul_right (P.p ^ 4) hcomb
              _ = 2 ^ 57 * (P.p ^ 4 * D.M₁ ^ 8 * r ^ 152 * W ^ 20 * KW ^ 24 * q ^ 18) * 1 := by ring
              _ ≤ 2 ^ 57 * (P.p ^ 4 * D.M₁ ^ 8 * r ^ 152 * W ^ 20 * KW ^ 24 * q ^ 18) * KW ^ 40 :=
                  Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
              _ = 2 ^ 57 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 4 * (r ^ 2 * KW) ^ (16 * 4) *
                    (W ^ 12 * q ^ 18)) := by ring
          · -- f = 3, 1 ≤ a ≤ 5: M = 11, S = 187 < 264 (using p < 8 * r^11)
            have hp_r11 : P.p ≤ 2 ^ 3 * r ^ 11 :=
              le_of_lt (not3_H22b_general_resultant (f := 3) hq_prime hq5 hrp hr5 hk1 hA1
                (by decide) (by omega) (by omega) hk_eq hA_eq hra_p1).2.1
            have ha_range : 1 ≤ a ∧ a ≤ 5 := ⟨by omega, by omega⟩
            have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl
            · -- a = 1
              simp only [pow_one] at hp_ha
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 11) hn_pos
                (extra := W ^ 72 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 58) (by positivity)
                hn1 hrad_eq D.hK_eq hN3 hK3 (S := 187) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q2 29
              have h2 := Nat.pow_le_pow_left hq_W2 36
              have h3 := Nat.pow_le_pow_left hq2h₁_le 11
              have h4 := Nat.pow_le_pow_left hh₂W_le 11
              have h5 := Nat.pow_le_pow_left hW_le_KW2 72
              have h6 := Nat.pow_le_pow_left hp_r11 37
              have h7 := Nat.pow_le_pow_left hp_ha 11
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
              calc P.p ^ (8 * 11) * (W ^ 72 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 58)
                  = P.p ^ 29 * q ^ 36 * (q ^ 2 * D.h₁) ^ 11 * h₂W ^ 11 * W ^ 72 *
                      P.p ^ 37 * P.p ^ 11 * P.p ^ 11 := by ring
                _ ≤ (2 * q ^ 2) ^ 29 * (2 * W ^ 2) ^ 36 * (D.M₁ ^ 2) ^ 11 * (W ^ 2) ^ 11 *
                      (KW ^ 2) ^ 72 * (2 ^ 3 * r ^ 11) ^ 37 * (2 * (D.h₁ * r * h₂W)) ^ 11 * P.p ^ 11 :=
                    Nat.mul_le_mul_right (P.p ^ 11) hcomb
                _ = 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 94 * KW ^ 144 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 58)) * 1 := by
                    have h2pow : 2 ^ 29 * 2 ^ 36 * (2 ^ 3) ^ 37 * 2 ^ 11 = 2 ^ 187 := by
                      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                    rw [mul_pow 2, mul_pow 2, mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
                    generalize (2 ^ 29 : ℕ) = c1; generalize (2 ^ 36 : ℕ) = c2
                    generalize ((2 ^ 3) ^ 37 : ℕ) = c3; generalize (2 ^ 11 : ℕ) = c4; ring
                _ ≤ 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 94 * KW ^ 144 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 58)) * KW ^ 32 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 187 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 11 * (r ^ 2 * KW) ^ (16 * 11) *
                      (W ^ 72 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 58)) := by generalize (2 ^ 187 : ℕ) = c0; ring
            · -- a = 2
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 11) hn_pos
                (extra := W ^ 76 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 60) (by positivity)
                hn1 hrad_eq D.hK_eq hN3 hK3 (S := 187) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q2 30
              have h2 := Nat.pow_le_pow_left hq_W2 38
              have h3 := Nat.pow_le_pow_left hq2h₁_le 11
              have h4 := Nat.pow_le_pow_left hh₂W_le 11
              have h5 := Nat.pow_le_pow_left hW_le_KW2 76
              have h6 := Nat.pow_le_pow_left hp_r11 36
              have h7 := Nat.pow_le_pow_left hp_ha 11
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
              calc P.p ^ (8 * 11) * (W ^ 76 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 60)
                  = P.p ^ 30 * q ^ 38 * (q ^ 2 * D.h₁) ^ 11 * h₂W ^ 11 * W ^ 76 *
                      P.p ^ 36 * P.p ^ 11 * P.p ^ 11 := by ring
                _ ≤ (2 * q ^ 2) ^ 30 * (2 * W ^ 2) ^ 38 * (D.M₁ ^ 2) ^ 11 * (W ^ 2) ^ 11 *
                      (KW ^ 2) ^ 76 * (2 ^ 3 * r ^ 11) ^ 36 * (2 * (D.h₁ * r ^ 2 * h₂W)) ^ 11 * P.p ^ 11 :=
                    Nat.mul_le_mul_right (P.p ^ 11) hcomb
                _ = 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 98 * KW ^ 152 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 60)) * 1 := by
                    have h2pow : 2 ^ 30 * 2 ^ 38 * (2 ^ 3) ^ 36 * 2 ^ 11 = 2 ^ 187 := by
                      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                    rw [mul_pow 2, mul_pow 2, mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
                    generalize (2 ^ 30 : ℕ) = c1; generalize (2 ^ 38 : ℕ) = c2
                    generalize ((2 ^ 3) ^ 36 : ℕ) = c3; generalize (2 ^ 11 : ℕ) = c4; ring
                _ ≤ 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 98 * KW ^ 152 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 60)) * KW ^ 24 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 187 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 11 * (r ^ 2 * KW) ^ (16 * 11) *
                      (W ^ 76 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 60)) := by generalize (2 ^ 187 : ℕ) = c0; ring
            · -- a = 3
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 11) hn_pos
                (extra := W ^ 80 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 62) (by positivity)
                hn1 hrad_eq D.hK_eq hN3 hK3 (S := 187) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q2 31
              have h2 := Nat.pow_le_pow_left hq_W2 40
              have h3 := Nat.pow_le_pow_left hq2h₁_le 11
              have h4 := Nat.pow_le_pow_left hh₂W_le 11
              have h5 := Nat.pow_le_pow_left hW_le_KW2 80
              have h6 := Nat.pow_le_pow_left hp_r11 35
              have h7 := Nat.pow_le_pow_left hp_ha 11
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
              calc P.p ^ (8 * 11) * (W ^ 80 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 62)
                  = P.p ^ 31 * q ^ 40 * (q ^ 2 * D.h₁) ^ 11 * h₂W ^ 11 * W ^ 80 *
                      P.p ^ 35 * P.p ^ 11 * P.p ^ 11 := by ring
                _ ≤ (2 * q ^ 2) ^ 31 * (2 * W ^ 2) ^ 40 * (D.M₁ ^ 2) ^ 11 * (W ^ 2) ^ 11 *
                      (KW ^ 2) ^ 80 * (2 ^ 3 * r ^ 11) ^ 35 * (2 * (D.h₁ * r ^ 3 * h₂W)) ^ 11 * P.p ^ 11 :=
                    Nat.mul_le_mul_right (P.p ^ 11) hcomb
                _ = 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 102 * KW ^ 160 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 62)) * 1 := by
                    have h2pow : 2 ^ 31 * 2 ^ 40 * (2 ^ 3) ^ 35 * 2 ^ 11 = 2 ^ 187 := by
                      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                    rw [mul_pow 2, mul_pow 2, mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
                    generalize (2 ^ 31 : ℕ) = c1; generalize (2 ^ 40 : ℕ) = c2
                    generalize ((2 ^ 3) ^ 35 : ℕ) = c3; generalize (2 ^ 11 : ℕ) = c4; ring
                _ ≤ 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 102 * KW ^ 160 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 62)) * KW ^ 16 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 187 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 11 * (r ^ 2 * KW) ^ (16 * 11) *
                      (W ^ 80 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 62)) := by generalize (2 ^ 187 : ℕ) = c0; ring
            · -- a = 4
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 11) hn_pos
                (extra := W ^ 84 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 64) (by positivity)
                hn1 hrad_eq D.hK_eq hN3 hK3 (S := 187) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q2 32
              have h2 := Nat.pow_le_pow_left hq_W2 42
              have h3 := Nat.pow_le_pow_left hq2h₁_le 11
              have h4 := Nat.pow_le_pow_left hh₂W_le 11
              have h5 := Nat.pow_le_pow_left hW_le_KW2 84
              have h6 := Nat.pow_le_pow_left hp_r11 34
              have h7 := Nat.pow_le_pow_left hp_ha 11
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
              calc P.p ^ (8 * 11) * (W ^ 84 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 64)
                  = P.p ^ 32 * q ^ 42 * (q ^ 2 * D.h₁) ^ 11 * h₂W ^ 11 * W ^ 84 *
                      P.p ^ 34 * P.p ^ 11 * P.p ^ 11 := by ring
                _ ≤ (2 * q ^ 2) ^ 32 * (2 * W ^ 2) ^ 42 * (D.M₁ ^ 2) ^ 11 * (W ^ 2) ^ 11 *
                      (KW ^ 2) ^ 84 * (2 ^ 3 * r ^ 11) ^ 34 * (2 * (D.h₁ * r ^ 4 * h₂W)) ^ 11 * P.p ^ 11 :=
                    Nat.mul_le_mul_right (P.p ^ 11) hcomb
                _ = 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 106 * KW ^ 168 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 64)) * 1 := by
                    have h2pow : 2 ^ 32 * 2 ^ 42 * (2 ^ 3) ^ 34 * 2 ^ 11 = 2 ^ 187 := by
                      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                    rw [mul_pow 2, mul_pow 2, mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
                    generalize (2 ^ 32 : ℕ) = c1; generalize (2 ^ 42 : ℕ) = c2
                    generalize ((2 ^ 3) ^ 34 : ℕ) = c3; generalize (2 ^ 11 : ℕ) = c4; ring
                _ ≤ 2 ^ 187 * (P.p ^ 11 * D.M₁ ^ 22 * r ^ 418 * W ^ 106 * KW ^ 168 *
                      (D.h₁ ^ 11 * h₂W ^ 11 * q ^ 64)) * KW ^ 8 :=
                    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
                _ = 2 ^ 187 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 11 * (r ^ 2 * KW) ^ (16 * 11) *
                      (W ^ 84 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 64)) := by generalize (2 ^ 187 : ℕ) = c0; ring
            · -- a = 5
              refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 11) hn_pos
                (extra := W ^ 88 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 66) (by positivity)
                hn1 hrad_eq D.hK_eq hN3 hK3 (S := 187) (by decide) ?_
              have h1 := Nat.pow_le_pow_left hp_q2 33
              have h2 := Nat.pow_le_pow_left hq_W2 44
              have h3 := Nat.pow_le_pow_left hq2h₁_le 11
              have h4 := Nat.pow_le_pow_left hh₂W_le 11
              have h5 := Nat.pow_le_pow_left hW_le_KW2 88
              have h6 := Nat.pow_le_pow_left hp_r11 33
              have h7 := Nat.pow_le_pow_left hp_ha 11
              have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
              calc P.p ^ (8 * 11) * (W ^ 88 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 66)
                  = P.p ^ 33 * q ^ 44 * (q ^ 2 * D.h₁) ^ 11 * h₂W ^ 11 * W ^ 88 *
                      P.p ^ 33 * P.p ^ 11 * P.p ^ 11 := by ring
                _ ≤ (2 * q ^ 2) ^ 33 * (2 * W ^ 2) ^ 44 * (D.M₁ ^ 2) ^ 11 * (W ^ 2) ^ 11 *
                      (KW ^ 2) ^ 88 * (2 ^ 3 * r ^ 11) ^ 33 * (2 * (D.h₁ * r ^ 5 * h₂W)) ^ 11 * P.p ^ 11 :=
                    Nat.mul_le_mul_right (P.p ^ 11) hcomb
                _ = 2 ^ 187 * ((P.p * D.M₁ ^ 2 * r ^ 6 * W ^ 2) ^ 11 * (r ^ 2 * KW) ^ (16 * 11) *
                      (W ^ 88 * D.h₁ ^ 11 * h₂W ^ 11 * q ^ 66)) := by
                    have h2pow : 2 ^ 33 * 2 ^ 44 * (2 ^ 3) ^ 33 * 2 ^ 11 = 2 ^ 187 := by
                      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                    rw [mul_pow 2, mul_pow 2, mul_pow (2 ^ 3), mul_pow 2, ← h2pow]
                    generalize (2 ^ 33 : ℕ) = c1; generalize (2 ^ 44 : ℕ) = c2
                    generalize ((2 ^ 3) ^ 33 : ℕ) = c3; generalize (2 ^ 11 : ℕ) = c4; ring
  · -- Every r ∈ S_M2 has P.m.factorization r = 2!
    have hall_f2 : ∀ r ∈ S_M2, P.m.factorization r = 2 := fun r hr ↦ by
      have hge := (hS₂_info r (Finset.mem_filter.mp hr).1).2.2
      have hlt : ¬ (3 ≤ P.m.factorization r) := fun h3 ↦ hH21 ⟨r, hr, h3⟩
      omega
    by_cases hH22a : ∃ r ∈ S_M2, 2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q
    · -- Branch H2-2a: ∃ r ∈ S_M2 with f_r = 2 and q^2 ∣ σ(r^4)
      obtain ⟨r, hrM, hq2v⟩ := hH22a
      have hrS₂ : r ∈ D.S₂ := (Finset.mem_filter.mp hrM).1
      obtain ⟨hrp, hr5, _⟩ := hS₂_info r hrS₂
      have hrpos : 0 < r := hrp.pos
      have hf2 : P.m.factorization r = 2 := hall_f2 r hrM
      have hq2_dvd_r4 : q ^ 2 ∣ σ 1 (r ^ 4) := by
        have h := (hq_prime.pow_dvd_iff_le_factorization (sigma_prime_pow_pos_n3 hrp).ne').mpr hq2v
        simpa only [hf2] using h
      have hq2_le_r4 : q ^ 2 ≤ 2 * r ^ 4 :=
        le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_n3 hrp) hq2_dvd_r4)
          (sigma_prime_pow_lt_two_mul_n3 hrp (by omega) 4))
      have hsplit := split_M2_subset D {r} (Finset.singleton_subset_iff.mpr hrS₂)
      dsimp only at hsplit
      simp only [Finset.prod_singleton, hf2, show 2 - 1 = 1 by decide, pow_one] at hsplit
      rcases hsplit with ⟨_, hW_pos, _, hKW_pos, hh₂B_pos, hh₂W_pos, hM₂_eq, hK_eq_split, _,
        _, hh₂_eq, hh₂B_dvd, _, hh₂W_le⟩
      set W : ℕ := ∏ x ∈ D.S₂ \ {r}, x ^ P.m.factorization x
      set KW : ℕ := ∏ x ∈ D.S₂ \ {r}, x ^ (P.m.factorization x - 1)
      set h₂B : ℕ := Nat.gcd D.h₂ ((r ^ 2) ^ 2)
      set h₂W : ℕ := Nat.gcd D.h₂ (W ^ 2)
      change D.M₂ = r ^ 2 * W at hM₂_eq
      change D.K = r * KW at hK_eq_split
      have hN2 : n = P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2 := by
        calc n = P.p * P.m ^ 2 := hn1
          _ = P.p * (D.M₁ * (r ^ 2 * W)) ^ 2 := by rw [D.hm_eq, hM₂_eq]
          _ = P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2 := by ring
      have hh₂B_dvd4 : h₂B ∣ r ^ 4 := by
        have : (r ^ 2) ^ 2 = r ^ 4 := by ring
        rwa [← this]
      obtain ⟨a, ha_le4, ha_eq⟩ := (Nat.dvd_prime_pow hrp).mp hh₂B_dvd4
      have hp_ha : P.p ≤ 2 * (D.h₁ * r ^ a * h₂W) := by
        have : P.p + 1 = 2 * (D.h₁ * r ^ a * h₂W) := by
          rw [← D.hh_def, D.hh_eq, hh₂_eq, ha_eq] at hp1; linarith
        omega
      have hra_p1 : r ^ a ∣ P.p + 1 := by
        have hd1 : r ^ a ∣ D.h₂ := by rw [← ha_eq]; exact ⟨h₂W, hh₂_eq⟩
        have hd2 : D.h₂ ∣ D.h := ⟨D.h₁, by rw [mul_comm, D.hh_eq]⟩
        have hd3 : D.h ∣ P.p + 1 := ⟨2, by rw [mul_comm, D.hh_def]; exact hp1⟩
        exact dvd_trans (dvd_trans hd1 hd2) hd3
      obtain ⟨A₂, hA₂_raw⟩ := hq2_dvd_r4
      have hA₂_eq : A₂ * q ^ 2 = σ 1 (r ^ 4) := by rw [mul_comm]; exact hA₂_raw.symm
      have hA₂1 : 1 ≤ A₂ := by
        rcases Nat.eq_zero_or_pos A₂ with rfl | hp'
        · rw [zero_mul] at hA₂_eq; have := sigma_prime_pow_pos_n3 hrp (e := 4); omega
        · exact hp'
      interval_cases ha : a
      · -- H2-2a (a = 0): M = 1, S = 12 < 24
        simp only [pow_zero, mul_one] at hp_ha
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 1) hn_pos
          (extra := D.h₁ * h₂W * q ^ 12) (by positivity) hn1 hrad_eq D.hK_eq hN2 hK_eq_split
          (S := 12) (by decide) ?_
        rw [mul_one, pow_one, mul_one]
        have h1 := Nat.pow_le_pow_left hp_q2 6
        have h2 := Nat.pow_le_pow_left hq2_le_r4 5
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul h1 h2) hq2h₁_le) hh₂W_le) hp_ha
        calc P.p ^ 8 * (D.h₁ * h₂W * q ^ 12)
            = P.p ^ 6 * (q ^ 2) ^ 5 * (q ^ 2 * D.h₁) * h₂W * P.p * P.p := by ring
          _ ≤ (2 * q ^ 2) ^ 6 * (2 * r ^ 4) ^ 5 * D.M₁ ^ 2 * W ^ 2 * (2 * (D.h₁ * h₂W)) * P.p :=
              Nat.mul_le_mul_right P.p hcomb
          _ = 2 ^ 12 * (P.p * D.M₁ ^ 2 * r ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 12)) * 1 := by ring
          _ ≤ 2 ^ 12 * (P.p * D.M₁ ^ 2 * r ^ 20 * W ^ 2 * (D.h₁ * h₂W * q ^ 12)) * KW ^ 16 :=
              Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
          _ = 2 ^ 12 * (P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2 * (r * KW) ^ 16 *
                (D.h₁ * h₂W * q ^ 12)) := by ring
      · -- H2-2a (a = 1): M = 5, S = 77 < 120
        simp only [pow_one] at hp_ha
        have hp2_r7 : P.p ^ 2 ≤ 2 ^ 5 * r ^ 7 :=
          le_of_lt (not3_H22a_mod_r_resultant hq_prime hq5 hrp hr5 hk1 hA₂1
            (by decide) (by decide) hk_eq hA₂_eq hra_p1).2.1
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 5) hn_pos
          (extra := D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10) (by positivity) hn1 hrad_eq D.hK_eq hN2 hK_eq_split
          (S := 77) (by decide) ?_
        have h1 := Nat.pow_le_pow_left hp_q2 5
        have h2 := Nat.pow_le_pow_left hq2h₁_le 5
        have h3 := Nat.pow_le_pow_left hh₂W_le 2
        have h4 := Nat.pow_le_pow_left hp2_r7 14
        have h5 := Nat.pow_le_pow_left hp_ha 2
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
        calc P.p ^ (8 * 5) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)
            ≤ P.p ^ (8 * 5) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10) * D.h₁ ^ 3 :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = P.p ^ 5 * (q ^ 2 * D.h₁) ^ 5 * h₂W ^ 2 * (P.p ^ 2) ^ 14 * P.p ^ 2 * P.p ^ 5 := by ring
          _ ≤ (2 * q ^ 2) ^ 5 * (D.M₁ ^ 2) ^ 5 * (W ^ 2) ^ 2 * (2 ^ 5 * r ^ 7) ^ 14 *
                (2 * (D.h₁ * r * h₂W)) ^ 2 * P.p ^ 5 := Nat.mul_le_mul_right (P.p ^ 5) hcomb
          _ = 2 ^ 77 * (P.p ^ 5 * D.M₁ ^ 10 * r ^ 100 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) * 1 := by ring
          _ ≤ 2 ^ 77 * (P.p ^ 5 * D.M₁ ^ 10 * r ^ 100 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) *
                (KW ^ 80 * W ^ 6) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
          _ = 2 ^ 77 * ((P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2) ^ 5 * (r * KW) ^ (16 * 5) *
                (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 10)) := by ring
      · -- H2-2a (a = 2): M = 3, S = 45 < 72
        have hp2_r7 : P.p ^ 2 ≤ 2 ^ 5 * r ^ 7 :=
          le_of_lt (not3_H22a_mod_r_resultant hq_prime hq5 hrp hr5 hk1 hA₂1
            (by decide) (by decide) hk_eq hA₂_eq hra_p1).2.1
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
          (extra := D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6) (by positivity) hn1 hrad_eq D.hK_eq hN2 hK_eq_split
          (S := 45) (by decide) ?_
        have h1 := Nat.pow_le_pow_left hp_q2 3
        have h2 := Nat.pow_le_pow_left hq2h₁_le 3
        have h3 := Nat.pow_le_pow_left hh₂W_le 2
        have h4 := Nat.pow_le_pow_left hp2_r7 8
        have h5 := Nat.pow_le_pow_left hp_ha 2
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
        calc P.p ^ (8 * 3) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)
            ≤ P.p ^ (8 * 3) * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6) * D.h₁ :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = P.p ^ 3 * (q ^ 2 * D.h₁) ^ 3 * h₂W ^ 2 * (P.p ^ 2) ^ 8 * P.p ^ 2 * P.p ^ 3 := by ring
          _ ≤ (2 * q ^ 2) ^ 3 * (D.M₁ ^ 2) ^ 3 * (W ^ 2) ^ 2 * (2 ^ 5 * r ^ 7) ^ 8 *
                (2 * (D.h₁ * r ^ 2 * h₂W)) ^ 2 * P.p ^ 3 := Nat.mul_le_mul_right (P.p ^ 3) hcomb
          _ = 2 ^ 45 * (P.p ^ 3 * D.M₁ ^ 6 * r ^ 60 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) * 1 := by ring
          _ ≤ 2 ^ 45 * (P.p ^ 3 * D.M₁ ^ 6 * r ^ 60 * W ^ 4 * (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) *
                (KW ^ 48 * W ^ 2) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
          _ = 2 ^ 45 * ((P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2) ^ 3 * (r * KW) ^ (16 * 3) *
                (D.h₁ ^ 2 * h₂W ^ 2 * q ^ 6)) := by ring
      · -- H2-2a (a = 3): M = 3, S = 41 < 72 (using t ≥ 1 bound p < 4 * r^3)
        have hp_r3 : P.p ≤ 2 ^ 2 * r ^ 3 :=
          le_of_lt (not3_H22a_a3_bound hq_prime hq5 hrp hr5 hk1 hA₂1 hk_eq hA₂_eq hra_p1)
        refine rad_pow16_lt_2p24_of_scaled D.hK_pos (by decide : 0 < 3) hn_pos
          (extra := q ^ 2) (by positivity) hn1 hrad_eq D.hK_eq hN2 hK_eq_split
          (S := 41) (by decide) ?_
        have h1 := Nat.pow_le_pow_left hp_r3 20
        have hcomb := Nat.mul_le_mul (Nat.mul_le_mul hp_q2 hq2h₁_le) h1
        calc P.p ^ (8 * 3) * q ^ 2
            ≤ P.p ^ (8 * 3) * q ^ 2 * D.h₁ := Nat.le_mul_of_pos_right _ (by positivity)
          _ = P.p * (q ^ 2 * D.h₁) * P.p ^ 20 * P.p ^ 3 := by ring
          _ ≤ (2 * q ^ 2) * D.M₁ ^ 2 * (2 ^ 2 * r ^ 3) ^ 20 * P.p ^ 3 :=
              Nat.mul_le_mul_right (P.p ^ 3) hcomb
          _ = 2 ^ 41 * (P.p ^ 3 * D.M₁ ^ 2 * r ^ 60 * q ^ 2) * 1 := by ring
          _ ≤ 2 ^ 41 * (P.p ^ 3 * D.M₁ ^ 2 * r ^ 60 * q ^ 2) * (KW ^ 48 * D.M₁ ^ 4 * W ^ 6) :=
              Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
          _ = 2 ^ 41 * ((P.p * D.M₁ ^ 2 * r ^ 4 * W ^ 2) ^ 3 * (r * KW) ^ (16 * 3) * q ^ 2) := by ring
      · -- H2-2a (a = 4): IMPOSSIBLE in 4 lines!
        exfalso
        have hq2_poly : q ^ 2 ≤ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
          rw [← sigma_one_prime_four_n3 hrp, ← hA₂_eq]
          exact Nat.le_mul_of_pos_left _ hA₂1
        have hq_lt : q < r ^ 2 + r := by
          by_contra hge
          have h1 : (r ^ 2 + r) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
          nlinarith only [hr5, hq2_poly, h1]
        have hp_le_phi : P.p ≤ q ^ 2 + q + 1 := by
          rw [hk_eq]; exact Nat.le_mul_of_pos_left _ hk1
        have h2r4_le : 2 * r ^ 4 ≤ P.p + 1 := by
          have hr4_le_h : r ^ 4 ≤ D.h := by
            have hd1 : r ^ 4 ∣ D.h₂ := by rw [← ha_eq]; exact ⟨h₂W, hh₂_eq⟩
            have hd2 : D.h₂ ∣ D.h := ⟨D.h₁, by rw [mul_comm, D.hh_eq]⟩
            exact Nat.le_of_dvd D.hh_pos (dvd_trans hd1 hd2)
          have hp1' : P.p + 1 = 2 * D.h := D.hh_def ▸ hp1
          omega
        nlinarith only [hr5, hq2_poly, hq_lt, hp_le_phi, h2r4_le]
    · -- Branch H2-2b: ∀ r ∈ S_M2, f_r = 2 and v_q(σ(r^4)) = 1 ⇒ ∃ r₁ ≠ r₂ ∈ S_M2!
      have hall_v1 : ∀ r ∈ S_M2, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q = 1 :=
        fun r hr ↦ by
          have h1 := (Finset.mem_filter.mp hr).2
          have hlt2 : ¬ (2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q) :=
            fun h2 ↦ hH22a ⟨r, hr, h2⟩
          omega
      have hcard_ge2 : 1 < S_M2.card := by
        have hsum_card : ∑ r ∈ S_M2, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q = S_M2.card := by
          rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl hall_v1
        omega
      obtain ⟨r₁, hr₁M, r₂, hr₂M, hne⟩ := Finset.one_lt_card.mp hcard_ge2
      have hr₁S₂ : r₁ ∈ D.S₂ := (Finset.mem_filter.mp hr₁M).1
      have hr₂S₂ : r₂ ∈ D.S₂ := (Finset.mem_filter.mp hr₂M).1
      have hf₁ : P.m.factorization r₁ = 2 := hall_f2 r₁ hr₁M
      have hf₂ : P.m.factorization r₂ = 2 := hall_f2 r₂ hr₂M
      have hq_r1 : q ∣ σ 1 (r₁ ^ 4) := by
        have h := (hq_prime.dvd_iff_one_le_factorization
          (sigma_prime_pow_pos_n3 (hS₂_info r₁ hr₁S₂).1).ne').mpr (Finset.mem_filter.mp hr₁M).2
        simpa only [hf₁] using h
      have hq_r2 : q ∣ σ 1 (r₂ ^ 4) := by
        have h := (hq_prime.dvd_iff_one_le_factorization
          (sigma_prime_pow_pos_n3 (hS₂_info r₂ hr₂S₂).1).ne').mpr (Finset.mem_filter.mp hr₂M).2
        simpa only [hf₂] using h
      rcases le_total (D.h₂.factorization r₁) (D.h₂.factorization r₂) with hle | hle
      · exact not3_branch_H22b_ordered hodd hperf hnot3 P hα1 D hqS₁ hp_dvd
          hr₁S₂ hr₂S₂ hne hf₁ hf₂ hq_r1 hq_r2 hle
      · exact not3_branch_H22b_ordered hodd hperf hnot3 P hα1 D hqS₁ hp_dvd
          hr₂S₂ hr₁S₂ hne.symm hf₂ hf₁ hq_r2 hq_r1 hle

/-! ### Section 6 — Master `9/16` Unconditional Theorem, `57/100`, Ochem–Rao `4/7`, & Anti-Spoof -/

/-- **[Headline Theorem 3 — Full 11-Branch Unconditional `9/16 = 0.5625` Radical Breakthrough for `3 ∤ N`]**:
Every odd perfect number `n` with `¬ (3 ∣ n)` satisfies unconditionally:
`(radical n) ^ 16 < 2 ^ 24 * n ^ 9` (exponent `9/16 = 0.562500 << 4/7 << 55/92`). -/
theorem odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    (radical n) ^ 16 < 2 ^ 24 * n ^ 9 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  by_cases hα5 : 5 ≤ P.α
  · have hrad2 := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5 |>.1
    have hrad_pos : 0 < radical n := (radical_dvd_self hn_pos.ne').2
    have hlt2 : (radical n) ^ 2 < n := by
      have : 1 * (radical n) ^ 2 < 968877 * (radical n) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hrad_pos 2)
      omega
    calc (radical n) ^ 16 = ((radical n) ^ 2) ^ 8 := by ring
      _ < n ^ 8 := Nat.pow_lt_pow_left hlt2 (by decide)
      _ ≤ n ^ 9 := Nat.pow_le_pow_right hn_pos (by decide)
      _ ≤ 2 ^ 24 * n ^ 9 := Nat.le_mul_of_pos_left _ (by decide)
  · have hα1 : P.α = 1 := by have := P.hα4; omega
    obtain ⟨D⟩ := build_m1m2_decomp hodd hperf hnot3 P hα1
    obtain ⟨q, hq_mem, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqe1 : 1 ≤ P.m.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization (m_pos_n3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases hq_e2 : 2 ≤ P.m.factorization q
    · have hqS₂ : q ∈ D.S₂ := by rw [D.hS₂_def]; exact Finset.mem_filter.mpr ⟨hq_mem, hq_e2⟩
      exact not3_branch_H1_nine_sixteenths hodd hperf hnot3 P hα1 D hqS₂ hp_dvd
    · have hqe_eq1 : P.m.factorization q = 1 := by omega
      have hqS₁ : q ∈ D.S₁ := by rw [D.hS₁_def]; exact Finset.mem_filter.mpr ⟨hq_mem, hqe_eq1⟩
      have hp_dvd2 : P.p ∣ σ 1 (q ^ 2) := by simpa only [hqe_eq1, mul_one] using hp_dvd
      exact not3_branch_H2_nine_sixteenths hodd hperf hnot3 P hα1 D hqS₁ hp_dvd2

/-- Existential uniform-constant form of the `9/16` breakthrough (`C = 2 ^ 24`). -/
theorem odd_perfect_not_three_dvd_radical_pow_16_lt_exists_const_mul_pow_9 :
    ∃ C : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → (radical n) ^ 16 < C * n ^ 9 :=
  ⟨2 ^ 24, fun n hodd hperf hnot3 ↦
    odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf hnot3⟩

/-- **[Corollary — Sub-`4/7` `57/100` Unconditional Bound for `3 ∤ N`]**:
Every odd perfect number `n` with `¬ (3 ∣ n)` satisfies `(radical n) ^ 100 < 2 ^ 150 * n ^ 57`. -/
theorem odd_perfect_not_three_dvd_radical_pow_100_lt_const_mul_pow_57
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    (radical n) ^ 100 < 2 ^ 150 * n ^ 57 := by
  have h16 := odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf hnot3
  have hn_pos : 0 < n := hperf.2
  have hpow : ((radical n) ^ 100) ^ 4 < (2 ^ 150 * n ^ 57) ^ 4 := by
    have h2eq : (2 ^ 24) ^ 25 = (2 ^ 150) ^ 4 := by rw [← pow_mul, ← pow_mul]
    calc ((radical n) ^ 100) ^ 4 = ((radical n) ^ 16) ^ 25 := by rw [← pow_mul, ← pow_mul]
      _ < (2 ^ 24 * n ^ 9) ^ 25 := Nat.pow_lt_pow_left h16 (by decide)
      _ = (2 ^ 24) ^ 25 * (n ^ 9) ^ 25 := mul_pow _ _ _
      _ = (2 ^ 150) ^ 4 * n ^ 225 := by rw [h2eq, ← pow_mul n 9 25]
      _ ≤ (2 ^ 150) ^ 4 * n ^ 228 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos (by decide))
      _ = (2 ^ 150 * n ^ 57) ^ 4 := by rw [mul_pow, ← pow_mul n 57 4]
  exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow

/-- **[Corollary — Constant-`1` `4/7` Bound for `3 ∤ N` (`n ≥ 10 ^ 56`)]**:
Every odd perfect number `n ≥ 10 ^ 56` with `¬ (3 ∣ n)` satisfies `(radical n) ^ 7 < n ^ 4`
with constant `1` (absorbing `2 ^ 168 = 8 ^ 56 ≤ 10 ^ 56 ≤ n` symbolically). -/
theorem odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_large
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) (h56 : 10 ^ 56 ≤ n) :
    (radical n) ^ 7 < n ^ 4 := by
  have h16 := odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf hnot3
  have h2pow_le : (2 ^ 24) ^ 7 ≤ n := by
    calc (2 ^ 24) ^ 7 = (2 ^ 3) ^ 56 := by rw [← pow_mul, ← pow_mul]
      _ = 8 ^ 56 := rfl
      _ ≤ 10 ^ 56 := Nat.pow_le_pow_left (by decide) 56
      _ ≤ n := h56
  have hpow : ((radical n) ^ 7) ^ 16 < (n ^ 4) ^ 16 := by
    calc ((radical n) ^ 7) ^ 16 = ((radical n) ^ 16) ^ 7 := by rw [← pow_mul, ← pow_mul]
      _ < (2 ^ 24 * n ^ 9) ^ 7 := Nat.pow_lt_pow_left h16 (by decide)
      _ = (2 ^ 24) ^ 7 * n ^ 63 := by rw [mul_pow, ← pow_mul n 9 7]
      _ ≤ n * n ^ 63 := Nat.mul_le_mul_right _ h2pow_le
      _ = (n ^ 4) ^ 16 := by rw [← pow_succ', ← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 16 (Nat.zero_le _) hpow

/-- **[Corollary — Constant-`1` `4/7` Bound for `3 ∤ N` under Ochem–Rao (`10 ^ 1500 ≤ n`)]**:
Every odd perfect number `n ≥ 10 ^ 1500` with `¬ (3 ∣ n)` satisfies `(radical n) ^ 7 < n ^ 4`. -/
theorem odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) (h1500 : 10 ^ 1500 ≤ n) :
    (radical n) ^ 7 < n ^ 4 := by
  have h56_le : 10 ^ 56 ≤ 10 ^ 1500 := by
    rw [show (1500 : ℕ) = 56 + 1444 by decide, pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 10) 1444)
  exact odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_large n hodd hperf hnot3
    (le_trans h56_le h1500)

/-- Wrapper consuming `Assumptions.OchemRaoLowerBoundStmt` directly:
`(radical n) ^ 7 < n ^ 4` for every odd perfect number with `¬ (3 ∣ n)`. -/
theorem odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao_stmt
    (hOR : OchemRaoLowerBoundStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    (radical n) ^ 7 < n ^ 4 :=
  odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao n hodd hperf hnot3
    (le_of_lt (hOR n hodd hperf).1)

/-- **[Anti-Spoof Filter Check]**: Descartes' spoof `3² · 7² · 11² · 13² · 22021¹` is divisible
by `3`, confirming that the `¬ (3 ∣ n)` universal decoupling and `9/16` obstruction genuinely
separate `3 ∤ n` from Descartes' spoof. -/
theorem descartesSpoof_three_dvd :
    (3 : ℤ) ∣ spoofValue descartesSpoof ∧ 3 ∣ (spoofValue descartesSpoof).natAbs := by
  decide

end Strategy.Proofs

