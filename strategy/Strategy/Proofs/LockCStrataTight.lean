module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCAlphaOneStrata
public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.OmegaSixAndLowerBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C (`α = 1`, strate `ω(d) = 2` & `g = 1`) — Obstructions renforcées (`T3`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance`) :

## Bloc 0 — Auxiliaires privés (`_lct`)
- Positivité/parité (`m_pos_lct`, `index_pos_lct`, `odd_of_dvd_odd_lct`, `index_odd_lct`,
  `m_odd_lct`, `u_odd_lct`, `v_odd_lct`, `s_odd_lct`) et `exists_effective_abc_of_abc_lct` ;
- `phi5_not_square_lct` et `phi5_not_three_dvd_lct` ;
- `odd_pow_mod_ne_one_lct` pour `(3, {7, 17, 19, 29, 31})` et `(5, {7, 13, 17, 23, 29})` ;
- `sigma_five_even_not_pow_eleven_or_nineteen_lct` ;
- `sigma_prime_pow_not_prime_of_mod_dvd_lct` et `sigma_prime_pow_four_and_two_mod_lct`.

## Bloc 1 — Obstructions inconditionnelles sur `α = 1 ∧ ω(d) = 2` (`100 % ℕ`)
- `alpha_one_omega_index_eq_two_tight` ;
- `alpha_one_omega_two_cofactor_one_structure`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_lct`) -/

private theorem m_pos_lct {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lct {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lct {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_lct {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lct hodd hd_dvd_n

private theorem m_odd_lct {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  exact odd_of_dvd_odd_lct hodd hm_dvd_n

private theorem u_odd_lct {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u := by
  apply odd_of_dvd_odd_lct (m_odd_lct hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.v, by ring⟩

private theorem v_odd_lct {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  apply odd_of_dvd_odd_lct (m_odd_lct hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.u, by ring⟩

private theorem s_odd_lct {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.s := by
  apply odd_of_dvd_odd_lct (m_odd_lct hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.u * P.v, by ring⟩

private theorem exists_effective_abc_of_abc_lct (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem prime_pow_lt_sigma_lct {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_pos_lct {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_dvd_of_succ_dvd_lct {q a b : ℕ} (hq : q.Prime) (hdvd : a + 1 ∣ b + 1) :
    σ 1 (q ^ a) ∣ σ 1 (q ^ b) := by
  apply Int.natCast_dvd_natCast.mp
  rw [cyclotomic_sigma_factorization q a hq, cyclotomic_sigma_factorization q b hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (Nat.succ_ne_zero b) hdvd))

private theorem phi5_not_square_lct {r : ℕ} (hr : 5 ≤ r) :
    ¬ ∃ y : ℕ, r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = y ^ 2 := by
  rintro ⟨y, hy⟩
  have hlo : (2 * r ^ 2 + r) ^ 2 < 4 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by nlinarith
  have hhi : 4 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) < (2 * r ^ 2 + r + 1) ^ 2 := by nlinarith
  have h4eq : 4 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) = (2 * y) ^ 2 := by rw [hy]; ring
  rw [h4eq] at hlo hhi
  have hlt1 : 2 * r ^ 2 + r < 2 * y := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlo
  have hlt2 : 2 * y < 2 * r ^ 2 + r + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hhi
  omega

private theorem phi5_not_three_dvd_lct (r : ℕ) : ¬ (3 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  set s : ℕ := r % 3
  have hs_lt : s < 3 := Nat.mod_lt r (by decide)
  have hmod : r ≡ s [MOD 3] := (Nat.mod_modEq r 3).symm
  have hsum : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 ≡ s ^ 4 + s ^ 3 + s ^ 2 + s + 1 [MOD 3] :=
    ((((hmod.pow 4).add (hmod.pow 3)).add (hmod.pow 2)).add hmod).add Nat.ModEq.rfl
  change (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 3 = (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) % 3 at hsum
  rw [hsum]
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with hs | hs | hs <;> rw [hs] <;> decide

private theorem odd_pow_mod_ne_one_of_period_lct {a q h : ℕ} (hh : 0 < h) (hq : 1 < q)
    (hper : a ^ (2 * h) % q = 1)
    (hcheck : ∀ r ∈ Finset.range h, a ^ (2 * r + 1) % q ≠ 1) (k : ℕ) :
    a ^ (2 * k + 1) % q ≠ 1 := by
  set t : ℕ := k / h
  set r : ℕ := k % h
  have hr_lt : r < h := Nat.mod_lt k hh
  have hk_eq : k = h * t + r := (Nat.div_add_mod k h).symm
  have hexp : 2 * k + 1 = (2 * h) * t + (2 * r + 1) := by rw [hk_eq]; ring
  have hpow_eq : a ^ (2 * k + 1) = (a ^ (2 * h)) ^ t * a ^ (2 * r + 1) := by
    rw [hexp, pow_add, pow_mul]
  have hmod_eq : a ^ (2 * k + 1) % q = a ^ (2 * r + 1) % q := by
    rw [hpow_eq, Nat.mul_mod, Nat.pow_mod, hper, one_pow, Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod]
  rw [hmod_eq]
  exact hcheck r (Finset.mem_range.mpr hr_lt)

private theorem odd_pow_mod_ne_one_lct :
    ((∀ k : ℕ, 3 ^ (2 * k + 1) % 7 ≠ 1) ∧
      (∀ k : ℕ, 3 ^ (2 * k + 1) % 17 ≠ 1) ∧
      (∀ k : ℕ, 3 ^ (2 * k + 1) % 19 ≠ 1) ∧
      (∀ k : ℕ, 3 ^ (2 * k + 1) % 29 ≠ 1) ∧
      (∀ k : ℕ, 3 ^ (2 * k + 1) % 31 ≠ 1)) ∧
    ((∀ k : ℕ, 5 ^ (2 * k + 1) % 7 ≠ 1) ∧
      (∀ k : ℕ, 5 ^ (2 * k + 1) % 13 ≠ 1) ∧
      (∀ k : ℕ, 5 ^ (2 * k + 1) % 17 ≠ 1) ∧
      (∀ k : ℕ, 5 ^ (2 * k + 1) % 23 ≠ 1) ∧
      (∀ k : ℕ, 5 ^ (2 * k + 1) % 29 ≠ 1)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 3) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 8) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 9) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 14) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 15) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 3) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 2) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 8) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 11) (by decide) (by decide) (by decide)
  · exact odd_pow_mod_ne_one_of_period_lct (by decide : 0 < 7) (by decide) (by decide) (by decide)

private theorem sigma_five_even_not_pow_eleven_or_nineteen_lct {e c : ℕ} (he : 1 ≤ e) :
    σ 1 (5 ^ (2 * e)) ≠ 11 ^ c ∧ σ 1 (5 ^ (2 * e)) ≠ 19 ^ c := by
  have h5p : Nat.Prime 5 := by norm_num
  have hgeom : 1 + 4 * σ 1 (5 ^ (2 * e)) = 5 ^ (2 * e + 1) := by
    simpa only [show (5 : ℕ) - 1 = 4 by decide] using
      one_add_pred_mul_sigma_one_prime_pow h5p (2 * e)
  have h5_lt : 25 < σ 1 (5 ^ (2 * e)) := by
    have hpow : 5 ^ 2 ≤ 5 ^ (2 * e) := Nat.pow_le_pow_right h5p.pos (by omega)
    have hlt := prime_pow_lt_sigma_lct h5p (by omega : 1 ≤ 2 * e)
    have h25 : 25 = 5 ^ 2 := by decide
    omega
  constructor
  · intro heq
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at heq
      omega
    have h11_dvd : 11 ∣ σ 1 (5 ^ (2 * e)) := by
      rw [heq]
      exact dvd_pow_self 11 (by omega)
    have hpow_z : (5 : ZMod 11) ^ (2 * e + 1) = 1 := by
      have h0 : ((5 ^ (2 * e + 1) - 1 : ℕ) : ZMod 11) = 0 := by
        refine (ZMod.natCast_eq_zero_iff _ 11).mpr ?_
        have hsub : 5 ^ (2 * e + 1) - 1 = 4 * σ 1 (5 ^ (2 * e)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right h11_dvd 4
      have h1 : 1 ≤ 5 ^ (2 * e + 1) := Nat.one_le_pow (2 * e + 1) 5 h5p.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have : Fact (Nat.Prime 5) := ⟨h5p⟩
    have hord5 : orderOf (5 : ZMod 11) = 5 :=
      orderOf_eq_prime (by decide : (5 : ZMod 11) ^ 5 = 1) (by decide : (5 : ZMod 11) ≠ 1)
    have h5_dvd : 5 ∣ 2 * e + 1 := by
      rw [← hord5]
      exact orderOf_dvd_of_pow_eq_one hpow_z
    have hσ4_dvd : σ 1 (5 ^ 4) ∣ σ 1 (5 ^ (2 * e)) :=
      sigma_prime_pow_dvd_of_succ_dvd_lct h5p h5_dvd
    have hσ4_eq : σ 1 (5 ^ 4) = 11 * 71 := by
      rw [sigma_one_prime_pow h5p 4]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      norm_num
    have h71_dvd : 71 ∣ 11 ^ c := by
      rw [← heq]
      exact dvd_trans ⟨11, by rw [hσ4_eq, mul_comm]⟩ hσ4_dvd
    have h71_dvd_11 : 71 ∣ 11 := (by norm_num : Nat.Prime 71).dvd_of_dvd_pow h71_dvd
    omega
  · intro heq
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at heq
      omega
    have h19_dvd : 19 ∣ σ 1 (5 ^ (2 * e)) := by
      rw [heq]
      exact dvd_pow_self 19 (by omega)
    have hpow_z : (5 : ZMod 19) ^ (2 * e + 1) = 1 := by
      have h0 : ((5 ^ (2 * e + 1) - 1 : ℕ) : ZMod 19) = 0 := by
        refine (ZMod.natCast_eq_zero_iff _ 19).mpr ?_
        have hsub : 5 ^ (2 * e + 1) - 1 = 4 * σ 1 (5 ^ (2 * e)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right h19_dvd 4
      have h1 : 1 ≤ 5 ^ (2 * e + 1) := Nat.one_le_pow (2 * e + 1) 5 h5p.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hord_dvd9 : orderOf (5 : ZMod 19) ∣ 9 :=
      orderOf_dvd_of_pow_eq_one (by decide : (5 : ZMod 19) ^ 9 = 1)
    have hord9 : orderOf (5 : ZMod 19) = 9 := by
      obtain ⟨j, hj2, hj_eq⟩ :=
        (Nat.dvd_prime_pow Nat.prime_three).mp (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hord_dvd9)
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exfalso
        rw [pow_zero] at hj_eq
        have hp1 : (5 : ZMod 19) ^ 1 = 1 := by
          simpa only [hj_eq] using pow_orderOf_eq_one (5 : ZMod 19)
        exact absurd hp1 (by decide)
      · exfalso
        rw [pow_one] at hj_eq
        have hp3 : (5 : ZMod 19) ^ 3 = 1 := by
          simpa only [hj_eq] using pow_orderOf_eq_one (5 : ZMod 19)
        exact absurd hp3 (by decide)
      · exact hj_eq
    have h9_dvd : 9 ∣ 2 * e + 1 := by
      rw [← hord9]
      exact orderOf_dvd_of_pow_eq_one hpow_z
    have hσ8_dvd : σ 1 (5 ^ 8) ∣ σ 1 (5 ^ (2 * e)) :=
      sigma_prime_pow_dvd_of_succ_dvd_lct h5p h9_dvd
    have hσ8_eq : σ 1 (5 ^ 8) = 19 * 31 * 829 := by
      rw [sigma_one_prime_pow h5p 8]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      norm_num
    have h31_dvd : 31 ∣ 19 ^ c := by
      rw [← heq]
      exact dvd_trans ⟨19 * 829, by rw [hσ8_eq]; ring⟩ hσ8_dvd
    have h31_dvd_19 : 31 ∣ 19 := (by norm_num : Nat.Prime 31).dvd_of_dvd_pow h31_dvd
    omega

private theorem sigma_even_pow_not_pow_fermat_three_five_lct
    {p r e c : ℕ} (hp : p = 3 ∨ p = 5) (hr : r.Prime) (hr_odd : Odd r) (hrp : r ≠ p) (he : 1 ≤ e) :
    σ 1 (r ^ (2 * e)) ≠ p ^ c := by
  intro heq
  have hp_prime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hcz : c = 0 := by omega
    rw [hcz, pow_zero] at heq
    have hlt := prime_pow_lt_sigma_lct hr (by omega : 1 ≤ 2 * e)
    have h1 := Nat.one_le_pow (2 * e) r hr.pos
    omega
  have hp_dvd : p ∣ σ 1 (r ^ (2 * e)) := by
    rw [heq]
    exact dvd_pow_self p (by omega)
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr (2 * e)
  have hp_dvd_rpow_sub : p ∣ r ^ (2 * e + 1) - 1 := by
    have hsub : r ^ (2 * e + 1) - 1 = (r - 1) * σ 1 (r ^ (2 * e)) := by omega
    rw [hsub]
    exact dvd_mul_of_dvd_right hp_dvd (r - 1)
  have hr_mod_p_eq1 : r % p = 1 := by
    have : Fact p.Prime := ⟨hp_prime⟩
    have hr_ne0 : (r : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      exact hrp ((Nat.prime_dvd_prime_iff_eq hp_prime hr).mp hdvd).symm
    have hpow_z : (r : ZMod p) ^ (2 * e + 1) = 1 := by
      have h0 : ((r ^ (2 * e + 1) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_rpow_sub
      have h1 : 1 ≤ r ^ (2 * e + 1) := Nat.one_le_pow (2 * e + 1) r hr.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hfermat : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
    have hord_dvd1 : orderOf (r : ZMod p) ∣ 2 * e + 1 := orderOf_dvd_of_pow_eq_one hpow_z
    have hord_dvd2 : orderOf (r : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
    have hord1 : orderOf (r : ZMod p) = 1 := by
      have hodd_ord : Odd (orderOf (r : ZMod p)) := odd_of_dvd_odd_lct ⟨e, rfl⟩ hord_dvd1
      rcases hp with rfl | rfl
      · obtain ⟨j, hj1, hj_eq⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp (by simpa only [show (3 : ℕ) - 1 = 2 ^ 1 by decide] using hord_dvd2)
        have hj0 : j = 0 := by
          by_contra hne0
          have hj1' : j = 1 := by omega
          rw [hj1', pow_one] at hj_eq
          have hnot : ¬ Odd (2 : ℕ) := Nat.not_odd_iff_even.mpr even_two
          exact hnot (hj_eq ▸ hodd_ord)
        rwa [hj0, pow_zero] at hj_eq
      · obtain ⟨j, hj2, hj_eq⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp (by simpa only [show (5 : ℕ) - 1 = 2 ^ 2 by decide] using hord_dvd2)
        have hj0 : j = 0 := by
          by_contra hne0
          have h2_dvd : 2 ∣ orderOf (r : ZMod 5) := by
            rw [hj_eq]
            exact dvd_pow_self 2 hne0
          obtain ⟨t, ht⟩ := h2_dvd
          have hnot : ¬ Odd (orderOf (r : ZMod 5)) :=
            Nat.not_odd_iff_even.mpr ⟨t, by omega⟩
          exact hnot hodd_ord
        rwa [hj0, pow_zero] at hj_eq
    have hz1 : (r : ZMod p) = 1 := orderOf_eq_one_iff.mp hord1
    have hp_dvd_r1 : p ∣ r - 1 := by
      have h0 : ((r - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hr.pos, Nat.cast_one, hz1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hmod0 : (r - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_r1
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr.one_le).symm
    rw [hr_eq, Nat.add_mod, hmod0, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hp_prime.one_lt
  have hp_dvd_2e1 : p ∣ 2 * e + 1 := by
    have hz_r : (r : ZMod p) = 1 := by
      have h1 : ((r % p : ℕ) : ZMod p) = (1 : ZMod p) := by rw [hr_mod_p_eq1, Nat.cast_one]
      simpa only [ZMod.natCast_mod] using h1
    have hσ_z : ((σ 1 (r ^ (2 * e)) : ℕ) : ZMod p) = ((2 * e + 1 : ℕ) : ZMod p) := by
      rw [sigma_one_prime_pow hr]
      simp only [Nat.cast_sum, Nat.cast_pow, hz_r, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    have h0 : ((σ 1 (r ^ (2 * e)) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    rw [h0] at hσ_z
    exact (ZMod.natCast_eq_zero_iff (2 * e + 1) p).mp hσ_z.symm
  have hσ_sub : σ 1 (r ^ (p - 1)) ∣ σ 1 (r ^ (2 * e)) := by
    refine sigma_prime_pow_dvd_of_succ_dvd_lct hr ?_
    rwa [Nat.sub_add_cancel hp_prime.pos]
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp (dvd_trans hσ_sub ⟨1, by rw [heq, mul_one]⟩)
  rcases hp with rfl | rfl
  · have hr5 : 5 ≤ r := by
      have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hσ2_eq : σ 1 (r ^ 2) = 1 + r + r ^ 2 := by
      rw [sigma_one_prime_pow hr 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hkle : k ≤ 1 := by omega
      have hpow_le : 3 ^ k ≤ 3 := by
        calc 3 ^ k ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hkle
          _ = 3 := pow_one 3
      rw [hσ2_eq] at hk_eq
      nlinarith
    have h9_dvd : 9 ∣ 1 + r + r ^ 2 := by
      rw [← hσ2_eq, hk_eq]
      exact pow_dvd_pow 3 hk2
    obtain ⟨t, ht⟩ : ∃ t : ℕ, r = 3 * t + 1 := ⟨r / 3, by omega⟩
    have hid : 1 + r + r ^ 2 = 9 * (t + t ^ 2) + 3 := by rw [ht]; ring
    rw [hid] at h9_dvd
    omega
  · have hr3 : 3 ≤ r := by
      have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hσ4_eq : σ 1 (r ^ 4) = 1 + r + r ^ 2 + r ^ 3 + r ^ 4 := by
      rw [sigma_one_prime_pow hr 4]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hkle : k ≤ 1 := by omega
      have hpow_le : 5 ^ k ≤ 5 := by
        calc 5 ^ k ≤ 5 ^ 1 := Nat.pow_le_pow_right (by decide) hkle
          _ = 5 := pow_one 5
      rw [hσ4_eq] at hk_eq
      have hr4 : 5 < 1 + r + r ^ 2 + r ^ 3 + r ^ 4 := by nlinarith
      omega
    have h25_dvd : 25 ∣ 1 + r + r ^ 2 + r ^ 3 + r ^ 4 := by
      rw [← hσ4_eq, hk_eq]
      exact pow_dvd_pow 5 hk2
    obtain ⟨t, ht⟩ : ∃ t : ℕ, r = 5 * t + 1 := ⟨r / 5, by omega⟩
    have hid : 1 + r + r ^ 2 + r ^ 3 + r ^ 4 =
        25 * (2 * t + 10 * t ^ 2 + 25 * t ^ 3 + 25 * t ^ 4) + 5 := by
      rw [ht]; ring
    rw [hid] at h25_dvd
    omega

private theorem sigma_prime_pow_not_prime_of_mod_dvd_lct
    {q₀ e₀ : ℕ} (hq₀ : q₀.Prime) (hq3 : 3 ≤ q₀) (he₀ : 1 ≤ e₀)
    (_h2e1 : (2 * e₀ + 1).Prime) (hσp : (σ 1 (q₀ ^ (2 * e₀))).Prime) :
    q₀ % (2 * e₀ + 1) ≠ 1 := by
  intro hmod1
  set ℓ : ℕ := 2 * e₀ + 1
  have hℓ_ge3 : 3 ≤ ℓ := by omega
  have hℓ_dvd : ℓ ∣ σ 1 (q₀ ^ (2 * e₀)) := by
    have hz_q : (q₀ : ZMod ℓ) = 1 := by
      have h1 : ((q₀ % ℓ : ℕ) : ZMod ℓ) = (1 : ZMod ℓ) := by rw [hmod1, Nat.cast_one]
      simpa only [ZMod.natCast_mod] using h1
    have hσ_z : ((σ 1 (q₀ ^ (2 * e₀)) : ℕ) : ZMod ℓ) = (ℓ : ZMod ℓ) := by
      rw [sigma_one_prime_pow hq₀]
      simp only [Nat.cast_sum, Nat.cast_pow, hz_q, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      rfl
    have h0 : ((σ 1 (q₀ ^ (2 * e₀)) : ℕ) : ZMod ℓ) = 0 := by
      rw [hσ_z, ZMod.natCast_self]
    exact (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
  have hℓ_lt_pow : ∀ k : ℕ, 1 ≤ k → 2 * k + 1 < 3 ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have ih' := ih (by omega)
        have h9 : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
          ring
        omega
  have hℓ_lt_σ : ℓ < σ 1 (q₀ ^ (2 * e₀)) := by
    calc
      ℓ < 3 ^ (2 * e₀) := hℓ_lt_pow e₀ he₀
      _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_left hq3 (2 * e₀)
      _ < σ 1 (q₀ ^ (2 * e₀)) := prime_pow_lt_sigma_lct hq₀ (by omega)
  rcases hσp.eq_one_or_self_of_dvd ℓ hℓ_dvd with h1 | heq
  · omega
  · omega

private theorem sigma_prime_pow_four_and_two_mod_lct
    {q₀ : ℕ} (hq₀ : q₀.Prime) (hq₀_odd : Odd q₀) :
    ((q₀ % 4 = 3 ∧ σ 1 (q₀ ^ 2) % 16 = 1) → q₀ % 16 = 15) ∧
    (q₀ % 4 = 1 → σ 1 (q₀ ^ 4) % 8 = 5) ∧
    (q₀ % 8 = 3 → σ 1 (q₀ ^ 4) % 16 = 9) ∧
    (σ 1 (q₀ ^ 4) % 16 = 1 → q₀ % 8 = 7) ∧
    (q₀ % 5 = 1 → 5 ∣ σ 1 (q₀ ^ 4)) := by
  have hσ2 : σ 1 (q₀ ^ 2) = 1 + q₀ + q₀ ^ 2 := by
    rw [sigma_one_prime_pow hq₀ 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hσ4 : σ 1 (q₀ ^ 4) = 1 + q₀ + q₀ ^ 2 + q₀ ^ 3 + q₀ ^ 4 := by
    rw [sigma_one_prime_pow hq₀ 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hmod16_sum2 : ∀ s : ℕ, s = q₀ % 16 →
      σ 1 (q₀ ^ 2) % 16 = (1 + s + s ^ 2) % 16 := by
    intro s hs
    have hq : q₀ ≡ s [MOD 16] := by rw [Nat.ModEq, hs, Nat.mod_mod]
    have hsum : 1 + q₀ + q₀ ^ 2 ≡ 1 + s + s ^ 2 [MOD 16] :=
      (Nat.ModEq.rfl.add hq).add (hq.pow 2)
    rw [hσ2]
    exact hsum
  have hmod16_sum4 : ∀ s : ℕ, s = q₀ % 16 →
      σ 1 (q₀ ^ 4) % 16 = (1 + s + s ^ 2 + s ^ 3 + s ^ 4) % 16 := by
    intro s hs
    have hq : q₀ ≡ s [MOD 16] := by rw [Nat.ModEq, hs, Nat.mod_mod]
    have hsum : 1 + q₀ + q₀ ^ 2 + q₀ ^ 3 + q₀ ^ 4 ≡
        1 + s + s ^ 2 + s ^ 3 + s ^ 4 [MOD 16] :=
      ((((Nat.ModEq.rfl.add hq).add (hq.pow 2)).add (hq.pow 3)).add (hq.pow 4))
    rw [hσ4]
    exact hsum
  have hodd_q := Nat.odd_iff.mp hq₀_odd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hq4, hσ16⟩
    set s : ℕ := q₀ % 16
    have hs_lt : s < 16 := Nat.mod_lt q₀ (by decide)
    have hsum := hmod16_sum2 s rfl
    rw [hσ16] at hsum
    have hs_cases : s = 3 ∨ s = 7 ∨ s = 11 ∨ s = 15 := by omega
    rcases hs_cases with hs | hs | hs | hs
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · exact hs
  · intro hq4
    set s : ℕ := q₀ % 8
    have hs_lt : s < 8 := Nat.mod_lt q₀ (by decide)
    have hq : q₀ ≡ s [MOD 8] := (Nat.mod_modEq q₀ 8).symm
    have hsum : 1 + q₀ + q₀ ^ 2 + q₀ ^ 3 + q₀ ^ 4 ≡
        1 + s + s ^ 2 + s ^ 3 + s ^ 4 [MOD 8] :=
      ((((Nat.ModEq.rfl.add hq).add (hq.pow 2)).add (hq.pow 3)).add (hq.pow 4))
    have hsum' : σ 1 (q₀ ^ 4) % 8 = (1 + s + s ^ 2 + s ^ 3 + s ^ 4) % 8 := by
      rw [hσ4]
      exact hsum
    rw [hsum']
    have hs_cases : s = 1 ∨ s = 5 := by omega
    rcases hs_cases with hs | hs <;> rw [hs] <;> decide
  · intro hq8
    set s : ℕ := q₀ % 16
    have hs_lt : s < 16 := Nat.mod_lt q₀ (by decide)
    have hsum := hmod16_sum4 s rfl
    rw [hsum]
    have hs_cases : s = 3 ∨ s = 11 := by omega
    rcases hs_cases with hs | hs <;> rw [hs] <;> decide
  · intro hσ16
    set s : ℕ := q₀ % 16
    have hs_lt : s < 16 := Nat.mod_lt q₀ (by decide)
    have hsum := hmod16_sum4 s rfl
    rw [hσ16] at hsum
    have hs_cases : s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 := by omega
    rcases hs_cases with hs | hs | hs | hs | hs | hs | hs | hs
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · omega
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · rw [hs] at hsum; contradiction
    · omega
  · intro hq5
    rw [Nat.dvd_iff_mod_eq_zero, hσ4]
    have hq : q₀ ≡ 1 [MOD 5] := by rw [Nat.ModEq, hq5]
    have hsum : 1 + q₀ + q₀ ^ 2 + q₀ ^ 3 + q₀ ^ 4 ≡ 1 + 1 + 1 ^ 2 + 1 ^ 3 + 1 ^ 4 [MOD 5] :=
      ((((Nat.ModEq.rfl.add hq).add (hq.pow 2)).add (hq.pow 3)).add (hq.pow 4))
    have hsum' : (1 + q₀ + q₀ ^ 2 + q₀ ^ 3 + q₀ ^ 4) % 5 = (1 + 1 + 1 ^ 2 + 1 ^ 3 + 1 ^ 4) % 5 :=
      hsum
    rw [hsum']
    decide

private theorem omega_two_q1_eq_three_ne_eleven_lct
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hpf : P.index.primeFactors = {3, 11})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_eq : q₀ = 11)
    (hdvd_11 : ∀ r ∈ (nonGeneratorPart P q₀).primeFactors,
      11 ∣ σ 1 (r ^ (2 * P.m.factorization r))) : False := by
  have hm_pos := m_pos_lct P
  have hd_pos := index_pos_lct P
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  set m₀ : ℕ := nonGeneratorPart P q₀
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_ω3 : 3 ≤ omega m₀ := hm₀_spec.2.2.2.2.2.1
  have hS_ne : (m₀.primeFactors.erase 3).Nonempty := by
    rw [Finset.card_pos.symm]
    have hle := Finset.card_erase_le (a := 3) (s := m₀.primeFactors)
    by_cases h3 : 3 ∈ m₀.primeFactors
    · rw [Finset.card_erase_of_mem h3]
      change 3 ≤ m₀.primeFactors.card at hm₀_ω3
      omega
    · rw [Finset.erase_eq_of_notMem h3]
      change 3 ≤ m₀.primeFactors.card at hm₀_ω3
      omega
  obtain ⟨r, hr_erase⟩ := hS_ne
  rcases Finset.mem_erase.mp hr_erase with ⟨hr_ne3, hr_m₀⟩
  have hr_erase_m : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
  rcases Finset.mem_erase.mp hr_erase_m with ⟨hr_ne_q₀, hr_m⟩
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_lct (m_odd_lct hodd P) (Nat.dvd_of_mem_primeFactors hr_m)
  have hr_ge5 : 5 ≤ r := by
    have := hr_prime.two_le
    have := Nat.odd_iff.mp hr_odd
    omega
  have hr_ne11 : r ≠ 11 := hq₀_eq ▸ hr_ne_q₀
  set e : ℕ := P.m.factorization r
  have he1 : 1 ≤ e :=
    (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hr_ndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * e))) := fun h ↦
    hr_ne_q₀ ((huniq r hr_m h).trans (huniq q₀ hq₀ hp_dvd).symm)
  have hσ_dvd_d : σ 1 (r ^ (2 * e)) ∣ P.index :=
    ((radical_sigma_component_dvd_index n P r hr_m).2 hr_ndvd).1
  have h11_dvd : 11 ∣ σ 1 (r ^ (2 * e)) := hdvd_11 r hr_m₀
  have h11p : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 11) := ⟨h11p⟩
  have hr_ne0 : (r : ZMod 11) ≠ 0 := by
    intro h0
    have hdvd : 11 ∣ r := (ZMod.natCast_eq_zero_iff r 11).mp h0
    exact hr_ne11 ((Nat.prime_dvd_prime_iff_eq h11p hr_prime).mp hdvd).symm
  have hpow_z : (r : ZMod 11) ^ (2 * e + 1) = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (2 * e)
    have hsub : r ^ (2 * e + 1) - 1 = (r - 1) * σ 1 (r ^ (2 * e)) := by omega
    have h11_dvd_sub : 11 ∣ r ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h11_dvd (r - 1)
    have h0 : ((r ^ (2 * e + 1) - 1 : ℕ) : ZMod 11) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 11).mpr h11_dvd_sub
    have h1 : 1 ≤ r ^ (2 * e + 1) := Nat.one_le_pow (2 * e + 1) r hr_prime.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hfermat : (r : ZMod 11) ^ 10 = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hord_dvd1 : orderOf (r : ZMod 11) ∣ 2 * e + 1 := orderOf_dvd_of_pow_eq_one hpow_z
  have hord_dvd10 : orderOf (r : ZMod 11) ∣ 10 := orderOf_dvd_of_pow_eq_one hfermat
  have hodd_ord : Odd (orderOf (r : ZMod 11)) := odd_of_dvd_odd_lct ⟨e, rfl⟩ hord_dvd1
  have hord_dvd5 : orderOf (r : ZMod 11) ∣ 5 :=
    hodd_ord.coprime_two_right.dvd_of_dvd_mul_left
      (by simpa only [show (10 : ℕ) = 2 * 5 by decide] using hord_dvd10)
  rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ hord_dvd5 with hord1 | hord5
  · have hz1 : (r : ZMod 11) = 1 := orderOf_eq_one_iff.mp hord1
    have h11_dvd_r1 : 11 ∣ r - 1 := by
      have h0 : ((r - 1 : ℕ) : ZMod 11) = 0 := by
        rw [Nat.cast_sub hr_prime.pos, Nat.cast_one, hz1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ 11).mp h0
    have hr_mod11 : r % 11 = 1 := by
      have h0 : (r - 1) % 11 = 0 := Nat.mod_eq_zero_of_dvd h11_dvd_r1
      have hreq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_prime.one_le).symm
      rw [hreq, Nat.add_mod, h0, zero_add, Nat.mod_mod]
    have h11_dvd_2e1 : 11 ∣ 2 * e + 1 := by
      have hσ_z : ((σ 1 (r ^ (2 * e)) : ℕ) : ZMod 11) = ((2 * e + 1 : ℕ) : ZMod 11) := by
        rw [sigma_one_prime_pow hr_prime]
        simp only [Nat.cast_sum, Nat.cast_pow, hz1, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      have h0 : ((σ 1 (r ^ (2 * e)) : ℕ) : ZMod 11) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 11).mpr h11_dvd
      rw [h0] at hσ_z
      exact (ZMod.natCast_eq_zero_iff (2 * e + 1) 11).mp hσ_z.symm
    obtain ⟨t, ht_prime, ht_dvd_cyc, ht_mod⟩ :=
      zsigmondy_primitive_divisor r 11 hr_prime hr_odd (by decide : 3 ≤ 11)
    have hcyc_dvd : (Polynomial.cyclotomic 11 ℤ).eval (r : ℤ) ∣ (σ 1 (r ^ (2 * e)) : ℤ) := by
      rw [cyclotomic_sigma_factorization r (2 * e) hr_prime]
      refine Finset.dvd_prod_of_mem _ ?_
      exact Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h11_dvd_2e1, by omega⟩⟩
    have ht_dvd_d : t ∣ P.index :=
      dvd_trans (Int.natCast_dvd.mp (dvd_trans ht_dvd_cyc hcyc_dvd)) hσ_dvd_d
    have ht_mem : t ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨ht_prime, ht_dvd_d, hd_pos.ne'⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at ht_mem
    rcases ht_mem with rfl | rfl <;> omega
  · have h5_dvd_2e1 : 5 ∣ 2 * e + 1 := by
      rw [← hord5]
      exact hord_dvd1
    have hσ4_dvd : σ 1 (r ^ 4) ∣ σ 1 (r ^ (2 * e)) :=
      sigma_prime_pow_dvd_of_succ_dvd_lct hr_prime h5_dvd_2e1
    have hσ4_eq : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [sigma_one_prime_pow hr_prime 4]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hσ4_dvd_d : σ 1 (r ^ 4) ∣ P.index := dvd_trans hσ4_dvd hσ_dvd_d
    have hσ4_dvd_pow : σ 1 (r ^ 4) ∣ 3 ^ P.index.factorization 3 * 11 ^ P.index.factorization 11 := by
      have hfac : P.index = 3 ^ P.index.factorization 3 * 11 ^ P.index.factorization 11 := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
        rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair (by decide)]
      rwa [← hfac]
    have hcop3 : Nat.Coprime (σ 1 (r ^ 4)) (3 ^ P.index.factorization 3) := by
      have hndvd3 : ¬ (3 ∣ σ 1 (r ^ 4)) := by
        rw [hσ4_eq]
        exact phi5_not_three_dvd_lct r
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd3).symm.pow_right _
    have hσ4_dvd_11 : σ 1 (r ^ 4) ∣ 11 ^ P.index.factorization 11 :=
      hcop3.dvd_of_dvd_mul_left hσ4_dvd_pow
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow h11p).mp hσ4_dvd_11
    have hmod4_lhs : σ 1 (r ^ 4) % 4 = 1 := by
      rw [hσ4_eq]
      set s : ℕ := r % 4
      have hodd_r := Nat.odd_iff.mp hr_odd
      have hq : r ≡ s [MOD 4] := (Nat.mod_modEq r 4).symm
      have hsum : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 ≡ s ^ 4 + s ^ 3 + s ^ 2 + s + 1 [MOD 4] :=
        ((((hq.pow 4).add (hq.pow 3)).add (hq.pow 2)).add hq).add Nat.ModEq.rfl
      have hsum' : (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 4 =
          (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) % 4 := hsum
      rw [hsum']
      have hs : s = 1 ∨ s = 3 := by omega
      rcases hs with hs | hs <;> rw [hs] <;> decide
    have hk_even : Even k := by
      by_contra hk_odd_not
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_odd_not
      rcases hk_odd with ⟨j, rfl⟩
      have h11k_mod4 : 11 ^ (2 * j + 1) % 4 = 3 := by
        rw [Nat.pow_mod, show 11 % 4 = 3 by decide, pow_succ', pow_mul,
          Nat.mul_mod, Nat.pow_mod, show 3 ^ 2 % 4 = 1 by decide, one_pow,
          show (1 : ℕ) % 4 = 1 by decide, mul_one, Nat.mod_mod]
      rw [hk_eq, h11k_mod4] at hmod4_lhs
      exact absurd hmod4_lhs (by decide)
    rcases hk_even with ⟨j, rfl⟩
    have hsq : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = (11 ^ j) ^ 2 := by
      rw [← hσ4_eq, hk_eq, show j + j = 2 * j by ring, mul_comm 2 j, pow_mul]
    exact phi5_not_square_lct hr_ge5 ⟨11 ^ j, hsq⟩

/-! ### Bloc 1 — Obstructions inconditionnelles sur `α = 1 ∧ ω(d) = 2` (`100 % ℕ`) -/

/-- **[Bloc 1 — Thm 1]** Renforcement inconditionnel de la strate `P.α = 1 ∧ omega P.index = 2` :
- relèvement numérique `115831 ≤ P.index`, `19538715893697 ≤ n`, `13 ≤ bigOmega n`,
  congruences de Roberts–Touchard et `P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index` ;
- minoration `35 ≤ q₁ * q₂` (`q₁ = 3 → 13 ≤ q₂`, `q₁ = 5 → 31 ≤ q₂`) ;
- sous `q₀ = q₁` : `7 ≤ q₁`, `11 ≤ q₂`, `σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b` (`Odd b`, `3 ≤ b ≤ a₁`)
  et `q₁ % 4 = 1 ∨ q₂ % 4 = 1` ;
- sous `q₁ < 7` : `q₀ = q₂`, `omega m₀ ≤ primeFactorInDegreeFromM P q₂ ≤ a₂`, `3 ≤ a₂` ;
- congruences exactes de `P.p % 8` et `P.p % 24` selon `P.s ∈ {q₁, q₂, q₁ * q₂}`. -/
theorem alpha_one_omega_index_eq_two_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    (P.p < P.m ∧ 2 * P.v ≤ P.u ∧ 2 * P.m ≤ P.index ∧
      115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧
      15 ≤ P.u * P.v ∧ (P.v = 1 → 15 ≤ P.u) ∧
      19538715893697 ≤ n ∧ 2 * omega n + 3 ≤ bigOmega n ∧ 13 ≤ bigOmega n ∧
      (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
      (P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index)) ∧
    ∃ q₁ q₂ : ℕ,
      P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧ 35 ≤ q₁ * q₂ ∧
      ∃ q₀ ∈ P.m.primeFactors,
        let m₀ := nonGeneratorPart P q₀
        let a₁ := P.index.factorization q₁
        let a₂ := P.index.factorization q₂
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        (q₀ = q₁ →
          7 ≤ q₁ ∧ 11 ≤ q₂ ∧ 77 ≤ q₁ * q₂ ∧
          (∃ b : ℕ, σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b ∧
            Odd b ∧ 3 ≤ b ∧ b ≤ a₁) ∧
          (q₁ % 4 = 1 ∨ q₂ % 4 = 1)) ∧
        (q₁ < 7 →
          q₀ = q₂ ∧ omega m₀ ≤ primeFactorInDegreeFromM P q₂ ∧
          primeFactorInDegreeFromM P q₂ ≤ a₂ ∧ 3 ≤ a₂ ∧
          ((P.s = 1 ∨ P.s = q₁) → 4 ≤ a₂)) ∧
        (q₁ = 3 →
          q₂ ≠ 7 ∧ q₂ ≠ 11 ∧ q₂ ≠ 17 ∧ q₂ ≠ 19 ∧ q₂ ≠ 29 ∧ q₂ ≠ 31 ∧
          13 ≤ q₂ ∧ 39 ≤ q₁ * q₂) ∧
        (q₁ = 5 → 31 ≤ q₂ ∧ 155 ≤ q₁ * q₂) ∧
        ((P.s = q₁ → (P.p % 8 = 1 ↔ q₁ % 4 = 1) ∧ (q₁ = 3 → P.p % 24 = 5)) ∧
          (P.s = q₂ → (P.p % 8 = 1 ↔ q₂ % 4 = 1)) ∧
          (P.s = q₁ * q₂ → (P.p % 8 = 1 ↔ q₁ % 4 = q₂ % 4))) := by
  have hm_pos := m_pos_lct P
  have hd_pos := index_pos_lct P
  have hd_odd := index_odd_lct hodd P
  have hv_odd := v_odd_lct hodd P
  have hcls := alpha_one_omega_index_eq_two_classification n hodd hperf P hα1 hω2
  obtain ⟨hp_lt, h2v_u, h2m_d, _, _, _, _⟩ := hcls.1
  have hm_ge57915 : 57915 ≤ P.m := m_ge_57915 n hodd hperf P
  have hd_ge115831 : 115831 ≤ P.index := by
    have hmod := Nat.odd_iff.mp hd_odd
    omega
  have hprod115831 : 115831 * P.p < 2 * P.m ^ 2 := by
    have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
      have h := prime_pow_lt_sigma_lct P.hp_prime (by omega : 1 ≤ P.α)
      conv_lhs at h => rw [hα1, pow_one]
      exact h
    have h2m2 : 2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
      rw [P.hsigma_p]
      dsimp only [OddPerfectParams.m, OddPerfectParams.index]
      ring
    rw [h2m2]
    calc
      115831 * P.p < 115831 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge115831
  have huv15 : 15 ≤ P.u * P.v := by
    have h15rad : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hdiv_dvd : (P.m / radical P.m) ∣ P.u * P.v :=
      (m_div_radical_dvd_uv_and_lower_bounds n hodd hperf P).2.2.1
    have hrad_spec := radical_dvd_self hm_pos.ne'
    have h15_le_div : 15 ≤ P.m / radical P.m := by
      have hmul : 15 * radical P.m ≤ (P.m / radical P.m) * radical P.m := by
        rwa [Nat.div_mul_cancel hrad_spec.1]
      exact Nat.le_of_mul_le_mul_right hmul hrad_spec.2
    exact le_trans h15_le_div (Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hdiv_dvd)
  have hv1_u15 : P.v = 1 → 15 ≤ P.u := fun hv1 ↦ by
    simpa only [hv1, mul_one] using huv15
  have hn_ge : 19538715893697 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_19538715893697 n (Nat.lt_of_not_ge hlt) hodd hperf
  obtain ⟨_, h2ω3, h13Ω, _⟩ := odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P
  have hrob := (roberts_touchard_congruence_refinement n hodd hperf P).1
  obtain ⟨q₁, q₂, hq_info, q₀, hq₀_mem, hp_dvd, hq₀_cases, _, _, hm₀_ω3, _, _, _, hs_disj,
    ⟨hs1_iff, hs1_imp⟩, ⟨hsq1_iff, _⟩, ⟨hsq2_iff, _⟩, _, _⟩ := hcls.2
  obtain ⟨hq₁_prime, hq₂_prime, hq₁_odd, hq₂_odd, hq₁_lt_q₂, hq₁_ge3, hq₂_ge7, _, _, hpf_d, _, hd_fac,
    ha₁_ge1, ha₂_ge1⟩ := hq_info
  have hs1_u : P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index := fun hs1 ↦ by
    have hd_u2 : P.index = P.u ^ 2 := (hs1_imp hs1).2.2.2.2.2.1
    have hu_odd := u_odd_lct hodd P
    have hu_ge341 : 341 ≤ P.u := by
      by_contra hlt
      have hmod := Nat.odd_iff.mp hu_odd
      have hu_le339 : P.u ≤ 339 := by omega
      have hsq : P.u ^ 2 ≤ 339 ^ 2 := Nat.pow_le_pow_left hu_le339 2
      have hnum : 339 ^ 2 < 115831 := by decide
      omega
    have hd_ge116281 : 116281 ≤ P.index := by
      rw [hd_u2]
      calc 116281 = 341 ^ 2 := by decide
        _ ≤ P.u ^ 2 := Nat.pow_le_pow_left hu_ge341 2
    exact ⟨hu_ge341, hd_ge116281⟩
  have hpart1 :
      P.p < P.m ∧ 2 * P.v ≤ P.u ∧ 2 * P.m ≤ P.index ∧
        115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧
        15 ≤ P.u * P.v ∧ (P.v = 1 → 15 ≤ P.u) ∧
        19538715893697 ≤ n ∧ 2 * omega n + 3 ≤ bigOmega n ∧ 13 ≤ bigOmega n ∧
        (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
        (P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index) :=
    ⟨hp_lt, h2v_u, h2m_d, hd_ge115831, hprod115831, huv15, hv1_u15, hn_ge, h2ω3, h13Ω, hrob, hs1_u⟩
  set m₀ := nonGeneratorPart P q₀
  set a₁ := P.index.factorization q₁
  set a₂ := P.index.factorization q₂
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq_mem_m_of_d : ∀ q : ℕ, q ∈ P.index.primeFactors → q ∈ P.m.primeFactors := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hq_prime, hq_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_dvd_m2), hm_pos.ne'⟩
  have hq₁_mem_m : q₁ ∈ P.m.primeFactors :=
    hq_mem_m_of_d q₁ (by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂})
  have hq₂_mem_m : q₂ ∈ P.m.primeFactors :=
    hq_mem_m_of_d q₂ (by rw [hpf_d]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
  have hcomp_dvd : ∀ r ∈ m₀.primeFactors,
      σ 1 (r ^ (2 * P.m.factorization r)) ∣ q₁ ^ a₁ * q₂ ^ a₂ := by
    intro r hr_m₀
    have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
    rcases Finset.mem_erase.mp hr_erase with ⟨hr_ne, hr_m⟩
    have hr_ndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun h ↦
      hr_ne ((huniq r hr_m h).trans (huniq q₀ hq₀_mem hp_dvd).symm)
    have hdvd_d := ((radical_sigma_component_dvd_index n P r hr_m).2 hr_ndvd).1
    rwa [← hd_fac]
  have hq₀_eq1_core : q₀ = q₁ →
      ∃ b : ℕ, σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b ∧ Odd b ∧ 3 ≤ b ∧ b ≤ a₁ := by
    intro hq01
    have hq₂_m₀ : q₂ ∈ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq₂_mem_m⟩
    have hσ_dvd := hcomp_dvd q₂ hq₂_m₀
    have hcop2 : Nat.Coprime (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) (q₂ ^ a₂) :=
      ((coprime_prime_sigma_one_prime_pow hq₂_prime (2 * P.m.factorization q₂)).symm).pow_right a₂
    have hσ_dvd_q1 : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) ∣ q₁ ^ a₁ :=
      hcop2.dvd_of_dvd_mul_right hσ_dvd
    obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hσ_dvd_q1
    have he₂ : 1 ≤ P.m.factorization q₂ :=
      (hq₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_mem_m)
    have hb_odd : Odd b := by
      by_contra hb_not
      rcases Nat.not_odd_iff_even.mp hb_not with ⟨t, ht⟩
      have hsq : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = (q₁ ^ t) ^ 2 := by
        rw [hb_eq, ht, show t + t = 2 * t by ring, mul_comm 2 t, pow_mul]
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq₂_prime (by omega : 5 ≤ q₂)
        ⟨P.m.factorization q₂, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsq)
    have hb_ge3 : 3 ≤ b := by
      by_contra hlt3
      have hb1 : b = 1 := by rcases hb_odd with ⟨u, hu⟩; omega
      rw [hb1, pow_one] at hb_eq
      have hlt_σ := prime_pow_lt_sigma_lct hq₂_prime (by omega : 1 ≤ 2 * P.m.factorization q₂)
      have hq₂_le_pow : q₂ ≤ q₂ ^ (2 * P.m.factorization q₂) := by
        calc q₂ = q₂ ^ 1 := (pow_one q₂).symm
          _ ≤ q₂ ^ (2 * P.m.factorization q₂) := Nat.pow_le_pow_right hq₂_prime.pos (by omega)
      omega
    exact ⟨b, hb_eq, hb_odd, hb_ge3, hb_le⟩
  have hq₀_eq1_imp : q₀ = q₁ →
      7 ≤ q₁ ∧ 11 ≤ q₂ ∧ 77 ≤ q₁ * q₂ ∧
      (∃ b : ℕ, σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b ∧ Odd b ∧ 3 ≤ b ∧ b ≤ a₁) ∧
      (q₁ % 4 = 1 ∨ q₂ % 4 = 1) := by
    intro hq01
    obtain ⟨b, hb_eq, hb_odd, hb_ge3, hb_le⟩ := hq₀_eq1_core hq01
    have hq₁_ge7 : 7 ≤ q₁ := by
      by_contra hlt7
      have hq₁_cases : q₁ = 3 ∨ q₁ = 5 := by
        have := Nat.odd_iff.mp hq₁_odd
        omega
      have he₂ : 1 ≤ P.m.factorization q₂ :=
        (hq₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_mem_m)
      exact sigma_even_pow_not_pow_fermat_three_five_lct hq₁_cases hq₂_prime hq₂_odd (by omega) he₂ hb_eq
    have hq₂_ge11 : 11 ≤ q₂ := by
      by_contra hlt11
      have hmod := Nat.odd_iff.mp hq₂_odd
      have h9 : q₂ = 9 := by omega
      rw [h9] at hq₂_prime
      exact absurd hq₂_prime (by decide)
    have h77 : 77 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁_ge7 hq₂_ge11
    have hmod4 : q₁ % 4 = 1 ∨ q₂ % 4 = 1 := by
      by_cases hq2_4 : q₂ % 4 = 1
      · exact Or.inr hq2_4
      · left
        have hq2_3 : q₂ % 4 = 3 := by have := Nat.odd_iff.mp hq₂_odd; omega
        have hσ_mod4 : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) % 4 = 1 := by
          rw [sigma_one_prime_pow hq₂_prime]
          have hz1 : (q₂ : ZMod 4) = 3 := by
            have h1 : ((q₂ % 4 : ℕ) : ZMod 4) = (3 : ZMod 4) := by rw [hq2_3]; rfl
            simpa only [ZMod.natCast_mod] using h1
          have hsum_z : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k + 1), (q₂ : ZMod 4) ^ i) = 1 := by
            intro k
            induction k with
            | zero =>
              simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
            | succ k ih =>
              rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ih]
              have hpair : (q₂ : ZMod 4) ^ (2 * k + 1) + (q₂ : ZMod 4) ^ (2 * k + 1 + 1) = 0 := by
                rw [hz1, pow_succ (3 : ZMod 4) (2 * k + 1)]
                calc (3 : ZMod 4) ^ (2 * k + 1) + (3 : ZMod 4) ^ (2 * k + 1) * 3
                    = (3 : ZMod 4) ^ (2 * k + 1) * (1 + 3) := by ring
                  _ = 0 := by rw [show (1 : ZMod 4) + 3 = 0 by decide, mul_zero]
              rw [add_assoc, hpair, add_zero]
          have heq_z : ((∑ i ∈ Finset.range (2 * P.m.factorization q₂ + 1), q₂ ^ i : ℕ) : ZMod 4) = 1 := by
            push_cast
            exact hsum_z (P.m.factorization q₂)
          have heq_val := congrArg ZMod.val heq_z
          simpa only [ZMod.val_natCast, show ZMod.val (1 : ZMod 4) = 1 by decide] using heq_val
        have hq1_pow_mod : q₁ ^ b % 4 = q₁ % 4 := by
          rcases hb_odd with ⟨j, rfl⟩
          have hq1_sq : q₁ ^ 2 % 4 = 1 := by
            have h := Nat.odd_iff.mp hq₁_odd
            rw [sq, Nat.mul_mod]
            have hcases : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by omega
            rcases hcases with h | h <;> rw [h]
          rw [pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod, hq1_sq, one_pow,
            show (1 : ℕ) % 4 = 1 by decide, mul_one, Nat.mod_mod]
        rw [hb_eq, hq1_pow_mod] at hσ_mod4
        exact hσ_mod4
    exact ⟨hq₁_ge7, hq₂_ge11, h77, ⟨b, hb_eq, hb_odd, hb_ge3, hb_le⟩, hmod4⟩
  have hq1_lt7_imp : q₁ < 7 →
      q₀ = q₂ ∧ omega m₀ ≤ primeFactorInDegreeFromM P q₂ ∧
      primeFactorInDegreeFromM P q₂ ≤ a₂ ∧ 3 ≤ a₂ ∧
      ((P.s = 1 ∨ P.s = q₁) → 4 ≤ a₂) := by
    intro hlt7
    have hq₀_eq2 : q₀ = q₂ := by
      rcases hq₀_cases with h1 | h2
      · have := (hq₀_eq1_imp h1).1; omega
      · exact h2
    have hq₁_cases : q₁ = 3 ∨ q₁ = 5 := by
      have := Nat.odd_iff.mp hq₁_odd; omega
    have hq₂_dvd_all : ∀ r ∈ m₀.primeFactors, q₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro r hr_m₀
      have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
      rcases Finset.mem_erase.mp hr_erase with ⟨_, hr_m⟩
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hr_odd : Odd r := odd_of_dvd_odd_lct (m_odd_lct hodd P) (Nat.dvd_of_mem_primeFactors hr_m)
      have he_r : 1 ≤ P.m.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      have hσ_dvd := hcomp_dvd r hr_m₀
      by_contra hq₂_ndvd
      have hcop2 : Nat.Coprime (σ 1 (r ^ (2 * P.m.factorization r))) (q₂ ^ a₂) :=
        (hq₂_prime.coprime_iff_not_dvd.mpr hq₂_ndvd).symm.pow_right a₂
      have hσ_dvd_q1 : σ 1 (r ^ (2 * P.m.factorization r)) ∣ q₁ ^ a₁ :=
        hcop2.dvd_of_dvd_mul_right hσ_dvd
      obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hσ_dvd_q1
      have hr_ne_q1 : r ≠ q₁ := by
        intro heq
        subst heq
        have hcop_self := coprime_prime_sigma_one_prime_pow hr_prime (2 * P.m.factorization r)
        have hc1 : 1 ≤ c := by
          by_contra hc0
          have hcz : c = 0 := by omega
          rw [hcz, pow_zero] at hc_eq
          have hlt := prime_pow_lt_sigma_lct hr_prime (by omega : 1 ≤ 2 * P.m.factorization r)
          have h1 := Nat.one_le_pow (2 * P.m.factorization r) r hr_prime.pos
          omega
        exact hr_prime.not_dvd_one
          (by rw [← hcop_self.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (hc_eq ▸ dvd_pow_self r (by omega)))
      exact sigma_even_pow_not_pow_fermat_three_five_lct hq₁_cases hr_prime hr_odd hr_ne_q1 he_r hc_eq
    have hω_le_indeg : omega m₀ ≤ primeFactorInDegreeFromM P q₂ := by
      unfold omega primeFactorInDegreeFromM
      refine Finset.card_le_card fun r hr_m₀ ↦ Finset.mem_filter.mpr ⟨?_, hq₂_dvd_all r hr_m₀⟩
      exact (Finset.mem_erase.mp (hm₀_pf ▸ hr_m₀)).2
    have hq₂_nep : q₂ ≠ P.p := fun heq ↦
      (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₂_mem_m)
    have hindeg_le_a₂ : primeFactorInDegreeFromM P q₂ ≤ a₂ :=
      (primeFactorInDegreeFromM_le_index_factorization n P q₂ hq₂_prime hq₂_nep).1
    have ha₂_ge3 : 3 ≤ a₂ := le_trans hm₀_ω3 (le_trans hω_le_indeg hindeg_le_a₂)
    have ha₂_ge4 : (P.s = 1 ∨ P.s = q₁) → 4 ≤ a₂ := by
      intro hcase
      have hev : Even a₂ := by
        rcases hcase with hs1 | hsq1
        · exact (hs1_iff.mp hs1).2
        · exact (hsq1_iff.mp hsq1).2
      rcases hev with ⟨t, ht⟩
      omega
    exact ⟨hq₀_eq2, hω_le_indeg, hindeg_le_a₂, ha₂_ge3, ha₂_ge4⟩
  have hq1_3_imp : q₁ = 3 →
      q₂ ≠ 7 ∧ q₂ ≠ 11 ∧ q₂ ≠ 17 ∧ q₂ ≠ 19 ∧ q₂ ≠ 29 ∧ q₂ ≠ 31 ∧
      13 ≤ q₂ ∧ 39 ≤ q₁ * q₂ := by
    intro hq1_3
    have hq₀_eq2 : q₀ = q₂ := (hq1_lt7_imp (by omega)).1
    have hq₂_dvd_all : ∀ r ∈ m₀.primeFactors, q₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro r hr_m₀
      have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
      rcases Finset.mem_erase.mp hr_erase with ⟨_, hr_m⟩
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hr_odd : Odd r := odd_of_dvd_odd_lct (m_odd_lct hodd P) (Nat.dvd_of_mem_primeFactors hr_m)
      have he_r : 1 ≤ P.m.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      have hσ_dvd := hcomp_dvd r hr_m₀
      by_contra hq₂_ndvd
      have hcop2 : Nat.Coprime (σ 1 (r ^ (2 * P.m.factorization r))) (q₂ ^ a₂) :=
        (hq₂_prime.coprime_iff_not_dvd.mpr hq₂_ndvd).symm.pow_right a₂
      have hσ_dvd_q1 : σ 1 (r ^ (2 * P.m.factorization r)) ∣ q₁ ^ a₁ :=
        hcop2.dvd_of_dvd_mul_right hσ_dvd
      obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hσ_dvd_q1
      have hr_ne_3 : r ≠ 3 := by
        intro heq
        subst heq
        have hcop_self := coprime_prime_sigma_one_prime_pow hr_prime (2 * P.m.factorization 3)
        have hc1 : 1 ≤ c := by
          by_contra hc0
          have hcz : c = 0 := by omega
          rw [hcz, pow_zero] at hc_eq
          have hlt := prime_pow_lt_sigma_lct hr_prime (by omega : 1 ≤ 2 * P.m.factorization 3)
          have h1 := Nat.one_le_pow (2 * P.m.factorization 3) 3 hr_prime.pos
          omega
        rw [hq1_3] at hc_eq
        exact hr_prime.not_dvd_one
          (by rw [← hcop_self.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (hc_eq ▸ dvd_pow_self 3 (by omega)))
      rw [hq1_3] at hc_eq
      exact sigma_even_pow_not_pow_fermat_three_five_lct (Or.inl rfl) hr_prime hr_odd hr_ne_3 he_r hc_eq
    have h3_m₀ : 3 ∈ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq1_3 ▸ hq₁_mem_m⟩
    have hq₂_dvd_σ3 : q₂ ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) := hq₂_dvd_all 3 h3_m₀
    have hpow3_mod : 3 ^ (2 * P.m.factorization 3 + 1) % q₂ = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * P.m.factorization 3)
      have hsub : 3 ^ (2 * P.m.factorization 3 + 1) = 2 * σ 1 (3 ^ (2 * P.m.factorization 3)) + 1 := by
        omega
      obtain ⟨t, ht⟩ := hq₂_dvd_σ3
      rw [hsub, ht, show 2 * (q₂ * t) + 1 = 1 + q₂ * (2 * t) by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hq₂_prime.one_lt
    have hne7 : q₂ ≠ 7 := fun h ↦ odd_pow_mod_ne_one_lct.1.1 (P.m.factorization 3) (h ▸ hpow3_mod)
    have hne17 : q₂ ≠ 17 := fun h ↦ odd_pow_mod_ne_one_lct.1.2.1 (P.m.factorization 3) (h ▸ hpow3_mod)
    have hne19 : q₂ ≠ 19 := fun h ↦ odd_pow_mod_ne_one_lct.1.2.2.1 (P.m.factorization 3) (h ▸ hpow3_mod)
    have hne29 : q₂ ≠ 29 := fun h ↦ odd_pow_mod_ne_one_lct.1.2.2.2.1 (P.m.factorization 3) (h ▸ hpow3_mod)
    have hne31 : q₂ ≠ 31 := fun h ↦ odd_pow_mod_ne_one_lct.1.2.2.2.2 (P.m.factorization 3) (h ▸ hpow3_mod)
    have hne11 : q₂ ≠ 11 := by
      intro hq2_11
      have hpf311 : P.index.primeFactors = {3, 11} := by rwa [hq1_3, hq2_11] at hpf_d
      exact omega_two_q1_eq_three_ne_eleven_lct hodd hperf P hα1 hpf311 hq₀_mem hp_dvd
        (hq₀_eq2.trans hq2_11) (fun r hr ↦ hq2_11 ▸ hq₂_dvd_all r hr)
    have h13 : 13 ≤ q₂ := by
      have := Nat.odd_iff.mp hq₂_odd
      have hne9 : q₂ ≠ 9 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      omega
    have h39 : 39 ≤ q₁ * q₂ := by rw [hq1_3]; omega
    exact ⟨hne7, hne11, hne17, hne19, hne29, hne31, h13, h39⟩
  have hq1_5_imp : q₁ = 5 → 31 ≤ q₂ ∧ 155 ≤ q₁ * q₂ := by
    intro hq1_5
    have hq₀_eq2 : q₀ = q₂ := (hq1_lt7_imp (by omega)).1
    have h5_m₀ : 5 ∈ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq1_5 ▸ hq₁_mem_m⟩
    have hσ5_dvd : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ q₁ ^ a₁ * q₂ ^ a₂ := hcomp_dvd 5 h5_m₀
    have hcop5 : Nat.Coprime (σ 1 (5 ^ (2 * P.m.factorization 5))) (q₁ ^ a₁) := by
      rw [hq1_5]
      exact ((coprime_prime_sigma_one_prime_pow (by norm_num : Nat.Prime 5)
        (2 * P.m.factorization 5)).symm).pow_right a₁
    have hσ5_dvd_q2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ q₂ ^ a₂ :=
      hcop5.dvd_of_dvd_mul_left hσ5_dvd
    obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow hq₂_prime).mp hσ5_dvd_q2
    have he5 : 1 ≤ P.m.factorization 5 :=
      ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hm_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors (hq1_5 ▸ hq₁_mem_m))
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at hc_eq
      have hlt := prime_pow_lt_sigma_lct (by norm_num : Nat.Prime 5) (by omega : 1 ≤ 2 * P.m.factorization 5)
      have h1 := Nat.one_le_pow (2 * P.m.factorization 5) 5 (by decide)
      omega
    have hq₂_dvd_σ5 : q₂ ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
      hc_eq ▸ dvd_pow_self q₂ (by omega)
    have hpow5_mod : 5 ^ (2 * P.m.factorization 5 + 1) % q₂ = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 5)
        (2 * P.m.factorization 5)
      have hsub : 5 ^ (2 * P.m.factorization 5 + 1) = 4 * σ 1 (5 ^ (2 * P.m.factorization 5)) + 1 := by
        omega
      obtain ⟨t, ht⟩ := hq₂_dvd_σ5
      rw [hsub, ht, show 4 * (q₂ * t) + 1 = 1 + q₂ * (4 * t) by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hq₂_prime.one_lt
    have hne7 : q₂ ≠ 7 := fun h ↦ odd_pow_mod_ne_one_lct.2.1 (P.m.factorization 5) (h ▸ hpow5_mod)
    have hne13 : q₂ ≠ 13 := fun h ↦ odd_pow_mod_ne_one_lct.2.2.1 (P.m.factorization 5) (h ▸ hpow5_mod)
    have hne17 : q₂ ≠ 17 := fun h ↦ odd_pow_mod_ne_one_lct.2.2.2.1 (P.m.factorization 5) (h ▸ hpow5_mod)
    have hne23 : q₂ ≠ 23 := fun h ↦ odd_pow_mod_ne_one_lct.2.2.2.2.1 (P.m.factorization 5) (h ▸ hpow5_mod)
    have hne29 : q₂ ≠ 29 := fun h ↦ odd_pow_mod_ne_one_lct.2.2.2.2.2 (P.m.factorization 5) (h ▸ hpow5_mod)
    have hne11 : q₂ ≠ 11 := fun h ↦
      (sigma_five_even_not_pow_eleven_or_nineteen_lct he5).1 (h ▸ hc_eq)
    have hne19 : q₂ ≠ 19 := fun h ↦
      (sigma_five_even_not_pow_eleven_or_nineteen_lct he5).2 (h ▸ hc_eq)
    have h31 : 31 ≤ q₂ := by
      have := Nat.odd_iff.mp hq₂_odd
      have hne9 : q₂ ≠ 9 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      have hne15 : q₂ ≠ 15 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      have hne21 : q₂ ≠ 21 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      have hne25 : q₂ ≠ 25 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      have hne27 : q₂ ≠ 27 := fun h ↦ by rw [h] at hq₂_prime; exact absurd hq₂_prime (by decide)
      omega
    have h155 : 155 ≤ q₁ * q₂ := by rw [hq1_5]; omega
    exact ⟨h31, h155⟩
  have h35 : 35 ≤ q₁ * q₂ := by
    by_cases hq1_3 : q₁ = 3
    · exact le_trans (by decide : 35 ≤ 39) (hq1_3_imp hq1_3).2.2.2.2.2.2.2
    · by_cases hq1_5 : q₁ = 5
      · exact le_trans (by decide : 35 ≤ 155) (hq1_5_imp hq1_5).2
      · have hq₁_ge7 : 7 ≤ q₁ := by
          have := Nat.odd_iff.mp hq₁_odd
          omega
        have hq₂_ge9 : 9 ≤ q₂ := by
          have := Nat.odd_iff.mp hq₂_odd
          omega
        calc 35 ≤ 7 * 9 := by decide
          _ ≤ q₁ * q₂ := Nat.mul_le_mul hq₁_ge7 hq₂_ge9
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hv2_mod8 : P.v ^ 2 % 8 = 1 := by
    have hv_mod := Nat.odd_iff.mp hv_odd
    set t : ℕ := P.v % 8
    have ht_lt : t < 8 := Nat.mod_lt P.v (by decide)
    rw [sq, Nat.mul_mod]
    have ht_cases : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by omega
    rcases ht_cases with ht | ht | ht | ht <;> change (t * t) % 8 = 1 <;> rw [ht]
  have hp_mod8_of_s : ∀ s : ℕ, Odd s → P.s = s → (P.p % 8 = 1 ↔ s % 4 = 1) := by
    intro s hs_odd hs_eq
    have hp1_mod8 : (P.p + 1) % 8 = (2 * s) % 8 := by
      rw [hp1_eq, hs_eq, mul_assoc, Nat.mul_mod 2, Nat.mul_mod s, hv2_mod8, mul_one,
        Nat.mod_mod, ← Nat.mul_mod]
    have hs_mod := Nat.odd_iff.mp hs_odd
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    have hs8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    have hp8 : P.p % 8 = 1 ∨ P.p % 8 = 5 := by have := P.hp4; omega
    rcases hs8 with h | h | h | h <;> rw [Nat.mul_mod, h] at hp1_mod8 <;> omega
  have hmod_congr :
      (P.s = q₁ → (P.p % 8 = 1 ↔ q₁ % 4 = 1) ∧ (q₁ = 3 → P.p % 24 = 5)) ∧
      (P.s = q₂ → (P.p % 8 = 1 ↔ q₂ % 4 = 1)) ∧
      (P.s = q₁ * q₂ → (P.p % 8 = 1 ↔ q₁ % 4 = q₂ % 4)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hsq1
      refine ⟨hp_mod8_of_s q₁ hq₁_odd hsq1, fun hq1_3 ↦ ?_⟩
      have hv2_mod4 : P.v ^ 2 % 4 = 1 := by omega
      have hp1_mod24 : (P.p + 1) % 24 = 6 := by
        rw [hp1_eq, hsq1, hq1_3]
        obtain ⟨k, hk⟩ : ∃ k : ℕ, P.v ^ 2 = 4 * k + 1 := ⟨P.v ^ 2 / 4, by omega⟩
        rw [hk, show 2 * 3 * (4 * k + 1) = 6 + 24 * k by ring, Nat.add_mul_mod_self_left]
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      omega
    · intro hsq2
      exact hp_mod8_of_s q₂ hq₂_odd hsq2
    · intro hsq12
      have hiff := hp_mod8_of_s (q₁ * q₂) (hq₁_odd.mul hq₂_odd) hsq12
      have hq1_4 : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by have := Nat.odd_iff.mp hq₁_odd; omega
      have hq2_4 : q₂ % 4 = 1 ∨ q₂ % 4 = 3 := by have := Nat.odd_iff.mp hq₂_odd; omega
      have hprod_iff : (q₁ * q₂) % 4 = 1 ↔ q₁ % 4 = q₂ % 4 := by
        rw [Nat.mul_mod]
        rcases hq1_4 with h1 | h1 <;> rcases hq2_4 with h2 | h2 <;> rw [h1, h2] <;> decide
      exact hiff.trans hprod_iff
  exact ⟨hpart1, q₁, q₂, hpf_d, hq₁_lt_q₂, h35, q₀, hq₀_mem, hp_dvd,
    hq₀_eq1_imp, hq1_lt7_imp, hq1_3_imp, hq1_5_imp, hmod_congr⟩

/-- **[Bloc 1 — Thm 2]** Structure renforcée de l'intersection `ω(d) = 2 ∧ g = 1` :
restriction de `P.s ∈ {1, q₁, q₂}`, borne `b ≤ 2 * e₀` sur le composant de `q_other`,
spécialisation `q₀ = q₁ → 2 ≤ e₀ ∧ q₂ ^ (2 * e₂) < q₁ ^ (2 * e₀)`,
`e₀ = 1 → q₀ = q₂`, et `P.s = q₂ → q₀ = q₁ ∧ 2 ≤ e₀ ∧ q₂ * P.v ^ 2 < q₁ ^ (2 * e₀)`. -/
theorem alpha_one_omega_two_cofactor_one_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    ∃ q₁ q₂ : ℕ,
      P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧
      (P.s = 1 ∨ (P.s = q₁ ∧ q₀ = q₂) ∨ (P.s = q₂ ∧ q₀ = q₁)) ∧
      let q_other := if q₀ = q₁ then q₂ else q₁
      let m₀ := nonGeneratorPart P q₀
      let e₀ := P.m.factorization q₀
      q_other ∈ m₀.primeFactors ∧
      (∃ b : ℕ, σ 1 (q_other ^ (2 * m₀.factorization q_other)) = q₀ ^ b ∧
        1 ≤ b ∧ b ≤ 2 * e₀) ∧
      (q₀ = q₁ →
        2 ≤ e₀ ∧
        (∃ b : ℕ, σ 1 (q₂ ^ (2 * m₀.factorization q₂)) = q₁ ^ b ∧
          Odd b ∧ 3 ≤ b ∧ b ≤ 2 * e₀) ∧
        q₂ ^ (2 * m₀.factorization q₂) < q₁ ^ (2 * e₀)) ∧
      (e₀ = 1 → q₀ = q₂) ∧
      (P.s = q₂ → q₀ = q₁ ∧ 2 ≤ e₀ ∧ q₂ * P.v ^ 2 < q₁ ^ (2 * e₀)) := by
  have hm_pos := m_pos_lct P
  have hd_pos := index_pos_lct P
  have hcls := alpha_one_omega_index_eq_two_classification n hodd hperf P hα1 hω2
  have hp_lt : P.p < P.m := hcls.1.1
  have htight := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  obtain ⟨q₁, q₂, hq_info, q₀', hq₀'_mem, hp_dvd', hq₀'_cases, _, _, _, _, _, _, hs_disj,
    _, _, _, _, hg1_imp⟩ := hcls.2
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_eq : q₀' = q₀ := (huniq q₀' hq₀'_mem hp_dvd').trans (huniq q₀ hq₀ hp_dvd).symm
  have hq₀_cases : q₀ = q₁ ∨ q₀ = q₂ := by rwa [hq₀_eq] at hq₀'_cases
  have hg1_imp' : eulerGeneratorCofactor P q₀ = 1 →
      P.s ≠ q₁ * q₂ ∧ ¬ (q₀ ∣ P.s) ∧ (P.s = q₁ → q₀ = q₂) ∧ (P.s = q₂ → q₀ = q₁) := by
    rwa [hq₀_eq] at hg1_imp
  obtain ⟨hq₁_prime, hq₂_prime, _, _, hq₁_lt_q₂, _, hq₂_ge7, _, _, hpf_d, _, hd_fac, _, _⟩ := hq_info
  obtain ⟨hg_ne12, _, hg_sq1, hg_sq2⟩ := hg1_imp' hg1
  have hs_cases : P.s = 1 ∨ (P.s = q₁ ∧ q₀ = q₂) ∨ (P.s = q₂ ∧ q₀ = q₁) := by
    rcases hs_disj with hs1 | hsq1 | hsq2 | hsq12
    · exact Or.inl hs1
    · exact Or.inr (Or.inl ⟨hsq1, hg_sq1 hsq1⟩)
    · exact Or.inr (Or.inr ⟨hsq2, hg_sq2 hsq2⟩)
    · exact absurd hsq12 hg_ne12
  set q_other := if q₀ = q₁ then q₂ else q₁
  set m₀ := nonGeneratorPart P q₀
  set e₀ := P.m.factorization q₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_other_prime : q_other.Prime := by
    dsimp only [q_other]
    split_ifs <;> assumption
  have hq_other_ne : q_other ≠ q₀ := by
    dsimp only [q_other]
    split_ifs with h
    · omega
    · exact fun heq ↦ h heq.symm
  have hq_other_mem_d : q_other ∈ P.index.primeFactors := by
    rw [hpf_d, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [q_other]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_fact : ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q :=
    hm₀_spec.2.2.2.2.2.2.1
  have hq_other_m₀ : q_other ∈ m₀.primeFactors := by
    rw [hm₀_pf]
    refine Finset.mem_erase.mpr ⟨hq_other_ne, Nat.mem_primeFactors.mpr ⟨hq_other_prime, ?_, hm_pos.ne'⟩⟩
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact hq_other_prime.dvd_of_dvd_pow
      (dvd_trans (Nat.dvd_of_mem_primeFactors hq_other_mem_d) hd_dvd_m2)
  have hd_fact_q₀ : P.index.factorization q₀ = 2 * e₀ := by
    have hns : ¬ (q₀ ∣ P.s) := hlg.2.1.2.2.2.1
    have he₀_u : e₀ = P.u.factorization q₀ := hlg.2.1.2.2.2.2.2.2.1
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_eq_zero_of_not_dvd hns, zero_add, Nat.factorization_pow,
      smul_apply, smul_eq_mul, ← he₀_u]
  have hd_eq_other : P.index = q₀ ^ (2 * e₀) * q_other ^ P.index.factorization q_other := by
    rcases hq₀_cases with h1 | h2
    · have ho : q_other = q₂ := by dsimp only [q_other]; simp [h1]
      rw [h1, ho, ← hd_fact_q₀, h1]
      exact hd_fac
    · have ho : q_other = q₁ := by dsimp only [q_other]; simp [h2, hq₁_lt_q₂.ne.symm]
      rw [h2, ho, ← hd_fact_q₀, h2, mul_comm]
      exact hd_fac
  have hb_other : ∃ b : ℕ, σ 1 (q_other ^ (2 * m₀.factorization q_other)) = q₀ ^ b ∧
      1 ≤ b ∧ b ≤ 2 * e₀ := by
    have hq_other_m : q_other ∈ P.m.primeFactors := (Finset.mem_erase.mp (hm₀_pf ▸ hq_other_m₀)).2
    have hndvd : ¬ (P.p ∣ σ 1 (q_other ^ (2 * P.m.factorization q_other))) := fun h ↦
      hq_other_ne ((huniq q_other hq_other_m h).trans (huniq q₀ hq₀ hp_dvd).symm)
    have hdvd_d : σ 1 (q_other ^ (2 * m₀.factorization q_other)) ∣ P.index := by
      rw [hm₀_fact q_other hq_other_m₀]
      exact ((radical_sigma_component_dvd_index n P q_other hq_other_m).2 hndvd).1
    rw [hd_eq_other] at hdvd_d
    have hcop : Nat.Coprime (σ 1 (q_other ^ (2 * m₀.factorization q_other)))
        (q_other ^ P.index.factorization q_other) :=
      ((coprime_prime_sigma_one_prime_pow hq_other_prime _).symm).pow_right _
    have hdvd_q₀ : σ 1 (q_other ^ (2 * m₀.factorization q_other)) ∣ q₀ ^ (2 * e₀) :=
      hcop.dvd_of_dvd_mul_right hdvd_d
    obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hq₀_prime).mp hdvd_q₀
    have he_other : 1 ≤ m₀.factorization q_other :=
      (hq_other_prime.dvd_iff_one_le_factorization hm₀_spec.1.ne').mp
        (Nat.dvd_of_mem_primeFactors hq_other_m₀)
    have hb1 : 1 ≤ b := by
      by_contra hb0
      have hbz : b = 0 := by omega
      rw [hbz, pow_zero] at hb_eq
      have hlt := prime_pow_lt_sigma_lct hq_other_prime (by omega : 1 ≤ 2 * m₀.factorization q_other)
      have h1 := Nat.one_le_pow (2 * m₀.factorization q_other) q_other hq_other_prime.pos
      omega
    exact ⟨b, hb_eq, hb1, hb_le⟩
  have hq01_imp : q₀ = q₁ →
      2 ≤ e₀ ∧
      (∃ b : ℕ, σ 1 (q₂ ^ (2 * m₀.factorization q₂)) = q₁ ^ b ∧
        Odd b ∧ 3 ≤ b ∧ b ≤ 2 * e₀) ∧
      q₂ ^ (2 * m₀.factorization q₂) < q₁ ^ (2 * e₀) := by
    intro hq01
    have ho : q_other = q₂ := by dsimp only [q_other]; simp [hq01]
    obtain ⟨b, hb_eq, hb1, hb_le⟩ := hb_other
    rw [ho, hq01] at hb_eq
    have hq₂_m₀ : q₂ ∈ m₀.primeFactors := ho ▸ hq_other_m₀
    have he₂ : 1 ≤ m₀.factorization q₂ :=
      (hq₂_prime.dvd_iff_one_le_factorization hm₀_spec.1.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m₀)
    have hb_odd : Odd b := by
      by_contra hb_not
      rcases Nat.not_odd_iff_even.mp hb_not with ⟨t, ht⟩
      have hsq : σ 1 (q₂ ^ (2 * m₀.factorization q₂)) = (q₁ ^ t) ^ 2 := by
        rw [hb_eq, ht, show t + t = 2 * t by ring, mul_comm 2 t, pow_mul]
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq₂_prime (by omega : 5 ≤ q₂)
        ⟨m₀.factorization q₂, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsq)
    have hb_ge3 : 3 ≤ b := by
      by_contra hlt3
      have hb_eq1 : b = 1 := by rcases hb_odd with ⟨u, hu⟩; omega
      rw [hb_eq1, pow_one] at hb_eq
      have hlt_σ := prime_pow_lt_sigma_lct hq₂_prime (by omega : 1 ≤ 2 * m₀.factorization q₂)
      have hq₂_le_pow : q₂ ≤ q₂ ^ (2 * m₀.factorization q₂) := by
        calc q₂ = q₂ ^ 1 := (pow_one q₂).symm
          _ ≤ q₂ ^ (2 * m₀.factorization q₂) := Nat.pow_le_pow_right hq₂_prime.pos (by omega)
      omega
    have he₀_ge2 : 2 ≤ e₀ := by omega
    have hq₂_lt_q₁ : q₂ ^ (2 * m₀.factorization q₂) < q₁ ^ (2 * e₀) := by
      calc q₂ ^ (2 * m₀.factorization q₂) < σ 1 (q₂ ^ (2 * m₀.factorization q₂)) :=
            prime_pow_lt_sigma_lct hq₂_prime (by omega)
        _ = q₁ ^ b := hb_eq
        _ ≤ q₁ ^ (2 * e₀) := Nat.pow_le_pow_right hq₁_prime.pos hb_le
    exact ⟨he₀_ge2, ⟨b, hb_eq, hb_odd, hb_ge3, hb_le⟩, hq₂_lt_q₁⟩
  have he1_imp : e₀ = 1 → q₀ = q₂ := fun he1 ↦ by
    rcases hq₀_cases with h1 | h2
    · exact absurd (hq01_imp h1).1 (by omega)
    · exact h2
  have hsq2_imp : P.s = q₂ → q₀ = q₁ ∧ 2 ≤ e₀ ∧ q₂ * P.v ^ 2 < q₁ ^ (2 * e₀) := by
    intro hsq2
    have hq01 : q₀ = q₁ := hg_sq2 hsq2
    have he₀_ge2 : 2 ≤ e₀ := (hq01_imp hq01).1
    have hp_eq : P.p = σ 1 (q₁ ^ (2 * e₀)) := by
      rw [← hq01]
      exact hlg.1.1
    have hp1_eq : P.p + 1 = 2 * q₂ * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, pow_one, hsq2, sigma_one_apply, P.hp_prime.divisors,
        Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
      exact h
    have hσ_lt_2q : σ 1 (q₁ ^ (2 * e₀)) + 1 < 2 * q₁ ^ (2 * e₀) := by
      have hq1_ge3 : 3 ≤ q₁ := by
        have := hq₁_prime.two_le
        have := Nat.odd_iff.mp (odd_of_dvd_odd_lct (index_odd_lct hodd P)
          (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂})))
        omega
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_prime (2 * e₀)
      have hmul : (q₁ - 1) * (σ 1 (q₁ ^ (2 * e₀)) + 1) < (q₁ - 1) * (2 * q₁ ^ (2 * e₀)) := by
        have hL : (q₁ - 1) * (σ 1 (q₁ ^ (2 * e₀)) + 1) + 1 = q₁ ^ (2 * e₀ + 1) + (q₁ - 1) := by
          calc
            (q₁ - 1) * (σ 1 (q₁ ^ (2 * e₀)) + 1) + 1
              = (1 + (q₁ - 1) * σ 1 (q₁ ^ (2 * e₀))) + (q₁ - 1) := by ring
            _ = q₁ ^ (2 * e₀ + 1) + (q₁ - 1) := by rw [hgeom]
        have hR : (q₁ - 1) * (2 * q₁ ^ (2 * e₀)) + 2 * q₁ ^ (2 * e₀) = 2 * q₁ ^ (2 * e₀ + 1) := by
          have hq1 : (q₁ - 1) + 1 = q₁ := Nat.sub_add_cancel hq₁_prime.one_le
          calc
            (q₁ - 1) * (2 * q₁ ^ (2 * e₀)) + 2 * q₁ ^ (2 * e₀)
              = ((q₁ - 1) + 1) * (2 * q₁ ^ (2 * e₀)) := by ring
            _ = q₁ * (2 * q₁ ^ (2 * e₀)) := by rw [hq1]
            _ = 2 * (q₁ ^ (2 * e₀) * q₁) := by ring
            _ = 2 * q₁ ^ (2 * e₀ + 1) := by rw [← pow_succ]
        have hdiff : q₁ ^ (2 * e₀) * (q₁ - 2) + 2 * q₁ ^ (2 * e₀) = q₁ ^ (2 * e₀ + 1) := by
          have hq2 : (q₁ - 2) + 2 = q₁ := by omega
          calc
            q₁ ^ (2 * e₀) * (q₁ - 2) + 2 * q₁ ^ (2 * e₀) = q₁ ^ (2 * e₀) * ((q₁ - 2) + 2) := by ring
            _ = q₁ ^ (2 * e₀) * q₁ := by rw [hq2]
            _ = q₁ ^ (2 * e₀ + 1) := (pow_succ q₁ (2 * e₀)).symm
        have hge : q₁ ≤ q₁ ^ (2 * e₀) * (q₁ - 2) := by
          calc q₁ = q₁ ^ 1 := (pow_one q₁).symm
            _ ≤ q₁ ^ (2 * e₀) := Nat.pow_le_pow_right hq₁_prime.pos (by omega)
            _ = q₁ ^ (2 * e₀) * 1 := (mul_one _).symm
            _ ≤ q₁ ^ (2 * e₀) * (q₁ - 2) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2lt : 2 * (q₂ * P.v ^ 2) < 2 * q₁ ^ (2 * e₀) := by
      calc
        2 * (q₂ * P.v ^ 2) = 2 * q₂ * P.v ^ 2 := by ring
        _ = P.p + 1 := hp1_eq.symm
        _ = σ 1 (q₁ ^ (2 * e₀)) + 1 := by rw [hp_eq]
        _ < 2 * q₁ ^ (2 * e₀) := hσ_lt_2q
    exact ⟨hq01, he₀_ge2, Nat.lt_of_mul_lt_mul_left h2lt⟩
  exact ⟨q₁, q₂, hpf_d, hq₁_lt_q₂, hs_cases, hq_other_m₀, hb_other, hq01_imp, he1_imp, hsq2_imp⟩

end Strategy.Proofs
