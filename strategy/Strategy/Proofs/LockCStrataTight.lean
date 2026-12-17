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

/-! ### Bloc 2 — Structure serrée de `g = 1` & bornes *abc* / Baker / *N*-termes renforcées -/

private theorem radical_prod_ge_of_subset_avoiding_lct
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (A : Finset ℕ) (p_next : ℕ)
    (hp_next : 1 ≤ p_next)
    (hA_le : ∀ x ∈ A, x ≤ p_next)
    (hcard : A.card + 1 ≤ omega m₀)
    (havoid : ∀ r ∈ m₀.primeFactors, r ∈ A ∨ p_next ≤ r) :
    (∏ x ∈ A, x) * p_next ≤ radical m₀ ∧ radical m₀ ≤ m₀ := by
  have hrad_le_m₀ : radical m₀ ≤ m₀ := Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1
  set S : Finset ℕ := m₀.primeFactors
  change A.card + 1 ≤ S.card at hcard
  have hS_prod : (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) = ∏ r ∈ S, r := by
    have h := Finset.prod_sdiff (Finset.inter_subset_left : S ∩ A ⊆ S) (f := fun x ↦ x)
    rwa [Finset.sdiff_inter_self_left] at h
  have hA_prod : (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) = ∏ x ∈ A, x := by
    have h := Finset.prod_sdiff (Finset.inter_subset_right : S ∩ A ⊆ A) (f := fun x ↦ x)
    rwa [Finset.inter_comm S A, Finset.sdiff_inter_self_left, Finset.inter_comm A S] at h
  have hS_card : (S \ A).card + (S ∩ A).card = S.card := Finset.card_sdiff_add_card_inter S A
  have hA_card : (A \ S).card + (S ∩ A).card = A.card := by
    rw [Finset.inter_comm S A]
    exact Finset.card_sdiff_add_card_inter A S
  have hcard_diff : (A \ S).card + 1 ≤ (S \ A).card := by omega
  have hA_diff_le : ∏ x ∈ A \ S, x ≤ p_next ^ (A \ S).card := by
    calc
      ∏ x ∈ A \ S, x ≤ ∏ _ ∈ A \ S, p_next :=
        Finset.prod_le_prod fun x hx ↦ hA_le x (Finset.mem_sdiff.mp hx).1
      _ = p_next ^ (A \ S).card := Finset.prod_const p_next
  have hS_diff_ge : p_next ^ (S \ A).card ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (S \ A).card = ∏ _ ∈ S \ A, p_next := (Finset.prod_const p_next).symm
      _ ≤ ∏ r ∈ S \ A, r := Finset.prod_le_prod fun r hr ↦ by
        rcases Finset.mem_sdiff.mp hr with ⟨hrS, hrA⟩
        exact (havoid r hrS).resolve_left hrA
  have hpow_le : p_next ^ (A \ S).card * p_next ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (A \ S).card * p_next = p_next ^ ((A \ S).card + 1) := (pow_succ p_next _).symm
      _ ≤ p_next ^ (S \ A).card := Nat.pow_le_pow_right hp_next hcard_diff
      _ ≤ ∏ r ∈ S \ A, r := hS_diff_ge
  have hprod_le : (∏ x ∈ A, x) * p_next ≤ radical m₀ := by
    unfold radical
    change (∏ x ∈ A, x) * p_next ≤ ∏ r ∈ S, r
    rw [← hA_prod, ← hS_prod]
    calc
      (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) * p_next
        = ((∏ x ∈ A \ S, x) * p_next) * (∏ x ∈ S ∩ A, x) := by ring
      _ ≤ (p_next ^ (A \ S).card * p_next) * (∏ x ∈ S ∩ A, x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p_next hA_diff_le)
      _ ≤ (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) :=
          Nat.mul_le_mul_right _ hpow_le
  exact ⟨hprod_le, hrad_le_m₀⟩

private theorem m₀_ge_of_not_three_dvd_lct {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hω : 6 ≤ omega m₀)
    (hprop : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r ∧ r ≠ 3) : 1616615 ≤ m₀ := by
  have hrad := radical_prod_ge_of_subset_avoiding_lct hm₀_pos ({5, 7, 11, 13, 17} : Finset ℕ) 19
    (by decide) (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega)
    (by rw [show ({5, 7, 11, 13, 17} : Finset ℕ).card = 5 by decide]; exact hω)
    (fun r hr ↦ by
      obtain ⟨hr_prime, hr_odd, hr_ne3⟩ := hprop r hr
      have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
      by_cases h19 : 19 ≤ r
      · exact Or.inr h19
      · left
        have hr_cases : r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 ∨ r = 17 := by
          have := Nat.odd_iff.mp hr_odd; omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact absurd hr_prime (by decide)
        · decide
        · decide
        · exact absurd hr_prime (by decide)
        · decide)
  have hprod_eq : (∏ x ∈ ({5, 7, 11, 13, 17} : Finset ℕ), x) * 19 = 1616615 := by decide
  rw [hprod_eq] at hrad
  exact le_trans hrad.1 hrad.2

private theorem m₀_ge_of_not_five_dvd_lct {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hω : 4 ≤ omega m₀)
    (hprop : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r ∧ r ≠ 5) : 3003 ≤ m₀ := by
  have hrad := radical_prod_ge_of_subset_avoiding_lct hm₀_pos ({3, 7, 11} : Finset ℕ) 13
    (by decide) (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega)
    (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω)
    (fun r hr ↦ by
      obtain ⟨hr_prime, hr_odd, hr_ne5⟩ := hprop r hr
      have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
      by_cases h13 : 13 ≤ r
      · exact Or.inr h13
      · left
        have hr_cases : r = 3 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
          have := Nat.odd_iff.mp hr_odd; omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact absurd hr_prime (by decide)
        · decide)
  have hprod_eq : (∏ x ∈ ({3, 7, 11} : Finset ℕ), x) * 13 = 3003 := by decide
  rw [hprod_eq] at hrad
  exact le_trans hrad.1 hrad.2

private theorem radical_m₀_ge_of_not_seven_dvd_lct {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hω : 3 ≤ omega m₀)
    (hprop : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r ∧ r ≠ 7) : 165 ≤ radical m₀ := by
  have hrad := radical_prod_ge_of_subset_avoiding_lct hm₀_pos ({3, 5} : Finset ℕ) 11
    (by decide) (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega)
    (by rw [show ({3, 5} : Finset ℕ).card = 2 by decide]; exact hω)
    (fun r hr ↦ by
      obtain ⟨hr_prime, hr_odd, hr_ne7⟩ := hprop r hr
      have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
      by_cases h11 : 11 ≤ r
      · exact Or.inr h11
      · left
        have hr_cases : r = 3 ∨ r = 5 ∨ r = 9 := by
          have := Nat.odd_iff.mp hr_odd; omega
        rcases hr_cases with rfl | rfl | rfl
        · decide
        · decide
        · exact absurd hr_prime (by decide))
  have hprod_eq : (∏ x ∈ ({3, 5} : Finset ℕ), x) * 11 = 165 := by decide
  rw [hprod_eq] at hrad
  exact hrad.1

private theorem cofactor_one_effective_abc_tight_core_lct (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hp_lt : P.p < P.m) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    let e₀ := P.m.factorization q₀
    (4 ≤ e₀ →
      (q₀ : ℝ) ^ (10 * e₀ - 30) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 ∧
      (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7)) ∧
    (P.s ≤ q₀ → 3 ≤ e₀ →
      (q₀ : ℝ) ^ (46 * e₀ - 127) < K (1 / 24) ^ 48 ∧
      (q₀ : ℝ) ^ 11 < K (1 / 24) ^ 48 ∧
      ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K (1 / 24) ^ 48) ∧
    (P.s = 1 → q₀ % 4 = 1 →
      (q₀ : ℝ) ^ (6 * e₀ - 22) < K (1 / 4) ^ 8 ∧ (5 : ℝ) ^ 26 < K (1 / 4) ^ 8) := by
  intro e₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lct hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_prime.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_prime.one_le
  have hparam := (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hg_eq : ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) = (P.s : ℝ) := by
    rw [hg1, one_pow, one_mul]
  have hstep_pow : ∀ (ε : ℝ) (k : ℕ), 0 < ε → 1 ≤ k →
      ε * (k : ℝ) = 1 →
      (q₀ : ℝ) ^ (2 * k * (2 * e₀ + 1)) <
        K ε ^ (2 * k) * (P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1)) := by
    intro ε k hε hk hεk
    have h1 := (hparam ε hε).1
    rw [hg_eq] at h1
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : k ≠ 0)
    have hL : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ k = (q₀ : ℝ) ^ (2 * k * (2 * e₀ + 1)) := by
      rw [← pow_mul]
      congr 1
      ring
    have h1ε : (1 + ε) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hR : (K ε ^ 2 * (P.s : ℝ) ^ (1 + ε) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε))) ^ k =
        K ε ^ (2 * k) * (P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1)) := by
      rw [mul_pow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((P.s : ℝ) ^ (1 + ε)) k,
        ← Real.rpow_mul (Nat.cast_nonneg P.s),
        ← Real.rpow_natCast ((q₀ : ℝ) ^ _) k,
        ← Real.rpow_mul hq₀_rpos.le,
        h1ε, Real.rpow_natCast, mul_assoc (((2 * e₀ + 6 : ℕ) : ℝ)) (1 + ε) (k : ℝ), h1ε]
      have hexp : ((2 * e₀ + 6 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (((2 * e₀ + 6) * (k + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rwa [hL, hR] at hpow
  have hge4 : 4 ≤ e₀ →
      (q₀ : ℝ) ^ (10 * e₀ - 30) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 ∧
      (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7) := by
    intro he4
    have h6 := hstep_pow (1 / 6) 6 (by norm_num) (by decide) (by norm_num)
    have hL : (q₀ : ℝ) ^ (2 * 6 * (2 * e₀ + 1)) =
        (q₀ : ℝ) ^ (10 * e₀ - 30) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) := by
      rw [← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    rw [hL] at h6
    have hmain : (q₀ : ℝ) ^ (10 * e₀ - 30) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 := by
      have hmul : (q₀ : ℝ) ^ (10 * e₀ - 30) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) <
          (K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) := by
        simpa only [show 2 * 6 = 12 by decide, show 6 + 1 = 7 by decide] using h6
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    refine ⟨hmain, fun he5 ↦ ?_⟩
    have hle : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * e₀ - 30) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hq₀_ge1 (by omega)
    exact lt_of_le_of_lt hle hmain
  have hsq₀ : P.s ≤ q₀ → 3 ≤ e₀ →
      (q₀ : ℝ) ^ (46 * e₀ - 127) < K (1 / 24) ^ 48 ∧
      (q₀ : ℝ) ^ 11 < K (1 / 24) ^ 48 ∧
      ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K (1 / 24) ^ 48 := by
    intro hsq he3
    have h24 := hstep_pow (1 / 24) 24 (by norm_num) (by decide) (by norm_num)
    have hL : (q₀ : ℝ) ^ (2 * 24 * (2 * e₀ + 1)) =
        (q₀ : ℝ) ^ (46 * e₀ - 127) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * 25 + 25) := by
      rw [← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    have hs25 : (P.s : ℝ) ^ 25 ≤ (q₀ : ℝ) ^ 25 :=
      pow_le_pow_left₀ (Nat.cast_nonneg P.s) (Nat.cast_le.mpr hsq) 25
    have hK_nn : (0 : ℝ) ≤ K (1 / 24) ^ 48 := pow_nonneg (hABC (1 / 24) (by norm_num)).1.le 48
    have hR : K (1 / 24) ^ (2 * 24) * (P.s : ℝ) ^ (24 + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (24 + 1)) ≤
        K (1 / 24) ^ 48 * (q₀ : ℝ) ^ ((2 * e₀ + 6) * 25 + 25) := by
      calc
        K (1 / 24) ^ (2 * 24) * (P.s : ℝ) ^ (24 + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (24 + 1))
          ≤ K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 25 * (q₀ : ℝ) ^ ((2 * e₀ + 6) * 25) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs25 hK_nn) (by positivity)
        _ = K (1 / 24) ^ 48 * (q₀ : ℝ) ^ ((2 * e₀ + 6) * 25 + 25) := by
            rw [mul_assoc, ← pow_add, add_comm 25]
    have hcomb := lt_of_lt_of_le h24 hR
    rw [hL] at hcomb
    have hmain : (q₀ : ℝ) ^ (46 * e₀ - 127) < K (1 / 24) ^ 48 :=
      lt_of_mul_lt_mul_right hcomb (by positivity)
    have h11 : (q₀ : ℝ) ^ 11 < K (1 / 24) ^ 48 :=
      lt_of_le_of_lt (pow_le_pow_right₀ hq₀_ge1 (by omega)) hmain
    have h2e : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K (1 / 24) ^ 48 := by
      rw [Nat.cast_pow]
      exact lt_of_le_of_lt (pow_le_pow_right₀ hq₀_ge1 (by omega)) hmain
    exact ⟨hmain, h11, h2e⟩
  have hs1q1 : P.s = 1 → q₀ % 4 = 1 →
      (q₀ : ℝ) ^ (6 * e₀ - 22) < K (1 / 4) ^ 8 ∧ (5 : ℝ) ^ 26 < K (1 / 4) ^ 8 := by
    intro hs1 hq1
    have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
    have he8 : 8 ≤ e₀ := ((hlg.2.2.2.2.1 hs1).2.2.2.2.2.2.2 hq1).2.1
    have hq5 : 5 ≤ q₀ := by omega
    have h4 := hstep_pow (1 / 4) 4 (by norm_num) (by decide) (by norm_num)
    rw [hs1, Nat.cast_one, one_pow, mul_one] at h4
    have hL : (q₀ : ℝ) ^ (2 * 4 * (2 * e₀ + 1)) =
        (q₀ : ℝ) ^ (6 * e₀ - 22) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (4 + 1)) := by
      rw [← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    rw [hL] at h4
    have hmain : (q₀ : ℝ) ^ (6 * e₀ - 22) < K (1 / 4) ^ 8 := by
      have hmul : (q₀ : ℝ) ^ (6 * e₀ - 22) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (4 + 1)) <
          K (1 / 4) ^ 8 * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (4 + 1)) := by
        simpa only [show 2 * 4 = 8 by decide] using h4
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have h5_26 : (5 : ℝ) ^ 26 < K (1 / 4) ^ 8 := by
      have hle : (5 : ℝ) ^ 26 ≤ (q₀ : ℝ) ^ (6 * e₀ - 22) := by
        calc
          (5 : ℝ) ^ 26 ≤ (q₀ : ℝ) ^ 26 :=
            pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr hq5) 26
          _ ≤ (q₀ : ℝ) ^ (6 * e₀ - 22) := pow_le_pow_right₀ hq₀_ge1 (by omega)
      exact lt_of_le_of_lt hle hmain
    exact ⟨hmain, h5_26⟩
  exact ⟨hge4, hsq₀, hs1q1⟩

private theorem cofactor_one_baker_abc_tight_core_lct (hBaker : BakerExplicitABCStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    let e₀ := P.m.factorization q₀
    ∃ C C₁ C₀ : ℝ, 0 < C ∧ 0 < C₁ ∧ 0 < C₀ ∧
      (let B₁ : ℕ := 12 ^ 12
       C₁ = C ^ 12 * (B₁ : ℝ) ^ B₁) ∧
      (let B₀ : ℕ := 46656
       C₀ = C ^ 6 * (B₀ : ℝ) ^ B₀) ∧
      (4 ≤ e₀ →
        (q₀ : ℝ) ^ (10 * e₀ - 30) < C₁ * (P.s : ℝ) ^ 7 ∧
        (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < C₁ * (P.s : ℝ) ^ 7)) ∧
      (5 ≤ e₀ →
        (q₀ : ℝ) ^ (4 * e₀ - 18) < C₀ * (P.s : ℝ) ^ 4 ∧
        ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ ^ 5 * (P.s : ℝ) ^ 20 ∧
        (9 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ * (P.s : ℝ) ^ 4)) := by
  intro e₀
  obtain ⟨C, hC_pos, hBaker_ineq⟩ := hBaker
  obtain ⟨B₁, hB₁_eq⟩ : ∃ B₁ : ℕ, B₁ = 12 ^ 12 := ⟨12 ^ 12, rfl⟩
  obtain ⟨B₀, hB₀_eq⟩ : ∃ B₀ : ℕ, B₀ = 46656 := ⟨46656, rfl⟩
  have hB₁_ge1 : 1 ≤ B₁ := by rw [hB₁_eq]; exact Nat.one_le_pow 12 12 (by decide : 0 < 12)
  have hB₀_ge1 : 1 ≤ B₀ := by rw [hB₀_eq]; decide
  have hB₁_rpos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr hB₁_ge1
  have hB₀_rpos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.mpr hB₀_ge1
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = C ^ 12 * (B₁ : ℝ) ^ B₁ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = C ^ 6 * (B₀ : ℝ) ^ B₀ := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; exact mul_pos (pow_pos hC_pos 12) (pow_pos hB₁_rpos B₁)
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; exact mul_pos (pow_pos hC_pos 6) (pow_pos hB₀_rpos B₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨_, _, _, _, _, _, _, _, ha_pos, hident, _, _, _, _, _, _, _, _⟩ := hstruct
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lct hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_prime.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_prime.one_le
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization (m_pos_lct P).ne').mp
      (Nat.dvd_of_mem_primeFactors hq₀)
  change eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1 + q₀ ^ (2 * e₀ + 1) =
    2 * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.s * P.v ^ 2 at hident
  change 1 ≤ eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1 at ha_pos
  rw [hg1, one_mul] at hident ha_pos
  rw [mul_one] at hident
  set a : ℕ := (q₀ - 1) - 1
  set b : ℕ := q₀ ^ (2 * e₀ + 1)
  set c : ℕ := 2 * (q₀ - 1) * P.s * P.v ^ 2
  have ha_eq : a = q₀ - 2 := by dsimp only [a]; omega
  have hb_pos : 0 < b := pow_pos hq₀_prime.pos (2 * e₀ + 1)
  have hc_pos : 0 < c := by omega
  have hcop : Nat.Coprime a b := by
    have hndvd : ¬ (q₀ ∣ a) := fun h ↦ by
      have := Nat.le_of_dvd ha_pos h
      omega
    exact (hq₀_prime.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (2 * e₀ + 1)
  set R₀ : ℕ := a * q₀ * (q₀ - 1) * P.s * P.v
  have hR₀_pos : 0 < R₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hq₀_prime.pos)
      (by omega)) P.hs_pos) P.hv_pos
  have h2_dvd_q1 : 2 ∣ q₀ - 1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hq₀_odd; omega)
  have hrad_le : radical (a * b * c) ≤ R₀ := by
    refine radical_le_of_primeFactors_dvd hR₀_pos fun r hr ↦ ?_
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ a * b * c := Nat.dvd_of_mem_primeFactors hr
    rcases hr_prime.dvd_mul.mp hr_dvd with hleft | hrc
    · rcases hr_prime.dvd_mul.mp hleft with hra | hrb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hra q₀) (q₀ - 1)) P.s) P.v
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hrb) a) (q₀ - 1)) P.s) P.v
    · rcases hr_prime.dvd_mul.mp hrc with hleft | hrv2
      · rcases hr_prime.dvd_mul.mp hleft with hleft | hrs
        · rcases hr_prime.dvd_mul.mp hleft with hr2 | hrq1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_q1) _) P.s) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 _) P.s) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v
      · exact dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hrv2) _
  have ha_lt_q₀ : a < q₀ := by omega
  have hc_lt_2b : c < 2 * q₀ ^ (2 * e₀ + 1) := by
    have ha_lt_b : a < q₀ ^ (2 * e₀ + 1) := by
      have h1_lt : 1 < q₀ ^ (2 * e₀) := one_lt_pow₀ hq₀_prime.one_lt (by omega)
      calc
        a < q₀ := ha_lt_q₀
        _ ≤ q₀ * q₀ ^ (2 * e₀) := Nat.le_mul_of_pos_right q₀ (by omega)
        _ = q₀ ^ (2 * e₀ + 1) := by rw [pow_succ']
    omega
  have hR₀_sq_lt : R₀ ^ 2 < P.s * q₀ ^ (2 * e₀ + 6) := by
    have h2sq : 2 * R₀ ^ 2 = (a ^ 2 * q₀ ^ 2 * (q₀ - 1) * P.s) * c := by
      dsimp only [R₀, c]
      ring
    have ha2_le : a ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left (le_of_lt ha_lt_q₀) 2
    have hq1_le : q₀ - 1 ≤ q₀ := Nat.sub_le q₀ 1
    have hfac_pos : 0 < a ^ 2 * q₀ ^ 2 * (q₀ - 1) * P.s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos ha_pos 2)
        (pow_pos hq₀_prime.pos 2)) (by omega)) P.hs_pos
    have hpow6 : q₀ ^ 2 * q₀ ^ 2 * q₀ * q₀ ^ (2 * e₀ + 1) = q₀ ^ (2 * e₀ + 6) := by
      rw [← pow_add, ← pow_succ, ← pow_add]
      congr 1
      omega
    have h2lt : 2 * R₀ ^ 2 < 2 * (P.s * q₀ ^ (2 * e₀ + 6)) := by
      calc
        2 * R₀ ^ 2 = (a ^ 2 * q₀ ^ 2 * (q₀ - 1) * P.s) * c := h2sq
        _ < (a ^ 2 * q₀ ^ 2 * (q₀ - 1) * P.s) * (2 * q₀ ^ (2 * e₀ + 1)) :=
            Nat.mul_lt_mul_of_pos_left hc_lt_2b hfac_pos
        _ ≤ (q₀ ^ 2 * q₀ ^ 2 * q₀ * P.s) * (2 * q₀ ^ (2 * e₀ + 1)) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right P.s
                (Nat.mul_le_mul (Nat.mul_le_mul_right (q₀ ^ 2) ha2_le) hq1_le))
        _ = 2 * (P.s * (q₀ ^ 2 * q₀ ^ 2 * q₀ * q₀ ^ (2 * e₀ + 1))) := by ring
        _ = 2 * (P.s * q₀ ^ (2 * e₀ + 6)) := by rw [hpow6]
    omega
  set M : ℕ := a * b * c
  have hrad_le_R₀ : (radical M : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrad_le
  have hR₀_sq_r : (R₀ : ℝ) ^ 2 < (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 6) := by
    have hcast : ((R₀ ^ 2 : ℕ) : ℝ) < ((P.s * q₀ ^ (2 * e₀ + 6) : ℕ) : ℝ) := by
      exact_mod_cast hR₀_sq_lt
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  have hbaker_pow : ∀ (k B : ℕ) (C_k : ℝ), 1 ≤ k → 1 ≤ B →
      ((2 * k : ℝ) ^ (2 * k)) = (B : ℝ) →
      C_k = C ^ (2 * k) * (B : ℝ) ^ B →
      (q₀ : ℝ) ^ (2 * k * (2 * e₀ + 1)) <
        C_k * (P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1)) := by
    intro k B C_k hk hB hBk hCk
    have hk2_pos : 0 < 2 * k := by omega
    have hC_k_pos : 0 < C_k := by
      rw [hCk]
      exact mul_pos (pow_pos hC_pos (2 * k)) (pow_pos (Nat.cast_pos.mpr hB) B)
    have hε : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ) := by positivity
    have hb_step := hBaker_ineq (1 / ((2 * k : ℕ) : ℝ)) hε a b c ha_pos hb_pos hident hcop
    have hinv : (1 / ((2 * k : ℕ) : ℝ)) ^ (-(omega M : ℤ)) = ((2 * k : ℕ) : ℝ) ^ omega M := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
    change (c : ℝ) < C * (1 / ((2 * k : ℕ) : ℝ)) ^ (-(omega M : ℤ)) *
      (radical M : ℝ) ^ (1 + 1 / ((2 * k : ℕ) : ℝ)) at hb_step
    rw [hinv] at hb_step
    have hb_lt : (b : ℝ) < C * ((2 * k : ℕ) : ℝ) ^ omega M *
        (radical M : ℝ) ^ (1 + 1 / ((2 * k : ℕ) : ℝ)) :=
      lt_trans (by exact_mod_cast (by omega : b < c)) hb_step
    have hpow := pow_lt_pow_left₀ hb_lt (Nat.cast_nonneg b) hk2_pos.ne'
    have hB_pow : (((2 * k : ℕ) : ℝ) ^ omega M) ^ (2 * k) = (B : ℝ) ^ omega M := by
      rw [← pow_mul, mul_comm (omega M) (2 * k), pow_mul]
      have hcast : (((2 * k : ℕ) : ℝ) ^ (2 * k)) = ((2 * k : ℝ) ^ (2 * k)) := by
        push_cast; rfl
      rw [hcast, hBk]
    have hrad_pow : ((radical M : ℝ) ^ (1 + 1 / ((2 * k : ℕ) : ℝ))) ^ (2 * k) =
        (radical M : ℝ) ^ (2 * k + 1) := by
      rw [← Real.rpow_natCast ((radical M : ℝ) ^ _) (2 * k),
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk2_pos.ne'
      have hexp : (1 + 1 / ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
        rw [add_mul, one_mul, one_div_mul_cancel h2k_ne]
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hB_omega : (B : ℝ) ^ omega M ≤ (B : ℝ) ^ B * (radical M : ℝ) := by
      have hcast : ((B ^ omega M : ℕ) : ℝ) ≤ ((B ^ B * radical M : ℕ) : ℝ) := by
        exact_mod_cast pow_omega_le_pow_self_mul_radical B M hB
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hb_pow_eq : (b : ℝ) ^ (2 * k) = (q₀ : ℝ) ^ (2 * k * (2 * e₀ + 1)) := by
      dsimp only [b]
      rw [Nat.cast_pow, ← pow_mul, mul_comm (2 * e₀ + 1) (2 * k)]
    have hR₀_pow : (R₀ : ℝ) ^ (2 * k + 2) <
        (P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1)) := by
      have hlt := pow_lt_pow_left₀ hR₀_sq_r (sq_nonneg _) (by omega : k + 1 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul] at hlt
      rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at hlt
    calc
      (q₀ : ℝ) ^ (2 * k * (2 * e₀ + 1)) = (b : ℝ) ^ (2 * k) := hb_pow_eq.symm
      _ < (C * ((2 * k : ℕ) : ℝ) ^ omega M *
            (radical M : ℝ) ^ (1 + 1 / ((2 * k : ℕ) : ℝ))) ^ (2 * k) := hpow
      _ = C ^ (2 * k) * (((2 * k : ℕ) : ℝ) ^ omega M) ^ (2 * k) *
            ((radical M : ℝ) ^ (1 + 1 / ((2 * k : ℕ) : ℝ))) ^ (2 * k) := by rw [mul_pow, mul_pow]
      _ = C ^ (2 * k) * (B : ℝ) ^ omega M * (radical M : ℝ) ^ (2 * k + 1) := by
          rw [hB_pow, hrad_pow]
      _ ≤ C ^ (2 * k) * ((B : ℝ) ^ B * (radical M : ℝ)) * (radical M : ℝ) ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_omega (pow_nonneg hC_pos.le (2 * k))) (by positivity)
      _ = C_k * (radical M : ℝ) ^ (2 * k + 2) := by rw [hCk]; ring
      _ ≤ C_k * (R₀ : ℝ) ^ (2 * k + 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_le_R₀ (2 * k + 2)) hC_k_pos.le
      _ < C_k * ((P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1))) :=
          mul_lt_mul_of_pos_left hR₀_pow hC_k_pos
      _ = C_k * (P.s : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (k + 1)) := by ring
  have h12_eq : ((2 * (6 : ℕ) : ℝ) ^ (2 * 6)) = (B₁ : ℝ) := by
    rw [show (2 * (6 : ℕ) : ℝ) = (12 : ℝ) by norm_num, hB₁_eq, Nat.cast_pow, Nat.cast_ofNat]
  have h6_eq : ((2 * (3 : ℕ) : ℝ) ^ (2 * 3)) = (B₀ : ℝ) := by
    have h6_nat : 6 ^ 6 = 46656 := by decide
    rw [show (2 * (3 : ℕ) : ℝ) = (6 : ℝ) by norm_num, hB₀_eq, ← h6_nat, Nat.cast_pow,
      Nat.cast_ofNat]
  have hge4 : 4 ≤ e₀ →
      (q₀ : ℝ) ^ (10 * e₀ - 30) < C₁ * (P.s : ℝ) ^ 7 ∧
      (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < C₁ * (P.s : ℝ) ^ 7) := by
    intro he4
    have h12 := hbaker_pow 6 B₁ C₁ (by decide) hB₁_ge1 h12_eq hC₁_eq
    have hL : (q₀ : ℝ) ^ (2 * 6 * (2 * e₀ + 1)) =
        (q₀ : ℝ) ^ (10 * e₀ - 30) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) := by
      rw [← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    rw [hL] at h12
    have hmain : (q₀ : ℝ) ^ (10 * e₀ - 30) < C₁ * (P.s : ℝ) ^ 7 := by
      have hmul : (q₀ : ℝ) ^ (10 * e₀ - 30) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) <
          (C₁ * (P.s : ℝ) ^ 7) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (6 + 1)) := by
        simpa only [show 6 + 1 = 7 by decide] using h12
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    refine ⟨hmain, fun he5 ↦ ?_⟩
    have hle : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * e₀ - 30) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hq₀_ge1 (by omega)
    exact lt_of_le_of_lt hle hmain
  have hge5 : 5 ≤ e₀ →
      (q₀ : ℝ) ^ (4 * e₀ - 18) < C₀ * (P.s : ℝ) ^ 4 ∧
      ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ ^ 5 * (P.s : ℝ) ^ 20 ∧
      (9 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ * (P.s : ℝ) ^ 4) := by
    intro he5
    have h6 := hbaker_pow 3 B₀ C₀ (by decide) hB₀_ge1 h6_eq hC₀_eq
    have hL : (q₀ : ℝ) ^ (2 * 3 * (2 * e₀ + 1)) =
        (q₀ : ℝ) ^ (4 * e₀ - 18) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (3 + 1)) := by
      rw [← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    rw [hL] at h6
    have hmain : (q₀ : ℝ) ^ (4 * e₀ - 18) < C₀ * (P.s : ℝ) ^ 4 := by
      have hmul : (q₀ : ℝ) ^ (4 * e₀ - 18) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (3 + 1)) <
          (C₀ * (P.s : ℝ) ^ 4) * (q₀ : ℝ) ^ ((2 * e₀ + 6) * (3 + 1)) := by
        simpa only [show 3 + 1 = 4 by decide] using h6
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have h5th : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ ^ 5 * (P.s : ℝ) ^ 20 := by
      have hpow5 := pow_lt_pow_left₀ hmain (by positivity) (by decide : 5 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul] at hpow5
      have hle : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ ((4 * e₀ - 18) * 5) := by
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ hq₀_ge1 (by omega)
      exact lt_of_le_of_lt hle (by simpa only [show 4 * 5 = 20 by decide] using hpow5)
    refine ⟨hmain, h5th, fun he9 ↦ ?_⟩
    have hle : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ (4 * e₀ - 18) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hq₀_ge1 (by omega)
    exact lt_of_le_of_lt hle hmain
  exact ⟨C, C₁, C₀, hC_pos, hC₁_pos, hC₀_pos, by dsimp only; rw [← hB₁_eq, hC₁_eq],
    by dsimp only; rw [← hB₀_eq, hC₀_eq], hge4, hge5⟩

/-- **[Bloc 2 — Thm 1 (100 % `ℕ`)]** Structure arithmétique et minorations renforcées du régime
charnière `α = 1 ∧ p < m ∧ g = 1` :
- `115831 ≤ P.index`, `115831 * P.p < 2 * P.m ^ 2`, `241 ≤ m₀`, `19538715893697 ≤ n`, `13 ≤ P.p` ;
- encadrements quadratiques/sextiques (`3 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2`, `3 * n < 2 * m₀ ^ 6`,
  et facteur `9` / `27` sous `P.s = 1` + `27 * 10 ^ 1500 < 2 * m₀ ^ 6` sous `OchemRaoLowerBoundStmt`) ;
- congruences exactes en `e₀ = 1` (`15 * radical m₀ ≤ m₀`, `2475 ≤ m₀`, `q₀ % 16 = 15`) et
  `e₀ = 2` (`q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1`, `P.s = 1 → q₀ % 8 = 7`) ;
- relèvements de Kühnel/Sylvester (`¬ (3 ∣ n) → 1616615 ≤ m₀`, `¬ (5 ∣ n) → 3003 ≤ m₀`). -/
theorem alpha_one_cofactor_one_tight_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hp_lt : P.p < P.m) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    let e₀ := P.m.factorization q₀
    let m₀ := nonGeneratorPart P q₀
    (115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧ 241 ≤ m₀ ∧
      19538715893697 ≤ n ∧ 13 ≤ P.p) ∧
    (3 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 ∧ 2 * P.p < 3 * q₀ ^ (2 * e₀) ∧
      3 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 ∧ 3 * n < 2 * m₀ ^ 6) ∧
    (P.s = 1 →
      341 ≤ P.u ∧ 116281 ≤ P.index ∧ 9 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 ∧
      27 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 ∧ 27 * n < 2 * m₀ ^ 6) ∧
    q₀ % (2 * e₀ + 1) ≠ 1 ∧
    (e₀ = 1 →
      q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1 ∧ 15 * radical m₀ ≤ m₀ ∧ 2475 ≤ m₀ ∧
      (P.s = 1 → q₀ % 16 = 15)) ∧
    (e₀ = 2 →
      q₀ % 5 ≠ 1 ∧ (q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1) ∧
      (P.s = 1 → q₀ % 8 = 7)) ∧
    ((¬ (3 ∣ n) → 6 ≤ omega m₀ ∧ 1616615 ≤ m₀) ∧
      (¬ (5 ∣ n) → 4 ≤ omega m₀ ∧ 3003 ≤ m₀)) ∧
    (OchemRaoLowerBoundStmt → P.s = 1 → 27 * 10 ^ 1500 < 2 * m₀ ^ 6) := by
  intro e₀ m₀
  have hm_pos := m_pos_lct P
  have hd_pos := index_pos_lct P
  have hd_odd := index_odd_lct hodd P
  have hm_odd := m_odd_lct hodd P
  have hu_odd := u_odd_lct hodd P
  have hv_odd := v_odd_lct hodd P
  have hs_odd := s_odd_lct hodd P
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lct hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  obtain ⟨⟨hp_eq, hd_eq_σm₀, _, hq₀2e_dvd_σm₀⟩,
    ⟨h2e1_prime, hωd_ge2, hωm₀_ge3, _, _, _, _, _, _, _⟩,
    ⟨_, _, hm₀_odd, _, _, hn_lt_m₀6, _⟩,
    hq4_branch, hs1_full, _, _⟩ := hlg
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, _, hm₀_pf, hm₀_ω_eq, _, _, _, _, hσm₀_lt, _⟩ := hm₀_spec
  have hchar := alpha_one_small_euler_power_characterization n hodd hperf P hα1
  have h2m_le_d : 2 * P.m ≤ P.index := hchar.2.1.mp hp_lt
  have hm_ge : 57915 ≤ P.m := m_ge_57915 n hodd hperf P
  have hd_ge : 115831 ≤ P.index := by
    rcases hd_odd with ⟨u, hu⟩
    have h115830 : 115830 ≤ 2 * u + 1 := by
      rw [← hu]
      exact le_trans (le_trans (by decide : 115830 ≤ 2 * 57915) (Nat.mul_le_mul_left 2 hm_ge))
        h2m_le_d
    have hu_ge : 57915 ≤ u := by
      by_contra hlt
      have hu_le : u ≤ 57914 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
      linarith
    rw [hu]
    linarith
  have hpd_lt : P.p * P.index < 2 * P.m ^ 2 := by
    have h := (sigma_m_sq_lt_two_mul_m_sq n P).2
    rwa [hα1, pow_one] at h
  have h115_lt : 115831 * P.p < 2 * P.m ^ 2 := by
    calc
      115831 * P.p ≤ P.index * P.p := Nat.mul_le_mul_right P.p hd_ge
      _ = P.p * P.index := mul_comm P.index P.p
      _ < 2 * P.m ^ 2 := hpd_lt
  have hm₀_ge241 : 241 ≤ m₀ := by
    have h2m₀2 : 115831 < 2 * m₀ ^ 2 := lt_of_le_of_lt hd_ge (hd_eq_σm₀ ▸ hσm₀_lt)
    by_contra hlt
    have hm₀_le240 : m₀ ≤ 240 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hsq_le : m₀ ^ 2 ≤ 240 ^ 2 := Nat.pow_le_pow_left hm₀_le240 2
    have hle : 2 * m₀ ^ 2 ≤ 115200 := by
      calc 2 * m₀ ^ 2 ≤ 2 * 240 ^ 2 := Nat.mul_le_mul_left 2 hsq_le
        _ = 115200 := by decide
    exact absurd (lt_trans (by decide : 115200 < 115831) h2m₀2) (Nat.not_lt_of_ge hle)
  have hn_ge : 19538715893697 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_19538715893697 n (Nat.lt_of_not_ge hlt) hodd hperf
  have hp_eq' : P.p = σ 1 (q₀ ^ (2 * e₀)) := hp_eq
  have hp_ge13 : 13 ≤ P.p := by
    have hσ_ge : σ 1 (q₀ ^ 2) ≤ σ 1 (q₀ ^ (2 * e₀)) := by
      rw [sigma_one_prime_pow hq₀_prime, sigma_one_prime_pow hq₀_prime]
      exact Finset.sum_le_sum_of_subset
        (Finset.range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he₀_pos) 1))
    have hσ2_eq : σ 1 (q₀ ^ 2) = 1 + q₀ + q₀ ^ 2 := by
      rw [sigma_one_prime_pow hq₀_prime 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hq2_ge9 : 9 ≤ q₀ ^ 2 := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge3 2
    have h13_σ : 13 ≤ σ 1 (q₀ ^ 2) := by
      rw [hσ2_eq]
      exact Nat.add_le_add (Nat.add_le_add (le_refl 1) hq₀_ge3) hq2_ge9
    calc
      13 ≤ σ 1 (q₀ ^ 2) := h13_σ
      _ ≤ σ 1 (q₀ ^ (2 * e₀)) := hσ_ge
      _ = P.p := hp_eq'.symm
  have h3q_lt : 3 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 := by
    set k : ℕ := P.index / q₀ ^ (2 * e₀)
    have hq₀2e_dvd_d : q₀ ^ (2 * e₀) ∣ P.index := hd_eq_σm₀ ▸ hq₀2e_dvd_σm₀
    have hd_eq_mul : P.index = q₀ ^ (2 * e₀) * k := (Nat.mul_div_cancel' hq₀2e_dvd_d).symm
    have hk_odd : Odd k :=
      odd_of_dvd_odd_lct hd_odd ⟨q₀ ^ (2 * e₀), by rw [hd_eq_mul, mul_comm]⟩
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hd_eq_mul
      have hω1 : omega P.index = 1 := by
        unfold omega
        rw [hd_eq_mul, Nat.primeFactors_prime_pow (Nat.mul_ne_zero (by decide) (Nat.ne_of_gt he₀_pos))
          hq₀_prime, Finset.card_singleton]
      exact absurd hω1 (Nat.ne_of_gt hωd_ge2)
    have hk_ge3 : 3 ≤ k := by
      rcases hk_odd with ⟨u, hu⟩
      rcases Nat.eq_zero_or_pos u with rfl | hu_pos
      · exact absurd (by simpa only [mul_zero, zero_add] using hu) hk_ne1
      · rw [hu]
        exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 hu_pos)
    calc
      3 * q₀ ^ (2 * e₀) ≤ k * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ hk_ge3
      _ = P.index := by rw [hd_eq_mul, mul_comm]
      _ = σ 1 (m₀ ^ 2) := hd_eq_σm₀
      _ < 2 * m₀ ^ 2 := hσm₀_lt
  obtain ⟨q', hq'_mem, hp_dvd', huniq, _, h2p_lt_3q', _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq'_eq : q' = q₀ := (huniq q' hq'_mem hp_dvd').trans (huniq q₀ hq₀ hp_dvd).symm
  have h2p_lt_3q : 2 * P.p < 3 * q₀ ^ (2 * e₀) := by rwa [hq'_eq] at h2p_lt_3q'
  have h3pq_lt : 3 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 := by
    have h6 : 6 * P.p * q₀ ^ (2 * e₀) < 4 * m₀ ^ 4 := by
      calc
        6 * P.p * q₀ ^ (2 * e₀) = (2 * P.p) * (3 * q₀ ^ (2 * e₀)) := by ring
        _ < (3 * q₀ ^ (2 * e₀)) * (3 * q₀ ^ (2 * e₀)) :=
            Nat.mul_lt_mul_of_pos_right h2p_lt_3q (by positivity)
        _ < (2 * m₀ ^ 2) * (2 * m₀ ^ 2) := Nat.mul_lt_mul'' h3q_lt h3q_lt
        _ = 4 * m₀ ^ 4 := by ring
    have h2lt : 2 * (3 * P.p * q₀ ^ (2 * e₀)) < 2 * (2 * m₀ ^ 4) := by linarith [h6]
    exact Nat.lt_of_mul_lt_mul_left h2lt
  have hn_split : n = P.p * q₀ ^ (2 * e₀) * m₀ ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * q₀ ^ (2 * e₀) * m₀ ^ 2
    rw [hα1, pow_one, ← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
    ring
  have h3n_lt : 3 * n < 2 * m₀ ^ 6 := by
    calc
      3 * n = 3 * (P.p * q₀ ^ (2 * e₀) * m₀ ^ 2) := by conv_lhs => rw [hn_split]
      _ = (3 * P.p * q₀ ^ (2 * e₀)) * m₀ ^ 2 := by ring
      _ < (2 * m₀ ^ 4) * m₀ ^ 2 := Nat.mul_lt_mul_of_pos_right h3pq_lt (pow_pos hm₀_pos 2)
      _ = 2 * m₀ ^ 6 := by ring
  have hs1_part : P.s = 1 →
      341 ≤ P.u ∧ 116281 ≤ P.index ∧ 9 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 ∧
      27 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 ∧ 27 * n < 2 * m₀ ^ 6 := by
    intro hs1
    have hd_u2 : P.index = P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      rw [hs1, one_mul]
    have hu_ge341 : 341 ≤ P.u := by
      have h115 : 115831 ≤ P.u ^ 2 := hd_u2 ▸ hd_ge
      by_contra hlt
      rcases hu_odd with ⟨t, ht⟩
      have ht_le : t ≤ 169 := by
        have hlt341 : 2 * t + 1 < 341 := ht ▸ Nat.lt_of_not_ge hlt
        linarith
      have hu_le339 : P.u ≤ 339 := by rw [ht]; linarith
      have hsq_le : P.u ^ 2 ≤ 114921 := by
        calc P.u ^ 2 ≤ 339 ^ 2 := Nat.pow_le_pow_left hu_le339 2
          _ = 114921 := by decide
      exact absurd (lt_of_lt_of_le (by decide : 114921 < 115831) h115) (Nat.not_lt_of_ge hsq_le)
    have hd_ge116 : 116281 ≤ P.index := by
      rw [hd_u2]
      calc 116281 = 341 ^ 2 := by decide
        _ ≤ P.u ^ 2 := Nat.pow_le_pow_left hu_ge341 2
    have h3qe_le_u : 3 * q₀ ^ e₀ ≤ P.u := (hs1_full hs1).2.2.2.2.2.2.1
    have h9q_lt : 9 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 := by
      have hsq : 9 * q₀ ^ (2 * e₀) ≤ P.index := by
        calc
          9 * q₀ ^ (2 * e₀) = (3 * q₀ ^ e₀) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm e₀ 2]
            ring
          _ ≤ P.u ^ 2 := Nat.pow_le_pow_left h3qe_le_u 2
          _ = P.index := hd_u2.symm
      exact lt_of_le_of_lt hsq (hd_eq_σm₀ ▸ hσm₀_lt)
    have h27pq_lt : 27 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 := by
      have h54 : 54 * P.p * q₀ ^ (2 * e₀) < 4 * m₀ ^ 4 := by
        calc
          54 * P.p * q₀ ^ (2 * e₀) = (2 * P.p) * (27 * q₀ ^ (2 * e₀)) := by ring
          _ < (3 * q₀ ^ (2 * e₀)) * (27 * q₀ ^ (2 * e₀)) :=
              Nat.mul_lt_mul_of_pos_right h2p_lt_3q (by positivity)
          _ = (9 * q₀ ^ (2 * e₀)) * (9 * q₀ ^ (2 * e₀)) := by ring
          _ < (2 * m₀ ^ 2) * (2 * m₀ ^ 2) := Nat.mul_lt_mul'' h9q_lt h9q_lt
          _ = 4 * m₀ ^ 4 := by ring
      have h2lt : 2 * (27 * P.p * q₀ ^ (2 * e₀)) < 2 * (2 * m₀ ^ 4) := by linarith [h54]
      exact Nat.lt_of_mul_lt_mul_left h2lt
    have h27n_lt : 27 * n < 2 * m₀ ^ 6 := by
      calc
        27 * n = 27 * (P.p * q₀ ^ (2 * e₀) * m₀ ^ 2) := by conv_lhs => rw [hn_split]
        _ = (27 * P.p * q₀ ^ (2 * e₀)) * m₀ ^ 2 := by ring
        _ < (2 * m₀ ^ 4) * m₀ ^ 2 := Nat.mul_lt_mul_of_pos_right h27pq_lt (pow_pos hm₀_pos 2)
        _ = 2 * m₀ ^ 6 := by ring
    exact ⟨hu_ge341, hd_ge116, h9q_lt, h27pq_lt, h27n_lt⟩
  have hmod_ne1 : q₀ % (2 * e₀ + 1) ≠ 1 :=
    sigma_prime_pow_not_prime_of_mod_dvd_lct hq₀_prime hq₀_ge3 he₀_pos h2e1_prime
      (hp_eq ▸ P.hp_prime)
  have hm₀_pf_odd_prime : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ r ∣ n := by
    intro r hr
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (hm₀_pf ▸ hr)).2
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_m) (by decide)) _
    have hr_odd : Odd r := odd_of_dvd_odd_lct hodd hr_dvd_n
    have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
    exact ⟨hr_prime, hr_odd, hr_ge3, hr_dvd_n⟩
  have hnot3_part : ¬ (3 ∣ n) → 6 ≤ omega m₀ ∧ 1616615 ≤ m₀ := by
    intro hnot3
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf hnot3
    have hω_rel : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hωm_ge7 : 7 ≤ omega P.m :=
      Nat.le_of_add_le_add_right (show 7 + 1 ≤ omega P.m + 1 from hω_rel ▸ hω8)
    have hωm₀_ge6 : 6 ≤ omega m₀ := by
      rw [hm₀_ω_eq]
      exact Nat.le_sub_of_add_le hωm_ge7
    exact ⟨hωm₀_ge6, m₀_ge_of_not_three_dvd_lct hm₀_pos hωm₀_ge6 fun r hr ↦ by
      obtain ⟨hr_prime, hr_odd, _, hr_dvd_n⟩ := hm₀_pf_odd_prime r hr
      exact ⟨hr_prime, hr_odd, fun h ↦ hnot3 (h ▸ hr_dvd_n)⟩⟩
  have hnot5_part : ¬ (5 ∣ n) → 4 ≤ omega m₀ ∧ 3003 ≤ m₀ := by
    intro hnot5
    have hω6 : 6 ≤ omega n := six_le_omega_of_not_five_dvd n hodd hperf hnot5
    have hω_rel : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hωm_ge5 : 5 ≤ omega P.m :=
      Nat.le_of_add_le_add_right (show 5 + 1 ≤ omega P.m + 1 from hω_rel ▸ hω6)
    have hωm₀_ge4 : 4 ≤ omega m₀ := by
      rw [hm₀_ω_eq]
      exact Nat.le_sub_of_add_le hωm_ge5
    exact ⟨hωm₀_ge4, m₀_ge_of_not_five_dvd_lct hm₀_pos hωm₀_ge4 fun r hr ↦ by
      obtain ⟨hr_prime, hr_odd, _, hr_dvd_n⟩ := hm₀_pf_odd_prime r hr
      exact ⟨hr_prime, hr_odd, fun h ↦ hnot5 (h ▸ hr_dvd_n)⟩⟩
  have he1_part : e₀ = 1 →
      q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1 ∧ 15 * radical m₀ ≤ m₀ ∧ 2475 ≤ m₀ ∧
      (P.s = 1 → q₀ % 16 = 15) := by
    intro he1
    have hq4 : q₀ % 4 = 3 := by
      rcases hq₀_odd with ⟨k, hk⟩
      have hq4_eq : q₀ % 4 = (2 * (k % 2) + 1) % 4 := by
        rw [hk, show 2 * k + 1 = 4 * (k / 2) + (2 * (k % 2) + 1) by
          have := Nat.div_add_mod k 2; linarith, Nat.mul_add_mod]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · exfalso
        have hq1 : q₀ % 4 = 1 := by rw [hq4_eq, hk0]
        have h2 := (hq4_branch hq1).2.1
        change 2 ≤ e₀ at h2
        rw [he1] at h2
        exact absurd h2 (by decide)
      · rw [hq4_eq, hk1]
    have hq3 : q₀ % 3 ≠ 1 := by
      have h2e1 : 2 * e₀ + 1 = 3 := by rw [he1]
      rwa [← h2e1]
    have h15_rad : 15 * radical m₀ ≤ m₀ := by
      have hm_eq : m₀ * q₀ = P.m := by
        have hmul' : m₀ * q₀ ^ e₀ = P.m := hm₀_mul
        simpa only [he1, pow_one] using hmul'
      have hrad_m_eq : radical P.m = q₀ * radical m₀ := by
        unfold radical
        rw [show m₀.primeFactors = P.m.primeFactors.erase q₀ from hm₀_pf]
        exact (Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q) hq₀).symm
      have h15_m := (fifteen_mul_radical_m_le n hodd hperf P).1
      rw [hrad_m_eq, ← hm_eq] at h15_m
      have hmul_le : (15 * radical m₀) * q₀ ≤ m₀ * q₀ := by
        calc (15 * radical m₀) * q₀ = 15 * (q₀ * radical m₀) := by ring
          _ ≤ m₀ * q₀ := h15_m
      exact Nat.le_of_mul_le_mul_right hmul_le hq₀_prime.pos
    have hm₀_ge2475 : 2475 ≤ m₀ := by
      by_cases hnot3 : ¬ (3 ∣ n)
      · exact le_trans (by decide : 2475 ≤ 1616615) (hnot3_part hnot3).2
      · by_cases hnot5 : ¬ (5 ∣ n)
        · exact le_trans (by decide : 2475 ≤ 3003) (hnot5_part hnot5).2
        · have h3_dvd : 3 ∣ n := not_not.mp hnot3
          have h5_dvd : 5 ∣ n := not_not.mp hnot5
          have hnot7 : ¬ (7 ∣ n) := by
            intro h7_dvd
            have h15_dvd : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd h5_dvd
            have h105_dvd : 105 ∣ n :=
              (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7_dvd
            exact sylvester_not_dvd_105 n hodd hperf h105_dvd
          have hrad165 : 165 ≤ radical m₀ :=
            radical_m₀_ge_of_not_seven_dvd_lct hm₀_pos hωm₀_ge3 fun r hr ↦ by
              obtain ⟨hr_prime, hr_odd, _, hr_dvd_n⟩ := hm₀_pf_odd_prime r hr
              exact ⟨hr_prime, hr_odd, fun h ↦ hnot7 (h ▸ hr_dvd_n)⟩
          calc
            2475 = 15 * 165 := by decide
            _ ≤ 15 * radical m₀ := Nat.mul_le_mul_left 15 hrad165
            _ ≤ m₀ := h15_rad
    have hs1_q16 : P.s = 1 → q₀ % 16 = 15 := fun hs1 ↦ by
      have hp16 : P.p % 16 = 1 := (hs1_full hs1).1
      have hσ16 : σ 1 (q₀ ^ 2) % 16 = 1 := by
        rw [show (2 : ℕ) = 2 * e₀ by rw [he1], ← hp_eq']
        exact hp16
      exact (sigma_prime_pow_four_and_two_mod_lct hq₀_prime hq₀_odd).1 ⟨hq4, hσ16⟩
    exact ⟨hq4, hq3, h15_rad, hm₀_ge2475, hs1_q16⟩
  have he2_part : e₀ = 2 →
      q₀ % 5 ≠ 1 ∧ (q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1) ∧
      (P.s = 1 → q₀ % 8 = 7) := by
    intro he2
    have hq5 : q₀ % 5 ≠ 1 := by
      have h2e1 : 2 * e₀ + 1 = 5 := by rw [he2]
      rwa [← h2e1]
    have hq4_imp : q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1 := fun hq1 ↦ by
      have hσ8 : σ 1 (q₀ ^ 4) % 8 = 5 :=
        (sigma_prime_pow_four_and_two_mod_lct hq₀_prime hq₀_odd).2.1 hq1
      have hp8 : P.p % 8 = 5 := by
        rw [hp_eq', he2, show 2 * 2 = 4 by decide]
        exact hσ8
      have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
        have h := P.hsigma_p
        rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
          Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
        exact h
      have hv2_mod8 : P.v ^ 2 % 8 = 1 := by
        have hv8 : P.v % 8 = 1 ∨ P.v % 8 = 3 ∨ P.v % 8 = 5 ∨ P.v % 8 = 7 := by
          rcases hv_odd with ⟨k, hk⟩
          have hv8_eq : P.v % 8 = (2 * (k % 4) + 1) % 8 := by
            rw [hk, show 2 * k + 1 = 8 * (k / 4) + (2 * (k % 4) + 1) by
              have := Nat.div_add_mod k 4; linarith, Nat.mul_add_mod]
          have hlt4 : k % 4 < 4 := Nat.mod_lt k (by decide)
          rcases Nat.lt_trichotomy (k % 4) 1 with hk0 | hk1 | hk23
          · left; rw [hv8_eq, Nat.lt_one_iff.mp hk0]
          · right; left; rw [hv8_eq, hk1]
          · rcases Nat.lt_trichotomy (k % 4) 2 with h_abs | hk2 | hk3
            · exact absurd h_abs (Nat.not_lt_of_le hk23)
            · right; right; left; rw [hv8_eq, hk2]
            · right; right; right; rw [hv8_eq, show k % 4 = 3 from
                Nat.le_antisymm (Nat.lt_succ_iff.mp hlt4) hk3]
        rw [sq, Nat.mul_mod]
        rcases hv8 with h | h | h | h <;> rw [h]
      have hp1_mod8 : (P.p + 1) % 8 = (2 * P.s) % 8 := by
        rw [hp1_eq, mul_assoc, Nat.mul_mod 2, Nat.mul_mod P.s, hv2_mod8, mul_one,
          Nat.mod_mod, ← Nat.mul_mod]
      have h2s_mod8 : (2 * P.s) % 8 = 6 := by
        rw [← hp1_mod8, Nat.add_mod, hp8]
      have hdiv_eq : 2 * P.s = 8 * (2 * P.s / 8) + 6 := by
        have := Nat.div_add_mod (2 * P.s) 8
        linarith
      have hs_eq : P.s = 4 * (2 * P.s / 8) + 3 := by linarith
      have hs3 : P.s % 4 = 3 := by
        rw [hs_eq, Nat.mul_add_mod]
      have hs_ne1 : P.s ≠ 1 := fun hs1 ↦ by
        rw [hs1] at hs3
        exact absurd hs3 (by decide)
      exact ⟨hs3, hs_ne1⟩
    have hs1_q8 : P.s = 1 → q₀ % 8 = 7 := fun hs1 ↦ by
      have hp16 : P.p % 16 = 1 := (hs1_full hs1).1
      have hσ16 : σ 1 (q₀ ^ 4) % 16 = 1 := by
        rw [show (4 : ℕ) = 2 * e₀ by rw [he2], ← hp_eq']
        exact hp16
      exact (sigma_prime_pow_four_and_two_mod_lct hq₀_prime hq₀_odd).2.2.2.1 hσ16
    exact ⟨hq5, hq4_imp, hs1_q8⟩
  have hOR_part : OchemRaoLowerBoundStmt → P.s = 1 → 27 * 10 ^ 1500 < 2 * m₀ ^ 6 := by
    intro hOR hs1
    have hn_gt : 10 ^ 1500 < n := (hOR n hodd hperf).1
    have h27n_lt : 27 * n < 2 * m₀ ^ 6 := (hs1_part hs1).2.2.2.2
    calc
      27 * 10 ^ 1500 < 27 * n := Nat.mul_lt_mul_of_pos_left hn_gt (by decide)
      _ < 2 * m₀ ^ 6 := h27n_lt
  exact ⟨⟨hd_ge, h115_lt, hm₀_ge241, hn_ge, hp_ge13⟩,
    ⟨h3q_lt, h2p_lt_3q, h3pq_lt, h3n_lt⟩,
    hs1_part, hmod_ne1, he1_part, he2_part, ⟨hnot3_part, hnot5_part⟩, hOR_part⟩

/-- **[Bloc 2 — Thm 2]** Bornes *abc* effectives, *abc* explicites de Baker (`B₁ = 12 ^ 12`,
`B₀ = 46656`, élimination complète de `G = gcd(q₀ - 2, q₀ ^ (2 * e₀ + 1)) = 1`) et *abc* à `N`
termes (`K 3`) dans le régime charnière `g = 1` (`α = 1`, `P.p < P.m`), avec seuils explicites
`(q₀ ^ (10 * e₀ - 30), q₀ ^ (46 * e₀ - 127), q₀ ^ (6 * e₀ - 22), 5 ^ 26)`. -/
theorem alpha_one_cofactor_one_tight_abc_and_baker_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hp_lt : P.p < P.m) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    let e₀ := P.m.factorization q₀
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (4 ≤ e₀ →
        (q₀ : ℝ) ^ (10 * e₀ - 30) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 ∧
        (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7)) ∧
      (P.s ≤ q₀ → 3 ≤ e₀ →
        (q₀ : ℝ) ^ (46 * e₀ - 127) < K (1 / 24) ^ 48 ∧
        (q₀ : ℝ) ^ 11 < K (1 / 24) ^ 48 ∧
        ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K (1 / 24) ^ 48) ∧
      (P.s = 1 → q₀ % 4 = 1 →
        (q₀ : ℝ) ^ (6 * e₀ - 22) < K (1 / 4) ^ 8 ∧ (5 : ℝ) ^ 26 < K (1 / 4) ^ 8)) ∧
    (BakerExplicitABCStmt →
      ∃ C C₁ C₀ : ℝ, 0 < C ∧ 0 < C₁ ∧ 0 < C₀ ∧
        (let B₁ : ℕ := 12 ^ 12
         C₁ = C ^ 12 * (B₁ : ℝ) ^ B₁) ∧
        (let B₀ : ℕ := 46656
         C₀ = C ^ 6 * (B₀ : ℝ) ^ B₀) ∧
        (4 ≤ e₀ →
          (q₀ : ℝ) ^ (10 * e₀ - 30) < C₁ * (P.s : ℝ) ^ 7 ∧
          (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < C₁ * (P.s : ℝ) ^ 7)) ∧
        (5 ≤ e₀ →
          (q₀ : ℝ) ^ (4 * e₀ - 18) < C₀ * (P.s : ℝ) ^ 4 ∧
          ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ ^ 5 * (P.s : ℝ) ^ 20 ∧
          (9 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ * (P.s : ℝ) ^ 4))) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (4 ≤ e₀ →
        (q₀ : ℝ) ^ (10 * e₀ - 30) < K 3 (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 ∧
        (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K 3 (1 / 6) ^ 12 * (P.s : ℝ) ^ 7)) ∧
      (P.s ≤ q₀ → 3 ≤ e₀ →
        (q₀ : ℝ) ^ (46 * e₀ - 127) < K 3 (1 / 24) ^ 48 ∧
        (q₀ : ℝ) ^ 11 < K 3 (1 / 24) ^ 48 ∧
        ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K 3 (1 / 24) ^ 48) ∧
      (P.s = 1 → q₀ % 4 = 1 →
        (q₀ : ℝ) ^ (6 * e₀ - 22) < K 3 (1 / 4) ^ 8 ∧ (5 : ℝ) ^ 26 < K 3 (1 / 4) ^ 8)) := by
  exact ⟨fun K hABC ↦
      cofactor_one_effective_abc_tight_core_lct K hABC hodd hperf P hα1 hp_lt hq₀ hp_dvd hg1,
    fun hBaker ↦
      cofactor_one_baker_abc_tight_core_lct hBaker hodd hperf P hα1 hq₀ hp_dvd hg1,
    fun K hNT ↦
      cofactor_one_effective_abc_tight_core_lct (K 3)
        (effective_abc_of_nterm_abc K hNT) hodd hperf P hα1 hp_lt hq₀ hp_dvd hg1⟩

private theorem le_pow_self_of_prime_pow_lt_lct {M B : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
    (h : ∀ q ∈ M.primeFactors, q ^ (2 * M.factorization q) < B) :
    M ≤ B ^ B := by
  have hsub : M.primeFactors ⊆ Finset.range B := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hfq : 1 ≤ M.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hM.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq_le : q ≤ q ^ (2 * M.factorization q) := by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * M.factorization q) := Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact Finset.mem_range.mpr (lt_of_le_of_lt hq_le (h q hq))
  have hcard : M.primeFactors.card ≤ B := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    rw [← Nat.support_factorization M]
    exact Nat.prod_factorization_pow_eq_self hM.ne'
  have hprod_le : ∏ q ∈ M.primeFactors, q ^ M.factorization q ≤ ∏ _q ∈ M.primeFactors, B := by
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpow_le : q ^ M.factorization q ≤ q ^ (2 * M.factorization q) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact le_of_lt (lt_of_le_of_lt hpow_le (h q hq))
  calc
    M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := hprod_eq.symm
    _ ≤ ∏ _q ∈ M.primeFactors, B := hprod_le
    _ = B ^ M.primeFactors.card := Finset.prod_const B
    _ ≤ B ^ B := Nat.pow_le_pow_right hB hcard

private theorem omega_two_cofactor_one_ge_three_explicit_bound_lct (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (M₀ B₀ B : ℕ)
    (hM₀_ge2 : 2 ≤ M₀) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀_pos : 1 ≤ B₀) (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB : (B₀ ^ B₀) ^ 6 ≤ B)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1)
    (hcase : 3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)) :
    radical P.index < M₀ ^ 23 ∧ n < B := by
  set e₀ : ℕ := P.m.factorization q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hM₀_ge1 : 1 ≤ M₀ := le_trans (by decide : 1 ≤ 2) hM₀_ge2
  have hM₀_rge1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_ge1
  have htight_w2 := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
  have hp_lt : P.p < P.m := htight_w2.1.1
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have he₀_ge3 : 3 ≤ e₀ := by
    rcases hcase with he3 | ⟨hs1, hq1⟩
    · exact he3
    · have he8 := ((hlg.2.2.2.2.1 hs1).2.2.2.2.2.2.2 hq1).2.1
      exact le_trans (by decide : 3 ≤ 8) he8
  obtain ⟨q₁, q₂, hpf_d, hq₁_lt_q₂, hs_cases, _, _, hq01_imp, _, _⟩ :=
    alpha_one_omega_two_cofactor_one_structure n hodd hperf P hα1 hω2 q₀ hq₀ hp_dvd hg1
  have hq₁_prime : q₁.Prime :=
    Nat.prime_of_mem_primeFactors (by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂})
  have hq₂_prime : q₂.Prime :=
    Nat.prime_of_mem_primeFactors
      (by rw [hpf_d]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_prime.one_le
  have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := Nat.one_le_cast.mpr hq₂_prime.one_le
  have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_prime.pos
  have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_prime.pos
  have hrad_eq : radical P.index = q₁ * q₂ := by
    unfold radical
    rw [hpf_d, Finset.prod_pair hq₁_lt_q₂.ne]
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_fact : ∀ r ∈ m₀.primeFactors, m₀.factorization r = P.m.factorization r :=
    hm₀_spec.2.2.2.2.2.2.1
  have hq₀_lt_of_s_le : P.s ≤ q₀ → q₀ < M₀ ^ 5 := by
    intro hsq₀
    have hq11 := ((cofactor_one_effective_abc_tight_core_lct K hABC hodd hperf P hα1 hp_lt hq₀
      hp_dvd hg1).2.1 hsq₀ he₀_ge3).2.1
    have hK_pow : K (1 / 24) ^ 48 < (M₀ : ℝ) ^ 48 :=
      pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0)
    have hM_pow : (M₀ : ℝ) ^ 48 ≤ ((M₀ ^ 5 : ℕ) : ℝ) ^ 11 := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hM₀_rge1 (by decide)
    have hlt11 : (q₀ : ℝ) ^ 11 < ((M₀ ^ 5 : ℕ) : ℝ) ^ 11 :=
      lt_of_lt_of_le (lt_trans hq11 hK_pow) hM_pow
    exact Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (Nat.cast_nonneg _) hlt11)
  have hq₂_abc_of_q₀_eq1 : q₀ = q₁ → (q₂ : ℝ) ^ 22 < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 := by
    intro hq01
    obtain ⟨_, ⟨b, hb_eq, _, hb_ge3, _⟩, _⟩ := hq01_imp hq01
    have hq₂_mem_d : q₂ ∈ P.index.primeFactors := by
      rw [hpf_d]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hq₂_mem_m : q₂ ∈ P.m.primeFactors := by
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hq₂_prime, hq₂_prime.dvd_of_dvd_pow
          (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_mem_d) hd_dvd_m2), (m_pos_lct P).ne'⟩
    have hq₂_mem_m₀ : q₂ ∈ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq₂_mem_m⟩
    have he₂_pos : 1 ≤ P.m.factorization q₂ :=
      (hq₂_prime.dvd_iff_one_le_factorization (m_pos_lct P).ne').mp
        (Nat.dvd_of_mem_primeFactors hq₂_mem_m)
    have hσ2_eq : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b := by
      rwa [← hm₀_fact q₂ hq₂_mem_m₀]
    have hrad_σ2 : radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤ q₁ := by
      rw [hσ2_eq]
      exact le_trans (radical_pow_le b)
        (Nat.le_of_dvd hq₁_prime.pos (radical_dvd_self hq₁_prime.ne_zero).1)
    have hrad_nat : q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤
        q₂ ^ 2 * q₁ := by
      calc
        q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
          ≤ q₂ * q₂ * q₁ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left q₂ (Nat.sub_le q₂ 1)) hrad_σ2
        _ = q₂ ^ 2 * q₁ := by ring
    have hrad_r :
        ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
          (q₂ : ℝ) ^ 2 * (q₁ : ℝ) := by
      have hcast :
          ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
            ((q₂ ^ 2 * q₁ : ℕ) : ℝ) := by
        exact_mod_cast hrad_nat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have habc := (per_component_abc_bound K hABC n hodd hperf P q₂ hq₂_mem_m (1 / 24)
      (by norm_num)).1
    have hstep : (q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1) <
        K (1 / 24) * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24) := by
      have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
      rw [h25] at habc
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 25 / 24)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK24_pos.le)
    have hpow24 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 24 ≠ 0)
    have hL24 : ((q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1)) ^ 24 =
        (q₂ : ℝ) ^ (48 * P.m.factorization q₂ - 26) * (q₂ : ℝ) ^ 50 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hR24 : (K (1 / 24) * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24)) ^ 24 =
        (K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25) * (q₂ : ℝ) ^ 50 := by
      rw [mul_pow, ← Real.rpow_natCast (((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24)) 24,
        ← Real.rpow_mul (by positivity)]
      have h25 : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
      rw [h25, Real.rpow_natCast, mul_pow, ← pow_mul]
      ring
    rw [hL24, hR24] at hpow24
    have hmain : (q₂ : ℝ) ^ (48 * P.m.factorization q₂ - 26) < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 :=
      lt_of_mul_lt_mul_right hpow24 (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ hq₂_ge1 (by omega)) hmain
  have hrad_lt : radical P.index < M₀ ^ 23 := by
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors := by
      have hd_eq : P.index = σ 1 (m₀ ^ 2) := hlg.1.2.1
      have hq₀_dvd : q₀ ∣ P.index := hd_eq ▸ hlg.1.2.2.1
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀, hq₀_dvd, (index_pos_lct P).ne'⟩
    have hq₀_cases : q₀ = q₁ ∨ q₀ = q₂ := by
      rw [hpf_d, Finset.mem_insert, Finset.mem_singleton] at hq₀_mem_d
      exact hq₀_mem_d
    rcases hs_cases with hs1 | ⟨hsq1, hq02⟩ | ⟨hsq2, hq01⟩
    · rcases hq₀_cases with hq01 | hq02
      · have hsq₀ : P.s ≤ q₀ := by rw [hs1]; exact (Nat.prime_of_mem_primeFactors hq₀).one_le
        have hq₁_lt : q₁ < M₀ ^ 5 := hq01 ▸ hq₀_lt_of_s_le hsq₀
        have hq₂_22 := hq₂_abc_of_q₀_eq1 hq01
        have hq₁_rlt : (q₁ : ℝ) < ((M₀ ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq₁_lt
        have hq₂_bound : (q₂ : ℝ) ^ 22 < ((M₀ ^ 7 : ℕ) : ℝ) ^ 22 := by
          have h1 : K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 <
              (M₀ : ℝ) ^ 24 * ((M₀ ^ 5 : ℕ) : ℝ) ^ 25 :=
            mul_lt_mul' (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 24 ≠ 0)).le
              (pow_lt_pow_left₀ hq₁_rlt hq₁_rpos.le (by decide : 25 ≠ 0))
              (pow_nonneg hq₁_rpos.le 25) (pow_pos (by positivity) 24)
          have h2 : (M₀ : ℝ) ^ 24 * ((M₀ ^ 5 : ℕ) : ℝ) ^ 25 ≤ ((M₀ ^ 7 : ℕ) : ℝ) ^ 22 := by
            rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ hM₀_rge1 (by decide)
          exact lt_of_lt_of_le (lt_trans hq₂_22 h1) h2
        have hq₂_lt : q₂ < M₀ ^ 7 :=
          Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 22 (Nat.cast_nonneg _) hq₂_bound)
        calc
          radical P.index = q₁ * q₂ := hrad_eq
          _ < M₀ ^ 5 * M₀ ^ 7 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
          _ = M₀ ^ 12 := (pow_add M₀ 5 7).symm
          _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
      · have hsq₀ : P.s ≤ q₀ := by rw [hs1]; exact (Nat.prime_of_mem_primeFactors hq₀).one_le
        have hq₂_lt : q₂ < M₀ ^ 5 := hq02 ▸ hq₀_lt_of_s_le hsq₀
        have hq₁_lt : q₁ < M₀ ^ 5 := lt_trans hq₁_lt_q₂ hq₂_lt
        calc
          radical P.index = q₁ * q₂ := hrad_eq
          _ < M₀ ^ 5 * M₀ ^ 5 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
          _ = M₀ ^ 10 := (pow_add M₀ 5 5).symm
          _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
    · have hsq₀ : P.s ≤ q₀ := by rw [hsq1, hq02]; exact le_of_lt hq₁_lt_q₂
      have hq₂_lt : q₂ < M₀ ^ 5 := hq02 ▸ hq₀_lt_of_s_le hsq₀
      have hq₁_lt : q₁ < M₀ ^ 5 := lt_trans hq₁_lt_q₂ hq₂_lt
      calc
        radical P.index = q₁ * q₂ := hrad_eq
        _ < M₀ ^ 5 * M₀ ^ 5 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
        _ = M₀ ^ 10 := (pow_add M₀ 5 5).symm
        _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
    · have hABC_cof :=
        (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
          (1 / 24) (by norm_num)
      have hcof1 := hABC_cof.1
      rw [hg1, one_pow, one_mul, hsq2, hq01] at hcof1
      have hpow24 := pow_lt_pow_left₀ hcof1 (by positivity) (by decide : 24 ≠ 0)
      have he₀_eq1 : P.m.factorization q₁ = e₀ := by rw [← hq01]
      have hL24 : ((q₁ : ℝ) ^ (4 * e₀ + 2)) ^ 24 =
          (q₁ : ℝ) ^ (46 * e₀ - 102) * (q₁ : ℝ) ^ ((2 * e₀ + 6) * 25) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have h125 : (1 + 1 / 24 : ℝ) * (24 : ℕ) = (25 : ℕ) := by norm_num
      have hR24 :
          (K (1 / 24) ^ 2 * (q₂ : ℝ) ^ (1 + 1 / 24 : ℝ) *
            (q₁ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / 24))) ^ 24 =
          K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 * (q₁ : ℝ) ^ ((2 * e₀ + 6) * 25) := by
        rw [mul_pow, mul_pow, ← pow_mul,
          ← Real.rpow_natCast ((q₂ : ℝ) ^ (1 + 1 / 24 : ℝ)) 24,
          ← Real.rpow_mul hq₂_rpos.le, h125, Real.rpow_natCast,
          ← Real.rpow_natCast ((q₁ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / 24))) 24,
          ← Real.rpow_mul hq₁_rpos.le, mul_assoc (((2 * e₀ + 6 : ℕ) : ℝ)) (1 + 1 / 24) (24 : ℕ),
          h125]
        have hexp : ((2 * e₀ + 6 : ℕ) : ℝ) * ((25 : ℕ) : ℝ) =
            (((2 * e₀ + 6) * 25 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [he₀_eq1] at hpow24
      rw [hL24, hR24] at hpow24
      have hq₁_main : (q₁ : ℝ) ^ (46 * e₀ - 102) < K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 :=
        lt_of_mul_lt_mul_right hpow24 (by positivity)
      have hq₁_36 : (q₁ : ℝ) ^ 36 < K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 :=
        lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hq₁_main
      have hq₁_792 : (q₁ : ℝ) ^ 792 < K (1 / 24) ^ 1056 * (q₂ : ℝ) ^ 550 := by
        have hpow22 := pow_lt_pow_left₀ hq₁_36 (by positivity) (by decide : 22 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow22
        simpa only [show 36 * 22 = 792 by decide, show 48 * 22 = 1056 by decide,
          show 25 * 22 = 550 by decide] using hpow22
      have hq₂_22 := hq₂_abc_of_q₀_eq1 hq01
      have hq₂_pow25 : (q₂ : ℝ) ^ 550 < K (1 / 24) ^ 600 * (q₁ : ℝ) ^ 625 := by
        have hpow25 := pow_lt_pow_left₀ hq₂_22 (by positivity) (by decide : 25 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow25
        simpa only [show 22 * 25 = 550 by decide, show 24 * 25 = 600 by decide,
          show 25 * 25 = 625 by decide] using hpow25
      have hq₁_comb : (q₁ : ℝ) ^ 792 < K (1 / 24) ^ 1656 * (q₁ : ℝ) ^ 625 := by
        have hmul := mul_lt_mul_of_pos_left hq₂_pow25 (pow_pos hK24_pos 1056)
        have hlt := lt_trans hq₁_792 hmul
        have hR : K (1 / 24) ^ 1056 * (K (1 / 24) ^ 600 * (q₁ : ℝ) ^ 625) =
            K (1 / 24) ^ 1656 * (q₁ : ℝ) ^ 625 := by
          rw [← mul_assoc, ← pow_add]
        rwa [hR] at hlt
      have hq₁_167 : (q₁ : ℝ) ^ 167 < K (1 / 24) ^ 1656 := by
        have hL : (q₁ : ℝ) ^ 792 = (q₁ : ℝ) ^ 167 * (q₁ : ℝ) ^ 625 := by
          rw [← pow_add]
        rw [hL] at hq₁_comb
        exact lt_of_mul_lt_mul_right hq₁_comb (by positivity)
      have hq₁_bound : (q₁ : ℝ) ^ 167 < ((M₀ ^ 10 : ℕ) : ℝ) ^ 167 := by
        have hK_pow : K (1 / 24) ^ 1656 < (M₀ : ℝ) ^ 1656 :=
          pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 1656 ≠ 0)
        have hM_pow : (M₀ : ℝ) ^ 1656 ≤ ((M₀ ^ 10 : ℕ) : ℝ) ^ 167 := by
          rw [Nat.cast_pow, ← pow_mul]
          exact pow_le_pow_right₀ hM₀_rge1 (by decide)
        exact lt_of_lt_of_le (lt_trans hq₁_167 hK_pow) hM_pow
      have hq₁_lt : q₁ < M₀ ^ 10 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 167 (Nat.cast_nonneg _) hq₁_bound)
      have hq₁_rlt : (q₁ : ℝ) < ((M₀ ^ 10 : ℕ) : ℝ) := by exact_mod_cast hq₁_lt
      have hq₂_bound : (q₂ : ℝ) ^ 22 < ((M₀ ^ 13 : ℕ) : ℝ) ^ 22 := by
        have h1 : K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 <
            (M₀ : ℝ) ^ 24 * ((M₀ ^ 10 : ℕ) : ℝ) ^ 25 :=
          mul_lt_mul' (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 24 ≠ 0)).le
            (pow_lt_pow_left₀ hq₁_rlt hq₁_rpos.le (by decide : 25 ≠ 0))
            (pow_nonneg hq₁_rpos.le 25) (pow_pos (by positivity) 24)
        have h2 : (M₀ : ℝ) ^ 24 * ((M₀ ^ 10 : ℕ) : ℝ) ^ 25 ≤ ((M₀ ^ 13 : ℕ) : ℝ) ^ 22 := by
          rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hM₀_rge1 (by decide)
        exact lt_of_lt_of_le (lt_trans hq₂_22 h1) h2
      have hq₂_lt : q₂ < M₀ ^ 13 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 22 (Nat.cast_nonneg _) hq₂_bound)
      calc
        radical P.index = q₁ * q₂ := hrad_eq
        _ < M₀ ^ 10 * M₀ ^ 13 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
        _ = M₀ ^ 23 := (pow_add M₀ 10 13).symm
  have hm₀_lt_B₀ : ∀ r ∈ m₀.primeFactors, r ^ (2 * m₀.factorization r) < B₀ := by
    intro r hr_m₀
    have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
    rcases Finset.mem_erase.mp hr_erase with ⟨hr_ne, hr_m⟩
    obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have hr_ndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun h ↦
      hr_ne ((huniq r hr_m h).trans (huniq q₀ hq₀ hp_dvd).symm)
    have hcomp :=
      ((per_component_abc_radical_index_bounds K hABC n hodd hperf P r hr_m).2.2.2 hr_ndvd).2.1
    have hrad_r : (radical P.index : ℝ) ≤ ((M₀ ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt hrad_lt
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
    have hlt : ((r ^ (2 * m₀.factorization r) : ℕ) : ℝ) < (B₀ : ℝ) := by
      rw [hm₀_fact r hr_m₀, Nat.cast_pow]
      exact lt_trans
        (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK6_pos.le 6))) hB₀
    exact Nat.cast_lt.mp hlt
  have hm₀_le : m₀ ≤ B₀ ^ B₀ := le_pow_self_of_prime_pow_lt_lct hm₀_pos hB₀_pos hm₀_lt_B₀
  have htight := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have h3n_lt : 3 * n < 2 * m₀ ^ 6 := htight.2.1.2.2.2
  have hn_lt_m₀6 : n < m₀ ^ 6 := by omega
  have hn_lt_B : n < B := by
    calc
      n < m₀ ^ 6 := hn_lt_m₀6
      _ ≤ (B₀ ^ B₀) ^ 6 := Nat.pow_le_pow_left hm₀_le 6
      _ ≤ B := hB
  exact ⟨hrad_lt, hn_lt_B⟩

/-- **[Bloc 3 — Thm 1]** Finitude (sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`)
des trois strates résiduelles de `α = 1 ∧ ω(d) = 2` :
1. `g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` ;
2. `q₀ = q₁ ∧ q₁ ≤ Q₁` ;
3. `∀ q ∈ P.index.primeFactors, q ≤ Q`. -/
theorem omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc (Q₁ Q : ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite) ∧
    (BakerExplicitABCStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite) := by
  have hcore : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite := by
    intro K hABC
    have h1 :
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            eulerGeneratorCofactor P q₀ = 1 ∧
            (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite := by
      obtain ⟨M₀', hM₀'⟩ := exists_nat_gt (K (1 / 24))
      set M₀ : ℕ := max M₀' 2
      have hM₀_ge2 : 2 ≤ M₀ := le_max_right M₀' 2
      have hM₀ : K (1 / 24) < (M₀ : ℝ) :=
        lt_of_lt_of_le hM₀' (by exact_mod_cast le_max_left M₀' 2)
      obtain ⟨B₀', hB₀'⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7)
      set B₀ : ℕ := max B₀' 1
      have hB₀_pos : 1 ≤ B₀ := le_max_right B₀' 1
      have hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ) :=
        lt_of_lt_of_le hB₀' (by exact_mod_cast le_max_left B₀' 1)
      refine (Set.finite_lt_nat ((B₀ ^ B₀) ^ 6)).subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω2, q₀, hq₀, hp_dvd, hg1, hcase⟩
      exact (omega_two_cofactor_one_ge_three_explicit_bound_lct K hABC M₀ B₀ ((B₀ ^ B₀) ^ 6)
        hM₀_ge2 hM₀ hB₀_pos hB₀ (le_refl _) hodd hperf P hα1 hω2 hq₀ hp_dvd hg1 hcase).2
    have h2 :
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite := by
      have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
      obtain ⟨B_q₂, hB_q₂⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((max Q₁ 1 : ℕ) : ℝ) ^ 7)
      have hfin := (bounded_radical_index_and_primeFactors_finite_of_abc (Q₁ * B_q₂) ∅).1 K hABC
      refine hfin.1.subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω2, q₀, hq₀, hp_dvd, hbound_q₁⟩
      refine ⟨hodd, hperf, P, ?_⟩
      obtain ⟨_, q₁, q₂, hpf_d, hq₁_lt_q₂, _, q₀', hq₀'_mem, hp_dvd', hq₀1_imp, _⟩ :=
        alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
      obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hq₀_eq : q₀' = q₀ := (huniq q₀' hq₀'_mem hp_dvd').trans (huniq q₀ hq₀ hp_dvd).symm
      obtain ⟨hq₀_eq1, hq₁_le⟩ := hbound_q₁ q₁ q₂ hpf_d hq₁_lt_q₂
      obtain ⟨_, _, _, ⟨b, hb_eq, _, hb_ge3, _⟩, _⟩ := hq₀1_imp (hq₀_eq.trans hq₀_eq1)
      have hq₁_prime : q₁.Prime :=
        Nat.prime_of_mem_primeFactors (by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂})
      have hq₂_prime : q₂.Prime :=
        Nat.prime_of_mem_primeFactors
          (by rw [hpf_d]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
      have hq₂_mem_d : q₂ ∈ P.index.primeFactors := by
        rw [hpf_d]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
      have hq₂_mem_m : q₂ ∈ P.m.primeFactors := by
        have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        exact Nat.mem_primeFactors.mpr
          ⟨hq₂_prime, hq₂_prime.dvd_of_dvd_pow
            (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_mem_d) hd_dvd_m2), (m_pos_lct P).ne'⟩
      have he₂_pos : 1 ≤ P.m.factorization q₂ :=
        (hq₂_prime.dvd_iff_one_le_factorization (m_pos_lct P).ne').mp
          (Nat.dvd_of_mem_primeFactors hq₂_mem_m)
      have hrad_σ2 : radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤ max Q₁ 1 := by
        rw [hb_eq]
        exact le_trans (radical_pow_le b)
          (le_trans (Nat.le_of_dvd hq₁_prime.pos (radical_dvd_self hq₁_prime.ne_zero).1)
            (le_trans hq₁_le (le_max_left Q₁ 1)))
      have hrad_nat : q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤
          q₂ ^ 2 * max Q₁ 1 := by
        calc
          q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
            ≤ q₂ * q₂ * max Q₁ 1 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left q₂ (Nat.sub_le q₂ 1)) hrad_σ2
          _ = q₂ ^ 2 * max Q₁ 1 := by ring
      have hrad_r :
          ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
            (q₂ : ℝ) ^ 2 * ((max Q₁ 1 : ℕ) : ℝ) := by
        have hcast :
            ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
              ((q₂ ^ 2 * max Q₁ 1 : ℕ) : ℝ) := by
          exact_mod_cast hrad_nat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have habc := (per_component_abc_bound K hABC n hodd hperf P q₂ hq₂_mem_m (1 / 6)
        (by norm_num)).1
      have hstep : (q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1) <
          K (1 / 6) * ((q₂ : ℝ) ^ 2 * ((max Q₁ 1 : ℕ) : ℝ)) ^ ((7 : ℝ) / 6) := by
        have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
        rw [h76] at habc
        have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 7 / 6)
        exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK6_pos.le)
      have hpow6 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 6 ≠ 0)
      have hL6 : ((q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1)) ^ 6 =
          (q₂ : ℝ) ^ (12 * P.m.factorization q₂ - 8) * (q₂ : ℝ) ^ 14 := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hR6 : (K (1 / 6) * ((q₂ : ℝ) ^ 2 * ((max Q₁ 1 : ℕ) : ℝ)) ^ ((7 : ℝ) / 6)) ^ 6 =
          (K (1 / 6) ^ 6 * ((max Q₁ 1 : ℕ) : ℝ) ^ 7) * (q₂ : ℝ) ^ 14 := by
        rw [mul_pow, ← Real.rpow_natCast (((q₂ : ℝ) ^ 2 * ((max Q₁ 1 : ℕ) : ℝ)) ^ ((7 : ℝ) / 6)) 6,
          ← Real.rpow_mul (by positivity)]
        have h7 : (7 : ℝ) / 6 * (6 : ℕ) = (7 : ℕ) := by norm_num
        rw [h7, Real.rpow_natCast, mul_pow, ← pow_mul]
        ring
      rw [hL6, hR6] at hpow6
      have hmain : (q₂ : ℝ) ^ (12 * P.m.factorization q₂ - 8) <
          K (1 / 6) ^ 6 * ((max Q₁ 1 : ℕ) : ℝ) ^ 7 :=
        lt_of_mul_lt_mul_right hpow6 (by positivity)
      have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := Nat.one_le_cast.mpr hq₂_prime.one_le
      have hq₂_lt : q₂ < B_q₂ := by
        have h1 : (q₂ : ℝ) ^ 1 ≤ (q₂ : ℝ) ^ (12 * P.m.factorization q₂ - 8) :=
          pow_le_pow_right₀ hq₂_ge1 (by omega)
        rw [pow_one] at h1
        exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt h1 hmain) hB_q₂)
      have hrad_eq : radical P.index = q₁ * q₂ := by
        unfold radical
        rw [hpf_d, Finset.prod_pair hq₁_lt_q₂.ne]
      rw [hrad_eq]
      exact Nat.mul_le_mul hq₁_le (le_of_lt hq₂_lt)
    have h3 :
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite := by
      have hfin := (bounded_radical_index_and_primeFactors_finite_of_abc 0 (Finset.range (Q + 1))).1
        K hABC
      refine hfin.2.subset ?_
      rintro n ⟨hodd, hperf, P, _, _, hq_le⟩
      refine ⟨hodd, hperf, P, fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hq_le q hq))⟩
    exact ⟨h1, h2, h3⟩
  refine ⟨hcore, fun hABC ↦ ?_, fun K hNT ↦ hcore (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_lct hABC
    exact hcore K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact hcore K hEff

/-- **[Bloc 3 — Thm 2 (Réduction anti-`IMP-12` serrée pour `T3`)]** :
sous `EffectiveABCConjectureStmt K` et une **unique** borne finie `GoalNoOddPerfectBelowStmt B`,
élimine automatiquement en `ω(d) = 2 ∧ g = 1` le régime `3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)`
et ne laisse à l'oracle résiduel `hResC_omega2` que les cas résiduels serrés (`1 < g` ou
`g = 1` avec `(e₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1)` ou `(e₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1))`). -/
theorem no_odd_perfect_of_effective_abc_and_tight_lock_c_strata (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀_ge2 : 2 ≤ M₀)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀_pos : 1 ≤ B₀)
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_alpha_one_strata K hABC a b hb_pos hab R S
    B₁ B_p B₂ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_A hB_s hB_sB hB_sA hB_C hBelow hResB ?_
    hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  intro n hodd hperf P hα1 hp_lt hrad hω2
  obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by omega
  rcases hg_cases with hg1 | hg_gt1
  · by_cases hcase : 3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)
    · have hn_lt : n < B :=
        (omega_two_cofactor_one_ge_three_explicit_bound_lct K hABC M₀ B₀ B hM₀_ge2 hM₀
          hB₀_pos hB₀ hB_omega2 hodd hperf P hα1 hω2 hq₀ hp_dvd hg1 hcase).2
      exact hBelow n hn_lt hodd hperf
    · have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
      have he₀_pos : 1 ≤ P.m.factorization q₀ :=
        (hq₀_prime.dvd_iff_one_le_factorization (m_pos_lct P).ne').mp
          (Nat.dvd_of_mem_primeFactors hq₀)
      have htight := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀
        hp_dvd hg1
      have he12 : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 := by omega
      rcases he12 with he1 | he2
      · obtain ⟨hq4, hq3, _, _, _⟩ := htight.2.2.2.2.1 he1
        exact hResC_omega2 n hodd hperf P hα1 hp_lt hrad hω2 q₀ hq₀ hp_dvd
          (Or.inr ⟨hg1, Or.inl ⟨he1, hq4, hq3⟩⟩)
      · have hq5 : q₀ % 5 ≠ 1 := (htight.2.2.2.2.2.1 he2).1
        have hnot_s1q1 : ¬ (P.s = 1 ∧ q₀ % 4 = 1) := fun h ↦ hcase (Or.inr h)
        exact hResC_omega2 n hodd hperf P hα1 hp_lt hrad hω2 q₀ hq₀ hp_dvd
          (Or.inr ⟨hg1, Or.inr ⟨he2, hq5, hnot_s1q1⟩⟩)
  · exact hResC_omega2 n hodd hperf P hα1 hp_lt hrad hω2 q₀ hq₀ hp_dvd (Or.inl hg_gt1)

/-- **[Bloc 3 — Thm 3 (Filtre anti-*spoof*, 100 % symbolique `IMP-04`)]** :
vérifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`)
la séparation par rapport aux seuils resserrés de `T3` (`819 < 115831`, `3003 < 57915`,
`¬ (15 * radical 3003 ≤ 3003)`, `omega 819 = 3 ≠ 2`, `¬ Nat.Prime 22021`, absence de
générateur `22021 ∣ σ 1 (q ^ 2)`), ainsi que les valeurs exactes de `σ 1 (5 ^ 4)`, `σ 1 (7 ^ 2)`,
`σ 1 (11 ^ 4)` et `σ 1 (3 ^ 4)` illustrant les obstructions `3 ^ 3 % 7 ≠ 1`, `5 ^ 3 % 7 ≠ 1`. -/
theorem descartesSpoof_lock_c_strata_tight_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    819 < 115831 ∧
    3003 < 57915 ∧
    ¬ (15 * radical 3003 ≤ 3003) ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    3 ^ 3 % 7 ≠ 1 ∧
    5 ^ 3 % 7 ≠ 1 ∧
    σ 1 (5 ^ 4) = 11 * 71 ∧
    5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 11 * 71 ∧
    σ 1 (7 ^ 2) = 57 ∧
    σ 1 (11 ^ 4) = 5 * 3221 ∧
    σ 1 (11 ^ 4) % 16 = 9 ∧
    σ 1 (3 ^ 4) = 11 ^ 2 := by
  have hlock := descartesSpoof_lock_c_strata_filter
  have hres := descartesSpoof_residual_locks_tight_filter
  have hrad3003 : radical 3003 = 3003 := by
    unfold radical
    rw [show (3003 : ℕ) = 3 * (7 * (11 * 13)) by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num)]
    decide
  have hnot_15rad : ¬ (15 * radical 3003 ≤ 3003) := by
    rw [hrad3003]
    decide
  have hσ54 : σ 1 (5 ^ 4) = 11 * 71 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    decide
  have hσ72 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    decide
  have hσ114 : σ 1 (11 ^ 4) = 5 * 3221 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    decide
  have hσ114_mod16 : σ 1 (11 ^ 4) % 16 = 9 := by
    rw [hσ114]
  exact ⟨hlock.1, by decide, by decide, hnot_15rad, hlock.2.2.1, hlock.2.2.2.2.2.1,
    hlock.2.2.2.2.2.2.1, by decide, by decide, hσ54, by decide, hσ72, hσ114, hσ114_mod16,
    hres.1.2.2⟩

end Strategy.Proofs
