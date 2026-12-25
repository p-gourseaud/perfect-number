module

public import Mathlib.Data.Nat.Factorial.Basic
public import Strategy.Proofs.LockBProductMiracleAndVoletA

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.Phi3LinkingMap

/-!
# Ultrametric `p`-adic Half-Factor Packing (`100%` Pure `ℕ`/`ℤ`, Unconditional)

Unconditional pure-`ℕ`/`ℤ` (`0 ℝ`, `0 sorry`, `0 axiom`, `0 instance`) ultrametric `p`-adic packing
on the half-factors `σ 1 (P.p ^ (k - 1))` and `(P.p ^ k + 1) / 2` (`k = (P.α + 1) / 2`):
`opposite_branch_pair_sq_gt_cube` (`A1`), `two_branch_ultrametric_partition` (`A2`),
`lock_b_half_factor_pair_five_cap` (`A3`), `lock_b_half_factor_m_prime_cap_and_flat_kill` (`A4`),
`multi_level_ultrametric_tournament_bound` (`A5`), `sigma_sv1_cycle_cover_impossibility` (`A6`),
and `descartesSpoof_ultrametric_filter` (`A7`).
-/

public section
namespace Strategy.Proofs
open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Pure-`ℕ`/`ℤ` Private Helpers (`_uhp`) -/

private theorem sigma_sq_eq_phi3_uhp {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
private theorem sigma_pp_pos_uhp {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]; exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
private theorem pow_lt_sigma_pp_uhp {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) : q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]; have := Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr he⟩; omega
private theorem odd_prime_of_mem_m_uhp {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hqm : q ∈ P.m.primeFactors) : q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqn : q ∣ n := (by conv_rhs => rw [P.hn_eq]
                          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide : 2 ≠ 0)) _)
  have hqo : Odd q := hqp.odd_of_ne_two fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
  have := hqp.two_le; obtain ⟨t, ht⟩ := hqo; exact ⟨hqp, ⟨t, ht⟩, by omega⟩
private theorem p_ge_13_of_sqfreeS_mem_uhp {n q : ℕ} (P : OddPerfectParams n) (hq : q ∈ eulerPreimagesSqfreeS P) : 13 ≤ P.p := by
  have hqE := (Finset.mem_filter.mp hq).1; have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqE).1
  have hdvd : P.p ∣ q ^ 2 + q + 1 := (by have h := (Finset.mem_filter.mp hqE).2; rwa [(Finset.mem_filter.mp hq).2.2, mul_one, sigma_sq_eq_phi3_uhp hqp] at h)
  have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have := (phi3_prime_factor_mod_three P.hp_prime hdvd).resolve_left (by omega); have := P.hp4; omega

private theorem sv2_half_split_uhp {n : ℕ} (P : OddPerfectParams n) :
    let k := (P.α + 1) / 2; P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) := by
  intro k; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hk_eq : 2 * k = P.α + 1 := (by have := P.hα4; omega)
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
  have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega] at hg2
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1)
    have hpow : (P.p : ℤ) ^ (P.α + 1) = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k := (by rw [← pow_add, show k + k = P.α + 1 by omega])
    rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]; zify [show 1 ≤ P.p by omega] at hg1 hg2 ⊢
    linear_combination hg1 - hg2 * ((P.p : ℤ) ^ k + 1) + hpow
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith [hσ_split, congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm])

private theorem prod_primes_dvd_uhp {M : ℕ} (T : Finset ℕ) (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ∣ M) : (∏ q ∈ T, q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes (hpr a (Finset.mem_insert_self a s)) (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s)) (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)) (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private theorem half_factor_cofactor_uhp {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (T : Finset ℕ) (hT_sub : T ⊆ eulerPreimagesSqfreeS P)
    (hH : (∀ q ∈ T, q ∣ σ 1 (P.p ^ ((P.α + 1) / 2 - 1))) ∨ (∀ q ∈ T, q ∣ (P.p ^ ((P.α + 1) / 2) + 1) / 2)) :
    let k := (P.α + 1) / 2; ∃ (c : ℕ) (sgn : ℤ), 2 ∣ c ∧ 2 ≤ c ∧ (sgn = 1 ∨ sgn = -1) ∧ (c : ℤ) * (∏ q ∈ T, (q : ℤ)) = (P.p : ℤ) ^ k + sgn := by
  intro k; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hk3 : 3 ≤ k := (by have := P.hα4; dsimp only [k]; omega)
  have hpr : ∀ q ∈ T, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1
  rcases hH with hA | hB
  · obtain ⟨M, hM⟩ := prod_primes_dvd_uhp T hpr hA; have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega, hM] at hg
    have hpk5 : 5 ≤ P.p ^ k := le_trans hp5 (Nat.le_self_pow (by omega) P.p); have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, mul_zero, add_zero] at hg; omega)
    refine ⟨(P.p - 1) * M, -1, dvd_mul_of_dvd_left (by have := P.hp4; omega) M, le_trans (by omega : 2 ≤ P.p - 1) (Nat.le_mul_of_pos_right _ hM1), Or.inr rfl, ?_⟩
    have hZ : (((P.p - 1) * M : ℕ) : ℤ) * ((∏ q ∈ T, q : ℕ) : ℤ) + 1 = (P.p : ℤ) ^ k :=
      (by exact_mod_cast (show ((P.p - 1) * M) * (∏ q ∈ T, q) + 1 = P.p ^ k by have : (P.p - 1) * ((∏ q ∈ T, q) * M) = ((P.p - 1) * M) * (∏ q ∈ T, q) := (by ring); linarith))
    rw [Nat.cast_prod] at hZ; linarith
  · obtain ⟨M, hM⟩ := prod_primes_dvd_uhp T hpr hB; have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
    have hN : (2 * M) * (∏ q ∈ T, q) = P.p ^ k + 1 := (by rw [show (2 * M) * (∏ q ∈ T, q) = 2 * ((∏ q ∈ T, q) * M) by ring, ← hM, h2pk])
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, zero_mul] at hN; omega)
    refine ⟨2 * M, 1, ⟨M, rfl⟩, by omega, Or.inl rfl, ?_⟩; have hZ : ((2 * M : ℕ) : ℤ) * ((∏ q ∈ T, q : ℕ) : ℤ) = (P.p : ℤ) ^ k + 1 := (by exact_mod_cast hN); rwa [Nat.cast_prod] at hZ

private theorem phi3_pair_not_both_uhp {p q₁ q₂ : ℕ} (hp5 : 5 ≤ p) (hle : q₁ ≤ q₂) (hd₁ : p ∣ q₁ ^ 2 + q₁ + 1) : ¬ (p ∣ q₂ - q₁ ∧ p ∣ q₁ + q₂ + 1) := by
  rintro ⟨h1, h2⟩; have h2q1 : p ∣ 2 * q₁ + 1 := (show (q₁ + q₂ + 1) - (q₂ - q₁) = 2 * q₁ + 1 by omega) ▸ Nat.dvd_sub h2 h1
  have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right (dvd_pow h2q1 (by decide : 2 ≠ 0))).mp ((show 4 * (q₁ ^ 2 + q₁ + 1) = (2 * q₁ + 1) ^ 2 + 3 by ring) ▸ dvd_mul_of_dvd_right hd₁ 4)); omega

private theorem phi3_pair_dichotomy_uhp {p a q₁ q₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha1 : 1 ≤ a)
    (hd₁ : p ^ a ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ^ a ∣ q₂ ^ 2 + q₂ + 1) : q₁ % p ^ a = q₂ % p ^ a ∨ p ^ a ∣ q₁ + q₂ + 1 := by
  have haux : ∀ u v : ℕ, u ≤ v → p ^ a ∣ u ^ 2 + u + 1 → p ^ a ∣ v ^ 2 + v + 1 → u % p ^ a = v % p ^ a ∨ p ^ a ∣ u + v + 1 := fun u v huv hdu hdv ↦ by
    have hdiff : p ^ a ∣ (v - u) * (u + v + 1) := (show (v - u) * (u + v + 1) = (v ^ 2 + v + 1) - (u ^ 2 + u + 1) by zify [huv, show u ^ 2 + u + 1 ≤ v ^ 2 + v + 1 by nlinarith]; ring) ▸ Nat.dvd_sub hdv hdu
    have hnb := phi3_pair_not_both_uhp hp5 huv (dvd_trans (dvd_pow_self p (by omega)) hdu)
    exact if h1 : p ∣ v - u then Or.inl ((Nat.modEq_iff_dvd' huv).mpr (((hp.coprime_iff_not_dvd.mpr fun h2 ↦ hnb ⟨h1, h2⟩).pow_left a).dvd_of_dvd_mul_right hdiff))
      else Or.inr (((hp.coprime_iff_not_dvd.mpr h1).pow_left a).dvd_of_dvd_mul_left hdiff)
  exact (le_total q₁ q₂).elim (fun h ↦ haux q₁ q₂ h hd₁ hd₂) fun h ↦ (haux q₂ q₁ h hd₂ hd₁).elim (Or.inl ∘ Eq.symm) fun h' ↦ Or.inr (by rwa [add_comm q₂ q₁] at h')

private theorem branch_prod_ge_uhp {P : ℕ} (hP_odd : Odd P) :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → ∀ hS : S.Nonempty, (∀ q ∈ S, Odd q) → (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ % P = q₂ % P) →
      2 ^ (S.card - 1) * Nat.factorial (S.card - 1) * P ^ (S.card - 1) * S.min' hS ≤ ∏ q ∈ S, q := by
  intro n; induction n with
  | zero => intro S hc hS; exact absurd hc (Finset.card_ne_zero.mpr hS)
  | succ k ih =>
    intro S hcard hS hS_odd hS_mod; cases k with
    | zero => obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hcard; simp only [Finset.card_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one, one_mul, Finset.min'_singleton, Finset.prod_singleton, le_refl]
    | succ j =>
      set M := S.max' hS; set m := S.min' hS; set S' := S.erase M; have hM_mem := Finset.max'_mem S hS; have hm_mem := Finset.min'_mem S hS
      have hm_ne_M : m ≠ M := fun heq ↦ by
        have := Finset.card_le_card (show S ⊆ {m} from fun q hq ↦ Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' S q hq) (Finset.min'_le S q hq)))
        simp only [Finset.card_singleton, hcard] at this; omega
      have hm_in_S' : m ∈ S' := Finset.mem_erase.mpr ⟨hm_ne_M, hm_mem⟩; have hS' : S'.Nonempty := ⟨m, hm_in_S'⟩
      have hcard' : S'.card = j + 1 := (by rw [Finset.card_erase_of_mem hM_mem, hcard]; omega)
      have hmin' : S'.min' hS' = m := le_antisymm (Finset.min'_le S' m hm_in_S') (Finset.le_min' S' hS' m fun q hq ↦ Finset.min'_le S q (Finset.mem_of_mem_erase hq))
      let f : ℕ → ℕ := fun q ↦ (q - m) / (2 * P)
      have hfq : ∀ q ∈ S, m + 2 * P * f q = q := fun q hq ↦ by
        have hmq := Finset.min'_le S q hq; have h2d : 2 ∣ q - m := (by obtain ⟨a, ha⟩ := hS_odd m hm_mem; obtain ⟨b, hb⟩ := hS_odd q hq; omega)
        have hmul := Nat.mul_div_cancel' ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hP_odd) (even_iff_two_dvd.mpr h)).mul_dvd_of_dvd_of_dvd h2d ((Nat.modEq_iff_dvd' hmq).mp (hS_mod m hm_mem q hq)))
        dsimp only [f]; omega
      have hfM : j + 1 ≤ f M := by
        have h1 : j + 2 = (S.image f).card := (by rw [Finset.card_image_of_injOn fun q₁ h1 q₂ h2 hfeq ↦ (by rw [← hfq q₁ h1, ← hfq q₂ h2, hfeq]), hcard])
        have h2 := Finset.card_le_card (show S.image f ⊆ Finset.range (f M + 1) from fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (Finset.le_max' S q hq) m))))
        rw [Finset.card_range] at h2; omega
      have hih := ih S' hcard' hS' (fun q hq ↦ hS_odd q (Finset.mem_of_mem_erase hq)) (fun q₁ h1 q₂ h2 ↦ hS_mod q₁ (Finset.mem_of_mem_erase h1) q₂ (Finset.mem_of_mem_erase h2))
      rw [hcard', hmin'] at hih; rw [hcard, ← Finset.mul_prod_erase S (fun q ↦ q) hM_mem]
      exact le_trans (b := (2 * (j + 1) * P) * (2 ^ j * Nat.factorial j * P ^ j * m)) (by rw [show j + 2 - 1 = j + 1 by omega, pow_succ, pow_succ, Nat.factorial_succ]; ring_nf; exact le_rfl)
        (Nat.mul_le_mul (by have := Nat.mul_le_mul_left (2 * P) hfM; have := hfq M hM_mem; nlinarith : 2 * (j + 1) * P ≤ M) hih)

private theorem int_prod_dvd_sub_uhp {Q : ℤ} (S : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ x ∈ S, Q ∣ f x - g x) : Q ∣ (∏ x ∈ S, f x) - (∏ x ∈ S, g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self, dvd_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, show f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) = (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _) (dvd_mul_of_dvd_right (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)) _)

private theorem int_dvd_pow_sub_one_uhp {Q x : ℤ} (h : Q ∣ x - 1) : ∀ d : ℕ, Q ∣ x ^ d - 1
  | 0 => by simp only [pow_zero, sub_self, dvd_zero]
  | d + 1 => by rw [show x ^ (d + 1) - 1 = (x - 1) * x ^ d + (x ^ d - 1) by ring]; exact dvd_add (dvd_mul_of_dvd_left h _) (int_dvd_pow_sub_one_uhp h d)

private theorem cofactor_sq_lower_uhp {p a k c : ℕ} {sgn : ℤ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (ha1 : 1 ≤ a) (hak : a ≤ k) (T : Finset ℕ) (hT : T.Nonempty) (hT_dvd : ∀ q ∈ T, p ^ a ∣ q ^ 2 + q + 1)
    (hc_even : 2 ∣ c) (hc2 : 2 ≤ c) (hsgn : sgn = 1 ∨ sgn = -1) (hceq : (c : ℤ) * (∏ q ∈ T, (q : ℤ)) = (p : ℤ) ^ k + sgn) : 16 * p ^ a ≤ 21 * c ^ 2 := by
  set Q := p ^ a; have hQ13 : 13 ≤ Q := le_trans hp13 (Nat.le_self_pow (by omega) p); have hQ_pk : (Q : ℤ) ∣ (p : ℤ) ^ k := (by exact_mod_cast pow_dvd_pow p hak)
  obtain ⟨r, hrT⟩ := hT; have hr_dvd : (Q : ℤ) ∣ (r : ℤ) ^ 2 + (r : ℤ) + 1 := (by exact_mod_cast hT_dvd r hrT)
  set A := T.filter (fun q ↦ q % Q = r % Q); set B := T.filter (fun q ↦ q % Q ≠ r % Q)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun q h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : A ∪ B = T := Finset.filter_union_filter_not_eq _ T
  have hA_dvd : (Q : ℤ) ∣ (∏ q ∈ A, (q : ℤ)) - (r : ℤ) ^ A.card := (by rw [← Finset.prod_const]; exact int_prod_dvd_sub_uhp A (fun q ↦ (q : ℤ)) (fun _ ↦ (r : ℤ)) fun q hq ↦ (Nat.modEq_iff_dvd (a := r) (b := q) (n := Q)).mp (Finset.mem_filter.mp hq).2.symm)
  have hB_dvd : (Q : ℤ) ∣ (∏ q ∈ B, (q : ℤ)) - ((r : ℤ) ^ 2) ^ B.card := by
    rw [← Finset.prod_const]
    exact int_prod_dvd_sub_uhp B (fun q ↦ (q : ℤ)) (fun _ ↦ (r : ℤ) ^ 2) fun q hq ↦ by
      have hoppZ : (Q : ℤ) ∣ (r : ℤ) + (q : ℤ) + 1 := (by exact_mod_cast (phi3_pair_dichotomy_uhp hp (by omega) ha1 (hT_dvd r hrT) (hT_dvd q (Finset.mem_filter.mp hq).1)).resolve_left fun h ↦ (Finset.mem_filter.mp hq).2 h.symm)
      rw [show (q : ℤ) - (r : ℤ) ^ 2 = ((r : ℤ) + (q : ℤ) + 1) - ((r : ℤ) ^ 2 + (r : ℤ) + 1) by ring]; exact dvd_sub hoppZ hr_dvd
  have hT_prod_dvd : (Q : ℤ) ∣ (∏ q ∈ T, (q : ℤ)) - (r : ℤ) ^ (A.card + 2 * B.card) := by
    rw [← hunion, Finset.prod_union hdisj, pow_add, pow_mul, show (∏ q ∈ A, (q : ℤ)) * (∏ q ∈ B, (q : ℤ)) - (r : ℤ) ^ A.card * ((r : ℤ) ^ 2) ^ B.card =
      ((∏ q ∈ A, (q : ℤ)) - (r : ℤ) ^ A.card) * (∏ q ∈ B, (q : ℤ)) + (r : ℤ) ^ A.card * ((∏ q ∈ B, (q : ℤ)) - ((r : ℤ) ^ 2) ^ B.card) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hA_dvd _) (dvd_mul_of_dvd_right hB_dvd _)
  set e := (2 * A.card + B.card) % 3; set d := (A.card + 2 * B.card + e) / 3; have h3d : A.card + 2 * B.card + e = 3 * d := (by dsimp only [e, d]; omega)
  have hr3d : (Q : ℤ) ∣ (r : ℤ) ^ (3 * d) - 1 := (by rw [pow_mul]; exact int_dvd_pow_sub_one_uhp (by rw [show (r : ℤ) ^ 3 - 1 = ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) by ring]; exact dvd_mul_of_dvd_right hr_dvd _) d)
  have hc_cong : (Q : ℤ) ∣ (c : ℤ) - sgn * (r : ℤ) ^ e := by
    have hpow : (r : ℤ) ^ (3 * d) = (r : ℤ) ^ e * (r : ℤ) ^ (A.card + 2 * B.card) := (by rw [← pow_add, add_comm, h3d])
    rw [show (c : ℤ) - sgn * (r : ℤ) ^ e = -(c : ℤ) * ((r : ℤ) ^ (3 * d) - 1) - (c : ℤ) * (r : ℤ) ^ e * ((∏ q ∈ T, (q : ℤ)) - (r : ℤ) ^ (A.card + 2 * B.card)) +
      (r : ℤ) ^ e * ((c : ℤ) * (∏ q ∈ T, (q : ℤ)) - sgn) by rw [hpow]; ring, show (c : ℤ) * (∏ q ∈ T, (q : ℤ)) - sgn = (p : ℤ) ^ k by linarith]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hr3d _) (dvd_mul_of_dvd_right hT_prod_dvd _)) (dvd_mul_of_dvd_right hQ_pk _)
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by dsimp only [e]; omega) with he0 | h12
  · rw [he0, pow_zero, mul_one] at hc_cong
    have hc_ge : Q - 1 ≤ c := by
      rcases hsgn with rfl | rfl
      · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c - 1 : ℕ) : ℤ) by zify [show 1 ≤ c by omega]; exact hc_cong)); omega
      · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c + 1 : ℕ) : ℤ) by push_cast; simpa only [sub_neg_eq_add] using hc_cong)); omega
    exact le_trans (by zify [show 1 ≤ Q by omega]; nlinarith only [hQ13] : 16 * Q ≤ 21 * (Q - 1) ^ 2) (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hc_ge 2))
  · have hquad : (Q : ℤ) ∣ (c : ℤ) ^ 2 + sgn * (c : ℤ) + 1 := by
      rw [show (c : ℤ) ^ 2 + sgn * (c : ℤ) + 1 = ((c : ℤ) - sgn * (r : ℤ) ^ e) * ((c : ℤ) + sgn * (r : ℤ) ^ e + sgn) + (sgn ^ 2 * ((r : ℤ) ^ (2 * e) + (r : ℤ) ^ e) + 1) by rw [pow_mul]; ring]
      refine dvd_add (dvd_mul_of_dvd_left hc_cong _) ?_
      rcases h12 with he1 | he2
      · rw [he1]; rcases hsgn with rfl | rfl <;> simpa only [one_pow, neg_one_sq, one_mul, pow_one, mul_one, add_assoc] using hr_dvd
      · rw [he2]; have hr4 : (Q : ℤ) ∣ (r : ℤ) ^ 4 + (r : ℤ) ^ 2 + 1 := (by rw [show (r : ℤ) ^ 4 + (r : ℤ) ^ 2 + 1 = ((r : ℤ) ^ 2 - (r : ℤ) + 1) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) by ring]; exact dvd_mul_of_dvd_right hr_dvd _)
        rcases hsgn with rfl | rfl <;> simpa only [one_pow, neg_one_sq, one_mul, add_assoc] using hr4
    have hQ_le : Q ≤ c ^ 2 + c + 1 := by
      rcases hsgn with rfl | rfl
      · exact Nat.le_of_dvd (by positivity) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c ^ 2 + c + 1 : ℕ) : ℤ) by push_cast; simpa only [one_mul] using hquad))
      · have hc2le : c ≤ c ^ 2 := (by nlinarith only [hc2])
        have := Nat.le_of_dvd (by nlinarith only [hc2]) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c ^ 2 - c + 1 : ℕ) : ℤ) by have heq : ((c ^ 2 - c + 1 : ℕ) : ℤ) = (c : ℤ) ^ 2 + (-1) * (c : ℤ) + 1 := (by zify [hc2le]; ring); rwa [heq])); omega
    have hc4 : 4 ≤ c := (by obtain ⟨t, rfl⟩ := hc_even; by_contra hlt; have ht : t = 1 := (by omega); rw [ht] at hQ_le; norm_num at hQ_le; omega)
    nlinarith only [hQ_le, hc4]

/-! ### Block 1 — Opposite-Branch Pair Inequality (`A1`) & Two-Branch Partition (`A2`) -/

private theorem opposite_branch_pair_sq_gt_cube_of_le {P x y : ℕ}
    (hP : 13 ≤ P) (hx : 2 ≤ x) (hxy : x ≤ y) (hxP : P ≤ x ^ 2 + x + 1) (hsum : P ≤ x + y + 1) : P ^ 3 < 4 * (x * y) ^ 2 := by
  by_cases h2x : P ≤ 2 * x
  · have hP2 : P ^ 2 ≤ 4 * (x * y) := (by rw [sq, show 4 * (x * y) = (2 * x) * (2 * y) by ring]; exact Nat.mul_le_mul h2x (by omega))
    have hP4 : P ^ 4 ≤ 4 * (4 * (x * y) ^ 2) := (by rw [show P ^ 4 = (P ^ 2) ^ 2 by ring, show 4 * (4 * (x * y) ^ 2) = (4 * (x * y)) ^ 2 by ring]; exact Nat.pow_le_pow_left hP2 2)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (by rw [show P ^ 4 = P * P ^ 3 by ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) 3)) hP4)
  · have hx3 : 3 ≤ x := (by by_contra hlt; have hx2 : x = 2 := (by omega); rw [hx2] at hxP; norm_num at hxP; omega)
    by_cases hx_eq3 : x = 3
    · subst hx_eq3; have hP13 : P = 13 := (by omega); subst hP13
      exact lt_of_lt_of_le (by decide : 13 ^ 3 < 4 * 27 ^ 2) (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))
    · have hx4 : 4 ≤ x := (by omega); set t := P - 1 - x; have hxt : x ≤ t := (by omega); have hty : t ≤ y := (by omega); have htx2 : t ≤ x ^ 2 := (by omega); have hPeq : P = t + (x + 1) := (by omega)
      have hpoly : x ^ 4 + 7 * x ^ 3 + 12 * x ^ 2 + 6 * x + 1 < 4 * x ^ 4 := (by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx4; have : 4 * (k + 4) ^ 4 = ((k + 4) ^ 4 + 7 * (k + 4) ^ 3 + 12 * (k + 4) ^ 2 + 6 * (k + 4) + 1) + (3 * k ^ 4 + 41 * k ^ 3 + 192 * k ^ 2 + 330 * k + 103) := (by ring); omega)
      have ht1 : x ^ 2 * t ^ 3 ≤ x ^ 4 * t ^ 2 := (by rw [show x ^ 2 * t ^ 3 = x ^ 2 * t * t ^ 2 by ring, show x ^ 4 * t ^ 2 = x ^ 2 * x ^ 2 * t ^ 2 by ring]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htx2))
      have ht3 : 3 * (x + 1) ^ 2 * x ^ 2 * t ≤ 3 * (x + 1) ^ 2 * x * t ^ 2 := (by rw [show 3 * (x + 1) ^ 2 * x ^ 2 * t = (3 * (x + 1) ^ 2 * x * t) * x by ring, show 3 * (x + 1) ^ 2 * x * t ^ 2 = (3 * (x + 1) ^ 2 * x * t) * t by ring]; exact Nat.mul_le_mul_left _ hxt)
      exact Nat.lt_of_mul_lt_mul_left (a := x ^ 2) (calc x ^ 2 * P ^ 3
          = x ^ 2 * t ^ 3 + 3 * (x + 1) * x ^ 2 * t ^ 2 + 3 * (x + 1) ^ 2 * x ^ 2 * t + (x + 1) ^ 3 * x ^ 2 := by rw [hPeq]; ring
        _ ≤ (x ^ 4 + 7 * x ^ 3 + 12 * x ^ 2 + 6 * x + 1) * t ^ 2 := by linarith [ht1, ht3, Nat.mul_le_mul_left ((x + 1) ^ 3) (Nat.pow_le_pow_left hxt 2)]
        _ < (4 * x ^ 4) * y ^ 2 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpoly (pow_pos (by omega) 2)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hty 2))
        _ = x ^ 2 * (4 * (x * y) ^ 2) := by ring)

/-- **Theorem A1 (Opposite-Branch Pair Inequality, Pure `ℕ`)**:
For `13 ≤ P` and `2 ≤ x, y` with `P ≤ x ^ 2 + x + 1`, `P ≤ y ^ 2 + y + 1`, `P ≤ x + y + 1`, `P ^ 3 < 4 * (x * y) ^ 2`. -/
theorem opposite_branch_pair_sq_gt_cube {P x y : ℕ}
    (hP : 13 ≤ P) (hx : 2 ≤ x) (hy : 2 ≤ y) (hxP : P ≤ x ^ 2 + x + 1) (hyP : P ≤ y ^ 2 + y + 1) (hsum : P ≤ x + y + 1) : P ^ 3 < 4 * (x * y) ^ 2 :=
  (le_total x y).elim (fun hle ↦ opposite_branch_pair_sq_gt_cube_of_le hP hx hle hxP hsum) fun hge ↦ mul_comm x y ▸ opposite_branch_pair_sq_gt_cube_of_le hP hy hge hyP (by omega)

/-- **Theorem A2 (Two-Branch Ultrametric Partition & Branch Product Bound)**:
Any finset `T` of odd integers `≥ 3` with `p ^ a ∣ q ^ 2 + q + 1` (`p ≥ 5` prime, `1 ≤ a`)
splits into two residue classes `A, B` mod `p ^ a` with peeled-`max'` product lower bounds. -/
theorem two_branch_ultrametric_partition {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha1 : 1 ≤ a)
    (T : Finset ℕ) (hT_odd : ∀ q ∈ T, Odd q ∧ 3 ≤ q) (hT_dvd : ∀ q ∈ T, p ^ a ∣ q ^ 2 + q + 1) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = T ∧ (∀ q₁ ∈ A, ∀ q₂ ∈ A, q₁ % p ^ a = q₂ % p ^ a) ∧ (∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % p ^ a = q₂ % p ^ a) ∧
      (∀ q₁ ∈ A, ∀ q₂ ∈ B, p ^ a ∣ q₁ + q₂ + 1) ∧
      (∀ hA : A.Nonempty, 2 ^ (A.card - 1) * Nat.factorial (A.card - 1) * (p ^ a) ^ (A.card - 1) * A.min' hA ≤ ∏ q ∈ A, q) ∧
      (∀ hB : B.Nonempty, 2 ^ (B.card - 1) * Nat.factorial (B.card - 1) * (p ^ a) ^ (B.card - 1) * B.min' hB ≤ ∏ q ∈ B, q) := by
  set Q := p ^ a; have hQ_odd : Odd Q := (hp.odd_of_ne_two (by omega)).pow
  by_cases hT : T.Nonempty
  · obtain ⟨r, hrT⟩ := hT; set A := T.filter (fun q ↦ q % Q = r % Q); set B := T.filter (fun q ↦ q % Q ≠ r % Q)
    have hA_mod : ∀ q₁ ∈ A, ∀ q₂ ∈ A, q₁ % Q = q₂ % Q := fun _ h1 _ h2 ↦ (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
    have hB_mod : ∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % Q = q₂ % Q := fun q₁ h1 q₂ h2 ↦ by
      have h1r : Q ∣ r + q₁ + 1 := (phi3_pair_dichotomy_uhp hp hp5 ha1 (hT_dvd r hrT) (hT_dvd q₁ (Finset.mem_filter.mp h1).1)).resolve_left fun h ↦ (Finset.mem_filter.mp h1).2 h.symm
      have h2r : Q ∣ r + q₂ + 1 := (phi3_pair_dichotomy_uhp hp hp5 ha1 (hT_dvd r hrT) (hT_dvd q₂ (Finset.mem_filter.mp h2).1)).resolve_left fun h ↦ (Finset.mem_filter.mp h2).2 h.symm
      exact (Nat.modEq_iff_dvd (a := q₁) (b := q₂) (n := Q)).mpr (by rw [show (q₂ : ℤ) - (q₁ : ℤ) = ((r + q₂ + 1 : ℕ) : ℤ) - ((r + q₁ + 1 : ℕ) : ℤ) by push_cast; ring]; exact dvd_sub (by exact_mod_cast h2r) (by exact_mod_cast h1r))
    exact ⟨A, B, Finset.disjoint_left.mpr fun q h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2, Finset.filter_union_filter_not_eq _ T, hA_mod, hB_mod,
      fun q₁ h1 q₂ h2 ↦ (phi3_pair_dichotomy_uhp hp hp5 ha1 (hT_dvd q₁ (Finset.mem_filter.mp h1).1) (hT_dvd q₂ (Finset.mem_filter.mp h2).1)).resolve_left fun h ↦ (Finset.mem_filter.mp h2).2 (h.symm.trans (Finset.mem_filter.mp h1).2),
      fun hA ↦ branch_prod_ge_uhp hQ_odd _ _ rfl hA (fun q hq ↦ (hT_odd q (Finset.mem_filter.mp hq).1).1) hA_mod,
      fun hB ↦ branch_prod_ge_uhp hQ_odd _ _ rfl hB (fun q hq ↦ (hT_odd q (Finset.mem_filter.mp hq).1).1) hB_mod⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact ⟨∅, ∅, Finset.disjoint_empty_left ∅, Finset.empty_union ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun h ↦ absurd h Finset.not_nonempty_empty, fun h ↦ absurd h Finset.not_nonempty_empty⟩

/-! ### Block 2 — Half-Factor Pair Five-Cap (`A3`) & `m`-Prime Cap + Flat-Regime Kill (`A4`) -/

private theorem half_factor_pair_five_core_uhp {p k a₀ q₁ q₂ c : ℕ} {sgn : ℤ}
    (hp : p.Prime) (hp13 : 13 ≤ p) (hk3 : 3 ≤ k) (ha1 : 1 ≤ a₀) (hak : a₀ ≤ k)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₁3 : 3 ≤ q₁) (hlt : q₁ < q₂)
    (hd₁ : p ^ a₀ ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ^ a₀ ∣ q₂ ^ 2 + q₂ + 1)
    (hc_even : 2 ∣ c) (hc2 : 2 ≤ c) (hsgn : sgn = 1 ∨ sgn = -1) (hceq : (c : ℤ) * (q₁ : ℤ) * (q₂ : ℤ) = (p : ℤ) ^ k + sgn) :
    5 * a₀ ≤ 2 * k ∧ (q₁ % p ^ a₀ = q₂ % p ^ a₀ → 5 * a₀ ≤ 2 * k - 1) := by
  set Q := p ^ a₀; have hQ13 : 13 ≤ Q := le_trans hp13 (Nat.le_self_pow (by omega) p); have hQ_odd : Odd Q := (hp.odd_of_ne_two (by omega)).pow
  have hpk13 : 13 ≤ p ^ k := le_trans hp13 (Nat.le_self_pow (by omega) p); have hpk_sq : (p ^ k + 1) ^ 2 < 2 * p ^ (2 * k) := (by rw [show p ^ (2 * k) = (p ^ k) ^ 2 by rw [mul_comm, pow_mul]]; nlinarith only [hpk13])
  have hcq_le : c * q₁ * q₂ ≤ p ^ k + 1 := (by exact_mod_cast (show ((c * q₁ * q₂ : ℕ) : ℤ) ≤ ((p ^ k + 1 : ℕ) : ℤ) by push_cast; rcases hsgn with rfl | rfl <;> linarith))
  have hQ_pk : (Q : ℤ) ∣ (p : ℤ) ^ k := (by exact_mod_cast pow_dvd_pow p hak)
  rcases phi3_pair_dichotomy_uhp hp (by omega) ha1 hd₁ hd₂ with hsame | hopp
  · have h5_tight : 5 * a₀ ≤ 2 * k - 1 := by
      by_contra hge
      have hQ5_ge : p ^ (2 * k) ≤ Q ^ 5 := (by rw [← pow_mul, mul_comm a₀ 5]; exact Nat.pow_le_pow_right hp.pos (by omega))
      have hQ_diff : Q ∣ q₂ - q₁ := (Nat.modEq_iff_dvd' hlt.le).mp hsame
      have hq2_ge : q₁ + 2 * Q ≤ q₂ := (by have h2d : 2 ∣ q₂ - q₁ := (by obtain ⟨a, rfl⟩ := hq₁_odd; obtain ⟨b, rfl⟩ := hq₂_odd; omega)
                                           have := Nat.le_of_dvd (by omega) ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hQ_odd) (even_iff_two_dvd.mpr h)).mul_dvd_of_dvd_of_dvd h2d hQ_diff); omega)
      have hdvdZ : (Q : ℤ) ∣ (c : ℤ) - sgn * (q₁ : ℤ) := by
        rw [show (c : ℤ) - sgn * (q₁ : ℤ) = (q₁ : ℤ) * (p : ℤ) ^ k - (c : ℤ) * (q₁ : ℤ) ^ 2 * ((q₂ - q₁ : ℕ) : ℤ) - (c : ℤ) * ((q₁ : ℤ) - 1) * ((q₁ ^ 2 + q₁ + 1 : ℕ) : ℤ) by zify [hlt.le]; linear_combination (q₁ : ℤ) * hceq]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hQ_pk _) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hQ_diff) _)) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd₁) _)
      have hc_sq : 16 * Q ≤ 21 * c ^ 2 := cofactor_sq_lower_uhp hp hp13 ha1 hak {q₁, q₂} (Finset.insert_nonempty _ _)
        (fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ hd₁) fun h ↦ (Finset.mem_singleton.mp h) ▸ hd₂) hc_even hc2 hsgn (by rw [Finset.prod_pair hlt.ne]; linear_combination hceq)
      rcases hsgn with rfl | rfl
      · rcases lt_or_gt_of_ne (show c ≠ q₁ by obtain ⟨t, rfl⟩ := hq₁_odd; obtain ⟨u, rfl⟩ := hc_even; omega) with hltc | hgtc
        · have hq1_gt : Q < q₁ := (by have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((q₁ - c : ℕ) : ℤ) by zify [hltc.le]; simpa only [neg_sub, one_mul] using dvd_neg.mpr hdvdZ)); omega)
          have hbig : 144 * Q ^ 5 < 21 * (c * q₁ * q₂) ^ 2 := by
            rw [show 144 * Q ^ 5 = (16 * Q) * Q ^ 2 * (3 * Q) ^ 2 by ring, show 21 * (c * q₁ * q₂) ^ 2 = (21 * c ^ 2) * q₁ ^ 2 * q₂ ^ 2 by ring]
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_sq)) (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq1_gt (by decide)) (by positivity)) (Nat.pow_lt_pow_left (by omega : 3 * Q < q₂) (by decide)))
          have hsmall : 21 * (c * q₁ * q₂) ^ 2 < 42 * p ^ (2 * k) := lt_of_le_of_lt (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hcq_le 2)) (by omega); nlinarith only [hbig, hsmall, hQ5_ge, hpk13]
        · have hc_gt : Q < c := (by have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c - q₁ : ℕ) : ℤ) by zify [hgtc.le]; simpa only [one_mul] using hdvdZ)); omega)
          have hq1_sq : 9 * Q ≤ 13 * q₁ ^ 2 := (by have := Nat.le_of_dvd (by positivity) hd₁; nlinarith only [this, hq₁3])
          have hbig : 36 * Q ^ 5 < 13 * (c * q₁ * q₂) ^ 2 := by
            rw [show 36 * Q ^ 5 = Q ^ 2 * (9 * Q) * (2 * Q) ^ 2 by ring, show 13 * (c * q₁ * q₂) ^ 2 = c ^ 2 * (13 * q₁ ^ 2) * q₂ ^ 2 by ring]
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq1_sq)) (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hc_gt (by decide)) (by positivity)) (Nat.pow_lt_pow_left (by omega : 2 * Q < q₂) (by decide)))
          have hsmall : 13 * (c * q₁ * q₂) ^ 2 < 26 * p ^ (2 * k) := lt_of_le_of_lt (Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hcq_le 2)) (by omega); nlinarith only [hbig, hsmall, hQ5_ge, hpk13]
      · have hsum : Q ≤ c + q₁ := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c + q₁ : ℕ) : ℤ) by push_cast; simpa only [neg_one_mul, sub_neg_eq_add] using hdvdZ))
        have hQc : Q ≤ c ^ 2 + c + 1 := by
          have hcd : (Q : ℤ) ∣ (c : ℤ) ^ 2 - (c : ℤ) + 1 := (by rw [show (c : ℤ) ^ 2 - (c : ℤ) + 1 = ((c : ℤ) + (q₁ : ℤ)) * ((c : ℤ) - (q₁ : ℤ) - 1) + ((q₁ : ℤ) ^ 2 + (q₁ : ℤ) + 1) by ring]; exact dvd_add (dvd_mul_of_dvd_left (by simpa only [neg_one_mul, sub_neg_eq_add] using hdvdZ) _) (by exact_mod_cast hd₁))
          have hc2le : c ≤ c ^ 2 := (by nlinarith only [hc2]); have := Nat.le_of_dvd (by nlinarith only [hc2]) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c ^ 2 - c + 1 : ℕ) : ℤ) by zify [hc2le]; exact hcd)); omega
        have h4lt : 4 * Q ^ 5 < 4 * (c * q₁ * q₂) ^ 2 := by
          rw [show 4 * Q ^ 5 = Q ^ 3 * (2 * Q) ^ 2 by ring, show 4 * (c * q₁ * q₂) ^ 2 = (4 * (c * q₁) ^ 2) * q₂ ^ 2 by ring]
          exact Nat.mul_lt_mul_of_lt_of_lt (opposite_branch_pair_sq_gt_cube hQ13 hc2 (by omega) hQc (Nat.le_of_dvd (by positivity) hd₁) (by omega)) (Nat.pow_lt_pow_left (by omega : 2 * Q < q₂) (by decide))
        have hsq_lt : (c * q₁ * q₂) ^ 2 < p ^ (2 * k) := (by rw [show p ^ (2 * k) = (p ^ k) ^ 2 by rw [mul_comm, pow_mul]]; exact Nat.pow_lt_pow_left (by exact_mod_cast (show ((c * q₁ * q₂ : ℕ) : ℤ) < (p : ℤ) ^ k by push_cast; linarith)) (by decide))
        omega
    exact ⟨by omega, fun _ ↦ h5_tight⟩
  · refine ⟨?_, fun hsame ↦ absurd ⟨dvd_trans (dvd_pow_self p (by omega)) ((Nat.modEq_iff_dvd' hlt.le).mp hsame), dvd_trans (dvd_pow_self p (by omega)) hopp⟩ (phi3_pair_not_both_uhp (by omega) hlt.le (dvd_trans (dvd_pow_self p (by omega)) hd₁))⟩
    by_contra hge
    have hQ5_ge : 13 * p ^ (2 * k) ≤ Q ^ 5 := le_trans (Nat.mul_le_mul_right _ hp13) (by rw [← pow_succ', ← pow_mul, mul_comm a₀ 5]; exact Nat.pow_le_pow_right hp.pos (by omega))
    have hdvdZ : (Q : ℤ) ∣ (c : ℤ) - sgn := by
      rw [show (c : ℤ) - sgn = (p : ℤ) ^ k - (c : ℤ) * (q₁ : ℤ) * ((q₁ + q₂ + 1 : ℕ) : ℤ) + (c : ℤ) * ((q₁ ^ 2 + q₁ + 1 : ℕ) : ℤ) by push_cast; linear_combination hceq]
      exact dvd_add (dvd_sub hQ_pk (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hopp) _)) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd₁) _)
    have hc_ge : Q - 1 ≤ c := by
      rcases hsgn with rfl | rfl
      · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c - 1 : ℕ) : ℤ) by zify [show 1 ≤ c by omega]; exact hdvdZ)); omega
      · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (Q : ℤ) ∣ ((c + 1 : ℕ) : ℤ) by push_cast; simpa only [sub_neg_eq_add] using hdvdZ)); omega
    have h144 : 144 * Q ^ 2 ≤ 169 * c ^ 2 := le_trans (by rw [show 144 * Q ^ 2 = (12 * Q) ^ 2 by ring, show 169 * (Q - 1) ^ 2 = (13 * (Q - 1)) ^ 2 by ring]; exact Nat.pow_le_pow_left (by omega) 2) (Nat.mul_le_mul_left 169 (Nat.pow_le_pow_left hc_ge 2))
    have hbig : 144 * Q ^ 5 < 676 * (c * q₁ * q₂) ^ 2 := by
      rw [show 144 * Q ^ 5 = (144 * Q ^ 2) * Q ^ 3 by ring, show 676 * (c * q₁ * q₂) ^ 2 = (169 * c ^ 2) * (4 * (q₁ * q₂) ^ 2) by ring]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h144) (Nat.mul_lt_mul_of_pos_left (opposite_branch_pair_sq_gt_cube hQ13 (by omega) (by omega) (Nat.le_of_dvd (by positivity) hd₁) (Nat.le_of_dvd (by positivity) hd₂) (Nat.le_of_dvd (by omega) hopp)) (by positivity))
    have hsmall : 676 * (c * q₁ * q₂) ^ 2 < 1352 * p ^ (2 * k) := lt_of_le_of_lt (Nat.mul_le_mul_left 676 (Nat.pow_le_pow_left hcq_le 2)) (by omega); nlinarith only [hbig, hsmall, hQ5_ge, hpk13]

/-- **Theorem A3 (Half-Factor Pair Five-Cap, Pure `ℕ`)**:
On a common half-factor `σ 1 (P.p ^ (k - 1))` or `(P.p ^ k + 1) / 2` (`5 ≤ P.α`, `k = (P.α + 1) / 2`),
distinct `q₁, q₂ ∈ eulerPreimagesSqfreeS P` satisfy `5 * min v₁ v₂ ≤ P.α + 1` (same branch `≤ P.α`). -/
theorem lock_b_half_factor_pair_five_cap {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
      ((q₁ ∣ σ 1 (P.p ^ (k - 1)) ∧ q₂ ∣ σ 1 (P.p ^ (k - 1))) ∨ (q₁ ∣ (P.p ^ k + 1) / 2 ∧ q₂ ∣ (P.p ^ k + 1) / 2)) →
      let a := min ((σ 1 (q₁ ^ 2)).factorization P.p) ((σ 1 (q₂ ^ 2)).factorization P.p)
      5 * a ≤ P.α + 1 ∧ (q₁ % P.p ^ a = q₂ % P.p ^ a → 5 * a ≤ P.α) := by
  intro k q₁ hq₁ q₂ hq₂ hne hsame a; have hk_eq : 2 * k = P.α + 1 := (by have := P.hα4; omega); have hk3 : 3 ≤ k := (by omega)
  by_cases ha0 : a = 0
  · rw [ha0]; exact ⟨by omega, fun _ ↦ by omega⟩
  · have hp13 : 13 ≤ P.p := p_ge_13_of_sqfreeS_mem_uhp P hq₁; set a₀ := min a k
    obtain ⟨hq₁p, hq₁o, hq₁3⟩ := odd_prime_of_mem_m_uhp hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
    obtain ⟨hq₂p, hq₂o, hq₂3⟩ := odd_prime_of_mem_m_uhp hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
    have hd₁ : P.p ^ a₀ ∣ q₁ ^ 2 + q₁ + 1 := dvd_trans (pow_dvd_pow P.p (le_trans (min_le_left _ _) (min_le_left _ _))) (sigma_sq_eq_phi3_uhp hq₁p ▸ Nat.ordProj_dvd _ P.p)
    have hd₂ : P.p ^ a₀ ∣ q₂ ^ 2 + q₂ + 1 := dvd_trans (pow_dvd_pow P.p (le_trans (min_le_left _ _) (min_le_right _ _))) (sigma_sq_eq_phi3_uhp hq₂p ▸ Nat.ordProj_dvd _ P.p)
    obtain ⟨c, sgn, hc_even, hc2, hsgn, hceq⟩ := half_factor_cofactor_uhp P hα5 {q₁, q₂}
      (fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ hq₁) fun h ↦ (Finset.mem_singleton.mp h) ▸ hq₂)
      (hsame.elim (fun ⟨h1, h2⟩ ↦ Or.inl fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ h1) fun h ↦ (Finset.mem_singleton.mp h) ▸ h2)
        (fun ⟨h1, h2⟩ ↦ Or.inr fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ h1) fun h ↦ (Finset.mem_singleton.mp h) ▸ h2))
    rw [Finset.prod_pair hne] at hceq
    have hcore : 5 * a₀ ≤ 2 * k ∧ (q₁ % P.p ^ a₀ = q₂ % P.p ^ a₀ → 5 * a₀ ≤ 2 * k - 1) := (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ half_factor_pair_five_core_uhp P.hp_prime hp13 hk3 (by omega) (min_le_right _ _) hq₁o hq₂o hq₁3 hlt hd₁ hd₂ hc_even hc2 hsgn (by linear_combination hceq))
      (fun hgt ↦ let h := half_factor_pair_five_core_uhp P.hp_prime hp13 hk3 (by omega) (min_le_right _ _) hq₂o hq₁o hq₂3 hgt hd₂ hd₁ hc_even hc2 hsgn (by linear_combination hceq); ⟨h.1, fun hm ↦ h.2 hm.symm⟩)
    have ha_eq : a = a₀ := (by dsimp only [a₀]; omega); rw [ha_eq]; exact ⟨by omega, fun hm ↦ by have := hcore.2 hm; omega⟩

private theorem drop_fact_uhp {S : Finset ℕ} {Q m₀ : ℕ} (h : 2 ^ (S.card - 1) * Nat.factorial (S.card - 1) * Q ^ (S.card - 1) * m₀ ≤ ∏ q ∈ S, q) :
    2 ^ (S.card - 1) * Q ^ (S.card - 1) * m₀ ≤ ∏ q ∈ S, q :=
  le_trans (by have h1 : 1 ≤ Nat.factorial (S.card - 1) := Nat.succ_le_of_lt (Nat.factorial_pos _); simpa only [mul_one] using Nat.mul_le_mul_right m₀ (Nat.mul_le_mul_right (Q ^ (S.card - 1)) (Nat.mul_le_mul_left (2 ^ (S.card - 1)) h1))) h

/-- **Theorem A4 (Half-Factor `m`-Prime Cap & Unconditional Flat-Regime Kill)**:
On a common half-factor (`5 ≤ P.α`), `T.card = 3 → 6 * a ≤ P.α + 1` and `4 ≤ T.card → 2 * T.card * a ≤ P.α - 1`,
yielding the unconditional flat-regime elimination `9 ≤ P.α → (eulerPreimagesSqfreeS P).card ≤ P.α - 1`. -/
theorem lock_b_half_factor_m_prime_cap_and_flat_kill {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    (∀ T : Finset ℕ, T ⊆ eulerPreimagesSqfreeS P → ((∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1))) ∨ (∀ q ∈ T, q ∣ (P.p ^ k + 1) / 2)) →
      ∀ a : ℕ, (∀ q ∈ T, a ≤ (σ 1 (q ^ 2)).factorization P.p) → (T.card = 3 → 6 * a ≤ P.α + 1) ∧ (4 ≤ T.card → 2 * T.card * a ≤ P.α - 1)) ∧
    (9 ≤ P.α → (eulerPreimagesSqfreeS P).card ≤ P.α - 1) := by
  intro k; have hk_eq : 2 * k = P.α + 1 := (by have := P.hα4; omega); have hk3 : 3 ≤ k := (by omega)
  have hmain : ∀ T : Finset ℕ, T ⊆ eulerPreimagesSqfreeS P → ((∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1))) ∨ (∀ q ∈ T, q ∣ (P.p ^ k + 1) / 2)) →
      ∀ a : ℕ, (∀ q ∈ T, a ≤ (σ 1 (q ^ 2)).factorization P.p) → (T.card = 3 → 6 * a ≤ P.α + 1) ∧ (4 ≤ T.card → 2 * T.card * a ≤ P.α - 1) := by
    intro T hT_sub hH a ha_le
    have hcore : ∀ (_ : 3 ≤ T.card) (a₀ : ℕ), 1 ≤ a₀ → a₀ ≤ k → a₀ ≤ a → ((T.card = 3 → 3 * a₀ ≤ k) ∧ (4 ≤ T.card → T.card * a₀ ≤ k - 1)) := fun hm3 a₀ ha₀1 ha₀k ha₀a ↦ by
      have hT : T.Nonempty := Finset.card_pos.mp (by omega); have ⟨q₀, hq₀T⟩ := hT
      have hp13 : 13 ≤ P.p := p_ge_13_of_sqfreeS_mem_uhp P (hT_sub hq₀T); set Q := P.p ^ a₀
      have hQ13 : 13 ≤ Q := le_trans hp13 (Nat.le_self_pow (by omega) P.p); have hpk13 : 13 ≤ P.p ^ k := le_trans hp13 (Nat.le_self_pow (by omega) P.p)
      have hpk_sq : (P.p ^ k + 1) ^ 2 < 2 * P.p ^ (2 * k) := (by rw [show P.p ^ (2 * k) = (P.p ^ k) ^ 2 by rw [mul_comm, pow_mul]]; nlinarith only [hpk13])
      have hT_odd : ∀ q ∈ T, Odd q ∧ 3 ≤ q := fun q hq ↦ let h := odd_prime_of_mem_m_uhp hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1; ⟨h.2.1, h.2.2⟩
      have hT_dvd : ∀ q ∈ T, Q ∣ q ^ 2 + q + 1 := fun q hq ↦ dvd_trans (pow_dvd_pow P.p (le_trans ha₀a (ha_le q hq))) (sigma_sq_eq_phi3_uhp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1) ▸ Nat.ordProj_dvd _ P.p)
      obtain ⟨c, sgn, hc_even, hc2, hsgn, hceq⟩ := half_factor_cofactor_uhp P hα5 T hT_sub hH
      have hcq_le : c * (∏ q ∈ T, q) ≤ P.p ^ k + 1 := (by exact_mod_cast (show ((c * (∏ q ∈ T, q) : ℕ) : ℤ) ≤ ((P.p ^ k + 1 : ℕ) : ℤ) by rw [Nat.cast_mul, Nat.cast_prod, hceq]; push_cast; rcases hsgn with rfl | rfl <;> linarith))
      have hc_sq : 16 * Q ≤ 21 * c ^ 2 := cofactor_sq_lower_uhp P.hp_prime hp13 ha₀1 ha₀k T hT hT_dvd hc_even hc2 hsgn hceq
      obtain ⟨A, B, hdisj, hunion, _, _, hopp, hA_prod, hB_prod⟩ := two_branch_ultrametric_partition P.hp_prime (by omega) ha₀1 T hT_odd hT_dvd
      have hcard_eq : A.card + B.card = T.card := (by rw [← Finset.card_union_of_disjoint hdisj, hunion]); have hprod_eq : (∏ q ∈ A, q) * (∏ q ∈ B, q) = ∏ q ∈ T, q := (by rw [← Finset.prod_union hdisj, hunion])
      have hsingle : ∀ S : Finset ℕ, S = T → ∀ hS : S.Nonempty, 2 ^ (S.card - 1) * Nat.factorial (S.card - 1) * Q ^ (S.card - 1) * S.min' hS ≤ ∏ q ∈ S, q → T.card * a₀ ≤ k - 1 := fun S hST hS hS_ge ↦ by
        subst hST; by_contra hge
        have hQ2m : P.p ^ (2 * k) ≤ Q ^ (2 * S.card) := (by rw [← pow_mul]; exact Nat.pow_le_pow_right P.hp_prime.pos (by have : k ≤ S.card * a₀ := (by omega); nlinarith))
        set m₀ := S.min' hS; have hm₀_sq : 9 * Q ≤ 13 * m₀ ^ 2 := (by have := (hT_odd m₀ (Finset.min'_mem S hS)).2; have := Nat.le_of_dvd (by positivity) (hT_dvd m₀ (Finset.min'_mem S hS)); nlinarith)
        have hsq : 4 ^ (S.card - 1) * Q ^ (2 * (S.card - 1)) * m₀ ^ 2 ≤ (∏ q ∈ S, q) ^ 2 := (by have := Nat.pow_le_pow_left (drop_fact_uhp hS_ge) 2; rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (S.card - 1) 2, pow_mul (2 : ℕ) 2, show (2 : ℕ) ^ 2 = 4 by decide] at this)
        have hexp : Q * Q * Q ^ (2 * (S.card - 1)) = Q ^ (2 * S.card) := (by rw [mul_assoc, ← pow_succ', ← pow_succ', show 2 * (S.card - 1) + 1 + 1 = 2 * S.card by omega])
        have h273 : 2304 * Q ^ (2 * S.card) ≤ 273 * (c * ∏ q ∈ S, q) ^ 2 := by
          rw [show 2304 * Q ^ (2 * S.card) = 16 * ((16 * Q) * (9 * Q) * Q ^ (2 * (S.card - 1))) by rw [← hexp]; ring]
          exact le_trans (Nat.mul_le_mul (le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : 2 ≤ S.card - 1))) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc_sq hm₀_sq)))
            (by rw [show 4 ^ (S.card - 1) * ((21 * c ^ 2) * (13 * m₀ ^ 2) * Q ^ (2 * (S.card - 1))) = 273 * c ^ 2 * (4 ^ (S.card - 1) * Q ^ (2 * (S.card - 1)) * m₀ ^ 2) by ring, show 273 * (c * ∏ q ∈ S, q) ^ 2 = 273 * c ^ 2 * (∏ q ∈ S, q) ^ 2 by ring]; exact Nat.mul_le_mul_left _ hsq)
        have hsmall : 273 * (c * ∏ q ∈ S, q) ^ 2 < 546 * P.p ^ (2 * k) := lt_of_le_of_lt (Nat.mul_le_mul_left 273 (Nat.pow_le_pow_left hcq_le 2)) (by omega); nlinarith only [h273, hsmall, hQ2m, hpk13]
      by_cases hA_ne : A.Nonempty
      · by_cases hB_ne : B.Nonempty
        · have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hA_ne; have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hB_ne; set a_min := A.min' hA_ne; set b_min := B.min' hB_ne
          have hT_prod_ge : 2 ^ (T.card - 2) * Q ^ (T.card - 2) * (a_min * b_min) ≤ ∏ q ∈ T, q := by
            rw [← hprod_eq, show T.card - 2 = (A.card - 1) + (B.card - 1) by omega, pow_add, pow_add, show 2 ^ (A.card - 1) * 2 ^ (B.card - 1) * (Q ^ (A.card - 1) * Q ^ (B.card - 1)) * (a_min * b_min) = (2 ^ (A.card - 1) * Q ^ (A.card - 1) * a_min) * (2 ^ (B.card - 1) * Q ^ (B.card - 1) * b_min) by ring]
            exact Nat.mul_le_mul (drop_fact_uhp (hA_prod hA_ne)) (drop_fact_uhp (hB_prod hB_ne))
          have hA1_pair : Q ^ 3 < 4 * (a_min * b_min) ^ 2 := by
            have haT : a_min ∈ T := hunion ▸ Finset.mem_union_left B (Finset.min'_mem A hA_ne); have hbT : b_min ∈ T := hunion ▸ Finset.mem_union_right A (Finset.min'_mem B hB_ne)
            exact opposite_branch_pair_sq_gt_cube hQ13 (by have := (hT_odd a_min haT).2; omega) (by have := (hT_odd b_min hbT).2; omega) (Nat.le_of_dvd (by positivity) (hT_dvd a_min haT)) (Nat.le_of_dvd (by positivity) (hT_dvd b_min hbT)) (Nat.le_of_dvd (by omega) (hopp a_min (Finset.min'_mem A hA_ne) b_min (Finset.min'_mem B hB_ne)))
          have h4sq : 4 ^ (T.card - 2) * Q ^ (2 * (T.card - 2)) * (4 * (a_min * b_min) ^ 2) ≤ 4 * (∏ q ∈ T, q) ^ 2 := (by have := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hT_prod_ge 2); rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (T.card - 2) 2, pow_mul (2 : ℕ) 2, show (2 : ℕ) ^ 2 = 4 by decide] at this; linarith)
          have hexp : Q * Q ^ (2 * (T.card - 2)) * Q ^ 3 = Q ^ (2 * T.card) := (by rw [← pow_succ', ← pow_add, show 2 * (T.card - 2) + 1 + 3 = 2 * T.card by omega])
          have h21_gt : 4 * 4 ^ (T.card - 2) * Q ^ (2 * T.card) < 21 * (c * ∏ q ∈ T, q) ^ 2 := Nat.lt_of_mul_lt_mul_left (a := 4) (by
            rw [show 4 * (4 * 4 ^ (T.card - 2) * Q ^ (2 * T.card)) = 4 ^ (T.card - 2) * ((16 * Q) * Q ^ (2 * (T.card - 2)) * Q ^ 3) by rw [← hexp]; ring]
            exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_sq)) (Nat.mul_lt_mul_of_pos_left hA1_pair (by positivity))) (pow_pos (by decide) _))
              (by rw [show 4 ^ (T.card - 2) * ((21 * c ^ 2) * Q ^ (2 * (T.card - 2)) * (4 * (a_min * b_min) ^ 2)) = 21 * c ^ 2 * (4 ^ (T.card - 2) * Q ^ (2 * (T.card - 2)) * (4 * (a_min * b_min) ^ 2)) by ring, show 4 * (21 * (c * ∏ q ∈ T, q) ^ 2) = 21 * c ^ 2 * (4 * (∏ q ∈ T, q) ^ 2) by ring]; exact Nat.mul_le_mul_left _ h4sq))
          have hsmall : 21 * (c * ∏ q ∈ T, q) ^ 2 < 42 * P.p ^ (2 * k) := lt_of_le_of_lt (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hcq_le 2)) (by omega)
          refine ⟨fun hm_eq3 ↦ by
            by_contra hge
            have hQ3 : 13 * P.p ^ k ≤ Q ^ 3 := le_trans (Nat.mul_le_mul_right _ hp13) (by rw [← pow_succ', ← pow_mul, mul_comm a₀ 3]; exact Nat.pow_le_pow_right P.hp_prime.pos (by omega))
            have hQ6 : 169 * P.p ^ (2 * k) ≤ Q ^ 6 := (by rw [show 169 * P.p ^ (2 * k) = (13 * P.p ^ k) ^ 2 by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num, show Q ^ 6 = (Q ^ 3) ^ 2 by ring]; exact Nat.pow_le_pow_left hQ3 2)
            rw [hm_eq3] at h21_gt; norm_num at h21_gt; nlinarith only [h21_gt, hsmall, hQ6, hpk13],
          fun hm4 ↦ by
            by_contra hge
            have hQ2m : P.p ^ (2 * k) ≤ Q ^ (2 * T.card) := (by rw [← pow_mul]; exact Nat.pow_le_pow_right P.hp_prime.pos (by have : k ≤ T.card * a₀ := (by omega); nlinarith))
            have h64 : 64 * Q ^ (2 * T.card) ≤ 4 * 4 ^ (T.card - 2) * Q ^ (2 * T.card) := (by rw [show 64 * Q ^ (2 * T.card) = 4 * 16 * Q ^ (2 * T.card) by ring]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))))
            nlinarith only [h21_gt, hsmall, hQ2m, h64, hpk13]⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hB_ne, Finset.union_empty] at hunion; have h := hsingle A hunion hA_ne (hA_prod hA_ne); exact ⟨fun hm3 ↦ by rw [hm3] at h; omega, fun _ ↦ h⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA_ne, Finset.empty_union] at hunion; have h := hsingle B hunion (hunion.symm ▸ hT) (hB_prod (hunion.symm ▸ hT)); exact ⟨fun hm3 ↦ by rw [hm3] at h; omega, fun _ ↦ h⟩
    refine ⟨fun hm3 ↦ if ha0 : a = 0 then by rw [ha0]; omega else by have h := (hcore (by omega) (min a k) (by omega) (min_le_right _ _) (min_le_left _ _)).1 hm3; have : a = min a k := (by omega); omega,
      fun hm4 ↦ if ha0 : a = 0 then by rw [ha0]; omega else by
        have h := (hcore (by omega) (min a k) (by omega) (min_le_right _ _) (min_le_left _ _)).2 hm4; have h4m : 4 * min a k ≤ k - 1 := le_trans (Nat.mul_le_mul_right _ hm4) h
        have ha_eq : a = min a k := (by omega); have h2 := Nat.mul_le_mul_left 2 h; rw [← mul_assoc] at h2; rw [ha_eq]; omega⟩
  refine ⟨hmain, fun hα9 ↦ ?_⟩
  have hk5 : 5 ≤ k := (by omega); set S := eulerPreimagesSqfreeS P; set S_A := S.filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1))); set S_B := S.filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)
  have hsub : S ⊆ S_A ∪ S_B := fun q hq ↦ ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).dvd_mul.mp ((sv2_half_split_uhp P) ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq).2.1 (P.v ^ 2))).elim
    (fun hA ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hA⟩)) (fun hB ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hB⟩))
  have hval1 : ∀ q ∈ S, 1 ≤ (σ 1 (q ^ 2)).factorization P.p := fun q hq ↦ (P.hp_prime.dvd_iff_one_le_factorization (sigma_pp_pos_uhp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) 2).ne').mp (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2; rwa [(Finset.mem_filter.mp hq).2.2, mul_one] at this)
  have hSA : S_A.card ≤ k - 1 := if h4 : 4 ≤ S_A.card then by have := (hmain S_A (Finset.filter_subset _ _) (Or.inl fun q hq ↦ (Finset.mem_filter.mp hq).2) 1 (fun q hq ↦ hval1 q (Finset.mem_filter.mp hq).1)).2 h4; omega else by omega
  have hSB : S_B.card ≤ k - 1 := if h4 : 4 ≤ S_B.card then by have := (hmain S_B (Finset.filter_subset _ _) (Or.inr fun q hq ↦ (Finset.mem_filter.mp hq).2) 1 (fun q hq ↦ hval1 q (Finset.mem_filter.mp hq).1)).2 h4; omega else by omega
  have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le S_A S_B); omega

/-! ### Block 3 — Multi-Level Ultrametric Tournament (`A5`) & 50/50 Half-Factor Tail Cap -/

private theorem tournament_core_uhp {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → ∀ hT : T.Nonempty, (∀ q ∈ T, Odd q ∧ 3 ≤ q) →
      let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p; (T.min' hT) * p ^ ((∑ q ∈ T, v q) - T.sup' hT v) ≤ 2 ^ (T.card - 1) * ∏ q ∈ T, q := by
  intro n; induction n with
  | zero => intro T hc hT; exact absurd hc (Finset.card_ne_zero.mpr hT)
  | succ m ih =>
    intro T hcard hT hT_odd v; cases m with
    | zero => obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard; simp only [Finset.min'_singleton, Finset.sum_singleton, Finset.sup'_singleton, Nat.sub_self, pow_zero, mul_one, Finset.card_singleton, one_mul, Finset.prod_singleton, le_refl]
    | succ j =>
      obtain ⟨q₀, hq₀T, hq₀_min⟩ := Finset.exists_min_image T v hT; set T' := T.erase q₀
      have hcard' : T'.card = j + 1 := (by rw [Finset.card_erase_of_mem hq₀T, hcard]; omega); have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hsup_eq : T'.sup' hT' v = T.sup' hT v := le_antisymm (Finset.sup'_le hT' v fun q hq ↦ Finset.le_sup' v (Finset.mem_of_mem_erase hq)) (by
        obtain ⟨q_max, hq_maxT, hq_max_eq⟩ := Finset.exists_mem_eq_sup' hT v; rw [hq_max_eq]
        by_cases hq_eq : q_max = q₀
        · obtain ⟨q₁, hq₁T'⟩ := hT'; have h1 := hq₀_min q₁ (Finset.mem_of_mem_erase hq₁T'); have h2 : v q₁ ≤ v q_max := hq_max_eq ▸ Finset.le_sup' v (Finset.mem_of_mem_erase hq₁T')
          rw [hq_eq] at h2 ⊢; exact le_trans (le_antisymm h2 h1).symm.le (Finset.le_sup' v hq₁T')
        · exact Finset.le_sup' v (Finset.mem_erase.mpr ⟨hq_eq, hq_maxT⟩))
      have hsum_eq : (∑ q ∈ T, v q) - T.sup' hT v = v q₀ + ((∑ q ∈ T', v q) - T'.sup' hT' v) := by
        have hsplit : ∑ q ∈ T, v q = v q₀ + ∑ q ∈ T', v q := (Finset.add_sum_erase T v hq₀T).symm
        obtain ⟨q₁, hq₁T', hq₁eq⟩ := Finset.exists_mem_eq_sup' hT' v; have : T'.sup' hT' v ≤ ∑ q ∈ T', v q := hq₁eq ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₁T'
        rw [hsplit, ← hsup_eq]; omega
      have hpair_le : ∀ x y : ℕ, x ∈ T → y ∈ T → x < y → v q₀ ≤ v x → v q₀ ≤ v y → p ^ v q₀ ≤ 2 * y := fun x y _ hy hxy hvx hvy ↦
        if hv0 : v q₀ = 0 then by rw [hv0, pow_zero]; have := (hT_odd y hy).2; omega else
          (phi3_pair_dichotomy_uhp hp hp5 (by omega) (dvd_trans (pow_dvd_pow p hvx) (Nat.ordProj_dvd _ p)) (dvd_trans (pow_dvd_pow p hvy) (Nat.ordProj_dvd _ p))).elim
            (fun hsame ↦ by have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hxy.le).mp hsame); omega) (fun hopp ↦ by have := Nat.le_of_dvd (by omega) hopp; omega)
      have hih := ih T' hcard' hT' (fun q hq ↦ hT_odd q (Finset.mem_of_mem_erase hq)); rw [hcard'] at hih
      rw [hsum_eq, pow_add, hcard, ← Finset.mul_prod_erase T (fun q ↦ q) hq₀T, show j + 2 - 1 = j + 1 by omega, pow_succ']
      by_cases hq₀_is_min : q₀ = T.min' hT
      · have hq₀_lt : q₀ < T'.min' hT' := lt_of_le_of_ne (hq₀_is_min ▸ Finset.min'_le T _ (Finset.mem_of_mem_erase (Finset.min'_mem T' hT'))) (Finset.ne_of_mem_erase (Finset.min'_mem T' hT')).symm
        have hstep := hpair_le q₀ (T'.min' hT') hq₀T (Finset.mem_of_mem_erase (Finset.min'_mem T' hT')) hq₀_lt le_rfl (hq₀_min _ (Finset.mem_of_mem_erase (Finset.min'_mem T' hT')))
        rw [← hq₀_is_min, show q₀ * (p ^ v q₀ * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v)) = q₀ * p ^ v q₀ * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v) by ring]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q₀ hstep)) (by rw [show q₀ * (2 * T'.min' hT') * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v) = 2 * q₀ * (T'.min' hT' * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v)) by ring, show 2 * 2 ^ j * (q₀ * ∏ q ∈ T', q) = 2 * q₀ * (2 ^ j * ∏ q ∈ T', q) by ring]; exact Nat.mul_le_mul_left _ hih)
      · have hmin_eq : T'.min' hT' = T.min' hT := le_antisymm (Finset.min'_le T' _ (Finset.mem_erase.mpr ⟨Ne.symm hq₀_is_min, Finset.min'_mem T hT⟩)) (Finset.le_min' T' hT' (T.min' hT) fun q hq ↦ Finset.min'_le T q (Finset.mem_of_mem_erase hq))
        have hstep := hpair_le (T.min' hT) q₀ (Finset.min'_mem T hT) hq₀T (lt_of_le_of_ne (Finset.min'_le T q₀ hq₀T) (Ne.symm hq₀_is_min)) (hq₀_min _ (Finset.min'_mem T hT)) le_rfl
        rw [show T.min' hT * (p ^ v q₀ * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v)) = p ^ v q₀ * (T'.min' hT' * p ^ ((∑ q ∈ T', v q) - T'.sup' hT' v)) by rw [hmin_eq]; ring, show 2 * 2 ^ j * (q₀ * ∏ q ∈ T', q) = (2 * q₀) * (2 ^ j * ∏ q ∈ T', q) by ring]
        exact Nat.mul_le_mul hstep hih

/-- **Theorem A5 (Multi-Level Ultrametric Tournament & 50/50 Half-Factor Tail Cap)**:
For nonempty `T ⊆ eulerPreimagesSqfreeS P`, `(T.min' hT) * P.p ^ (V(T) - vmax) ≤ 2 ^ (T.card - 1) * ∏ T`,
and on each half-factor `H_A, H_B`, the non-maximal tail satisfies `V(T) - vmax ≤ k - 1 + (T.card - 1) / 3`. -/
theorem multi_level_ultrametric_tournament_bound {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (T : Finset ℕ) (hT_sub : T ⊆ eulerPreimagesSqfreeS P) (hT : T.Nonempty) :
    let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ 2)).factorization P.p; let vmax : ℕ := T.sup' hT v; let k : ℕ := (P.α + 1) / 2
    (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * ∏ q ∈ T, q ∧
    ((∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1))) → (P.p - 1) * (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * (P.p ^ k - 1) ∧ eulerPreimagesValSum P T - vmax ≤ k - 1 + (T.card - 1) / 3) ∧
    ((∀ q ∈ T, q ∣ (P.p ^ k + 1) / 2) → 2 * (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * (P.p ^ k + 1) ∧ eulerPreimagesValSum P T - vmax ≤ k - 1 + (T.card - 1) / 3) := by
  intro v vmax k; have ⟨q₀, hq₀T⟩ := hT; have hp13 : 13 ≤ P.p := p_ge_13_of_sqfreeS_mem_uhp P (hT_sub hq₀T)
  have hk1 : 1 ≤ k := (by have := P.hα4; dsimp only [k]; omega); have hpk13 : 13 ≤ P.p ^ k := le_trans hp13 (Nat.le_self_pow (by omega) P.p)
  have hpr : ∀ q ∈ T, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1
  have hT_odd : ∀ q ∈ T, Odd q ∧ 3 ≤ q := fun q hq ↦ let h := odd_prime_of_mem_m_uhp hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1; ⟨h.2.1, h.2.2⟩
  have hVeq : eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p := (by unfold eulerPreimagesValSum; exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp (hT_sub hq)).2.2, mul_one, sigma_sq_eq_phi3_uhp (hpr q hq)])
  have hbase : (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * ∏ q ∈ T, q := by
    have hsup_eq : vmax = T.sup' hT (fun q ↦ (q ^ 2 + q + 1).factorization P.p) := Finset.sup'_congr hT rfl fun q hq ↦ (by dsimp only [v]; rw [sigma_sq_eq_phi3_uhp (hpr q hq)])
    rw [hVeq, hsup_eq]; exact tournament_core_uhp P.hp_prime (by omega) T.card T rfl hT hT_odd
  have h2pow : 2 ^ (T.card - 1) ≤ 4 * P.p ^ ((T.card - 1) / 3) := (by set m := T.card - 1; rw [show 2 ^ m = (2 ^ 3) ^ (m / 3) * 2 ^ (m % 3) by rw [← pow_mul, ← pow_add, Nat.div_add_mod], mul_comm 4]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (le_trans (Nat.pow_le_pow_right (by decide) (by omega : m % 3 ≤ 2)) (by decide)))
  have hmin3 : 3 ≤ T.min' hT := (hT_odd (T.min' hT) (Finset.min'_mem T hT)).2
  have hexp_of : 2 * (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * (P.p ^ k + 1) → eulerPreimagesValSum P T - vmax ≤ k - 1 + (T.card - 1) / 3 := fun hmul ↦ by
    have hlt : 6 * P.p ^ (eulerPreimagesValSum P T - vmax) < 6 * P.p ^ (k + (T.card - 1) / 3) :=
      lt_of_le_of_lt (le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ 2 * T.min' hT)) hmul) (Nat.mul_le_mul_right _ h2pow))
        (by rw [show 4 * P.p ^ ((T.card - 1) / 3) * (P.p ^ k + 1) = P.p ^ ((T.card - 1) / 3) * (4 * (P.p ^ k + 1)) by ring, show 6 * P.p ^ (k + (T.card - 1) / 3) = P.p ^ ((T.card - 1) / 3) * (6 * P.p ^ k) by rw [pow_add]; ring]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos P.hp_prime.pos _))
    have := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp (Nat.lt_of_mul_lt_mul_left hlt); omega
  refine ⟨hbase, fun hA ↦ ?_, fun hB ↦ ?_⟩
  · have hprod_le : (P.p - 1) * (∏ q ∈ T, q) ≤ P.p ^ k - 1 := (by have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega] at hg; have := Nat.mul_le_mul_left (P.p - 1) (Nat.le_of_dvd (sigma_pp_pos_uhp P.hp_prime (k - 1)) (prod_primes_dvd_uhp T hpr hA)); omega)
    have hmulA : (P.p - 1) * (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * (P.p ^ k - 1) :=
      le_trans (b := (P.p - 1) * (2 ^ (T.card - 1) * ∏ q ∈ T, q)) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbase) (by rw [show (P.p - 1) * (2 ^ (T.card - 1) * ∏ q ∈ T, q) = 2 ^ (T.card - 1) * ((P.p - 1) * ∏ q ∈ T, q) by ring]; exact Nat.mul_le_mul_left _ hprod_le)
    exact ⟨hmulA, hexp_of (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ P.p - 1))) (le_trans hmulA (Nat.mul_le_mul_left _ (by omega))))⟩
  · have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
    have hprod_le : 2 * (∏ q ∈ T, q) ≤ P.p ^ k + 1 := (by have := Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega : 0 < (P.p ^ k + 1) / 2) (prod_primes_dvd_uhp T hpr hB)); omega)
    have hmulB : 2 * (T.min' hT) * P.p ^ (eulerPreimagesValSum P T - vmax) ≤ 2 ^ (T.card - 1) * (P.p ^ k + 1) :=
      le_trans (b := 2 * (2 ^ (T.card - 1) * ∏ q ∈ T, q)) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbase) (by rw [show 2 * (2 ^ (T.card - 1) * ∏ q ∈ T, q) = 2 ^ (T.card - 1) * (2 * ∏ q ∈ T, q) by ring]; exact Nat.mul_le_mul_left _ hprod_le)
    exact ⟨hmulB, hexp_of hmulB⟩

/-! ### Block 4 — Cycle-Cover Impossibility in `S_{sv1}` (`A6`) & Anti-Spoof Filter (`A7`) -/

private theorem sigma_prod_prime_pows_uhp (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ q ∈ S, q.Prime) : σ 1 (∏ q ∈ S, q ^ f q) = ∏ q ∈ S, σ 1 (q ^ f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, ArithmeticFunction.isMultiplicative_sigma.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.prod_right fun r hr ↦ ((Nat.coprime_primes (hS a (Finset.mem_insert_self a s)) (hS r (Finset.mem_insert_of_mem hr))).mpr fun h ↦ ha (h ▸ hr)).pow _ _), ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)]

/-- **Theorem A6 (Impossibility of Any Cycle Cover in `S_{sv1}`, Valid for All `P.v ≥ 1`)**:
Any nonempty `C ⊆ eulerPreimagesSqfreeS P` carrying an injective derangement `π : C → C` with
`π q ∣ q ^ 2 + q + 1` satisfies `3 ∉ C` and
`3 ^ C.card * P.p ^ (∑ q ∈ C, (q ^ 2 + q + 1).factorization P.p) < P.p ^ P.α`. -/
theorem sigma_sv1_cycle_cover_impossibility {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (C : Finset ℕ) (hC_sub : C ⊆ eulerPreimagesSqfreeS P) (_hC : C.Nonempty)
    (hcyc : ∃ π : ℕ → ℕ, Set.InjOn π C ∧ ∀ q ∈ C, π q ∈ C ∧ π q ≠ q ∧ π q ∣ q ^ 2 + q + 1) :
    3 ∉ C ∧ 3 ^ C.card * P.p ^ (∑ q ∈ C, (q ^ 2 + q + 1).factorization P.p) < P.p ^ P.α := by
  classical
  obtain ⟨π, hInj, hMap⟩ := hcyc; have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega)
  have hC_m : C ⊆ P.m.primeFactors := fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hC_sub hq)).1).1
  have hC_pr : ∀ q ∈ C, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hC_m hq)
  have hC_e1 : ∀ q ∈ C, P.m.factorization q = 1 := fun q hq ↦ (Finset.mem_filter.mp (hC_sub hq)).2.2
  have hC_ne_p : ∀ q ∈ C, q ≠ P.p := fun q hq heq ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (heq ▸ Nat.dvd_of_mem_primeFactors (hC_m hq)))
  have h3_not : 3 ∉ C := fun h3C ↦ by
    have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp (by have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (hC_sub h3C)).1).2; rwa [hC_e1 3 h3C, mul_one, sigma_sq_eq_phi3_uhp Nat.prime_three] at h)
    exact hC_ne_p (π 3) (hMap 3 h3C).1 (((Nat.prime_dvd_prime_iff_eq (hC_pr (π 3) (hMap 3 h3C).1) (by norm_num)).mp (hMap 3 h3C).2.2).trans hp13.symm)
  have himg_eq : C.image π = C := Finset.eq_of_subset_of_card_le (fun y hy ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy; exact (hMap q hq).1) (by rw [Finset.card_image_of_injOn hInj])
  have hprod_π : ∏ q ∈ C, π q = ∏ q ∈ C, q := (by have h := Finset.prod_image (f := fun x : ℕ ↦ x) hInj; rw [himg_eq] at h; exact h.symm)
  have h3_dvd_phi3 : ∀ q ∈ C, 3 ∣ q ^ 2 + q + 1 := fun q hq ↦ (by obtain ⟨r, hrC, hrq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hq); exact (three_dvd_phi3_iff q).mpr ((phi3_prime_factor_mod_three (hC_pr q hq) (hrq ▸ (hMap r hrC).2.2)).resolve_left fun h3 ↦ h3_not (h3 ▸ hq)))
  have hprod_le : 3 ^ C.card * (∏ q ∈ C, q) * P.p ^ (∑ q ∈ C, (q ^ 2 + q + 1).factorization P.p) ≤ ∏ q ∈ C, (q ^ 2 + q + 1) := by
    have hdvd := Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ by
      have hπ_in := (hMap q hq).1; have hπ_pr := hC_pr (π q) hπ_in
      exact ((((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr (by omega)).mul_left ((Nat.coprime_primes hπ_pr P.hp_prime).mpr (hC_ne_p (π q) hπ_in))).pow_right _).mul_dvd_of_dvd_of_dvd (((Nat.coprime_primes Nat.prime_three hπ_pr).mpr fun h ↦ h3_not (h ▸ hπ_in)).mul_dvd_of_dvd_of_dvd (h3_dvd_phi3 q hq) (hMap q hq).2.2) (Nat.ordProj_dvd _ P.p)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hprod_π, Finset.prod_pow_eq_pow_sum] at hdvd; exact Nat.le_of_dvd (Finset.prod_pos fun q _ ↦ by positivity) hdvd
  obtain ⟨q₀, hq₀m, hq₀_ge2⟩ : ∃ q₀ ∈ P.m.primeFactors, 2 ≤ P.m.factorization q₀ := (by by_contra hno; exact no_odd_perfect_squarefree_m n hodd hperf P fun q hq ↦ by by_contra hgt; exact hno ⟨q, hq, by omega⟩)
  set R := P.m.primeFactors \ C; have hq₀R : q₀ ∈ R := Finset.mem_sdiff.mpr ⟨hq₀m, fun h ↦ by have := hC_e1 q₀ h; omega⟩
  have hdisj : Disjoint C R := Finset.disjoint_sdiff; have hunion : C ∪ R = P.m.primeFactors := Finset.union_sdiff_of_subset hC_m
  have hm_eq : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := (by rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_pos.ne')
  have hm2 : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := (by conv_lhs => rw [← hm_eq, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm])
  have hσm2 : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := (by rw [hm2]; exact sigma_prod_prime_pows_uhp _ _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq)
  have hR_lt : ∏ q ∈ R, q ^ (2 * P.m.factorization q) < ∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← Finset.mul_prod_erase R _ hq₀R, ← Finset.mul_prod_erase R _ hq₀R]
    exact Nat.mul_lt_mul_of_lt_of_le' (pow_lt_sigma_pp_uhp (Nat.prime_of_mem_primeFactors hq₀m) (by omega)) (Finset.prod_le_prod fun q hq ↦ by
      have hqm := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1; have hqp := Nat.prime_of_mem_primeFactors hqm
      have := (hqp.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm); exact (pow_lt_sigma_pp_uhp hqp (by omega)).le)
      (Finset.prod_pos fun q hq ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1).pos _)
  have hC_sq : (∏ q ∈ C, q) ^ 2 = ∏ q ∈ C, q ^ (2 * P.m.factorization q) := (by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun q hq ↦ by rw [hC_e1 q hq, mul_one])
  have hC_σ : ∏ q ∈ C, (q ^ 2 + q + 1) = ∏ q ∈ C, σ 1 (q ^ (2 * P.m.factorization q)) := Finset.prod_congr rfl fun q hq ↦ by rw [hC_e1 q hq, mul_one, sigma_sq_eq_phi3_uhp (hC_pr q hq)]
  have hmiracle : σ 1 (P.p ^ P.α) * (∏ q ∈ C, (q ^ 2 + q + 1)) < 2 * P.p ^ P.α * (∏ q ∈ C, q) ^ 2 := by
    refine Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ R, q ^ (2 * P.m.factorization q)) ?_
    calc (σ 1 (P.p ^ P.α) * (∏ q ∈ C, (q ^ 2 + q + 1))) * (∏ q ∈ R, q ^ (2 * P.m.factorization q))
        < (σ 1 (P.p ^ P.α) * (∏ q ∈ C, (q ^ 2 + q + 1))) * (∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q))) := Nat.mul_lt_mul_of_pos_left hR_lt (Nat.mul_pos (sigma_pp_pos_uhp P.hp_prime P.α) (Finset.prod_pos fun q _ ↦ by positivity))
      _ = 2 * P.p ^ P.α * P.m ^ 2 := by rw [mul_assoc, hC_σ, ← Finset.prod_union hdisj, hunion, ← hσm2, P.hsigma_p, P.hsigma_m]; dsimp only [OddPerfectParams.m]; ring
      _ = (2 * P.p ^ P.α * (∏ q ∈ C, q) ^ 2) * (∏ q ∈ R, q ^ (2 * P.m.factorization q)) := by rw [hm2, ← hunion, Finset.prod_union hdisj, ← hC_sq]; ring
  have hprod_le_sv2 : ∏ q ∈ C, q ≤ P.s * P.v ^ 2 := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) (dvd_trans (prod_primes_dvd_uhp C hC_pr fun q hq ↦ (Finset.mem_filter.mp (hC_sub hq)).2.1) (dvd_mul_right P.s (P.v ^ 2)))
  refine ⟨h3_not, Nat.lt_of_mul_lt_mul_left (a := 2 * (∏ q ∈ C, q) ^ 2) (lt_of_le_of_lt ?_ (by rw [show (2 * (∏ q ∈ C, q) ^ 2) * P.p ^ P.α = 2 * P.p ^ P.α * (∏ q ∈ C, q) ^ 2 by ring]; exact hmiracle))⟩
  set V := ∑ q ∈ C, (q ^ 2 + q + 1).factorization P.p; set PC := ∏ q ∈ C, q
  rw [show 2 * PC ^ 2 * (3 ^ C.card * P.p ^ V) = (2 * PC) * (3 ^ C.card * PC * P.p ^ V) by ring, P.hsigma_p, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hprod_le_sv2) hprod_le

/-- **Theorem A7 (Anti-Spoof Filter on `descartesSpoof` & Sharpness of `A1`)**:
`descartesSpoof` (`radical = 3480477`, `¬ Nat.Perfect`, `22021 = 19 ^ 2 * 61`) admits 4 odd roots
`{2819, 4039, 17981, 19201}` of `X ^ 2 + X + 1 ≡ 0 [MOD 22021]`, breaking 2-branch packing;
`opposite_branch_pair_sq_gt_cube` fails at `P = 7, x = y = 3`. -/
theorem descartesSpoof_ultrametric_filter :
    radical (spoofValue descartesSpoof).natAbs = 3480477 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (let R : Finset ℕ := {2819, 4039, 17981, 19201}
     R.card = 4 ∧ (∀ r ∈ R, Odd r ∧ r < 22021 ∧ 22021 ∣ r ^ 2 + r + 1) ∧ ¬ (22021 ∣ 4039 - 2819) ∧ ¬ (22021 ∣ 2819 + 4039 + 1) ∧
     ¬ ∃ A B : Finset ℕ, A ∪ B = R ∧ (∀ x ∈ A, ∀ y ∈ A, x % 22021 = y % 22021) ∧ (∀ x ∈ B, ∀ y ∈ B, x % 22021 = y % 22021)) ∧
    (2 ≤ 3 ∧ 7 ≤ 3 ^ 2 + 3 + 1 ∧ 7 ≤ 3 + 3 + 1 ∧ ¬ (7 ^ 3 < 4 * (3 * 3) ^ 2)) := by
  refine ⟨descartesSpoof_true_radical_eq_and_not_perfect.1, descartesSpoof_true_radical_eq_and_not_perfect.2, by norm_num, by decide, ?_, by decide⟩
  dsimp only; refine ⟨by decide, fun r hr ↦ ?_, by decide, by decide, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> [exact ⟨⟨1409, by decide⟩, by decide, ⟨361, by decide⟩⟩; exact ⟨⟨2019, by decide⟩, by decide, ⟨741, by decide⟩⟩; exact ⟨⟨8990, by decide⟩, by decide, ⟨14683, by decide⟩⟩; exact ⟨⟨9600, by decide⟩, by decide, ⟨16743, by decide⟩⟩]
  · rintro ⟨A, B, hAB, hA, hB⟩
    have hle1 : ∀ S : Finset ℕ, S ⊆ ({2819, 4039, 17981, 19201} : Finset ℕ) → (∀ x ∈ S, ∀ y ∈ S, x % 22021 = y % 22021) → S.card ≤ 1 := fun S hS hmod ↦
      Finset.card_le_one.mpr fun x hx y hy ↦ by
        have hxR := hS hx; have hyR := hS hy; have hm := hmod x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR hyR
        rcases hxR with rfl | rfl | rfl | rfl <;> rcases hyR with rfl | rfl | rfl | rfl <;> omega
    have hA1 := hle1 A (fun x hx ↦ hAB ▸ Finset.mem_union_left B hx) hA; have hB1 := hle1 B (fun x hx ↦ hAB ▸ Finset.mem_union_right A hx) hB
    have h4 : (4 : ℕ) ≤ A.card + B.card := le_trans (by rw [hAB]; decide) (Finset.card_union_le A B); omega

end Strategy.Proofs
