module

public import Assumptions.Proofs.Sylvester
public import Strategy.Proofs.CyclotomicAndGraph
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.NagellLjunggren
import Mathlib.Tactic.NormNum.Prime

/-!
# Extensions inconditionnelles du théorème de Steuerwald (Kanold 1941, McDaniel 1970, Brauer 1943)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`, 100 % élémentaire sur `ℕ`) :

## Bloc 1 — Théorème de Kanold (1941) uniforme (`v_q(m) = 2`, soit `n = p ^ α * M ^ 4`)
- `no_odd_perfect_all_m_factorization_eq_two` : aucun nombre parfait impair ne vérifie
  `∀ q ∈ P.m.primeFactors, P.m.factorization q = 2`.

## Bloc 2 — Obstruction 3-adique de Kanold–McDaniel (`v_q(m) % 3 = 1`) et cas uniforme `v_q(m) = 4`
- `three_dvd_of_all_m_factorization_mod_three_eq_one` : si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1`,
  alors `3 ∣ n` (via la borne d'abondance sur le radical et une série télescopique `2 ^ (j + 5)`).
- `four_le_m_factorization_three_of_all_mod_three_eq_one` : sous la même hypothèse,
  `3 ∈ P.m.primeFactors ∧ 4 ≤ P.m.factorization 3 ∧ 3 ^ 8 ∣ n`.
- `no_odd_perfect_all_m_factorization_eq_four` (**McDaniel 1970 uniforme `e_q = 4`**, soit `n = p ^ α * M ^ 8`) :
  aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 4`.

## Bloc 3 — Brauer (1943), branche `q₀ = 3`
- `no_odd_perfect_brauer_q0_eq_three` : aucun nombre parfait impair ne vérifie
  `P.m.factorization 3 = 2` et `∀ q ∈ P.m.primeFactors, q ≠ 3 → P.m.factorization q = 1`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Auxiliaires communs (`private`) -/

private theorem m_pos {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_mul_eq_two_mul {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_ne_zero {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
    (pow_pos P.hu_pos 2)).ne'

private theorem sigma_m_sq_dvd_two_mul {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) ∣ 2 * n :=
  ⟨σ 1 (P.p ^ P.α), by rw [← sigma_mul_eq_two_mul P, mul_comm]⟩

private theorem sigma_p_dvd_two_mul {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n :=
  ⟨σ 1 (P.m ^ 2), (sigma_mul_eq_two_mul P).symm⟩

private theorem odd_of_mem_m_primeFactors {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem prime_dvd_finset_prod_exists {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem factorization_two_mul_n_eq_two_mul_m {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos P).ne'
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have h2_q : (2 : ℕ).factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hdvd)
  have hp_q : P.p.factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hdvd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_q, zero_add]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, hp_q, smul_zero, zero_add, smul_eq_mul]

private theorem prime_dvd_two_mul_n_mem_or_eq_p {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos P).ne'⟩)

private theorem prime_dvd_p_add_one_mem_m {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ P.p + 1) : r ∈ P.m.primeFactors := by
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hdvd hp1_dvd) (sigma_p_dvd_two_mul P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p P hr hr_ne2 hr_dvd_2n with rfl | hmem
  · exfalso
    exact hr.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hdvd)
  · exact hmem

private theorem card_ge_three_of_mem {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hbc),
      Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

private theorem card_ge_five_of_mem {S : Finset ℕ} {a b c d e : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hde),
      Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-! ### Bloc 1 — Théorème de Kanold (1941) uniforme (`e_q = 2` pour tout `q ∣ m`) -/

private lemma phi5_properties {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (Polynomial.cyclotomic 5 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 + q ^ 3 + q ^ 4 : ℕ) : ℤ) ∧
    (∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 → r = 5 ∨ r % 5 = 1) ∧
    (5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ↔ q % 5 = 1) ∧
    ¬ (25 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4) := by
  have hσ4 : σ 1 (q ^ 4) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    rw [sigma_one_prime_pow hq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hphi5 :
      (Polynomial.cyclotomic 5 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 + q ^ 3 + q ^ 4 : ℕ) : ℤ) := by
    have hcyc := cyclotomic_sigma_factorization q 4 hq
    have hdiv5 : (4 + 1 : ℕ).divisors.erase 1 = {5} := by decide
    rw [hσ4, hdiv5, Finset.prod_singleton] at hcyc
    exact hcyc.symm
  have hprime_dvd :
      ∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 → r = 5 ∨ r % 5 = 1 := by
    intro r hr hr_dvd
    have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic 5 ℤ).eval (q : ℤ) := by
      rw [hphi5]
      exact Int.natCast_dvd_natCast.mpr hr_dvd
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd (by decide : 3 ≤ 5) hr hr_dvd_Z
      with hmod | ⟨hr_dvd_5, _, _⟩
    · exact Or.inr hmod
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hr_dvd_5)
  have h5_iff : 5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ↔ q % 5 = 1 := by
    set t : ℕ := q / 5
    set s : ℕ := q % 5
    have hq_eq : q = 5 * t + s := by omega
    have hs_lt : s < 5 := Nat.mod_lt q (by decide)
    have hexpand :
        1 + q + q ^ 2 + q ^ 3 + q ^ 4 =
          5 * (t + 5 * t ^ 2 + 2 * t * s + 25 * t ^ 3 + 15 * t ^ 2 * s + 3 * t * s ^ 2 +
            125 * t ^ 4 + 100 * t ^ 3 * s + 30 * t ^ 2 * s ^ 2 + 4 * t * s ^ 3) +
          (1 + s + s ^ 2 + s ^ 3 + s ^ 4) := by
      rw [hq_eq]
      ring
    rw [hexpand, Nat.dvd_add_right (dvd_mul_right 5 _)]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with hs | hs | hs | hs | hs <;> rw [hs] <;> decide
  have hnot25 : ¬ (25 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4) := by
    intro h25
    have h5 : 5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := dvd_trans (by decide : 5 ∣ 25) h25
    have hq5 : q % 5 = 1 := h5_iff.mp h5
    set t : ℕ := q / 5
    have hq_eq : q = 5 * t + 1 := by omega
    have hexpand :
        1 + q + q ^ 2 + q ^ 3 + q ^ 4 =
          25 * (2 * t + 10 * t ^ 2 + 25 * t ^ 3 + 25 * t ^ 4) + 5 := by
      rw [hq_eq]
      ring
    rw [hexpand] at h25
    have h25_5 : 25 ∣ 5 := (Nat.dvd_add_right (dvd_mul_right 25 _)).mp h25
    omega
  exact ⟨hphi5, hprime_dvd, h5_iff, hnot25⟩

private theorem sigma_m_sq_eq_prod_phi5 {n : ℕ} (P : OddPerfectParams n)
    (hm2 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 2) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, (1 + q + q ^ 2 + q ^ 3 + q ^ 4) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hf : (P.m ^ 2).factorization q = 4 := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm2 q hq]
  rw [hf, sigma_one_prime_pow hq_prime 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private lemma kanold_case_not_five_dvd {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm2 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 2)
    (h5 : ¬ (5 ∣ n)) : False := by
  have h3_le_idx : 3 ≤ P.index :=
    (dris_two_thirds_equivalences n hodd P).1.mp (dris_two_thirds_bound n hodd hperf P)
  obtain ⟨r, hr_prime, hr_dvd_idx⟩ := Nat.exists_prime_and_dvd (by omega : P.index ≠ 1)
  have hr_dvd_gcd : r ∣ Nat.gcd (P.m ^ 2) (σ 1 (P.m ^ 2)) := by
    rw [P.hgcd_eq]
    exact hr_dvd_idx
  have hr_dvd_m : r ∣ P.m :=
    hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_gcd (Nat.gcd_dvd_left _ _))
  have hr_mem : r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, (m_pos P).ne'⟩
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := dvd_trans hr_dvd_gcd (Nat.gcd_dvd_right _ _)
  rw [sigma_m_sq_eq_prod_phi5 P hm2] at hr_dvd_σm
  obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_exists P.m.primeFactors _ hr_prime hr_dvd_σm
  have hphi5_q := phi5_properties (Nat.prime_of_mem_primeFactors hq_mem)
    (odd_of_mem_m_primeFactors hodd P hq_mem)
  rcases hphi5_q.2.1 r hr_prime hr_dvd_q with rfl | hr5
  · apply h5
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
  · have h5_dvd_r : 5 ∣ 1 + r + r ^ 2 + r ^ 3 + r ^ 4 :=
      (phi5_properties hr_prime (odd_of_mem_m_primeFactors hodd P hr_mem)).2.2.1.mpr hr5
    have hr_dvd_σm2 : 1 + r + r ^ 2 + r ^ 3 + r ^ 4 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_phi5 P hm2]
      exact Finset.dvd_prod_of_mem _ hr_mem
    have h5_2n : 5 ∣ 2 * n := dvd_trans (dvd_trans h5_dvd_r hr_dvd_σm2) (sigma_m_sq_dvd_two_mul P)
    rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5_2n with h52 | h5n
    · omega
    · exact h5 h5n

private lemma six_dvd_of_five_pow_mod_nine {k : ℕ} (hk : 5 ^ k % 9 = 1) : 6 ∣ k := by
  set q : ℕ := k / 6
  set r : ℕ := k % 6
  have hk_eq : k = 6 * q + r := by omega
  have hr_lt : r < 6 := Nat.mod_lt k (by decide)
  have h56 : 5 ^ 6 % 9 = 1 := by norm_num
  have hpow : 5 ^ k % 9 = 5 ^ r % 9 := by
    rw [hk_eq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (5 ^ 6) q 9, h56, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  rw [hpow] at hk
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega

private lemma kanold_case_euler_eq_five {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm2 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 2)
    (hp5 : P.p = 5) : False := by
  have h3_mem : 3 ∈ P.m.primeFactors :=
    prime_dvd_p_add_one_mem_m P Nat.prime_three (by decide) (by rw [hp5]; decide)
  have h3_dvd_n : 3 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h3_mem) (by decide)) _
  have h5_dvd_n : 5 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    rw [hp5]
    exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by have := P.hα4; omega)) _
  have h81_dvd_n : 81 ∣ n := by
    have h9_dvd_m : 3 ^ 2 ∣ P.m := by
      have hf := hm2 3 h3_mem
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos P).ne').mpr (by omega)
    have h81_m2 : 81 ∣ P.m ^ 2 := by
      have : (3 ^ 2) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h9_dvd_m 2
      simpa using this
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right h81_m2 _
  have h3_not_dvd_σm : ¬ (3 ∣ σ 1 (P.m ^ 2)) := by
    intro h3σ
    rw [sigma_m_sq_eq_prod_phi5 P hm2] at h3σ
    obtain ⟨q, hq_mem, h3q⟩ :=
      prime_dvd_finset_prod_exists P.m.primeFactors _ Nat.prime_three h3σ
    have hres :=
      (phi5_properties (Nat.prime_of_mem_primeFactors hq_mem)
        (odd_of_mem_m_primeFactors hodd P hq_mem)).2.1 3 Nat.prime_three h3q
    omega
  have hcop81 : Nat.Coprime 81 (σ 1 (P.m ^ 2)) := by
    have hcop3 : Nat.Coprime 3 (σ 1 (P.m ^ 2)) := Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_dvd_σm
    simpa using hcop3.pow_left 4
  have h81_dvd_σp : 81 ∣ σ 1 (P.p ^ P.α) := by
    have h81_2n : 81 ∣ σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
      rw [sigma_mul_eq_two_mul P]
      exact dvd_mul_of_dvd_right h81_dvd_n 2
    exact hcop81.dvd_of_dvd_mul_right h81_2n
  have h9_dvd_σp : 9 ∣ σ 1 (5 ^ P.α) := by
    rw [← hp5]
    exact dvd_trans (by decide : 9 ∣ 81) h81_dvd_σp
  have hgeom : 1 + 4 * σ 1 (5 ^ P.α) = 5 ^ (P.α + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 5) P.α
    simpa using h
  have h5_mod9 : 5 ^ (P.α + 1) % 9 = 1 := by
    rcases h9_dvd_σp with ⟨k, hk⟩
    rw [← hgeom, hk]
    omega
  have h6_dvd : 6 ∣ P.α + 1 := six_dvd_of_five_pow_mod_nine h5_mod9
  rcases h6_dvd with ⟨t, ht⟩
  have h5_mod7 : 5 ^ (P.α + 1) % 7 = 1 := by
    have h56 : 5 ^ 6 % 7 = 1 := by norm_num
    rw [ht, pow_mul, Nat.pow_mod, h56, one_pow]
    norm_num
  have h7_dvd_4σ : 7 ∣ 4 * σ 1 (5 ^ P.α) := by
    rw [← hgeom] at h5_mod7
    have hmod : (4 * σ 1 (5 ^ P.α)) % 7 = 0 := by
      clear *- h5_mod7
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have h7_prime : Nat.Prime 7 := by norm_num
  have h7_dvd_σp : 7 ∣ σ 1 (P.p ^ P.α) := by
    rw [hp5]
    rcases h7_prime.dvd_mul.mp h7_dvd_4σ with h74 | h7σ
    · exact absurd h74 (by decide)
    · exact h7σ
  have h7_dvd_n : 7 ∣ n := by
    have h7_2n : 7 ∣ 2 * n := dvd_trans h7_dvd_σp (sigma_p_dvd_two_mul P)
    rcases h7_prime.dvd_mul.mp h7_2n with h72 | h7n
    · exact absurd h72 (by decide)
    · exact h7n
  have h15_dvd : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd_n
  have h105_dvd : 105 ∣ n :=
    (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7_dvd_n
  exact sylvester_not_dvd_105 n hodd hperf h105_dvd

private lemma kanold_case_five_dvd_m {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm2 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 2)
    (h5_mem : 5 ∈ P.m.primeFactors) : False := by
  have hp_ne5 : P.p ≠ 5 := by
    intro h5
    exact (omega_and_radical_eq_of_params n P).2.1 (h5 ▸ h5_mem)
  set S₁ : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 5 = 1)
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, (1 + q + q ^ 2 + q ^ 3 + q ^ 4) :=
    sigma_m_sq_eq_prod_phi5 P hm2
  have hS₁_card : S₁.card ≤ 4 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 5 =
        ∑ q ∈ P.m.primeFactors, (1 + q + q ^ 2 + q ^ 3 + q ^ 4).factorization 5 := by
      rw [hσm_prod, Nat.factorization_prod_apply (fun q _ ↦ by positivity)]
    have hcard_le_sum : S₁.card ≤
        ∑ q ∈ P.m.primeFactors, (1 + q + q ^ 2 + q ^ 3 + q ^ 4).factorization 5 := by
      have h1 : S₁.card ≤ ∑ q ∈ S₁, (1 + q + q ^ 2 + q ^ 3 + q ^ 4).factorization 5 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have h5_dvd : 5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 :=
          (phi5_properties (Nat.prime_of_mem_primeFactors hq.1)
            (odd_of_mem_m_primeFactors hodd P hq.1)).2.2.1.mpr hq.2
        have hne0 : (1 + q + q ^ 2 + q ^ 3 + q ^ 4).factorization 5 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨by norm_num, h5_dvd, by positivity⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 5 ≤ (2 * n).factorization 5 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul P) 5
    have h2n_5 : (2 * n).factorization 5 = 4 := by
      rw [factorization_two_mul_n_eq_two_mul_m hperf P (by norm_num) (by decide) hp_ne5.symm,
        hm2 5 h5_mem]
    omega
  have hstep : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 5 = 1 →
      r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 → r = P.p ∨ r ∈ S₁ := by
    intro q hq r hr hr5 hr_dvd
    have hq_dvd_σm : 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd hq_dvd_σm) (sigma_m_sq_dvd_two_mul P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p P hr (by omega) hr_dvd_2n with hreq | hmem
    · exact Or.inl hreq
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr5⟩)
  have hstep_mod4 : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 5 = 1 → r % 4 = 3 →
      r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 → r ∈ S₁ := by
    intro q hq r hr hr5 hr4 hr_dvd
    rcases hstep q hq r hr hr5 hr_dvd with hreq | hmem
    · have := P.hp4; omega
    · exact hmem
  have h11_S1 : 11 ∈ S₁ :=
    hstep_mod4 5 h5_mem 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71_S1 : 71 ∈ S₁ :=
    hstep_mod4 5 h5_mem 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11_m : 11 ∈ P.m.primeFactors := (Finset.mem_filter.mp h11_S1).1
  have h71_m : 71 ∈ P.m.primeFactors := (Finset.mem_filter.mp h71_S1).1
  have h211_S1 : 211 ∈ S₁ :=
    hstep_mod4 71 h71_m 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h211_m : 211 ∈ P.m.primeFactors := (Finset.mem_filter.mp h211_S1).1
  have h2221 : 2221 = P.p ∨ 2221 ∈ S₁ :=
    hstep 71 h71_m 2221 (by norm_num) (by norm_num) (by norm_num)
  have h3221 : 3221 = P.p ∨ 3221 ∈ S₁ :=
    hstep 11 h11_m 3221 (by norm_num) (by norm_num) (by norm_num)
  have hall_in_five : ∀ r : ℕ, r = P.p ∨ r ∈ S₁ → r ∈ ({11, 71, 211, 2221, 3221} : Finset ℕ) := by
    rcases h2221 with hp2221 | h2221_S1
    · have h3221_S1 : 3221 ∈ S₁ := h3221.resolve_left (by omega)
      have hS₁_eq : S₁ = {11, 71, 211, 3221} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by simpa using hS₁_card)).symm
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      intro r hr
      rcases hr with rfl | hr_S1
      · rw [← hp2221]; simp
      · rw [hS₁_eq] at hr_S1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_S1 ⊢
        rcases hr_S1 with rfl | rfl | rfl | rfl <;> tauto
    · rcases h3221 with hp3221 | h3221_S1
      · have hS₁_eq : S₁ = {11, 71, 211, 2221} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by simpa using hS₁_card)).symm
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        intro r hr
        rcases hr with rfl | hr_S1
        · rw [← hp3221]; simp
        · rw [hS₁_eq] at hr_S1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_S1 ⊢
          rcases hr_S1 with rfl | rfl | rfl | rfl <;> tauto
      · exfalso
        have h5le := card_ge_five_of_mem h11_S1 h71_S1 h211_S1 h2221_S1 h3221_S1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        omega
  obtain ⟨r, hr_prime, hr_dvd_M⟩ := Nat.exists_prime_and_dvd (by norm_num : 398311621 ≠ 1)
  have hM_dvd_phi : 398311621 ∣ 1 + 211 + 211 ^ 2 + 211 ^ 3 + 211 ^ 4 := by norm_num
  have hr_dvd_phi : r ∣ 1 + 211 + 211 ^ 2 + 211 ^ 3 + 211 ^ 4 := dvd_trans hr_dvd_M hM_dvd_phi
  have hr_ne5 : r ≠ 5 := by
    intro h5
    rw [h5] at hr_dvd_M
    norm_num at hr_dvd_M
  have hr5 : r % 5 = 1 :=
    ((phi5_properties (by norm_num) (by decide)).2.1 r hr_prime hr_dvd_phi).resolve_left hr_ne5
  have hr_in : r ∈ ({11, 71, 211, 2221, 3221} : Finset ℕ) :=
    hall_in_five r (hstep 211 h211_m r hr_prime hr5 hr_dvd_phi)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
  rcases hr_in with rfl | rfl | rfl | rfl | rfl <;> norm_num at hr_dvd_M

/-- **[Théorème de Kanold (1941), cas uniforme `e_q = 2` (`v_q(n) = 4`)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` dont tous les facteurs premiers
de `m` apparaissent avec exposant exact `2` (soit `n = p ^ α * M ^ 4` avec `M` sans facteur carré). -/
theorem no_odd_perfect_all_m_factorization_eq_two (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm2 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 2) : False := by
  by_cases h5 : 5 ∣ n
  · rw [P.hn_eq] at h5
    rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5 with h5p | h5m2
    · have hp5 : P.p = 5 :=
        ((Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
          ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5p)).symm
      exact kanold_case_euler_eq_five hodd hperf P hm2 hp5
    · have h5_mem : 5 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr
          ⟨by norm_num, (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5m2, (m_pos P).ne'⟩
      exact kanold_case_five_dvd_m hodd hperf P hm2 h5_mem
  · exact kanold_case_not_five_dvd hodd hperf P hm2 h5

end Strategy.Proofs
