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

## Bloc 2 — Obstruction 3-adique de Kanold–McDaniel (`v_q(m) % 3 = 1`)
- `three_dvd_of_all_m_factorization_mod_three_eq_one` : si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1`,
  alors `3 ∣ n` (via la borne d'abondance sur le radical et un produit télescopique en `2 ^ (j + 2)`).
- `four_le_m_factorization_three_of_all_mod_three_eq_one` : sous la même hypothèse,
  `3 ∈ P.m.primeFactors ∧ 4 ≤ P.m.factorization 3 ∧ 3 ^ 8 ∣ n`.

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

/-! ### Auxiliaires communs pour `Φ_3(q) = 1 + q + q ^ 2` -/

private lemma phi3_eval_eq {q : ℕ} (hq : q.Prime) :
    (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 : ℕ) : ℤ) := by
  have hσ2 : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
    rw [sigma_one_prime_pow hq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hcyc := cyclotomic_sigma_factorization q 2 hq
  have hdiv3 : (2 + 1 : ℕ).divisors.erase 1 = {3} := by decide
  rw [hσ2, hdiv3, Finset.prod_singleton] at hcyc
  exact hcyc.symm

private lemma phi3_dvd_sigma_of_mod_three_eq_one {q e : ℕ} (hq : q.Prime) (he : e % 3 = 1) :
    1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * e)) := by
  have h3_dvd : 3 ∣ 2 * e + 1 := by omega
  have h3_mem : 3 ∈ (2 * e + 1).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h3_dvd, by omega⟩⟩
  have hdvd_Z : (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (2 * e)) : ℤ) := by
    rw [cyclotomic_sigma_factorization q (2 * e) hq]
    exact Finset.dvd_prod_of_mem _ h3_mem
  rw [phi3_eval_eq hq] at hdvd_Z
  exact Int.natCast_dvd_natCast.mp hdvd_Z

private lemma phi3_properties {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 → r = 3 ∨ r % 3 = 1) ∧
    (3 ∣ 1 + q + q ^ 2 ↔ q % 3 = 1) := by
  have hphi3 := phi3_eval_eq hq
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 → r = 3 ∨ r % 3 = 1 := by
    intro r hr hr_dvd
    have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) := by
      rw [hphi3]
      exact Int.natCast_dvd_natCast.mpr hr_dvd
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd (le_refl 3) hr hr_dvd_Z with
      hmod | ⟨hr_dvd_3, _, _⟩
    · exact Or.inr hmod
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)
  have h3_iff : 3 ∣ 1 + q + q ^ 2 ↔ q % 3 = 1 := by
    set t : ℕ := q / 3
    set s : ℕ := q % 3
    have hq_eq : q = 3 * t + s := by omega
    have hs_lt : s < 3 := Nat.mod_lt q (by decide)
    have hexpand : 1 + q + q ^ 2 = 3 * (t + 3 * t ^ 2 + 2 * t * s) + (1 + s + s ^ 2) := by
      rw [hq_eq]
      ring
    rw [hexpand, Nat.dvd_add_right (dvd_mul_right 3 _)]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with hs | hs | hs <;> rw [hs] <;> decide
  exact ⟨hprime_dvd, h3_iff⟩

private lemma exists_prime_mod_four_eq_three_of_mod_four_eq_three {M : ℕ} (hM : M % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ r % 4 = 3 := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    have hM_ne1 : M ≠ 1 := by omega
    set r : ℕ := M.minFac
    have hr_prime : r.Prime := Nat.minFac_prime hM_ne1
    have hr_dvd : r ∣ M := Nat.minFac_dvd M
    have hr_ne2 : r ≠ 2 := by
      intro h2
      have h2_dvd : 2 ∣ M := h2 ▸ hr_dvd
      omega
    have hr_odd : r % 2 = 1 := by
      have := hr_prime.eq_two_or_odd
      omega
    have hr4_cases : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hr4_cases with hr1 | hr3
    · set M' : ℕ := M / r
      have hM_eq : r * M' = M := Nat.mul_div_cancel' hr_dvd
      have hM'_pos : 0 < M' := by
        rcases Nat.eq_zero_or_pos M' with h0 | hp
        · rw [h0, mul_zero] at hM_eq; omega
        · exact hp
      have hM'_lt : M' < M := by
        have h2r : 2 ≤ r := hr_prime.two_le
        have : 2 * M' ≤ r * M' := Nat.mul_le_mul_right M' h2r
        omega
      have hM'_mod : M' % 4 = 3 := by
        have hmod : (r * M') % 4 = 3 := by rw [hM_eq]; exact hM
        rw [Nat.mul_mod, hr1, one_mul, Nat.mod_mod] at hmod
        exact hmod
      obtain ⟨p, hp, hp_dvd, hp4⟩ := ih M' hM'_lt hM'_mod
      exact ⟨p, hp, dvd_trans hp_dvd ⟨r, by rw [mul_comm, hM_eq]⟩, hp4⟩
    · exact ⟨r, hr_prime, hr_dvd, hr3⟩

private theorem sigma_m_sq_eq_prod_components {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos' {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

/-! ### Bloc 2 — Obstruction 3-adique de Kanold–McDaniel (`v_q(m) % 3 = 1`) -/

private theorem pairwise_lt_sort_se (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem list_getD_eq_getElem :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem t i d (Nat.lt_of_succ_lt_succ hi)

private theorem list_map_prod_eq_range_prod (L : List ℕ) (f : ℕ → ℕ) :
    (L.map f).prod = ∏ j ∈ Finset.range L.length, f (L.getD j 1) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero,
      Finset.prod_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem finset_prod_eq_range_sort_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ∏ j ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD j 1) := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [← list_map_prod_eq_range_prod, (hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

/-- **[Bloc 2a — Obstruction 3-adique de Kanold–McDaniel]** :
Si tous les facteurs premiers `q ∈ P.m.primeFactors` vérifient `P.m.factorization q % 3 = 1`,
alors `3 ∣ n`. -/
theorem three_dvd_of_all_m_factorization_mod_three_eq_one (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1) : 3 ∣ n := by
  by_contra h3
  have hq_mod3 : ∀ q ∈ P.m.primeFactors, q % 3 = 2 ∧ 5 ≤ q := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq
    have hq_ne3 : q ≠ 3 := by
      intro heq
      apply h3
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (heq ▸ Nat.dvd_of_mem_primeFactors hq) (by decide)) _
    have hq_not0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    have hq_not1 : q % 3 ≠ 1 := by
      intro h1
      have h3_phi : 3 ∣ 1 + q + q ^ 2 := (phi3_properties hq_prime hq_odd).2.mpr h1
      have hphi_σq : 1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        phi3_dvd_sigma_of_mod_three_eq_one hq_prime (hm q hq)
      have hσq_σm : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components P]
        exact Finset.dvd_prod_of_mem _ hq
      have h3_2n : 3 ∣ 2 * n :=
        dvd_trans (dvd_trans (dvd_trans h3_phi hphi_σq) hσq_σm) (sigma_m_sq_dvd_two_mul P)
      rcases Nat.prime_three.dvd_mul.mp h3_2n with h32 | h3n
      · exact absurd h32 (by decide)
      · exact h3 h3n
    have hmod2 : q % 3 = 2 := by omega
    have hodd_mod := Nat.odd_iff.mp hq_odd
    have h2le := hq_prime.two_le
    exact ⟨hmod2, by omega⟩
  have hp_ge13 : 13 ≤ P.p := by
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have hp_not0 : P.p % 3 ≠ 0 := fun h0 ↦
      hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    have hp_not2 : P.p % 3 ≠ 2 := by
      intro h2
      have h3_p1 : 3 ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have h3_m : 3 ∈ P.m.primeFactors :=
        prime_dvd_p_add_one_mem_m P Nat.prime_three (by decide) h3_p1
      apply h3
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h3_m) (by decide)) _
    have hp_mod1 : P.p % 3 = 1 := by omega
    have := P.hp4
    have := P.hp_prime.two_le
    omega
  have hphi_pow : ∀ q ∈ P.m.primeFactors,
      1 ≤ (1 + q + q ^ 2).factorization P.p ∧
      1 + q + q ^ 2 = P.p ^ (1 + q + q ^ 2).factorization P.p := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq
    have hq_info := hq_mod3 q hq
    set A : ℕ := 1 + q + q ^ 2
    have hA_gt1 : 1 < A := by dsimp only [A]; omega
    have hA_odd : Odd A := by
      obtain ⟨t, ht⟩ := hq_odd
      refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
      dsimp only [A]
      rw [ht]
      ring
    have hA_dvd_2n : A ∣ 2 * n := by
      have h1 : A ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        phi3_dvd_sigma_of_mod_three_eq_one hq_prime (hm q hq)
      have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components P]
        exact Finset.dvd_prod_of_mem _ hq
      exact dvd_trans (dvd_trans h1 h2) (sigma_m_sq_dvd_two_mul P)
    have hsub : A.primeFactors ⊆ {P.p} := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_A : r ∣ A := Nat.dvd_of_mem_primeFactors hr
      have hr_ne2 : r ≠ 2 := by
        intro h2
        have h2_A : 2 ∣ A := h2 ▸ hr_dvd_A
        have := Nat.odd_iff.mp hA_odd
        omega
      have hr_ne3 : r ≠ 3 := by
        intro h3r
        have h3_A : 3 ∣ A := h3r ▸ hr_dvd_A
        have := (phi3_properties hq_prime hq_odd).2.mp h3_A
        omega
      have hr_mod3 : r % 3 = 1 :=
        ((phi3_properties hq_prime hq_odd).1 r hr_prime hr_dvd_A).resolve_left hr_ne3
      rcases prime_dvd_two_mul_n_mem_or_eq_p P hr_prime hr_ne2 (dvd_trans hr_dvd_A hA_dvd_2n) with
        hreq | hr_m
      · exact Finset.mem_singleton.mpr hreq
      · exfalso
        have := (hq_mod3 r hr_m).1
        omega
    have hne : A.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hA_gt1
    have hpf_eq : A.primeFactors = {P.p} := by
      obtain ⟨r, hr⟩ := hne
      have hrp : r = P.p := Finset.mem_singleton.mp (hsub hr)
      apply Finset.Subset.antisymm hsub
      intro x hx
      rw [Finset.mem_singleton.mp hx, ← hrp]
      exact hr
    have hA_eq : A = P.p ^ A.factorization P.p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : A ≠ 0)]
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]
    have hk_ge1 : 1 ≤ A.factorization P.p := by
      have hp_mem : P.p ∈ A.primeFactors := by rw [hpf_eq]; exact Finset.mem_singleton_self P.p
      exact (P.hp_prime.dvd_iff_one_le_factorization (by omega : A ≠ 0)).mp
        (Nat.dvd_of_mem_primeFactors hp_mem)
    exact ⟨hk_ge1, hA_eq⟩
  set L : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hL_len_pos : 1 ≤ L.length := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    have heq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hlen : L.length = omega P.m := Finset.length_sort (· ≤ ·)
    omega
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_se P.m.primeFactors
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ P.m.primeFactors := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hk_ge : ∀ j (hj : j < L.length), j + 1 ≤ (1 + L[j] + L[j] ^ 2).factorization P.p := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (hphi_pow L[0] (hL_mem 0 hj)).1
    | succ j ih =>
      intro hj
      have hj' : j < L.length := by omega
      have hih := ih hj'
      have hlt_q : L[j] < L[j + 1] :=
        (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj' hj (by omega)
      have hlt_A : 1 + L[j] + L[j] ^ 2 < 1 + L[j + 1] + L[j + 1] ^ 2 := by
        have hsq : L[j] ^ 2 < L[j + 1] ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        omega
      rw [(hphi_pow L[j] (hL_mem j hj')).2, (hphi_pow L[j + 1] (hL_mem (j + 1) hj)).2] at hlt_A
      have hk_lt :
          (1 + L[j] + L[j] ^ 2).factorization P.p < (1 + L[j + 1] + L[j + 1] ^ 2).factorization P.p :=
        (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hlt_A
      omega
  have hq_lb : ∀ j (hj : j < L.length), 1 ≤ j → 2 ^ (j + 2) + 1 ≤ L[j] := by
    intro j hj hj1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hq5 : 5 ≤ L[m + 1] := (hq_mod3 L[m + 1] (hL_mem (m + 1) hj)).2
    have h128_lt : 2 * (2 ^ (m + 1 + 2)) ^ 2 < 13 ^ (m + 1 + 1) := by
      have h4_13 : 4 ^ m ≤ 13 ^ m := Nat.pow_le_pow_left (by decide) m
      have hLHS : 2 * (2 ^ (m + 1 + 2)) ^ 2 = 128 * 4 ^ m := by
        have hpow : (2 ^ (m + 1 + 2)) ^ 2 = (2 ^ 3) ^ 2 * (2 ^ 2) ^ m := by
          rw [show m + 1 + 2 = 3 + m by omega, pow_add, mul_pow, ← pow_mul 2 m 2, mul_comm m 2,
            pow_mul 2 2 m]
        rw [hpow]
        ring
      have hRHS : 13 ^ (m + 1 + 1) = 169 * 13 ^ m := by
        rw [show m + 1 + 1 = 2 + m by omega, pow_add]
        ring
      rw [hLHS, hRHS]
      calc
        128 * 4 ^ m ≤ 128 * 13 ^ m := Nat.mul_le_mul_left 128 h4_13
        _ < 169 * 13 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) m)
    have h13_le_A : 13 ^ (m + 1 + 1) ≤ 1 + L[m + 1] + L[m + 1] ^ 2 := by
      calc
        13 ^ (m + 1 + 1) ≤ P.p ^ (m + 1 + 1) := Nat.pow_le_pow_left hp_ge13 _
        _ ≤ P.p ^ (1 + L[m + 1] + L[m + 1] ^ 2).factorization P.p :=
            Nat.pow_le_pow_right P.hp_prime.pos (hk_ge (m + 1) hj)
        _ = 1 + L[m + 1] + L[m + 1] ^ 2 := (hphi_pow L[m + 1] (hL_mem (m + 1) hj)).2.symm
    have hA_lt_2q2 : 1 + L[m + 1] + L[m + 1] ^ 2 < 2 * L[m + 1] ^ 2 := by
      have hqsq : 5 * L[m + 1] ≤ L[m + 1] ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ hq5
      omega
    have hsq_lt : (2 ^ (m + 1 + 2)) ^ 2 < L[m + 1] ^ 2 := by omega
    have hlt : 2 ^ (m + 1 + 2) < L[m + 1] := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
    omega
  -- Produit télescopique sur les indices 1 ≤ j < t
  let N : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 1 t, L.getD j 1
  let D : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 1 t, (L.getD j 1 - 1)
  have htelesc : ∀ t, 1 ≤ t → t ≤ L.length →
      3 * 2 ^ (t + 1) * N t ≤ 4 * (2 ^ (t + 1) - 1) * D t := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htle
      by_cases ht0 : t = 0
      · subst ht0
        simp only [N, D, Finset.Ico_self, Finset.prod_empty, mul_one]
        decide
      · have ht_ge1 : 1 ≤ t := by omega
        have hih := ih ht_ge1 (by omega)
        have ht_lt : t < L.length := by omega
        have hget : L.getD t 1 = L[t] := list_getD_eq_getElem L t 1 ht_lt
        have hN_step : N (t + 1) = N t * L[t] := by
          dsimp only [N]
          rw [Finset.prod_Ico_succ_top ht_ge1, hget]
        have hD_step : D (t + 1) = D t * (L[t] - 1) := by
          dsimp only [D]
          rw [Finset.prod_Ico_succ_top ht_ge1, hget]
        have hq_ge : 2 ^ (t + 2) + 1 ≤ L[t] := hq_lb t ht_lt ht_ge1
        set B : ℕ := 2 ^ (t + 1)
        have hB4 : 4 ≤ B := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2B : 2 ^ (t + 2) = 2 * B := by
          dsimp only [B]
          rw [show t + 2 = (t + 1) + 1 by omega, pow_succ']
        set C : ℕ := B - 1
        have hC_pos : 0 < C := by omega
        have hB_eq : B = C + 1 := by omega
        have h2B1 : 2 ^ (t + 2) - 1 = 2 * C + 1 := by omega
        set a : ℕ := L[t] - 1
        have hq_eq : L[t] = a + 1 := by omega
        have ha_ge : 2 * C + 2 ≤ a := by omega
        have hstep_q : L[t] * (2 * C) ≤ a * (2 * C + 1) := by
          rw [hq_eq]
          have : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
          have : a * (2 * C + 1) = 2 * a * C + a := by ring
          omega
        have hmul : C * (3 * 2 ^ (t + 2) * N (t + 1)) ≤
            C * (4 * (2 ^ (t + 2) - 1) * D (t + 1)) := by
          rw [hN_step, hD_step, h2B1, h2B]
          calc
            C * (3 * (2 * B) * (N t * L[t]))
              = (3 * B * N t) * (L[t] * (2 * C)) := by ring
            _ ≤ (4 * C * D t) * (a * (2 * C + 1)) := Nat.mul_le_mul hih hstep_q
            _ = C * (4 * (2 * C + 1) * (D t * a)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hC_pos
  have hND_le : 3 * N L.length ≤ 4 * D L.length := by
    have htel := htelesc L.length hL_len_pos le_rfl
    have hsub_le : 2 ^ (L.length + 1) - 1 ≤ 2 ^ (L.length + 1) := Nat.sub_le _ 1
    have hmul : 2 ^ (L.length + 1) * (3 * N L.length) ≤
        2 ^ (L.length + 1) * (4 * D L.length) := by
      calc
        2 ^ (L.length + 1) * (3 * N L.length) = 3 * 2 ^ (L.length + 1) * N L.length := by ring
        _ ≤ 4 * (2 ^ (L.length + 1) - 1) * D L.length := htel
        _ ≤ 4 * 2 ^ (L.length + 1) * D L.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsub_le)
        _ = 2 ^ (L.length + 1) * (4 * D L.length) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) _)
  have hrange_split : Finset.range L.length = insert 0 (Finset.Ico 1 L.length) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 L.length := by
    simp only [Finset.mem_Ico]
    omega
  have hget0 : L.getD 0 1 = L[0]'(by omega) := list_getD_eq_getElem L 0 1 (by omega)
  have hrad_m_eq : radical P.m = L[0]'(by omega) * N L.length := by
    unfold radical
    have h := finset_prod_eq_range_sort_prod P.m.primeFactors id
    change ∏ q ∈ P.m.primeFactors, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
    rw [h, hrange_split, Finset.prod_insert h0_not_mem, hget0]
  have htot_m_eq : ∏ q ∈ P.m.primeFactors, (q - 1) = (L[0]'(by omega) - 1) * D L.length := by
    have h := finset_prod_eq_range_sort_prod P.m.primeFactors (· - 1)
    change ∏ q ∈ P.m.primeFactors, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
    rw [h, hrange_split, Finset.prod_insert h0_not_mem, hget0]
  have hrad_n_eq : radical n = P.p * (L[0]'(by omega) * N L.length) := by
    rw [(omega_and_radical_eq_of_params n P).2.2.2, hrad_m_eq]
  have htot_n_eq : (radical n).totient = (P.p - 1) * ((L[0]'(by omega) - 1) * D L.length) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1, htot_m_eq]
  have hq0_ge5 : 5 ≤ L[0]'(by omega) := (hq_mod3 _ (hL_mem 0 (by omega))).2
  have hp_rat : 12 * P.p ≤ 13 * (P.p - 1) := by omega
  have hq0_rat : 4 * L[0]'(by omega) ≤ 5 * (L[0]'(by omega) - 1) := by omega
  have hfinal : 144 * radical n ≤ 260 * (radical n).totient := by
    rw [htot_n_eq, hrad_n_eq]
    calc
      144 * (P.p * (L[0]'(by omega) * N L.length))
        = (12 * P.p) * ((4 * L[0]'(by omega)) * (3 * N L.length)) := by ring
      _ ≤ (13 * (P.p - 1)) * ((5 * (L[0]'(by omega) - 1)) * (4 * D L.length)) :=
          Nat.mul_le_mul hp_rat (Nat.mul_le_mul hq0_rat hND_le)
      _ = 260 * ((P.p - 1) * ((L[0]'(by omega) - 1) * D L.length)) := by ring
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  omega

/-- **[Bloc 2b — Minoration 3-adique `4 ≤ v_3(m)` et `3 ^ 8 ∣ n`]** :
Si tous les facteurs premiers `q ∈ P.m.primeFactors` vérifient `P.m.factorization q % 3 = 1`,
alors `3 ∈ P.m.primeFactors`, `4 ≤ P.m.factorization 3` et `3 ^ 8 ∣ n`. -/
theorem four_le_m_factorization_three_of_all_mod_three_eq_one (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1) :
    3 ∈ P.m.primeFactors ∧ 4 ≤ P.m.factorization 3 ∧ 3 ^ 8 ∣ n := by
  have h3_dvd_n : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P hm
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ P.m.primeFactors := by
    have h3_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3_dvd_n 2
    exact (prime_dvd_two_mul_n_mem_or_eq_p P Nat.prime_three (by decide) h3_2n).resolve_left
      hp_ne3.symm
  have h4_le : 4 ≤ P.m.factorization 3 := by
    by_contra hlt4
    have h3_mod1 : P.m.factorization 3 % 3 = 1 := hm 3 h3_mem
    have h3_eq1 : P.m.factorization 3 = 1 := by omega
    set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
    have hS_card : S.card ≤ 2 := by
      have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [sigma_m_sq_eq_prod_components P,
          Nat.factorization_prod_apply fun q hq ↦
            (sigma_prime_pow_pos' (Nat.prime_of_mem_primeFactors hq) _).ne']
      have hcard_le_sum : S.card ≤
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        have h1 : S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_filter] at hq
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
          have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq.1
          have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
            dvd_trans ((phi3_properties hq_prime hq_odd).2.mpr hq.2)
              (phi3_dvd_sigma_of_mod_three_eq_one hq_prime (hm q hq.1))
          have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
            exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos' hq_prime _).ne'⟩
          omega
        exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
        (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero P) (by have := hperf.2; omega)).mpr
          (sigma_m_sq_dvd_two_mul P) 3
      have h2n_3 : (2 * n).factorization 3 = 2 := by
        rw [factorization_two_mul_n_eq_two_mul_m hperf P Nat.prime_three (by decide) hp_ne3.symm,
          h3_eq1]
      omega
    have hstep : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 3 = 1 →
        r ∣ 1 + q + q ^ 2 → r = P.p ∨ r ∈ S := by
      intro q hq r hr hr3 hr_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have h1 : 1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        phi3_dvd_sigma_of_mod_three_eq_one hq_prime (hm q hq)
      have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components P]
        exact Finset.dvd_prod_of_mem _ hq
      have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans (dvd_trans hr_dvd h1) h2) (sigma_m_sq_dvd_two_mul P)
      rcases prime_dvd_two_mul_n_mem_or_eq_p P hr (by omega) hr_2n with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr3⟩)
    have hstep_mod4 : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 →
        r ∣ 1 + q + q ^ 2 → r ∈ S := by
      intro q hq r hr hr3 hr4 hr_dvd
      rcases hstep q hq r hr hr3 hr_dvd with rfl | hmem
      · have := P.hp4; omega
      · exact hmem
    have hstep_p1 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ 2 → r ∣ P.p + 1 → r ∈ S := by
      intro r hr hr3 hr2 hdvd
      exact Finset.mem_filter.mpr ⟨prime_dvd_p_add_one_mem_m P hr hr2 hdvd, hr3⟩
    have h13 : 13 = P.p ∨ 13 ∈ S := hstep 3 h3_mem 13 (by norm_num) (by norm_num) (by norm_num)
    rcases h13 with hp13 | h13_S
    · have h7_S : 7 ∈ S :=
        hstep_p1 7 (by norm_num) (by norm_num) (by decide) (by rw [← hp13]; norm_num)
      have h7_m : 7 ∈ P.m.primeFactors := (Finset.mem_filter.mp h7_S).1
      have h19_S : 19 ∈ S :=
        hstep_mod4 7 h7_m 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h19_m : 19 ∈ P.m.primeFactors := (Finset.mem_filter.mp h19_S).1
      have h127_S : 127 ∈ S :=
        hstep_mod4 19 h19_m 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3le := card_ge_three_of_mem h7_S h19_S h127_S (by decide) (by decide) (by decide)
      omega
    · have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_filter.mp h13_S).1
      have h61 : 61 = P.p ∨ 61 ∈ S :=
        hstep 13 h13_m 61 (by norm_num) (by norm_num) (by norm_num)
      rcases h61 with hp61 | h61_S
      · have h31_S : 31 ∈ S :=
          hstep_p1 31 (by norm_num) (by norm_num) (by decide) (by rw [← hp61]; norm_num)
        have h31_m : 31 ∈ P.m.primeFactors := (Finset.mem_filter.mp h31_S).1
        have h331_S : 331 ∈ S :=
          hstep_mod4 31 h31_m 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3le := card_ge_three_of_mem h13_S h31_S h331_S (by decide) (by decide) (by decide)
        omega
      · have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_filter.mp h61_S).1
        have h97 : 97 = P.p ∨ 97 ∈ S :=
          hstep 61 h61_m 97 (by norm_num) (by norm_num) (by norm_num)
        rcases h97 with hp97 | h97_S
        · have h7_S : 7 ∈ S :=
            hstep_p1 7 (by norm_num) (by norm_num) (by decide) (by rw [← hp97]; norm_num)
          have h3le := card_ge_three_of_mem h7_S h13_S h61_S (by decide) (by decide) (by decide)
          omega
        · have h3le := card_ge_three_of_mem h13_S h61_S h97_S (by decide) (by decide) (by decide)
          omega
  have h38_dvd : 3 ^ 8 ∣ n := by
    have h34_m : 3 ^ 4 ∣ P.m := (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos P).ne').mpr h4_le
    have h38_m2 : 3 ^ 8 ∣ P.m ^ 2 := by
      have : (3 ^ 4) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h34_m 2
      rwa [← pow_mul] at this
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right h38_m2 _
  exact ⟨h3_mem, h4_le, h38_dvd⟩

/-! ### Bloc 3 — Brauer (1943), branche `q₀ = 3` -/

/-- **[Bloc 3 — Brauer (1943), branche `q₀ = 3`]** :
Aucun nombre parfait impair ne vérifie `P.m.factorization 3 = 2` et `P.m.factorization q = 1`
pour tous les autres facteurs premiers `q ∈ P.m.primeFactors`. -/
theorem no_odd_perfect_brauer_q0_eq_three (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : P.m.factorization 3 = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ 3 → P.m.factorization q = 1) : False := by
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ P.m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
  have hS_card : S.card ≤ 4 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      rw [sigma_m_sq_eq_prod_components P,
        Nat.factorization_prod_apply fun q hq ↦
          (sigma_prime_pow_pos' (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hcard_le_sum : S.card ≤
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      have h1 : S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq.1
        have hq_ne3 : q ≠ 3 := by omega
        have hq_e1 : P.m.factorization q = 1 := hrest q hq.1 hq_ne3
        have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = 1 + q + q ^ 2 := by
          rw [hq_e1, mul_one, sigma_one_prime_pow hq_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [hσq_eq]
          exact (phi3_properties hq_prime hq_odd).2.mpr hq.2
        have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos' hq_prime _).ne'⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul P) 3
    have h2n_3 : (2 * n).factorization 3 = 4 := by
      rw [factorization_two_mul_n_eq_two_mul_m hperf P Nat.prime_three (by decide) hp_ne3.symm, h3]
    omega
  have h11_m : 11 ∈ P.m.primeFactors := by
    have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 121 := by
      rw [h3, show 2 * 2 = 4 by rfl, sigma_one_prime_pow Nat.prime_three 4]
      decide
    have h11_σm : 11 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components P]
      exact dvd_trans (by rw [hσ3]; norm_num) (Finset.dvd_prod_of_mem _ h3_mem)
    have h11_2n : 11 ∣ 2 * n := dvd_trans h11_σm (sigma_m_sq_dvd_two_mul P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p P (by norm_num) (by decide) h11_2n with hp11 | hmem
    · have := P.hp4; omega
    · exact hmem
  have hstep_mod4 : ∀ q ∈ P.m.primeFactors, q ≠ 3 → ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 →
      r ∣ 1 + q + q ^ 2 → r ∈ S := by
    intro q hq hq3 r hr hr3 hr4 hr_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = 1 + q + q ^ 2 := by
      rw [hrest q hq hq3, mul_one, sigma_one_prime_pow hq_prime 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hσq_σm : 1 + q + q ^ 2 ∣ σ 1 (P.m ^ 2) := by
      rw [← hσq_eq, sigma_m_sq_eq_prod_components P]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd hσq_σm) (sigma_m_sq_dvd_two_mul P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p P hr (by omega) hr_2n with rfl | hmem
    · have := P.hp4; omega
    · exact Finset.mem_filter.mpr ⟨hmem, hr3⟩
  have h7_S : 7 ∈ S :=
    hstep_mod4 11 h11_m (by decide) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19_S : 19 ∈ S :=
    hstep_mod4 11 h11_m (by decide) 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19_m : 19 ∈ P.m.primeFactors := (Finset.mem_filter.mp h19_S).1
  have h127_S : 127 ∈ S :=
    hstep_mod4 19 h19_m (by decide) 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h127_m : 127 ∈ P.m.primeFactors := (Finset.mem_filter.mp h127_S).1
  have h5419_S : 5419 ∈ S :=
    hstep_mod4 127 h127_m (by decide) 5419 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5419_m : 5419 ∈ P.m.primeFactors := (Finset.mem_filter.mp h5419_S).1
  obtain ⟨r, hr_prime, hr_dvd_M, hr4⟩ :=
    exists_prime_mod_four_eq_three_of_mod_four_eq_three (by norm_num : 9790327 % 4 = 3)
  have hM_dvd : 9790327 ∣ 1 + 5419 + 5419 ^ 2 := by norm_num
  have hr_dvd_phi : r ∣ 1 + 5419 + 5419 ^ 2 := dvd_trans hr_dvd_M hM_dvd
  have hr_ne3 : r ≠ 3 := by intro h; rw [h] at hr_dvd_M; norm_num at hr_dvd_M
  have hr_ne7 : r ≠ 7 := by intro h; rw [h] at hr_dvd_M; norm_num at hr_dvd_M
  have hr_ne19 : r ≠ 19 := by intro h; rw [h] at hr_dvd_M; norm_num at hr_dvd_M
  have hr_ne127 : r ≠ 127 := by intro h; rw [h] at hr_dvd_M; norm_num at hr_dvd_M
  have hr_ne5419 : r ≠ 5419 := by intro h; rw [h] at hr_dvd_M; norm_num at hr_dvd_M
  have hr3 : r % 3 = 1 :=
    ((phi3_properties (by norm_num) (by decide)).1 r hr_prime hr_dvd_phi).resolve_left hr_ne3
  have hr_S : r ∈ S := hstep_mod4 5419 h5419_m (by decide) r hr_prime hr3 hr4 hr_dvd_phi
  have h5le := card_ge_five_of_mem h7_S h19_S h127_S h5419_S hr_S
    (by decide) (by decide) (by decide) hr_ne7.symm
    (by decide) (by decide) hr_ne19.symm
    (by decide) hr_ne127.symm hr_ne5419.symm
  omega

end Strategy.Proofs
