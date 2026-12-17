module

public import Strategy.Proofs.SteuerwaldExtended
public import Strategy.Proofs.ZelinskyAndRoberts
import Mathlib.Tactic.NormNum.Prime

/-!
# Obstructions sur les exposants pairs — Passe 1 (Kanold 1941 `v_q(m) = 3`)

Démontre intégralement en Lean 4 (**100 % sur `ℕ`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :

## Bloc 0 — Auxiliaires privés (`_ee`)
- Auxiliaires arithmétiques, cyclotomiques (`Φ_3`, `Φ_7`, `σ(q^26)`), télescopage de Brauer et
  factorisation de `contradiction_of_three_e1_and_mod3_e1_ee`.

## Bloc 1 (Passe 1) — Théorème de Kanold (1941) cubique uniforme
- `no_odd_perfect_all_m_factorization_eq_three` (`v_q(m) = 3` pour tout `q ∣ m`, soit
  `n = p ^ α * M ^ 6`).
  (Passe 2 : `forty_le_m_factorization_three_of_all_mod_twentyseven_eq_thirteen`,
  `no_odd_perfect_all_m_factorization_eq_thirteen`, `hagis_mcdaniel_cubic_three_dvd_and_cases`,
  fermeture complète de Brauer, `15 * rad(m) ≤ m`, bornes serrées sur `Ω(n)`, et filtre
  anti-*spoof* — différés au cycle suivant.)
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_ee`) -/

private theorem m_pos_ee {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_m_sq_ne_zero_ee {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
    (pow_pos P.hu_pos 2)).ne'

private theorem sigma_mul_eq_two_mul_ee {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_dvd_two_mul_ee {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) ∣ 2 * n :=
  ⟨σ 1 (P.p ^ P.α), by rw [← sigma_mul_eq_two_mul_ee P, mul_comm]⟩

private theorem sigma_p_dvd_two_mul_ee {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n :=
  ⟨σ 1 (P.m ^ 2), (sigma_mul_eq_two_mul_ee P).symm⟩

private theorem odd_of_mem_m_primeFactors_ee {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem prime_dvd_finset_prod_exists_ee {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem factorization_two_mul_n_eq_two_mul_m_ee {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_ee P).ne'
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

private theorem prime_dvd_two_mul_n_mem_or_eq_p_ee {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_ee P).ne'⟩)

private theorem prime_dvd_p_add_one_mem_m_ee {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ P.p + 1) : r ∈ P.m.primeFactors := by
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hdvd hp1_dvd) (sigma_p_dvd_two_mul_ee P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr hr_ne2 hr_dvd_2n with rfl | hmem
  · exfalso
    exact hr.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hdvd)
  · exact hmem

private theorem sigma_m_sq_eq_prod_components_ee {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_ee P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_ee {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_dvd_of_succ_dvd_ee {q a b : ℕ} (hq : q.Prime) (hdvd : a + 1 ∣ b + 1) :
    σ 1 (q ^ a) ∣ σ 1 (q ^ b) := by
  apply Int.natCast_dvd_natCast.mp
  rw [cyclotomic_sigma_factorization q a hq, cyclotomic_sigma_factorization q b hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (Nat.succ_ne_zero b) hdvd))

private theorem contradiction_of_abundancy_le_ee {a b c d : ℕ}
    (hab : 2 * b < a) (hle : c * a ≤ d * b) (hlt : d < 2 * c) : False := by
  have h1 : 2 * c * b < c * a := by
    have : 2 * c * b = c * (2 * b) := by ring
    rw [this]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp at hlt
    · exact Nat.mul_lt_mul_of_pos_left hab hc
  have h2 : d * b ≤ (2 * c) * b := Nat.mul_le_mul_right b (le_of_lt hlt)
  omega

private theorem card_ge_of_list_subset_ee {S : Finset ℕ} {L : List ℕ} {k : ℕ}
    (hlen : L.length = k) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) : k ≤ S.card := by
  classical
  have hsub' : L.toFinset ⊆ S := fun x hx ↦ hsub x (List.mem_toFinset.mp hx)
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub'

private lemma phi3_eval_ee {q : ℕ} (hq : q.Prime) :
    (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 : ℕ) : ℤ) := by
  have hσ2 : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
    rw [sigma_one_prime_pow hq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hcyc := cyclotomic_sigma_factorization q 2 hq
  have hdiv3 : (2 + 1 : ℕ).divisors.erase 1 = {3} := by decide
  rw [hσ2, hdiv3, Finset.prod_singleton] at hcyc
  exact hcyc.symm

private lemma phi3_dvd_sigma_of_mod_three_eq_one_ee {q e : ℕ} (hq : q.Prime) (he : e % 3 = 1) :
    1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * e)) := by
  have h3_dvd : 3 ∣ 2 * e + 1 := by omega
  have h3_mem : 3 ∈ (2 * e + 1).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h3_dvd, by omega⟩⟩
  have hdvd_Z : (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (2 * e)) : ℤ) := by
    rw [cyclotomic_sigma_factorization q (2 * e) hq]
    exact Finset.dvd_prod_of_mem _ h3_mem
  rw [phi3_eval_ee hq] at hdvd_Z
  exact Int.natCast_dvd_natCast.mp hdvd_Z

private lemma phi3_properties_ee {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 → r = 3 ∨ r % 3 = 1) ∧
    (3 ∣ 1 + q + q ^ 2 ↔ q % 3 = 1) := by
  have hphi3 := phi3_eval_ee hq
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

private lemma phi3_dvd_of_mod_ee {q a r : ℕ} (ha : q % r = a % r)
    (hmod : (1 + a + a ^ 2) % r = 0) : r ∣ 1 + q + q ^ 2 := by
  have hq : q ≡ a [MOD r] := ha
  have hsum : 1 + q + q ^ 2 ≡ 1 + a + a ^ 2 [MOD r] :=
    (Nat.ModEq.rfl.add hq).add (hq.pow 2)
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hsum; rw [hsum, hmod])

private lemma phi7_eval_ee {q : ℕ} (hq : q.Prime) :
    (Polynomial.cyclotomic 7 ℤ).eval (q : ℤ) =
      ((1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 : ℕ) : ℤ) := by
  have hσ6 : σ 1 (q ^ 6) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 := by
    rw [sigma_one_prime_pow hq 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hcyc := cyclotomic_sigma_factorization q 6 hq
  have hdiv7 : (6 + 1 : ℕ).divisors.erase 1 = {7} := by decide
  rw [hσ6, hdiv7, Finset.prod_singleton] at hcyc
  exact hcyc.symm

private lemma phi7_properties_ee {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (Polynomial.cyclotomic 7 ℤ).eval (q : ℤ) =
      ((1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 : ℕ) : ℤ) ∧
    (∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 →
      r = 7 ∨ r % 7 = 1) ∧
    (7 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 ↔ q % 7 = 1) := by
  have hphi7 := phi7_eval_ee hq
  have hprime_dvd :
      ∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 →
        r = 7 ∨ r % 7 = 1 := by
    intro r hr hr_dvd
    have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic 7 ℤ).eval (q : ℤ) := by
      rw [hphi7]
      exact Int.natCast_dvd_natCast.mpr hr_dvd
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd (by decide : 3 ≤ 7) hr hr_dvd_Z
      with hmod | ⟨hr_dvd_7, _, _⟩
    · exact Or.inr hmod
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hr_dvd_7)
  have h7_iff : 7 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 ↔ q % 7 = 1 := by
    set s : ℕ := q % 7
    have hs_lt : s < 7 := Nat.mod_lt q (by decide)
    have hq_mod : q ≡ s [MOD 7] := (Nat.mod_modEq q 7).symm
    have hsum_mod :
        1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 ≡
          1 + s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6 [MOD 7] :=
      ((((((Nat.ModEq.rfl.add hq_mod).add (hq_mod.pow 2)).add (hq_mod.pow 3)).add
        (hq_mod.pow 4)).add (hq_mod.pow 5)).add (hq_mod.pow 6))
    rw [Nat.dvd_iff_mod_eq_zero, hsum_mod, ← Nat.dvd_iff_mod_eq_zero]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases hcases with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] <;> decide
  exact ⟨hphi7, hprime_dvd, h7_iff⟩

private lemma phi7_dvd_of_mod_ee {q a r : ℕ} (ha : q % r = a % r)
    (hmod : (1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6) % r = 0) :
    r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 := by
  have hq : q ≡ a [MOD r] := ha
  have hsum :
      1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 ≡
        1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6 [MOD r] :=
    ((((((Nat.ModEq.rfl.add hq).add (hq.pow 2)).add (hq.pow 3)).add
      (hq.pow 4)).add (hq.pow 5)).add (hq.pow 6))
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hsum; rw [hsum, hmod])

private lemma sigma26_mod_27_ee {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) :
    σ 1 (q ^ 26) = (1 + q + q ^ 2) * (1 + q ^ 3 + q ^ 6) * (1 + q ^ 9 + q ^ 18) ∧
    27 ∣ σ 1 (q ^ 26) := by
  have hσ26 : σ 1 (q ^ 26) = (1 + q + q ^ 2) * (1 + q ^ 3 + q ^ 6) * (1 + q ^ 9 + q ^ 18) := by
    rw [sigma_one_prime_pow hq 26]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have h3_dvd_quad : ∀ x : ℕ, x % 3 = 1 → 3 ∣ 1 + x + x ^ 2 := by
    intro x hx
    refine ⟨1 + 3 * (x / 3) + 3 * (x / 3) ^ 2, ?_⟩
    have hx_eq : x = 3 * (x / 3) + 1 := by omega
    conv_lhs => rw [hx_eq]
    ring
  have h3_q : 3 ∣ 1 + q + q ^ 2 := h3_dvd_quad q hq3
  have hq3_pow : q ^ 3 % 3 = 1 := by rw [Nat.pow_mod, hq3]
  have h3_q3 : 3 ∣ 1 + q ^ 3 + q ^ 6 := by
    have h := h3_dvd_quad (q ^ 3) hq3_pow
    rwa [show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
  have hq9_pow : q ^ 9 % 3 = 1 := by rw [Nat.pow_mod, hq3]
  have h3_q9 : 3 ∣ 1 + q ^ 9 + q ^ 18 := by
    have h := h3_dvd_quad (q ^ 9) hq9_pow
    rwa [show (q ^ 9) ^ 2 = q ^ 18 by ring] at h
  refine ⟨hσ26, ?_⟩
  rw [hσ26]
  exact mul_dvd_mul (mul_dvd_mul h3_q h3_q3) h3_q9

private theorem pairwise_lt_sort_ee (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem list_getD_eq_getElem_ee :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_ee t i d (Nat.lt_of_succ_lt_succ hi)

private theorem list_map_prod_eq_range_prod_ee (L : List ℕ) (f : ℕ → ℕ) :
    (L.map f).prod = ∏ j ∈ Finset.range L.length, f (L.getD j 1) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero,
      Finset.prod_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem finset_prod_eq_range_sort_prod_ee (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ∏ j ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD j 1) := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [← list_map_prod_eq_range_prod_ee, (hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem prod_ratio_le_pow_of_ge_ee {F : Finset ℕ} {c k : ℕ} (hc : 2 ≤ c)
    (hge : ∀ q ∈ F, c ≤ q) (hcard : F.card ≤ k) :
    (c - 1) ^ k * ∏ q ∈ F, q ≤ c ^ k * ∏ q ∈ F, (q - 1) := by
  have hbase : ∀ (s : Finset ℕ), (∀ q ∈ s, c ≤ q) →
      (c - 1) ^ s.card * ∏ q ∈ s, q ≤ c ^ s.card * ∏ q ∈ s, (q - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, le_refl]
    | insert a s ha ih =>
      intro hs
      have ha_ge : c ≤ a := hs a (Finset.mem_insert_self a s)
      have hs_ge : ∀ q ∈ s, c ≤ q := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      have hstep : (c - 1) * a ≤ c * (a - 1) := by
        set c' : ℕ := c - 1
        set a' : ℕ := a - 1
        have hc_eq : c = c' + 1 := by omega
        have ha_eq : a = a' + 1 := by omega
        rw [hc_eq, ha_eq]
        have h1 : c' * (a' + 1) = c' * a' + c' := by ring
        have h2 : (c' + 1) * a' = c' * a' + a' := by ring
        omega
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
        pow_succ, pow_succ]
      calc
        (c - 1) ^ s.card * (c - 1) * (a * ∏ q ∈ s, q)
          = ((c - 1) * a) * ((c - 1) ^ s.card * ∏ q ∈ s, q) := by ring
        _ ≤ (c * (a - 1)) * (c ^ s.card * ∏ q ∈ s, (q - 1)) :=
            Nat.mul_le_mul hstep (ih hs_ge)
        _ = c ^ s.card * c * ((a - 1) * ∏ q ∈ s, (q - 1)) := by ring
  have hpow : (c - 1) ^ (k - F.card) ≤ c ^ (k - F.card) :=
    Nat.pow_le_pow_left (Nat.sub_le c 1) (k - F.card)
  calc
    (c - 1) ^ k * ∏ q ∈ F, q
      = (c - 1) ^ (k - F.card) * ((c - 1) ^ F.card * ∏ q ∈ F, q) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
    _ ≤ c ^ (k - F.card) * (c ^ F.card * ∏ q ∈ F, (q - 1)) :=
        Nat.mul_le_mul hpow (hbase F hge)
    _ = c ^ k * ∏ q ∈ F, (q - 1) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]

private theorem brauer_telescoping_A_bound_ee {A : Finset ℕ} {p : ℕ}
    (hp_prime : p.Prime) (hp_ge13 : 13 ≤ p)
    (hA_ge47 : ∀ q ∈ A, 47 ≤ q)
    (hA_pow : ∀ q ∈ A, 1 ≤ (1 + q + q ^ 2).factorization p ∧
      1 + q + q ^ 2 = p ^ (1 + q + q ^ 2).factorization p) :
    322 * ∏ q ∈ A, q ≤ 376 * ∏ q ∈ A, (q - 1) := by
  set L : List ℕ := A.sort (· ≤ ·)
  by_cases hL0 : L.length = 0
  · have hA_card : A.card = 0 := by
      have hlen : L.length = A.card := Finset.length_sort (· ≤ ·)
      omega
    have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA_card
    rw [hA_emp, Finset.prod_empty, Finset.prod_empty]
    decide
  · have hL_len_pos : 1 ≤ L.length := by omega
    have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_ee A
    have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ A := fun j hj ↦
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    have hk_ge : ∀ j (hj : j < L.length), j + 1 ≤ (1 + L[j] + L[j] ^ 2).factorization p := by
      intro j
      induction j with
      | zero =>
        intro hj
        exact (hA_pow L[0] (hL_mem 0 hj)).1
      | succ j ih =>
        intro hj
        have hj' : j < L.length := by omega
        have hih := ih hj'
        have hlt_q : L[j] < L[j + 1] :=
          (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj' hj (by omega)
        have hlt_A : 1 + L[j] + L[j] ^ 2 < 1 + L[j + 1] + L[j + 1] ^ 2 := by
          have hsq : L[j] ^ 2 < L[j + 1] ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
          omega
        rw [(hA_pow L[j] (hL_mem j hj')).2, (hA_pow L[j + 1] (hL_mem (j + 1) hj)).2] at hlt_A
        have hk_lt :
            (1 + L[j] + L[j] ^ 2).factorization p < (1 + L[j + 1] + L[j + 1] ^ 2).factorization p :=
          (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp hlt_A
        omega
    have hq_lb : ∀ j (hj : j < L.length), 1 ≤ j → 2 ^ (j + 3) + 1 ≤ L[j] := by
      intro j hj hj1
      by_cases hj_eq1 : j = 1
      · subst hj_eq1
        have h47 : 47 ≤ L[1] := hA_ge47 L[1] (hL_mem 1 hj)
        have h17 : 2 ^ (1 + 3) + 1 = 17 := by decide
        omega
      · have hj2 : 2 ≤ j := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        have hq47 : 47 ≤ L[m + 2] := hA_ge47 L[m + 2] (hL_mem (m + 2) hj)
        have h2048_lt : 2 * (2 ^ (m + 2 + 3)) ^ 2 < 13 ^ (m + 2 + 1) := by
          have h4_13 : 4 ^ m ≤ 13 ^ m := Nat.pow_le_pow_left (by decide) m
          have hLHS : 2 * (2 ^ (m + 2 + 3)) ^ 2 = 2048 * 4 ^ m := by
            have hpow : (2 ^ (m + 2 + 3)) ^ 2 = (2 ^ 5) ^ 2 * (2 ^ 2) ^ m := by
              rw [show m + 2 + 3 = 5 + m by omega, pow_add, mul_pow, ← pow_mul 2 m 2,
                mul_comm m 2, pow_mul 2 2 m]
            rw [hpow]
            ring
          have hRHS : 13 ^ (m + 2 + 1) = 2197 * 13 ^ m := by
            rw [show m + 2 + 1 = 3 + m by omega, pow_add]
            ring
          rw [hLHS, hRHS]
          calc
            2048 * 4 ^ m ≤ 2048 * 13 ^ m := Nat.mul_le_mul_left 2048 h4_13
            _ < 2197 * 13 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) m)
        have h13_le_A : 13 ^ (m + 2 + 1) ≤ 1 + L[m + 2] + L[m + 2] ^ 2 := by
          calc
            13 ^ (m + 2 + 1) ≤ p ^ (m + 2 + 1) := Nat.pow_le_pow_left hp_ge13 _
            _ ≤ p ^ (1 + L[m + 2] + L[m + 2] ^ 2).factorization p :=
                Nat.pow_le_pow_right hp_prime.pos (hk_ge (m + 2) hj)
            _ = 1 + L[m + 2] + L[m + 2] ^ 2 := (hA_pow L[m + 2] (hL_mem (m + 2) hj)).2.symm
        have hA_lt_2q2 : 1 + L[m + 2] + L[m + 2] ^ 2 < 2 * L[m + 2] ^ 2 := by
          have hqsq : 47 * L[m + 2] ≤ L[m + 2] ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_right _ hq47
          omega
        have hsq_lt : (2 ^ (m + 2 + 3)) ^ 2 < L[m + 2] ^ 2 := by omega
        have hlt : 2 ^ (m + 2 + 3) < L[m + 2] := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
        omega
    let N : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 1 t, L.getD j 1
    let D : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 1 t, (L.getD j 1 - 1)
    have htelesc : ∀ t, 1 ≤ t → t ≤ L.length →
        7 * 2 ^ (t + 2) * N t ≤ 8 * (2 ^ (t + 2) - 1) * D t := by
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
          have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_ee L t 1 ht_lt
          have hN_step : N (t + 1) = N t * L[t] := by
            dsimp only [N]
            rw [Finset.prod_Ico_succ_top ht_ge1, hget]
          have hD_step : D (t + 1) = D t * (L[t] - 1) := by
            dsimp only [D]
            rw [Finset.prod_Ico_succ_top ht_ge1, hget]
          have hq_ge : 2 ^ (t + 3) + 1 ≤ L[t] := hq_lb t ht_lt ht_ge1
          set B : ℕ := 2 ^ (t + 2)
          have hB8 : 8 ≤ B := by
            calc
              8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2B : 2 ^ (t + 3) = 2 * B := by
            dsimp only [B]
            rw [show t + 3 = (t + 2) + 1 by omega, pow_succ']
          set C : ℕ := B - 1
          have hC_pos : 0 < C := by omega
          have hB_eq : B = C + 1 := by omega
          have h2B1 : 2 ^ (t + 3) - 1 = 2 * C + 1 := by omega
          set a : ℕ := L[t] - 1
          have hq_eq : L[t] = a + 1 := by omega
          have ha_ge : 2 * C + 2 ≤ a := by omega
          have hstep_q : L[t] * (2 * C) ≤ a * (2 * C + 1) := by
            rw [hq_eq]
            have : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
            have : a * (2 * C + 1) = 2 * a * C + a := by ring
            omega
          have hmul : C * (7 * 2 ^ (t + 3) * N (t + 1)) ≤
              C * (8 * (2 ^ (t + 3) - 1) * D (t + 1)) := by
            rw [hN_step, hD_step, h2B1, h2B]
            calc
              C * (7 * (2 * B) * (N t * L[t]))
                = (7 * B * N t) * (L[t] * (2 * C)) := by ring
              _ ≤ (8 * C * D t) * (a * (2 * C + 1)) := Nat.mul_le_mul hih hstep_q
              _ = C * (8 * (2 * C + 1) * (D t * a)) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hC_pos
    have hND_le : 7 * N L.length ≤ 8 * D L.length := by
      have htel := htelesc L.length hL_len_pos le_rfl
      have hsub_le : 2 ^ (L.length + 2) - 1 ≤ 2 ^ (L.length + 2) := Nat.sub_le _ 1
      have hmul : 2 ^ (L.length + 2) * (7 * N L.length) ≤
          2 ^ (L.length + 2) * (8 * D L.length) := by
        calc
          2 ^ (L.length + 2) * (7 * N L.length) = 7 * 2 ^ (L.length + 2) * N L.length := by ring
          _ ≤ 8 * (2 ^ (L.length + 2) - 1) * D L.length := htel
          _ ≤ 8 * 2 ^ (L.length + 2) * D L.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsub_le)
          _ = 2 ^ (L.length + 2) * (8 * D L.length) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) _)
    have hrange_split : Finset.range L.length = insert 0 (Finset.Ico 1 L.length) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 L.length := by
      simp only [Finset.mem_Ico]
      omega
    have hget0 : L.getD 0 1 = L[0]'(by omega) := list_getD_eq_getElem_ee L 0 1 (by omega)
    have hprod_A : ∏ q ∈ A, q = L[0]'(by omega) * N L.length := by
      have h := finset_prod_eq_range_sort_prod_ee A id
      change ∏ q ∈ A, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
      rw [h, hrange_split, Finset.prod_insert h0_not_mem, hget0]
    have htot_A : ∏ q ∈ A, (q - 1) = (L[0]'(by omega) - 1) * D L.length := by
      have h := finset_prod_eq_range_sort_prod_ee A (· - 1)
      change ∏ q ∈ A, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
      rw [h, hrange_split, Finset.prod_insert h0_not_mem, hget0]
    have hq0_ge47 : 47 ≤ L[0]'(by omega) := hA_ge47 _ (hL_mem 0 (by omega))
    have hq0_rat : 46 * L[0]'(by omega) ≤ 47 * (L[0]'(by omega) - 1) := by omega
    rw [hprod_A, htot_A]
    calc
      322 * (L[0]'(by omega) * N L.length)
        = (46 * L[0]'(by omega)) * (7 * N L.length) := by ring
      _ ≤ (47 * (L[0]'(by omega) - 1)) * (8 * D L.length) := Nat.mul_le_mul hq0_rat hND_le
      _ = 376 * ((L[0]'(by omega) - 1) * D L.length) := by ring

private theorem prod_abundancy_mod6_bound_ee {B : Finset ℕ}
    (hB_card : B.card ≤ 6) (hB_ge11 : ∀ q ∈ B, 11 ≤ q ∧ q % 6 = 5) :
    (10 * 16 * 22 * 28 * 34 * 40) * ∏ q ∈ B, q ≤
      (11 * 17 * 23 * 29 * 35 * 41) * ∏ q ∈ B, (q - 1) := by
  set L : List ℕ := B.sort (· ≤ ·)
  have hL_len : L.length = B.card := Finset.length_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_ee B
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ B := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hL_lb : ∀ j (hj : j < L.length), 11 + 6 * j ≤ L[j] := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := (hB_ge11 L[0] (hL_mem 0 hj)).1
      omega
    | succ j ih =>
      intro hj
      have hj' : j < L.length := by omega
      have hih := ih hj'
      have hlt : L[j] < L[j + 1] :=
        (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj' hj (by omega)
      have hm1 := (hB_ge11 L[j] (hL_mem j hj')).2
      have hm2 := (hB_ge11 L[j + 1] (hL_mem (j + 1) hj)).2
      omega
  have hpref : ∀ t, t ≤ L.length →
      (∏ j ∈ Finset.range t, (11 + 6 * j - 1)) * (∏ j ∈ Finset.range t, L.getD j 1) ≤
        (∏ j ∈ Finset.range t, (11 + 6 * j)) * (∏ j ∈ Finset.range t, (L.getD j 1 - 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
    | succ t ih =>
      intro htle
      have ht_lt : t < L.length := by omega
      have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_ee L t 1 ht_lt
      have hlb : 11 + 6 * t ≤ L[t] := hL_lb t ht_lt
      have hstep : (11 + 6 * t - 1) * L[t] ≤ (11 + 6 * t) * (L[t] - 1) := by
        set c : ℕ := 11 + 6 * t - 1
        set a : ℕ := L[t] - 1
        have hc_eq : 11 + 6 * t = c + 1 := by omega
        have ha_eq : L[t] = a + 1 := by omega
        rw [hc_eq, ha_eq]
        have h1 : c * (a + 1) = c * a + c := by ring
        have h2 : (c + 1) * a = c * a + a := by ring
        omega
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, hget]
      calc
        ((∏ j ∈ Finset.range t, (11 + 6 * j - 1)) * (11 + 6 * t - 1)) *
            ((∏ j ∈ Finset.range t, L.getD j 1) * L[t])
          = ((∏ j ∈ Finset.range t, (11 + 6 * j - 1)) * (∏ j ∈ Finset.range t, L.getD j 1)) *
              ((11 + 6 * t - 1) * L[t]) := by ring
        _ ≤ ((∏ j ∈ Finset.range t, (11 + 6 * j)) * (∏ j ∈ Finset.range t, (L.getD j 1 - 1))) *
              ((11 + 6 * t) * (L[t] - 1)) := Nat.mul_le_mul (ih (by omega)) hstep
        _ = ((∏ j ∈ Finset.range t, (11 + 6 * j)) * (11 + 6 * t)) *
              ((∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (L[t] - 1)) := by ring
  have hmain := hpref L.length le_rfl
  have hprod_B : ∏ q ∈ B, q = ∏ j ∈ Finset.range L.length, L.getD j 1 :=
    finset_prod_eq_range_sort_prod_ee B id
  have htot_B : ∏ q ∈ B, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) :=
    finset_prod_eq_range_sort_prod_ee B (· - 1)
  rw [← hprod_B, ← htot_B] at hmain
  have htail : ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j - 1) ≤
      ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j) :=
    Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ 1
  have hlen6 : L.length ≤ 6 := by omega
  have hsplit_num : ∏ j ∈ Finset.range 6, (11 + 6 * j) =
      (∏ j ∈ Finset.range L.length, (11 + 6 * j)) * ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j) :=
    (Finset.prod_range_mul_prod_Ico (fun j ↦ 11 + 6 * j) hlen6).symm
  have hsplit_den : ∏ j ∈ Finset.range 6, (11 + 6 * j - 1) =
      (∏ j ∈ Finset.range L.length, (11 + 6 * j - 1)) *
        ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j - 1) :=
    (Finset.prod_range_mul_prod_Ico (fun j ↦ 11 + 6 * j - 1) hlen6).symm
  have hval_num : ∏ j ∈ Finset.range 6, (11 + 6 * j) = 11 * 17 * 23 * 29 * 35 * 41 := by decide
  have hval_den : ∏ j ∈ Finset.range 6, (11 + 6 * j - 1) = 10 * 16 * 22 * 28 * 34 * 40 := by decide
  rw [← hval_den, ← hval_num, hsplit_den, hsplit_num]
  calc
    ((∏ j ∈ Finset.range L.length, (11 + 6 * j - 1)) *
        ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j - 1)) * ∏ q ∈ B, q
      = ((∏ j ∈ Finset.range L.length, (11 + 6 * j - 1)) * ∏ q ∈ B, q) *
          ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j - 1) := by ring
    _ ≤ ((∏ j ∈ Finset.range L.length, (11 + 6 * j)) * ∏ q ∈ B, (q - 1)) *
          ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j) := Nat.mul_le_mul hmain htail
    _ = ((∏ j ∈ Finset.range L.length, (11 + 6 * j)) *
          ∏ j ∈ Finset.Ico L.length 6, (11 + 6 * j)) * ∏ q ∈ B, (q - 1) := by ring

private theorem contradiction_of_three_e1_and_mod3_e1_ee
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (h3_mem : 3 ∈ P.m.primeFactors) (h3_e1 : P.m.factorization 3 = 1)
    (hS_exp : ∀ q ∈ P.m.primeFactors, q % 3 = 1 → P.m.factorization q % 3 = 1) : False := by
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
  have hS_card : S.card ≤ 2 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      rw [sigma_m_sq_eq_prod_components_ee P,
        Nat.factorization_prod_apply fun q hq ↦
          (sigma_prime_pow_pos_ee (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hcard_le_sum : S.card ≤
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      have h1 : S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hq_odd : Odd q := odd_of_mem_m_primeFactors_ee hodd P hq.1
        have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
          dvd_trans ((phi3_properties_ee hq_prime hq_odd).2.mpr hq.2)
            (phi3_dvd_sigma_of_mod_three_eq_one_ee hq_prime (hS_exp q hq.1 hq.2))
        have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos_ee hq_prime _).ne'⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_ee P) 3
    have h2n_3 : (2 * n).factorization 3 = 2 := by
      rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P Nat.prime_three (by decide) hp_ne3.symm,
        h3_e1]
    omega
  have hstep : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1 →
      ∀ r : ℕ, r.Prime → r % 3 = 1 → r ∣ 1 + q + q ^ 2 → r = P.p ∨ r ∈ S := by
    intro q hq hq_e r hr hr3 hr_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 : 1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
      phi3_dvd_sigma_of_mod_three_eq_one_ee hq_prime hq_e
    have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans (dvd_trans hr_dvd h1) h2) (sigma_m_sq_dvd_two_mul_ee P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) hr_2n with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr3⟩)
  have hstep_mod4 : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 →
      r ∣ 1 + q + q ^ 2 → r ∈ S := by
    intro q hq r hr hr3 hr4 hr_dvd
    have hq' := Finset.mem_filter.mp hq
    rcases hstep q hq'.1 (hS_exp q hq'.1 hq'.2) r hr hr3 hr_dvd with rfl | hmem
    · have := P.hp4; omega
    · exact hmem
  have hstep_p1 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ 2 → r ∣ P.p + 1 → r ∈ S := by
    intro r hr hr3 hr2 hdvd
    exact Finset.mem_filter.mpr ⟨prime_dvd_p_add_one_mem_m_ee P hr hr2 hdvd, hr3⟩
  have h13 : 13 = P.p ∨ 13 ∈ S :=
    hstep 3 h3_mem (by rw [h3_e1]) 13 (by norm_num) (by norm_num) (by norm_num)
  rcases h13 with hp13 | h13_S
  · have h7_S : 7 ∈ S :=
      hstep_p1 7 (by norm_num) (by norm_num) (by decide) (by rw [← hp13]; norm_num)
    have h19_S : 19 ∈ S :=
      hstep_mod4 7 h7_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h127_S : 127 ∈ S :=
      hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3le : 3 ≤ S.card :=
      card_ge_of_list_subset_ee (L := [7, 19, 127]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    omega
  · have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_filter.mp h13_S).1
    have h61 : 61 = P.p ∨ 61 ∈ S :=
      hstep 13 h13_m (hS_exp 13 h13_m (by decide)) 61 (by norm_num) (by norm_num) (by norm_num)
    rcases h61 with hp61 | h61_S
    · have h31_S : 31 ∈ S :=
        hstep_p1 31 (by norm_num) (by norm_num) (by decide) (by rw [← hp61]; norm_num)
      have h331_S : 331 ∈ S :=
        hstep_mod4 31 h31_S 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3le : 3 ≤ S.card :=
        card_ge_of_list_subset_ee (L := [13, 31, 331]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_filter.mp h61_S).1
      have h97 : 97 = P.p ∨ 97 ∈ S :=
        hstep 61 h61_m (hS_exp 61 h61_m (by decide)) 97 (by norm_num) (by norm_num) (by norm_num)
      rcases h97 with hp97 | h97_S
      · have h7_S : 7 ∈ S :=
          hstep_p1 7 (by norm_num) (by norm_num) (by decide) (by rw [← hp97]; norm_num)
        have h3le : 3 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [7, 13, 61]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
      · have h3le : 3 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [13, 61, 97]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega

/-! ### Bloc 1 — Familles uniformes / congrues et Hagis–McDaniel cubique -/

/-- **[Bloc 1 — Théorème 1 (Kanold 1941, cas uniforme `e_q = 3`, soit `n = p ^ α * M ^ 6`)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` dont tous les facteurs premiers
de `m` apparaissent avec exposant exact `3`. -/
theorem no_odd_perfect_all_m_factorization_eq_three (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm3 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 3) : False := by
  have hσm_prod : σ 1 (P.m ^ 2) =
      ∏ q ∈ P.m.primeFactors, (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) := by
    rw [sigma_m_sq_eq_prod_components_ee P]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [hm3 q hq, show 2 * 3 = 6 by rfl, sigma_one_prime_pow hq_prime 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have h7_mem : 7 ∈ P.m.primeFactors := by
    have h15 := fifteen_le_index n hodd hperf P
    obtain ⟨r, hr_prime, hr_dvd_idx⟩ := Nat.exists_prime_and_dvd (by omega : P.index ≠ 1)
    have hr_dvd_gcd : r ∣ Nat.gcd (P.m ^ 2) (σ 1 (P.m ^ 2)) := by
      rw [P.hgcd_eq]
      exact hr_dvd_idx
    have hr_dvd_m : r ∣ P.m :=
      hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_gcd (Nat.gcd_dvd_left _ _))
    have hr_mem : r ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, (m_pos_ee P).ne'⟩
    have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := dvd_trans hr_dvd_gcd (Nat.gcd_dvd_right _ _)
    rw [hσm_prod] at hr_dvd_σm
    obtain ⟨q, hq_mem, hr_dvd_q⟩ :=
      prime_dvd_finset_prod_exists_ee P.m.primeFactors _ hr_prime hr_dvd_σm
    have hphi7_q := phi7_properties_ee (Nat.prime_of_mem_primeFactors hq_mem)
      (odd_of_mem_m_primeFactors_ee hodd P hq_mem)
    rcases hphi7_q.2.1 r hr_prime hr_dvd_q with rfl | hr7
    · exact hr_mem
    · have h7_dvd_r : 7 ∣ 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 :=
        (phi7_properties_ee hr_prime (odd_of_mem_m_primeFactors_ee hodd P hr_mem)).2.2.mpr hr7
      have hr_dvd_σm2 : 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 ∣ σ 1 (P.m ^ 2) := by
        rw [hσm_prod]
        exact Finset.dvd_prod_of_mem _ hr_mem
      have h7_2n : 7 ∣ 2 * n := dvd_trans (dvd_trans h7_dvd_r hr_dvd_σm2) (sigma_m_sq_dvd_two_mul_ee P)
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h7_2n with hp7 | hmem
      · have := P.hp4; omega
      · exact hmem
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 7 = 1)
  have hS_card : S.card ≤ 6 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 7 =
        ∑ q ∈ P.m.primeFactors,
          (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6).factorization 7 := by
      rw [hσm_prod, Nat.factorization_prod_apply fun _ _ ↦ by positivity]
    have hcard_le_sum : S.card ≤
        ∑ q ∈ P.m.primeFactors,
          (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6).factorization 7 := by
      have h1 : S.card ≤ ∑ q ∈ S,
          (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6).factorization 7 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have h7_dvd : 7 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 :=
          (phi7_properties_ee (Nat.prime_of_mem_primeFactors hq.1)
            (odd_of_mem_m_primeFactors_ee hodd P hq.1)).2.2.mpr hq.2
        have hne0 : (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6).factorization 7 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨by norm_num, h7_dvd, by positivity⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 7 ≤ (2 * n).factorization 7 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_ee P) 7
    have hp_ne7 : P.p ≠ 7 := by have := P.hp4; omega
    have h2n_7 : (2 * n).factorization 7 = 6 := by
      rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P (by norm_num) (by decide) hp_ne7.symm,
        hm3 7 h7_mem]
    omega
  have hstep : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 7 = 1 →
      r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 → r = P.p ∨ r ∈ S := by
    intro q hq r hr hr7 hr_dvd
    have hq_dvd_σm : 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd hq_dvd_σm) (sigma_m_sq_dvd_two_mul_ee P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) hr_2n with hreq | hmem
    · exact Or.inl hreq
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr7⟩)
  have hstep_mod4 : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 7 = 1 → r % 4 = 3 →
      r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 → r ∈ S := by
    intro q hq r hr hr7 hr4 hr_dvd
    rcases hstep q hq r hr hr7 hr_dvd with rfl | hmem
    · have := P.hp4; omega
    · exact hmem
  have hstep_p1 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ P.p + 1 → r ∈ P.m.primeFactors := fun r hr hr2 hdvd ↦
    prime_dvd_p_add_one_mem_m_ee P hr hr2 hdvd
  have h29 : 29 = P.p ∨ 29 ∈ S :=
    hstep 7 h7_mem 29 (by norm_num) (by norm_num) (by norm_num)
  have h4733 : 4733 = P.p ∨ 4733 ∈ S :=
    hstep 7 h7_mem 4733 (by norm_num) (by norm_num) (by norm_num)
  rcases h4733 with hp4733 | h4733_S
  · have h29_S : 29 ∈ S := h29.resolve_left (by omega)
    have h3_m : 3 ∈ P.m.primeFactors :=
      hstep_p1 3 (by norm_num) (by decide) (by rw [← hp4733]; norm_num)
    have h263_m : 263 ∈ P.m.primeFactors :=
      hstep_p1 263 (by norm_num) (by decide) (by rw [← hp4733]; norm_num)
    have h1093_S : 1093 ∈ S :=
      (hstep 3 h3_m 1093 (by norm_num) (by norm_num) (by norm_num)).resolve_left (by omega)
    have h1093_m : 1093 ∈ P.m.primeFactors := (Finset.mem_filter.mp h1093_S).1
    have h14939_S : 14939 ∈ S :=
      hstep_mod4 1093 h1093_m 14939 (by norm_num) (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num) (by norm_num : (1 + 1093 + 1093 ^ 2 + 1093 ^ 3 +
          1093 ^ 4 + 1093 ^ 5 + 1093 ^ 6) % 14939 = 0))
    have h239_S : 239 ∈ S :=
      hstep_mod4 263 h263_m 239 (by norm_num) (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num : 263 % 239 = 24 % 239) (by norm_num))
    have h7211_S : 7211 ∈ S :=
      hstep_mod4 263 h263_m 7211 (by norm_num) (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num) (by norm_num : (1 + 263 + 263 ^ 2 + 263 ^ 3 +
          263 ^ 4 + 263 ^ 5 + 263 ^ 6) % 7211 = 0))
    have h7211_m : 7211 ∈ P.m.primeFactors := (Finset.mem_filter.mp h7211_S).1
    have h2647_S : 2647 ∈ S :=
      hstep_mod4 7211 h7211_m 2647 (by norm_num) (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num : 7211 % 2647 = 1917 % 2647) (by norm_num))
    have h44633_S : 44633 ∈ S :=
      (hstep 7211 h7211_m 44633 (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num : 7211 % 44633 = 7211 % 44633) (by norm_num))).resolve_left
          (by omega)
    have h7le : 7 ≤ S.card :=
      card_ge_of_list_subset_ee (L := [29, 1093, 14939, 239, 7211, 2647, 44633]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    omega
  · have h4733_m : 4733 ∈ P.m.primeFactors := (Finset.mem_filter.mp h4733_S).1
    have h70001 : 70001 = P.p ∨ 70001 ∈ S :=
      hstep 4733 h4733_m 70001 (by norm_num) (by norm_num)
        (phi7_dvd_of_mod_ee (by norm_num : 4733 % 70001 = 4733 % 70001) (by norm_num))
    rcases h70001 with hp70001 | h70001_S
    · have h29_S : 29 ∈ S := h29.resolve_left (by omega)
      have h3_m : 3 ∈ P.m.primeFactors :=
        hstep_p1 3 (by norm_num) (by decide) (by rw [← hp70001]; norm_num)
      have h3889_m : 3889 ∈ P.m.primeFactors :=
        hstep_p1 3889 (by norm_num) (by decide) (by rw [← hp70001]; norm_num)
      have h1093_S : 1093 ∈ S :=
        (hstep 3 h3_m 1093 (by norm_num) (by norm_num) (by norm_num)).resolve_left (by omega)
      have h1093_m : 1093 ∈ P.m.primeFactors := (Finset.mem_filter.mp h1093_S).1
      have h14939_S : 14939 ∈ S :=
        hstep_mod4 1093 h1093_m 14939 (by norm_num) (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 1093 % 14939 = 1093 % 14939) (by norm_num))
      have h14939_m : 14939 ∈ P.m.primeFactors := (Finset.mem_filter.mp h14939_S).1
      have h197_S : 197 ∈ S :=
        (hstep 14939 h14939_m 197 (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 14939 % 197 = 164 % 197) (by norm_num))).resolve_left
            (by omega)
      have h6217_S : 6217 ∈ S :=
        (hstep 3889 h3889_m 6217 (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 3889 % 6217 = 3889 % 6217) (by norm_num))).resolve_left
            (by omega)
      have h52963_S : 52963 ∈ S :=
        (hstep 3889 h3889_m 52963 (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 3889 % 52963 = 3889 % 52963) (by norm_num))).resolve_left
            (by omega)
      have h7le : 7 ≤ S.card :=
        card_ge_of_list_subset_ee (L := [29, 4733, 1093, 14939, 197, 6217, 52963]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      omega
    · have h70001_m : 70001 ∈ P.m.primeFactors := (Finset.mem_filter.mp h70001_S).1
      have h50359_S : 50359 ∈ S :=
        hstep_mod4 70001 h70001_m 50359 (by norm_num) (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 70001 % 50359 = 19642 % 50359) (by norm_num))
      have h50359_m : 50359 ∈ P.m.primeFactors := (Finset.mem_filter.mp h50359_S).1
      have h71_S : 71 ∈ S :=
        hstep_mod4 50359 h50359_m 71 (by norm_num) (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 50359 % 71 = 20 % 71) (by norm_num))
      have h71_m : 71 ∈ P.m.primeFactors := (Finset.mem_filter.mp h71_S).1
      have h883_S : 883 ∈ S :=
        hstep_mod4 71 h71_m 883 (by norm_num) (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 71 % 883 = 71 % 883) (by norm_num))
      have h883_m : 883 ∈ P.m.primeFactors := (Finset.mem_filter.mp h883_S).1
      have h379_S : 379 ∈ S :=
        hstep_mod4 883 h883_m 379 (by norm_num) (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 883 % 379 = 125 % 379) (by norm_num))
      have h1093 : 1093 = P.p ∨ 1093 ∈ S :=
        hstep 50359 h50359_m 1093 (by norm_num) (by norm_num)
          (phi7_dvd_of_mod_ee (by norm_num : 50359 % 1093 = 81 % 1093) (by norm_num))
      rcases h29 with hp29 | h29_S
      · have h1093_S : 1093 ∈ S := h1093.resolve_left (by omega)
        have h7le : 7 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [4733, 70001, 50359, 71, 883, 379, 1093]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        omega
      · have h7le : 7 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [4733, 70001, 50359, 71, 883, 379, 29]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        omega

end Strategy.Proofs
