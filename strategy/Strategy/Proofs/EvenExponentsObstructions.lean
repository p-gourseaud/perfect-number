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

private lemma sigma_three_26_eq_ee :
    σ 1 (3 ^ 26) = 13 * 757 * 109 * 433 * 8209 := by
  rw [sigma_one_prime_pow Nat.prime_three 26]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  norm_num

private theorem prod_abundancy_mod6_ge17_five_ee {B : Finset ℕ}
    (hB_card : B.card ≤ 6) (h5_mem : 5 ∈ B) (h11_not : 11 ∉ B)
    (hB_spec : ∀ q ∈ B, q ≠ 5 → 17 ≤ q ∧ q % 6 = 5) :
    (4 * 16 * 22 * 28 * 34 * 40) * ∏ q ∈ B, q ≤
      (5 * 17 * 23 * 29 * 35 * 41) * ∏ q ∈ B, (q - 1) := by
  set B' : Finset ℕ := B.erase 5
  have hB'_card : B'.card ≤ 5 := by
    dsimp only [B']
    rw [Finset.card_erase_of_mem h5_mem]
    omega
  have h11_not' : 11 ∉ B' := fun h ↦ h11_not (Finset.mem_erase.mp h).2
  set B'' : Finset ℕ := insert 11 B'
  have hB''_card : B''.card ≤ 6 := by
    dsimp only [B'']
    rw [Finset.card_insert_of_notMem h11_not']
    omega
  have hB''_ge11 : ∀ q ∈ B'', 11 ≤ q ∧ q % 6 = 5 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨by decide, by decide⟩
    · have hne5 : q ≠ 5 := (Finset.mem_erase.mp hq').1
      have hqB : q ∈ B := (Finset.mem_erase.mp hq').2
      have hsp := hB_spec q hqB hne5
      exact ⟨by omega, hsp.2⟩
  have hbound := prod_abundancy_mod6_bound_ee hB''_card hB''_ge11
  rw [Finset.prod_insert h11_not', Finset.prod_insert h11_not'] at hbound
  have h11sub : 11 - 1 = 10 := by decide
  rw [h11sub] at hbound
  have hmul_B' :
      110 * ((16 * 22 * 28 * 34 * 40) * ∏ q ∈ B', q) ≤
        110 * ((17 * 23 * 29 * 35 * 41) * ∏ q ∈ B', (q - 1)) := by
    calc
      110 * ((16 * 22 * 28 * 34 * 40) * ∏ q ∈ B', q)
        = (10 * 16 * 22 * 28 * 34 * 40) * (11 * ∏ q ∈ B', q) := by ring
      _ ≤ (11 * 17 * 23 * 29 * 35 * 41) * (10 * ∏ q ∈ B', (q - 1)) := hbound
      _ = 110 * ((17 * 23 * 29 * 35 * 41) * ∏ q ∈ B', (q - 1)) := by ring
  have hB'_bound := Nat.le_of_mul_le_mul_left hmul_B' (by decide : 0 < 110)
  rw [← Finset.mul_prod_erase B (fun q ↦ q) h5_mem,
    ← Finset.mul_prod_erase B (fun q ↦ q - 1) h5_mem]
  have h5sub : 5 - 1 = 4 := by decide
  rw [h5sub]
  calc
    (4 * 16 * 22 * 28 * 34 * 40) * (5 * ∏ q ∈ B', q)
      = 20 * ((16 * 22 * 28 * 34 * 40) * ∏ q ∈ B', q) := by ring
    _ ≤ 20 * ((17 * 23 * 29 * 35 * 41) * ∏ q ∈ B', (q - 1)) := Nat.mul_le_mul_left 20 hB'_bound
    _ = (5 * 17 * 23 * 29 * 35 * 41) * (4 * ∏ q ∈ B', (q - 1)) := by ring

/-- **[Bloc 1 — Théorème 2 (McDaniel 1970, obstruction `e_q ≡ 13 (mod 27)`)]** :
Si tous les exposants `P.m.factorization q` vérifient `e_q ≡ 13 (mod 27)`, alors
`3 ∈ P.m.primeFactors`, `40 ≤ P.m.factorization 3` et `3 ^ 80 ∣ n`. -/
theorem forty_le_m_factorization_three_of_all_mod_twentyseven_eq_thirteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 27 = 13) :
    3 ∈ P.m.primeFactors ∧ 40 ≤ P.m.factorization 3 ∧ 3 ^ 80 ∣ n := by
  have hm9 : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 9 = 4 := fun q hq ↦ by
    have := hm q hq
    omega
  obtain ⟨h3_mem, h13_le, _⟩ :=
    thirteen_le_m_factorization_three_of_all_mod_nine_eq_four n hodd hperf P hm9
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h40_le : 40 ≤ P.m.factorization 3 := by
    by_contra hlt40
    have h3_mod27 : P.m.factorization 3 % 27 = 13 := hm 3 h3_mem
    have h3_eq13 : P.m.factorization 3 = 13 := by omega
    set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
    have hS_card : S.card ≤ 8 := by
      have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [sigma_m_sq_eq_prod_components_ee P,
          Nat.factorization_prod_apply fun q hq ↦
            (sigma_prime_pow_pos_ee (Nat.prime_of_mem_primeFactors hq) _).ne']
      have hcard_le_sum : 3 * S.card ≤
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        have h1 : 3 * S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
          rw [Finset.card_eq_sum_ones, Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_filter] at hq
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
          have hm_mod27 := hm q hq.1
          have h27_dvd_exp : 27 ∣ 2 * P.m.factorization q + 1 := by omega
          have hσ26_dvd : σ 1 (q ^ 26) ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
            sigma_prime_pow_dvd_of_succ_dvd_ee hq_prime h27_dvd_exp
          have h27_dvd_σq : 3 ^ 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
            dvd_trans (sigma26_mod_27_ee hq_prime hq.2).2 hσ26_dvd
          have hle3 : 3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization
              (sigma_prime_pow_pos_ee hq_prime _).ne').mp h27_dvd_σq
          omega
        exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
        (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
          (sigma_m_sq_dvd_two_mul_ee P) 3
      have h2n_3 : (2 * n).factorization 3 = 26 := by
        rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P Nat.prime_three (by decide) hp_ne3.symm,
          h3_eq13]
      omega
    have hstep : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 3 = 1 →
        r ∣ 1 + q + q ^ 2 → r = P.p ∨ r ∈ S := by
      intro q hq r hr hr3 hr_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_mod3 : P.m.factorization q % 3 = 1 := by
        have := hm q hq
        omega
      have h1 : 1 + q + q ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        phi3_dvd_sigma_of_mod_three_eq_one_ee hq_prime hq_mod3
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
      have hq' := (Finset.mem_filter.mp hq).1
      rcases hstep q hq' r hr hr3 hr_dvd with rfl | hmem
      · have := P.hp4; omega
      · exact hmem
    have hσ3_26 : σ 1 (3 ^ 26) ∣ 2 * n := by
      have h1 : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact Finset.dvd_prod_of_mem _ h3_mem
      rw [h3_eq13, show 2 * 13 = 26 by rfl] at h1
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have hdvd_3_26 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ∣ σ 1 (3 ^ 26) → r = P.p ∨ r ∈ S := by
      intro r hr hr3 hr_dvd
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) (dvd_trans hr_dvd hσ3_26)
        with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr3⟩)
    have h13 : 13 = P.p ∨ 13 ∈ S :=
      hdvd_3_26 13 (by norm_num) (by norm_num) (sigma_three_26_eq_ee ▸ (by norm_num))
    have h757 : 757 = P.p ∨ 757 ∈ S :=
      hdvd_3_26 757 (by norm_num) (by norm_num) (sigma_three_26_eq_ee ▸ (by norm_num))
    have h109 : 109 = P.p ∨ 109 ∈ S :=
      hdvd_3_26 109 (by norm_num) (by norm_num) (sigma_three_26_eq_ee ▸ (by norm_num))
    have h433 : 433 = P.p ∨ 433 ∈ S :=
      hdvd_3_26 433 (by norm_num) (by norm_num) (sigma_three_26_eq_ee ▸ (by norm_num))
    have h8209 : 8209 = P.p ∨ 8209 ∈ S :=
      hdvd_3_26 8209 (by norm_num) (by norm_num) (sigma_three_26_eq_ee ▸ (by norm_num))
    rcases h109 with hp109 | h109_S
    · have h13_S : 13 ∈ S := h13.resolve_left (by omega)
      have h433_S : 433 ∈ S := h433.resolve_left (by omega)
      have h757_S : 757 ∈ S := h757.resolve_left (by omega)
      have h8209_S : 8209 ∈ S := h8209.resolve_left (by omega)
      have h31_S : 31 ∈ S :=
        hstep_mod4 8209 h8209_S 31 (by norm_num) (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 8209 % 31 = 25 % 31) (by norm_num))
      have h331_S : 331 ∈ S :=
        hstep_mod4 31 h31_S 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h7_S : 7 ∈ S :=
        hstep_mod4 331 h331_S 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h19_S : 19 ∈ S :=
        hstep_mod4 7 h7_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h127_S : 127 ∈ S :=
        hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h9le : 9 ≤ S.card :=
        card_ge_of_list_subset_ee (L := [7, 19, 31, 127, 331, 13, 433, 757, 8209]) rfl
          (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      omega
    · have h7_S : 7 ∈ S :=
        hstep_mod4 109 h109_S 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h571_S : 571 ∈ S :=
        hstep_mod4 109 h109_S 571 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h19_S : 19 ∈ S :=
        hstep_mod4 7 h7_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h127_S : 127 ∈ S :=
        hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h103_S : 103 ∈ S :=
        hstep_mod4 571 h571_S 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h151_S : 151 ∈ S :=
        hstep_mod4 571 h571_S 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases h8209 with hp8209 | h8209_S
      · have h433_S : 433 ∈ S := h433.resolve_left (by omega)
        have h757_S : 757 ∈ S := h757.resolve_left (by omega)
        have h9le : 9 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [7, 19, 103, 109, 127, 151, 571, 433, 757]) rfl
            (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        omega
      · have h31_S : 31 ∈ S :=
          hstep_mod4 8209 h8209_S 31 (by norm_num) (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 8209 % 31 = 25 % 31) (by norm_num))
        have h9le : 9 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [7, 19, 31, 103, 109, 127, 151, 571, 8209]) rfl
            (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        omega
  have h3_40_m : 3 ^ 40 ∣ P.m :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos_ee P).ne').mpr h40_le
  have h3_80_n : 3 ^ 80 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hpow : 3 ^ 80 ∣ P.m ^ 2 := by
      rw [show (80 : ℕ) = 40 * 2 by rfl, pow_mul]
      exact pow_dvd_pow_of_dvd h3_40_m 2
    exact dvd_mul_of_dvd_right hpow _
  exact ⟨h3_mem, h40_le, h3_80_n⟩

/-- **[Bloc 1 — Théorème 3 (Cas uniforme `e_q = 13`, soit `n = p ^ α * M ^ 26`)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` dont tous les facteurs premiers
de `m` apparaissent avec exposant exact `13`. -/
theorem no_odd_perfect_all_m_factorization_eq_thirteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 13) : False := by
  obtain ⟨h3_mem, h40_le, _⟩ :=
    forty_le_m_factorization_three_of_all_mod_twentyseven_eq_thirteen n hodd hperf P
      (fun q hq ↦ by rw [hm q hq])
  have h3_eq := hm 3 h3_mem
  omega

private lemma sigma_seven_6_eq_ee : σ 1 (7 ^ 6) = 29 * 4733 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7) 6]
  norm_num

private lemma sigma_thirteen_6_eq_ee : σ 1 (13 ^ 6) = 5229043 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13) 6]
  norm_num

private lemma hagis_mcdaniel_cubic_three_dvd_ee
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 3)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) : 3 ∣ n := by
  by_contra h3
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors_ee hodd P hq₀_mem
  have hq₀_ne2 : q₀ ≠ 2 := by have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_nep : q₀ ≠ P.p := by
    intro heq
    exact (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀_mem)
  have hq₀_ne3 : q₀ ≠ 3 := by
    intro heq
    apply h3
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (heq ▸ Nat.dvd_of_mem_primeFactors hq₀_mem) (by decide)) _
  have hq₀_mod3_ne0 : q₀ % 3 ≠ 0 := fun h0 ↦
    hq₀_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_prime).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp_ge13 : 13 ≤ P.p := by
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have hp_not0 : P.p % 3 ≠ 0 := fun h0 ↦
      hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    have hp_not2 : P.p % 3 ≠ 2 := by
      intro h2
      have h3_p1 : 3 ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have h3_m : 3 ∈ P.m.primeFactors :=
        prime_dvd_p_add_one_mem_m_ee P Nat.prime_three (by decide) h3_p1
      apply h3
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h3_m) (by decide)) _
    have := P.hp4
    have := P.hp_prime.two_le
    omega
  set S' : Finset ℕ := P.m.primeFactors.erase q₀
  have hS'_info : ∀ q ∈ S', q.Prime ∧ Odd q ∧
      σ 1 (q ^ (2 * P.m.factorization q)) = 1 + q + q ^ 2 ∧ q % 3 = 2 ∧ 5 ≤ q := by
    intro q hq
    have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hq_odd : Odd q := odd_of_mem_m_primeFactors_ee hodd P hq_m
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = 1 + q + q ^ 2 := by
      rw [hrest q hq_m hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hq_ne3 : q ≠ 3 := by
      intro heq
      apply h3
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (heq ▸ Nat.dvd_of_mem_primeFactors hq_m) (by decide)) _
    have hq_not0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    have hq_not1 : q % 3 ≠ 1 := by
      intro h1
      have h3_phi : 3 ∣ 1 + q + q ^ 2 := (phi3_properties_ee hq_prime hq_odd).2.mpr h1
      have hphi_σm : 1 + q + q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        rw [← hσq, sigma_m_sq_eq_prod_components_ee P]
        exact Finset.dvd_prod_of_mem _ hq_m
      have h3_2n : 3 ∣ 2 * n := dvd_trans (dvd_trans h3_phi hphi_σm) (sigma_m_sq_dvd_two_mul_ee P)
      rcases Nat.prime_three.dvd_mul.mp h3_2n with h32 | h3n
      · exact absurd h32 (by decide)
      · exact h3 h3n
    have hodd_mod := Nat.odd_iff.mp hq_odd
    have h2le := hq_prime.two_le
    exact ⟨hq_prime, hq_odd, hσq, by omega, by omega⟩
  set B : Finset ℕ := S'.filter (fun q ↦ q₀ ∣ 1 + q + q ^ 2)
  set A : Finset ℕ := S'.filter (fun q ↦ ¬ (q₀ ∣ 1 + q + q ^ 2))
  have hA_pow : ∀ q ∈ A, 1 ≤ (1 + q + q ^ 2).factorization P.p ∧
      1 + q + q ^ 2 = P.p ^ (1 + q + q ^ 2).factorization P.p := by
    intro q hq
    have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
    have hq_ndvd : ¬ (q₀ ∣ 1 + q + q ^ 2) := (Finset.mem_filter.mp hq).2
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp hq_S').2
    obtain ⟨hq_prime, hq_odd, hσq, _, _⟩ := hS'_info q hq_S'
    set X : ℕ := 1 + q + q ^ 2
    have hX_gt1 : 1 < X := by dsimp only [X]; omega
    have hX_odd : Odd X := by
      obtain ⟨t, ht⟩ := hq_odd
      refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
      dsimp only [X]
      rw [ht]
      ring
    have hX_dvd_2n : X ∣ 2 * n := by
      have hX_σm : X ∣ σ 1 (P.m ^ 2) := by
        rw [← hσq, sigma_m_sq_eq_prod_components_ee P]
        exact Finset.dvd_prod_of_mem _ hq_m
      exact dvd_trans hX_σm (sigma_m_sq_dvd_two_mul_ee P)
    have hsub : X.primeFactors ⊆ {P.p} := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_X : r ∣ X := Nat.dvd_of_mem_primeFactors hr
      have hr_ne2 : r ≠ 2 := by
        intro h2
        have h2_X : 2 ∣ X := h2 ▸ hr_dvd_X
        have := Nat.odd_iff.mp hX_odd
        omega
      have hr_ne3 : r ≠ 3 := by
        intro h3r
        have h3_X : 3 ∣ X := h3r ▸ hr_dvd_X
        have := (phi3_properties_ee hq_prime hq_odd).2.mp h3_X
        have := (hS'_info q hq_S').2.2.2.1
        omega
      have hr_mod3 : r % 3 = 1 :=
        ((phi3_properties_ee hq_prime hq_odd).1 r hr_prime hr_dvd_X).resolve_left hr_ne3
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr_prime hr_ne2 (dvd_trans hr_dvd_X hX_dvd_2n) with
        hreq | hr_m
      · exact Finset.mem_singleton.mpr hreq
      · exfalso
        have hr_neq0 : r ≠ q₀ := fun heq ↦ hq_ndvd (heq ▸ hr_dvd_X)
        have hr_S' : r ∈ S' := Finset.mem_erase.mpr ⟨hr_neq0, hr_m⟩
        have := (hS'_info r hr_S').2.2.2.1
        omega
    have hpf_eq : X.primeFactors = {P.p} := by
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hX_gt1
      have hrp : r = P.p := Finset.mem_singleton.mp (hsub hr)
      apply Finset.Subset.antisymm hsub
      intro x hx
      rw [Finset.mem_singleton.mp hx, ← hrp]
      exact hr
    have hX_eq : X = P.p ^ X.factorization P.p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : X ≠ 0)]
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]
    have hk_ge1 : 1 ≤ X.factorization P.p := by
      have hp_mem : P.p ∈ X.primeFactors := by rw [hpf_eq]; exact Finset.mem_singleton_self P.p
      exact (P.hp_prime.dvd_iff_one_le_factorization (by omega : X ≠ 0)).mp
        (Nat.dvd_of_mem_primeFactors hp_mem)
    exact ⟨hk_ge1, hX_eq⟩
  have hA_ge47 : ∀ q ∈ A, 47 ≤ q := by
    intro q hq
    have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
    obtain ⟨hq_prime, hq_odd, _, hq_mod3, _⟩ := hS'_info q hq_S'
    have hX_eq : 1 + q + q ^ 2 = P.p ^ (1 + q + q ^ 2).factorization P.p := (hA_pow q hq).2
    have hX_mod4 : (1 + q + q ^ 2) % 4 = 1 := by
      rw [hX_eq, Nat.pow_mod, P.hp4, one_pow]
      rfl
    have hq_mod4 : q % 4 = 3 := by
      have hodd_q := Nat.odd_iff.mp hq_odd
      have hcases : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hcases with h1 | h3q
      · exfalso
        have hq_eq : q = 4 * (q / 4) + 1 := by omega
        have hexp : 1 + q + q ^ 2 = 4 * (3 * (q / 4) + 4 * (q / 4) ^ 2) + 3 := by
          conv_lhs => rw [hq_eq]
          ring
        omega
      · exact h3q
    have hq_mod12 : q % 12 = 11 := by omega
    have hq_ne11 : q ≠ 11 := by
      intro heq
      rw [heq] at hX_eq
      have h7_dvd : 7 ∣ P.p ^ (1 + 11 + 11 ^ 2).factorization P.p := by
        rw [← hX_eq]; norm_num
      have h7_p : 7 ∣ P.p := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7_dvd
      have hp7 : P.p = 7 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp h7_p).symm
      omega
    have hq_ne23 : q ≠ 23 := by
      intro heq
      rw [heq] at hX_eq
      have h7_dvd : 7 ∣ P.p ^ (1 + 23 + 23 ^ 2).factorization P.p := by
        rw [← hX_eq]; norm_num
      have h7_p : 7 ∣ P.p := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7_dvd
      have hp7 : P.p = 7 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp h7_p).symm
      omega
    have hq_ne35 : q ≠ 35 := by
      intro heq
      rw [heq] at hq_prime
      norm_num at hq_prime
    omega
  have hA_bound : 322 * ∏ q ∈ A, q ≤ 376 * ∏ q ∈ A, (q - 1) :=
    brauer_telescoping_A_bound_ee P.hp_prime hp_ge13 hA_ge47 hA_pow
  have hrad_n : radical n = P.p * (q₀ * ((∏ q ∈ B, q) * (∏ q ∈ A, q))) := by
    rw [(omega_and_radical_eq_of_params n P).2.2.2]
    unfold radical
    rw [← Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q) hq₀_mem]
    change P.p * (q₀ * ∏ q ∈ S', q) = _
    rw [← Finset.prod_filter_mul_prod_filter_not S' (fun q ↦ q₀ ∣ 1 + q + q ^ 2) (fun q ↦ q)]
  have htot_n : (radical n).totient =
      (P.p - 1) * ((q₀ - 1) * ((∏ q ∈ B, (q - 1)) * (∏ q ∈ A, (q - 1)))) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1,
      ← Finset.mul_prod_erase P.m.primeFactors (· - 1) hq₀_mem]
    change (P.p - 1) * ((q₀ - 1) * ∏ q ∈ S', (q - 1)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not S' (fun q ↦ q₀ ∣ 1 + q + q ^ 2) (fun q ↦ q - 1)]
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  have hp_rat : 12 * P.p ≤ 13 * (P.p - 1) := by omega
  have hq₀_mod3_cases : q₀ % 3 = 1 ∨ q₀ % 3 = 2 := by omega
  rcases hq₀_mod3_cases with hq₀_mod1 | hq₀_mod2
  · have hB_card : B.card ≤ 6 := by
      have hfact_σm : (σ 1 (P.m ^ 2)).factorization q₀ =
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization q₀ := by
        rw [sigma_m_sq_eq_prod_components_ee P,
          Nat.factorization_prod_apply fun q hq ↦
            (sigma_prime_pow_pos_ee (Nat.prime_of_mem_primeFactors hq) _).ne']
      have hB_sub : B ⊆ P.m.primeFactors :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset q₀ P.m.primeFactors)
      have hcard_le_sum : B.card ≤
          ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization q₀ := by
        have h1 : B.card ≤ ∑ q ∈ B, (σ 1 (q ^ (2 * P.m.factorization q))).factorization q₀ := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
          have hq_dvd : q₀ ∣ 1 + q + q ^ 2 := (Finset.mem_filter.mp hq).2
          obtain ⟨hq_prime, _, hσq, _, _⟩ := hS'_info q hq_S'
          have hq₀_dvd_σq : q₀ ∣ σ 1 (q ^ (2 * P.m.factorization q)) := hσq.symm ▸ hq_dvd
          have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization q₀ ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
            exact ⟨hq₀_prime, hq₀_dvd_σq, (sigma_prime_pow_pos_ee hq_prime _).ne'⟩
          omega
        exact le_trans h1 (Finset.sum_le_sum_of_subset hB_sub)
      have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization q₀ ≤ (2 * n).factorization q₀ :=
        (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
          (sigma_m_sq_dvd_two_mul_ee P) q₀
      have h2n_q₀ : (2 * n).factorization q₀ = 6 := by
        rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P hq₀_prime hq₀_ne2 hq₀_nep, hq₀_e]
      omega
    by_cases h5_S' : 5 ∈ S'
    · have h5_m : 5 ∈ P.m.primeFactors := (Finset.mem_erase.mp h5_S').2
      have hσ5 : σ 1 (5 ^ (2 * P.m.factorization 5)) = 31 := by
        rw [(hS'_info 5 h5_S').2.2.1]; norm_num
      have h31_2n : 31 ∣ 2 * n := by
        have h1 : 31 ∣ σ 1 (P.m ^ 2) := by
          rw [sigma_m_sq_eq_prod_components_ee P]
          exact hσ5 ▸ Finset.dvd_prod_of_mem _ h5_m
        exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
      have h31_m : 31 ∈ P.m.primeFactors := by
        rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h31_2n with hp31 | hmem
        · have := P.hp4; omega
        · exact hmem
      have hq₀_eq31 : q₀ = 31 := by
        by_contra hne
        have h31_S' : 31 ∈ S' := Finset.mem_erase.mpr ⟨Ne.symm hne, h31_m⟩
        have := (hS'_info 31 h31_S').2.2.2.1
        omega
      have h5_B : 5 ∈ B := Finset.mem_filter.mpr ⟨h5_S', by rw [hq₀_eq31]; norm_num⟩
      have h11_notB : 11 ∉ B := by
        intro h11
        have hdvd := (Finset.mem_filter.mp h11).2
        rw [hq₀_eq31] at hdvd
        norm_num at hdvd
      have hB_spec : ∀ q ∈ B, q ≠ 5 → 17 ≤ q ∧ q % 6 = 5 := by
        intro q hq hq5
        have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
        have hq_dvd : q₀ ∣ 1 + q + q ^ 2 := (Finset.mem_filter.mp hq).2
        obtain ⟨_, hq_odd, _, hq_mod3, hq_ge5⟩ := hS'_info q hq_S'
        have hq_ne11 : q ≠ 11 := by
          intro heq
          rw [heq, hq₀_eq31] at hq_dvd
          norm_num at hq_dvd
        have hodd_mod := Nat.odd_iff.mp hq_odd
        exact ⟨by omega, by omega⟩
      have hB_rat := prod_abundancy_mod6_ge17_five_ee hB_card h5_B h11_notB hB_spec
      have hq₀_rat : 30 * q₀ ≤ 31 * (q₀ - 1) := by omega
      have hfinal : (12 * 30 * (4 * 16 * 22 * 28 * 34 * 40) * 322) * radical n ≤
          (13 * 31 * (5 * 17 * 23 * 29 * 35 * 41) * 376) * (radical n).totient := by
        rw [htot_n, hrad_n]
        calc
          (12 * 30 * (4 * 16 * 22 * 28 * 34 * 40) * 322) *
              (P.p * (q₀ * ((∏ q ∈ B, q) * (∏ q ∈ A, q))))
            = (12 * P.p) * ((30 * q₀) *
                (((4 * 16 * 22 * 28 * 34 * 40) * ∏ q ∈ B, q) * (322 * ∏ q ∈ A, q))) := by ring
          _ ≤ (13 * (P.p - 1)) * ((31 * (q₀ - 1)) *
                (((5 * 17 * 23 * 29 * 35 * 41) * ∏ q ∈ B, (q - 1)) *
                  (376 * ∏ q ∈ A, (q - 1)))) :=
              Nat.mul_le_mul hp_rat (Nat.mul_le_mul hq₀_rat (Nat.mul_le_mul hB_rat hA_bound))
          _ = (13 * 31 * (5 * 17 * 23 * 29 * 35 * 41) * 376) *
                ((P.p - 1) * ((q₀ - 1) * ((∏ q ∈ B, (q - 1)) * (∏ q ∈ A, (q - 1))))) := by ring
      exact contradiction_of_abundancy_le_ee hab hfinal (by norm_num)
    · have hq₀_ge7 : 7 ≤ q₀ := by
        have := Nat.odd_iff.mp hq₀_odd
        have := hq₀_prime.two_le
        omega
      have hq₀_rat : 6 * q₀ ≤ 7 * (q₀ - 1) := by omega
      have hB_ge11 : ∀ q ∈ B, 11 ≤ q ∧ q % 6 = 5 := by
        intro q hq
        have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
        have hq_ne5 : q ≠ 5 := fun heq ↦ h5_S' (heq ▸ hq_S')
        obtain ⟨_, hq_odd, _, hq_mod3, hq_ge5⟩ := hS'_info q hq_S'
        have hodd_mod := Nat.odd_iff.mp hq_odd
        exact ⟨by omega, by omega⟩
      have hB_rat := prod_abundancy_mod6_bound_ee hB_card hB_ge11
      have hfinal : (12 * 6 * (10 * 16 * 22 * 28 * 34 * 40) * 322) * radical n ≤
          (13 * 7 * (11 * 17 * 23 * 29 * 35 * 41) * 376) * (radical n).totient := by
        rw [htot_n, hrad_n]
        calc
          (12 * 6 * (10 * 16 * 22 * 28 * 34 * 40) * 322) *
              (P.p * (q₀ * ((∏ q ∈ B, q) * (∏ q ∈ A, q))))
            = (12 * P.p) * ((6 * q₀) *
                (((10 * 16 * 22 * 28 * 34 * 40) * ∏ q ∈ B, q) * (322 * ∏ q ∈ A, q))) := by ring
          _ ≤ (13 * (P.p - 1)) * ((7 * (q₀ - 1)) *
                (((11 * 17 * 23 * 29 * 35 * 41) * ∏ q ∈ B, (q - 1)) *
                  (376 * ∏ q ∈ A, (q - 1)))) :=
              Nat.mul_le_mul hp_rat (Nat.mul_le_mul hq₀_rat (Nat.mul_le_mul hB_rat hA_bound))
          _ = (13 * 7 * (11 * 17 * 23 * 29 * 35 * 41) * 376) *
                ((P.p - 1) * ((q₀ - 1) * ((∏ q ∈ B, (q - 1)) * (∏ q ∈ A, (q - 1))))) := by ring
      exact contradiction_of_abundancy_le_ee hab hfinal (by norm_num)
  · have hB_emp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hq_S' : q ∈ S' := (Finset.mem_filter.mp hq).1
      have hq_dvd : q₀ ∣ 1 + q + q ^ 2 := (Finset.mem_filter.mp hq).2
      obtain ⟨hq_prime, hq_odd, _, _, _⟩ := hS'_info q hq_S'
      have := (phi3_properties_ee hq_prime hq_odd).1 q₀ hq₀_prime hq_dvd
      omega
    have hq₀_ge5 : 5 ≤ q₀ := by
      have := Nat.odd_iff.mp hq₀_odd
      have := hq₀_prime.two_le
      omega
    have hq₀_rat : 4 * q₀ ≤ 5 * (q₀ - 1) := by omega
    have hfinal : 15456 * radical n ≤ 24440 * (radical n).totient := by
      rw [htot_n, hrad_n, hB_emp, Finset.prod_empty, Finset.prod_empty, one_mul, one_mul]
      calc
        15456 * (P.p * (q₀ * ∏ q ∈ A, q))
          = (12 * P.p) * ((4 * q₀) * (322 * ∏ q ∈ A, q)) := by ring
        _ ≤ (13 * (P.p - 1)) * ((5 * (q₀ - 1)) * (376 * ∏ q ∈ A, (q - 1))) :=
            Nat.mul_le_mul hp_rat (Nat.mul_le_mul hq₀_rat hA_bound)
        _ = 24440 * ((P.p - 1) * ((q₀ - 1) * ∏ q ∈ A, (q - 1))) := by ring
    exact contradiction_of_abundancy_le_ee hab hfinal (by norm_num)

/-- **[Bloc 1 — Théorème 4 (Hagis–McDaniel cubique, `3 ∣ n`, `q₀ ≡ 1 (mod 3)`, `q₀ ≠ 7, 13`)]** :
Si un nombre parfait impair `n = p ^ α * m ^ 2` vérifie `P.m.factorization q₀ = 3` pour un
unique `q₀ ∈ P.m.primeFactors` et `P.m.factorization q = 1` pour tout autre `q ∈ P.m.primeFactors`,
alors `3 ∣ n`, `q₀ % 3 = 1`, `q₀ ≠ 7` et `q₀ ≠ 13`. -/
theorem hagis_mcdaniel_cubic_three_dvd_and_cases
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 3)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) :
    3 ∣ n ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧ q₀ ≠ 13 := by
  have h3_dvd : 3 ∣ n := hagis_mcdaniel_cubic_three_dvd_ee n hodd hperf P hq₀_mem hq₀_e hrest
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_ee P Nat.prime_three (by decide)
      (dvd_mul_of_dvd_right h3_dvd 2)).resolve_left hp_ne3.symm
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_mod3 : q₀ % 3 = 1 := by
    by_contra hne1
    have hcases : q₀ % 3 = 0 ∨ q₀ % 3 = 2 := by omega
    rcases hcases with h0 | h2
    · have hq₀_eq3 : q₀ = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_prime).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      subst hq₀_eq3
      set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
      have hS_card : S.card ≤ 6 := by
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
            have hq_ne3 : q ≠ 3 := by omega
            have hq_e1 : P.m.factorization q = 1 := hrest q hq.1 hq_ne3
            have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
              rw [hq_e1, mul_one, sigma_one_prime_pow hq_prime 2]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
              exact (phi3_properties_ee hq_prime hq_odd).2.mpr hq.2
            have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
              exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos_ee hq_prime _).ne'⟩
            omega
          exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
          (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
            (sigma_m_sq_dvd_two_mul_ee P) 3
        have h2n_3 : (2 * n).factorization 3 = 6 := by
          rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P Nat.prime_three (by decide) hp_ne3.symm,
            hq₀_e]
        omega
      have hstep : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r % 3 = 1 →
          r ∣ 1 + q + q ^ 2 → r = P.p ∨ r ∈ S := by
        intro q hq r hr hr3 hr_dvd
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
        have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
        have hq_ne3 : q ≠ 3 := by omega
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        have h1 : 1 + q + q ^ 2 = σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [hrest q hq_m hq_ne3, mul_one, sigma_one_prime_pow hq_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
          rw [sigma_m_sq_eq_prod_components_ee P]
          exact Finset.dvd_prod_of_mem _ hq_m
        have hr_2n : r ∣ 2 * n :=
          dvd_trans (dvd_trans hr_dvd (h1 ▸ h2)) (sigma_m_sq_dvd_two_mul_ee P)
        rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) hr_2n with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr3⟩)
      have hstep_mod4 : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 →
          r ∣ 1 + q + q ^ 2 → r ∈ S := by
        intro q hq r hr hr3 hr4 hr_dvd
        rcases hstep q hq r hr hr3 hr_dvd with rfl | hmem
        · have := P.hp4; omega
        · exact hmem
      have hstep_p1 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ 2 → r ∣ P.p + 1 → r ∈ S := fun r hr hr3 hr2 hdvd ↦
        Finset.mem_filter.mpr ⟨prime_dvd_p_add_one_mem_m_ee P hr hr2 hdvd, hr3⟩
      have h1093_2n : 1093 ∣ 2 * n := by
        have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 1093 := by
          rw [hq₀_e, show 2 * 3 = 6 by rfl, sigma_one_prime_pow Nat.prime_three 6]
          norm_num
        have h1 : 1093 ∣ σ 1 (P.m ^ 2) := by
          rw [sigma_m_sq_eq_prod_components_ee P]
          exact hσ3 ▸ Finset.dvd_prod_of_mem _ h3_mem
        exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
      have h1093 : 1093 = P.p ∨ 1093 ∈ S := by
        rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h1093_2n with hp_eq | hmem
        · exact Or.inl hp_eq
        · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, by norm_num⟩)
      rcases h1093 with hp1093 | h1093_S
      · have h547_S : 547 ∈ S :=
          hstep_p1 547 (by norm_num) (by norm_num) (by decide) (by rw [← hp1093]; norm_num)
        have h163_S : 163 ∈ S :=
          hstep_mod4 547 h547_S 163 (by norm_num) (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 547 % 163 = 58 % 163) (by norm_num))
        have h613_S : 613 ∈ S :=
          (hstep 547 h547_S 613 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 547 % 613 = 547 % 613) (by norm_num))).resolve_left
              (by omega)
        have h7_S : 7 ∈ S :=
          hstep_mod4 163 h163_S 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h19_S : 19 ∈ S :=
          hstep_mod4 163 h163_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h67_S : 67 ∈ S :=
          hstep_mod4 163 h163_S 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h17923_S : 17923 ∈ S :=
          hstep_mod4 613 h613_S 17923 (by norm_num) (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 613 % 17923 = 613 % 17923) (by norm_num))
        have h7le : 7 ≤ S.card :=
          card_ge_of_list_subset_ee (L := [7, 19, 67, 163, 547, 613, 17923]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        omega
      · have h398581 : 398581 = P.p ∨ 398581 ∈ S :=
          hstep 1093 h1093_S 398581 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 1093 % 398581 = 1093 % 398581) (by norm_num))
        rcases h398581 with hp398581 | h398581_S
        · have h19_S : 19 ∈ S :=
            hstep_p1 19 (by norm_num) (by norm_num) (by decide) (by rw [← hp398581]; norm_num)
          have h127_S : 127 ∈ S :=
            hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have h5419_S : 5419 ∈ S :=
            hstep_mod4 127 h127_S 5419 (by norm_num) (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 127 % 5419 = 127 % 5419) (by norm_num))
          have h31_S : 31 ∈ S :=
            hstep_mod4 5419 h5419_S 31 (by norm_num) (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 5419 % 31 = 25 % 31) (by norm_num))
          have h313_S : 313 ∈ S :=
            (hstep 5419 h5419_S 313 (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 5419 % 313 = 98 % 313) (by norm_num))).resolve_left
                (by omega)
          have h1009_S : 1009 ∈ S :=
            (hstep 5419 h5419_S 1009 (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 5419 % 1009 = 374 % 1009) (by norm_num))).resolve_left
                (by omega)
          have h7le : 7 ≤ S.card :=
            card_ge_of_list_subset_ee (L := [1093, 19, 127, 5419, 31, 313, 1009]) rfl (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          omega
        · have h1621 : 1621 = P.p ∨ 1621 ∈ S :=
            hstep 398581 h398581_S 1621 (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 398581 % 1621 = 1436 % 1621) (by norm_num))
          rcases h1621 with hp1621 | h1621_S
          · have h811_S : 811 ∈ S :=
              hstep_p1 811 (by norm_num) (by norm_num) (by decide) (by rw [← hp1621]; norm_num)
            have h31_S : 31 ∈ S :=
              hstep_mod4 811 h811_S 31 (by norm_num) (by norm_num) (by norm_num)
                (phi3_dvd_of_mod_ee (by norm_num : 811 % 31 = 5 % 31) (by norm_num))
            have h331_S : 331 ∈ S :=
              hstep_mod4 31 h31_S 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h7_S : 7 ∈ S :=
              hstep_mod4 331 h331_S 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h19_S : 19 ∈ S :=
              hstep_mod4 7 h7_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h127_S : 127 ∈ S :=
              hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h8le : 8 ≤ S.card :=
              card_ge_of_list_subset_ee (L := [1093, 398581, 811, 31, 331, 7, 19, 127]) rfl (by decide)
                fun x hx ↦ by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            omega
          · have h7_S : 7 ∈ S :=
              hstep_mod4 1621 h1621_S 7 (by norm_num) (by norm_num) (by norm_num)
                (phi3_dvd_of_mod_ee (by norm_num : 1621 % 7 = 4 % 7) (by norm_num))
            have h19_S : 19 ∈ S :=
              hstep_mod4 7 h7_S 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h127_S : 127 ∈ S :=
              hstep_mod4 19 h19_S 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h5419_S : 5419 ∈ S :=
              hstep_mod4 127 h127_S 5419 (by norm_num) (by norm_num) (by norm_num)
                (phi3_dvd_of_mod_ee (by norm_num : 127 % 5419 = 127 % 5419) (by norm_num))
            have h7le : 7 ≤ S.card :=
              card_ge_of_list_subset_ee (L := [1093, 398581, 1621, 7, 19, 127, 5419]) rfl (by decide)
                fun x hx ↦ by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            omega
    · have h3_e1 : P.m.factorization 3 = 1 := hrest 3 h3_mem (by omega)
      exact contradiction_of_three_e1_and_mod3_e1_ee hodd hperf P h3_mem h3_e1
        (fun q hq hq3 ↦ by rw [hrest q hq (by omega)])
  have h3_e1 : P.m.factorization 3 = 1 := hrest 3 h3_mem (by omega)
  have hS'_card : ((P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)).card ≤ 2 := by
    set S' := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      rw [sigma_m_sq_eq_prod_components_ee P,
        Nat.factorization_prod_apply fun q hq ↦
          (sigma_prime_pow_pos_ee (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hS'_sub : S' ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset q₀ P.m.primeFactors)
    have hcard_le_sum : S'.card ≤
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      have h1 : S'.card ≤ ∑ q ∈ S', (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
        have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        have hq_odd : Odd q := odd_of_mem_m_primeFactors_ee hodd P hq_m
        have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [hrest q hq_m hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          exact (phi3_properties_ee hq_prime hq_odd).2.mpr hq_mod
        have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos_ee hq_prime _).ne'⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset hS'_sub)
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_ee P) 3
    have h2n_3 : (2 * n).factorization 3 = 2 := by
      rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P Nat.prime_three (by decide) hp_ne3.symm,
        h3_e1]
    omega
  have hstep_S' : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1 →
      ∀ r : ℕ, r.Prime → r % 3 = 1 → r ∣ 1 + q + q ^ 2 →
        r = P.p ∨ r = q₀ ∨ r ∈ (P.m.primeFactors.erase q₀).filter (fun x ↦ x % 3 = 1) := by
    intro q hq _ hqe r hr hr3 hr_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 : 1 + q + q ^ 2 = σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [hqe, mul_one, sigma_one_prime_pow hq_prime 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd (h1 ▸ h2)) (sigma_m_sq_dvd_two_mul_ee P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) hr_2n with rfl | hmem
    · exact Or.inl rfl
    · by_cases hrq : r = q₀
      · exact Or.inr (Or.inl hrq)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hmem⟩, hr3⟩))
  have hq₀_ne7 : q₀ ≠ 7 := by
    intro hq₀7
    subst hq₀7
    set S' := (P.m.primeFactors.erase 7).filter (fun q ↦ q % 3 = 1)
    have hS'_le2 : S'.card ≤ 2 := hS'_card
    have hstep_mod4 : ∀ q ∈ S', ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 → r ≠ 7 →
        r ∣ 1 + q + q ^ 2 → r ∈ S' := by
      intro q hq r hr hr3 hr4 hr7 hr_dvd
      have hq_ne : q ≠ 7 := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
      rcases hstep_S' q hq_m hq_ne (hrest q hq_m hq_ne) r hr hr3 hr_dvd with rfl | rfl | hmem
      · have := P.hp4; omega
      · exact absurd rfl hr7
      · exact hmem
    have h13_2n : 13 ∣ 2 * n := by
      have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
        rw [h3_e1, mul_one, sigma_one_prime_pow Nat.prime_three 2]
        norm_num
      have h1 : 13 ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact hσ3 ▸ Finset.dvd_prod_of_mem _ h3_mem
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have h13 : 13 = P.p ∨ 13 ∈ S' := by
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h13_2n with hp_eq | hmem
      · exact Or.inl hp_eq
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hmem⟩, by norm_num⟩)
    have h29_2n : 29 ∣ 2 * n := by
      have hσ7 : σ 1 (7 ^ (2 * P.m.factorization 7)) = 29 * 4733 := by
        rw [hq₀_e, show 2 * 3 = 6 by rfl]
        exact sigma_seven_6_eq_ee
      have h1 : 29 ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact dvd_trans ⟨4733, hσ7⟩ (Finset.dvd_prod_of_mem _ hq₀_mem)
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have h29 : 29 = P.p ∨ 29 ∈ P.m.primeFactors :=
      prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h29_2n
    have h67_of_29m : 29 ∈ P.m.primeFactors → 67 = P.p ∨ 67 ∈ S' := by
      intro h29_m
      rcases hstep_S' 29 h29_m (by decide) (hrest 29 h29_m (by decide))
          67 (by norm_num) (by norm_num) (by norm_num) with hp_eq | h7 | hmem
      · exact Or.inl hp_eq
      · omega
      · exact Or.inr hmem
    rcases h13 with hp13 | h13_S'
    · have h29_m : 29 ∈ P.m.primeFactors := h29.resolve_left (by omega)
      have h67_S' : 67 ∈ S' := (h67_of_29m h29_m).resolve_left (by omega)
      have h31_S' : 31 ∈ S' :=
        hstep_mod4 67 h67_S' 31 (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h331_S' : 331 ∈ S' :=
        hstep_mod4 31 h31_S' 331 (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [67, 31, 331]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h13_S').1).2
      have h61 : 61 = P.p ∨ 61 ∈ S' := by
        rcases hstep_S' 13 h13_m (by decide) (hrest 13 h13_m (by decide))
            61 (by norm_num) (by norm_num) (by norm_num) with hp_eq | h7 | hmem
        · exact Or.inl hp_eq
        · omega
        · exact Or.inr hmem
      rcases h61 with hp61 | h61_S'
      · have h31_S' : 31 ∈ S' := by
          have h31_m : 31 ∈ P.m.primeFactors :=
            prime_dvd_p_add_one_mem_m_ee P (by norm_num) (by decide) (by rw [← hp61]; norm_num)
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h31_m⟩, by norm_num⟩
        have h331_S' : 331 ∈ S' :=
          hstep_mod4 31 h31_S' 331 (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_ee (L := [13, 31, 331]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
      · have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h61_S').1).2
        have h97 : 97 = P.p ∨ 97 ∈ S' := by
          rcases hstep_S' 61 h61_m (by decide) (hrest 61 h61_m (by decide))
              97 (by norm_num) (by norm_num) (by norm_num) with hp_eq | h7 | hmem
          · exact Or.inl hp_eq
          · omega
          · exact Or.inr hmem
        rcases h97 with hp97 | h97_S'
        · have h29_m : 29 ∈ P.m.primeFactors := h29.resolve_left (by omega)
          have h67_S' : 67 ∈ S' := (h67_of_29m h29_m).resolve_left (by omega)
          have h3le : 3 ≤ S'.card :=
            card_ge_of_list_subset_ee (L := [13, 61, 67]) rfl (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          omega
        · have h3le : 3 ≤ S'.card :=
            card_ge_of_list_subset_ee (L := [13, 61, 97]) rfl (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          omega
  have hq₀_ne13 : q₀ ≠ 13 := by
    intro hq₀13
    subst hq₀13
    set S' := (P.m.primeFactors.erase 13).filter (fun q ↦ q % 3 = 1)
    have hS'_le2 : S'.card ≤ 2 := hS'_card
    have h5229043_2n : 5229043 ∣ 2 * n := by
      have hσ13 : σ 1 (13 ^ (2 * P.m.factorization 13)) = 5229043 := by
        rw [hq₀_e, show 2 * 3 = 6 by rfl]
        exact sigma_thirteen_6_eq_ee
      have h1 : 5229043 ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact hσ13 ▸ Finset.dvd_prod_of_mem _ hq₀_mem
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have hp5229043 : Nat.Prime 5229043 := by norm_num
    have h5229043_m : 5229043 ∈ P.m.primeFactors := by
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hp5229043 (by decide) h5229043_2n
        with hp_eq | hmem
      · have := P.hp4; omega
      · exact hmem
    have h5229043_S' : 5229043 ∈ S' :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h5229043_m⟩, by norm_num⟩
    have hstep_5229043 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 → r ≠ 13 →
        r ∣ 1 + 5229043 + 5229043 ^ 2 → r ∈ S' := by
      intro r hr hr3 hr4 hr13 hr_dvd
      rcases hstep_S' 5229043 h5229043_m (by decide) (hrest 5229043 h5229043_m (by decide))
          r hr hr3 hr_dvd with rfl | rfl | hmem
      · have := P.hp4; omega
      · exact absurd rfl hr13
      · exact hmem
    have h31_S' : 31 ∈ S' :=
      hstep_5229043 31 (by norm_num) (by norm_num) (by norm_num) (by decide)
        (phi3_dvd_of_mod_ee (by norm_num : 5229043 % 31 = 25 % 31) (by norm_num))
    have h4051_S' : 4051 ∈ S' :=
      hstep_5229043 4051 (by norm_num) (by norm_num) (by norm_num) (by decide)
        (phi3_dvd_of_mod_ee (by norm_num : 5229043 % 4051 = 3253 % 4051) (by norm_num))
    have h72577051_S' : 72577051 ∈ S' :=
      hstep_5229043 72577051 (by norm_num) (by norm_num) (by norm_num) (by decide)
        (phi3_dvd_of_mod_ee (by norm_num : 5229043 % 72577051 = 5229043 % 72577051) (by norm_num))
    have h4le : 4 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [5229043, 31, 4051, 72577051]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    omega
  exact ⟨h3_dvd, hq₀_mod3, hq₀_ne7, hq₀_ne13⟩

private lemma sigma_seven_4_eq_ee : σ 1 (7 ^ 4) = 2801 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7) 4]
  norm_num

private lemma sigma_nineteen_4_eq_ee : σ 1 (19 ^ 4) = 151 * 911 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19) 4]
  norm_num

private lemma sigma_127_4_eq_ee : σ 1 (127 ^ 4) = 262209281 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 127) 4]
  norm_num

private lemma prime_262209281_ee : Nat.Prime 262209281 := by norm_num

private lemma sigma_thirteen_4_eq_ee : σ 1 (13 ^ 4) = 30941 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13) 4]
  norm_num

private lemma sigma_31_4_eq_ee : σ 1 (31 ^ 4) = 5 * 11 * 17351 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 31) 4]
  norm_num

private lemma sigma_61_4_eq_ee : σ 1 (61 ^ 4) = 5 * 131 * 21491 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 61) 4]
  norm_num

private lemma sigma_331_4_eq_ee : σ 1 (331 ^ 4) = 5 * 37861 * 63601 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 331) 4]
  norm_num

private lemma eleven_dvd_sigma_97_4_ee : 11 ∣ σ 1 (97 ^ 4) := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 97) 4]
  norm_num

private lemma brauer_step_S'_ee {n q₀ q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hrest : ∀ x ∈ P.m.primeFactors, x ≠ q₀ → P.m.factorization x = 1)
    (hq_m : q ∈ P.m.primeFactors) (hq_ne : q ≠ q₀) (r : ℕ)
    (hr : r.Prime) (hr3 : r % 3 = 1) (hr_dvd : r ∣ 1 + q + q ^ 2) :
    r = P.p ∨ r = q₀ ∨ r ∈ (P.m.primeFactors.erase q₀).filter (fun x ↦ x % 3 = 1) := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have h1 : 1 + q + q ^ 2 = σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [hrest q hq_m hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_components_ee P]
    exact Finset.dvd_prod_of_mem _ hq_m
  have hr_ne2 : r ≠ 2 := by
    intro h2r
    have hodd_q : Odd q := odd_of_mem_m_primeFactors_ee hodd P hq_m
    have hodd_phi : Odd (1 + q + q ^ 2) := by
      obtain ⟨t, ht⟩ := hodd_q
      refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
      rw [ht]
      ring
    have h2_phi : 2 ∣ 1 + q + q ^ 2 := h2r ▸ hr_dvd
    have := Nat.odd_iff.mp hodd_phi
    omega
  have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd (h1 ▸ h2)) (sigma_m_sq_dvd_two_mul_ee P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hr hr_ne2 hr_2n with hreq | hmem
  · exact Or.inl hreq
  · by_cases hrq : r = q₀
    · exact Or.inr (Or.inl hrq)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hmem⟩, hr3⟩))

private lemma brauer_q0_eq_seven_contra_ee
    {n : ℕ} (P : OddPerfectParams n)
    (h7_mem : 7 ∈ P.m.primeFactors) (h7_e : P.m.factorization 7 = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ 7 → P.m.factorization q = 1)
    (hp_ne2801 : P.p ≠ 2801) (hp_ne37 : P.p ≠ 37) (hp_ne4933 : P.p ≠ 4933)
    (hS'_le2 : ((P.m.primeFactors.erase 7).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase 7).filter (fun q ↦ q % 3 = 1)
  have h2801_2n : 2801 ∣ 2 * n := by
    have hσ7 : σ 1 (7 ^ (2 * P.m.factorization 7)) = 2801 := by
      rw [h7_e, show 2 * 2 = 4 by rfl]
      exact sigma_seven_4_eq_ee
    have h1 : 2801 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact hσ7 ▸ Finset.dvd_prod_of_mem _ h7_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
  have hp2801 : Nat.Prime 2801 := by norm_num
  have h2801_m : 2801 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_ee P hp2801 (by decide) h2801_2n).resolve_left hp_ne2801.symm
  have h2801_e : P.m.factorization 2801 = 1 := hrest 2801 h2801_m (by decide)
  have hphi_2n : 1 + 2801 + 2801 ^ 2 ∣ 2 * n := by
    have hσ2801 : σ 1 (2801 ^ (2 * P.m.factorization 2801)) = 1 + 2801 + 2801 ^ 2 := by
      rw [h2801_e, mul_one, sigma_one_prime_pow hp2801 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have h1 : 1 + 2801 + 2801 ^ 2 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact hσ2801 ▸ Finset.dvd_prod_of_mem _ h2801_m
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
  have hmem_S' : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ 7 → r ≠ P.p →
      r ∣ 1 + 2801 + 2801 ^ 2 → r ∈ S' := by
    intro r hr hr3 hr7 hrp hr_dvd
    have hr_m : r ∈ P.m.primeFactors :=
      (prime_dvd_two_mul_n_mem_or_eq_p_ee P hr (by omega) (dvd_trans hr_dvd hphi_2n)).resolve_left hrp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr7, hr_m⟩, hr3⟩
  have h37_S' : 37 ∈ S' :=
    hmem_S' 37 (by norm_num) (by norm_num) (by decide) hp_ne37.symm
      (phi3_dvd_of_mod_ee (by norm_num : 2801 % 37 = 26 % 37) (by norm_num))
  have h43_S' : 43 ∈ S' :=
    hmem_S' 43 (by norm_num) (by norm_num) (by decide) (by have := P.hp4; omega)
      (phi3_dvd_of_mod_ee (by norm_num : 2801 % 43 = 6 % 43) (by norm_num))
  have h4933_S' : 4933 ∈ S' :=
    hmem_S' 4933 (by norm_num) (by norm_num) (by decide) hp_ne4933.symm
      (phi3_dvd_of_mod_ee (by norm_num : 2801 % 4933 = 2801 % 4933) (by norm_num))
  have h3le : 3 ≤ S'.card :=
    card_ge_of_list_subset_ee (L := [37, 43, 4933]) rfl (by decide) fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  omega

private lemma brauer_branch_A_ee
    {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1)
    (hp13 : 13 = P.p)
    (hS'_le2 : ((P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
  have h7 : 7 = q₀ ∨ 7 ∈ S' := by
    have h7_m : 7 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_ee P (by norm_num) (by decide) (by rw [← hp13]; norm_num)
    by_cases h7q : 7 = q₀
    · exact Or.inl h7q
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h7q, h7_m⟩, by norm_num⟩)
  rcases h7 with hq₀7 | h7_S'
  · subst hq₀7
    exact brauer_q0_eq_seven_contra_ee P hq₀_mem hq₀_e hrest
      (by omega) (by omega) (by omega) hS'_le2
  · have h7_ne : 7 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h7_S').1).1
    have h7_m : 7 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h7_S').1).2
    have h19 : 19 = q₀ ∨ 19 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h7_m h7_ne 19 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · omega
      · exact Or.inl hq_eq
      · exact Or.inr hmem
    rcases h19 with hq₀19 | h19_S'
    · subst hq₀19
      have h151_2n : 151 ∣ 2 * n := by
        have hσ19 : σ 1 (19 ^ (2 * P.m.factorization 19)) = 151 * 911 := by
          rw [hq₀_e, show 2 * 2 = 4 by rfl]
          exact sigma_nineteen_4_eq_ee
        have h1 : 151 ∣ σ 1 (P.m ^ 2) := by
          rw [sigma_m_sq_eq_prod_components_ee P]
          exact dvd_trans ⟨911, hσ19⟩ (Finset.dvd_prod_of_mem _ hq₀_mem)
        exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
      have h151_S' : 151 ∈ S' := by
        rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h151_2n
          with hp_eq | hmem
        · omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hmem⟩, by norm_num⟩
      have h151_m : 151 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h151_S').1).2
      have h1093_S' : 1093 ∈ S' := by
        rcases brauer_step_S'_ee hodd P hrest h151_m (by decide) 1093 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 151 % 1093 = 151 % 1093) (by norm_num))
          with hp_eq | hq_eq | hmem
        · omega
        · omega
        · exact hmem
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [7, 151, 1093]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h19_ne : 19 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h19_S').1).1
      have h19_m : 19 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h19_S').1).2
      have h127 : 127 = q₀ ∨ 127 ∈ S' := by
        rcases brauer_step_S'_ee hodd P hrest h19_m h19_ne 127 (by norm_num) (by norm_num) (by norm_num)
          with hp_eq | hq_eq | hmem
        · omega
        · exact Or.inl hq_eq
        · exact Or.inr hmem
      rcases h127 with hq₀127 | h127_S'
      · subst hq₀127
        have h262_2n : 262209281 ∣ 2 * n := by
          have hσ127 : σ 1 (127 ^ (2 * P.m.factorization 127)) = 262209281 := by
            rw [hq₀_e, show 2 * 2 = 4 by rfl]
            exact sigma_127_4_eq_ee
          have h1 : 262209281 ∣ σ 1 (P.m ^ 2) := by
            rw [sigma_m_sq_eq_prod_components_ee P]
            exact hσ127 ▸ Finset.dvd_prod_of_mem _ hq₀_mem
          exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
        have h262_m : 262209281 ∈ P.m.primeFactors := by
          rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P prime_262209281_ee (by decide) h262_2n
            with hp_eq | hmem
          · rw [← hp13] at hp_eq; exact absurd hp_eq (by decide)
          · exact hmem
        have h1231_S' : 1231 ∈ S' := by
          rcases brauer_step_S'_ee hodd P hrest h262_m (by decide) 1231 (by norm_num) (by norm_num)
              (phi3_dvd_of_mod_ee (by norm_num : 262209281 % 1231 = 126 % 1231) (by norm_num))
            with hp_eq | hq_eq | hmem
          · rw [← hp13] at hp_eq; exact absurd hp_eq (by decide)
          · exact absurd hq_eq (by decide)
          · exact hmem
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_ee (L := [7, 19, 1231]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        exact absurd (le_trans h3le hS'_le2) (by decide)
      · have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_ee (L := [7, 19, 127]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        exact absurd (le_trans h3le hS'_le2) (by decide)

private lemma brauer_branch_B_ee
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (h13_mem : 13 ∈ P.m.primeFactors) (h13_e : P.m.factorization 13 = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ 13 → P.m.factorization q = 1)
    (h2n_3 : (2 * n).factorization 3 = 2)
    (hS'_le2 : ((P.m.primeFactors.erase 13).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase 13).filter (fun q ↦ q % 3 = 1)
  have h30941_2n : 30941 ∣ 2 * n := by
    have hσ13 : σ 1 (13 ^ (2 * P.m.factorization 13)) = 30941 := by
      rw [h13_e, show 2 * 2 = 4 by rfl]
      exact sigma_thirteen_4_eq_ee
    have h1 : 30941 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact hσ13 ▸ Finset.dvd_prod_of_mem _ h13_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
  have hp30941 : Nat.Prime 30941 := by norm_num
  rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P hp30941 (by decide) h30941_2n
    with hp30941_eq | h30941_m
  · have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
    have h81_p1 : 81 ∣ P.p + 1 := by
      rw [← hp30941_eq]
      norm_num
    have h81_2n : 3 ^ 4 ∣ 2 * n :=
      dvd_trans (dvd_trans h81_p1 (one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd))
        (sigma_p_dvd_two_mul_ee P)
    have h2n_ne0 : 2 * n ≠ 0 := mul_ne_zero (by decide) hperf.2.ne'
    have h4le : 4 ≤ (2 * n).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization h2n_ne0).mp h81_2n
    omega
  · have h14083_S' : 14083 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h30941_m (by decide) 14083 (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 30941 % 14083 = 2775 % 14083) (by norm_num))
        with hp_eq | hq_eq | hmem
      · have := P.hp4; omega
      · omega
      · exact hmem
    have h14083_m : 14083 ∈ P.m.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp h14083_S').1).2
    have h4591_S' : 4591 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h14083_m (by decide) 4591 (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 14083 % 4591 = 310 % 4591) (by norm_num))
        with hp_eq | hq_eq | hmem
      · have := P.hp4; omega
      · omega
      · exact hmem
    have h157 : 157 = P.p ∨ 157 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h30941_m (by decide) 157 (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 30941 % 157 = 12 % 157) (by norm_num))
        with hp_eq | hq_eq | hmem
      · exact Or.inl hp_eq
      · omega
      · exact Or.inr hmem
    rcases h157 with hp157 | h157_S'
    · have h433_S' : 433 ∈ S' := by
        rcases brauer_step_S'_ee hodd P hrest h30941_m (by decide) 433 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_ee (by norm_num : 30941 % 433 = 198 % 433) (by norm_num))
          with hp_eq | hq_eq | hmem
        · omega
        · omega
        · exact hmem
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [14083, 4591, 433]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [14083, 4591, 157]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega

private lemma brauer_branch_C1_ee
    {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1)
    (h13_S' : 13 ∈ (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1))
    (hp61 : 61 = P.p)
    (hS'_le2 : ((P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
  have h31 : 31 = q₀ ∨ 31 ∈ S' := by
    have h31_m : 31 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_ee P (by norm_num) (by decide) (by rw [← hp61]; norm_num)
    by_cases h31q : 31 = q₀
    · exact Or.inl h31q
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h31q, h31_m⟩, by norm_num⟩)
  rcases h31 with hq₀31 | h31_S'
  · subst hq₀31
    have h11_2n : 11 ∣ 2 * n := by
      have hσ31 : σ 1 (31 ^ (2 * P.m.factorization 31)) = 5 * 11 * 17351 := by
        rw [hq₀_e, show 2 * 2 = 4 by rfl]
        exact sigma_31_4_eq_ee
      have h1 : 11 ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact dvd_trans ⟨5 * 17351, by rw [hσ31]; ring⟩ (Finset.dvd_prod_of_mem _ hq₀_mem)
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have h11_m : 11 ∈ P.m.primeFactors := by
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h11_2n
        with hp_eq | hmem
      · omega
      · exact hmem
    have h7_S' : 7 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h11_m (by decide) 7 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · rw [← hp61] at hp_eq; exact absurd hp_eq (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h19_S' : 19 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h11_m (by decide) 19 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · rw [← hp61] at hp_eq; exact absurd hp_eq (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h3le : 3 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [13, 7, 19]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    omega
  · have h31_ne : 31 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h31_S').1).1
    have h31_m : 31 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h31_S').1).2
    have h331 : 331 = q₀ ∨ 331 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h31_m h31_ne 331 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · omega
      · exact Or.inl hq_eq
      · exact Or.inr hmem
    rcases h331 with hq₀331 | h331_S'
    · subst hq₀331
      have h37861_2n : 37861 ∣ 2 * n := by
        have hσ331 : σ 1 (331 ^ (2 * P.m.factorization 331)) = 5 * 37861 * 63601 := by
          rw [hq₀_e, show 2 * 2 = 4 by rfl]
          exact sigma_331_4_eq_ee
        have h1 : 37861 ∣ σ 1 (P.m ^ 2) := by
          rw [sigma_m_sq_eq_prod_components_ee P]
          exact dvd_trans ⟨5 * 63601, by rw [hσ331]; ring⟩ (Finset.dvd_prod_of_mem _ hq₀_mem)
        exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
      have h37861_S' : 37861 ∈ S' := by
        rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h37861_2n
          with hp_eq | hmem
        · omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hmem⟩, by norm_num⟩
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [13, 31, 37861]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [13, 31, 331]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega

private lemma brauer_branch_C2_ee
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (h61_mem : 61 ∈ P.m.primeFactors) (h61_e : P.m.factorization 61 = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ 61 → P.m.factorization q = 1)
    (h13_S' : 13 ∈ (P.m.primeFactors.erase 61).filter (fun q ↦ q % 3 = 1))
    (hS'_le2 : ((P.m.primeFactors.erase 61).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase 61).filter (fun q ↦ q % 3 = 1)
  have hσ61_2n : 5 * 131 * 21491 ∣ 2 * n := by
    have hσ61 : σ 1 (61 ^ (2 * P.m.factorization 61)) = 5 * 131 * 21491 := by
      rw [h61_e, show 2 * 2 = 4 by rfl]
      exact sigma_61_4_eq_ee
    have h1 : 5 * 131 * 21491 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact hσ61 ▸ Finset.dvd_prod_of_mem _ h61_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
  by_cases hp5 : P.p = 5
  · have h131_m : 131 ∈ P.m.primeFactors := by
      have h131_2n : 131 ∣ 2 * n := dvd_trans ⟨5 * 21491, by ring⟩ hσ61_2n
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h131_2n
        with hp_eq | hmem
      · rw [hp5] at hp_eq; exact absurd hp_eq (by decide)
      · exact hmem
    have h21491_m : 21491 ∈ P.m.primeFactors := by
      have h21491_2n : 21491 ∣ 2 * n := dvd_trans ⟨5 * 131, by ring⟩ hσ61_2n
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h21491_2n
        with hp_eq | hmem
      · rw [hp5] at hp_eq; exact absurd hp_eq (by decide)
      · exact hmem
    have h17293_S' : 17293 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h131_m (by decide) 17293 (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 131 % 17293 = 131 % 17293) (by norm_num))
        with hp_eq | hq_eq | hmem
      · rw [hp5] at hp_eq; exact absurd hp_eq (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h421_S' : 421 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h21491_m (by decide) 421 (by norm_num) (by norm_num)
          (phi3_dvd_of_mod_ee (by norm_num : 21491 % 421 = 20 % 421) (by norm_num))
        with hp_eq | hq_eq | hmem
      · rw [hp5] at hp_eq; exact absurd hp_eq (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h3le : 3 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [13, 17293, 421]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    exact absurd (le_trans h3le hS'_le2) (by decide)
  · have h5_m : 5 ∈ P.m.primeFactors := by
      have h5_2n : 5 ∣ 2 * n := dvd_trans ⟨131 * 21491, by ring⟩ hσ61_2n
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h5_2n
        with hp_eq | hmem
      · exact absurd hp_eq.symm hp5
      · exact hmem
    have h31_S' : 31 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h5_m (by decide) 31 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · have hp4 := P.hp4; rw [← hp_eq] at hp4; exact absurd hp4 (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h31_m : 31 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h31_S').1).2
    have h331_S' : 331 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h31_m (by decide) 331 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · have hp4 := P.hp4; rw [← hp_eq] at hp4; exact absurd hp4 (by decide)
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h3le : 3 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [13, 31, 331]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    exact absurd (le_trans h3le hS'_le2) (by decide)

private lemma brauer_branch_C3_ee
    {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1)
    (h13_S' : 13 ∈ (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1))
    (h61_S' : 61 ∈ (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1))
    (hS'_le2 : ((P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)).card ≤ 2) : False := by
  set S' := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
  have h61_ne : 61 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h61_S').1).1
  have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h61_S').1).2
  have h97 : 97 = P.p ∨ 97 = q₀ ∨ 97 ∈ S' :=
    brauer_step_S'_ee hodd P hrest h61_m h61_ne 97 (by norm_num) (by norm_num) (by norm_num)
  rcases h97 with hp97 | hq₀97 | h97_S'
  · have h7 : 7 = q₀ ∨ 7 ∈ S' := by
      have h7_m : 7 ∈ P.m.primeFactors :=
        prime_dvd_p_add_one_mem_m_ee P (by norm_num) (by decide) (by rw [← hp97]; norm_num)
      by_cases h7q : 7 = q₀
      · exact Or.inl h7q
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h7q, h7_m⟩, by norm_num⟩)
    rcases h7 with hq₀7 | h7_S'
    · subst hq₀7
      exact brauer_q0_eq_seven_contra_ee P hq₀_mem hq₀_e hrest
        (by omega) (by omega) (by omega) hS'_le2
    · have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_ee (L := [7, 13, 61]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
  · subst hq₀97
    have h11_2n : 11 ∣ 2 * n := by
      have h11_σ97 : 11 ∣ σ 1 (97 ^ (2 * P.m.factorization 97)) := by
        rw [hq₀_e, show 2 * 2 = 4 by rfl]
        exact eleven_dvd_sigma_97_4_ee
      have h1 : 11 ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_ee P]
        exact dvd_trans h11_σ97 (Finset.dvd_prod_of_mem _ hq₀_mem)
      exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
    have h11_m : 11 ∈ P.m.primeFactors := by
      rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h11_2n
        with hp_eq | hmem
      · have := P.hp4; omega
      · exact hmem
    have h7_S' : 7 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h11_m (by decide) 7 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · have := P.hp4; omega
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h19_S' : 19 ∈ S' := by
      rcases brauer_step_S'_ee hodd P hrest h11_m (by decide) 19 (by norm_num) (by norm_num) (by norm_num)
        with hp_eq | hq_eq | hmem
      · have := P.hp4; omega
      · exact absurd hq_eq (by decide)
      · exact hmem
    have h4le : 4 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [7, 13, 19, 61]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    omega
  · have h3le : 3 ≤ S'.card :=
      card_ge_of_list_subset_ee (L := [13, 61, 97]) rfl (by decide) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    omega

/-- **[Bloc 1 — Théorème 5 (Brauer 1943, cas `q₀ ≡ 1 (mod 3)`)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` possédant un unique facteur
premier `q₀ ∈ P.m.primeFactors` d'exposant `2`, tous les autres d'exposant `1`, avec
`q₀ % 3 = 1`. -/
theorem no_odd_perfect_brauer_of_mod_three_eq_one
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1)
    (hq₀_mod3 : q₀ % 3 = 1) : False := by
  have h3_dvd : 3 ∣ n := brauer_three_dvd n hodd hperf P hq₀_mem hq₀_e hrest
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_ee P Nat.prime_three (by decide)
      (dvd_mul_of_dvd_right h3_dvd 2)).resolve_left hp_ne3.symm
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  have h3_e1 : P.m.factorization 3 = 1 := hrest 3 h3_mem hq₀_ne3.symm
  set S' : Finset ℕ := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
  have h2n_3 : (2 * n).factorization 3 = 2 := by
    rw [factorization_two_mul_n_eq_two_mul_m_ee hperf P Nat.prime_three (by decide) hp_ne3.symm,
      h3_e1]
  have hS'_card : S'.card ≤ 2 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      rw [sigma_m_sq_eq_prod_components_ee P,
        Nat.factorization_prod_apply fun q hq ↦
          (sigma_prime_pow_pos_ee (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hS'_sub : S' ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset q₀ P.m.primeFactors)
    have hcard_le_sum : S'.card ≤
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      have h1 : S'.card ≤ ∑ q ∈ S', (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
        have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        have hq_odd : Odd q := odd_of_mem_m_primeFactors_ee hodd P hq_m
        have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [hrest q hq_m hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          exact (phi3_properties_ee hq_prime hq_odd).2.mpr hq_mod
        have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos_ee hq_prime _).ne'⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset hS'_sub)
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_ee P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_ee P) 3
    omega
  have h13_2n : 13 ∣ 2 * n := by
    have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
      rw [h3_e1, mul_one, sigma_one_prime_pow Nat.prime_three 2]
      norm_num
    have h1 : 13 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_ee P]
      exact hσ3 ▸ Finset.dvd_prod_of_mem _ h3_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_ee P)
  have h13 : 13 = P.p ∨ 13 = q₀ ∨ 13 ∈ S' := by
    rcases prime_dvd_two_mul_n_mem_or_eq_p_ee P (by norm_num) (by decide) h13_2n with hp_eq | hmem
    · exact Or.inl hp_eq
    · by_cases h13q : 13 = q₀
      · exact Or.inr (Or.inl h13q)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h13q, hmem⟩, by norm_num⟩))
  rcases h13 with hp13 | hq₀13 | h13_S'
  · exact brauer_branch_A_ee hodd P hq₀_mem hq₀_e hrest hp13 hS'_card
  · subst hq₀13
    exact brauer_branch_B_ee hodd hperf P hq₀_mem hq₀_e hrest h2n_3 hS'_card
  · have h13_ne : 13 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h13_S').1).1
    have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h13_S').1).2
    have h61 : 61 = P.p ∨ 61 = q₀ ∨ 61 ∈ S' :=
      brauer_step_S'_ee hodd P hrest h13_m h13_ne 61 (by norm_num) (by norm_num) (by norm_num)
    rcases h61 with hp61 | hq₀61 | h61_S'
    · exact brauer_branch_C1_ee hodd P hq₀_mem hq₀_e hrest h13_S' hp61 hS'_card
    · subst hq₀61
      exact brauer_branch_C2_ee hodd P hq₀_mem hq₀_e hrest h13_S' hS'_card
    · exact brauer_branch_C3_ee hodd P hq₀_mem hq₀_e hrest h13_S' h61_S' hS'_card

/-- **[Bloc 1 — Théorème 6 (Théorème complet de Brauer, 1943)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` possédant un unique facteur
premier `q₀ ∈ P.m.primeFactors` d'exposant `2` et tous les autres d'exposant `1`. -/
theorem no_odd_perfect_brauer
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {q₀ : ℕ} (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 2)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) : False := by
  by_cases h1 : q₀ % 3 = 1
  · exact no_odd_perfect_brauer_of_mod_three_eq_one n hodd hperf P hq₀_mem hq₀_e hrest h1
  · exact no_odd_perfect_brauer_of_not_mod_three_eq_one n hodd hperf P hq₀_mem hq₀_e hrest h1

private theorem radical_factorization_apply_ee (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
      ∑ p ∈ m.primeFactors, if q = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem bigOmega_mul_ee {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [hperm.length_eq, List.length_append]

private theorem bigOmega_prime_pow_ee {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_ge_of_prime_pow_dvd_ee {k q e : ℕ} (hq : q.Prime) (hk0 : k ≠ 0)
    (he : e ≤ k.factorization q) : e ≤ bigOmega k := by
  have hdvd : q ^ e ∣ k := dvd_trans (Nat.pow_dvd_pow q he) (Nat.ordProj_dvd k q)
  rcases hdvd with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro ht_eq
    rw [ht_eq, mul_zero] at ht
    exact hk0 ht
  rw [ht, bigOmega_mul_ee (pow_ne_zero e hq.ne_zero) ht0, bigOmega_prime_pow_ee hq e]
  omega

/-- **[Bloc 1 — Théorème 7 (`15 * rad(m) ≤ m` et bornes quadratiques associées)]** :
Pour tout nombre parfait impair `n = p ^ α * m ^ 2` et toute paramétrisation `P` :
- `15 * radical P.m ≤ P.m` ;
- `225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2` ;
- `225 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n`. -/
theorem fifteen_mul_radical_m_le (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    15 * radical P.m ≤ P.m ∧
    225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
    225 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
  have hm_pos : 0 < P.m := m_pos_ee P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hm_eq
    omega
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hk_dvd_m (by decide)) _
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hk_dvd_n))
    · exact hod
  have hfact : ∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1 := by
    intro q hq
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply,
      radical_factorization_apply_ee P.m q]
    simp only [hq, ↓reduceIte]
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    apply no_odd_perfect_squarefree_m n hodd hperf P
    intro q hq
    rw [hfact q hq, hk1, Nat.factorization_one, zero_apply]
  have hk_not_prime : k.Prime → False := by
    intro hk_prime
    have hk_mem : k ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_prime, hk_dvd_m, hm0⟩
    have hk_e : P.m.factorization k = 2 := by
      rw [hfact k hk_mem, hk_prime.factorization_self]
    have hrest : ∀ q ∈ P.m.primeFactors, q ≠ k → P.m.factorization q = 1 := by
      intro q hq hqk
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hkq : k.factorization q = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hqk ((Nat.prime_dvd_prime_iff_eq hq_prime hk_prime).mp hdvd)
      rw [hfact q hq, hkq, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hk_mem hk_e hrest
  have hk_ge15 : 15 ≤ k := by
    by_contra hlt
    have hk_odd_mod : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hcases : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 := by omega
    rcases hcases with hk3 | hk5 | hk7 | hk9 | hk11 | hk13
    · exact hk_not_prime (hk3 ▸ by norm_num)
    · exact hk_not_prime (hk5 ▸ by norm_num)
    · exact hk_not_prime (hk7 ▸ by norm_num)
    · rw [hk9] at hk_dvd_m hfact
      have h3_dvd_m : 3 ∣ P.m := dvd_trans (by decide : 3 ∣ 9) hk_dvd_m
      have h3_mem : 3 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_m, hm0⟩
      have h3_e : P.m.factorization 3 = 3 := by
        have h9 : (9 : ℕ).factorization 3 = 2 := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.prime_three.factorization_pow,
            Finsupp.single_eq_same]
        rw [hfact 3 h3_mem, h9]
      have hrest : ∀ q ∈ P.m.primeFactors, q ≠ 3 → P.m.factorization q = 1 := by
        intro q hq hq3
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have h9_q : (9 : ℕ).factorization q = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          right; left
          intro hdvd
          have hq_dvd_3 : q ∣ 3 :=
            hq_prime.dvd_of_dvd_pow (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hdvd)
          exact hq3 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq_dvd_3)
        rw [hfact q hq, h9_q, zero_add]
      have hmod3 := (hagis_mcdaniel_cubic_three_dvd_and_cases n hodd hperf P h3_mem h3_e hrest).2.1
      omega
    · exact hk_not_prime (hk11 ▸ by norm_num)
    · exact hk_not_prime (hk13 ▸ by norm_num)
  have h15rad : 15 * radical P.m ≤ P.m := by
    calc
      15 * radical P.m ≤ k * radical P.m := Nat.mul_le_mul_right _ hk_ge15
      _ = P.m := hm_eq
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h225sq : 225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 := by
    have hsq : (15 * radical P.m) ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left h15rad 2
    calc
      225 * (radical n) ^ 2 = P.p ^ 2 * (15 * radical P.m) ^ 2 := by rw [hrad_eq]; ring
      _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ hsq
  have h225n : 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα : P.p ^ (P.α - 1) * P.p ^ 2 = P.p * P.p ^ P.α := by
      have hpow : P.p ^ (P.α - 1) * P.p = P.p ^ P.α := by
        rw [← pow_succ, Nat.sub_add_cancel hα1]
      calc
        P.p ^ (P.α - 1) * P.p ^ 2 = (P.p ^ (P.α - 1) * P.p) * P.p := by ring
        _ = P.p ^ P.α * P.p := by rw [hpow]
        _ = P.p * P.p ^ P.α := by ring
    calc
      225 * P.p ^ (P.α - 1) * (radical n) ^ 2
        = P.p ^ (P.α - 1) * (225 * (radical n) ^ 2) := by ring
      _ ≤ P.p ^ (P.α - 1) * (P.p ^ 2 * P.m ^ 2) := Nat.mul_le_mul_left _ h225sq
      _ = (P.p ^ (P.α - 1) * P.p ^ 2) * P.m ^ 2 := by ring
      _ = P.p * (P.p ^ P.α * P.m ^ 2) := by rw [hpα]; ring
      _ = P.p * n := congrArg (P.p * ·) P.hn_eq.symm
  exact ⟨h15rad, h225sq, h225n⟩

/-- **[Bloc 1 — Théorème 8 (Bornes serrées sur `bigOmega n` via Brauer et McDaniel)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `2 ≤ bigOmega (P.m / radical P.m)` ;
- `2 * omega n + 3 ≤ bigOmega n` et `13 ≤ bigOmega n` ;
- si `5 ≤ P.α`, alors `2 * omega n + 7 ≤ bigOmega n` et `17 ≤ bigOmega n` ;
- si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 9 = 4`, alors `2 * omega n + 23 ≤ bigOmega n`
  et `33 ≤ bigOmega n` ;
- si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 27 = 13`, alors `2 * omega n + 77 ≤ bigOmega n`
  et `87 ≤ bigOmega n`. -/
theorem odd_perfect_bigOmega_lower_bounds_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    2 ≤ bigOmega (P.m / radical P.m) ∧
    2 * omega n + 3 ≤ bigOmega n ∧
    13 ≤ bigOmega n ∧
    (5 ≤ P.α → 2 * omega n + 7 ≤ bigOmega n ∧ 17 ≤ bigOmega n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 9 = 4) →
      2 * omega n + 23 ≤ bigOmega n ∧ 33 ≤ bigOmega n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 27 = 13) →
      2 * omega n + 77 ≤ bigOmega n ∧ 87 ≤ bigOmega n) := by
  obtain ⟨hid, _, hk2⟩ := odd_perfect_bigOmega_identity n hodd hperf P
  have hα_ge1 : 1 ≤ P.α := by have := P.hα4; omega
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hid' : bigOmega n + 2 = P.α + 2 * omega n + 2 * bigOmega (P.m / radical P.m) := by
    have hge2 : 2 ≤ P.α + 2 * omega n := by omega
    linarith [Nat.sub_add_cancel hge2, hid]
  clear hid
  have hk_ge2 : 2 ≤ bigOmega (P.m / radical P.m) := by
    refine hk2 ?_
    rintro ⟨q₀, hq₀_mem, hq₀_e, hrest⟩
    exact no_odd_perfect_brauer n hodd hperf P hq₀_mem hq₀_e hrest
  have h_base : 2 * omega n + 3 ≤ bigOmega n := by linarith
  have h_13 : 13 ≤ bigOmega n := by linarith
  have h_α5 : 5 ≤ P.α → 2 * omega n + 7 ≤ bigOmega n ∧ 17 ≤ bigOmega n := fun hα5 ↦
    ⟨by linarith, by linarith⟩
  have hm0 : P.m ≠ 0 := (m_pos_ee P).ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hk_mul : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk, zero_mul] at hk_mul
    exact hm0 hk_mul.symm
  have hk3_sub : 3 ∈ P.m.primeFactors → k.factorization 3 + 1 = P.m.factorization 3 := by
    intro h3_mem
    conv_rhs => rw [← hk_mul]
    rw [Nat.factorization_mul hk0 hrad_pos.ne', add_apply, radical_factorization_apply_ee P.m 3]
    simp only [h3_mem, ↓reduceIte]
  have h_mod9 : (∀ q ∈ P.m.primeFactors, P.m.factorization q % 9 = 4) →
      2 * omega n + 23 ≤ bigOmega n ∧ 33 ≤ bigOmega n := by
    intro hm9
    obtain ⟨h3_mem, h3_ge13, _⟩ :=
      thirteen_le_m_factorization_three_of_all_mod_nine_eq_four n hodd hperf P hm9
    have hk3_ge12 : 12 ≤ k.factorization 3 := by
      have := hk3_sub h3_mem
      omega
    have hk_ge12 : 12 ≤ bigOmega (P.m / radical P.m) := by
      change 12 ≤ bigOmega k
      exact bigOmega_ge_of_prime_pow_dvd_ee Nat.prime_three hk0 hk3_ge12
    exact ⟨by linarith, by linarith⟩
  have h_mod27 : (∀ q ∈ P.m.primeFactors, P.m.factorization q % 27 = 13) →
      2 * omega n + 77 ≤ bigOmega n ∧ 87 ≤ bigOmega n := by
    intro hm27
    obtain ⟨h3_mem, h3_ge40, _⟩ :=
      forty_le_m_factorization_three_of_all_mod_twentyseven_eq_thirteen n hodd hperf P hm27
    have hk3_ge39 : 39 ≤ k.factorization 3 := by
      have := hk3_sub h3_mem
      omega
    have hk_ge39 : 39 ≤ bigOmega (P.m / radical P.m) := by
      change 39 ≤ bigOmega k
      exact bigOmega_ge_of_prime_pow_dvd_ee Nat.prime_three hk0 hk3_ge39
    exact ⟨by linarith, by linarith⟩
  exact ⟨hk_ge2, h_base, h_13, h_α5, h_mod9, h_mod27⟩

/-- **[Bloc 1 — Théorème 9 (Filtre anti-*spoof* de Descartes)]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 22021¹` viole simultanément
la perfection, la primalité de `22021`, la borne `13 ≤ bigOmega n` (`Ω = 11 < 13`, et
`< 2 * 6 + 3`), la borne `15 * rad(m) ≤ m` (`k = 1 < 15`) et `225 * rad(n)² ≤ p² * m²`. -/
theorem descartesSpoof_even_exponents_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 ∧
    omega (spoofValue descartesSpoof).natAbs = 6 ∧
    bigOmega (spoofValue descartesSpoof).natAbs = 11 ∧
    bigOmega (spoofValue descartesSpoof).natAbs < 13 ∧
    bigOmega (spoofValue descartesSpoof).natAbs <
      2 * omega (spoofValue descartesSpoof).natAbs + 3 ∧
    3003 < 15 * 3003 ∧
    61 ^ 2 * 57057 ^ 2 < 225 * (radical (spoofValue descartesSpoof).natAbs) ^ 2 := by
  obtain ⟨hval, _, _, _, _, _, _, hnp22021, _, hω, hΩ, _⟩ :=
    descartesSpoof_zelinsky_and_roberts_filter
  obtain ⟨hrad, hnp_perf⟩ := descartesSpoof_true_radical_eq_and_not_perfect
  rw [hval]
  refine ⟨rfl, ?_, hnp22021, hω, hΩ, by omega, by omega, by norm_num, ?_⟩
  · simpa only [hval] using hnp_perf
  · rw [← hval, hrad]
    norm_num

end Strategy.Proofs
