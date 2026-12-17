module

public import Assumptions.Proofs.SylvesterOmega
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.Proofs.MultiComponentABC
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Bornes supérieures sur le radical (`Klurman 2016`, `Luca–Pomerance 2010`) et bande étroite de Dris

Démontre intégralement sur `ℕ` (zéro `ℝ`, zéro `sorry`, zéro `axiom`) :
1. **Bloc 1 — Borne inférieure et Niveau 1** :
   - `no_odd_perfect_below_538319925` (`instance : GoalNoOddPerfectBelow 538319925`), obtenu par
     couplage de `sylvester_omega_ge_five` (`ω(n) ≥ 5`), `sylvester_not_dvd_105` et Steuerwald ;
   - `radical_sq_bound_of_alpha_ge_five` (`5 ≤ α → 1125 * rad(n) ^ 2 ≤ n`) ;
   - `radical_pow_six_lt_pow_four` (`243 * rad(n) ^ 6 < n ^ 4`).
2. **Bloc 2 — Dichotomie de Klurman (2016) pour `α = 1`** :
   - `alpha_one_klurman_dichotomy`, réduisant tout nombre parfait impair avec `α = 1` à trois
     issues explicites autour de l'unique premier générateur `q ∈ P.m.primeFactors`.
3. **Bloc 3 — Bornes globales, critère anti-*spoof* et bande étroite de Dris** :
   - `klurman_odd_perfect_radical_bound` (`rad(n) ^ 14 < n ^ 9`) et
     `klurman_perfect_radical_bound` (`rad(n) ^ 14 < 2 ^ 14 * n ^ 9`) ;
   - `even_perfect_radical_sq_lt_eight_mul` (`Even n → rad(n) ^ 2 < 8 * n`) ;
   - `luca_pomerance_odd_perfect_upper_bound` (`rad(n) ^ 26 < n ^ 17`) et
     `luca_pomerance_perfect_upper_bound` (`rad(n) ^ 26 < 2 ^ 26 * n ^ 17`) ;
   - `descartesSpoof_formal_violates_klurman_and_luca_pomerance` (violation explicite des deux
     bornes par le produit des bases formelles du *spoof* de Descartes) ;
   - `dris_narrow_band_forces_high_exponent_generator` et `dris_narrow_band_radical_five_eighths` :
     la bande étroite de Dris (`v < u < 2 * v`) élimine les issues (B) et (C) et force l'issue (H)
     (`8 * rad(n) ^ 8 < 81 * n ^ 5`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés sur `ℕ` -/

private theorem odd_of_dvd_odd' {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors' {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd' hodd hqdvd

private theorem sigma_prime_pow_pos' {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_dvd_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

/-- **Auxiliaire 0.1** : Pour tout `m ≠ 0` et `q ∈ m.primeFactors`,
`q ^ (v_q(m) - 1) * rad(m) ≤ m`. -/
private theorem pow_pred_mul_radical_le {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) * radical m ≤ m := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge1 : 1 ≤ m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : q ^ (m.factorization q - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hq, ← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
      have hne : m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

/-- **Auxiliaire 0.2** : Si `q ^ 2` divise un produit fini `∏ i ∈ s, f i`, alors soit `q ^ 2`
divise un facteur individuel, soit `q` divise deux facteurs distincts. -/
private theorem prime_sq_dvd_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
    (∃ i ∈ s, q ^ 2 ∣ f i) ∨ (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ q ∣ f i ∧ q ∣ f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self q (by decide)) hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hqa : q ∣ f a
    · obtain ⟨t, ht⟩ := hqa
      have hq_rest : q ∣ t * ∏ i ∈ s, f i := by
        rw [sq, ht, mul_assoc] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      rcases hq.dvd_mul.mp hq_rest with hqt | hqs
      · left
        refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        rw [sq, ht]
        exact mul_dvd_mul_left q hqt
      · right
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod' s f hq hqs
        refine ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      have hsq_s : q ^ 2 ∣ ∏ i ∈ s, f i := hcop.dvd_of_dvd_mul_left hdvd
      rcases ih hsq_s with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

/-- **Auxiliaire 0.3** : Si `h ∣ r ^ 2 * A` avec `r` premier et `¬ (r ^ 2 ∣ h)`, alors `h ∣ r * A`. -/
private theorem dvd_prime_mul_of_dvd_prime_sq_mul {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by
        rw [← hh', ← mul_assoc, ← sq]
        exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    have hcop' : Nat.Coprime h' r := (hr.coprime_iff_not_dvd.mpr hnot').symm
    have hdvdA : h' ∣ A := hcop'.dvd_of_dvd_mul_left hdvd'
    rw [hh']
    exact mul_dvd_mul_left r hdvdA
  · have hcop : Nat.Coprime h (r ^ 2) := (hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) r

/-- **Auxiliaire 0.4** : Pour tout premier impair `r` et tout `e : ℕ`,
`2 * σ 1 (r ^ e) < 3 * r ^ e`. -/
private theorem two_mul_sigma_prime_pow_lt_three_mul {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    have := Nat.odd_iff.mp hodd
    omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by
    rw [pow_succ'] at hgeom
    omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc
      (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Auxiliaire 0.5** : Si `r` est impair (`3 ≤ r`) et `q ^ 2 ∣ r ^ 2 + r + 1`, alors
`3 * q ^ 2 ≤ r ^ 2 + r + 1` et `3 * q ^ 2 < 2 * r ^ 2`. -/
private theorem three_mul_sq_le_quad_of_sq_dvd {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
    (hdvd : q ^ 2 ∣ r ^ 2 + r + 1) :
    3 * q ^ 2 ≤ r ^ 2 + r + 1 ∧ 3 * q ^ 2 < 2 * r ^ 2 := by
  obtain ⟨j, hj⟩ := hdvd
  have hj_ne0 : j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hj
    omega
  have hj_ne1 : j ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hj
    have hr_lt_q : r < q := by
      by_contra hle
      have hqr : q ≤ r := Nat.le_of_not_lt hle
      have hsq : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr 2
      omega
    have hr1_le_q : r + 1 ≤ q := hr_lt_q
    have hsq : (r + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hr1_le_q 2
    have hexp : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hj_ne2 : j ≠ 2 := by
    intro h2
    rw [h2] at hj
    obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  have hj3 : 3 ≤ j := by omega
  have h1 : 3 * q ^ 2 ≤ r ^ 2 + r + 1 := by
    rw [hj, mul_comm 3 (q ^ 2)]
    exact Nat.mul_le_mul_left (q ^ 2) hj3
  have h2 : r ^ 2 + r + 1 < 2 * r ^ 2 := by
    have hr_sq : 3 * r ≤ r ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right r hr3
    omega
  exact ⟨h1, lt_of_le_of_lt h1 h2⟩

/-- **Auxiliaire 0.6** : Si un premier `q` divise simultanément `r₁ ^ 2 + r₁ + 1` et
`r₂ ^ 2 + r₂ + 1` avec `r₁ < r₂` impairs, alors `q ≤ r₁ + r₂ + 1` et `q < 2 * r₂`. -/
private theorem prime_dvd_quad_pair_bounds {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q ≤ r₁ + r₂ + 1 ∧ q < 2 * r₂ := by
  set δ : ℕ := r₂ - r₁
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hlt.le).symm
  have hδ_pos : 0 < δ := by omega
  have hδ_ge2 : 2 ≤ δ := by
    have := Nat.odd_iff.mp h1
    have := Nat.odd_iff.mp h2
    omega
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by
    rw [hr₂_eq]
    ring
  have hq_mul : q ∣ δ * (r₁ + r₂ + 1) :=
    (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  have hq_le : q ≤ r₁ + r₂ + 1 := by
    rcases hq.dvd_mul.mp hq_mul with hqδ | hqsum
    · have : q ≤ δ := Nat.le_of_dvd hδ_pos hqδ
      omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

/-! ### Bloc 1 — Borne inférieure améliorée et Niveau 1 -/

private theorem pairwise_lt_sort' (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem prime_ge_5_of_gt_3' {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra hlt
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by norm_num)

private theorem prime_ge_7_of_gt_5' {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt
  have h6 : p = 6 := by omega
  subst h6
  exact absurd hp (by norm_num)

private theorem prime_ge_11_of_gt_7' {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt
  have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by norm_num)

private theorem prime_ge_13_of_gt_11' {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra hlt
  have h12 : p = 12 := by omega
  subst h12
  exact absurd hp (by norm_num)

private theorem prime_ge_17_of_gt_13' {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra hlt
  have hcases : p = 14 ∨ p = 15 ∨ p = 16 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by norm_num)

/-- **[Bloc 1 — Théorème 1 (Borne inférieure améliorée via Sylvester `ω(n) ≥ 5`)]** :
Tout nombre parfait impair vérifie `538319925 ≤ n`, d'où `GoalNoOddPerfectBelowStmt 538319925`
par voie purement algébrique (zéro recherche exhaustive). -/
theorem no_odd_perfect_below_538319925 : GoalNoOddPerfectBelowStmt 538319925 := by
  intro n hlt hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have homega5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have homega_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hm_card4 : 4 ≤ P.m.primeFactors.card := by
    change 4 ≤ omega P.m
    omega
  have h3rad : 3 * radical P.m ≤ P.m := (radical_bounds_of_steuerwald n hodd hperf P).1
  set Lm : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hLm_len : 4 ≤ Lm.length := by rw [Finset.length_sort]; exact hm_card4
  have hLm_lt : Lm.Pairwise (· < ·) := pairwise_lt_sort' P.m.primeFactors
  have hLm_prime : ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n := by
    intro i hi
    have hmem : Lm[i] ∈ P.m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : Lm[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd_m : Lm[i] ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
    have hdvd_n : Lm[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) _
    have hodd_i : Odd Lm[i] := odd_of_dvd_odd' hodd hdvd_n
    have := hp.two_le
    have := Nat.odd_iff.mp hodd_i
    exact ⟨hp, hodd_i, by omega, hdvd_n⟩
  set a := Lm[0]'(by omega)
  set b := Lm[1]'(by omega)
  set c := Lm[2]'(by omega)
  set d := Lm[3]'(by omega)
  have hab : a < b := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
  have hcd : c < d := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
  have ha_info := hLm_prime 0 (by omega)
  have hb_info := hLm_prime 1 (by omega)
  have hc_info := hLm_prime 2 (by omega)
  have hd_info := hLm_prime 3 (by omega)
  have habcd_le_rad : a * b * c * d ≤ radical P.m := by
    unfold radical
    have hsub : ({a, b, c, d} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hprod_eq : ∏ q ∈ ({a, b, c, d} : Finset ℕ), q = a * b * c * d := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)]
      ring
    rw [← hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
  have hn_ge : P.p * (3 * (a * b * c * d)) ^ 2 ≤ n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hp_le : P.p ≤ P.p ^ P.α := by
      calc
        P.p = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
    have hm_ge : 3 * (a * b * c * d) ≤ P.m := le_trans (Nat.mul_le_mul_left 3 habcd_le_rad) h3rad
    have hm2_ge : (3 * (a * b * c * d)) ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm_ge 2
    calc
      P.p * (3 * (a * b * c * d)) ^ 2 ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul hp_le hm2_ge
      _ = n := P.hn_eq.symm
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_ge13_of_ne5 : P.p ≠ 5 → 13 ≤ P.p := by
    intro hne5
    by_contra hlt13
    have := P.hp4
    have hcases : P.p = 1 ∨ P.p = 5 ∨ P.p = 9 := by omega
    rcases hcases with h1 | h5 | h9
    · exact P.hp_prime.ne_one h1
    · exact hne5 h5
    · exact absurd (h9 ▸ P.hp_prime) (by norm_num)
  have hge_bound : 538319925 ≤ n := by
    by_cases h3 : 3 ∣ n
    · by_cases h5 : 5 ∣ n
      · have h7 : ¬ (7 ∣ n) := by
          intro h7_dvd
          have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
          have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd
          exact sylvester_not_dvd_105 n hodd hperf h105
        have ha_ge3 : 3 ≤ a := ha_info.2.2.1
        by_cases hp_eq5 : P.p = 5
        · have hb_ne5 : b ≠ 5 := by
            intro hb5
            have h5m : 5 ∈ P.m.primeFactors := by
              rw [← hb5]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            have hp_not := (omega_and_radical_eq_of_params n P).2.1
            rw [hp_eq5] at hp_not
            exact hp_not h5m
          have hb_ne7 : b ≠ 7 := fun hb7 ↦ h7 (hb7 ▸ hb_info.2.2.2)
          have hb_ge11 : 11 ≤ b := by
            have hb5 : 5 ≤ b := prime_ge_5_of_gt_3' hb_info.1 (by omega)
            have hb7 : 7 ≤ b := prime_ge_7_of_gt_5' hb_info.1 (by omega)
            exact prime_ge_11_of_gt_7' hb_info.1 (by omega)
          have hc_ge13 : 13 ≤ c := prime_ge_13_of_gt_11' hc_info.1 (by omega)
          have hd_ge17 : 17 ≤ d := prime_ge_17_of_gt_13' hd_info.1 (by omega)
          have hprod : 3 * 11 * 13 * 17 ≤ a * b * c * d :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge11) hc_ge13) hd_ge17
          have hsq : (3 * (3 * 11 * 13 * 17)) ^ 2 ≤ (3 * (a * b * c * d)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
          have : 5 * (3 * (3 * 11 * 13 * 17)) ^ 2 ≤ P.p * (3 * (a * b * c * d)) ^ 2 :=
            Nat.mul_le_mul hp5 hsq
          omega
        · have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 hp_eq5
          have hb_ge5 : 5 ≤ b := prime_ge_5_of_gt_3' hb_info.1 (by omega)
          have hc_ne7 : c ≠ 7 := fun hc7 ↦ h7 (hc7 ▸ hc_info.2.2.2)
          have hc_ge11 : 11 ≤ c := by
            have hc7 : 7 ≤ c := prime_ge_7_of_gt_5' hc_info.1 (by omega)
            exact prime_ge_11_of_gt_7' hc_info.1 (by omega)
          have hd_ge13 : 13 ≤ d := prime_ge_13_of_gt_11' hd_info.1 (by omega)
          have hprod : 3 * 5 * 11 * 13 ≤ a * b * c * d :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge5) hc_ge11) hd_ge13
          have hsq : (3 * (3 * 5 * 11 * 13)) ^ 2 ≤ (3 * (a * b * c * d)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
          have : 13 * (3 * (3 * 5 * 11 * 13)) ^ 2 ≤ P.p * (3 * (a * b * c * d)) ^ 2 :=
            Nat.mul_le_mul hp13 hsq
          omega
      · have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 fun hp5 ↦ h5 (by
          rw [← hp5]
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _)
        have ha_ge3 : 3 ≤ a := ha_info.2.2.1
        have hb_ne5 : b ≠ 5 := fun hb5 ↦ h5 (hb5 ▸ hb_info.2.2.2)
        have hb_ge7 : 7 ≤ b := by
          have hb5 : 5 ≤ b := prime_ge_5_of_gt_3' hb_info.1 (by omega)
          exact prime_ge_7_of_gt_5' hb_info.1 (by omega)
        have hc_ge11 : 11 ≤ c := prime_ge_11_of_gt_7' hc_info.1 (by omega)
        have hd_ge13 : 13 ≤ d := prime_ge_13_of_gt_11' hd_info.1 (by omega)
        have hprod : 3 * 7 * 11 * 13 ≤ a * b * c * d :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge7) hc_ge11) hd_ge13
        have hsq : (3 * (3 * 7 * 11 * 13)) ^ 2 ≤ (3 * (a * b * c * d)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
        have : 13 * (3 * (3 * 7 * 11 * 13)) ^ 2 ≤ P.p * (3 * (a * b * c * d)) ^ 2 :=
          Nat.mul_le_mul hp13 hsq
        omega
    · have ha_ne3 : a ≠ 3 := fun ha3 ↦ h3 (ha3 ▸ ha_info.2.2.2)
      have ha_ge5 : 5 ≤ a := prime_ge_5_of_gt_3' ha_info.1 (by omega)
      have hb_ge7 : 7 ≤ b := prime_ge_7_of_gt_5' hb_info.1 (by omega)
      have hc_ge11 : 11 ≤ c := prime_ge_11_of_gt_7' hc_info.1 (by omega)
      have hd_ge13 : 13 ≤ d := prime_ge_13_of_gt_11' hd_info.1 (by omega)
      have hprod : 5 * 7 * 11 * 13 ≤ a * b * c * d :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_ge5 hb_ge7) hc_ge11) hd_ge13
      have hsq : (3 * (5 * 7 * 11 * 13)) ^ 2 ≤ (3 * (a * b * c * d)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
      have : 5 * (3 * (5 * 7 * 11 * 13)) ^ 2 ≤ P.p * (3 * (a * b * c * d)) ^ 2 :=
        Nat.mul_le_mul hp5 hsq
      omega
  omega

instance : GoalNoOddPerfectBelow 538319925 := ⟨no_odd_perfect_below_538319925⟩

/-- **[Bloc 1 — Théorème 2]** Lorsque `5 ≤ P.α`, le radical satisfait la majoration forte
`1125 * (radical n) ^ 2 ≤ n`. -/
theorem radical_sq_bound_of_alpha_ge_five (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    1125 * (radical n) ^ 2 ≤ n := by
  have hst := (radical_bounds_of_steuerwald n hodd hperf P).2.2
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hpow_split : P.p ^ (P.α - 1) = P.p * P.p ^ (P.α - 2) := by
    rw [← pow_succ', show P.α - 2 + 1 = P.α - 1 by omega]
  have hcancel : 9 * P.p ^ (P.α - 2) * (radical n) ^ 2 ≤ n := by
    have hmul : P.p * (9 * P.p ^ (P.α - 2) * (radical n) ^ 2) ≤ P.p * n := by
      calc
        P.p * (9 * P.p ^ (P.α - 2) * (radical n) ^ 2)
          = 9 * (P.p * P.p ^ (P.α - 2)) * (radical n) ^ 2 := by ring
        _ = 9 * P.p ^ (P.α - 1) * (radical n) ^ 2 := by rw [← hpow_split]
        _ ≤ P.p * n := hst
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
  have h125 : 125 ≤ P.p ^ (P.α - 2) := by
    calc
      125 = 5 ^ 3 := by decide
      _ ≤ P.p ^ 3 := Nat.pow_le_pow_left hp5 3
      _ ≤ P.p ^ (P.α - 2) := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  calc
    1125 * (radical n) ^ 2 = 9 * 125 * (radical n) ^ 2 := by ring
    _ ≤ 9 * P.p ^ (P.α - 2) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h125)
    _ ≤ n := hcancel

/-- **[Bloc 1 — Théorème 3 (Niveau 1 : borne `rad(n) ^ 6 < n ^ 4 / 243`)]** :
Tout nombre parfait impair vérifie `243 * (radical n) ^ 6 < n ^ 4`. -/
theorem radical_pow_six_lt_pow_four (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    243 * (radical n) ^ 6 < n ^ 4 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hst := (radical_bounds_of_steuerwald n hodd hperf P).2.2
  have h9rad : 9 * (radical n) ^ 2 ≤ P.p * n := by
    have h1 : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
    calc
      9 * (radical n) ^ 2 = 9 * 1 * (radical n) ^ 2 := by ring
      _ ≤ 9 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h1)
      _ ≤ P.p * n := hst
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  have hp3 : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem
  have hcube : (9 * (radical n) ^ 2) ^ 3 ≤ (P.p * n) ^ 3 := Nat.pow_le_pow_left h9rad 3
  have hmul : 3 * (243 * (radical n) ^ 6) < 3 * n ^ 4 := by
    calc
      3 * (243 * (radical n) ^ 6) = (9 * (radical n) ^ 2) ^ 3 := by ring
      _ ≤ (P.p * n) ^ 3 := hcube
      _ = P.p ^ 3 * n ^ 3 := by ring
      _ < (3 * n) * n ^ 3 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 3)
      _ = 3 * n ^ 4 := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Bloc 2 — Dichotomie de Klurman (2016) pour `α = 1` -/

private theorem alpha_one_basic_eqs {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧
    P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧
    σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    rw [h]
    ring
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

private theorem sigma_one_prime_sq {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem euler_prime_cube_lt_three_mul {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

/-- **Klurman — Cas 1 (`2 ≤ v_q(m)`)** :
`8 * (radical n) ^ 12 < 81 * n ^ 7` et `8 * (radical n) ^ 8 < 81 * n ^ 5`. -/
private theorem klurman_case_e_ge_two {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q)) (he2 : 2 ≤ P.m.factorization q) :
    8 * (radical n) ^ 12 < 81 * n ^ 7 ∧ 8 * (radical n) ^ 8 < 81 * n ^ 5 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le hm_pos.ne' hq_mem
    calc
      q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have h2p_pow4 : 2 * P.p < 3 * (q ^ (e - 1)) ^ 4 := by
    have hle : q ^ (2 * e) ≤ q ^ (4 * (e - 1)) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    have hpow : q ^ (4 * (e - 1)) = (q ^ (e - 1)) ^ 4 := by
      rw [mul_comm, pow_mul]
    calc
      2 * P.p < 3 * q ^ (2 * e) := h2p_lt
      _ ≤ 3 * q ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
      _ = 3 * (q ^ (e - 1)) ^ 4 := by rw [hpow]
  have hrad4_lt : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
    have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
      calc
        P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
        _ < (3 * (q ^ (e - 1)) ^ 4) * (radical n) ^ 4 :=
            Nat.mul_lt_mul_of_pos_right h2p_pow4 (pow_pos hrad_pos 4)
        _ = 3 * (q ^ (e - 1) * radical n) ^ 4 := by ring
        _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq_rad 4)
        _ = P.p * (3 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = P.p * (3 * P.p * n ^ 2) := by rw [← hn1]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul hodd hperf P
  have h12 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
    have hcube : (2 * (radical n) ^ 4) ^ 3 < (3 * P.p * n ^ 2) ^ 3 :=
      Nat.pow_lt_pow_left hrad4_lt (by decide)
    calc
      8 * (radical n) ^ 12 = (2 * (radical n) ^ 4) ^ 3 := by ring
      _ < (3 * P.p * n ^ 2) ^ 3 := hcube
      _ = 27 * P.p ^ 3 * n ^ 6 := by ring
      _ < 27 * (3 * n) * n ^ 6 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 6)
      _ = 81 * n ^ 7 := by ring
  have h8 : 8 * (radical n) ^ 8 < 81 * n ^ 5 := by
    have hsq : (8 * (radical n) ^ 12) ^ 2 < (81 * n ^ 7) ^ 2 :=
      Nat.pow_lt_pow_left h12 (by decide)
    have hn14_le : n ^ 14 ≤ n ^ 15 := Nat.pow_le_pow_right hperf.2 (by decide)
    have hcube_lt : (8 * (radical n) ^ 8) ^ 3 < (81 * n ^ 5) ^ 3 := by
      calc
        (8 * (radical n) ^ 8) ^ 3 = 8 * (8 * (radical n) ^ 12) ^ 2 := by ring
        _ < 8 * (81 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = (8 * 81 ^ 2) * n ^ 14 := by ring
        _ ≤ (81 * 81 ^ 2) * n ^ 15 := Nat.mul_le_mul (by decide) hn14_le
        _ = (81 * n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hcube_lt
  exact ⟨h12, h8⟩

/-- **Klurman — Cas 2 (`v_q(m) = 1` et `q ∣ s * v ^ 2`)** :
`P.p < q`, `P.p < P.m` et `P.p ^ 4 < n`. -/
private theorem klurman_case_q_dvd_h {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) :
    P.p < q ∧ P.p < P.m ∧ P.p ^ 4 < n := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs P hα1).2.1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors' hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
    rw [he1, mul_one]
    exact sigma_one_prime_sq hq_prime
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [← hσq_eq]
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq
      omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd
    exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd' hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rw [sigma_one_prime_sq hq_prime, ← hk_eq] at h
    exact h
  have hqk_ge1 : 1 ≤ (q - 1) * k := by
    have : 2 ≤ q - 1 := by omega
    exact le_trans (by omega) (Nat.mul_le_mul this hk_pos)
  have hadd : q ^ 3 + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ 3 + ((q - 1) * k - 1) = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q ∣ (q - 1) * k - 1 := by
    have hq_rhs : q ∣ 2 * (q - 1) * k * (P.s * P.v ^ 2) := dvd_mul_of_dvd_right hqh _
    have hq_pow : q ∣ q ^ 3 := dvd_pow_self q (by decide)
    exact (Nat.dvd_add_right hq_pow).mp (hadd.symm ▸ hq_rhs)
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      have hsub1 : (q - 1) * k - 1 + 1 = (q - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q - 1 + 1 = q := by omega
      calc
        ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
        _ = (q - 1) * k + k := by rw [hsub1]
        _ = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by
    obtain ⟨t, ht⟩ := hk_odd
    exact ⟨t + 1, by omega⟩
  have h2q_dvd_k1 : 2 * q ∣ k + 1 :=
    hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1
  have h2q_le_k1 : 2 * q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h2q_dvd_k1
  have hk_ge : 2 * q - 1 ≤ k := by omega
  have hp_lt_q : P.p < q := by
    have hquad_lt : q ^ 2 + q + 1 < (2 * q - 1) * q := by
      have h1 : (2 * q - 1) * q + q = 2 * q ^ 2 := by
        have : 2 * q - 1 + 1 = 2 * q := by omega
        calc
          (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = (2 * q) * q := by rw [this]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    have hmul : (2 * q - 1) * P.p < (2 * q - 1) * q := by
      calc
        (2 * q - 1) * P.p ≤ k * P.p := Nat.mul_le_mul_right P.p hk_ge
        _ = q ^ 2 + q + 1 := hk_eq
        _ < (2 * q - 1) * q := hquad_lt
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_le_m : q ≤ P.m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq_mem)
  have hp_lt_m : P.p < P.m := lt_of_lt_of_le hp_lt_q hq_le_m
  have hq_in_n : q ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem hq_mem
  have hq_nep : q ≠ P.p := by
    intro heq
    exact (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq_mem)
  have hq4_lt : q ^ 4 < n :=
    non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hq_in_n hq_nep
  have hp4_lt : P.p ^ 4 < n := lt_trans (Nat.pow_lt_pow_left hp_lt_q (by decide)) hq4_lt
  exact ⟨hp_lt_q, hp_lt_m, hp4_lt⟩

/-- **Klurman — Cas 3 (`v_q(m) = 1`, `r ∈ P.m.primeFactors`, `2 ≤ v_r(m)`, `q ∣ σ(r ^ (2 * v_r(m)))`)** :
`8 * (radical n) ^ 8 < 81 * n ^ 5`. -/
private theorem klurman_case_two_primes_f_ge_two {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (he1 : P.m.factorization q = 1) (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hr_mem : r ∈ P.m.primeFactors) (hf2 : 2 ≤ P.m.factorization r)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    8 * (radical n) ^ 8 < 81 * n ^ 5 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors' hodd P hr_mem
  set f : ℕ := P.m.factorization r
  have h2p_lt_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hq_le_σr : q ≤ σ 1 (r ^ (2 * f)) :=
    Nat.le_of_dvd (sigma_prime_pow_pos' hr_prime (2 * f)) hq_dvd_σr
  have h2q_lt : 2 * q < 3 * r ^ (4 * (f - 1)) := by
    have hlt := two_mul_sigma_prime_pow_lt_three_mul hr_prime hr_odd (2 * f)
    have hle : r ^ (2 * f) ≤ r ^ (4 * (f - 1)) :=
      Nat.pow_le_pow_right hr_prime.pos (by omega)
    calc
      2 * q ≤ 2 * σ 1 (r ^ (2 * f)) := Nat.mul_le_mul_left 2 hq_le_σr
      _ < 3 * r ^ (2 * f) := hlt
      _ ≤ 3 * r ^ (4 * (f - 1)) := Nat.mul_le_mul_left 3 hle
  have h8p_lt : 8 * P.p < 27 * (r ^ (f - 1)) ^ 8 := by
    have hsq : (2 * q) ^ 2 < (3 * r ^ (4 * (f - 1))) ^ 2 :=
      Nat.pow_lt_pow_left h2q_lt (by decide)
    have hpow : (r ^ (4 * (f - 1))) ^ 2 = (r ^ (f - 1)) ^ 8 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    calc
      8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_lt_q2 (by decide)
      _ = 3 * (2 * q) ^ 2 := by ring
      _ < 3 * (3 * r ^ (4 * (f - 1))) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * (r ^ (4 * (f - 1))) ^ 2 := by ring
      _ = 27 * (r ^ (f - 1)) ^ 8 := by rw [hpow]
  have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le hm_pos.ne' hr_mem
    calc
      r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hstep : 8 * (radical n) ^ 8 < 27 * P.p ^ 3 * n ^ 4 := by
    have hmul : P.p * (8 * (radical n) ^ 8) < P.p * (27 * P.p ^ 3 * n ^ 4) := by
      calc
        P.p * (8 * (radical n) ^ 8) = (8 * P.p) * (radical n) ^ 8 := by ring
        _ < (27 * (r ^ (f - 1)) ^ 8) * (radical n) ^ 8 :=
            Nat.mul_lt_mul_of_pos_right h8p_lt (pow_pos hrad_pos 8)
        _ = 27 * (r ^ (f - 1) * radical n) ^ 8 := by ring
        _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr_rad 8)
        _ = P.p * (27 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
        _ = P.p * (27 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul hodd hperf P
  calc
    8 * (radical n) ^ 8 < 27 * P.p ^ 3 * n ^ 4 := hstep
    _ < 27 * (3 * n) * n ^ 4 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 4)
    _ = 81 * n ^ 5 := by ring

/-- **Klurman — Cas 4 (`v_q(m) = 1`, `¬ (q ∣ h)`, `v_r(m) = 1`, `q ^ 2 ∣ σ(r ^ 2)`)** :
`P.p ^ 5 < 9 * P.m ^ 4`. -/
private theorem klurman_case_q_sq_dvd_sigma_r_f_eq_one {n q r : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q)
    (hf1 : P.m.factorization r = 1) (hq2_dvd : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    P.p ^ 5 < 9 * P.m ^ 4 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs P hα1).2.1
  have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs P hα1).2.2.1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors' hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors' hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h2p_lt_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq hq_prime
    rw [hσq] at hp_dvd_σq
    exact Nat.le_of_dvd (by omega) hp_dvd_σq
  have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
    have hσr : σ 1 (r ^ (2 * P.m.factorization r)) = r ^ 2 + r + 1 := by
      rw [hf1, mul_one]; exact sigma_one_prime_sq hr_prime
    rwa [hσr] at hq2_dvd
  have h3q2_lt : 3 * q ^ 2 < 2 * r ^ 2 :=
    (three_mul_sq_le_quad_of_sq_dvd hr_odd hr3 hq2_quad).2
  have hr2_ndvd_h : ¬ (r ^ 2 ∣ P.s * P.v ^ 2) := by
    intro hdvd
    have hle : r ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hdvd
    have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
    omega
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
  have hqr_dvd_m : q * r ∣ P.m :=
    hcop_qr.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem)
      (Nat.dvd_of_mem_primeFactors hr_mem)
  set c₀ : ℕ := P.m / (q * r)
  have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd_m).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_r2c : P.s * P.v ^ 2 ∣ r ^ 2 * c₀ ^ 2 := by
    have hh_dvd_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]
      exact dvd_mul_right _ _
    have hcop_hq : Nat.Coprime (P.s * P.v ^ 2) (q ^ 2) :=
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2
    exact hcop_hq.dvd_of_dvd_mul_left hh_dvd_m2
  have hh_dvd_rc : P.s * P.v ^ 2 ∣ r * c₀ ^ 2 :=
    dvd_prime_mul_of_dvd_prime_sq_mul hr_prime hh_dvd_r2c hr2_ndvd_h
  have hh_le : P.s * P.v ^ 2 ≤ r * c₀ ^ 2 :=
    Nat.le_of_dvd (Nat.mul_pos hr_prime.pos (pow_pos hc₀_pos 2)) hh_dvd_rc
  have hlin : q ^ 2 * r * P.p < 2 * P.m ^ 2 := by
    have hq2r_pos : 0 < q ^ 2 * r := Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos
    calc
      q ^ 2 * r * P.p < q ^ 2 * r * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hq2r_pos
      _ = 2 * q ^ 2 * r * (P.s * P.v ^ 2) := by rw [hp1]; ring
      _ ≤ 2 * q ^ 2 * r * (r * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
      _ = 2 * (q * r * c₀) ^ 2 := by ring
      _ = 2 * P.m ^ 2 := by rw [← hm_fac]
  have hsq : q ^ 4 * r ^ 2 * P.p ^ 2 < 4 * P.m ^ 4 := by
    have h := Nat.pow_lt_pow_left hlin (by decide : 2 ≠ 0)
    calc
      q ^ 4 * r ^ 2 * P.p ^ 2 = (q ^ 2 * r * P.p) ^ 2 := by ring
      _ < (2 * P.m ^ 2) ^ 2 := h
      _ = 4 * P.m ^ 4 := by ring
  have hq6_lt : 3 * q ^ 6 * P.p ^ 2 < 8 * P.m ^ 4 := by
    have hqp_pos : 0 < q ^ 4 * P.p ^ 2 :=
      Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2)
    calc
      3 * q ^ 6 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * (3 * q ^ 2) := by ring
      _ < (q ^ 4 * P.p ^ 2) * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt hqp_pos
      _ = 2 * (q ^ 4 * r ^ 2 * P.p ^ 2) := by ring
      _ < 2 * (4 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 8 * P.m ^ 4 := by ring
  have h8p3 : 8 * P.p ^ 3 < 27 * q ^ 6 := by
    have h := Nat.pow_lt_pow_left h2p_lt_q2 (by decide : 3 ≠ 0)
    calc
      8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
      _ < (3 * q ^ 2) ^ 3 := h
      _ = 27 * q ^ 6 := by ring
  have hfinal : 8 * P.p ^ 5 < 8 * (9 * P.m ^ 4) := by
    calc
      8 * P.p ^ 5 = (8 * P.p ^ 3) * P.p ^ 2 := by ring
      _ < (27 * q ^ 6) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos P.hp_prime.pos 2)
      _ = 9 * (3 * q ^ 6 * P.p ^ 2) := by ring
      _ < 9 * (8 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq6_lt (by decide)
      _ = 8 * (9 * P.m ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

/-- **Klurman — Cas 5 (`v_q(m) = 1`, `¬ (q ∣ h)`, deux facteurs distincts `r₁ < r₂` d'exposant `1`)** :
`P.p ^ 5 < 486 * P.m ^ 4`. -/
private theorem klurman_case_two_primes_f_eq_one {n q r₁ r₂ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    P.p ^ 5 < 486 * P.m ^ 4 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs P hα1).2.1
  have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs P hα1).2.2.1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors' hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors' hodd P hr₁_mem
  have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁_prime.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors' hodd P hr₂_mem
  have h2p_lt_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr₁r₂_dvd_m : q * r₁ * r₂ ∣ P.m := by
    have hqr₁ : q * r₁ ∣ P.m :=
      hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem)
        (Nat.dvd_of_mem_primeFactors hr₁_mem)
    exact (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd hqr₁
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  -- Traitement préalable des petits cas q ∈ {3, 5, 7}
  by_cases hq11 : q < 11
  · have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 := by
      have := Nat.odd_iff.mp hq_odd
      have h9 : q ≠ 9 := fun h ↦ absurd (h ▸ hq_prime) (by norm_num)
      omega
    rcases hq_cases with rfl | rfl | rfl
    · have hp13 : P.p = 13 :=
        (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have hr₁_5 : 5 ≤ r₁ := prime_ge_5_of_gt_3' hr₁_prime (by omega)
      have hr₂_7 : 7 ≤ r₂ := prime_ge_7_of_gt_5' hr₂_prime (by omega)
      have hm_ge105 : 105 ≤ P.m := by
        have h1 : 3 * 5 * 7 ≤ 3 * r₁ * r₂ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hr₁_5) hr₂_7
        exact le_trans h1 (Nat.le_of_dvd hm_pos hqr₁r₂_dvd_m)
      have hm4 : 105 ^ 4 ≤ P.m ^ 4 := Nat.pow_le_pow_left hm_ge105 4
      rw [hp13]
      have hsmall : 13 ^ 5 < 486 * 105 ^ 4 := by norm_num
      exact lt_of_lt_of_le hsmall (Nat.mul_le_mul_left 486 hm4)
    · have hp31 : P.p = 31 :=
        (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have := P.hp4
      omega
    · have h57 : P.p ∣ 3 * 19 := hp_dvd_quad
      rcases P.hp_prime.dvd_mul.mp h57 with h3 | h19
      · have hp3 : P.p = 3 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3
        have := P.hp4; omega
      · have hp19 : P.p = 19 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19
        have := P.hp4; omega
  have hq_ge11 : 11 ≤ q := by omega
  obtain ⟨hq_le_sum, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds hq_prime hr₁_odd hr₂_odd hlt hd1 hd2
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr₁r₂_dvd_m).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_r12c : P.s * P.v ^ 2 ∣ r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 := by
    have hh_dvd_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]
      exact dvd_mul_right _ _
    have hcop_hq : Nat.Coprime (P.s * P.v ^ 2) (q ^ 2) :=
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2
    exact hcop_hq.dvd_of_dvd_mul_left hh_dvd_m2
  have h8p3 : 8 * P.p ^ 3 < 27 * q ^ 6 := by
    have h := Nat.pow_lt_pow_left h2p_lt_q2 (by decide : 3 ≠ 0)
    calc
      8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
      _ < (3 * q ^ 2) ^ 3 := h
      _ = 27 * q ^ 6 := by ring
  -- Exclure le cas r₁ ^ 2 ∣ h ∧ r₂ ^ 2 ∣ h
  have hnot_both : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2 ∧ r₂ ^ 2 ∣ P.s * P.v ^ 2) := by
    rintro ⟨hr₁_h, hr₂_h⟩
    have hr12_h : r₁ ^ 2 * r₂ ^ 2 ∣ P.s * P.v ^ 2 :=
      ((hcop_r₁r₂.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
    have hle_h : r₁ ^ 2 * r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr12_h
    have h2q_lt_3r1 : 2 * q < 3 * r₁ ^ 2 := by
      have h1 : q ≤ σ 1 (r₁ ^ 2) := by
        rw [sigma_one_prime_sq hr₁_prime]
        exact Nat.le_of_dvd (by omega) hd1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1)
        (two_mul_sigma_prime_pow_lt_three_mul hr₁_prime hr₁_odd 2)
    have hq2_lt_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
      have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
      calc
        q ^ 2 < (2 * r₂) ^ 2 := h
        _ = 4 * r₂ ^ 2 := by ring
    have h2q3_lt : 2 * q ^ 3 < 6 * (q ^ 2 + q + 2) := by
      calc
        2 * q ^ 3 = (2 * q) * q ^ 2 := by ring
        _ < (3 * r₁ ^ 2) * (4 * r₂ ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq2_lt_4r2
        _ = 6 * (2 * (r₁ ^ 2 * r₂ ^ 2)) := by ring
        _ ≤ 6 * (2 * (P.s * P.v ^ 2)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 2 hle_h)
        _ = 6 * (P.p + 1) := by rw [hp1]
        _ ≤ 6 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 6 (by omega)
    have hq3_ge : 11 * q ^ 2 ≤ q ^ 3 := by
      calc
        11 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hq_ge11
        _ = q ^ 3 := by ring
    have hq2_ge : 11 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge11
    omega
  by_cases hr₂_h : r₂ ^ 2 ∣ P.s * P.v ^ 2
  · -- Branche B : r₂ ^ 2 ∣ h, donc ¬ (r₁ ^ 2 ∣ h)
    have hr₁_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2) := fun h1 ↦ hnot_both ⟨h1, hr₂_h⟩
    have hr₂_le_h : r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr₂_h
    have h4r₂_lt : 4 * r₂ < 3 * q := by
      have h16 : (4 * r₂) ^ 2 < (3 * q) ^ 2 := by
        have hq2_ge : 11 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge11
        have h2r2 : 2 * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by omega
        calc
          (4 * r₂) ^ 2 = 8 * (2 * r₂ ^ 2) := by ring
          _ ≤ 8 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 8 h2r2
          _ < 9 * q ^ 2 := by omega
          _ = (3 * q) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h16
    have hq_lt_6r₁ : q < 6 * r₁ := by omega
    have hh_dvd_r1 : P.s * P.v ^ 2 ∣ r₁ * (r₂ ^ 2 * c₀ ^ 2) := by
      have hd : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := by
        simpa only [mul_assoc] using hh_dvd_r12c
      exact dvd_prime_mul_of_dvd_prime_sq_mul hr₁_prime hd hr₁_nh
    have hh_le : P.s * P.v ^ 2 ≤ r₁ * r₂ ^ 2 * c₀ ^ 2 := by
      have hle := Nat.le_of_dvd
        (Nat.mul_pos hr₁_prime.pos (Nat.mul_pos (pow_pos hr₂_prime.pos 2) (pow_pos hc₀_pos 2)))
        hh_dvd_r1
      rwa [← mul_assoc] at hle
    have hlin : q ^ 2 * r₁ * P.p < 2 * P.m ^ 2 := by
      have hpos : 0 < q ^ 2 * r₁ := Nat.mul_pos (pow_pos hq_prime.pos 2) hr₁_prime.pos
      calc
        q ^ 2 * r₁ * P.p < q ^ 2 * r₁ * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
        _ = 2 * q ^ 2 * r₁ * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * q ^ 2 * r₁ * (r₁ * r₂ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 2 * P.m ^ 2 := by rw [← hm_fac]
    have hq3p : q ^ 3 * P.p < 12 * P.m ^ 2 := by
      have hpos : 0 < q ^ 2 * P.p := Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos
      calc
        q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
        _ < (q ^ 2 * P.p) * (6 * r₁) := Nat.mul_lt_mul_of_pos_left hq_lt_6r₁ hpos
        _ = 6 * (q ^ 2 * r₁ * P.p) := by ring
        _ < 6 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 12 * P.m ^ 2 := by ring
    have hsq : q ^ 6 * P.p ^ 2 < 144 * P.m ^ 4 := by
      have h := Nat.pow_lt_pow_left hq3p (by decide : 2 ≠ 0)
      calc
        q ^ 6 * P.p ^ 2 = (q ^ 3 * P.p) ^ 2 := by ring
        _ < (12 * P.m ^ 2) ^ 2 := h
        _ = 144 * P.m ^ 4 := by ring
    have hfinal : 8 * P.p ^ 5 < 8 * (486 * P.m ^ 4) := by
      calc
        8 * P.p ^ 5 = (8 * P.p ^ 3) * P.p ^ 2 := by ring
        _ < (27 * q ^ 6) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos P.hp_prime.pos 2)
        _ = 27 * (q ^ 6 * P.p ^ 2) := by ring
        _ < 27 * (144 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 8 * (486 * P.m ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfinal
  · -- Branche A : ¬ (r₂ ^ 2 ∣ h)
    have hh_dvd_r2 : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * c₀ ^ 2) := by
      have hd : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
        have : r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by ring
        rwa [this] at hh_dvd_r12c
      exact dvd_prime_mul_of_dvd_prime_sq_mul hr₂_prime hd hr₂_h
    have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * r₂ * c₀ ^ 2 := by
      have hle := Nat.le_of_dvd
        (Nat.mul_pos hr₂_prime.pos (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2)))
        hh_dvd_r2
      calc
        P.s * P.v ^ 2 ≤ r₂ * (r₁ ^ 2 * c₀ ^ 2) := hle
        _ = r₁ ^ 2 * r₂ * c₀ ^ 2 := by ring
    have hlin : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
      have hpos : 0 < q ^ 2 * r₂ := Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos
      calc
        q ^ 2 * r₂ * P.p < q ^ 2 * r₂ * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
        _ = 2 * q ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * q ^ 2 * r₂ * (r₁ ^ 2 * r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 2 * P.m ^ 2 := by rw [← hm_fac]
    have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
      have hpos : 0 < q ^ 2 * P.p := Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos
      calc
        q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
        _ < (q ^ 2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ hpos
        _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
        _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 4 * P.m ^ 2 := by ring
    have hsq : q ^ 6 * P.p ^ 2 < 16 * P.m ^ 4 := by
      have h := Nat.pow_lt_pow_left hq3p (by decide : 2 ≠ 0)
      calc
        q ^ 6 * P.p ^ 2 = (q ^ 3 * P.p) ^ 2 := by ring
        _ < (4 * P.m ^ 2) ^ 2 := h
        _ = 16 * P.m ^ 4 := by ring
    have hfinal : 8 * P.p ^ 5 < 8 * (486 * P.m ^ 4) := by
      calc
        8 * P.p ^ 5 = (8 * P.p ^ 3) * P.p ^ 2 := by ring
        _ < (27 * q ^ 6) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos P.hp_prime.pos 2)
        _ = 27 * (q ^ 6 * P.p ^ 2) := by ring
        _ < 27 * (16 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ ≤ 8 * (486 * P.m ^ 4) := by
            have : 27 * 16 ≤ 8 * 486 := by decide
            calc
              27 * (16 * P.m ^ 4) = (27 * 16) * P.m ^ 4 := by ring
              _ ≤ (8 * 486) * P.m ^ 4 := Nat.mul_le_mul_right _ this
              _ = 8 * (486 * P.m ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfinal

/-- **[Bloc 2 — Théorème maître (Dichotomie de Klurman 2016 pour `α = 1`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, l'unique premier générateur
`q ∈ P.m.primeFactors` (`P.p ∣ σ 1 (q ^ (2 * v_q(m)))`) réalise l'une des trois issues :
- **(H)** `v_q(m) ≥ 2` ou (`v_q(m) = 1`, `q ∤ s * v ^ 2` et un `r ≠ q` d'exposant `v_r(m) ≥ 2`
  vérifie `q ∣ σ 1 (r ^ (2 * v_r(m)))`), avec `8 * (radical n) ^ 8 < 81 * n ^ 5` ;
- **(B)** `P.p < P.m ∧ P.p ^ 4 < n` ;
- **(C)** `P.p ^ 5 < 486 * P.m ^ 4`. -/
theorem alpha_one_klurman_dichotomy (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    ∃ q ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
      (∀ q' ∈ P.m.primeFactors, P.p ∣ σ 1 (q' ^ (2 * P.m.factorization q')) → q' = q) ∧
      (((2 ≤ P.m.factorization q ∨
          (P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v ^ 2) ∧
            ∃ r ∈ P.m.primeFactors, r ≠ q ∧ 2 ≤ P.m.factorization r ∧
              q ∣ σ 1 (r ^ (2 * P.m.factorization r)))) ∧
          8 * (radical n) ^ 8 < 81 * n ^ 5) ∨
        (P.p < P.m ∧ P.p ^ 4 < n) ∨
        P.p ^ 5 < 486 * P.m ^ 4) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs P hα1
  obtain ⟨q, hq_mem, hp_dvd_σq, huniq, _, h2p_lt, _, _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  refine ⟨q, hq_mem, hp_dvd_σq, huniq, ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  by_cases he2 : 2 ≤ P.m.factorization q
  · left
    exact ⟨Or.inl he2, (klurman_case_e_ge_two hodd hperf P hα1 hq_mem h2p_lt he2).2⟩
  · have he1 : P.m.factorization q = 1 := by omega
    by_cases hqh : q ∣ P.s * P.v ^ 2
    · right; left
      obtain ⟨_, hpm, hp4⟩ :=
        klurman_case_q_dvd_h hodd hperf P hα1 hq_mem he1 hp_dvd_σq hqh
      exact ⟨hpm, hp4⟩
    · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
      have hcop_q2_h : Nat.Coprime (q ^ 2) (P.s * P.v ^ 2) :=
        (hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2
      have hq2_dvd_d : q ^ 2 ∣ P.index :=
        hcop_q2_h.dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        rw [hσm_eq]
        exact dvd_mul_of_dvd_right hq2_dvd_d P.p
      have hσm_prod :
          σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
          Nat.primeFactors_pow P.m (by decide)]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Nat.factorization_pow]
        simp only [smul_apply, smul_eq_mul]
      have hσm_split :
          σ 1 (P.m ^ 2) =
            σ 1 (q ^ (2 * P.m.factorization q)) *
              ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
        rw [hσm_prod, ← Finset.mul_prod_erase P.m.primeFactors
          (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
      have hcop_q2_σq : Nat.Coprime (q ^ 2) (σ 1 (q ^ (2 * P.m.factorization q))) :=
        (coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2
      have hq2_dvd_rest :
          q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) :=
        hcop_q2_σq.dvd_of_dvd_mul_left (hσm_split ▸ hq2_dvd_σm)
      rcases prime_sq_dvd_finset_prod (P.m.primeFactors.erase q)
          (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_dvd_rest with
        ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
      · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
        have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hf_ge1 : 1 ≤ P.m.factorization r :=
          (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
        by_cases hf2 : 2 ≤ P.m.factorization r
        · have hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
            dvd_trans (dvd_pow_self q (by decide)) hq2_r
          left
          exact ⟨Or.inr ⟨he1, hqh, r, hr_mem, hr_neq, hf2, hq_dvd_r⟩,
            klurman_case_two_primes_f_ge_two hodd hperf P hα1 he1 h2p_lt hr_mem hf2 hq_dvd_r⟩
        · have hf1 : P.m.factorization r = 1 := by omega
          right; right
          have h9 := klurman_case_q_sq_dvd_sigma_r_f_eq_one hodd P hα1 hq_mem he1 hp_dvd_σq
            h2p_lt hqh hr_mem hr_neq hf1 hq2_r
          have hle : 9 * P.m ^ 4 ≤ 486 * P.m ^ 4 := Nat.mul_le_mul_right _ (by decide)
          exact lt_of_lt_of_le h9 hle
      · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
        have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
        have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
        have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
        have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
        have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
        have hf₁_ge1 : 1 ≤ P.m.factorization r₁ :=
          (hr₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr₁_mem)
        have hf₂_ge1 : 1 ≤ P.m.factorization r₂ :=
          (hr₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr₂_mem)
        by_cases hf₁2 : 2 ≤ P.m.factorization r₁
        · left
          exact ⟨Or.inr ⟨he1, hqh, r₁, hr₁_mem, hr₁_neq, hf₁2, hq_r₁⟩,
            klurman_case_two_primes_f_ge_two hodd hperf P hα1 he1 h2p_lt hr₁_mem hf₁2 hq_r₁⟩
        · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
          · left
            exact ⟨Or.inr ⟨he1, hqh, r₂, hr₂_mem, hr₂_neq, hf₂2, hq_r₂⟩,
              klurman_case_two_primes_f_ge_two hodd hperf P hα1 he1 h2p_lt hr₂_mem hf₂2
                hq_r₂⟩
          · have hf₁1 : P.m.factorization r₁ = 1 := by omega
            have hf₂1 : P.m.factorization r₂ = 1 := by omega
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rw [hf₁1, mul_one, sigma_one_prime_sq hr₁_prime] at hq_r₁
              exact hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rw [hf₂1, mul_one, sigma_one_prime_sq hr₂_prime] at hq_r₂
              exact hq_r₂
            right; right
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact klurman_case_two_primes_f_eq_one hodd P hα1 hq_mem he1 hp_dvd_σq h2p_lt hqh
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hd1 hd2
            · exact klurman_case_two_primes_f_eq_one hodd P hα1 hq_mem he1 hp_dvd_σq h2p_lt hqh
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hd2 hd1

/-! ### Bloc 3 — Théorèmes principaux (Klurman 2016, Luca–Pomerance 2010, anti-*spoof*, Dris) -/

/-- **[Bloc 3 — Théorème 1 (Klurman 2016 pour les nombres parfaits impairs)]** :
Tout nombre parfait impair vérifie `(radical n) ^ 14 < n ^ 9` (soit `rad(n) < n ^ (9 / 14)`). -/
theorem klurman_odd_perfect_radical_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 14 < n ^ 9 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_ge : 538319925 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_538319925 n (by omega) hodd hperf
  have hn_gt1 : 1 < n := by omega
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs P hα1).1
    have h9rad : 9 * (radical n) ^ 2 ≤ P.p * n := by
      have hst := (radical_bounds_of_steuerwald n hodd hperf P).2.2
      rwa [hα1, Nat.sub_self, pow_zero, mul_one] at hst
    obtain ⟨_, _, _, _, hcases⟩ := alpha_one_klurman_dichotomy n hodd hperf P hα1
    rcases hcases with ⟨_, h8⟩ | ⟨_, hp4⟩ | hp5
    · -- Issue (H) : 8 * rad(n) ^ 8 < 81 * n ^ 5
      have hpow7 : (8 * (radical n) ^ 8) ^ 7 < (81 * n ^ 5) ^ 7 :=
        Nat.pow_lt_pow_left h8 (by decide)
      have h81_88 : 81 ^ 7 < 88 ^ 7 :=
        Nat.pow_lt_pow_left (by decide : 81 < 88) (by decide)
      have h88_eq : 88 ^ 7 = 8 ^ 7 * 11 ^ 7 := by
        rw [show (88 : ℕ) = 8 * 11 by decide, mul_pow]
      have h11_le_n : 11 ^ 7 ≤ n := le_trans (by decide : 11 ^ 7 ≤ 538319925) hn_ge
      have hmul_lt : 8 ^ 7 * ((radical n) ^ 14) ^ 4 < 8 ^ 7 * (n ^ 9) ^ 4 := by
        calc
          8 ^ 7 * ((radical n) ^ 14) ^ 4 = (8 * (radical n) ^ 8) ^ 7 := by ring
          _ < (81 * n ^ 5) ^ 7 := hpow7
          _ = 81 ^ 7 * n ^ 35 := by ring
          _ < 88 ^ 7 * n ^ 35 := Nat.mul_lt_mul_of_pos_right h81_88 (pow_pos hperf.2 35)
          _ = 8 ^ 7 * (11 ^ 7 * n ^ 35) := by rw [h88_eq]; ring
          _ ≤ 8 ^ 7 * (n * n ^ 35) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h11_le_n)
          _ = 8 ^ 7 * (n ^ 9) ^ 4 := by ring
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul_lt)
    · -- Issue (B) : P.p ^ 4 < n
      have hrad8 : (radical n) ^ 8 < n ^ 5 := by
        have h1 : (radical n) ^ 2 ≤ P.p * n := by omega
        calc
          (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
          _ ≤ (P.p * n) ^ 4 := Nat.pow_le_pow_left h1 4
          _ = P.p ^ 4 * n ^ 4 := by ring
          _ < n * n ^ 4 := Nat.mul_lt_mul_of_pos_right hp4 (pow_pos hperf.2 4)
          _ = n ^ 5 := by ring
      have hpow4 : ((radical n) ^ 14) ^ 4 < (n ^ 9) ^ 4 := by
        have h7 : ((radical n) ^ 8) ^ 7 < (n ^ 5) ^ 7 := Nat.pow_lt_pow_left hrad8 (by decide)
        have hn35_lt : n ^ 35 < n ^ 36 := by
          calc
            n ^ 35 = n ^ 35 * 1 := (mul_one _).symm
            _ < n ^ 35 * n := Nat.mul_lt_mul_of_pos_left hn_gt1 (pow_pos hperf.2 35)
            _ = n ^ 36 := by ring
        calc
          ((radical n) ^ 14) ^ 4 = ((radical n) ^ 8) ^ 7 := by ring
          _ < (n ^ 5) ^ 7 := h7
          _ = n ^ 35 := by ring
          _ < n ^ 36 := hn35_lt
          _ = (n ^ 9) ^ 4 := by ring
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow4
    · -- Issue (C) : P.p ^ 5 < 486 * P.m ^ 4
      have hp7 : P.p ^ 7 < 486 * n ^ 2 := by
        calc
          P.p ^ 7 = P.p ^ 2 * P.p ^ 5 := by ring
          _ < P.p ^ 2 * (486 * P.m ^ 4) :=
              Nat.mul_lt_mul_of_pos_left hp5 (pow_pos P.hp_prime.pos 2)
          _ = 486 * (P.p * P.m ^ 2) ^ 2 := by ring
          _ = 486 * n ^ 2 := by rw [← hn1]
      have h486_le : 486 ≤ 9 ^ 7 := by
        calc
          486 ≤ 9 ^ 3 := by decide
          _ ≤ 9 ^ 7 := Nat.pow_le_pow_right (by decide) (by decide)
      have hmul : 486 * (radical n) ^ 14 < 486 * n ^ 9 := by
        calc
          486 * (radical n) ^ 14 ≤ 9 ^ 7 * (radical n) ^ 14 :=
              Nat.mul_le_mul_right _ h486_le
          _ = (9 * (radical n) ^ 2) ^ 7 := by ring
          _ ≤ (P.p * n) ^ 7 := Nat.pow_le_pow_left h9rad 7
          _ = P.p ^ 7 * n ^ 7 := by ring
          _ < (486 * n ^ 2) * n ^ 7 :=
              Nat.mul_lt_mul_of_pos_right hp7 (pow_pos hperf.2 7)
          _ = 486 * n ^ 9 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  · -- Cas 5 ≤ P.α
    have hrad2 : (radical n) ^ 2 ≤ n := by
      have h := radical_sq_bound_of_alpha_ge_five n hodd hperf P hα5
      omega
    have hn7_lt : n ^ 7 < n ^ 9 := by
      have h1 : 1 < n ^ 2 := by
        calc
          1 < n := hn_gt1
          _ = n * 1 := (mul_one n).symm
          _ < n * n := Nat.mul_lt_mul_of_pos_left hn_gt1 hperf.2
          _ = n ^ 2 := by ring
      calc
        n ^ 7 = n ^ 7 * 1 := (mul_one _).symm
        _ < n ^ 7 * n ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hperf.2 7)
        _ = n ^ 9 := by ring
    calc
      (radical n) ^ 14 = ((radical n) ^ 2) ^ 7 := by ring
      _ ≤ n ^ 7 := Nat.pow_le_pow_left hrad2 7
      _ < n ^ 9 := hn7_lt

/-- **[Bloc 3 — Théorème 2 (Borne sur le radical des nombres parfaits pairs)]** :
Tout nombre parfait pair `n` vérifie `(radical n) ^ 2 < 8 * n`. -/
theorem even_perfect_radical_sq_lt_eight_mul (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    (radical n) ^ 2 < 8 * n := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  set k : ℕ := n.factorization 2
  have hk_ge1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2_dvd_n
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m : ℕ := n / 2 ^ k
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hp
  have h2_ndvd_m : ¬ (2 ∣ m) := by
    intro hdiv
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']
    ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom
    omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
  have hcop_M : Nat.Coprime M (2 ^ (k + 1)) := hM_odd.coprime_two_right.pow_right (k + 1)
  have hM_dvd_m : M ∣ m := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc
        M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by
      have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3
      omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  have hm_lt : m < 2 ^ (k + 1) := by omega
  have hrad_le : radical n ≤ 2 * m := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    rw [hn_eq]
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  calc
    (radical n) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hrad_le 2
    _ = 4 * m * m := by ring
    _ < 4 * 2 ^ (k + 1) * m :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hm_lt (by decide)) hm_pos
    _ = 8 * (2 ^ k * m) := by rw [pow_succ']; ring
    _ = 8 * n := by rw [← hn_eq]

/-- **[Bloc 3 — Théorème 3 (Klurman 2016 pour tout nombre parfait, pair ou impair)]** :
Tout nombre parfait `n` vérifie `(radical n) ^ 14 < 2 ^ 14 * n ^ 9`
(soit `rad(n) < 2 * n ^ (9 / 14)`). -/
theorem klurman_perfect_radical_bound (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 14 < 2 ^ 14 * n ^ 9 := by
  rcases Nat.even_or_odd n with hev | hod
  · by_cases h12 : 12 ≤ n
    · have hrad2 : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
      have hpow7 : ((radical n) ^ 2) ^ 7 < (8 * n) ^ 7 := Nat.pow_lt_pow_left hrad2 (by decide)
      have h128 : 2 ^ 7 ≤ n ^ 2 := by
        calc
          2 ^ 7 ≤ 12 ^ 2 := by decide
          _ ≤ n ^ 2 := Nat.pow_le_pow_left h12 2
      calc
        (radical n) ^ 14 = ((radical n) ^ 2) ^ 7 := by ring
        _ < (8 * n) ^ 7 := hpow7
        _ = 2 ^ 14 * (2 ^ 7 * n ^ 7) := by ring
        _ ≤ 2 ^ 14 * (n ^ 2 * n ^ 7) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h128)
        _ = 2 ^ 14 * n ^ 9 := by ring
    · have hσ : ∑ i ∈ n.divisors, i = 2 * n :=
        (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      have hn_lt12 : n < 12 := by omega
      interval_cases n
      · exact absurd hperf.2 (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · have hrad6 : radical 6 ≤ 6 := Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1
        have h65 : 6 ^ 5 < 2 ^ 14 := by decide
        calc
          (radical 6) ^ 14 ≤ 6 ^ 14 := Nat.pow_le_pow_left hrad6 14
          _ = 6 ^ 5 * 6 ^ 9 := by ring
          _ < 2 ^ 14 * 6 ^ 9 := Nat.mul_lt_mul_of_pos_right h65 (pow_pos (by decide) 9)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
      · exact absurd hσ (by decide)
  · have hodd := klurman_odd_perfect_radical_bound n hod hperf
    have h1 : 1 ≤ 2 ^ 14 := by decide
    calc
      (radical n) ^ 14 < n ^ 9 := hodd
      _ = 1 * n ^ 9 := (one_mul _).symm
      _ ≤ 2 ^ 14 * n ^ 9 := Nat.mul_le_mul_right _ h1

/-- **[Bloc 3 — Théorème 4 (Luca–Pomerance 2010 pour les nombres parfaits impairs)]** :
Tout nombre parfait impair vérifie `(radical n) ^ 26 < n ^ 17` (soit `rad(n) < n ^ (17 / 26)`). -/
theorem luca_pomerance_odd_perfect_upper_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 26 < n ^ 17 := by
  have h14 := klurman_odd_perfect_radical_bound n hodd hperf
  have hpow13 : ((radical n) ^ 14) ^ 13 < (n ^ 9) ^ 13 := Nat.pow_lt_pow_left h14 (by decide)
  have hn_le : n ^ 117 ≤ n ^ 119 := Nat.pow_le_pow_right hperf.2 (by decide)
  have hpow7 : ((radical n) ^ 26) ^ 7 < (n ^ 17) ^ 7 := by
    calc
      ((radical n) ^ 26) ^ 7 = ((radical n) ^ 14) ^ 13 := by ring
      _ < (n ^ 9) ^ 13 := hpow13
      _ = n ^ 117 := by ring
      _ ≤ n ^ 119 := hn_le
      _ = (n ^ 17) ^ 7 := by ring
  exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) hpow7

/-- **[Bloc 3 — Théorème 5 (Luca–Pomerance 2010 pour tout nombre parfait)]** :
Tout nombre parfait `n` vérifie `(radical n) ^ 26 < 2 ^ 26 * n ^ 17`
(soit `rad(n) < 2 * n ^ (17 / 26)`). -/
theorem luca_pomerance_perfect_upper_bound (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 26 < 2 ^ 26 * n ^ 17 := by
  have h14 := klurman_perfect_radical_bound n hperf
  have hpow13 : ((radical n) ^ 14) ^ 13 < (2 ^ 14 * n ^ 9) ^ 13 :=
    Nat.pow_lt_pow_left h14 (by decide)
  have hn_le : n ^ 117 ≤ n ^ 119 := Nat.pow_le_pow_right hperf.2 (by decide)
  have hpow7 : ((radical n) ^ 26) ^ 7 < (2 ^ 26 * n ^ 17) ^ 7 := by
    calc
      ((radical n) ^ 26) ^ 7 = ((radical n) ^ 14) ^ 13 := by ring
      _ < (2 ^ 14 * n ^ 9) ^ 13 := hpow13
      _ = (2 ^ 26) ^ 7 * n ^ 117 := by ring
      _ ≤ (2 ^ 26) ^ 7 * n ^ 119 := Nat.mul_le_mul_left _ hn_le
      _ = (2 ^ 26 * n ^ 17) ^ 7 := by ring
  exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) hpow7

/-- **[Bloc 3 — Théorème 6 (Critère anti-*spoof* sur `descartesSpoof`)]** :
Le produit des bases formelles du *spoof* de Descartes (`66129063 = 3003 * 22021`, pour
`N = 198585576189 = 3003 * 66129063`) **viole** strictement les deux bornes de Klurman (2016)
et de Luca–Pomerance (2010). -/
theorem descartesSpoof_formal_violates_klurman_and_luca_pomerance :
    2 ^ 14 * (spoofValue descartesSpoof).natAbs ^ 9 <
      (spoofFormalBaseProduct descartesSpoof) ^ 14 ∧
    2 ^ 26 * (spoofValue descartesSpoof).natAbs ^ 17 <
      (spoofFormalBaseProduct descartesSpoof) ^ 26 := by
  set a : ℕ := 3003
  set b : ℕ := 22021
  set F : ℕ := a * b
  have hval : (spoofValue descartesSpoof).natAbs = a * F := by
    unfold descartesSpoof spoofValue
    dsimp only [a, b, F]
    norm_num
  have hform : spoofFormalBaseProduct descartesSpoof = F := by
    unfold descartesSpoof spoofFormalBaseProduct
    dsimp only [a, b, F]
    norm_num
  have ha_pos : 0 < a := by dsimp only [a]; decide
  have hF_pos : 0 < F := by dsimp only [a, b, F]; decide
  have h7a_lt_b : 7 * a < b := by dsimp only [a, b]; decide
  rw [hval, hform]
  constructor
  · have hcore1 : 2 ^ 14 * a ^ 4 < b ^ 5 := by
      have h2_7 : 2 ^ 14 < 7 ^ 5 := by decide
      have ha4_5 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right ha_pos (by decide)
      have hpow5 : (7 * a) ^ 5 < b ^ 5 := Nat.pow_lt_pow_left h7a_lt_b (by decide)
      calc
        2 ^ 14 * a ^ 4 < 7 ^ 5 * a ^ 4 := Nat.mul_lt_mul_of_pos_right h2_7 (pow_pos ha_pos 4)
        _ ≤ 7 ^ 5 * a ^ 5 := Nat.mul_le_mul_left _ ha4_5
        _ = (7 * a) ^ 5 := by ring
        _ < b ^ 5 := hpow5
    have hF_eq : F = a * b := rfl
    calc
      2 ^ 14 * (a * F) ^ 9 = (2 ^ 14 * a ^ 4) * (a ^ 5 * F ^ 9) := by ring
      _ < b ^ 5 * (a ^ 5 * F ^ 9) :=
          Nat.mul_lt_mul_of_pos_right hcore1 (Nat.mul_pos (pow_pos ha_pos 5) (pow_pos hF_pos 9))
      _ = (a * b) ^ 5 * F ^ 9 := by ring
      _ = F ^ 5 * F ^ 9 := by rw [← hF_eq]
      _ = F ^ 14 := by ring
  · have hcore2 : 2 ^ 26 * a ^ 8 < b ^ 9 := by
      have h256 : 256 < a := by dsimp only [a]; decide
      have h4_7 : 4 ^ 9 < 7 ^ 9 := Nat.pow_lt_pow_left (by decide : 4 < 7) (by decide)
      have hpow9 : (7 * a) ^ 9 < b ^ 9 := Nat.pow_lt_pow_left h7a_lt_b (by decide)
      have h226 : (2 : ℕ) ^ 26 = 256 * 4 ^ 9 := by
        calc
          (2 : ℕ) ^ 26 = 2 ^ 8 * (2 ^ 2) ^ 9 := by rw [← pow_mul, ← pow_add]
          _ = 256 * 4 ^ 9 := by decide
      calc
        2 ^ 26 * a ^ 8 = (256 * 4 ^ 9) * a ^ 8 := by rw [h226]
        _ < (a * 7 ^ 9) * a ^ 8 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h256 h4_7) (pow_pos ha_pos 8)
        _ = (7 * a) ^ 9 := by ring
        _ < b ^ 9 := hpow9
    have hF_eq : F = a * b := rfl
    calc
      2 ^ 26 * (a * F) ^ 17 = (2 ^ 26 * a ^ 8) * (a ^ 9 * F ^ 17) := by ring
      _ < b ^ 9 * (a ^ 9 * F ^ 17) :=
          Nat.mul_lt_mul_of_pos_right hcore2 (Nat.mul_pos (pow_pos ha_pos 9) (pow_pos hF_pos 17))
      _ = (a * b) ^ 9 * F ^ 17 := by ring
      _ = F ^ 9 * F ^ 17 := by rw [← hF_eq]
      _ = F ^ 26 := by ring

/-- **[Bloc 3 — Théorème 7 (Bande étroite de Dris → générateur à haut exposant)]** :
Dans la bande étroite de Dris (`P.α = 1`, `P.v < P.u`, `P.u < 2 * P.v`), on a `P.m < P.p`,
les issues (B) et (C) de `alpha_one_klurman_dichotomy` sont impossibles (la seconde étant
éliminée par `no_odd_perfect_below_538319925` puisque `486 ^ 3 = 114791256 < 538319925`),
et l'unique générateur d'Euler `q` satisfait nécessairement l'issue (H) ainsi que
`8 * (radical n) ^ 8 < 81 * n ^ 5`. -/
theorem dris_narrow_band_forces_high_exponent_generator
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (_hvu : P.v < P.u) (hu2v : P.u < 2 * P.v) :
    P.m < P.p ∧
    ∃ q ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
      (∀ q' ∈ P.m.primeFactors, P.p ∣ σ 1 (q' ^ (2 * P.m.factorization q')) → q' = q) ∧
      (2 ≤ P.m.factorization q ∨
        (P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v ^ 2) ∧
          ∃ r ∈ P.m.primeFactors, r ≠ q ∧ 2 ≤ P.m.factorization r ∧
            q ∣ σ 1 (r ^ (2 * P.m.factorization r)))) ∧
      8 * (radical n) ^ 8 < 81 * n ^ 5 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs P hα1).1
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs P hα1).2.1
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hsv_ge2 : 2 ≤ P.s * P.v := by
    by_contra hlt
    have hs1 : P.s = 1 := by
      have := P.hs_pos; have := P.hv_pos
      have : P.s * 1 ≤ P.s * P.v := Nat.mul_le_mul_left P.s P.hv_pos
      omega
    have hv1 : P.v = 1 := by
      rw [hs1, one_mul] at hlt
      have := P.hv_pos
      omega
    rw [hs1, hv1] at hp1
    omega
  have hm_lt_p : P.m < P.p := by
    have hle : P.m + P.s * P.v ≤ P.p + 1 := by
      have hu1 : P.u + 1 ≤ 2 * P.v := hu2v
      calc
        P.m + P.s * P.v = P.s * (P.u + 1) * P.v := by dsimp only [OddPerfectParams.m]; ring
        _ ≤ P.s * (2 * P.v) * P.v :=
            Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left P.s hu1)
        _ = 2 * (P.s * P.v ^ 2) := by ring
        _ = P.p + 1 := hp1.symm
    omega
  obtain ⟨q, hq_mem, hp_dvd, huniq, hcases⟩ :=
    alpha_one_klurman_dichotomy n hodd hperf P hα1
  rcases hcases with ⟨hH, h8⟩ | ⟨hp_lt_m, _⟩ | hp5_lt
  · exact ⟨hm_lt_p, q, hq_mem, hp_dvd, huniq, hH, h8⟩
  · omega
  · exfalso
    have hp_lt_486 : P.p < 486 := by
      have hm4_lt : P.m ^ 4 < P.p ^ 4 := Nat.pow_lt_pow_left hm_lt_p (by decide)
      have hmul : P.p ^ 4 * P.p < P.p ^ 4 * 486 := by
        calc
          P.p ^ 4 * P.p = P.p ^ 5 := by ring
          _ < 486 * P.m ^ 4 := hp5_lt
          _ < 486 * P.p ^ 4 := Nat.mul_lt_mul_of_pos_left hm4_lt (by decide)
          _ = P.p ^ 4 * 486 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hm_lt_486 : P.m < 486 := lt_trans hm_lt_p hp_lt_486
    have hn_lt : n < 538319925 := by
      have hm2_lt : P.m ^ 2 < 486 ^ 2 := Nat.pow_lt_pow_left hm_lt_486 (by decide)
      have hprod : n < 486 * 486 ^ 2 := by
        rw [hn1]
        exact Nat.mul_lt_mul_of_lt_of_lt hp_lt_486 hm2_lt
      exact lt_trans hprod (by decide)
    exact no_odd_perfect_below_538319925 n hn_lt hodd hperf

/-- **[Bloc 3 — Théorème 8 (Corollaire `rad(n) < (81/8)^(1/8) * n^(5/8)` dans la bande de Dris)]** :
Dans la bande étroite de Dris (`P.α = 1`, `P.v < P.u < 2 * P.v`), on a
`8 * (radical n) ^ 8 < 81 * n ^ 5`. -/
theorem dris_narrow_band_radical_five_eighths
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hvu : P.v < P.u) (hu2v : P.u < 2 * P.v) :
    8 * (radical n) ^ 8 < 81 * n ^ 5 := by
  obtain ⟨_, _, _, _, _, _, h8⟩ :=
    dris_narrow_band_forces_high_exponent_generator n hodd hperf P hα1 hvu hu2v
  exact h8

end Strategy.Proofs
