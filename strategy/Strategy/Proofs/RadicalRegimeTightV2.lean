module

public import Strategy.Proofs.RadicalRegimeTight
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Axe 4 — Régime radical serré V2 (`rad(n) ^ 8 < n ^ 5` inconditionnel)

Amélioration inconditionnelle en arithmétique pure sur `ℕ` (zéro `ℝ`, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro `instance`) de la borne de `RadicalRegimeTight` (`rad(n) ^ 62 < n ^ 39`)
vers l'exposant critique **`5 / 8`** (`(radical n) ^ 8 < n ^ 5`) :
- **Bloc 0** : auxiliaires privés (`_rrt2`), élimination paramétrée de `C` (`c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt2`),
  élimination de `q ∣ P.s * P.v ^ 2`, et lemmes de divisibilité / abondance sur listes ;
- **Bloc 1** : fermeture complète de la descente C1 de Klurman à longueur arbitraire par
  induction bien fondée (`odd_perfect_radical_five_eighths_of_case_C1` : `11250 * rad(n) ^ 8 < n ^ 5`) ;
- **Bloc 2** : théorème global `odd_perfect_radical_pow_eight_lt_pow_five` (`rad(n) ^ 8 < n ^ 5`) et
  extension à tous les nombres parfaits (`perfect_radical_pow_eight_lt_all_perfect`) ;
- **Bloc 3** : filtre anti-*spoof* `O(1)` sur `descartesSpoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_rrt2`, 100 % `ℕ`) -/

private theorem m_pos_rrt2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_rrt2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt2 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt2 hodd hqdvd

private theorem alpha_one_basic_eqs_rrt2 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_rrt2 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem radical_sq_le_225_rrt2 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc
    225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem pow_pred_mul_radical_le_rrt2 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt2 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc
      (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem prime_dvd_finset_prod_rrt2 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem prime_sq_dvd_finset_prod_rrt2 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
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
        rw [sq, ht]; exact mul_dvd_mul_left q hqt
      · right
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod_rrt2 s f hq hqs
        exact ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      rcases ih (hcop.dvd_of_dvd_mul_left hdvd) with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_rrt2 {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    have hcop' : Nat.Coprime h' r := (hr.coprime_iff_not_dvd.mpr hnot').symm
    rw [hh']
    exact mul_dvd_mul_left r (hcop'.dvd_of_dvd_mul_left hdvd')
  · have hcop : Nat.Coprime h (r ^ 2) := (hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) r

private theorem exists_prime_dvd_sigma_of_dvd_index_rrt2 {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  have hm_pos : 0 < P.m := m_pos_rrt2 P
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt2 P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd hr_dvd_m 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by
      rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]
      exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_prod :
      σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Nat.factorization_pow]
    simp only [smul_apply, smul_eq_mul]
  have hσm_split :
      σ 1 (P.m ^ 2) =
        σ 1 (r ^ (2 * P.m.factorization r)) *
          ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [hσm_prod, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hcop : Nat.Coprime r (σ 1 (r ^ (2 * P.m.factorization r))) :=
    coprime_prime_sigma_one_prime_pow hr_prime _
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    hcop.dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_rrt2 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem three_mul_sq_le_quad_of_sq_dvd_rrt2 {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
    (hdvd : q ^ 2 ∣ r ^ 2 + r + 1) :
    3 * q ^ 2 ≤ r ^ 2 + r + 1 ∧ 3 * q ^ 2 < 2 * r ^ 2 := by
  obtain ⟨j, hj⟩ := hdvd
  have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hj; omega
  have hj_ne1 : j ≠ 1 := fun h1 ↦ by
    rw [h1, mul_one] at hj
    have hr_lt_q : r < q := by
      by_contra hle
      have hsq : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
      omega
    have hsq : (r + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hr_lt_q 2
    have hexp : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hj_ne2 : j ≠ 2 := fun h2 ↦ by
    rw [h2] at hj
    obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  have hj3 : 3 ≤ j := by omega
  have h1 : 3 * q ^ 2 ≤ r ^ 2 + r + 1 := by
    rw [hj, mul_comm 3 (q ^ 2)]; exact Nat.mul_le_mul_left (q ^ 2) hj3
  have h2 : r ^ 2 + r + 1 < 2 * r ^ 2 := by
    have hr_sq : 3 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr3
    omega
  exact ⟨h1, lt_of_le_of_lt h1 h2⟩

private theorem not_nine_dvd_quad_rrt2 (r : ℕ) : ¬ (9 ∣ r ^ 2 + r + 1) := by
  intro h9
  have hm : (r ^ 2 + r + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  have hlt : r % 9 < 9 := Nat.mod_lt r (by decide)
  have hmod : (r ^ 2 + r + 1) % 9 = ((r % 9) ^ 2 + r % 9 + 1) % 9 := by
    have hsq : r ^ 2 % 9 = (r % 9) ^ 2 % 9 := Nat.pow_mod r 2 9
    calc
      (r ^ 2 + r + 1) % 9 = ((r ^ 2 + r) % 9 + 1 % 9) % 9 := Nat.add_mod _ _ _
      _ = ((r ^ 2 % 9 + r % 9) % 9 + 1 % 9) % 9 := by rw [Nat.add_mod (r ^ 2)]
      _ = (((r % 9) ^ 2 % 9 + (r % 9) % 9) % 9 + 1 % 9) % 9 := by rw [hsq, Nat.mod_eq_of_lt hlt]
      _ = (((r % 9) ^ 2 + r % 9) % 9 + 1 % 9) % 9 := by rw [← Nat.add_mod ((r % 9) ^ 2)]
      _ = ((r % 9) ^ 2 + r % 9 + 1) % 9 := (Nat.add_mod _ _ _).symm
  rw [hmod] at hm
  interval_cases h : r % 9 <;> omega

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt2 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C * B ≤ A * 225 ^ 4) (h : A * p ^ 4 < B * n) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · omega
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h4 := Nat.pow_le_pow_left h225 4
    have hmul : (A * 225 ^ 4) * (C * (radical n) ^ 8) < (A * 225 ^ 4) * n ^ 5 := by
      calc
        (A * 225 ^ 4) * (C * (radical n) ^ 8) = C * (A * (225 * (radical n) ^ 2) ^ 4) := by ring
        _ ≤ C * (A * (p * n) ^ 4) :=
            Nat.mul_le_mul_left C (Nat.mul_le_mul_left A h4)
        _ = C * ((A * p ^ 4) * n ^ 4) := by ring
        _ < C * ((B * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 4)) hC
        _ = (C * B) * n ^ 5 := by ring
        _ ≤ (A * 225 ^ 4) * n ^ 5 := Nat.mul_le_mul_right _ hCAB
    exact Nat.lt_of_mul_lt_mul_left hmul

private theorem q_dvd_h_contra_rrt2 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt2 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt2 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt2 hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rrt2 hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_rrt2 hq_prime, ← hk_eq] at h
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
      calc
        ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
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

private theorem dvd_list_prod_mul_of_sq_dvd_rrt2 {h A : ℕ} (K : List ℕ) (hnd : K.Nodup)
    (hp : ∀ x ∈ K, x.Prime ∧ ¬ (x ^ 2 ∣ h)) (hdvd : h ∣ K.prod ^ 2 * A) :
    h ∣ K.prod * A := by
  induction K generalizing A with
  | nil =>
    simpa only [List.prod_nil, one_pow, one_mul] using hdvd
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hp x List.mem_cons_self
    have hdvd1 : h ∣ x ^ 2 * (xs.prod ^ 2 * A) := by
      rwa [List.prod_cons, mul_pow, mul_assoc] at hdvd
    have hdvd2 : h ∣ xs.prod ^ 2 * (x * A) := by
      have h1 := dvd_prime_mul_of_dvd_prime_sq_mul_rrt2 hx.1 hdvd1 hx.2
      rwa [show x * (xs.prod ^ 2 * A) = xs.prod ^ 2 * (x * A) by ring] at h1
    have hxs := ih hnd.2 (fun y hy ↦ hp y (List.mem_cons_of_mem x hy)) hdvd2
    rw [List.prod_cons]
    rwa [show xs.prod * (x * A) = x * xs.prod * A by ring] at hxs

private theorem dvd_list_prod_of_forall_dvd_rrt2 {h : ℕ} (K : List ℕ) (hnd : K.Nodup)
    (hp : ∀ x ∈ K, x.Prime ∧ x ∣ h) : K.prod ∣ h := by
  induction K with
  | nil => simp only [List.prod_nil, one_dvd]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hp x List.mem_cons_self
    have hxs : xs.prod ∣ h := ih hnd.2 (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))
    have hcop : Nat.Coprime x xs.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun y hy ↦ ?_
      have hy_p := (hp y (List.mem_cons_of_mem x hy)).1
      exact (Nat.coprime_primes hx.1 hy_p).mpr (fun heq ↦ hnd.1 (heq ▸ hy))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hx.2 hxs

private theorem sigma_one_m_sq_lt_two_mul_rrt2 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_rrt2 P
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hcop : Nat.Coprime (P.p ^ P.α) (P.m ^ 2) := P.hcop.pow P.α 2
  have hmul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = σ 1 (P.p ^ P.α * P.m ^ 2) :=
          (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = σ 1 n := by rw [← P.hn_eq]
      _ = 2 * n := hσn
      _ = 2 * (P.p ^ P.α * P.m ^ 2) := congrArg (2 * ·) P.hn_eq
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by ring
  have hp_lt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
    rw [sigma_one_prime_pow P.hp_prime]
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have h0_mem : 0 ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (by omega)
    have hα_mem : P.α ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (Nat.lt_succ_self P.α)
    have hsub : ({0, P.α} : Finset ℕ) ⊆ Finset.range (P.α + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : 1 + P.p ^ P.α ≤ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := by
      calc
        1 + P.p ^ P.α = P.p ^ 0 + P.p ^ P.α := by rw [pow_zero]
        _ = ∑ i ∈ ({0, P.α} : Finset ℕ), P.p ^ i := by
            rw [Finset.sum_pair (by omega)]
        _ ≤ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := Finset.sum_le_sum_of_subset hsub
    omega
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero 2 hm_pos.ne'⟩⟩
  have hlt : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    rw [← hmul]
    exact Nat.mul_lt_mul_of_pos_right hp_lt hσm_pos
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem list_prod_primeFactors_decomp_rrt2 {m : ℕ} (hm0 : m ≠ 0) (L : List ℕ)
    (hnd : L.Nodup) (hL : ∀ x ∈ L, x ∈ m.primeFactors ∧ m.factorization x = 1) :
    L.prod ∣ m ∧ Nat.Coprime L.prod (m / L.prod) ∧
    (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (L.prod ^ 2) := by
  induction L with
  | nil =>
    simp only [List.prod_nil, one_dvd, Nat.div_one, Nat.coprime_one_left_eq_true, List.map_nil,
      one_pow, isMultiplicative_sigma.map_one, and_self]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hL x List.mem_cons_self
    have hx_prime : x.Prime := Nat.prime_of_mem_primeFactors hx.1
    have hx_dvd : x ∣ m := Nat.dvd_of_mem_primeFactors hx.1
    obtain ⟨hxs_dvd, hxs_cop, hxs_σ⟩ := ih hnd.2 (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
    have hcop_x_xs : Nat.Coprime x xs.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun y hy ↦ ?_
      have hy_prime : y.Prime := Nat.prime_of_mem_primeFactors (hL y (List.mem_cons_of_mem x hy)).1
      exact (Nat.coprime_primes hx_prime hy_prime).mpr (fun heq ↦ hnd.1 (heq ▸ hy))
    have hdvd : (x :: xs).prod ∣ m := by
      rw [List.prod_cons]
      exact hcop_x_xs.mul_dvd_of_dvd_of_dvd hx_dvd hxs_dvd
    set c : ℕ := m / (x :: xs).prod
    have hm_eq : m = x * xs.prod * c := by
      rw [← List.prod_cons]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hxs_pos : 0 < xs.prod := by
      refine List.prod_pos fun y hy ↦ ?_
      exact (Nat.prime_of_mem_primeFactors (hL y (List.mem_cons_of_mem x hy)).1).pos
    have hx_ndvd_c : ¬ (x ∣ c) := by
      intro hxc
      have hx2_dvd : x ^ 2 ∣ m := by
        obtain ⟨k, hk⟩ := hxc
        rw [hm_eq, hk]
        exact ⟨xs.prod * k, by ring⟩
      have hle : 2 ≤ m.factorization x := (hx_prime.pow_dvd_iff_le_factorization hm0).mp hx2_dvd
      omega
    have hcop_x_c : Nat.Coprime x c := hx_prime.coprime_iff_not_dvd.mpr hx_ndvd_c
    have hdiv_xs : m / xs.prod = x * c := by
      have h1 : m = xs.prod * (x * c) := by rw [hm_eq]; ring
      rw [h1, Nat.mul_div_cancel_left _ hxs_pos]
    have hcop_xs_c : Nat.Coprime xs.prod c := by
      rw [hdiv_xs] at hxs_cop
      exact hxs_cop.coprime_dvd_right (dvd_mul_left c x)
    have hcop_all : Nat.Coprime (x :: xs).prod c := by
      rw [List.prod_cons]
      exact hcop_x_c.mul_left hcop_xs_c
    have hσ_eq : ((x :: xs).map (fun y ↦ σ 1 (y ^ 2))).prod = σ 1 ((x :: xs).prod ^ 2) := by
      rw [List.map_cons, List.prod_cons, List.prod_cons, mul_pow, hxs_σ,
        ← isMultiplicative_sigma.map_mul_of_coprime (hcop_x_xs.pow 2 2)]
    exact ⟨hdvd, hcop_all, hσ_eq⟩

private theorem sigma_list_prod_sq_lt_two_mul_rrt2 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ x ∈ L, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1) :
    (L.map (fun x ↦ σ 1 (x ^ 2))).prod < 2 * L.prod ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_rrt2 P
  obtain ⟨hdvd, hcop, hσ_eq⟩ := list_prod_primeFactors_decomp_rrt2 hm_pos.ne' L hnd hL
  set c : ℕ := P.m / L.prod
  have hm_eq : P.m = L.prod * c := (Nat.mul_div_cancel' hdvd).symm
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, mul_zero] at hm_eq; omega
    · exact hp
  have hσ_mul : σ 1 (L.prod ^ 2) * σ 1 (c ^ 2) = σ 1 (P.m ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2), ← mul_pow, ← hm_eq]
  have hc2_le : c ^ 2 ≤ σ 1 (c ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero 2 hc_pos.ne'⟩)
  have hm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_one_m_sq_lt_two_mul_rrt2 hperf P
  have hmul : (L.map (fun x ↦ σ 1 (x ^ 2))).prod * c ^ 2 < (2 * L.prod ^ 2) * c ^ 2 := by
    calc
      (L.map (fun x ↦ σ 1 (x ^ 2))).prod * c ^ 2 = σ 1 (L.prod ^ 2) * c ^ 2 := by rw [hσ_eq]
      _ ≤ σ 1 (L.prod ^ 2) * σ 1 (c ^ 2) := Nat.mul_le_mul_left _ hc2_le
      _ = σ 1 (P.m ^ 2) := hσ_mul
      _ < 2 * P.m ^ 2 := hm2_lt
      _ = (2 * L.prod ^ 2) * c ^ 2 := by rw [hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-! ### Bloc 1 — Descente C1 complète à profondeur arbitraire (`11250 * rad(n) ^ 8 < n ^ 5`) -/

private def ChainPred (q : ℕ) : List ℕ → Prop
  | [] => False
  | [r] => q ^ 2 ∣ σ 1 (r ^ 2)
  | curr :: r :: rest => r ∣ σ 1 (curr ^ 2) ∧ ChainPred q (r :: rest)

private theorem chainPred_lower_rrt2 {q : ℕ} (L : List ℕ) (hne : L ≠ [])
    (hL : ∀ x ∈ L, x.Prime ∧ Odd x) (hc : ChainPred q L) :
    3 * q ^ 2 * L.tail.prod ≤ (L.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  match L with
  | [] => exact absurd rfl hne
  | [r] =>
    simp only [List.tail_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
      List.prod_cons]
    have hr := hL r List.mem_cons_self
    have hr3 : 3 ≤ r := by have := hr.1.two_le; have := Nat.odd_iff.mp hr.2; omega
    have hq2 : q ^ 2 ∣ r ^ 2 + r + 1 := by
      dsimp only [ChainPred] at hc
      rwa [sigma_one_prime_sq_rrt2 hr.1] at hc
    have h1 := (three_mul_sq_le_quad_of_sq_dvd_rrt2 hr.2 hr3 hq2).1
    rwa [sigma_one_prime_sq_rrt2 hr.1]
  | curr :: r :: rest =>
    dsimp only [ChainPred] at hc
    have ih := chainPred_lower_rrt2 (r :: rest) (List.cons_ne_nil r rest)
      (fun x hx ↦ hL x (List.mem_cons_of_mem curr hx)) hc.2
    have hr := hL r (List.mem_cons_of_mem curr List.mem_cons_self)
    have hcurr := hL curr List.mem_cons_self
    have hσ_pos : 0 < σ 1 (curr ^ 2) := by
      rw [sigma_one_prime_sq_rrt2 hcurr.1]; omega
    have hr_le : r ≤ σ 1 (curr ^ 2) := Nat.le_of_dvd hσ_pos hc.1
    simp only [List.tail_cons, List.prod_cons, List.map_cons] at ih ⊢
    calc
      3 * q ^ 2 * (r * rest.prod) = r * (3 * q ^ 2 * rest.prod) := by ring
      _ ≤ σ 1 (curr ^ 2) * (σ 1 (r ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
          Nat.mul_le_mul hr_le ih

private theorem chainPred_telescoping_rrt2 {n q curr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (prev : List ℕ) (hnd : (curr :: prev).Nodup)
    (hL : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hc : ChainPred q (curr :: prev)) :
    3 * q ^ 2 < 2 * (curr :: prev).prod * curr := by
  have hL' : ∀ x ∈ curr :: prev, x.Prime ∧ Odd x := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hL x hx).1,
     odd_of_mem_m_primeFactors_rrt2 hodd P (hL x hx).1⟩
  have hlow := chainPred_lower_rrt2 (curr :: prev) (List.cons_ne_nil curr prev) hL' hc
  have hup := sigma_list_prod_sq_lt_two_mul_rrt2 hperf P (curr :: prev) hnd hL
  have hprev_pos : 0 < prev.prod :=
    List.prod_pos fun x hx ↦ (hL' x (List.mem_cons_of_mem curr hx)).1.pos
  have hlt : 3 * q ^ 2 * prev.prod < (2 * (curr :: prev).prod * curr) * prev.prod := by
    calc
      3 * q ^ 2 * prev.prod = 3 * q ^ 2 * (curr :: prev).tail.prod := rfl
      _ ≤ ((curr :: prev).map (fun x ↦ σ 1 (x ^ 2))).prod := hlow
      _ < 2 * (curr :: prev).prod ^ 2 := hup
      _ = 2 * (curr :: prev).prod * (curr * prev.prod) := by rw [List.prod_cons]; ring
      _ = (2 * (curr :: prev).prod * curr) * prev.prod := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem chainPred_cycle_lower_rrt2 {q c : ℕ} (hq : q.Prime) (K : List ℕ) (hne : K ≠ [])
    (hnd : K.Nodup) (hK : ∀ x ∈ K, x.Prime ∧ Odd x ∧ x ≠ q)
    (hc_prime : c.Prime) (hc_nmem : c ∉ K) (hc_neq : c ≠ q)
    (hchain : ChainPred q K) (hex : ∃ t ∈ K, c ∣ σ 1 (t ^ 2)) :
    q ^ 2 * c * K.tail.prod ≤ (K.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  match K with
  | [] => exact absurd rfl hne
  | [r] =>
    obtain ⟨t, ht, hct⟩ := hex
    simp only [List.mem_singleton] at ht
    subst ht
    have hr := hK t List.mem_cons_self
    have hcop : Nat.Coprime (q ^ 2) c :=
      ((Nat.coprime_primes hq hc_prime).mpr hc_neq.symm).pow_left 2
    have hq2c_dvd : q ^ 2 * c ∣ σ 1 (t ^ 2) := by
      dsimp only [ChainPred] at hchain
      exact hcop.mul_dvd_of_dvd_of_dvd hchain hct
    have hσ_pos : 0 < σ 1 (t ^ 2) := by
      rw [sigma_one_prime_sq_rrt2 hr.1]; omega
    simp only [List.tail_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
      List.prod_cons]
    exact Nat.le_of_dvd hσ_pos hq2c_dvd
  | u :: v :: rest =>
    rw [List.nodup_cons] at hnd
    have hK' : ∀ x ∈ v :: rest, x.Prime ∧ Odd x ∧ x ≠ q :=
      fun x hx ↦ hK x (List.mem_cons_of_mem u hx)
    have hK_low : ∀ x ∈ v :: rest, x.Prime ∧ Odd x :=
      fun x hx ↦ ⟨(hK' x hx).1, (hK' x hx).2.1⟩
    have hv := hK v (List.mem_cons_of_mem u List.mem_cons_self)
    have hu := hK u List.mem_cons_self
    have hσu_pos : 0 < σ 1 (u ^ 2) := by
      rw [sigma_one_prime_sq_rrt2 hu.1]; omega
    dsimp only [ChainPred] at hchain
    obtain ⟨t, ht, hct⟩ := hex
    rcases List.mem_cons.mp ht with htu | ht_rest
    · have hc_nev : c ≠ v := fun h ↦ hc_nmem (List.mem_cons_of_mem u (by rw [h]; exact List.mem_cons_self))
      have hcop : Nat.Coprime v c := (Nat.coprime_primes hv.1 hc_prime).mpr hc_nev.symm
      have hvc_le : v * c ≤ σ 1 (u ^ 2) :=
        Nat.le_of_dvd hσu_pos (hcop.mul_dvd_of_dvd_of_dvd hchain.1 (htu ▸ hct))
      have hlow := chainPred_lower_rrt2 (v :: rest) (List.cons_ne_nil v rest) hK_low hchain.2
      have hq2_le : q ^ 2 * rest.prod ≤ ((v :: rest).map (fun x ↦ σ 1 (x ^ 2))).prod := by
        have h1 : q ^ 2 * rest.prod ≤ 3 * q ^ 2 * rest.prod := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ (by decide)
        exact le_trans h1 hlow
      simp only [List.tail_cons, List.prod_cons, List.map_cons]
      calc
        q ^ 2 * c * (v * rest.prod) = (v * c) * (q ^ 2 * rest.prod) := by ring
        _ ≤ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
            simp only [List.map_cons, List.prod_cons] at hq2_le
            exact Nat.mul_le_mul hvc_le hq2_le
    · have hv_le : v ≤ σ 1 (u ^ 2) := Nat.le_of_dvd hσu_pos hchain.1
      have ih := chainPred_cycle_lower_rrt2 hq (v :: rest) (List.cons_ne_nil v rest)
        hnd.2 hK' hc_prime (fun h ↦ hc_nmem (List.mem_cons_of_mem u h)) hc_neq hchain.2
        ⟨t, ht_rest, hct⟩
      simp only [List.tail_cons, List.prod_cons, List.map_cons] at ih ⊢
      calc
        q ^ 2 * c * (v * rest.prod) = v * (q ^ 2 * c * rest.prod) := by ring
        _ ≤ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * (rest.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
            Nat.mul_le_mul hv_le ih

private theorem chainPred_cycle_bound_rrt2 {n q curr : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (prev : List ℕ) (hprev_ne : prev ≠ [])
    (hnd : (curr :: prev).Nodup)
    (hL : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1)
    (hneq : ∀ x ∈ curr :: prev, x ≠ q) (hchain : ChainPred q (curr :: prev))
    (t : ℕ) (ht : t ∈ prev) (hcurr_dvd : curr ∣ σ 1 (t ^ 2)) :
    q ^ 2 < 2 * (curr :: prev).prod := by
  rw [List.nodup_cons] at hnd
  have hcurr_mem := List.mem_cons_self (a := curr) (l := prev)
  have hcurr_prime : curr.Prime := Nat.prime_of_mem_primeFactors (hL curr hcurr_mem).1
  have hcurr_neq : curr ≠ q := hneq curr hcurr_mem
  have hprev_L : ∀ x ∈ prev, x.Prime ∧ Odd x ∧ x ≠ q := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hL x (List.mem_cons_of_mem curr hx)).1,
     odd_of_mem_m_primeFactors_rrt2 hodd P (hL x (List.mem_cons_of_mem curr hx)).1,
     hneq x (List.mem_cons_of_mem curr hx)⟩
  have hchain_prev : ChainPred q prev := by
    match prev, hprev_ne with
    | _ :: _, _ => exact hchain.2
  have hcyc := chainPred_cycle_lower_rrt2 hq_prime prev hprev_ne hnd.2 hprev_L
    hcurr_prime hnd.1 hcurr_neq hchain_prev ⟨t, ht, hcurr_dvd⟩
  have hhead_dvd : prev.head hprev_ne ∣ σ 1 (curr ^ 2) := by
    match prev, hprev_ne with
    | _ :: _, _ => exact hchain.1
  have hσcurr_pos : 0 < σ 1 (curr ^ 2) := by
    rw [sigma_one_prime_sq_rrt2 hcurr_prime]; omega
  have hhead_le : prev.head hprev_ne ≤ σ 1 (curr ^ 2) := Nat.le_of_dvd hσcurr_pos hhead_dvd
  have hprev_eq : prev.head hprev_ne * prev.tail.prod = prev.prod := by
    match prev, hprev_ne with
    | _ :: _, _ => exact rfl
  have hup := sigma_list_prod_sq_lt_two_mul_rrt2 hperf P (curr :: prev)
    (List.nodup_cons.mpr hnd) hL
  have hprev_pos : 0 < prev.prod :=
    List.prod_pos fun x hx ↦ (hprev_L x hx).1.pos
  have hlt : q ^ 2 * (curr :: prev).prod < (2 * (curr :: prev).prod) * (curr :: prev).prod := by
    calc
      q ^ 2 * (curr :: prev).prod = q ^ 2 * curr * (prev.head hprev_ne * prev.tail.prod) := by
          rw [List.prod_cons, hprev_eq]; ring
      _ = prev.head hprev_ne * (q ^ 2 * curr * prev.tail.prod) := by ring
      _ ≤ σ 1 (curr ^ 2) * (prev.map (fun x ↦ σ 1 (x ^ 2))).prod := Nat.mul_le_mul hhead_le hcyc
      _ = ((curr :: prev).map (fun x ↦ σ 1 (x ^ 2))).prod := rfl
      _ < 2 * (curr :: prev).prod ^ 2 := hup
      _ = (2 * (curr :: prev).prod) * (curr :: prev).prod := by rw [sq, ← mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem c1_chain_descent_rrt2 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hq5 : 5 ≤ q)
    (curr : ℕ) (prev : List ℕ)
    (hL_nd : (curr :: prev).Nodup)
    (hL_mem : ∀ x ∈ curr :: prev, x ∈ P.m.primeFactors)
    (hL_exp : ∀ x ∈ curr :: prev, P.m.factorization x = 1)
    (hL_neq : ∀ x ∈ curr :: prev, x ≠ q)
    (hL_h : ∀ x ∈ curr :: prev, x ∣ P.s * P.v ^ 2)
    (hL_nh2 : ∀ x ∈ curr :: prev, ¬ (x ^ 2 ∣ P.s * P.v ^ 2))
    (hL_chain : ChainPred q (curr :: prev)) :
    11250 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt2 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt2 P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt2 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := h
      _ = 9 * q ^ 4 := by ring
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt2 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  set L : List ℕ := curr :: prev
  have hL_pair : ∀ x ∈ L, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 :=
    fun x hx ↦ ⟨hL_mem x hx, hL_exp x hx⟩
  have hL_prime : ∀ x ∈ L, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hL_mem x hx)
  have hL_pos : 0 < L.prod := List.prod_pos fun x hx ↦ (hL_prime x hx).pos
  have hL_dvd_h : L.prod ∣ P.s * P.v ^ 2 :=
    dvd_list_prod_of_forall_dvd_rrt2 L hL_nd fun x hx ↦ ⟨hL_prime x hx, hL_h x hx⟩
  have h2L_le : 2 * L.prod ≤ P.p + 1 := by
    have hle : L.prod ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hL_dvd_h
    omega
  have hcop_qL : Nat.Coprime q L.prod := by
    refine Nat.coprime_list_prod_right_iff.mpr fun x hx ↦ ?_
    exact (Nat.coprime_primes hq_prime (hL_prime x hx)).mpr (hL_neq x hx).symm
  have hL_dvd_m : L.prod ∣ P.m :=
    (list_prod_primeFactors_decomp_rrt2 hm_pos.ne' L hL_nd hL_pair).1
  have hqL_dvd : q * L.prod ∣ P.m :=
    hcop_qL.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hL_dvd_m
  set c : ℕ := P.m / (q * L.prod)
  have hm_fac : P.m = q * L.prod * c := (Nat.mul_div_cancel' hqL_dvd).symm
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_Lc : P.s * P.v ^ 2 ∣ L.prod * c ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (L.prod ^ 2 * c ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (L.prod ^ 2 * c ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    have hnoq : P.s * P.v ^ 2 ∣ L.prod ^ 2 * c ^ 2 :=
      ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
    exact dvd_list_prod_mul_of_sq_dvd_rrt2 L hL_nd (fun x hx ↦ ⟨hL_prime x hx, hL_nh2 x hx⟩) hnoq
  have hh_le_Lc : P.s * P.v ^ 2 ≤ L.prod * c ^ 2 :=
    Nat.le_of_dvd (Nat.mul_pos hL_pos (pow_pos hc_pos 2)) hh_dvd_Lc
  have h_lin : q ^ 2 * L.prod * P.p < 2 * P.m ^ 2 := by
    have hpos : 0 < q ^ 2 * L.prod := Nat.mul_pos (pow_pos hq_prime.pos 2) hL_pos
    calc
      q ^ 2 * L.prod * P.p < q ^ 2 * L.prod * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
      _ = 2 * q ^ 2 * L.prod * (P.s * P.v ^ 2) := by rw [hp1]; ring
      _ ≤ 2 * q ^ 2 * L.prod * (L.prod * c ^ 2) := Nat.mul_le_mul_left _ hh_le_Lc
      _ = 2 * (q * L.prod * c) ^ 2 := by ring
      _ = 2 * P.m ^ 2 := by rw [← hm_fac]
  have h_tel : 3 * q ^ 2 < 2 * L.prod * curr :=
    chainPred_telescoping_rrt2 hodd hperf P prev hL_nd hL_pair hL_chain
  have hcurr_mem : curr ∈ P.m.primeFactors := hL_mem curr List.mem_cons_self
  have hcurr_h : curr ∣ P.s * P.v ^ 2 := hL_h curr List.mem_cons_self
  have hcurr_nh2 : ¬ (curr ^ 2 ∣ P.s * P.v ^ 2) := hL_nh2 curr List.mem_cons_self
  obtain ⟨t, ht_mem, ht_ne_curr, hcurr_dvd_σt⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_rrt2 P hα1 hcurr_mem hcurr_h hcurr_nh2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt2 hodd P ht_mem
  set e_t : ℕ := P.m.factorization t
  have he_ge1 : 1 ≤ e_t :=
    (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
  have h2curr_lt : 2 * curr < 3 * t ^ (2 * e_t) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * e_t)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hcurr_dvd_σt))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt2 ht_prime ht_odd (2 * e_t))
  by_cases he2 : 2 ≤ e_t
  · -- Branch (a): 2 ≤ e_t => 11250 * rad(n)^8 < n^5
    set T : ℕ := t ^ (e_t - 1)
    have hT_rad : T * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_rrt2 hm_pos.ne' ht_mem
      calc
        T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have h2curr_T4 : 2 * curr < 3 * T ^ 4 := by
      have hle : t ^ (2 * e_t) ≤ t ^ (4 * (e_t - 1)) :=
        Nat.pow_le_pow_right ht_prime.pos (by omega)
      calc
        2 * curr < 3 * t ^ (2 * e_t) := h2curr_lt
        _ ≤ 3 * t ^ (4 * (e_t - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (e_t - 1), pow_mul]
    have hq2_LT4 : q ^ 2 < L.prod * T ^ 4 := by
      have hmul : 3 * q ^ 2 < 3 * (L.prod * T ^ 4) := by
        calc
          3 * q ^ 2 < L.prod * (2 * curr) := by
              rw [show L.prod * (2 * curr) = 2 * L.prod * curr by ring]; exact h_tel
          _ < L.prod * (3 * T ^ 4) := Nat.mul_lt_mul_of_pos_left h2curr_T4 hL_pos
          _ = 3 * (L.prod * T ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq4p : q ^ 4 * P.p < 2 * P.m ^ 2 * T ^ 4 := by
      calc
        q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
        _ < (q ^ 2 * P.p) * (L.prod * T ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hq2_LT4 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
        _ = T ^ 4 * (q ^ 2 * L.prod * P.p) := by ring
        _ < T ^ 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h_lin (pow_pos (pow_pos ht_prime.pos _) 4)
        _ = 2 * P.m ^ 2 * T ^ 4 := by ring
    have h2p3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 * T ^ 4 := by
      have hmul : 2 * (2 * P.p ^ 3) < 2 * (9 * P.m ^ 2 * T ^ 4) := by
        calc
          2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
          _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
          _ = 9 * (q ^ 4 * P.p) := by ring
          _ < 9 * (2 * P.m ^ 2 * T ^ 4) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
          _ = 2 * (9 * P.m ^ 2 * T ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp2_rad4 : 2 * P.p ^ 2 * (radical n) ^ 4 < 9 * n ^ 3 := by
      have hmul : P.p * (2 * P.p ^ 2 * (radical n) ^ 4) < P.p * (9 * n ^ 3) := by
        calc
          P.p * (2 * P.p ^ 2 * (radical n) ^ 4) = (2 * P.p ^ 3) * (radical n) ^ 4 := by ring
          _ < (9 * P.m ^ 2 * T ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h2p3 (pow_pos hrad_pos 4)
          _ = 9 * P.m ^ 2 * (T * radical n) ^ 4 := by ring
          _ ≤ 9 * P.m ^ 2 * (P.p * P.m) ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
          _ = P.p * (9 * (P.p * P.m ^ 2) ^ 3) := by ring
          _ = P.p * (9 * n ^ 3) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h225_sq : 225 ^ 2 * (radical n) ^ 4 ≤ P.p ^ 2 * n ^ 2 := by
      have h := Nat.pow_le_pow_left h225 2
      calc
        225 ^ 2 * (radical n) ^ 4 = (225 * (radical n) ^ 2) ^ 2 := by ring
        _ ≤ (P.p * n) ^ 2 := h
        _ = P.p ^ 2 * n ^ 2 := by ring
    have hmul9 : 9 * (11250 * (radical n) ^ 8) < 9 * n ^ 5 := by
      calc
        9 * (11250 * (radical n) ^ 8) = 2 * (225 ^ 2 * (radical n) ^ 4) * (radical n) ^ 4 := by ring
        _ ≤ 2 * (P.p ^ 2 * n ^ 2) * (radical n) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h225_sq)
        _ = (2 * P.p ^ 2 * (radical n) ^ 4) * n ^ 2 := by ring
        _ < (9 * n ^ 3) * n ^ 2 := Nat.mul_lt_mul_of_pos_right hp2_rad4 (pow_pos hperf.2 2)
        _ = 9 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul9
  · have he1_t : e_t = 1 := by omega
    have h2curr_t2 : 2 * curr < 3 * t ^ 2 := by simpa only [he1_t, mul_one] using h2curr_lt
    by_cases ht_eq_q : t = q
    · -- Branch (b): t = q => contradiction
      exfalso
      have hcurr_dvd_quad : curr ∣ q ^ 2 + q + 1 := by
        rwa [ht_eq_q, he1_t, mul_one, sigma_one_prime_sq_rrt2 hq_prime] at hcurr_dvd_σt
      have hcurr_prime : curr.Prime := hL_prime curr List.mem_cons_self
      have hcurr_nep : curr ≠ P.p := fun h ↦
        (omega_and_radical_eq_of_params n P).2.1 (h ▸ hcurr_mem)
      have hp_curr_dvd : P.p * curr ∣ q ^ 2 + q + 1 :=
        ((Nat.coprime_primes P.hp_prime hcurr_prime).mpr hcurr_nep.symm).mul_dvd_of_dvd_of_dvd
          hp_dvd_quad hcurr_dvd_quad
      have hp_curr_le : P.p * curr ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_curr_dvd
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      have h15q2 : 15 * q ^ 2 < 6 * (q ^ 2 + q + 1) := by
        have hcurr_pos : 0 < curr := hcurr_prime.pos
        have h5_6 : 5 * (P.p + 1) ≤ 6 * P.p := by omega
        calc
          15 * q ^ 2 = 5 * (3 * q ^ 2) := by ring
          _ < 5 * (2 * L.prod * curr) := Nat.mul_lt_mul_of_pos_left h_tel (by decide)
          _ = (5 * (2 * L.prod)) * curr := by ring
          _ ≤ (5 * (P.p + 1)) * curr :=
              Nat.mul_le_mul_right curr (Nat.mul_le_mul_left 5 h2L_le)
          _ ≤ (6 * P.p) * curr := Nat.mul_le_mul_right curr h5_6
          _ = 6 * (P.p * curr) := by ring
          _ ≤ 6 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 6 hp_curr_le
      have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
      omega
    · by_cases ht_mem_L : t ∈ L
      · -- Branch (c): t ∈ prev => 284765625 * rad(n)^8 < n^5
        have ht_prev : t ∈ prev := by
          rcases List.mem_cons.mp ht_mem_L with rfl | ht_p
          · exact absurd rfl ht_ne_curr
          · exact ht_p
        have hprev_ne : prev ≠ [] := List.ne_nil_of_mem ht_prev
        have hcurr_dvd_t : curr ∣ σ 1 (t ^ 2) := by
          simpa only [he1_t, mul_one] using hcurr_dvd_σt
        have hq2_lt_2L : q ^ 2 < 2 * L.prod :=
          chainPred_cycle_bound_rrt2 hodd hperf P hq_prime prev hprev_ne hL_nd hL_pair
            hL_neq hL_chain t ht_prev hcurr_dvd_t
        have hq4p : q ^ 4 * P.p < 4 * P.m ^ 2 := by
          calc
            q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
            _ < (q ^ 2 * P.p) * (2 * L.prod) :=
                Nat.mul_lt_mul_of_pos_left hq2_lt_2L
                  (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
            _ = 2 * (q ^ 2 * L.prod * P.p) := by ring
            _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h_lin (by decide)
            _ = 4 * P.m ^ 2 := by ring
        have hp3 : P.p ^ 3 < 9 * P.m ^ 2 := by
          have hmul : 4 * P.p ^ 3 < 4 * (9 * P.m ^ 2) := by
            calc
              4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 9 * (q ^ 4 * P.p) := by ring
              _ < 9 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
              _ = 4 * (9 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp4 : 1 * P.p ^ 4 < 9 * n := by
          calc
            1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
            _ < (9 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
            _ = 9 * (P.p * P.m ^ 2) := by ring
            _ = 9 * n := by rw [← hn1]
        have h284 := c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt2 284765625 hperf.2 h225 (by norm_num) hp4
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 11250 ≤ 284765625)) h284
      · -- t ∉ L ∧ t ≠ q
        have hq2_Lt2 : q ^ 2 < L.prod * t ^ 2 := by
          have hmul : 3 * q ^ 2 < 3 * (L.prod * t ^ 2) := by
            calc
              3 * q ^ 2 < L.prod * (2 * curr) := by
                  rw [show L.prod * (2 * curr) = 2 * L.prod * curr by ring]; exact h_tel
              _ < L.prod * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2curr_t2 hL_pos
              _ = 3 * (L.prod * t ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        by_cases ht2_h : t ^ 2 ∣ P.s * P.v ^ 2
        · -- Branch (d): t^2 ∣ h => contradiction
          exfalso
          have hcop_Lt : Nat.Coprime L.prod (t ^ 2) := by
            refine (Nat.coprime_list_prod_left_iff.mpr fun x hx ↦ ?_).pow_right 2
            exact (Nat.coprime_primes (hL_prime x hx) ht_prime).mpr (fun heq ↦ ht_mem_L (heq ▸ hx))
          have hLt2_h : L.prod * t ^ 2 ∣ P.s * P.v ^ 2 :=
            hcop_Lt.mul_dvd_of_dvd_of_dvd hL_dvd_h ht2_h
          have hle : 2 * (L.prod * t ^ 2) ≤ q ^ 2 + q + 2 := by
            have := Nat.le_of_dvd hh_pos hLt2_h; omega
          have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
          omega
        · by_cases ht_h : t ∣ P.s * P.v ^ 2
          · -- Recursive step: t ∣ h ∧ ¬(t^2 ∣ h) => descend on (t :: L)
            have hnew_nd : (t :: L).Nodup := List.nodup_cons.mpr ⟨ht_mem_L, hL_nd⟩
            have hnew_mem : ∀ x ∈ t :: L, x ∈ P.m.primeFactors := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL
              · exact ht_mem
              · exact hL_mem x hxL
            have hnew_exp : ∀ x ∈ t :: L, P.m.factorization x = 1 := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL
              · exact he1_t
              · exact hL_exp x hxL
            have hnew_neq : ∀ x ∈ t :: L, x ≠ q := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL
              · exact ht_eq_q
              · exact hL_neq x hxL
            have hnew_h : ∀ x ∈ t :: L, x ∣ P.s * P.v ^ 2 := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL
              · exact ht_h
              · exact hL_h x hxL
            have hnew_nh2 : ∀ x ∈ t :: L, ¬ (x ^ 2 ∣ P.s * P.v ^ 2) := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxL
              · exact ht2_h
              · exact hL_nh2 x hxL
            have hnew_chain : ChainPred q (t :: L) := by
              have hcurr_dvd_t : curr ∣ σ 1 (t ^ 2) := by
                simpa only [he1_t, mul_one] using hcurr_dvd_σt
              exact ⟨hcurr_dvd_t, hL_chain⟩
            exact c1_chain_descent_rrt2 hodd hperf P hα1 hq_mem he1 hp_dvd_σq h2p_lt
              hq_ndvd_h hq5 t L hnew_nd hnew_mem hnew_exp hnew_neq hnew_h hnew_nh2 hnew_chain
          · -- Branch (e): ¬(t ∣ h) => 569531250 * rad(n)^8 < n^5
            have hcop_Lt : Nat.Coprime (q * L.prod) t := by
              refine Nat.Coprime.mul_left ((Nat.coprime_primes hq_prime ht_prime).mpr (Ne.symm ht_eq_q)) ?_
              exact Nat.coprime_list_prod_left_iff.mpr fun x hx ↦
                (Nat.coprime_primes (hL_prime x hx) ht_prime).mpr (fun heq ↦ ht_mem_L (heq ▸ hx))
            have hqLt_dvd : q * L.prod * t ∣ P.m :=
              hcop_Lt.mul_dvd_of_dvd_of_dvd hqL_dvd (Nat.dvd_of_mem_primeFactors ht_mem)
            set c₁ : ℕ := P.m / (q * L.prod * t)
            have hm_fac1 : P.m = q * L.prod * t * c₁ := (Nat.mul_div_cancel' hqLt_dvd).symm
            have hc₁_pos : 0 < c₁ := by
              rcases Nat.eq_zero_or_pos c₁ with h0 | hp
              · rw [h0, mul_zero] at hm_fac1; omega
              · exact hp
            have hh_not : P.s * P.v ^ 2 ∣ L.prod * c₁ ^ 2 := by
              have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (L.prod ^ 2 * c₁ ^ 2)) := by
                have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (L.prod ^ 2 * c₁ ^ 2)) := by rw [hm_fac1]; ring
                rw [← this, hm2_eq]; exact dvd_mul_right _ _
              have hnoq :=
                ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left
                  hh_m2
              have hnot :=
                ((ht_prime.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
              exact dvd_list_prod_mul_of_sq_dvd_rrt2 L hL_nd
                (fun x hx ↦ ⟨hL_prime x hx, hL_nh2 x hx⟩) hnot
            have hh_le : P.s * P.v ^ 2 ≤ L.prod * c₁ ^ 2 :=
              Nat.le_of_dvd (Nat.mul_pos hL_pos (pow_pos hc₁_pos 2)) hh_not
            have hlin1 : q ^ 2 * L.prod * t ^ 2 * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * L.prod * t ^ 2 :=
                Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hL_pos) (pow_pos ht_prime.pos 2)
              calc
                q ^ 2 * L.prod * t ^ 2 * P.p < q ^ 2 * L.prod * t ^ 2 * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * L.prod * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * L.prod * t ^ 2 * (L.prod * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * L.prod * t * c₁) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac1]
            have hq4p : q ^ 4 * P.p < 2 * P.m ^ 2 := by
              calc
                q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
                _ < (q ^ 2 * P.p) * (L.prod * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq2_Lt2
                      (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
                _ = q ^ 2 * L.prod * t ^ 2 * P.p := by ring
                _ < 2 * P.m ^ 2 := hlin1
            have h2p3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 := by
              have hmul : 2 * (2 * P.p ^ 3) < 2 * (9 * P.m ^ 2) := by
                calc
                  2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
                  _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
                  _ = 9 * (q ^ 4 * P.p) := by ring
                  _ < 9 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
                  _ = 2 * (9 * P.m ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have h2p4 : 2 * P.p ^ 4 < 9 * n := by
              calc
                2 * P.p ^ 4 = (2 * P.p ^ 3) * P.p := by ring
                _ < (9 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p3 P.hp_prime.pos
                _ = 9 * (P.p * P.m ^ 2) := by ring
                _ = 9 * n := by rw [← hn1]
            have h569 := c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt2 569531250 hperf.2 h225 (by norm_num) h2p4
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 11250 ≤ 569531250)) h569
termination_by P.m.primeFactors.card - (prev.length + 1)
decreasing_by
  have hsub : (t :: curr :: prev).toFinset ⊆ P.m.primeFactors := by
    intro x hx
    exact hnew_mem x (List.mem_toFinset.mp hx)
  have hcard : (t :: curr :: prev).length ≤ P.m.primeFactors.card := by
    calc
      (t :: curr :: prev).length = (t :: curr :: prev).toFinset.card :=
          (List.toFinset_card_of_nodup hnew_nd).symm
      _ ≤ P.m.primeFactors.card := Finset.card_le_card hsub
  simp only [List.length_cons] at hcard ⊢
  omega

/-- **[Bloc 1 — Cas C1 complet (100 % `ℕ`, zéro `N_MIN`)]** :
Fermeture complète de la descente cyclotomique C1 de Klurman (`v_q(m) = 1`, `q ∤ s * v^2`,
`r ≠ q`, `v_r(m) = 1`, `q ^ 2 ∣ r ^ 2 + r + 1`) à profondeur arbitraire :
`11250 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_five_eighths_of_case_C1
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_dvd : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    11250 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt2 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt2 P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt2 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt2 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt2 hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := h
      _ = 9 * q ^ 4 := by ring
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt2 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
    rwa [hf1, mul_one, sigma_one_prime_sq_rrt2 hr_prime] at hq2_dvd
  have hq_ne3 : q ≠ 3 := fun hq3 ↦
    not_nine_dvd_quad_rrt2 r (by simpa only [hq3, show 3 ^ 2 = 9 by decide] using hq2_quad)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3q2_lt : 3 * q ^ 2 < 2 * r ^ 2 :=
    (three_mul_sq_le_quad_of_sq_dvd_rrt2 hr_odd hr3 hq2_quad).2
  by_cases hr2_h : r ^ 2 ∣ P.s * P.v ^ 2
  · exfalso
    have hle : 2 * r ^ 2 ≤ q ^ 2 + q + 2 := by
      have := Nat.le_of_dvd hh_pos hr2_h; omega
    have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    omega
  · by_cases hr_h : r ∣ P.s * P.v ^ 2
    · exact c1_chain_descent_rrt2 hodd hperf P hα1 hq_mem he1 hp_dvd_σq h2p_lt hq_ndvd_h hq5
        r [] (List.nodup_singleton r)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_mem)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hf1)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_neq)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr_h)
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr2_h)
        (by simpa only [ChainPred, hf1, mul_one] using hq2_dvd)
    · -- Depth 0, ¬(r ∣ h) => P.p^4 < 3 * n => 854296875 * rad(n)^8 < n^5
      have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
      have hqr_dvd : q * r ∣ P.m := hcop_qr.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
      set c₀ : ℕ := P.m / (q * r)
      have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd).symm
      have hc₀_pos : 0 < c₀ := by
        rcases Nat.eq_zero_or_pos c₀ with h0 | hp
        · rw [h0, mul_zero] at hm_fac; omega
        · exact hp
      have hh_dvd_c : P.s * P.v ^ 2 ∣ c₀ ^ 2 := by
        have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        have hnoq :=
          ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
        exact ((hr_prime.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
      have hh_le : P.s * P.v ^ 2 ≤ c₀ ^ 2 := Nat.le_of_dvd (pow_pos hc₀_pos 2) hh_dvd_c
      have hlin : q ^ 2 * r ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr_prime.pos 2)
        calc
          q ^ 2 * r ^ 2 * P.p < q ^ 2 * r ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r ^ 2 * c₀ ^ 2 := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have h3q4p : 3 * q ^ 4 * P.p < 4 * P.m ^ 2 := by
        calc
          3 * q ^ 4 * P.p = (q ^ 2 * P.p) * (3 * q ^ 2) := by ring
          _ < (q ^ 2 * P.p) * (2 * r ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h3q2_lt (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 2 * (q ^ 2 * r ^ 2 * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 4 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 3 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (3 * P.m ^ 2) := by
          calc
            4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 3 * (3 * q ^ 4 * P.p) := by ring
            _ < 3 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3q4p (by decide)
            _ = 4 * (3 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 3 * n := by
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (3 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 3 * (P.p * P.m ^ 2) := by ring
          _ = 3 * n := by rw [← hn1]
      have h854 := c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt2 854296875 hperf.2 h225 (by norm_num) hp4
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 11250 ≤ 854296875)) h854

/-! ### Bloc 2 — Théorème global `5 / 8` et extension à tous les nombres parfaits -/

/-- **[Bloc 2 — Théorème phare inconditionnel (100 % `ℕ`, zéro `N_MIN` en C1)]** :
Tout nombre parfait impair vérifie **`(radical n) ^ 8 < n ^ 5`**
(soit `rad(n) < n ^ (5 / 8) = n ^ 0.625`, amélioration inconditionnelle de `rad(n) ^ 62 < n ^ 39`). -/
theorem odd_perfect_radical_pow_eight_lt_pow_five
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 8 < n ^ 5 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_rrt2 P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt2 P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · exact odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
        (Or.inl he2)
    · have he1 : P.m.factorization q = 1 := by omega
      by_cases hqh : q ∣ P.s * P.v ^ 2
      · exact False.elim (q_dvd_h_contra_rrt2 hodd P hα1 hq_mem he1 hp_dvd_σq hqh)
      · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 :=
          pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
        have hq2_dvd_d : q ^ 2 ∣ P.index :=
          ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ hq2_dvd_m2)
        have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
          rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
        have hσm_prod :
            σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
            Nat.primeFactors_pow P.m (by decide)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
        have hσm_split :
            σ 1 (P.m ^ 2) =
              σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [hσm_prod, ← Finset.mul_prod_erase P.m.primeFactors
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
        have hq2_rest :
            q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) :=
          ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left
            (hσm_split ▸ hq2_dvd_σm)
        rcases prime_sq_dvd_finset_prod_rrt2 (P.m.primeFactors.erase q)
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_rest with
          ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
        · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
          have hf_ge1 : 1 ≤ P.m.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
          by_cases hf2 : 2 ≤ P.m.factorization r
          · exact odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
              (Or.inr ⟨he1, r, hr_mem, hr_neq, hf2, dvd_trans (dvd_pow_self q (by decide)) hq2_r⟩)
          · have hC1 := odd_perfect_radical_five_eighths_of_case_C1 n hodd hperf P hα1 hq_mem he1
              hp_dvd_σq h2p_lt hqh hr_mem hr_neq (by omega) hq2_r
            exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hC1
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
          · exact odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
              (Or.inr ⟨he1, r₁, hr₁_mem, hr₁_neq, hf₁2, hq_r₁⟩)
          · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
            · exact odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
                (Or.inr ⟨he1, r₂, hr₂_mem, hr₂_neq, hf₂2, hq_r₂⟩)
            · have hf₁1 : P.m.factorization r₁ = 1 := by omega
              have hf₂1 : P.m.factorization r₂ = 1 := by omega
              have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
                rwa [hf₁1, mul_one, sigma_one_prime_sq_rrt2 hr₁_prime] at hq_r₁
              have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
                rwa [hf₂1, mul_one, sigma_one_prime_sq_rrt2 hr₂_prime] at hq_r₂
              rcases lt_or_gt_of_ne hne12 with hlt | hgt
              · exact odd_perfect_radical_five_eighths_of_case_C2 n hodd hperf P hα1 hq_mem he1
                  hp_dvd_σq h2p_lt hqh hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
              · exact odd_perfect_radical_five_eighths_of_case_C2 n hodd hperf P hα1 hq_mem he1
                  hp_dvd_σq h2p_lt hqh hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
  · exact ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).2.2.2

private theorem even_perfect_decomp_rrt2 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧
      σ 1 M = M + 1 ∧ radical n ≤ 2 * M := by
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
  have hrad_le : radical n ≤ 2 * M := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    have h4 : radical n ≤ 2 * m := by
      rw [hn_eq]
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    rwa [hm_eq_M] at h4
  refine ⟨k, M, hk_ge1, rfl, ?_, ?_, hrad_le⟩
  · rwa [hm_eq_M] at hn_eq
  · rw [hm_eq_M, ht1] at hσm; exact hσm

/-- **[Bloc 2 — Extension à tous les nombres parfaits (pairs et impairs, 100 % `ℕ`)]** :
1. Tout nombre parfait `n` vérifie `(radical n) ^ 8 < 2 ^ 8 * n ^ 5` ;
2. Borne exacte optimale atteinte en `n = 6` : `(radical n) ^ 8 ≤ 216 * n ^ 5` ;
3. Tout parfait pair d'Euclide–Euler `2 ^ (k - 1) * (2 ^ k - 1)` avec `7 ≤ k` vérifie `(radical n) ^ 8 < n ^ 5` ;
4. Tout nombre parfait `n > 496` (pair ou impair) vérifie sans constante **`(radical n) ^ 8 < n ^ 5`**. -/
theorem perfect_radical_pow_eight_lt_all_perfect :
    (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 8 < 2 ^ 8 * n ^ 5) ∧
    (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 8 ≤ 216 * n ^ 5) ∧
    (∀ k : ℕ, 7 ≤ k → Nat.Prime (2 ^ k - 1) →
      (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (∀ n : ℕ, Nat.Perfect n → 496 < n → (radical n) ^ 8 < n ^ 5) := by
  have h216 : ∀ n : ℕ, Nat.Perfect n → (radical n) ^ 8 ≤ 216 * n ^ 5 := by
    intro n hperf
    rcases Nat.even_or_odd n with hev | hod
    · by_cases h19 : 19 ≤ n
      · have hrad2 : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
        have h4 := Nat.pow_lt_pow_left hrad2 (by decide : 4 ≠ 0)
        have hconst : 4096 ≤ 216 * n := by omega
        have hlt : (radical n) ^ 8 < 216 * n ^ 5 := by
          calc
            (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
            _ < (8 * n) ^ 4 := h4
            _ = 4096 * n ^ 4 := by ring
            _ ≤ (216 * n) * n ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = 216 * n ^ 5 := by ring
        exact hlt.le
      · have hpos : 0 < n := hperf.2
        have hlt19 : n < 19 := by omega
        have hev2 : n % 2 = 0 := by obtain ⟨t, rfl⟩ := hev; omega
        have hperf_eq : σ 1 n = 2 * n := by
          rw [ArithmeticFunction.sigma_one_apply]
          have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
          have hpp := hperf.1
          omega
        have hn6 : n = 6 := by
          interval_cases n <;> first
            | rfl
            | omega
            | (exfalso; revert hperf_eq; decide)
        subst hn6
        have hrad6 : radical 6 = 6 := by
          unfold radical
          have hpf : (6 : ℕ).primeFactors = {2, 3} := by
            rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
              Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
            decide
          rw [hpf]; decide
        rw [hrad6]
        decide
    · exact (odd_perfect_radical_pow_eight_lt_pow_five n hod hperf).le.trans
        (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨?_, h216, ?_, ?_⟩
  · intro n hperf
    have hle := h216 n hperf
    have hlt : 216 * n ^ 5 < 2 ^ 8 * n ^ 5 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hperf.2 5)
    exact lt_of_le_of_lt hle hlt
  · intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_gt2 : 2 < M := by
      have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      dsimp only [M]; omega
    have hM_ne2 : M ≠ 2 := by omega
    have hrad_eq : radical (2 ^ (k - 1) * M) = 2 * M := by
      unfold radical
      rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hM_prime.ne_zero,
        Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM_prime.primeFactors,
        Finset.prod_union (by
          simp only [Finset.disjoint_singleton]
          exact hM_ne2.symm),
        Finset.prod_singleton, Finset.prod_singleton]
    rw [hrad_eq]
    have hM_lt : M < 2 ^ k := by dsimp only [M]; omega
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm k 3] at h
    have hexp_le : 8 + 3 * k ≤ 5 * (k - 1) := by omega
    calc
      (2 * M) ^ 8 = (2 ^ 8 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 8 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity))
            (pow_pos hM_prime.pos 5)
      _ = 2 ^ (8 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 5]
  · intro n hperf h496
    rcases Nat.even_or_odd n with hev | hod
    · obtain ⟨k, M, hk1, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_rrt2 n hev hperf
      by_cases hk4 : k ≤ 4
      · exfalso
        have h2k : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk4
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 496 := by
          calc
            n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 4 * (2 ^ 5 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 496 := by decide
        omega
      · by_cases hk5 : k = 5
        · exfalso
          have hM63 : M = 63 := by rw [hM_eq, hk5]; decide
          rw [hM63] at hσM
          have h104 : σ 1 63 = 104 := by decide
          omega
        · have hk6 : 6 ≤ k := by omega
          have hM_pos : 0 < M := by
            have : 2 ^ 7 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hM_lt : M < 2 ^ (k + 1) := by omega
          have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
            have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
            rwa [← pow_mul, mul_comm (k + 1) 3] at h
          have hexp_le : 8 + 3 * (k + 1) ≤ 5 * k := by omega
          calc
            (radical n) ^ 8 ≤ (2 * M) ^ 8 := Nat.pow_le_pow_left hrad_le 8
            _ = (2 ^ 8 * M ^ 3) * M ^ 5 := by ring
            _ < (2 ^ 8 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity))
                  (pow_pos hM_pos 5)
            _ = 2 ^ (8 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
            _ ≤ 2 ^ (5 * k) * M ^ 5 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
            _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
            _ = n ^ 5 := by rw [← hn_eq]
    · exact odd_perfect_radical_pow_eight_lt_pow_five n hod hperf

/-! ### Bloc 3 — Filtre anti-*spoof* `O(1)` sur `descartesSpoof` -/

/-- **[Bloc 3 — Filtre anti-*spoof* symbolique `O(1)` sur `descartesSpoof`]** :
Certifie par preuves factorisées (`a = 3003`, `b = 22021`, `7 * a < b`, `2 ^ 8 < 7 ^ 3`, zéro expansion géante)
que le produit des bases formelles `spoofFormalBaseProduct descartesSpoof` **viole** strictement
`(radical n) ^ 8 < n ^ 5` et `(radical n) ^ 8 < 2 ^ 8 * n ^ 5`, alors que le vrai
`radical (spoofValue descartesSpoof).natAbs` vérifie `radical N = 3480477` et `(radical N) ^ 8 < N ^ 5`. -/
theorem descartesSpoof_radical_regime_tight_v2_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (N ^ 5 < F ^ 8 ∧ 2 ^ 8 * N ^ 5 < F ^ 8) ∧
    (radical N = 3480477 ∧ (radical N) ^ 8 < N ^ 5) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by
    dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by
    dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have ha_pos : 0 < a := by dsimp only [a]; decide
  have hb_pos : 0 < b := by dsimp only [b]; decide
  have h7a_lt_b : 7 * a < b := by dsimp only [a, b]; decide
  have hviol_core : ∀ (A B cL cR : ℕ), 0 < cL → B < A → 2 * B - A ≤ A - B → A ≤ 2 * B →
      cR < cL * 7 ^ (A - B) → cR * N ^ B < cL * F ^ A := by
    intro A B cL cR hcL hBA hgap hA2B hc_lt
    have h7pow : (7 * a) ^ (A - B) < b ^ (A - B) := Nat.pow_lt_pow_left h7a_lt_b (by omega)
    have ha_le : a ^ (2 * B - A) ≤ a ^ (A - B) := Nat.pow_le_pow_right ha_pos hgap
    have hcore : cR * a ^ (2 * B - A) < cL * b ^ (A - B) := by
      calc
        cR * a ^ (2 * B - A) < (cL * 7 ^ (A - B)) * a ^ (2 * B - A) :=
            Nat.mul_lt_mul_of_pos_right hc_lt (pow_pos ha_pos _)
        _ ≤ (cL * 7 ^ (A - B)) * a ^ (A - B) := Nat.mul_le_mul_left _ ha_le
        _ = cL * (7 * a) ^ (A - B) := by rw [mul_pow, mul_assoc]
        _ < cL * b ^ (A - B) := Nat.mul_lt_mul_of_pos_left h7pow hcL
    have hL : cR * N ^ B = (a ^ A * b ^ B) * (cR * a ^ (2 * B - A)) := by
      rw [hN, mul_pow, mul_pow]
      have h1 : a ^ B * a ^ B = a ^ (2 * B) := by rw [← pow_add, show B + B = 2 * B by omega]
      have h2 : a ^ A * a ^ (2 * B - A) = a ^ (2 * B) := by rw [← pow_add, Nat.add_sub_of_le hA2B]
      calc
        cR * (a ^ B * (a ^ B * b ^ B)) = cR * ((a ^ B * a ^ B) * b ^ B) := by ring
        _ = cR * (a ^ (2 * B) * b ^ B) := by rw [h1]
        _ = cR * (a ^ A * a ^ (2 * B - A) * b ^ B) := by rw [← h2]
        _ = (a ^ A * b ^ B) * (cR * a ^ (2 * B - A)) := by ring
    have hR : cL * F ^ A = (a ^ A * b ^ B) * (cL * b ^ (A - B)) := by
      rw [hF, mul_pow]
      have h1 : b ^ B * b ^ (A - B) = b ^ A := by rw [← pow_add, Nat.add_sub_of_le hBA.le]
      calc
        cL * (a ^ A * b ^ A) = cL * (a ^ A * (b ^ B * b ^ (A - B))) := by rw [← h1]
        _ = (a ^ A * b ^ B) * (cL * b ^ (A - B)) := by ring
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hcore (Nat.mul_pos (pow_pos ha_pos A) (pow_pos hb_pos B))
  have h5_8 : N ^ 5 < F ^ 8 := by
    simpa only [one_mul] using
      hviol_core 8 5 1 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h5_8_256 : 2 ^ 8 * N ^ 5 < F ^ 8 := by
    simpa only [one_mul] using
      hviol_core 8 5 1 (2 ^ 8) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hradN : radical N = 3480477 := by
    have hN_fac : N = 3 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (19 ^ 2 * 61)))) := by
      rw [hN]; dsimp only [a, b]; norm_num
    unfold radical
    have hpf : N.primeFactors = {3, 7, 11, 13, 19, 61} := by
      rw [hN_fac,
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_pow 3 (by decide), Nat.primeFactors_pow 7 (by decide),
        Nat.primeFactors_pow 11 (by decide), Nat.primeFactors_pow 13 (by decide),
        Nat.primeFactors_pow 19 (by decide),
        Nat.prime_three.primeFactors,
        (by norm_num : Nat.Prime 7).primeFactors,
        (by norm_num : Nat.Prime 11).primeFactors,
        (by norm_num : Nat.Prime 13).primeFactors,
        (by norm_num : Nat.Prime 19).primeFactors,
        (by norm_num : Nat.Prime 61).primeFactors]
      decide
    rw [hpf]; decide
  have htrue8 : (radical N) ^ 8 < N ^ 5 := by
    rw [hradN]
    have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
    rw [hN_val]
    have hL : 3480477 ^ 8 < (35 * 10 ^ 5) ^ 8 := Nat.pow_lt_pow_left (by decide) (by decide)
    have hM : (35 * 10 ^ 5) ^ 8 < (19 * 10 ^ 10) ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 35 ^ 8 < 19 ^ 5 * 10 ^ 10 := by norm_num
      calc
        35 ^ 8 * 10 ^ (5 * 8) < (19 ^ 5 * 10 ^ 10) * 10 ^ 40 :=
            Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 19 ^ 5 * 10 ^ (10 * 5) := by ring
    have hR : (19 * 10 ^ 10) ^ 5 < 198585576189 ^ 5 := Nat.pow_lt_pow_left (by decide) (by decide)
    exact lt_trans (lt_trans hL hM) hR
  exact ⟨⟨h5_8, h5_8_256⟩, ⟨hradN, htrue8⟩⟩

end Strategy.Proofs
