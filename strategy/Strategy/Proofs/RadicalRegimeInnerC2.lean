module

public import Strategy.Proofs.RadicalRegimeOchemCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Inner Case `C2` (`11/18` Exponent with Preserved `K`-Powers)

Proves `odd_perfect_case_C2_eleven_eighteenths` cleanly from the standard axioms
(`[propext, Classical.choice, Quot.sound]`): for an odd perfect number `n = p * m^2` with `p ∣ σ(q^2)` (`e_q = 1`),
`q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1` (`r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`), we have one of:
- `(m / rad(m))^2 * rad(n)^2 ≤ 97 * n`,
- `(m / rad(m))^18 * rad(n)^18 < 511 * n^11`,
- `1675 * (m / rad(m))^10 * rad(n)^18 < n^11`,
- `2 * 10^37 * rad(n)^92 < n^55`.

Architecture:
- **Block 1**: Local arithmetic, divisibility, and `K`-conversion helpers.
- **Block 2 (`C2-A`)**: `¬ (r₂ ∣ h)` ⇒ `K^18 * rad(n)^18 < 511 * n^11`.
- **Block 3 (`C2-B`)**: `r₂ ∥ h ∧ r₁ ∣ h` ⇒ `K^18 * rad(n)^18 < 511 * n^11` or `2 * 10^37 * rad^92 < n^55`.
- **Block 4 (`C2-C`)**: `r₂ ∥ h ∧ ¬ (r₁ ∣ h)` via the Maximal `Φ₃`-Chain Theorem.
- **Block 5**: Master assembly `odd_perfect_case_C2_eleven_eighteenths`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Local Arithmetic, Divisibility, and `K`-Conversion Helpers -/

private theorem sigma_one_prime_sq_c2 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_c2 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_c2 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_c2 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem two_mul_quad_lt_three_sq_c2 {r : ℕ} (hr : r.Prime) (hodd : Odd r) :
    2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := by
  rw [← sigma_one_prime_sq_c2 hr]
  exact two_mul_sigma_prime_pow_lt_three_mul_c2 hr hodd 2

private theorem prime_mod3_eq_one_of_dvd_quad_c2 {a b : ℕ} (ha : a.Prime) (ha3 : a ≠ 3)
    (hdvd : a ∣ b ^ 2 + b + 1) : a % 3 = 1 := by
  have hne0 : a % 3 ≠ 0 := fun h0 ↦
    ha3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hne2 : a % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two_v4 ha h2 b hdvd
  omega

private theorem three_dvd_quad_of_mod3_eq_one_c2 {r : ℕ} (hr1 : r % 3 = 1) :
    3 ∣ r ^ 2 + r + 1 := by
  have hmod : (r ^ 2 + r + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq, Nat.mul_mod, hr1]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem two_mul_lt_sq_of_mod3_c2 {r d : ℕ} (hr : r.Prime) (hodd : Odd r) (hr1 : r % 3 = 1)
    (hd : d ∣ r ^ 2 + r + 1) (hcop : Nat.Coprime 3 d) : 2 * d < r ^ 2 := by
  have h3d : 3 * d ∣ r ^ 2 + r + 1 := hcop.mul_dvd_of_dvd_of_dvd (three_dvd_quad_of_mod3_eq_one_c2 hr1) hd
  have hle : 3 * d ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by omega) h3d
  have h2 : 2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := two_mul_quad_lt_three_sq_c2 hr hodd
  omega

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_c2 {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    rw [hh']
    exact mul_dvd_mul_left r ((hr.coprime_iff_not_dvd.mpr hnot').symm.dvd_of_dvd_mul_left hdvd')
  · exact dvd_mul_of_dvd_right (((hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2).dvd_of_dvd_mul_left hdvd) r

private theorem prime_dvd_of_sq_dvd_mul_c2 {r A B : ℕ} (hr : r.Prime)
    (hdvd : r ^ 2 ∣ A * B) (hnot : ¬ (r ^ 2 ∣ A)) : r ∣ B := by
  by_cases hrA : r ∣ A
  · obtain ⟨w, hw⟩ := hrA
    have hnw : ¬ (r ∣ w) := fun h ↦ hnot (by rw [sq, hw]; exact mul_dvd_mul_left r h)
    have h1 : r * r ∣ r * (w * B) := by rw [← sq, ← mul_assoc, ← hw]; exact hdvd
    exact (hr.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr.pos).mp h1)
  · have h2 : r ^ 2 ∣ B := ((hr.coprime_iff_not_dvd.mpr hrA).pow_left 2).dvd_of_dvd_mul_left hdvd
    exact dvd_trans (dvd_pow_self r (by decide)) h2

private theorem prime_dvd_quad_pair_bounds_c2 {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q ≤ r₁ + r₂ + 1 ∧ q < 2 * r₂ := by
  set δ : ℕ := r₂ - r₁
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hlt.le).symm
  have hδ_pos : 0 < δ := by omega
  have hδ_ge2 : 2 ≤ δ := by have := Nat.odd_iff.mp h1; have := Nat.odd_iff.mp h2; omega
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by rw [hr₂_eq]; ring
  have hq_mul : q ∣ δ * (r₁ + r₂ + 1) := (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  have hq_le : q ≤ r₁ + r₂ + 1 := by
    rcases hq.dvd_mul.mp hq_mul with hqδ | hqsum
    · have := Nat.le_of_dvd hδ_pos hqδ; omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

private theorem prime_dvd_finset_prod_c2 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem q_dvd_h_contra_c2 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hk_pos : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hq_dvd_p1 : q ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hqh 2
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hid : k * (P.p + 1) = q * (q + 1) + (k + 1) := by
      calc k * (P.p + 1) = P.p * k + k := by ring
        _ = (q ^ 2 + q + 1) + k := by rw [← hk]
        _ = q * (q + 1) + (k + 1) := by ring
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp
      (hid ▸ dvd_mul_of_dvd_right hq_dvd_p1 k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k)
      (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have h2q_le_p1 : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh; omega
  have hprod : (2 * q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : (2 * q - 1) * (2 * q - 1) + 4 * q = 4 * q ^ 2 + 1 := by
    zify [show 1 ≤ 2 * q by omega]; ring
  have hq2_ge : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
  omega

private theorem sigma_coprime_dvd_m_sq_lt_two_mul_c2 {n M : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hM_dvd : M ∣ P.m) (hcop : Nat.Coprime M (P.m / M)) :
    σ 1 (M ^ 2) < 2 * M ^ 2 := by
  obtain ⟨_, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set C : ℕ := P.m / M
  have hm_eq : M * C = P.m := Nat.mul_div_cancel' hM_dvd
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_eq; have := m_pos_oc P; omega
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M ^ 2) * σ 1 (C ^ 2) := by
    rw [← hm_eq, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hC2_le : C ^ 2 ≤ σ 1 (C ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hC_pos 2).ne'⟩)
  have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm_eq, hm2_eq]; ring
    have hpos : 0 < σ 1 (P.m ^ 2) := by
      rw [hσm_eq]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
    exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
  have hmul : C ^ 2 * σ 1 (M ^ 2) < C ^ 2 * (2 * M ^ 2) := by
    calc C ^ 2 * σ 1 (M ^ 2) = σ 1 (M ^ 2) * C ^ 2 := by ring
      _ ≤ σ 1 (M ^ 2) * σ 1 (C ^ 2) := Nat.mul_le_mul_left _ hC2_le
      _ = σ 1 (P.m ^ 2) := hσ_mul.symm
      _ < 2 * P.m ^ 2 := hσm_lt
      _ = C ^ 2 * (2 * M ^ 2) := by rw [← hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem exists_prime_dvd_sigma_of_dvd_index_c2 {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]; exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * P.m.factorization r)) *
        ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_m_prod_c2 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    (coprime_prime_sigma_one_prime_pow hr_prime _).dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_c2 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem pow_pred_mul_radical_le_c2 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem brauer_three_mul_r_rad_le_c2 {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2) :
    3 * r * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set K : ℕ := P.m / radical P.m
  have hm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hrad_fact : ∀ t : ℕ, (radical P.m).factorization t = if t ∈ P.m.primeFactors then 1 else 0 := by
    intro t; unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization t =
        ∑ p ∈ P.m.primeFactors, if t = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ t ∈ P.m.primeFactors, P.m.factorization t = K.factorization t + 1 := fun t ht ↦ by
    rw [← hm_eq, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fact t]
    simp only [ht, ↓reduceIte]
  have hr_dvd_K : r ∣ K := by
    have hKr : K.factorization r = 1 := by have := hfact r hr_mem; omega
    exact (hr_p.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hr_dvd_K
  have hK_dvd_n : K ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := odd_of_dvd_odd_oc hodd (dvd_trans ⟨r, by rw [ht, mul_comm]⟩ hK_dvd_n)
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hK_eq_r : K = r := by rw [ht, h1, mul_one]
    have hrest : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := fun s hs hne ↦ by
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hKs : K.factorization s = 0 := by
        rw [hK_eq_r, Nat.factorization_eq_zero_iff]; right; left
        intro hdvd; exact hne ((Nat.prime_dvd_prime_iff_eq hs_p hr_p).mp hdvd)
      rw [hfact s hs, hKs, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hr_mem hf2 hrest
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3r_le : 3 * r ≤ K := by rw [ht, mul_comm r t]; exact Nat.mul_le_mul_right r ht3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc 3 * r * radical n = P.p * (3 * r * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (K * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3r_le)
    _ = P.p * P.m := by rw [hm_eq]

private theorem uniform_fiftyfour_lt_K_pow4_c2 {n r t : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ht_mem : t ∈ P.m.primeFactors) (het2 : 2 ≤ P.m.factorization t)
    (hr_dvd : r ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    54 * r < (P.m / radical P.m) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  have h2r : 2 * r < 3 * t ^ (2 * e) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_c2 ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_c2 ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_rad := brauer_three_mul_r_rad_le_c2 hodd hperf P ht_mem he2
      have h3t_K : 3 * t ≤ K := by
        have hmul : (P.p * radical P.m) * (3 * t) ≤ (P.p * radical P.m) * K := by
          calc (P.p * radical P.m) * (3 * t) = 3 * t * radical n := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := h3t_rad
            _ = P.p * (K * radical P.m) := by rw [hK_eq]
            _ = (P.p * radical P.m) * K := by ring
        exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
      calc 81 * t ^ (2 * e) = (3 * t) ^ 4 := by rw [he2]; ring
        _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t_K 4
    · by_cases he3 : e = 3
      · have h3t2_rad := (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem he3).2
        have h3t2_K : 3 * t ^ 2 ≤ K := by
          have hmul : (P.p * radical P.m) * (3 * t ^ 2) ≤ (P.p * radical P.m) * K := by
            calc (P.p * radical P.m) * (3 * t ^ 2) = 3 * t ^ 2 * radical n := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := h3t2_rad
              _ = P.p * (K * radical P.m) := by rw [hK_eq]
              _ = (P.p * radical P.m) * K := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
        calc 81 * t ^ (2 * e) = 81 * t ^ 6 := by rw [he3]
          _ ≤ 81 * t ^ 8 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right ht_p.pos (by decide))
          _ = (3 * t ^ 2) ^ 4 := by ring
          _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t2_K 4
      · have he4 : 4 ≤ e := by omega
        have ht_K : t ^ (e - 1) ≤ K := by
          have h1 : t ^ (e - 1) * radical P.m ≤ K * radical P.m := by
            rw [hK_eq]; exact pow_pred_mul_radical_le_c2 hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

/-- Conversion from `C₀ * P.p ^ 9 < D₀ * n ^ 2` (`D₀ ≤ 511 * C₀`) to `K^18 * rad(n)^18 < 511 * n^11`. -/
private theorem rad18_of_p9_c2 {n C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hD : D₀ ≤ 511 * C₀)
    (hineq : C₀ * P.p ^ 9 < D₀ * n ^ 2) :
    (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := by
  have hK2 := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).2
  have hmul : C₀ * ((P.m / radical P.m) ^ 18 * (radical n) ^ 18) < C₀ * (511 * n ^ 11) := by
    calc C₀ * ((P.m / radical P.m) ^ 18 * (radical n) ^ 18)
        = C₀ * ((P.m / radical P.m) ^ 2 * (radical n) ^ 2) ^ 9 := by ring
      _ = C₀ * (P.p * n) ^ 9 := by rw [hK2]
      _ = (C₀ * P.p ^ 9) * n ^ 9 := by ring
      _ < (D₀ * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hperf.2 9)
      _ = D₀ * n ^ 11 := by ring
      _ ≤ (511 * C₀) * n ^ 11 := Nat.mul_le_mul_right _ hD
      _ = C₀ * (511 * n ^ 11) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Conversion from `C₀ * P.p ^ 27 < D₀ * n ^ 6` (`D₀ ≤ 511^3 * C₀`) to `K^18 * rad(n)^18 < 511 * n^11`. -/
private theorem rad18_of_p27_c2 {n C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hD : D₀ ≤ 511 ^ 3 * C₀)
    (hineq : C₀ * P.p ^ 27 < D₀ * n ^ 6) :
    (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := by
  have hp9 : P.p ^ 9 < 511 * n ^ 2 := by
    have hmul : C₀ * (P.p ^ 9) ^ 3 < C₀ * (511 * n ^ 2) ^ 3 := by
      calc C₀ * (P.p ^ 9) ^ 3 = C₀ * P.p ^ 27 := by ring
        _ < D₀ * n ^ 6 := hineq
        _ ≤ (511 ^ 3 * C₀) * n ^ 6 := Nat.mul_le_mul_right _ hD
        _ = C₀ * (511 * n ^ 2) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)
  exact rad18_of_p9_c2 hodd hperf P hα1 (C₀ := 1) (D₀ := 511) (by decide)
    (by simpa only [one_mul] using hp9)

/-! ### Block 2 (`C2-A`) — Outer Branch `¬ (r₂ ∣ h)` -/

private theorem c2_r2_ndvd_h_11_18
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hp101 : 101 ≤ P.p) (hq19 : 19 ≤ q) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hp_dvd_σq
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd1))
      (two_mul_quad_lt_three_sq_c2 hr₁_p hr₁_odd)
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_p hr₂_p).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_p hr₂_p).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_p.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_p.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_p.coprime_iff_not_dvd.mpr hnr2)
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hc0_dvd : c₀ ∣ P.m := ⟨q * r₁ * r₂, by rw [hm_fac, mul_comm]⟩
    have hdiv : P.m / c₀ = q * r₁ * r₂ := by rw [hm_fac, Nat.mul_div_cancel _ hc₀_pos]
    exact sigma_coprime_dvd_m_sq_lt_two_mul_c2 P hα1 hc0_dvd (by rw [hdiv]; exact hcop_c0.symm)
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_c0.pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₂.mul_left hcop_r₁r₂).pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_qr₁.pow 2 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_c2 hq_p, hk]; ring
  have hr2sq_dvd : r₂ ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hr2sq_idx : r₂ ^ 2 ∣ P.index :=
      ((hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left
        (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2)
    have h1 : r₂ ^ 2 ∣ σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) =
          k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring, ← hidx_eq]
      exact hr2sq_idx
    exact ((coprime_prime_sigma_one_prime_pow hr₂_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos; have hR2pos := hr₂_p.pos
  by_cases hr2_k : r₂ ∣ k
  · have hr2_le_k : r₂ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr2_k
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
      refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
      calc q * (2 * P.p) = (2 * P.p) * q := by ring
        _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
        _ = 4 * (P.p * r₂) := by ring
        _ ≤ 4 * (P.p * k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left P.p hr2_le_k)
        _ = 4 * (q ^ 2 + q + 1) := by rw [← hk]
        _ < 5 * q ^ 2 := by omega
        _ = q * (5 * q) := by ring
    have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
      have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
      exact ((hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
    have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        calc q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
          _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
        _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4 (by positivity)
        _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
        _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 8 * P.m ^ 2 := by ring
    have h2p6 : 2 * P.p ^ 6 < 625 * n := by
      have h4 := Nat.pow_lt_pow_left h2p_5q (by decide : 4 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := 8) ?_
      calc 8 * (2 * P.p ^ 6) = (2 * P.p) ^ 4 * P.p ^ 2 := by ring
        _ < (5 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
        _ = 625 * (q ^ 4 * P.p) * P.p := by ring
        _ < 625 * (8 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p (by decide)) P.hp_prime.pos
        _ = 8 * (625 * (P.p * P.m ^ 2)) := by ring
        _ = 8 * (625 * n) := by rw [← hn1]
    have hn_ge117 : 117 ≤ n := by
      have hq_le_m : 19 ≤ P.m := le_trans hq19 (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq_mem))
      calc 117 ≤ 101 * 19 ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp101 (Nat.pow_le_pow_left hq_le_m 2)
        _ = n := hn1.symm
    have hp9 : P.p ^ 9 < 511 * n ^ 2 := by
      have h3 := Nat.pow_lt_pow_left h2p6 (by decide : 3 ≠ 0)
      have hc : 625 ^ 3 ≤ 8 * 511 ^ 2 * 117 := by norm_num
      have hsq : 8 * (P.p ^ 9) ^ 2 < 8 * (511 * n ^ 2) ^ 2 := by
        calc 8 * (P.p ^ 9) ^ 2 = (2 * P.p ^ 6) ^ 3 := by ring
          _ < (625 * n) ^ 3 := h3
          _ = 625 ^ 3 * n ^ 3 := by ring
          _ ≤ (8 * 511 ^ 2 * 117) * n ^ 3 := Nat.mul_le_mul_right _ hc
          _ = 8 * 511 ^ 2 * (117 * n ^ 3) := by ring
          _ ≤ 8 * 511 ^ 2 * (n * n ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn_ge117)
          _ = 8 * (511 * n ^ 2) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hsq)
    exact rad18_of_p9_c2 hodd hperf P hα1 (C₀ := 1) (D₀ := 511) (by decide)
      (by simpa only [one_mul] using hp9)
  · have hr2sq_sc : r₂ ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) :=
      ((hr₂_p.coprime_iff_not_dvd.mpr hr2_k).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr2sq_dvd)
    have hσc0_pos : 0 < σ 1 (c₀ ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
    have hq7_lt : q ^ 7 < 48 * P.m ^ 2 := by
      by_cases hr2_r1 : r₂ ∣ σ 1 (r₁ ^ 2)
      · have hqr2_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
          Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_c2 hr₁_p ▸ hr2_r1))
        have hq_lt_r1 : q < r₁ := by
          have h1 : q * r₂ < (r₁ + 1) * r₂ := by
            have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
              calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
                _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
            calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr2_le
              _ = r₁ * r₁ + r₁ + 1 := by ring
              _ < r₁ * r₂ + r₂ := by omega
              _ = (r₁ + 1) * r₂ := by ring
          have := Nat.lt_of_mul_lt_mul_right h1; omega
        have hr2_sq_ndvd : ¬ (r₂ ^ 2 ∣ σ 1 (r₁ ^ 2)) := by
          intro hsq
          have hle := Nat.le_of_dvd (by omega)
            ((hcop_qr₂.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_c2 hr₁_p ▸ hsq))
          have : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          have : r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left r₂ hr₂_p.pos
          have : 2 * r₂ ^ 2 ≤ q * r₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hr2_c0 : r₂ ∣ σ 1 (c₀ ^ 2) := prime_dvd_of_sq_dvd_mul_c2 hr₂_p hr2sq_sc hr2_sq_ndvd
        have hr2_lt_2c0 : r₂ < 2 * c₀ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc0_pos hr2_c0) hσc0_lt
        have hq_lt_r2 : q < r₂ := lt_trans hq_lt_r1 hlt
        calc q ^ 7 = q ^ 2 * q ^ 2 * q ^ 3 := by ring
          _ < q ^ 2 * r₁ ^ 2 * r₂ ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq_lt_r1 (by decide)) (pow_pos hq_p.pos 2))
                (Nat.pow_lt_pow_left hq_lt_r2 (by decide))
          _ = (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ := by ring
          _ < (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_lt_2c0 (by positivity)
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
          _ ≤ 48 * P.m ^ 2 := Nat.mul_le_mul_right _ (by decide)
      · have hr2sq_c0 : r₂ ^ 2 ∣ σ 1 (c₀ ^ 2) :=
          ((hr₂_p.coprime_iff_not_dvd.mpr hr2_r1).pow_left 2).dvd_of_dvd_mul_left hr2sq_sc
        have hr2sq_lt : r₂ ^ 2 < 2 * c₀ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc0_pos hr2sq_c0) hσc0_lt
        have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
          calc q ^ 4 < (2 * r₂) ^ 4 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
            _ = 16 * r₂ ^ 4 := by ring
        refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
        calc 2 * q ^ 7 = q ^ 2 * (2 * q) * q ^ 4 := by ring
          _ < q ^ 2 * (3 * r₁ ^ 2) * (16 * r₂ ^ 4) :=
              Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2q_3r1 (pow_pos hq_p.pos 2)) hq4
          _ = 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ ^ 2 := by ring
          _ < 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2sq_lt (by positivity)
          _ = 2 * (48 * P.m ^ 2) := by rw [hm_fac]; ring
    have hp9 : 361 ^ 7 * P.p ^ 9 < (127 ^ 7 * 48 ^ 2) * n ^ 2 := by
      have h7 := Nat.pow_le_pow_left h361 7
      have hsq := Nat.pow_lt_pow_left hq7_lt (by decide : 2 ≠ 0)
      calc 361 ^ 7 * P.p ^ 9 = (361 * P.p) ^ 7 * P.p ^ 2 := by ring
        _ ≤ (127 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_le_mul_right _ h7
        _ = 127 ^ 7 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
        _ < 127 ^ 7 * (48 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by positivity)) (pow_pos P.hp_prime.pos 2)
        _ = (127 ^ 7 * 48 ^ 2) * (P.p * P.m ^ 2) ^ 2 := by ring
        _ = (127 ^ 7 * 48 ^ 2) * n ^ 2 := by rw [← hn1]
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9

/-! ### Block 3 (`C2-B`) — Inner Branch `r₂ ∥ h ∧ r₁ ∣ h` -/

private theorem c2_r2_par_h_r1_dvd_h_11_18
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hp101 : 101 ≤ P.p) (hq1 : q % 3 = 1) (hq19 : 19 ≤ q) (h3p_q : 3 * P.p ≤ q ^ 2 + q + 1)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (hr₁11 : 11 ≤ r₁) (hr₂_ne13 : r₂ ≠ 13)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_h : r₂ ∣ P.s * P.v ^ 2)
    (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)) (hr₁_h : r₁ ∣ P.s * P.v ^ 2) :
    ((P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11) ∨
    (2 * 10 ^ 37 * (radical n) ^ 92 < n ^ 55) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  obtain ⟨_, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos; have hR2pos := hr₂_p.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hp_dvd_σq
  have ⟨k, hk⟩ := hp_dvd_quad
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
  have hk3 : 3 ≤ k := Nat.le_of_mul_le_mul_right (by rw [← hk_eq]; exact h3p_q) hPpos
  have ⟨A₁, hA₁⟩ := hd1
  have hA₁_eq : r₁ ^ 2 + r₁ + 1 = A₁ * q := by rw [mul_comm]; exact hA₁
  have hr₁_p1 : r₁ ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr₁_h 2
  have h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3 :=
    modular_bridge_f1_mod3 hr₁_p (by omega) hq19 hk3 hk_eq hA₁_eq hr₁_p1
  have hr₁_sq_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2) := fun hr₁2_h ↦
    lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq_p hq1 hr₁_p (by omega) hk_eq hA₁_eq
      (by rw [hp1]; exact mul_dvd_mul_left 2 hr₁2_h)
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_p hr₂_p).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_p hr₂_p).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hh_dvd_r1r2 : P.s * P.v ^ 2 ∣ r₁ * r₂ * c₀ ^ 2 := by
    have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
    have h3 := dvd_prime_mul_of_dvd_prime_sq_mul_c2 hr₁_p h2 hr₁_sq_nh
    have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_c2 hr₂_p
      (by rwa [show r₁ * (r₂ ^ 2 * c₀ ^ 2) = r₂ ^ 2 * (r₁ * c₀ ^ 2) by ring] at h3) hr₂_sq_nh
    rwa [show r₂ * (r₁ * c₀ ^ 2) = r₁ * r₂ * c₀ ^ 2 by ring] at h4
  have hh_le_r1r2 : P.s * P.v ^ 2 ≤ r₁ * r₂ * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd_r1r2
  have hp2q2r1r2 : P.p ^ 2 * q ^ 2 * r₁ * r₂ < 2 * n := by
    calc P.p ^ 2 * q ^ 2 * r₁ * r₂ = P.p * (q ^ 2 * r₁ * r₂) * P.p := by ring
      _ < P.p * (q ^ 2 * r₁ * r₂) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
      _ = 2 * P.p * (q ^ 2 * r₁ * r₂) * (P.s * P.v ^ 2) := by rw [hp1]; ring
      _ ≤ 2 * P.p * (q ^ 2 * r₁ * r₂) * (r₁ * r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le_r1r2
      _ = 2 * (P.p * (q * r₁ * r₂ * c₀) ^ 2) := by ring
      _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac]
      _ = 2 * n := by rw [← hn1]
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hp_dvd_quad))
      (two_mul_quad_lt_three_sq_c2 hq_p hq_odd)
  obtain ⟨t, ht_mem, ht_ner₂, hr₂_dvd_σt⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_c2 P hα1 hr₂_mem hr₂_h hr₂_sq_nh
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  by_cases ht_eq_q : t = q
  · -- Subcase B.1: `t = q` => `2 * p^5 < 125 * n` => `K^18 * rad^18 < 511 * n^11`
    left
    rw [ht_eq_q, he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hr₂_dvd_σt
    have hr₂_nep : r₂ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr₂_mem)
    have hpr₂_le : P.p * r₂ ≤ q ^ 2 + q + 1 :=
      Nat.le_of_dvd (by omega)
        (((Nat.coprime_primes P.hp_prime hr₂_p).mpr hr₂_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd_quad hr₂_dvd_σt)
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
      refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
      calc q * (2 * P.p) = (2 * P.p) * q := by ring
        _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
        _ = 4 * (P.p * r₂) := by ring
        _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr₂_le
        _ < 5 * q ^ 2 := by omega
        _ = q * (5 * q) := by ring
    have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
      have hlin : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        calc q ^ 2 * r₂ * P.p ≤ q ^ 2 * r₁ * r₂ * P.p :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hR1pos))
          _ < q ^ 2 * r₁ * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * q ^ 2 * r₁ * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ * r₂ * (r₁ * r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le_r1r2
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
      calc q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
        _ < (q ^ 2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
        _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
        _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 4 * P.m ^ 2 := by ring
    have h2p5 : 2 * P.p ^ 5 < 125 * n := by
      have h3 := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
      calc 4 * (2 * P.p ^ 5) = (2 * P.p) ^ 3 * P.p ^ 2 := by ring
        _ < (5 * q) ^ 3 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hPpos 2)
        _ = 125 * (q ^ 3 * P.p) * P.p := by ring
        _ < 125 * (4 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq3p (by decide)) hPpos
        _ = 4 * (125 * (P.p * P.m ^ 2)) := by ring
        _ = 4 * (125 * n) := by rw [← hn1]
    have hp9 : 404 * P.p ^ 9 < 15625 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h2p5 (by decide : 2 ≠ 0)
      calc 404 * P.p ^ 9 = 4 * 101 * P.p ^ 9 := by ring
        _ ≤ 4 * P.p * P.p ^ 9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hp101)
        _ = (2 * P.p ^ 5) ^ 2 := by ring
        _ < (125 * n) ^ 2 := hsq
        _ = 15625 * n ^ 2 := by ring
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  · by_cases ht_eq_r₁ : t = r₁
    · -- Subcase B.2: `t = r₁` => contradiction since `r₁ ∣ h` and `r₂ ∣ h` implies `2*r₁*r₂ ≤ p+1 ≤ q^2+q+2`
      -- while `q < r₁ < r₂`!
      exfalso
      rw [ht_eq_r₁, hf₁1, mul_one, sigma_one_prime_sq_c2 hr₁_p] at hr₂_dvd_σt
      have hqr₂_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
        Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_dvd_σt)
      have hq_lt_r₁ : q < r₁ := by
        have h1 : q * r₂ < (r₁ + 1) * r₂ := by
          have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
            calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
              _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
          calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr₂_le
            _ = r₁ * r₁ + r₁ + 1 := by ring
            _ < r₁ * r₂ + r₂ := by omega
            _ = (r₁ + 1) * r₂ := by ring
        have := Nat.lt_of_mul_lt_mul_right h1; omega
      have hq_lt_r₂ : q < r₂ := lt_trans hq_lt_r₁ hlt
      have hle : 2 * (r₁ * r₂) ≤ q ^ 2 + q + 2 := by
        have h1 := Nat.le_of_dvd hh_pos (hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h)
        have h2 := Nat.le_of_dvd (by omega) hp_dvd_quad
        omega
      have hq2_lt : q ^ 2 < r₁ * r₂ := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hq_lt_r₁ hq_lt_r₂
      have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
      omega
    · -- Fresh `t ∉ {q, r₁, r₂}`
      have het_pos : 1 ≤ P.m.factorization t :=
        (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
      by_cases het2 : 2 ≤ P.m.factorization t
      · -- Subcase B.3: `2 ≤ e_t` => `2 * 10^37 * rad^92 < n^55`
        right
        have h54r2 : 54 * r₂ < K ^ 4 := uniform_fiftyfour_lt_K_pow4_c2 hodd hperf P ht_mem het2 hr₂_dvd_σt
        have hA : (361 ^ 25 * 4 ^ 3 * 54 ^ 23) * P.p ^ 46 < (127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 9 * K ^ 92 := by
          have h1 := Nat.pow_le_pow_left h361 25
          have h2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 32 ≠ 0)
          have h3 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 3 ≠ 0)
          have h4 := Nat.pow_lt_pow_left hp2q2r1r2 (by decide : 9 ≠ 0)
          have h5 := Nat.pow_lt_pow_left h54r2 (by decide : 23 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 50 * r₁ ^ 9 * r₂ ^ 32) ?_
          calc (q ^ 50 * r₁ ^ 9 * r₂ ^ 32) * ((361 ^ 25 * 4 ^ 3 * 54 ^ 23) * P.p ^ 46)
              = (361 * P.p) ^ 25 * (q ^ 32 * (4 * P.p) ^ 3 * (P.p ^ 2 * q ^ 2 * r₁ * r₂) ^ 9 * (54 * r₂) ^ 23) := by ring
            _ ≤ (127 * q ^ 2) ^ 25 * (q ^ 32 * (4 * P.p) ^ 3 * (P.p ^ 2 * q ^ 2 * r₁ * r₂) ^ 9 * (54 * r₂) ^ 23) :=
                Nat.mul_le_mul_right _ h1
            _ < (127 * q ^ 2) ^ 25 * ((2 * r₂) ^ 32 * (13 * r₁ ^ 3) ^ 3 * (2 * n) ^ 9 * (K ^ 4) ^ 23) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5)
                  (by positivity)
            _ = (q ^ 50 * r₁ ^ 9 * r₂ ^ 32) * ((127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 9 * K ^ 92) := by ring
        have h92 : (361 ^ 25 * 4 ^ 3 * 54 ^ 23) * (radical n) ^ 92 <
            (127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 55 := by
          refine Nat.lt_of_mul_lt_mul_left (a := K ^ 92) ?_
          calc K ^ 92 * ((361 ^ 25 * 4 ^ 3 * 54 ^ 23) * (radical n) ^ 92)
              = (361 ^ 25 * 4 ^ 3 * 54 ^ 23) * (K ^ 2 * (radical n) ^ 2) ^ 46 := by ring
            _ = (361 ^ 25 * 4 ^ 3 * 54 ^ 23) * (P.p * n) ^ 46 := by rw [hK2_eq]
            _ = ((361 ^ 25 * 4 ^ 3 * 54 ^ 23) * P.p ^ 46) * n ^ 46 := by ring
            _ < ((127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 9 * K ^ 92) * n ^ 46 :=
                Nat.mul_lt_mul_of_pos_right hA (pow_pos hperf.2 46)
            _ = K ^ 92 * ((127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 55) := by ring
        have hcoef : 2 * 10 ^ 37 * (127 ^ 25 * 2 ^ 41 * 13 ^ 3) ≤ 361 ^ 25 * 4 ^ 3 * 54 ^ 23 := by norm_num
        refine Nat.lt_of_mul_lt_mul_left (a := 127 ^ 25 * 2 ^ 41 * 13 ^ 3) ?_
        calc (127 ^ 25 * 2 ^ 41 * 13 ^ 3) * (2 * 10 ^ 37 * (radical n) ^ 92)
            = (2 * 10 ^ 37 * (127 ^ 25 * 2 ^ 41 * 13 ^ 3)) * (radical n) ^ 92 := by ring
          _ ≤ (361 ^ 25 * 4 ^ 3 * 54 ^ 23) * (radical n) ^ 92 := Nat.mul_le_mul_right _ hcoef
          _ < (127 ^ 25 * 2 ^ 41 * 13 ^ 3) * n ^ 55 := h92
      · -- Subcase B.4: `e_t = 1` => 5 atomic subcases T1–T5, ALL giving `K^18 * rad^18 < 511 * n^11`!
        left
        have het1 : P.m.factorization t = 1 := by omega
        have hr₂_dvd_t2 : r₂ ∣ t ^ 2 + t + 1 := by rwa [het1, mul_one, sigma_one_prime_sq_c2 ht_p] at hr₂_dvd_σt
        have hr₂_le_t2 : r₂ ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hr₂_dvd_t2
        have ht5 : 5 ≤ t := by
          have h3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
          by_contra hlt5; have : t = 3 := by have := Nat.odd_iff.mp ht_odd; omega
          rw [this] at hr₂_dvd_t2; exact hr₂_ne13 ((Nat.prime_dvd_prime_iff_eq hr₂_p (by norm_num)).mp hr₂_dvd_t2)
        have h25r2_31t2 : 25 * r₂ ≤ 31 * t ^ 2 := by
          have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
          omega
        have h2r2_3t2 : 2 * r₂ < 3 * t ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 hr₂_le_t2) (two_mul_quad_lt_three_sq_c2 ht_p ht_odd)
        have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr (Ne.symm ht_eq_q)
        have hcop_r₁t : Nat.Coprime r₁ t := (Nat.coprime_primes hr₁_p ht_p).mpr (Ne.symm ht_eq_r₁)
        have hcop_r₂t : Nat.Coprime r₂ t := (Nat.coprime_primes hr₂_p ht_p).mpr ht_ner₂.symm
        have hqrt_dvd : q * r₁ * r₂ * t ∣ P.m :=
          ((hcop_qt.mul_left hcop_r₁t).mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd hqr12_dvd
            (Nat.dvd_of_mem_primeFactors ht_mem)
        set c₁ : ℕ := P.m / (q * r₁ * r₂ * t)
        have hm_fac1 : P.m = q * r₁ * r₂ * t * c₁ := (Nat.mul_div_cancel' hqrt_dvd).symm
        have hc₁_pos : 0 < c₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac1; omega
        have hTpos := ht_p.pos
        have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
        -- Rule out `t ∣ h`
        have ht_nh : ¬ (t ∣ P.s * P.v ^ 2) := by
          intro ht_h
          have h2r1r2t : 2 * r₁ * r₂ * t ≤ P.p + 1 := by
            have h1 := Nat.le_of_dvd hh_pos
              ((hcop_r₁t.mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd (hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h) ht_h)
            linarith
          have hp13_lt : 4096 * 25 ^ 6 * 256 * 361 ^ 9 * P.p ^ 13 < 31 ^ 6 * 13 ^ 4 * 508 ^ 9 * (P.p + 1) ^ 12 := by
            have h12 := Nat.pow_le_pow_left h2r1r2t 12
            have h25_6 := Nat.pow_le_pow_left h25r2_31t2 6
            have h4 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 4 ≠ 0)
            have h9 := Nat.pow_lt_pow_left h361p_508r2 (by decide : 9 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := r₁ ^ 12 * r₂ ^ 18 * t ^ 12) ?_
            calc (r₁ ^ 12 * r₂ ^ 18 * t ^ 12) * (4096 * 25 ^ 6 * 256 * 361 ^ 9 * P.p ^ 13)
                = (2 * r₁ * r₂ * t) ^ 12 * (25 * r₂) ^ 6 * ((4 * P.p) ^ 4 * (361 * P.p) ^ 9) := by ring
              _ ≤ (P.p + 1) ^ 12 * (31 * t ^ 2) ^ 6 * ((4 * P.p) ^ 4 * (361 * P.p) ^ 9) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h12 h25_6)
              _ < (P.p + 1) ^ 12 * (31 * t ^ 2) ^ 6 * ((13 * r₁ ^ 3) ^ 4 * (508 * r₂ ^ 2) ^ 9) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4 h9) (by positivity)
              _ = (r₁ ^ 12 * r₂ ^ 18 * t ^ 12) * (31 ^ 6 * 13 ^ 4 * 508 ^ 9 * (P.p + 1) ^ 12) := by ring
          have h12p : 101 ^ 12 * (P.p + 1) ^ 12 ≤ 102 ^ 12 * P.p ^ 12 := by
            calc 101 ^ 12 * (P.p + 1) ^ 12 = (101 * (P.p + 1)) ^ 12 := by ring
              _ ≤ (102 * P.p) ^ 12 := Nat.pow_le_pow_left hp1_le 12
              _ = 102 ^ 12 * P.p ^ 12 := by ring
          have hcontra : 4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12 * P.p < 31 ^ 6 * 13 ^ 4 * 508 ^ 9 * 102 ^ 12 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 12) ?_
            calc P.p ^ 12 * (4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12 * P.p)
                = 101 ^ 12 * (4096 * 25 ^ 6 * 256 * 361 ^ 9 * P.p ^ 13) := by ring
              _ < 101 ^ 12 * (31 ^ 6 * 13 ^ 4 * 508 ^ 9 * (P.p + 1) ^ 12) :=
                  Nat.mul_lt_mul_of_pos_left hp13_lt (by positivity)
              _ = 31 ^ 6 * 13 ^ 4 * 508 ^ 9 * (101 ^ 12 * (P.p + 1) ^ 12) := by ring
              _ ≤ 31 ^ 6 * 13 ^ 4 * 508 ^ 9 * (102 ^ 12 * P.p ^ 12) := Nat.mul_le_mul_left _ h12p
              _ = P.p ^ 12 * (31 ^ 6 * 13 ^ 4 * 508 ^ 9 * 102 ^ 12) := by ring
          have hc : 31 ^ 6 * 13 ^ 4 * 508 ^ 9 * 102 ^ 12 ≤ 4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12 * 101 := by norm_num
          have hle := Nat.mul_le_mul_left (4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12) hp101
          omega
        -- Factor `P.m = q * r₁ * r₂ * t * c₁` (pairwise coprime), `σ(c₁^2) < 2*c₁^2`, `p^2*q^2*r₁*r₂*t^2 < 2*n`
        have hcop_c1 : Nat.Coprime (q * r₁ * r₂ * t) c₁ := by
          have hnq : ¬ (q ∣ c₁) := fun ⟨w, hw⟩ ↦ by
            have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * t * w, by rw [hm_fac1, hw]; ring⟩
            have := (hq_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
          have hnr1 : ¬ (r₁ ∣ c₁) := fun ⟨w, hw⟩ ↦ by
            have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * t * w, by rw [hm_fac1, hw]; ring⟩
            have := (hr₁_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
          have hnr2 : ¬ (r₂ ∣ c₁) := fun ⟨w, hw⟩ ↦ by
            have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * t * w, by rw [hm_fac1, hw]; ring⟩
            have := (hr₂_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
          have hnt : ¬ (t ∣ c₁) := fun ⟨w, hw⟩ ↦ by
            have h2 : t ^ 2 ∣ P.m := ⟨q * r₁ * r₂ * w, by rw [hm_fac1, hw]; ring⟩
            have := (ht_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
          exact (((hq_p.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_p.coprime_iff_not_dvd.mpr hnr1)).mul_left
            (hr₂_p.coprime_iff_not_dvd.mpr hnr2)).mul_left (ht_p.coprime_iff_not_dvd.mpr hnt)
        have hσc1_lt : σ 1 (c₁ ^ 2) < 2 * c₁ ^ 2 := by
          have hc1_dvd : c₁ ∣ P.m := ⟨q * r₁ * r₂ * t, by rw [hm_fac1, mul_comm]⟩
          have hdiv : P.m / c₁ = q * r₁ * r₂ * t := by rw [hm_fac1, Nat.mul_div_cancel _ hc₁_pos]
          exact sigma_coprime_dvd_m_sq_lt_two_mul_c2 P hα1 hc1_dvd (by rw [hdiv]; exact hcop_c1.symm)
        have hσc1_pos : 0 < σ 1 (c₁ ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₁_pos 2).ne'⟩⟩
        have hh_dvd1 : P.s * P.v ^ 2 ∣ r₁ * r₂ * c₁ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by
            have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by rw [hm_fac1]; ring
            rw [← this, hm2_eq]; exact dvd_mul_right _ _
          have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
          have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
          have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_c2 hr₁_p h3 hr₁_sq_nh
          have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_c2 hr₂_p
            (by rwa [show r₁ * (r₂ ^ 2 * c₁ ^ 2) = r₂ ^ 2 * (r₁ * c₁ ^ 2) by ring] at h4) hr₂_sq_nh
          rwa [show r₂ * (r₁ * c₁ ^ 2) = r₁ * r₂ * c₁ ^ 2 by ring] at h5
        have hH : P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2 < 2 * n := by
          have hh_le : P.s * P.v ^ 2 ≤ r₁ * r₂ * c₁ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd1
          calc P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2 = P.p * (q ^ 2 * r₁ * r₂ * t ^ 2) * P.p := by ring
            _ < P.p * (q ^ 2 * r₁ * r₂ * t ^ 2) * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * P.p * (q ^ 2 * r₁ * r₂ * t ^ 2) * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * P.p * (q ^ 2 * r₁ * r₂ * t ^ 2) * (r₁ * r₂ * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
            _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac1]
            _ = 2 * n := by rw [← hn1]
        have hσm_fac1 : σ 1 (P.m ^ 2) =
            σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ 2) * σ 1 (c₁ ^ 2) := by
          rw [hm_fac1, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_c1.pow 2 2)]
          rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
            (((hcop_qt.mul_left hcop_r₁t).mul_left hcop_r₂t).pow 2 2)]
          rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₂.mul_left hcop_r₁r₂).pow 2 2)]
          rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_qr₁.pow 2 2)]
        have hidx_eq1 : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ 2) * σ 1 (c₁ ^ 2) := by
          refine Nat.eq_of_mul_eq_mul_left hPpos ?_
          rw [← hσm_eq, hσm_fac1, sigma_one_prime_sq_c2 hq_p, hk]; ring
        have ht2_dvd : t ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₁ ^ 2) := by
          have ht2_idx : t ^ 2 ∣ P.index :=
            ((ht_p.coprime_iff_not_dvd.mpr ht_nh).pow_left 2).dvd_of_dvd_mul_left
              (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors ht_mem) 2)
          have h1 : t ^ 2 ∣ σ 1 (t ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₁ ^ 2)) := by
            rw [show σ 1 (t ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₁ ^ 2)) =
                k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ 2) * σ 1 (c₁ ^ 2) by ring, ← hidx_eq1]
            exact ht2_idx
          exact ((coprime_prime_sigma_one_prime_pow ht_p 2).pow_left 2).dvd_of_dvd_mul_left h1
        -- 5 atomic subcases T1–T5!
        by_cases ht_k : t ∣ k
        · -- (T1) `t ∣ k` => `2 * p * t < 3 * q^2` => `p^15 < ... * n^3` => `p^27 < 511^3 * n^6`
          have h2pt : 2 * P.p * t < 3 * q ^ 2 := by
            have ht_le_k : t ≤ k := Nat.le_of_dvd (by omega) ht_k
            have hle : P.p * t ≤ q ^ 2 + q + 1 := by
              calc P.p * t ≤ P.p * k := Nat.mul_le_mul_left P.p ht_le_k
                _ = q ^ 2 + q + 1 := hk.symm
            exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle)
              (two_mul_quad_lt_three_sq_c2 hq_p hq_odd)
          have hp15 : (2 ^ 8 * 2 ^ 7 * 4) * P.p ^ 15 < (3 ^ 8 * 2 ^ 10 * 3 ^ 7 * 2 ^ 3 * 13) * n ^ 3 := by
            have h1 := Nat.pow_lt_pow_left h2pt (by decide : 8 ≠ 0)
            have h2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 10 ≠ 0)
            have h3 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 7 ≠ 0)
            have h4 := Nat.pow_lt_pow_left hH (by decide : 3 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := q ^ 16 * r₁ ^ 3 * r₂ ^ 10 * t ^ 14) ?_
            calc (q ^ 16 * r₁ ^ 3 * r₂ ^ 10 * t ^ 14) * ((2 ^ 8 * 2 ^ 7 * 4) * P.p ^ 15)
                = (2 * P.p * t) ^ 8 * q ^ 10 * (2 * r₂) ^ 7 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2) ^ 3 * (4 * P.p) := by ring
              _ < (3 * q ^ 2) ^ 8 * (2 * r₂) ^ 10 * (3 * t ^ 2) ^ 7 * (2 * n) ^ 3 * (13 * r₁ ^ 3) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h4p_13r1
              _ = (q ^ 16 * r₁ ^ 3 * r₂ ^ 10 * t ^ 14) * ((3 ^ 8 * 2 ^ 10 * 3 ^ 7 * 2 ^ 3 * 13) * n ^ 3) := by ring
          have hp27 : ((2 ^ 8 * 2 ^ 7 * 4) ^ 2 * 101 ^ 3) * P.p ^ 27 <
              (3 ^ 8 * 2 ^ 10 * 3 ^ 7 * 2 ^ 3 * 13) ^ 2 * n ^ 6 := by
            have hsq := Nat.pow_lt_pow_left hp15 (by decide : 2 ≠ 0)
            calc ((2 ^ 8 * 2 ^ 7 * 4) ^ 2 * 101 ^ 3) * P.p ^ 27
                = (2 ^ 8 * 2 ^ 7 * 4) ^ 2 * (101 ^ 3 * P.p ^ 27) := by ring
              _ ≤ (2 ^ 8 * 2 ^ 7 * 4) ^ 2 * (P.p ^ 3 * P.p ^ 27) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp101 3))
              _ = ((2 ^ 8 * 2 ^ 7 * 4) * P.p ^ 15) ^ 2 := by ring
              _ < ((3 ^ 8 * 2 ^ 10 * 3 ^ 7 * 2 ^ 3 * 13) * n ^ 3) ^ 2 := hsq
              _ = (3 ^ 8 * 2 ^ 10 * 3 ^ 7 * 2 ^ 3 * 13) ^ 2 * n ^ 6 := by ring
          exact rad18_of_p27_c2 hodd hperf P hα1 (by norm_num) hp27
        · by_cases ht_r2 : t ∣ σ 1 (r₂ ^ 2)
          · -- (T2) `t ∣ σ(r₂^2)` => Lemma C `r₂^2 < 3*t^3` => `p^27 < ... * n^6`
            obtain ⟨j, hj⟩ := hr₂_dvd_t2
            have hr2_lt_3t3 : r₂ ^ 2 < 3 * t ^ 3 :=
              (phi3_mutual_reciprocity_bound ht5 (by rw [mul_comm]; exact hj)
                (by rwa [sigma_one_prime_sq_c2 hr₂_p] at ht_r2)).2
            have hp27 : (361 ^ 13 * 4 ^ 2) * P.p ^ 27 < (3 ^ 4 * 127 ^ 13 * 2 ^ 14 * 13 ^ 2 * 2 ^ 6) * n ^ 6 := by
              have h1 := Nat.pow_le_pow_left h361 13
              have h2 := Nat.pow_lt_pow_left hr2_lt_3t3 (by decide : 4 ≠ 0)
              have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 14 ≠ 0)
              have h4 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 2 ≠ 0)
              have h5 := Nat.pow_lt_pow_left hH (by decide : 6 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26 * r₁ ^ 6 * r₂ ^ 14 * t ^ 12) ?_
              calc (q ^ 26 * r₁ ^ 6 * r₂ ^ 14 * t ^ 12) * ((361 ^ 13 * 4 ^ 2) * P.p ^ 27)
                  = (361 * P.p) ^ 13 * ((r₂ ^ 2) ^ 4 * q ^ 14 * (4 * P.p) ^ 2 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2) ^ 6) := by ring
                _ ≤ (127 * q ^ 2) ^ 13 * ((r₂ ^ 2) ^ 4 * q ^ 14 * (4 * P.p) ^ 2 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2) ^ 6) :=
                    Nat.mul_le_mul_right _ h1
                _ < (127 * q ^ 2) ^ 13 * ((3 * t ^ 3) ^ 4 * (2 * r₂) ^ 14 * (13 * r₁ ^ 3) ^ 2 * (2 * n) ^ 6) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5)
                      (by positivity)
                _ = (q ^ 26 * r₁ ^ 6 * r₂ ^ 14 * t ^ 12) * ((3 ^ 4 * 127 ^ 13 * 2 ^ 14 * 13 ^ 2 * 2 ^ 6) * n ^ 6) := by ring
            exact rad18_of_p27_c2 hodd hperf P hα1 (by norm_num) hp27
          · -- `t ∤ k` and `t ∤ σ(r₂^2)` => `t^2 ∣ σ(r₁^2) * σ(c₁^2)`
            have ht2_r1c1 : t ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₁ ^ 2) := by
              have h1 : t ^ 2 ∣ (k * σ 1 (r₂ ^ 2)) * (σ 1 (r₁ ^ 2) * σ 1 (c₁ ^ 2)) := by
                rwa [show (k * σ 1 (r₂ ^ 2)) * (σ 1 (r₁ ^ 2) * σ 1 (c₁ ^ 2)) =
                  k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₁ ^ 2) by ring]
              have hcop : Nat.Coprime t (k * σ 1 (r₂ ^ 2)) :=
                (ht_p.coprime_iff_not_dvd.mpr ht_k).mul_right (ht_p.coprime_iff_not_dvd.mpr ht_r2)
              exact (hcop.pow_left 2).dvd_of_dvd_mul_left h1
            by_cases ht2_r1 : t ^ 2 ∣ σ 1 (r₁ ^ 2)
            · -- (T3) `t^2 ∣ σ(r₁^2)` => IMPOSSIBLE!
              exfalso
              have hqt2_le : q * t ^ 2 ≤ r₁ ^ 2 + r₁ + 1 :=
                Nat.le_of_dvd (by omega)
                  ((hcop_qt.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_c2 hr₁_p ▸ ht2_r1))
              have h2qt2 : 2 * q * t ^ 2 < 3 * r₁ ^ 2 :=
                lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hqt2_le)
                  (two_mul_quad_lt_three_sq_c2 hr₁_p hr₁_odd)
              have h4qr2 : 4 * q * r₂ < 9 * r₁ ^ 2 := by
                refine Nat.lt_of_mul_lt_mul_right (a := t ^ 2) ?_
                calc (4 * q * r₂) * t ^ 2 = (2 * q * t ^ 2) * (2 * r₂) := by ring
                  _ < (3 * r₁ ^ 2) * (3 * t ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2qt2 h2r2_3t2
                  _ = (9 * r₁ ^ 2) * t ^ 2 := by ring
              have h2r1r2 : 2 * r₁ * r₂ ≤ P.p + 1 := by
                have := Nat.le_of_dvd hh_pos (hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h); linarith
              have h2q4 : 2 * q ^ 4 < 9 * (P.p + 1) ^ 2 := by
                have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
                  calc q ^ 3 < (2 * r₂) ^ 3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
                    _ = 8 * r₂ ^ 3 := by ring
                have h1 : 4 * q ^ 4 * r₂ < 72 * r₁ ^ 2 * r₂ ^ 3 := by
                  calc 4 * q ^ 4 * r₂ = (4 * q * r₂) * q ^ 3 := by ring
                    _ < (9 * r₁ ^ 2) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_lt_of_lt h4qr2 hq3
                    _ = 72 * r₁ ^ 2 * r₂ ^ 3 := by ring
                have h2 : (2 * r₂) * (2 * q ^ 4) < (2 * r₂) * (9 * (2 * r₁ * r₂) ^ 2) := by
                  calc (2 * r₂) * (2 * q ^ 4) = 4 * q ^ 4 * r₂ := by ring
                    _ < 72 * r₁ ^ 2 * r₂ ^ 3 := h1
                    _ = (2 * r₂) * (9 * (2 * r₁ * r₂) ^ 2) := by ring
                exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left h2)
                  (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h2r1r2 2))
              have hcontra : (2 * 361 ^ 2 * 101 ^ 2) * P.p ^ 2 < (9 * 127 ^ 2 * 102 ^ 2) * P.p ^ 2 := by
                calc (2 * 361 ^ 2 * 101 ^ 2) * P.p ^ 2 = 2 * 101 ^ 2 * (361 * P.p) ^ 2 := by ring
                  _ ≤ 2 * 101 ^ 2 * (127 * q ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h361 2)
                  _ = 127 ^ 2 * 101 ^ 2 * (2 * q ^ 4) := by ring
                  _ < 127 ^ 2 * 101 ^ 2 * (9 * (P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h2q4 (by positivity)
                  _ = 9 * 127 ^ 2 * (101 * (P.p + 1)) ^ 2 := by ring
                  _ ≤ 9 * 127 ^ 2 * (102 * P.p) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_le 2)
                  _ = (9 * 127 ^ 2 * 102 ^ 2) * P.p ^ 2 := by ring
              have hltc := Nat.lt_of_mul_lt_mul_right hcontra
              norm_num at hltc
            · by_cases ht_r1 : t ∣ σ 1 (r₁ ^ 2)
              · -- (T4) `t ∥ σ(r₁^2)` and `t ∣ σ(c₁^2)` => `p^9 < 8 * n^2`
                have ht_c1 : t ∣ σ 1 (c₁ ^ 2) := prime_dvd_of_sq_dvd_mul_c2 ht_p ht2_r1c1 ht2_r1
                have ht_lt_2c1 : t < 2 * c₁ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc1_pos ht_c1) hσc1_lt
                have h2qt : 2 * q * t < 3 * r₁ ^ 2 := by
                  have hle := Nat.le_of_dvd (by omega)
                    (hcop_qt.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_c2 hr₁_p ▸ ht_r1))
                  exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle)
                    (two_mul_quad_lt_three_sq_c2 hr₁_p hr₁_odd)
                have hHt3 : P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 3 < 2 * n := by
                  calc P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 3
                      = (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * t := by ring
                    _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * (2 * c₁ ^ 2) :=
                        Nat.mul_lt_mul_of_pos_left ht_lt_2c1 (by positivity)
                    _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
                    _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac1]
                    _ = 2 * n := by rw [← hn1]
                have hp9 : (2 ^ 2 * 2 ^ 4 * 361 ^ 7) * P.p ^ 9 <
                    (2 ^ 2 * 3 ^ 2 * 3 ^ 4 * 2 ^ 8 * 127 ^ 7) * n ^ 2 := by
                  have h1 := Nat.pow_le_pow_left h361 7
                  have h2 := Nat.pow_lt_pow_left hHt3 (by decide : 2 ≠ 0)
                  have h3 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
                  have h4 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 4 ≠ 0)
                  have h5 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 8 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 4 * r₂ ^ 8 * t ^ 8) ?_
                  calc (q ^ 14 * r₁ ^ 4 * r₂ ^ 8 * t ^ 8) * ((2 ^ 2 * 2 ^ 4 * 361 ^ 7) * P.p ^ 9)
                      = (361 * P.p) ^ 7 * ((P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 3) ^ 2 *
                          (2 * q * t) ^ 2 * (2 * r₂) ^ 4 * q ^ 8) := by ring
                    _ ≤ (127 * q ^ 2) ^ 7 * ((P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 3) ^ 2 *
                          (2 * q * t) ^ 2 * (2 * r₂) ^ 4 * q ^ 8) := Nat.mul_le_mul_right _ h1
                    _ < (127 * q ^ 2) ^ 7 * ((2 * n) ^ 2 * (3 * r₁ ^ 2) ^ 2 * (3 * t ^ 2) ^ 4 * (2 * r₂) ^ 8) :=
                        Nat.mul_lt_mul_of_pos_left
                          (Nat.mul_lt_mul_of_lt_of_lt
                            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5)
                          (by positivity)
                    _ = (q ^ 14 * r₁ ^ 4 * r₂ ^ 8 * t ^ 8) * ((2 ^ 2 * 3 ^ 2 * 3 ^ 4 * 2 ^ 8 * 127 ^ 7) * n ^ 2) := by ring
                exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
              · -- (T5) `t ∤ σ(r₁^2)` => `t^2 ∣ σ(c₁^2)` => `p^14 < 326 * n^3` => `p^27 < 511^3 * n^6`
                have ht2_c1 : t ^ 2 ∣ σ 1 (c₁ ^ 2) :=
                  ((ht_p.coprime_iff_not_dvd.mpr ht_r1).pow_left 2).dvd_of_dvd_mul_left ht2_r1c1
                have ht2_lt_2c1 : t ^ 2 < 2 * c₁ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc1_pos ht2_c1) hσc1_lt
                have hHt4 : P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 4 < 2 * n := by
                  calc P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 4
                      = (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * t ^ 2 := by ring
                    _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * (2 * c₁ ^ 2) :=
                        Nat.mul_lt_mul_of_pos_left ht2_lt_2c1 (by positivity)
                    _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
                    _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac1]
                    _ = 2 * n := by rw [← hn1]
                have hp14 : (4 ^ 2 * 2 ^ 6 * 361 ^ 9) * P.p ^ 14 <
                    (2 ^ 3 * 13 ^ 2 * 3 ^ 6 * 2 ^ 12 * 127 ^ 9) * n ^ 3 := by
                  have h1 := Nat.pow_le_pow_left h361 9
                  have h2 := Nat.pow_lt_pow_left hHt4 (by decide : 3 ≠ 0)
                  have h3 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 2 ≠ 0)
                  have h4 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 6 ≠ 0)
                  have h5 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 12 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := q ^ 18 * r₁ ^ 6 * r₂ ^ 12 * t ^ 12) ?_
                  calc (q ^ 18 * r₁ ^ 6 * r₂ ^ 12 * t ^ 12) * ((4 ^ 2 * 2 ^ 6 * 361 ^ 9) * P.p ^ 14)
                      = (361 * P.p) ^ 9 * ((P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 4) ^ 3 *
                          (4 * P.p) ^ 2 * (2 * r₂) ^ 6 * q ^ 12) := by ring
                    _ ≤ (127 * q ^ 2) ^ 9 * ((P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 4) ^ 3 *
                          (4 * P.p) ^ 2 * (2 * r₂) ^ 6 * q ^ 12) := Nat.mul_le_mul_right _ h1
                    _ < (127 * q ^ 2) ^ 9 * ((2 * n) ^ 3 * (13 * r₁ ^ 3) ^ 2 * (3 * t ^ 2) ^ 6 * (2 * r₂) ^ 12) :=
                        Nat.mul_lt_mul_of_pos_left
                          (Nat.mul_lt_mul_of_lt_of_lt
                            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5)
                          (by positivity)
                    _ = (q ^ 18 * r₁ ^ 6 * r₂ ^ 12 * t ^ 12) * ((2 ^ 3 * 13 ^ 2 * 3 ^ 6 * 2 ^ 12 * 127 ^ 9) * n ^ 3) := by ring
                have hp27 : ((4 ^ 2 * 2 ^ 6 * 361 ^ 9) ^ 2 * 101) * P.p ^ 27 <
                    (2 ^ 3 * 13 ^ 2 * 3 ^ 6 * 2 ^ 12 * 127 ^ 9) ^ 2 * n ^ 6 := by
                  have hsq := Nat.pow_lt_pow_left hp14 (by decide : 2 ≠ 0)
                  calc ((4 ^ 2 * 2 ^ 6 * 361 ^ 9) ^ 2 * 101) * P.p ^ 27
                      = (4 ^ 2 * 2 ^ 6 * 361 ^ 9) ^ 2 * (101 * P.p ^ 27) := by ring
                    _ ≤ (4 ^ 2 * 2 ^ 6 * 361 ^ 9) ^ 2 * (P.p * P.p ^ 27) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp101)
                    _ = ((4 ^ 2 * 2 ^ 6 * 361 ^ 9) * P.p ^ 14) ^ 2 := by ring
                    _ < ((2 ^ 3 * 13 ^ 2 * 3 ^ 6 * 2 ^ 12 * 127 ^ 9) * n ^ 3) ^ 2 := hsq
                    _ = (2 ^ 3 * 13 ^ 2 * 3 ^ 6 * 2 ^ 12 * 127 ^ 9) ^ 2 * n ^ 6 := by ring
                exact rad18_of_p27_c2 hodd hperf P hα1 (by norm_num) hp27

/-! ### Block 4 (`C2-C`) — Maximal `Φ₃`-Chain Engine & Branch `r₂ ∥ h ∧ ¬ (r₁ ∣ h)` -/

private inductive Phi3Chain : List ℕ → Prop
  | nil : Phi3Chain []
  | singleton (a : ℕ) : Phi3Chain [a]
  | cons {a b : ℕ} {t : List ℕ} : a ∣ b ^ 2 + b + 1 → Phi3Chain (b :: t) → Phi3Chain (a :: b :: t)

private theorem phi3Chain_append_singleton {L : List ℕ} {u : ℕ}
    (hL : Phi3Chain L) (hne : L ≠ []) (hlast : L.getLast hne ∣ u ^ 2 + u + 1) :
    Phi3Chain (L ++ [u]) := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a => exact .cons hlast (.singleton u)
  | cons hab hbt ih =>
    exact .cons hab
      (ih (List.cons_ne_nil _ _) (by simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast))

private theorem phi3Chain_split {A B : List ℕ} {x : ℕ} (h : Phi3Chain (A ++ x :: B)) :
    Phi3Chain A ∧ Phi3Chain (x :: B) ∧ ∀ (hA : A ≠ []), A.getLast hA ∣ x ^ 2 + x + 1 := by
  induction A with
  | nil => exact ⟨.nil, h, fun h0 ↦ absurd rfl h0⟩
  | cons a t ih =>
    cases t with
    | nil =>
      cases h with
      | cons hax hxb => exact ⟨.singleton a, hxb, fun _ ↦ hax⟩
    | cons b rest =>
      cases h with
      | cons hab hrest =>
        obtain ⟨hbt, hxb, hlast⟩ := ih hrest
        refine ⟨.cons hab hbt, hxb, fun _ ↦ ?_⟩
        simpa only [List.getLast_cons (List.cons_ne_nil b rest)] using hlast (List.cons_ne_nil b rest)

private theorem phi3Chain_all_mod3_eq_one {L : List ℕ} (hL : Phi3Chain L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ x ≠ 3) (hlast : (L.getLast hne) % 3 = 1) :
    ∀ x ∈ L, x % 3 = 1 := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hlast
  | cons hab hbt ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact prime_mod3_eq_one_of_dvd_quad_c2
        (hpr _ (List.mem_cons_self ..)).1 (hpr _ (List.mem_cons_self ..)).2 hab
    · exact ih (List.cons_ne_nil _ _) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (by simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast) x hxt

/-- Chain Invariant (I-A): unconditionally, `2 * (L.head hne)^2 ≤ 3 * L.prod * L.getLast hne`. -/
private theorem phi3Chain_inv_IA {L : List ℕ} (hL : Phi3Chain L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3) :
    2 * (L.head hne) ^ 2 ≤ 3 * L.prod * L.getLast hne := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    simp only [List.head_cons, List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton]
    nlinarith
  | @cons a b t hab hbt ih =>
    simp only [List.head_cons, List.prod_cons, List.getLast_cons (List.cons_ne_nil b t)]
    have ha := hpr a (List.mem_cons_self ..)
    have hb := hpr b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases t with
    | nil =>
      simp only [List.prod_nil, mul_one, List.getLast_singleton]
      have h2a_3b2 : 2 * a < 3 * b ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hab))
          (two_mul_quad_lt_three_sq_c2 hb.1 hb.2.1)
      calc 2 * a ^ 2 = (2 * a) * a := by ring
        _ ≤ (3 * b ^ 2) * a := Nat.mul_le_mul_right a h2a_3b2.le
        _ = 3 * (a * b) * b := by ring
    | cons c rest =>
      cases hbt with
      | cons hbc hcrest =>
        have hb1 : b % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2 hb.1 hb.2.2 hbc
        have hcop3a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha.1).mpr ha.2.2.symm
        have h2a_b2 : 2 * a < b ^ 2 := two_mul_lt_sq_of_mod3_c2 hb.1 hb.2.1 hb1 hab hcop3a
        have hih := ih (List.cons_ne_nil b (c :: rest)) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        simp only [List.head_cons, List.prod_cons] at hih
        calc 2 * a ^ 2 ≤ 4 * a ^ 2 := by nlinarith
          _ = 2 * a * (2 * a) := by ring
          _ ≤ 2 * a * b ^ 2 := Nat.mul_le_mul_left _ h2a_b2.le
          _ = a * (2 * b ^ 2) := by ring
          _ ≤ a * (3 * (b * (c :: rest).prod) * (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest))) :=
              Nat.mul_le_mul_left a hih
          _ = 3 * (a * (b * (c :: rest).prod)) * (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest)) := by ring

/-- Chain Invariant (I-B): when `(L.getLast hne) % 3 = 1`,
`2 ^ (L.length - 1) * (L.head hne) ^ 2 ≤ L.prod * L.getLast hne`. -/
private theorem phi3Chain_inv_IB {L : List ℕ} (hL : Phi3Chain L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3) (hlast1 : (L.getLast hne) % 3 = 1) :
    2 ^ (L.length - 1) * (L.head hne) ^ 2 ≤ L.prod * L.getLast hne := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, List.head_cons,
      List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton, sq, le_refl]
  | @cons a b t hab hbt ih =>
    have hall1 := phi3Chain_all_mod3_eq_one (.cons hab hbt) (List.cons_ne_nil a (b :: t))
      (fun x hx ↦ ⟨(hpr x hx).1, (hpr x hx).2.2⟩) hlast1
    have ha := hpr a (List.mem_cons_self ..)
    have hb := hpr b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hb1 : b % 3 = 1 := hall1 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hcop3a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha.1).mpr ha.2.2.symm
    have h2a_b2 : 2 * a < b ^ 2 := two_mul_lt_sq_of_mod3_c2 hb.1 hb.2.1 hb1 hab hcop3a
    have hih := ih (List.cons_ne_nil b t) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
      (by simpa only [List.getLast_cons (List.cons_ne_nil b t)] using hlast1)
    simp only [List.length_cons, Nat.add_sub_cancel, List.head_cons, List.prod_cons,
      List.getLast_cons (List.cons_ne_nil b t)] at hih ⊢
    calc 2 ^ (t.length + 1) * a ^ 2
        = a * (2 ^ t.length * (2 * a)) := by rw [pow_succ]; ring
      _ ≤ a * (2 ^ t.length * b ^ 2) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left _ h2a_b2.le)
      _ ≤ a * (b * t.prod * (b :: t).getLast (List.cons_ne_nil b t)) := Nat.mul_le_mul_left a hih
      _ = a * (b * t.prod) * (b :: t).getLast (List.cons_ne_nil b t) := by ring

private theorem phi3Chain_inv_IB_tail {a : ℕ} {t : List ℕ} (hL : Phi3Chain (a :: t))
    (hpr : ∀ x ∈ a :: t, x.Prime ∧ Odd x ∧ x ≠ 3)
    (hlast1 : ((a :: t).getLast (List.cons_ne_nil a t)) % 3 = 1) :
    2 ^ t.length * a ≤ t.prod * (a :: t).getLast (List.cons_ne_nil a t) := by
  have hIB := phi3Chain_inv_IB hL (List.cons_ne_nil a t) hpr hlast1
  simp only [List.length_cons, Nat.add_sub_cancel, List.head_cons, List.prod_cons] at hIB
  have ha_pos : 0 < a := (hpr a (List.mem_cons_self ..)).1.pos
  refine Nat.le_of_mul_le_mul_left ?_ ha_pos
  calc a * (2 ^ t.length * a) = 2 ^ t.length * a ^ 2 := by ring
    _ ≤ a * t.prod * (a :: t).getLast (List.cons_ne_nil a t) := hIB
    _ = a * (t.prod * (a :: t).getLast (List.cons_ne_nil a t)) := by ring

private theorem list_prod_pos_c2 {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hpos a (List.mem_cons_self ..)) (ih fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))

private theorem list_coprime_prod_c2 {a : ℕ} {L : List ℕ} (hcop : ∀ x ∈ L, Nat.Coprime a x) :
    Nat.Coprime a L.prod := by
  induction L with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons]
    exact (hcop b (List.mem_cons_self ..)).mul_right (ih fun x hx ↦ hcop x (List.mem_cons_of_mem _ hx))

private theorem list_prod_dvd_of_nodup_primes_c2 {M : ℕ} {L : List ℕ}
    (hnodup : L.Nodup) (hpr : ∀ x ∈ L, x.Prime ∧ x ∣ M) : L.prod ∣ M := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.prod_cons]
    have ha := hpr a (List.mem_cons_self ..)
    have ht_dvd := ih hnodup.2 (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx))
    have hcop : Nat.Coprime a t.prod := list_coprime_prod_c2 fun x hx ↦
      (Nat.coprime_primes ha.1 (hpr x (List.mem_cons_of_mem _ hx)).1).mpr (fun h ↦ hnodup.1 (h ▸ hx))
    exact hcop.mul_dvd_of_dvd_of_dvd ha.2 ht_dvd

private theorem sigma_list_prod_sq_c2 {L : List ℕ}
    (hnodup : L.Nodup) (hpr : ∀ x ∈ L, x.Prime) :
    σ 1 (L.prod ^ 2) = (L.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.prod_cons, mul_pow, List.map_cons, List.prod_cons]
    have ha := hpr a (List.mem_cons_self ..)
    have hcop : Nat.Coprime a t.prod := list_coprime_prod_c2 fun x hx ↦
      (Nat.coprime_primes ha (hpr x (List.mem_cons_of_mem _ hx))).mpr (fun h ↦ hnodup.1 (h ▸ hx))
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2),
      ih hnodup.2 (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx))]

private theorem dvd_prod_mul_of_dvd_prod_sq_mul_c2 {L : List ℕ} {h A : ℕ}
    (hpr : ∀ x ∈ L, x.Prime ∧ ¬ (x ^ 2 ∣ h)) (hdvd : h ∣ L.prod ^ 2 * A) : h ∣ L.prod * A := by
  induction L generalizing A with
  | nil => simpa using hdvd
  | cons a t ih =>
    rw [List.prod_cons] at hdvd ⊢
    rw [mul_pow] at hdvd
    have ha := hpr a (List.mem_cons_self ..)
    have h1 : h ∣ a * (t.prod ^ 2 * A) :=
      dvd_prime_mul_of_dvd_prime_sq_mul_c2 ha.1 (by rwa [mul_assoc] at hdvd) ha.2
    have h2 : h ∣ t.prod * (a * A) :=
      ih (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx))
        (by rwa [show t.prod ^ 2 * (a * A) = a * (t.prod ^ 2 * A) by ring])
    rwa [show a * t.prod * A = t.prod * (a * A) by ring]

private theorem coprime_prime_list_prod_c2 {r : ℕ} {L : List ℕ} {f : ℕ → ℕ} (hr : r.Prime)
    (hnot : ∀ x ∈ L, ¬ (r ∣ f x)) : Nat.Coprime r (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hr.coprime_iff_not_dvd.mpr (hnot a (List.mem_cons_self ..))).mul_right
      (ih fun x hx ↦ hnot x (List.mem_cons_of_mem _ hx))

private def ValidChain {n : ℕ} (P : OddPerfectParams n) (r₂ : ℕ) (L : List ℕ) : Prop :=
  ∃ (hne : L ≠ []),
    L.head hne = r₂ ∧
    L.Nodup ∧
    (∀ x ∈ L, x ∈ P.m.primeFactors ∧ x ≠ 3 ∧ P.m.factorization x = 1 ∧
      (x ∣ P.s * P.v ^ 2) ∧ ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) ∧
    Phi3Chain L

/-- Length-2 cyclic chain (`L = [r₂, t]`, `r₂ ∣ t^2+t+1`, `t ∣ r₂^2+r₂+1`):
closes all 5 subcases of `r₁^2 ∣ σ(r₂^2) * σ(t^2) * σ(c₁^2)` (`¬ (r₁^2 ∣ σ(r₂^2))`). -/
private theorem c2_chain_exit7b_len2
    {n q r₁ r₂ t c₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_p : q.Prime) (hr₁_p : r₁.Prime) (hr₂_p : r₂.Prime) (ht_p : t.Prime)
    (hr₂_odd : Odd r₂) (ht_odd : Odd t) (hr₂_mod3 : r₂ % 3 = 1) (ht_mod3 : t % 3 = 1)
    (hq_ne3 : q ≠ 3) (hr₁_ne3 : r₁ ≠ 3) (hr₂_ne3 : r₂ ≠ 3) (ht_ne3 : t ≠ 3) (ht5 : 5 ≤ t)
    (hr₁_neq : r₁ ≠ q) (ht_neq : t ≠ q) (hr₁_ner₂ : r₁ ≠ r₂) (hr₁_net : r₁ ≠ t) (hr₂_net : r₂ ≠ t)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h2q_3r1 : 2 * q < 3 * r₁ ^ 2) (hq_lt_2r₂ : q < 2 * r₂)
    (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr₂_dvd_t2 : r₂ ∣ t ^ 2 + t + 1) (ht_dvd_r2 : t ∣ r₂ ^ 2 + r₂ + 1)
    (hF : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t < 2 * n)
    (hm_fac : P.m = q * r₁ * r₂ * t * c₁) (hc₁_pos : 0 < c₁) (hσc1_lt : σ 1 (c₁ ^ 2) < 2 * c₁ ^ 2)
    (hr1sq_dvd : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (t ^ 2) * σ 1 (c₁ ^ 2))
    (hr1sq_nr2 : ¬ (r₁ ^ 2 ∣ σ 1 (r₂ ^ 2))) :
    (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos
  have hR2pos := hr₂_p.pos; have hTpos := ht_p.pos
  have ⟨j, hj⟩ := hr₂_dvd_t2
  have hr2_lt_3t3 : r₂ ^ 2 < 3 * t ^ 3 :=
    (phi3_mutual_reciprocity_bound ht5 (by rw [mul_comm]; exact hj) ht_dvd_r2).2
  have hcop3_q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq_p).mpr hq_ne3.symm
  have hcop3_r1 : Nat.Coprime 3 r₁ := (Nat.coprime_primes Nat.prime_three hr₁_p).mpr hr₁_ne3.symm
  have hcop3_r2 : Nat.Coprime 3 r₂ := (Nat.coprime_primes Nat.prime_three hr₂_p).mpr hr₂_ne3.symm
  have hcop3_t : Nat.Coprime 3 t := (Nat.coprime_primes Nat.prime_three ht_p).mpr ht_ne3.symm
  have hcop_qr1 : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
  have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
  have hcop_r1t : Nat.Coprime r₁ t := (Nat.coprime_primes hr₁_p ht_p).mpr hr₁_net
  have hcop_r1r2 : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_p hr₂_p).mpr hr₁_ner₂
  have _ := hr₂_net
  have h2r2_t2 : 2 * r₂ < t ^ 2 := two_mul_lt_sq_of_mod3_c2 ht_p ht_odd ht_mod3 hr₂_dvd_t2 hcop3_r2
  have hσc1_pos : 0 < σ 1 (c₁ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₁_pos 2).ne'⟩⟩
  -- Helpers for M1 (`2*q*r₁*t < r₂^2`), M2 (`2*r₁*r₂ < t^2`), H1 (`p*q^2*r₁^3*r₂^2*t^2 < 2*n`)
  have mkM1 : r₁ ∣ σ 1 (r₂ ^ 2) → 2 * q * r₁ * t < r₂ ^ 2 := fun hr1_r2 ↦ by
    have hd : q * r₁ * t ∣ r₂ ^ 2 + r₂ + 1 :=
      (hcop_qt.mul_left hcop_r1t).mul_dvd_of_dvd_of_dvd
        (hcop_qr1.mul_dvd_of_dvd_of_dvd hd2 (sigma_one_prime_sq_c2 hr₂_p ▸ hr1_r2)) ht_dvd_r2
    have h := two_mul_lt_sq_of_mod3_c2 hr₂_p hr₂_odd hr₂_mod3 hd ((hcop3_q.mul_right hcop3_r1).mul_right hcop3_t)
    linarith
  have mkM2 : r₁ ∣ σ 1 (t ^ 2) → 2 * r₁ * r₂ < t ^ 2 := fun hr1_t ↦ by
    have hd : r₁ * r₂ ∣ t ^ 2 + t + 1 :=
      hcop_r1r2.mul_dvd_of_dvd_of_dvd (sigma_one_prime_sq_c2 ht_p ▸ hr1_t) hr₂_dvd_t2
    have h := two_mul_lt_sq_of_mod3_c2 ht_p ht_odd ht_mod3 hd (hcop3_r1.mul_right hcop3_r2)
    linarith
  have mkH1 : r₁ ∣ σ 1 (c₁ ^ 2) → P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2 < 2 * n := fun hr1_c1 ↦ by
    have hr1_lt : r₁ < 2 * c₁ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc1_pos hr1_c1) hσc1_lt
    calc P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2
        = (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * r₁ := by ring
      _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * (2 * c₁ ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr1_lt (by positivity)
      _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
      _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac]
      _ = 2 * n := by rw [← hn1]
  by_cases hr1_r2 : r₁ ∣ σ 1 (r₂ ^ 2)
  · have hr1_tc1 : r₁ ∣ σ 1 (t ^ 2) * σ 1 (c₁ ^ 2) :=
      prime_dvd_of_sq_dvd_mul_c2 hr₁_p (by rwa [mul_assoc] at hr1sq_dvd) hr1sq_nr2
    have hM1 := mkM1 hr1_r2
    rcases hr₁_p.dvd_mul.mp hr1_tc1 with hr1_t | hr1_c1
    · -- Subcase 3: `r₁ ∣ σ(r₂^2) ∧ r₁ ∣ σ(t^2)`
      have hM2 := mkM2 hr1_t
      have hp9 : (2 ^ 4 * 2 ^ 2 * 2 ^ 2 * 361 ^ 5) * P.p ^ 9 < (127 ^ 5 * 3 ^ 4 * 2 ^ 2) * n ^ 2 := by
        have h1 := Nat.pow_le_pow_left h361 5
        have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 4 ≠ 0)
        have h3 := Nat.pow_lt_pow_left hM1 (by decide : 2 ≠ 0)
        have h4 := Nat.pow_lt_pow_left hM2 (by decide : 2 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hF (by decide : 2 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 8 * r₂ ^ 4 * t ^ 4) ?_
        calc (q ^ 10 * r₁ ^ 8 * r₂ ^ 4 * t ^ 4) * ((2 ^ 4 * 2 ^ 2 * 2 ^ 2 * 361 ^ 5) * P.p ^ 9)
            = (361 * P.p) ^ 5 * ((2 * q) ^ 4 * (2 * q * r₁ * t) ^ 2 * (2 * r₁ * r₂) ^ 2 *
                (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := by ring
          _ ≤ (127 * q ^ 2) ^ 5 * ((2 * q) ^ 4 * (2 * q * r₁ * t) ^ 2 * (2 * r₁ * r₂) ^ 2 *
                (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := Nat.mul_le_mul_right _ h1
          _ < (127 * q ^ 2) ^ 5 * ((3 * r₁ ^ 2) ^ 4 * (r₂ ^ 2) ^ 2 * (t ^ 2) ^ 2 * (2 * n) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5) (by positivity)
          _ = (q ^ 10 * r₁ ^ 8 * r₂ ^ 4 * t ^ 4) * ((127 ^ 5 * 3 ^ 4 * 2 ^ 2) * n ^ 2) := by ring
      exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
    · -- Subcase 4: `r₁ ∣ σ(r₂^2) ∧ r₁ ∣ σ(c₁^2)`
      have hH1 := mkH1 hr1_c1
      have hp9 : (2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9 < (127 ^ 7 * 3 ^ 4 * 2 ^ 4 * 3 ^ 2 * 2 ^ 2) * n ^ 2 := by
        have h1 := Nat.pow_le_pow_left h361 7
        have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 4 ≠ 0)
        have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
        have h4 := Nat.pow_lt_pow_left hr2_lt_3t3 (by decide : 2 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hM1 (by decide : 2 ≠ 0)
        have h6 := Nat.pow_lt_pow_left hH1 (by decide : 2 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 8 * r₂ ^ 8 * t ^ 6) ?_
        calc (q ^ 14 * r₁ ^ 8 * r₂ ^ 8 * t ^ 6) * ((2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9)
            = (361 * P.p) ^ 7 * ((2 * q) ^ 4 * q ^ 4 * (r₂ ^ 2) ^ 2 * (2 * q * r₁ * t) ^ 2 *
                (P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2) ^ 2) := by ring
          _ ≤ (127 * q ^ 2) ^ 7 * ((2 * q) ^ 4 * q ^ 4 * (r₂ ^ 2) ^ 2 * (2 * q * r₁ * t) ^ 2 *
                (P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2) ^ 2) := Nat.mul_le_mul_right _ h1
          _ < (127 * q ^ 2) ^ 7 * ((3 * r₁ ^ 2) ^ 4 * (2 * r₂) ^ 4 * (3 * t ^ 3) ^ 2 * (r₂ ^ 2) ^ 2 *
                (2 * n) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5) h6) (by positivity)
          _ = (q ^ 14 * r₁ ^ 8 * r₂ ^ 8 * t ^ 6) * ((127 ^ 7 * 3 ^ 4 * 2 ^ 4 * 3 ^ 2 * 2 ^ 2) * n ^ 2) := by ring
      exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  · have hr1sq_tc1 : r₁ ^ 2 ∣ σ 1 (t ^ 2) * σ 1 (c₁ ^ 2) :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr1_r2).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr1sq_dvd)
    by_cases hr1sq_t : r₁ ^ 2 ∣ σ 1 (t ^ 2)
    · -- Subcase 1: `r₁^2 ∣ σ(t^2)`
      have hM1sq : 2 * r₁ ^ 2 * r₂ < t ^ 2 := by
        have hd : r₁ ^ 2 * r₂ ∣ t ^ 2 + t + 1 :=
          (hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd (sigma_one_prime_sq_c2 ht_p ▸ hr1sq_t) hr₂_dvd_t2
        have h := two_mul_lt_sq_of_mod3_c2 ht_p ht_odd ht_mod3 hd ((hcop3_r1.pow_right 2).mul_right hcop3_r2)
        linarith
      have hp9 : (2 ^ 3 * 2 * 361 ^ 5) * P.p ^ 9 < (127 ^ 5 * 3 ^ 3 * 2 ^ 3 * 2 ^ 2) * n ^ 2 := by
        have h1 := Nat.pow_le_pow_left h361 5
        have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 3 ≠ 0)
        have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
        have h4 := Nat.pow_lt_pow_left hF (by decide : 2 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 6 * r₂ ^ 3 * t ^ 2) ?_
        calc (q ^ 10 * r₁ ^ 6 * r₂ ^ 3 * t ^ 2) * ((2 ^ 3 * 2 * 361 ^ 5) * P.p ^ 9)
            = (361 * P.p) ^ 5 * ((2 * q) ^ 3 * q ^ 3 * (2 * r₁ ^ 2 * r₂) *
                (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := by ring
          _ ≤ (127 * q ^ 2) ^ 5 * ((2 * q) ^ 3 * q ^ 3 * (2 * r₁ ^ 2 * r₂) *
                (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := Nat.mul_le_mul_right _ h1
          _ < (127 * q ^ 2) ^ 5 * ((3 * r₁ ^ 2) ^ 3 * (2 * r₂) ^ 3 * t ^ 2 * (2 * n) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) hM1sq) h4) (by positivity)
          _ = (q ^ 10 * r₁ ^ 6 * r₂ ^ 3 * t ^ 2) * ((127 ^ 5 * 3 ^ 3 * 2 ^ 3 * 2 ^ 2) * n ^ 2) := by ring
      exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
    · by_cases hr1_t : r₁ ∣ σ 1 (t ^ 2)
      · -- Subcase 5: `r₁ ∥ σ(t^2) ∧ r₁ ∣ σ(c₁^2)`
        have hr1_c1 : r₁ ∣ σ 1 (c₁ ^ 2) := prime_dvd_of_sq_dvd_mul_c2 hr₁_p hr1sq_tc1 hr1sq_t
        have hM2 := mkM2 hr1_t
        have hH1 := mkH1 hr1_c1
        have hp9 : (2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9 < (127 ^ 7 * 3 ^ 4 * 2 ^ 6 * 2 ^ 2) * n ^ 2 := by
          have h1 := Nat.pow_le_pow_left h361 7
          have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 4 ≠ 0)
          have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 6 ≠ 0)
          have h4 := Nat.pow_lt_pow_left hM2 (by decide : 2 ≠ 0)
          have h5 := Nat.pow_lt_pow_left hH1 (by decide : 2 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) ?_
          calc (q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) * ((2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9)
              = (361 * P.p) ^ 7 * ((2 * q) ^ 4 * q ^ 6 * (2 * r₁ * r₂) ^ 2 *
                  (P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2) ^ 2) := by ring
            _ ≤ (127 * q ^ 2) ^ 7 * ((2 * q) ^ 4 * q ^ 6 * (2 * r₁ * r₂) ^ 2 *
                  (P.p * q ^ 2 * r₁ ^ 3 * r₂ ^ 2 * t ^ 2) ^ 2) := Nat.mul_le_mul_right _ h1
            _ < (127 * q ^ 2) ^ 7 * ((3 * r₁ ^ 2) ^ 4 * (2 * r₂) ^ 6 * (t ^ 2) ^ 2 * (2 * n) ^ 2) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5) (by positivity)
            _ = (q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) * ((127 ^ 7 * 3 ^ 4 * 2 ^ 6 * 2 ^ 2) * n ^ 2) := by ring
        exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
      · -- Subcase 2: `r₁^2 ∣ σ(c₁^2)`
        have hr1sq_c1 : r₁ ^ 2 ∣ σ 1 (c₁ ^ 2) :=
          ((hr₁_p.coprime_iff_not_dvd.mpr hr1_t).pow_left 2).dvd_of_dvd_mul_left hr1sq_tc1
        have hr1sq_lt : r₁ ^ 2 < 2 * c₁ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσc1_pos hr1sq_c1) hσc1_lt
        have hH2 : P.p * q ^ 2 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2 < 2 * n := by
          calc P.p * q ^ 2 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2
              = (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * r₁ ^ 2 := by ring
            _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) * (2 * c₁ ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hr1sq_lt (by positivity)
            _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
            _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac]
            _ = 2 * n := by rw [← hn1]
        have hp9 : (2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9 < (127 ^ 7 * 3 ^ 4 * 2 ^ 6 * 2 ^ 2) * n ^ 2 := by
          have h1 := Nat.pow_le_pow_left h361 7
          have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 4 ≠ 0)
          have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 6 ≠ 0)
          have h4 := Nat.pow_lt_pow_left h2r2_t2 (by decide : 2 ≠ 0)
          have h5 := Nat.pow_lt_pow_left hH2 (by decide : 2 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) ?_
          calc (q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) * ((2 ^ 4 * 2 ^ 2 * 361 ^ 7) * P.p ^ 9)
              = (361 * P.p) ^ 7 * ((2 * q) ^ 4 * q ^ 6 * (2 * r₂) ^ 2 *
                  (P.p * q ^ 2 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2) ^ 2) := by ring
            _ ≤ (127 * q ^ 2) ^ 7 * ((2 * q) ^ 4 * q ^ 6 * (2 * r₂) ^ 2 *
                  (P.p * q ^ 2 * r₁ ^ 4 * r₂ ^ 2 * t ^ 2) ^ 2) := Nat.mul_le_mul_right _ h1
            _ < (127 * q ^ 2) ^ 7 * ((3 * r₁ ^ 2) ^ 4 * (2 * r₂) ^ 6 * (t ^ 2) ^ 2 * (2 * n) ^ 2) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) h5) (by positivity)
            _ = (q ^ 14 * r₁ ^ 8 * r₂ ^ 6 * t ^ 4) * ((127 ^ 7 * 3 ^ 4 * 2 ^ 6 * 2 ^ 2) * n ^ 2) := by ring
        exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9

/-- **[Maximal `Φ₃`-Chain Theorem — Block `C2-C` (`r₂ ∥ h ∧ ¬ (r₁ ∣ h)`)]**:
Exhausts all 7 exits of a maximal `Φ₃`-chain rooted at `r₂`, yielding either
`K^18 * rad(n)^18 < 511 * n^11` or `1675 * K^10 * rad(n)^18 < n^11`. -/
private theorem c2_r2_par_h_r1_ndvd_h_11_18
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hp101 : 101 ≤ P.p) (hq19 : 19 ≤ q) (hr₁11 : 11 ≤ r₁)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (h121q_133r1 : 121 * q ≤ 133 * r₁ ^ 2) (h2q_3r1 : 2 * q < 3 * r₁ ^ 2)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)) :
    ((P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11) ∨
    (1675 * (P.m / radical P.m) ^ 10 * (radical n) ^ 18 < n ^ 11) := by
  classical
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  obtain ⟨_, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos; have hR2pos := hr₂_p.pos
  have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hp_dvd_σq
  have ⟨k, hk⟩ := hp_dvd_quad
  -- Step 1: Pick a maximal `ValidChain` `L`
  have hlen_le : ∀ M, ValidChain P r₂ M → M.length ≤ P.m.primeFactors.card := by
    intro M ⟨_, _, hnodup, hv, _⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun x hx ↦ (hv x (List.mem_toFinset.mp hx)).1
  have hbase_valid : ValidChain P r₂ [r₂] := by
    refine ⟨List.cons_ne_nil r₂ [], rfl, List.nodup_singleton r₂, ?_, .singleton r₂⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨hr₂_mem, by omega, hf₂1, hr₂_h, hr₂_sq_nh⟩
  have h1_le_card : 1 ≤ P.m.primeFactors.card := Finset.card_pos.mpr ⟨r₂, hr₂_mem⟩
  let Plen : ℕ → Prop := fun len ↦ ∃ M, M.length = len ∧ ValidChain P r₂ M
  have hmax_spec : Plen (Nat.findGreatest Plen P.m.primeFactors.card) :=
    Nat.findGreatest_spec h1_le_card ⟨[r₂], rfl, hbase_valid⟩
  obtain ⟨L, hL_len, hne, hL_head, hL_nodup, hL_val, hL_chain⟩ := hmax_spec
  have hL_max : ∀ M, ValidChain P r₂ M → M.length ≤ L.length := fun M hM ↦ by
    rw [hL_len]; exact Nat.le_findGreatest (hlen_le M hM) ⟨M, rfl, hM⟩
  -- Basic properties of `L`, `p_last`, `P_prod`
  set p_last : ℕ := L.getLast hne
  set P_prod : ℕ := L.prod
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hL_val x hx).1,
     odd_of_mem_m_primeFactors_oc hodd P (hL_val x hx).1, (hL_val x hx).2.1⟩
  have hP_pos : 0 < P_prod := list_prod_pos_c2 fun x hx ↦ (hL_pr x hx).1.pos
  have hP_dvd_h : P_prod ∣ P.s * P.v ^ 2 :=
    list_prod_dvd_of_nodup_primes_c2 hL_nodup fun x hx ↦ ⟨(hL_pr x hx).1, (hL_val x hx).2.2.2.1⟩
  have h2P_le_p1 : 2 * P_prod ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos hP_dvd_h; linarith
  have hP_dvd_m : P_prod ∣ P.m :=
    list_prod_dvd_of_nodup_primes_c2 hL_nodup fun x hx ↦
      ⟨(hL_pr x hx).1, Nat.dvd_of_mem_primeFactors (hL_val x hx).1⟩
  have hcop_q_P : Nat.Coprime q P_prod := list_coprime_prod_c2 fun x hx ↦
    (Nat.coprime_primes hq_p (hL_pr x hx).1).mpr fun h ↦ hq_nh (h ▸ (hL_val x hx).2.2.2.1)
  have hcop_r1_P : Nat.Coprime r₁ P_prod := list_coprime_prod_c2 fun x hx ↦
    (Nat.coprime_primes hr₁_p (hL_pr x hx).1).mpr fun h ↦ hr₁_nh (h ▸ (hL_val x hx).2.2.2.1)
  have hcop_qr1 : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
  have hqr1P_dvd : q * r₁ * P_prod ∣ P.m :=
    (hcop_q_P.symm.mul_right hcop_r1_P.symm).symm.mul_dvd_of_dvd_of_dvd
      (hcop_qr1.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      hP_dvd_m
  set c_L : ℕ := P.m / (q * r₁ * P_prod)
  have hm_fac : P.m = q * r₁ * P_prod * c_L := (Nat.mul_div_cancel' hqr1P_dvd).symm
  have hcL_pos : 0 < c_L := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_cL : Nat.Coprime (q * r₁ * P_prod) c_L := by
    have hnq : ¬ (q ∣ c_L) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * P_prod * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c_L) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * P_prod * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hcop_P_cL : Nat.Coprime P_prod c_L := (list_coprime_prod_c2 fun x hx ↦
      ((hL_pr x hx).1.coprime_iff_not_dvd.mpr fun ⟨w, hw⟩ ↦ by
        obtain ⟨R, hR⟩ := List.dvd_prod hx
        have h2 : x ^ 2 ∣ P.m := ⟨q * r₁ * R * w, by rw [hm_fac, hw]; dsimp only [P_prod]; rw [hR]; ring⟩
        have hfx := (hL_val x hx).2.2.1
        have := ((hL_pr x hx).1.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega).symm).symm
    exact ((hq_p.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_p.coprime_iff_not_dvd.mpr hnr1)).mul_left hcop_P_cL
  have hσcL_lt : σ 1 (c_L ^ 2) < 2 * c_L ^ 2 := by
    have hcL_dvd : c_L ∣ P.m := ⟨q * r₁ * P_prod, by rw [hm_fac, mul_comm]⟩
    have hdiv : P.m / c_L = q * r₁ * P_prod := by rw [hm_fac, Nat.mul_div_cancel _ hcL_pos]
    exact sigma_coprime_dvd_m_sq_lt_two_mul_c2 P hα1 hcL_dvd (by rw [hdiv]; exact hcop_cL.symm)
  have hσcL_pos : 0 < σ 1 (c_L ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hcL_pos 2).ne'⟩⟩
  have hh_dvd_PcL : P.s * P.v ^ 2 ∣ P_prod * c_L ^ 2 := by
    have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (P_prod ^ 2 * c_L ^ 2)) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (P_prod ^ 2 * c_L ^ 2)) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
    have h3 := ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
    exact dvd_prod_mul_of_dvd_prod_sq_mul_c2 (fun x hx ↦ ⟨(hL_pr x hx).1, (hL_val x hx).2.2.2.2⟩) h3
  have hMain : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod < 2 * n := by
    have hh_le : P.s * P.v ^ 2 ≤ P_prod * c_L ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd_PcL
    calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod = P.p * (q ^ 2 * r₁ ^ 2 * P_prod) * P.p := by ring
      _ < P.p * (q ^ 2 * r₁ ^ 2 * P_prod) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
      _ = 2 * P.p * (q ^ 2 * r₁ ^ 2 * P_prod) * (P.s * P.v ^ 2) := by rw [hp1]; ring
      _ ≤ 2 * P.p * (q ^ 2 * r₁ ^ 2 * P_prod) * (P_prod * c_L ^ 2) := Nat.mul_le_mul_left _ hh_le
      _ = 2 * (P.p * (q * r₁ * P_prod * c_L) ^ 2) := by ring
      _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac]
      _ = 2 * n := by rw [← hn1]
  have hIA : 2 * r₂ ^ 2 ≤ 3 * P_prod * p_last := by
    have := phi3Chain_inv_IA hL_chain hne hL_pr; rwa [hL_head] at this
  have hplast_mem : p_last ∈ L := List.getLast_mem hne
  have hplast_val := hL_val p_last hplast_mem
  have hplast_p : p_last.Prime := Nat.prime_of_mem_primeFactors hplast_val.1
  have hplast_pos : 0 < p_last := hplast_p.pos
  -- Step 2: Since `p_last ∥ h` and `e_{p_last} = 1`, pick `u ∈ P.m.primeFactors`, `u ≠ p_last`, `p_last ∣ σ(u^(2*e_u))`
  obtain ⟨u, hu_mem, hu_ne_last, hlast_dvd_σu⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_c2 P hα1 hplast_val.1 hplast_val.2.2.2.1 hplast_val.2.2.2.2
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
  have heu_pos : 1 ≤ P.m.factorization u :=
    (hu_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hu_mem)
  -- Exit 1: `2 ≤ e_u` => `1675 * K^10 * rad^18 < n^11`
  by_cases heu2 : 2 ≤ P.m.factorization u
  · right
    have h54last : 54 * p_last < K ^ 4 := uniform_fiftyfour_lt_K_pow4_c2 hodd hperf P hu_mem heu2 hlast_dvd_σu
    have hB : 18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < n * K ^ 4 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
      calc 2 * (18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2)
          = 18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * (2 * r₂ ^ 2) := by ring
        _ ≤ 18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * (3 * P_prod * p_last) := Nat.mul_le_mul_left _ hIA
        _ = (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) * (54 * p_last) := by ring
        _ < (2 * n) * K ^ 4 := Nat.mul_lt_mul_of_lt_of_lt hMain h54last
        _ = 2 * (n * K ^ 4) := by ring
    have hp9K : (361 ^ 5 * 121 ^ 2 * 18 ^ 2) * P.p ^ 9 < (127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 2 * K ^ 8 := by
      have h1 := Nat.pow_le_pow_left h361 5
      have h2 := Nat.pow_le_pow_left h121q_133r1 2
      have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hB (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 4 * r₂ ^ 4) ?_
      calc (q ^ 10 * r₁ ^ 4 * r₂ ^ 4) * ((361 ^ 5 * 121 ^ 2 * 18 ^ 2) * P.p ^ 9)
          = (361 * P.p) ^ 5 * (121 * q) ^ 2 * (q ^ 4 * (18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * (133 * r₁ ^ 2) ^ 2 * (q ^ 4 * (18 * P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2) ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ < (127 * q ^ 2) ^ 5 * (133 * r₁ ^ 2) ^ 2 * ((2 * r₂) ^ 4 * (n * K ^ 4) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h3 h4) (by positivity)
        _ = (q ^ 10 * r₁ ^ 4 * r₂ ^ 4) * ((127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 2 * K ^ 8) := by ring
    have hK10 : (361 ^ 5 * 121 ^ 2 * 18 ^ 2) * K ^ 10 * (radical n) ^ 18 <
        (127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 11 := by
      refine Nat.lt_of_mul_lt_mul_left (a := K ^ 8) ?_
      calc K ^ 8 * ((361 ^ 5 * 121 ^ 2 * 18 ^ 2) * K ^ 10 * (radical n) ^ 18)
          = (361 ^ 5 * 121 ^ 2 * 18 ^ 2) * (K ^ 2 * (radical n) ^ 2) ^ 9 := by ring
        _ = (361 ^ 5 * 121 ^ 2 * 18 ^ 2) * (P.p * n) ^ 9 := by rw [hK2_eq]
        _ = ((361 ^ 5 * 121 ^ 2 * 18 ^ 2) * P.p ^ 9) * n ^ 9 := by ring
        _ < ((127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 2 * K ^ 8) * n ^ 9 :=
            Nat.mul_lt_mul_of_pos_right hp9K (pow_pos hperf.2 9)
        _ = K ^ 8 * ((127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 11) := by ring
    have hcoef : 1675 * (127 ^ 5 * 133 ^ 2 * 2 ^ 4) ≤ 361 ^ 5 * 121 ^ 2 * 18 ^ 2 := by norm_num
    refine Nat.lt_of_mul_lt_mul_left (a := 127 ^ 5 * 133 ^ 2 * 2 ^ 4) ?_
    calc (127 ^ 5 * 133 ^ 2 * 2 ^ 4) * (1675 * K ^ 10 * (radical n) ^ 18)
        = (1675 * (127 ^ 5 * 133 ^ 2 * 2 ^ 4)) * K ^ 10 * (radical n) ^ 18 := by ring
      _ ≤ (361 ^ 5 * 121 ^ 2 * 18 ^ 2) * K ^ 10 * (radical n) ^ 18 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
      _ < (127 ^ 5 * 133 ^ 2 * 2 ^ 4) * n ^ 11 := hK10
  -- Exits 2–7: `e_u = 1` => `p_last ∣ u^2 + u + 1` => `p_last % 3 = 1` => Chain Invariant (I-B)!
  left
  have heu1 : P.m.factorization u = 1 := by omega
  have hlast_dvd_u2 : p_last ∣ u ^ 2 + u + 1 := by rwa [heu1, mul_one, sigma_one_prime_sq_c2 hu_p] at hlast_dvd_σu
  have hlast_mod3 : p_last % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2 hplast_p hplast_val.2.1 hlast_dvd_u2
  have hIB : 2 ^ (L.length - 1) * r₂ ^ 2 ≤ P_prod * p_last := by
    have := phi3Chain_inv_IB hL_chain hne hL_pr hlast_mod3; rwa [hL_head] at this
  have hr2sq_le : r₂ ^ 2 ≤ P_prod * p_last :=
    le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)) hIB
  have hall_mod3 : ∀ x ∈ L, x % 3 = 1 :=
    phi3Chain_all_mod3_eq_one hL_chain hne (fun x hx ↦ ⟨(hL_pr x hx).1, (hL_pr x hx).2.2⟩) hlast_mod3
  -- Helper: from `P.p^2 * q^2 * r₁^2 * r₂^2 < C * n` with `C ≤ 26`, conclude `K^18 * rad^18 < 511 * n^11`
  have finish_from_p2q2r1r2 : ∀ C : ℕ, C ≤ 26 → P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < C * n →
      K ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := fun C hC26 hB ↦ by
    have hB26 : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < 26 * n :=
      lt_of_lt_of_le hB (Nat.mul_le_mul_right n hC26)
    have hp9 : (2 ^ 2 * 361 ^ 5) * P.p ^ 9 < (127 ^ 5 * 3 ^ 2 * 2 ^ 4 * 26 ^ 2) * n ^ 2 := by
      have h1 := Nat.pow_le_pow_left h361 5
      have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 2 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hB26 (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 4 * r₂ ^ 4) ?_
      calc (q ^ 10 * r₁ ^ 4 * r₂ ^ 4) * ((2 ^ 2 * 361 ^ 5) * P.p ^ 9)
          = (361 * P.p) ^ 5 * ((2 * q) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * ((2 * q) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2) ^ 2) :=
            Nat.mul_le_mul_right _ h1
        _ < (127 * q ^ 2) ^ 5 * ((3 * r₁ ^ 2) ^ 2 * (2 * r₂) ^ 4 * (26 * n) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) (by positivity)
        _ = (q ^ 10 * r₁ ^ 4 * r₂ ^ 4) * ((127 ^ 5 * 3 ^ 2 * 2 ^ 4 * 26 ^ 2) * n ^ 2) := by ring
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  -- Exit 2: `u = 3` => `p_last = 13`
  by_cases hu3 : u = 3
  · rw [hu3] at hlast_dvd_u2
    have hlast13 : p_last = 13 := (Nat.prime_dvd_prime_iff_eq hplast_p (by norm_num)).mp hlast_dvd_u2
    have hB : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < 26 * n := by
      calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2
          ≤ P.p ^ 2 * q ^ 2 * r₁ ^ 2 * (P_prod * p_last) := Nat.mul_le_mul_left _ hr2sq_le
        _ = 13 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) := by rw [hlast13]; ring
        _ < 13 * (2 * n) := Nat.mul_lt_mul_of_pos_left hMain (by decide)
        _ = 26 * n := by ring
    exact finish_from_p2q2r1r2 26 le_rfl hB
  -- Exit 3: `u = q`
  by_cases huq : u = q
  · rw [huq] at hlast_dvd_u2
    have hlast_nep : p_last ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hplast_val.1)
    have h2p_last : 2 * P.p * p_last < 3 * q ^ 2 := by
      have hle := Nat.le_of_dvd (by omega)
        (((Nat.coprime_primes P.hp_prime hplast_p).mpr hlast_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd_quad hlast_dvd_u2)
      exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle)
        (two_mul_quad_lt_three_sq_c2 hq_p hq_odd)
    have hB : P.p ^ 3 * r₁ ^ 2 * r₂ ^ 2 < 3 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
      calc 2 * (P.p ^ 3 * r₁ ^ 2 * r₂ ^ 2)
          ≤ 2 * (P.p ^ 3 * r₁ ^ 2 * (P_prod * p_last)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr2sq_le)
        _ = (2 * P.p * p_last) * (P.p ^ 2 * r₁ ^ 2 * P_prod) := by ring
        _ < (3 * q ^ 2) * (P.p ^ 2 * r₁ ^ 2 * P_prod) := Nat.mul_lt_mul_of_pos_right h2p_last (by positivity)
        _ = 3 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hMain (by decide)
        _ = 2 * (3 * n) := by ring
    have hp9 : (2 ^ 2 * 361 ^ 3) * P.p ^ 9 < (127 ^ 3 * 3 ^ 2 * 2 ^ 4 * 3 ^ 2) * n ^ 2 := by
      have h1 := Nat.pow_le_pow_left h361 3
      have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 2 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hB (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 6 * r₁ ^ 4 * r₂ ^ 4) ?_
      calc (q ^ 6 * r₁ ^ 4 * r₂ ^ 4) * ((2 ^ 2 * 361 ^ 3) * P.p ^ 9)
          = (361 * P.p) ^ 3 * ((2 * q) ^ 2 * q ^ 4 * (P.p ^ 3 * r₁ ^ 2 * r₂ ^ 2) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 3 * ((2 * q) ^ 2 * q ^ 4 * (P.p ^ 3 * r₁ ^ 2 * r₂ ^ 2) ^ 2) := Nat.mul_le_mul_right _ h1
        _ < (127 * q ^ 2) ^ 3 * ((3 * r₁ ^ 2) ^ 2 * (2 * r₂) ^ 4 * (3 * n) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4) (by positivity)
        _ = (q ^ 6 * r₁ ^ 4 * r₂ ^ 4) * ((127 ^ 3 * 3 ^ 2 * 2 ^ 4 * 3 ^ 2) * n ^ 2) := by ring
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  -- Exit 4: `u = r₁`
  by_cases hur1 : u = r₁
  · rw [hur1] at hlast_dvd_u2
    have hlast_neq : p_last ≠ q := fun h ↦ hq_nh (h ▸ hplast_val.2.2.2.1)
    have h2q_last : 2 * q * p_last < 3 * r₁ ^ 2 := by
      have hle := Nat.le_of_dvd (by omega)
        (((Nat.coprime_primes hq_p hplast_p).mpr hlast_neq.symm).mul_dvd_of_dvd_of_dvd hd1 hlast_dvd_u2)
      exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle)
        (two_mul_quad_lt_three_sq_c2 hr₁_p hr₁_odd)
    have hB : P.p ^ 2 * q ^ 3 * r₂ ^ 2 < 3 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
      calc 2 * (P.p ^ 2 * q ^ 3 * r₂ ^ 2)
          ≤ 2 * (P.p ^ 2 * q ^ 3 * (P_prod * p_last)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr2sq_le)
        _ = (2 * q * p_last) * (P.p ^ 2 * q ^ 2 * P_prod) := by ring
        _ < (3 * r₁ ^ 2) * (P.p ^ 2 * q ^ 2 * P_prod) := Nat.mul_lt_mul_of_pos_right h2q_last (by positivity)
        _ = 3 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hMain (by decide)
        _ = 2 * (3 * n) := by ring
    have hp9 : 361 ^ 5 * P.p ^ 9 < (127 ^ 5 * 2 ^ 4 * 3 ^ 2) * n ^ 2 := by
      have h1 := Nat.pow_le_pow_left h361 5
      have h2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hB (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₂ ^ 4) ?_
      calc (q ^ 10 * r₂ ^ 4) * (361 ^ 5 * P.p ^ 9)
          = (361 * P.p) ^ 5 * (q ^ 4 * (P.p ^ 2 * q ^ 3 * r₂ ^ 2) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * (q ^ 4 * (P.p ^ 2 * q ^ 3 * r₂ ^ 2) ^ 2) := Nat.mul_le_mul_right _ h1
        _ < (127 * q ^ 2) ^ 5 * ((2 * r₂) ^ 4 * (3 * n) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 h3) (by positivity)
        _ = (q ^ 10 * r₂ ^ 4) * ((127 ^ 5 * 2 ^ 4 * 3 ^ 2) * n ^ 2) := by ring
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  -- Now `u ∉ {3, q, r₁}`, so `5 ≤ u` and `2 * p_last < 3 * u^2`
  have hu5 : 5 ≤ u := by have := hu_p.two_le; have := Nat.odd_iff.mp hu_odd; omega
  have h2last_3u2 : 2 * p_last < 3 * u ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hlast_dvd_u2))
      (two_mul_quad_lt_three_sq_c2 hu_p hu_odd)
  -- Exit 5: `¬ (u ∣ h)`
  by_cases hu_h : u ∣ P.s * P.v ^ 2
  swap
  · have hcop_u_qr1P : Nat.Coprime u (q * r₁ * P_prod) := by
      have h1 : Nat.Coprime u q := (Nat.coprime_primes hu_p hq_p).mpr huq
      have h2 : Nat.Coprime u r₁ := (Nat.coprime_primes hu_p hr₁_p).mpr hur1
      have h3 : Nat.Coprime u P_prod := list_coprime_prod_c2 fun x hx ↦
        (Nat.coprime_primes hu_p (hL_pr x hx).1).mpr fun h ↦ hu_h (h ▸ (hL_val x hx).2.2.2.1)
      exact (h1.mul_right h2).mul_right h3
    have hu_dvd_cL : u ∣ c_L :=
      hcop_u_qr1P.dvd_of_dvd_mul_left (hm_fac ▸ Nat.dvd_of_mem_primeFactors hu_mem)
    obtain ⟨c_Lu, hcLu⟩ := hu_dvd_cL
    have hcLu_pos : 0 < c_Lu := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hcLu; omega
    have hh_dvd_u : P.s * P.v ^ 2 ∣ P_prod * c_Lu ^ 2 := by
      have h1 : P.s * P.v ^ 2 ∣ u ^ 2 * (P_prod * c_Lu ^ 2) := by
        rw [show u ^ 2 * (P_prod * c_Lu ^ 2) = P_prod * (u * c_Lu) ^ 2 by ring, ← hcLu]; exact hh_dvd_PcL
      exact ((hu_p.coprime_iff_not_dvd.mpr hu_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
    have hMain_u : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2 < 2 * n := by
      have hh_le : P.s * P.v ^ 2 ≤ P_prod * c_Lu ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd_u
      calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2 = P.p * (q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2) * P.p := by ring
        _ < P.p * (q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = 2 * P.p * (q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2) * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * P.p * (q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2) * (P_prod * c_Lu ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (P.p * (q * r₁ * P_prod * (u * c_Lu)) ^ 2) := by ring
        _ = 2 * (P.p * P.m ^ 2) := by rw [← hcLu, ← hm_fac]
        _ = 2 * n := by rw [← hn1]
    have hB : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2 < 3 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
      calc 2 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ^ 2)
          ≤ 2 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * (P_prod * p_last)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr2sq_le)
        _ = (2 * p_last) * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) := by ring
        _ < (3 * u ^ 2) * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod) :=
            Nat.mul_lt_mul_of_pos_right h2last_3u2 (by positivity)
        _ = 3 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * P_prod * u ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hMain_u (by decide)
        _ = 2 * (3 * n) := by ring
    exact finish_from_p2q2r1r2 3 (by decide) hB
  -- Exit 6: `u ^ 2 ∣ h` => IMPOSSIBLE!
  by_cases hu_sq_h : u ^ 2 ∣ P.s * P.v ^ 2
  · exfalso
    have hcop_P_u : Nat.Coprime P_prod u := (list_coprime_prod_c2 fun x hx ↦
      (Nat.coprime_primes hu_p (hL_pr x hx).1).mpr fun h ↦ (hL_val x hx).2.2.2.2 (h ▸ hu_sq_h)).symm
    have h2Pu2 : 2 * P_prod * u ^ 2 ≤ P.p + 1 := by
      have := Nat.le_of_dvd hh_pos ((hcop_P_u.pow_right 2).mul_dvd_of_dvd_of_dvd hP_dvd_h hu_sq_h)
      linarith
    by_cases hlen2 : 2 ≤ L.length
    · have h2r2_Pp : 2 * r₂ ^ 2 ≤ P_prod * p_last := by
        have h2pow : 2 ≤ 2 ^ (L.length - 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (L.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans (Nat.mul_le_mul_right _ h2pow) hIB
      have h8r2 : 8 * r₂ ^ 2 < 3 * (P.p + 1) := by
        calc 8 * r₂ ^ 2 = 4 * (2 * r₂ ^ 2) := by ring
          _ ≤ 4 * (P_prod * p_last) := Nat.mul_le_mul_left 4 h2r2_Pp
          _ = 2 * P_prod * (2 * p_last) := by ring
          _ < 2 * P_prod * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2last_3u2 (by positivity)
          _ = 3 * (2 * P_prod * u ^ 2) := by ring
          _ ≤ 3 * (P.p + 1) := Nat.mul_le_mul_left 3 h2Pu2
      have hcontra : (8 * 361 * 101) * P.p < (3 * 508 * 102) * P.p := by
        calc (8 * 361 * 101) * P.p = 8 * 101 * (361 * P.p) := by ring
          _ < 8 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
          _ = 508 * 101 * (8 * r₂ ^ 2) := by ring
          _ < 508 * 101 * (3 * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left h8r2 (by positivity)
          _ = 3 * 508 * (101 * (P.p + 1)) := by ring
          _ ≤ 3 * 508 * (102 * P.p) := Nat.mul_le_mul_left _ hp1_le
          _ = (3 * 508 * 102) * P.p := by ring
      have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
    · -- `L.length = 1`, so `L = [r₂]`
      have hL1 : L = [r₂] := by
        cases L with
        | nil => exact absurd rfl hne
        | cons a t =>
          cases t with
          | nil => simp only [List.head_cons] at hL_head; rw [hL_head]
          | cons _ _ => simp only [List.length_cons] at hlen2; omega
      have hP_eq : P_prod = r₂ := by change L.prod = r₂; rw [hL1]; simp
      have hlast_eq : p_last = r₂ := by change L.getLast hne = r₂; subst hL1; rfl
      have h25r2_31u2 : 25 * r₂ ≤ 31 * u ^ 2 := by
        have hle : r₂ ≤ u ^ 2 + u + 1 := by rw [← hlast_eq]; exact Nat.le_of_dvd (by omega) hlast_dvd_u2
        have hid : 25 * (u ^ 2 + u + 1) + (u - 5) * (6 * u + 5) = 31 * u ^ 2 := by zify [hu5]; ring
        omega
      have h50r2 : 50 * r₂ ^ 2 ≤ 31 * (P.p + 1) := by
        calc 50 * r₂ ^ 2 = 2 * r₂ * (25 * r₂) := by ring
          _ ≤ 2 * r₂ * (31 * u ^ 2) := Nat.mul_le_mul_left _ h25r2_31u2
          _ = 31 * (2 * P_prod * u ^ 2) := by rw [hP_eq]; ring
          _ ≤ 31 * (P.p + 1) := Nat.mul_le_mul_left 31 h2Pu2
      have hcontra : (50 * 361 * 101) * P.p < (31 * 508 * 102) * P.p := by
        calc (50 * 361 * 101) * P.p = 50 * 101 * (361 * P.p) := by ring
          _ < 50 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
          _ = 508 * 101 * (50 * r₂ ^ 2) := by ring
          _ ≤ 508 * 101 * (31 * (P.p + 1)) := Nat.mul_le_mul_left _ h50r2
          _ = 31 * 508 * (101 * (P.p + 1)) := by ring
          _ ≤ 31 * 508 * (102 * P.p) := Nat.mul_le_mul_left _ hp1_le
          _ = (31 * 508 * 102) * P.p := by ring
      have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
  -- Exit 7: `u ∥ h`, `u ∉ {3, q, r₁}` => by maximality of `L`, `u ∈ L`!
  have hu_in_L : u ∈ L := by
    by_contra hu_not
    have hvalid_ext : ValidChain P r₂ (L ++ [u]) := by
      refine ⟨List.append_ne_nil_of_left_ne_nil hne [u], ?_, ?_, ?_,
        phi3Chain_append_singleton hL_chain hne hlast_dvd_u2⟩
      · rw [List.head_append_of_ne_nil hne, hL_head]
      · refine List.nodup_append.mpr ⟨hL_nodup, List.nodup_singleton u, fun a ha b hb ↦ ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact fun h ↦ hu_not (h ▸ ha)
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxu
        · exact hL_val x hxL
        · simp only [List.mem_singleton] at hxu; subst hxu
          exact ⟨hu_mem, hu3, heu1, hu_h, hu_sq_h⟩
    have hle := hL_max (L ++ [u]) hvalid_ext
    simp only [List.length_append, List.length_singleton] at hle
    omega
  obtain ⟨L₁, L₂, hL_split⟩ := List.append_of_mem hu_in_L
  have hL₂_ne : L₂ ≠ [] := by
    intro h0
    have hlu : p_last = u := by
      change L.getLast hne = u
      simp only [hL_split, h0, List.getLast_append_singleton]
    exact hu_ne_last hlu.symm
  -- Exit 7a: `L₁ ≠ []` => IMPOSSIBLE!
  by_cases hL₁_ne : L₁ ≠ []
  · exfalso
    have hchain_sp := phi3Chain_split (hL_split ▸ hL_chain)
    have hL₁_chain := hchain_sp.1
    have huL₂_chain := hchain_sp.2.1
    set a : ℕ := L₁.getLast hL₁_ne
    have ha_dvd_u2 : a ∣ u ^ 2 + u + 1 := hchain_sp.2.2 hL₁_ne
    have hL₁_sub : ∀ x ∈ L₁, x ∈ L := fun x hx ↦ hL_split ▸ List.mem_append_left _ hx
    have huL₂_sub : ∀ x ∈ u :: L₂, x ∈ L := fun x hx ↦ hL_split ▸ List.mem_append_right _ hx
    have ha_in_L₁ : a ∈ L₁ := List.getLast_mem hL₁_ne
    have ha_pr := hL_pr a (hL₁_sub a ha_in_L₁)
    have hplast_eq_uL₂ : p_last = (u :: L₂).getLast (List.cons_ne_nil u L₂) := by
      change L.getLast hne = _
      simp only [hL_split, List.getLast_append_of_ne_nil _ (List.cons_ne_nil u L₂)]
    have hplast_in_L₂ : p_last ∈ L₂ := by
      rw [hplast_eq_uL₂, List.getLast_cons hL₂_ne]; exact List.getLast_mem hL₂_ne
    have ha_ne_last : a ≠ p_last := by
      have hnd := hL_split ▸ hL_nodup
      rw [List.nodup_append] at hnd
      exact hnd.2.2 a ha_in_L₁ p_last (List.mem_cons_of_mem u hplast_in_L₂)
    have hu_mod3 : u % 3 = 1 := hall_mod3 u hu_in_L
    have ha_mod3 : a % 3 = 1 := hall_mod3 a (hL₁_sub a ha_in_L₁)
    have h2alast_u2 : 2 * a * p_last < u ^ 2 := by
      have hcop_al : Nat.Coprime a p_last := (Nat.coprime_primes ha_pr.1 hplast_p).mpr ha_ne_last
      have hcop3_a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_pr.1).mpr ha_pr.2.2.symm
      have hcop3_l : Nat.Coprime 3 p_last := (Nat.coprime_primes Nat.prime_three hplast_p).mpr hplast_val.2.1.symm
      have hd : a * p_last ∣ u ^ 2 + u + 1 := hcop_al.mul_dvd_of_dvd_of_dvd ha_dvd_u2 hlast_dvd_u2
      have h := two_mul_lt_sq_of_mod3_c2 hu_p hu_odd hu_mod3 hd (hcop3_a.mul_right hcop3_l)
      linarith
    have hL₁_head : L₁.head hL₁_ne = r₂ := by
      rw [← hL_head]
      simp only [hL_split, List.head_append_of_ne_nil hL₁_ne]
    have hIB1 : r₂ ^ 2 ≤ L₁.prod * a := by
      have h := phi3Chain_inv_IB hL₁_chain hL₁_ne (fun x hx ↦ hL_pr x (hL₁_sub x hx)) ha_mod3
      rw [hL₁_head] at h
      exact le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)) h
    have hIB2 : 2 * u ≤ L₂.prod * p_last := by
      have h := phi3Chain_inv_IB_tail huL₂_chain (fun x hx ↦ hL_pr x (huL₂_sub x hx))
        (by rwa [← hplast_eq_uL₂])
      rw [← hplast_eq_uL₂] at h
      have hlen_pos : 1 ≤ L₂.length := List.length_pos_of_ne_nil hL₂_ne
      have h2pow : 2 ≤ 2 ^ L₂.length := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ L₂.length := Nat.pow_le_pow_right (by decide) hlen_pos
      exact le_trans (Nat.mul_le_mul_right u h2pow) h
    have hP_eq : P_prod = L₁.prod * u * L₂.prod := by
      change L.prod = _; rw [hL_split, List.prod_append, List.prod_cons]; ring
    have hL1L2_pos : 0 < L₁.prod * L₂.prod :=
      Nat.mul_pos (list_prod_pos_c2 fun x hx ↦ (hL_pr x (hL₁_sub x hx)).1.pos)
        (list_prod_pos_c2 fun x hx ↦ (hL_pr x (huL₂_sub x (List.mem_cons_of_mem u hx))).1.pos)
    have h4r2_lt_P : 4 * r₂ ^ 2 < P_prod := by
      refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
      calc 4 * r₂ ^ 2 * u = 2 * (r₂ ^ 2 * (2 * u)) := by ring
        _ ≤ 2 * ((L₁.prod * a) * (L₂.prod * p_last)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hIB1 hIB2)
        _ = (L₁.prod * L₂.prod) * (2 * a * p_last) := by ring
        _ < (L₁.prod * L₂.prod) * u ^ 2 := Nat.mul_lt_mul_of_pos_left h2alast_u2 hL1L2_pos
        _ = (L₁.prod * u * L₂.prod) * u := by ring
        _ = P_prod * u := by rw [← hP_eq]
    have h8r2 : 8 * r₂ ^ 2 < P.p + 1 := by linarith
    have hcontra : (8 * 361 * 101) * P.p < (508 * 102) * P.p := by
      calc (8 * 361 * 101) * P.p = 8 * 101 * (361 * P.p) := by ring
        _ < 8 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
        _ = 508 * 101 * (8 * r₂ ^ 2) := by ring
        _ < 508 * 101 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left h8r2 (by positivity)
        _ = 508 * (101 * (P.p + 1)) := by ring
        _ ≤ 508 * (102 * P.p) := Nat.mul_le_mul_left 508 hp1_le
        _ = (508 * 102) * P.p := by ring
    have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
  -- Exit 7b: `L₁ = []`, so `u = r₂`, `L = r₂ :: L₂` (`L₂ ≠ []`), `p_last ∣ r₂^2 + r₂ + 1`!
  push Not at hL₁_ne
  subst hL₁_ne
  simp only [List.nil_append] at hL_split
  have hu_eq_r2 : u = r₂ := by rw [← hL_head]; simp only [hL_split, List.head_cons]
  subst u
  -- Write `L₂ = p₁ :: tail₂`
  obtain ⟨p₁, tail₂, hL₂_eq⟩ := List.exists_cons_of_ne_nil hL₂_ne
  have hL_eq_cons : L = r₂ :: p₁ :: tail₂ := by rw [hL_split, hL₂_eq]
  have hr₂_mod3 : r₂ % 3 = 1 := hall_mod3 r₂ (hL_split ▸ List.mem_cons_self ..)
  have hp₁_in_L : p₁ ∈ L := hL_eq_cons ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hp₁_pr := hL_pr p₁ hp₁_in_L
  have hp₁_mod3 : p₁ % 3 = 1 := hall_mod3 p₁ hp₁_in_L
  have hr₂_dvd_p1 : r₂ ∣ p₁ ^ 2 + p₁ + 1 := by
    have hc := hL_eq_cons ▸ hL_chain
    cases hc with
    | cons h _ => exact h
  have h2r2_p1sq : 2 * r₂ < p₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2 hp₁_pr.1 hp₁_pr.2.1 hp₁_mod3 hr₂_dvd_p1
      ((Nat.coprime_primes Nat.prime_three hr₂_p).mpr (by omega))
  -- Factor `P.index` and extract `r₁^2 ∣ k * σ(r₂^2) * (L₂.map (fun x ↦ σ(x^2))).prod * σ(c_L^2)`
  have hσm_fac : σ 1 (P.m ^ 2) =
      σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_cL.pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      ((hcop_q_P.symm.mul_right hcop_r1_P.symm).symm.pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_qr1.pow 2 2)]
    rw [sigma_list_prod_sq_c2 hL_nodup (fun x hx ↦ (hL_pr x hx).1)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left hPpos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_c2 hq_p, hk]; ring
  have hr1sq_dvd : r₁ ^ 2 ∣ k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) := by
    have hr1sq_idx : r₁ ^ 2 ∣ P.index :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).pow_left 2).dvd_of_dvd_mul_left
        (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₁_mem) 2)
    have h1 : r₁ ^ 2 ∣ σ 1 (r₁ ^ 2) * (k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2)) := by
      rw [show σ 1 (r₁ ^ 2) * (k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2)) =
          k * σ 1 (r₁ ^ 2) * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) by ring, ← hidx_eq]
      exact hr1sq_idx
    exact ((coprime_prime_sigma_one_prime_pow hr₁_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  -- (7b-i) `r₁ ∣ k` => `p^10 < ... * n^2` => `p^9 < 511 * n^2`
  by_cases hr1_k : r₁ ∣ k
  · have h2pr1 : 2 * P.p * r₁ < 3 * q ^ 2 := by
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
      have hle : P.p * r₁ ≤ q ^ 2 + q + 1 := by
        calc P.p * r₁ ≤ P.p * k := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hk_pos hr1_k)
          _ = q ^ 2 + q + 1 := hk.symm
      exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle)
        (two_mul_quad_lt_three_sq_c2 hq_p hq_odd)
    have hMain_r2p1 : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * p₁ < 2 * n := by
      have htail_pos : 1 ≤ tail₂.prod :=
        list_prod_pos_c2 fun x hx ↦ (hL_pr x (hL_eq_cons ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1.pos
      have hr2p1_le : r₂ * p₁ ≤ P_prod := by
        change r₂ * p₁ ≤ L.prod
        rw [hL_eq_cons, List.prod_cons, List.prod_cons]
        calc r₂ * p₁ = r₂ * (p₁ * 1) := by ring
          _ ≤ r₂ * (p₁ * tail₂.prod) := Nat.mul_le_mul_left r₂ (Nat.mul_le_mul_left p₁ htail_pos)
      calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * p₁ = (P.p ^ 2 * q ^ 2 * r₁ ^ 2) * (r₂ * p₁) := by ring
        _ ≤ (P.p ^ 2 * q ^ 2 * r₁ ^ 2) * P_prod := Nat.mul_le_mul_left _ hr2p1_le
        _ < 2 * n := hMain
    have h2r2_3p1 : 2 * r₂ < 3 * p₁ ^ 2 := by nlinarith only [h2r2_p1sq]
    have hp10 : (2 ^ 6 * 2 ^ 5 * 2) * P.p ^ 10 < (3 ^ 6 * 3 ^ 5 * 2 ^ 3 * 3 * 2 ^ 2) * n ^ 2 := by
      have h1 := Nat.pow_lt_pow_left h2pr1 (by decide : 6 ≠ 0)
      have h2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 5 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hMain_r2p1 (by decide : 2 ≠ 0)
      have hP1pos := hp₁_pr.1.pos
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12 * r₁ ^ 10 * r₂ ^ 3 * p₁ ^ 2) ?_
      calc (q ^ 12 * r₁ ^ 10 * r₂ ^ 3 * p₁ ^ 2) * ((2 ^ 6 * 2 ^ 5 * 2) * P.p ^ 10)
          = (2 * P.p * r₁) ^ 6 * (2 * q) ^ 5 * q ^ 3 * (2 * r₂) * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * p₁) ^ 2 := by ring
        _ < (3 * q ^ 2) ^ 6 * (3 * r₁ ^ 2) ^ 5 * (2 * r₂) ^ 3 * (3 * p₁ ^ 2) * (2 * n) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h2r2_3p1) h4
        _ = (q ^ 12 * r₁ ^ 10 * r₂ ^ 3 * p₁ ^ 2) * ((3 ^ 6 * 3 ^ 5 * 2 ^ 3 * 3 * 2 ^ 2) * n ^ 2) := by ring
    have hp9 : (2 ^ 6 * 2 ^ 5 * 2 * 101) * P.p ^ 9 < (3 ^ 6 * 3 ^ 5 * 2 ^ 3 * 3 * 2 ^ 2) * n ^ 2 := by
      calc (2 ^ 6 * 2 ^ 5 * 2 * 101) * P.p ^ 9 = (2 ^ 6 * 2 ^ 5 * 2) * (101 * P.p ^ 9) := by ring
        _ ≤ (2 ^ 6 * 2 ^ 5 * 2) * (P.p * P.p ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp101)
        _ = (2 ^ 6 * 2 ^ 5 * 2) * P.p ^ 10 := by ring
        _ < (3 ^ 6 * 3 ^ 5 * 2 ^ 3 * 3 * 2 ^ 2) * n ^ 2 := hp10
    exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9
  -- Now `¬ (r₁ ∣ k)` => `r₁^2 ∣ σ(r₂^2) * (L₂.map (fun x ↦ σ(x^2))).prod * σ(c_L^2)`
  have hr1sq_rest : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * (L₂.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) := by
    have h1 := ((hr₁_p.coprime_iff_not_dvd.mpr hr1_k).pow_left 2).dvd_of_dvd_mul_left
      (by rwa [mul_assoc] at hr1sq_dvd)
    rwa [hL_split, List.map_cons, List.prod_cons] at h1
  -- (7b-ii) Rule out `r₁^2 ∣ σ(r₂^2)`
  have hr1sq_nr2 : ¬ (r₁ ^ 2 ∣ σ 1 (r₂ ^ 2)) := by
    intro hr12_r2
    have hcop3_q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq_p).mpr (by omega)
    have hcop3_r1 : Nat.Coprime 3 r₁ := (Nat.coprime_primes Nat.prime_three hr₁_p).mpr (by omega)
    have hcop3_l : Nat.Coprime 3 p_last := (Nat.coprime_primes Nat.prime_three hplast_p).mpr hplast_val.2.1.symm
    have hlast_neq : p_last ≠ q := fun h ↦ hq_nh (h ▸ hplast_val.2.2.2.1)
    have hlast_ner1 : p_last ≠ r₁ := fun h ↦ hr₁_nh (h ▸ hplast_val.2.2.2.1)
    have hcop_ql : Nat.Coprime q p_last := (Nat.coprime_primes hq_p hplast_p).mpr hlast_neq.symm
    have hcop_r1l : Nat.Coprime r₁ p_last := (Nat.coprime_primes hr₁_p hplast_p).mpr hlast_ner1.symm
    have hd : q * r₁ ^ 2 * p_last ∣ r₂ ^ 2 + r₂ + 1 :=
      (hcop_ql.mul_left (hcop_r1l.pow_left 2)).mul_dvd_of_dvd_of_dvd
        ((hcop_qr1.pow_right 2).mul_dvd_of_dvd_of_dvd hd2 (sigma_one_prime_sq_c2 hr₂_p ▸ hr12_r2))
        hlast_dvd_u2
    have h2qr1l : 2 * q * r₁ ^ 2 * p_last < r₂ ^ 2 := by
      have h := two_mul_lt_sq_of_mod3_c2 hr₂_p hr₂_odd hr₂_mod3 hd
        ((hcop3_q.mul_right (hcop3_r1.pow_right 2)).mul_right hcop3_l)
      linarith
    have h2r2_L2 : 2 * r₂ ≤ L₂.prod * p_last := by
      have h := phi3Chain_inv_IB_tail (hL_split ▸ hL_chain)
        (fun x hx ↦ hL_pr x (hL_split ▸ hx))
        (by convert hlast_mod3 using 2; change (r₂ :: L₂).getLast _ = L.getLast hne; simp only [hL_split])
      have hlen_pos : 1 ≤ L₂.length := List.length_pos_of_ne_nil hL₂_ne
      have h2pow : 2 ≤ 2 ^ L₂.length := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ L₂.length := Nat.pow_le_pow_right (by decide) hlen_pos
      have hlast_eq : (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) = p_last := by
        change _ = L.getLast hne; simp only [hL_split]
      rw [hlast_eq] at h
      exact le_trans (Nat.mul_le_mul_right r₂ h2pow) h
    have h4qr1_lt_P : 4 * q * r₁ ^ 2 < P_prod := by
      have hP_eq : P_prod = r₂ * L₂.prod := by change L.prod = _; rw [hL_split, List.prod_cons]
      refine Nat.lt_of_mul_lt_mul_right (a := r₂ * p_last) ?_
      calc (4 * q * r₁ ^ 2) * (r₂ * p_last) = (2 * q * r₁ ^ 2 * p_last) * (2 * r₂) := by ring
        _ < r₂ ^ 2 * (L₂.prod * p_last) :=
            Nat.mul_lt_mul_of_lt_of_le' h2qr1l h2r2_L2 (by positivity)
        _ = (r₂ * L₂.prod) * (r₂ * p_last) := by ring
        _ = P_prod * (r₂ * p_last) := by rw [← hP_eq]
    have h8qr1 : 8 * q * r₁ ^ 2 < P.p + 1 := by linarith
    have hcontra : (8 * 121 * 101 * 361) * q ^ 2 < (133 * 102 * 127) * q ^ 2 := by
      calc (8 * 121 * 101 * 361) * q ^ 2 = 8 * 101 * 361 * q * (121 * q) := by ring
        _ ≤ 8 * 101 * 361 * q * (133 * r₁ ^ 2) := Nat.mul_le_mul_left _ h121q_133r1
        _ = 133 * 101 * 361 * (8 * q * r₁ ^ 2) := by ring
        _ < 133 * 101 * 361 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left h8qr1 (by positivity)
        _ = 133 * 361 * (101 * (P.p + 1)) := by ring
        _ ≤ 133 * 361 * (102 * P.p) := Nat.mul_le_mul_left _ hp1_le
        _ = 133 * 102 * (361 * P.p) := by ring
        _ ≤ 133 * 102 * (127 * q ^ 2) := Nat.mul_le_mul_left _ h361
        _ = (133 * 102 * 127) * q ^ 2 := by ring
    have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
  -- Split on `tail₂ = []` (`L.length = 2`, i.e., `L = [r₂, p₁]`) vs `tail₂ = p₂ :: rest` (`L.length ≥ 3`)
  cases tail₂ with
  | nil =>
    -- `L = [r₂, p₁]`! Delegate to `c2_chain_exit7b_len2`!
    have hL2 : L = [r₂, p₁] := hL_eq_cons
    have hP_eq : P_prod = r₂ * p₁ := by change L.prod = _; rw [hL2]; simp
    have hlast_eq : p_last = p₁ := by
      change L.getLast hne = p₁; simp only [hL2, List.getLast_cons_cons, List.getLast_singleton]
    have hp₁_dvd_r2 : p₁ ∣ r₂ ^ 2 + r₂ + 1 := hlast_eq ▸ hlast_dvd_u2
    have hr₂_ne_p1 : r₂ ≠ p₁ := by
      have hnd := hL2 ▸ hL_nodup; rw [List.nodup_cons] at hnd
      exact fun h ↦ hnd.1 (by simp [h])
    have hp₁5 : 5 ≤ p₁ := by have := hp₁_pr.1.two_le; have := Nat.odd_iff.mp hp₁_pr.2.1; have := hp₁_pr.2.2; omega
    have hr₁_ne_p1 : r₁ ≠ p₁ := fun h ↦ hr₁_nh (h ▸ (hL_val p₁ hp₁_in_L).2.2.2.1)
    have hp₁_ne_q : p₁ ≠ q := fun h ↦ hq_nh (h ▸ (hL_val p₁ hp₁_in_L).2.2.2.1)
    have hF : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * p₁ < 2 * n := by
      rwa [hP_eq, ← mul_assoc] at hMain
    have hm_fac2 : P.m = q * r₁ * r₂ * p₁ * c_L := by rw [hm_fac, hP_eq]; ring
    have hr1sq_2 : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (p₁ ^ 2) * σ 1 (c_L ^ 2) := by
      simpa only [hL₂_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hr1sq_rest
    exact c2_chain_exit7b_len2 hodd hperf P hα1 hq_p hr₁_p hr₂_p hp₁_pr.1
      hr₂_odd hp₁_pr.2.1 hr₂_mod3 hp₁_mod3 (by omega) (by omega) (by omega) hp₁_pr.2.2 hp₁5
      hr₁_neq hp₁_ne_q (ne_of_lt hlt) hr₁_ne_p1 hr₂_ne_p1
      h361 h2q_3r1 hq_lt_2r₂ hd2 hr₂_dvd_p1 hp₁_dvd_r2 hF hm_fac2 hcL_pos hσcL_lt hr1sq_2 hr1sq_nr2
  | cons p₂ rest =>
    -- `L = r₂ :: p₁ :: p₂ :: rest` (`L.length ≥ 3`)
    have hlen3 : 3 ≤ L.length := by rw [hL_eq_cons]; simp
    have hr2p1last_le_P : r₂ * p₁ * p_last ≤ P_prod := by
      have hlast_in : p_last ∈ p₂ :: rest := by
        have h : p_last = (p₂ :: rest).getLast (List.cons_ne_nil p₂ rest) := by
          change L.getLast hne = _
          simp only [hL_eq_cons, List.getLast_cons (List.cons_ne_nil p₂ rest),
            List.getLast_cons (List.cons_ne_nil p₁ (p₂ :: rest))]
        rw [h]; exact List.getLast_mem _
      have hlast_le : p_last ≤ (p₂ :: rest).prod :=
        Nat.le_of_dvd
          (list_prod_pos_c2 fun x hx ↦ (hL_pr x (hL_eq_cons ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1.pos)
          (List.dvd_prod hlast_in)
      change r₂ * p₁ * p_last ≤ L.prod
      rw [hL_eq_cons, List.prod_cons, List.prod_cons, mul_assoc]
      exact Nat.mul_le_mul_left r₂ (Nat.mul_le_mul_left p₁ hlast_le)
    -- (7b-iii) Rule out `∃ x ∈ L₂, r₁ ∣ σ 1 (x ^ 2)`
    by_cases hex : ∃ x ∈ L₂, r₁ ∣ σ 1 (x ^ 2)
    · exfalso
      obtain ⟨x, hx_L₂, hr1_x⟩ := hex
      obtain ⟨A', B, hL₂_sp⟩ := List.append_of_mem hx_L₂
      set A : List ℕ := r₂ :: A'
      have hA_ne : A ≠ [] := List.cons_ne_nil r₂ A'
      have hL_sp : L = A ++ x :: B := by rw [hL_split, hL₂_sp]; rfl
      have hsp := phi3Chain_split (hL_sp ▸ hL_chain)
      set a : ℕ := A.getLast hA_ne
      have ha_dvd_x2 : a ∣ x ^ 2 + x + 1 := hsp.2.2 hA_ne
      have hA_sub : ∀ y ∈ A, y ∈ L := fun y hy ↦ hL_sp ▸ List.mem_append_left _ hy
      have hxB_sub : ∀ y ∈ x :: B, y ∈ L := fun y hy ↦ hL_sp ▸ List.mem_append_right _ hy
      have ha_in_A : a ∈ A := List.getLast_mem hA_ne
      have ha_pr := hL_pr a (hA_sub a ha_in_A)
      have hx_in_L : x ∈ L := hxB_sub x (List.mem_cons_self ..)
      have hx_pr := hL_pr x hx_in_L
      have hx_mod3 : x % 3 = 1 := hall_mod3 x hx_in_L
      have ha_mod3 : a % 3 = 1 := hall_mod3 a (hA_sub a ha_in_A)
      have ha_ner1 : a ≠ r₁ := fun h ↦ hr₁_nh (h ▸ (hL_val a (hA_sub a ha_in_A)).2.2.2.1)
      have h2r1a_x2 : 2 * r₁ * a < x ^ 2 := by
        have hcop_r1a : Nat.Coprime r₁ a := (Nat.coprime_primes hr₁_p ha_pr.1).mpr ha_ner1.symm
        have hcop3_r1 : Nat.Coprime 3 r₁ := (Nat.coprime_primes Nat.prime_three hr₁_p).mpr (by omega)
        have hcop3_a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_pr.1).mpr ha_pr.2.2.symm
        have hd : r₁ * a ∣ x ^ 2 + x + 1 :=
          hcop_r1a.mul_dvd_of_dvd_of_dvd (sigma_one_prime_sq_c2 hx_pr.1 ▸ hr1_x) ha_dvd_x2
        have h := two_mul_lt_sq_of_mod3_c2 hx_pr.1 hx_pr.2.1 hx_mod3 hd (hcop3_r1.mul_right hcop3_a)
        linarith
      have hIB_A : 2 ^ (A.length - 1) * r₂ ^ 2 ≤ A.prod * a := by
        have h := phi3Chain_inv_IB hsp.1 hA_ne (fun y hy ↦ hL_pr y (hA_sub y hy)) ha_mod3
        simpa only [A, List.head_cons] using h
      have hplast_xB : p_last = (x :: B).getLast (List.cons_ne_nil x B) := by
        change L.getLast hne = _
        simp only [hL_sp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x B)]
      have hIB_xB : 2 ^ B.length * x ≤ B.prod * p_last := by
        have h := phi3Chain_inv_IB_tail hsp.2.1 (fun y hy ↦ hL_pr y (hxB_sub y hy))
          (by rwa [← hplast_xB])
        rwa [← hplast_xB] at h
      have hP_sp : P_prod = A.prod * x * B.prod := by
        simp only [P_prod, hL_sp, List.prod_append, List.prod_cons]; ring
      have hexp_ge2 : 2 ≤ A.length - 1 + B.length + 1 := by
        have hlen_eq : L.length = A.length + (B.length + 1) := by
          simp only [hL_sp, List.length_append, List.length_cons]
        have hA_ge1 : 1 ≤ A.length := List.length_pos_of_ne_nil hA_ne
        omega
      have h4r1r2_lt : 4 * r₁ * r₂ ^ 2 < P_prod * p_last := by
        have h2pow : 4 ≤ 2 ^ (A.length - 1 + B.length + 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (A.length - 1 + B.length + 1) := Nat.pow_le_pow_right (by decide) hexp_ge2
        have hAB_pos : 0 < A.prod * B.prod :=
          Nat.mul_pos (list_prod_pos_c2 fun y hy ↦ (hL_pr y (hA_sub y hy)).1.pos)
            (list_prod_pos_c2 fun y hy ↦ (hL_pr y (hxB_sub y (List.mem_cons_of_mem x hy))).1.pos)
        refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
        calc (4 * r₁ * r₂ ^ 2) * (a * x)
            ≤ (2 ^ (A.length - 1 + B.length + 1) * r₁ * r₂ ^ 2) * (a * x) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2pow))
          _ = (2 ^ (A.length - 1) * r₂ ^ 2) * (2 ^ B.length * x) * (2 * r₁ * a) := by
              rw [pow_add, pow_add, pow_one]; ring
          _ ≤ (A.prod * a) * (B.prod * p_last) * (2 * r₁ * a) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A hIB_xB)
          _ = (A.prod * B.prod * p_last * a) * (2 * r₁ * a) := by ring
          _ < (A.prod * B.prod * p_last * a) * x ^ 2 :=
              Nat.mul_lt_mul_of_pos_left h2r1a_x2 (Nat.mul_pos (Nat.mul_pos hAB_pos hplast_pos) ha_pr.1.pos)
          _ = ((A.prod * x * B.prod) * p_last) * (a * x) := by ring
          _ = (P_prod * p_last) * (a * x) := by rw [← hP_sp]
      have hP2_gt : 4 * r₁ * r₂ ^ 3 * p₁ < P_prod ^ 2 := by
        calc 4 * r₁ * r₂ ^ 3 * p₁ = (r₂ * p₁) * (4 * r₁ * r₂ ^ 2) := by ring
          _ < (r₂ * p₁) * (P_prod * p_last) := Nat.mul_lt_mul_of_pos_left h4r1r2_lt (Nat.mul_pos hR2pos hp₁_pr.1.pos)
          _ = (r₂ * p₁ * p_last) * P_prod := by ring
          _ ≤ P_prod * P_prod := Nat.mul_le_mul_right P_prod hr2p1last_le_P
          _ = P_prod ^ 2 := by ring
      have hP4_gt : 32 * r₁ ^ 2 * r₂ ^ 7 < P_prod ^ 4 := by
        have hsq := Nat.pow_lt_pow_left hP2_gt (by decide : 2 ≠ 0)
        calc 32 * r₁ ^ 2 * r₂ ^ 7 = 16 * r₁ ^ 2 * r₂ ^ 6 * (2 * r₂) := by ring
          _ < 16 * r₁ ^ 2 * r₂ ^ 6 * p₁ ^ 2 := Nat.mul_lt_mul_of_pos_left h2r2_p1sq (by positivity)
          _ = (4 * r₁ * r₂ ^ 3 * p₁) ^ 2 := by ring
          _ < (P_prod ^ 2) ^ 2 := hsq
          _ = P_prod ^ 4 := by ring
      have h512 : 512 * r₁ ^ 2 * r₂ ^ 7 < (P.p + 1) ^ 4 := by
        calc 512 * r₁ ^ 2 * r₂ ^ 7 = 16 * (32 * r₁ ^ 2 * r₂ ^ 7) := by ring
          _ < 16 * P_prod ^ 4 := Nat.mul_lt_mul_of_pos_left hP4_gt (by decide)
          _ = (2 * P_prod) ^ 4 := by ring
          _ ≤ (P.p + 1) ^ 4 := Nat.pow_le_pow_left h2P_le_p1 4
      have hcontra : (512 ^ 2 * 121 ^ 2 * 361 ^ 8 * 101 ^ 8) * P.p ^ 8 <
          (133 ^ 2 * 127 * 508 ^ 7 * 102 ^ 8) * P.p ^ 8 := by
        have hsq := Nat.pow_lt_pow_left h512 (by decide : 2 ≠ 0)
        have h7 := Nat.pow_lt_pow_left h361p_508r2 (by decide : 7 ≠ 0)
        have hq2 := Nat.pow_le_pow_left h121q_133r1 2
        have h8 := Nat.pow_le_pow_left hp1_le 8
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 2 * r₁ ^ 4 * r₂ ^ 14) ?_
        calc (q ^ 2 * r₁ ^ 4 * r₂ ^ 14) * ((512 ^ 2 * 121 ^ 2 * 361 ^ 8 * 101 ^ 8) * P.p ^ 8)
            = 101 ^ 8 * (361 * P.p) * (121 * q) ^ 2 * ((361 * P.p) ^ 7 * (512 * r₁ ^ 2 * r₂ ^ 7) ^ 2) := by ring
          _ ≤ 101 ^ 8 * (127 * q ^ 2) * (133 * r₁ ^ 2) ^ 2 * ((361 * P.p) ^ 7 * (512 * r₁ ^ 2 * r₂ ^ 7) ^ 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h361) hq2)
          _ < 101 ^ 8 * (127 * q ^ 2) * (133 * r₁ ^ 2) ^ 2 * ((508 * r₂ ^ 2) ^ 7 * ((P.p + 1) ^ 4) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 hsq) (by positivity)
          _ = q ^ 2 * r₁ ^ 4 * r₂ ^ 14 * (133 ^ 2 * 127 * 508 ^ 7 * (101 * (P.p + 1)) ^ 8) := by ring
          _ ≤ q ^ 2 * r₁ ^ 4 * r₂ ^ 14 * (133 ^ 2 * 127 * 508 ^ 7 * (102 * P.p) ^ 8) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8)
          _ = (q ^ 2 * r₁ ^ 4 * r₂ ^ 14) * ((133 ^ 2 * 127 * 508 ^ 7 * 102 ^ 8) * P.p ^ 8) := by ring
      have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
    · -- (7b-iv) `∀ x ∈ L₂, ¬ (r₁ ∣ σ 1 (x^2))` => `r₁ ∣ σ(c_L^2)` => `8 * p^2 * q^4 * r₁^6 * r₂^7 < n^2`!
      push Not at hex
      have hcop_r1_L2 : Nat.Coprime r₁ (L₂.map (fun x ↦ σ 1 (x ^ 2))).prod :=
        coprime_prime_list_prod_c2 hr₁_p hex
      have hr1sq_r2cL : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (c_L ^ 2) := by
        have h1 : r₁ ^ 2 ∣ (L₂.map (fun x ↦ σ 1 (x ^ 2))).prod * (σ 1 (r₂ ^ 2) * σ 1 (c_L ^ 2)) := by
          rwa [show (L₂.map (fun x ↦ σ 1 (x ^ 2))).prod * (σ 1 (r₂ ^ 2) * σ 1 (c_L ^ 2)) =
            σ 1 (r₂ ^ 2) * (L₂.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (c_L ^ 2) by ring]
        exact (hcop_r1_L2.pow_left 2).dvd_of_dvd_mul_left h1
      have hr1_cL : r₁ ∣ σ 1 (c_L ^ 2) := prime_dvd_of_sq_dvd_mul_c2 hr₁_p hr1sq_r2cL hr1sq_nr2
      have hr1_lt_2cL : r₁ < 2 * c_L ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσcL_pos hr1_cL) hσcL_lt
      have hH : P.p * q ^ 2 * r₁ ^ 3 * P_prod ^ 2 < 2 * n := by
        calc P.p * q ^ 2 * r₁ ^ 3 * P_prod ^ 2 = (P.p * q ^ 2 * r₁ ^ 2 * P_prod ^ 2) * r₁ := by ring
          _ < (P.p * q ^ 2 * r₁ ^ 2 * P_prod ^ 2) * (2 * c_L ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hr1_lt_2cL (by positivity)
          _ = 2 * (P.p * (q * r₁ * P_prod * c_L) ^ 2) := by ring
          _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_fac]
          _ = 2 * n := by rw [← hn1]
      have h4r2_le : 4 * r₂ ^ 2 ≤ P_prod * p_last := by
        have h2pow : 4 ≤ 2 ^ (L.length - 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (L.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans (Nat.mul_le_mul_right _ h2pow) hIB
      have hP4_gt : 32 * r₂ ^ 7 < P_prod ^ 4 := by
        have hP2_ge : 4 * r₂ ^ 3 * p₁ ≤ P_prod ^ 2 := by
          calc 4 * r₂ ^ 3 * p₁ = (r₂ * p₁) * (4 * r₂ ^ 2) := by ring
            _ ≤ (r₂ * p₁) * (P_prod * p_last) := Nat.mul_le_mul_left _ h4r2_le
            _ = (r₂ * p₁ * p_last) * P_prod := by ring
            _ ≤ P_prod * P_prod := Nat.mul_le_mul_right P_prod hr2p1last_le_P
            _ = P_prod ^ 2 := by ring
        calc 32 * r₂ ^ 7 = 16 * r₂ ^ 6 * (2 * r₂) := by ring
          _ < 16 * r₂ ^ 6 * p₁ ^ 2 := Nat.mul_lt_mul_of_pos_left h2r2_p1sq (by positivity)
          _ = (4 * r₂ ^ 3 * p₁) ^ 2 := by ring
          _ ≤ (P_prod ^ 2) ^ 2 := Nat.pow_le_pow_left hP2_ge 2
          _ = P_prod ^ 4 := by ring
      have h8B : 8 * P.p ^ 2 * q ^ 4 * r₁ ^ 6 * r₂ ^ 7 < n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := 4 * P_prod ^ 4) ?_
        calc (4 * P_prod ^ 4) * (8 * P.p ^ 2 * q ^ 4 * r₁ ^ 6 * r₂ ^ 7)
            = (P.p * q ^ 2 * r₁ ^ 3 * P_prod ^ 2) ^ 2 * (32 * r₂ ^ 7) := by ring
          _ < (2 * n) ^ 2 * P_prod ^ 4 := Nat.mul_lt_mul_of_lt_of_lt hsq hP4_gt
          _ = (4 * P_prod ^ 4) * n ^ 2 := by ring
      have hp9 : (8 * 2 ^ 3 * 361 ^ 7) * P.p ^ 9 < (127 ^ 7 * 2 ^ 7 * 3 ^ 3) * n ^ 2 := by
        have h1 := Nat.pow_le_pow_left h361 7
        have h2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 7 ≠ 0)
        have h3 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 6 * r₂ ^ 7) ?_
        calc (q ^ 14 * r₁ ^ 6 * r₂ ^ 7) * ((8 * 2 ^ 3 * 361 ^ 7) * P.p ^ 9)
            = (361 * P.p) ^ 7 * (q ^ 7 * (2 * q) ^ 3 * (8 * P.p ^ 2 * q ^ 4 * r₁ ^ 6 * r₂ ^ 7)) := by ring
          _ ≤ (127 * q ^ 2) ^ 7 * (q ^ 7 * (2 * q) ^ 3 * (8 * P.p ^ 2 * q ^ 4 * r₁ ^ 6 * r₂ ^ 7)) :=
              Nat.mul_le_mul_right _ h1
          _ < (127 * q ^ 2) ^ 7 * ((2 * r₂) ^ 7 * (3 * r₁ ^ 2) ^ 3 * n ^ 2) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h8B) (by positivity)
          _ = (q ^ 14 * r₁ ^ 6 * r₂ ^ 7) * ((127 ^ 7 * 2 ^ 7 * 3 ^ 3) * n ^ 2) := by ring
      exact rad18_of_p9_c2 hodd hperf P hα1 (by norm_num) hp9

/-! ### Block 5 — Master Theorem: Complete Case `C2` (`11/18` with Preserved `K`-Powers) -/

/-- **[Complete Inner Case `C2` — `11/18` Exponent with Preserved `K`-Powers]**:
For any odd perfect number `n = p * m^2` (`P.α = 1`) with `p ∣ σ(q^2)` (`e_q = 1`),
`q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1` (`r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`), at least one of the
four sharp radical/power bounds holds:
1. `(m / rad(m))^2 * rad(n)^2 ≤ 97 * n` (`p ≤ 97`),
2. `(m / rad(m))^18 * rad(n)^18 < 511 * n^11`,
3. `1675 * (m / rad(m))^10 * rad(n)^18 < n^11`,
4. `2 * 10^37 * rad(n)^92 < n^55`. -/
theorem odd_perfect_case_C2_eleven_eighteenths
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    ((P.m / radical P.m) ^ 2 * (radical n) ^ 2 ≤ 97 * n) ∨
    ((P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11) ∨
    (1675 * (P.m / radical P.m) ^ 10 * (radical n) ^ 18 < n ^ 11) ∨
    (2 * 10 ^ 37 * (radical n) ^ 92 < n ^ 55) := by
  -- Step 0: Small-`p` exit (`P.p ≤ 97`)
  by_cases hp97 : P.p ≤ 97
  · left
    rw [(K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).2]
    exact Nat.mul_le_mul_right n hp97
  push Not at hp97
  have hp101 : 101 ≤ P.p := by have := P.hp4; omega
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_c2 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := fun h3 ↦ by subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq1 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2 hq_p hq_ne3 hd1
  obtain ⟨⟨h3p_q, _⟩, hq_disj⟩ := euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad
  obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
    rcases hq_disj with ⟨h13, _⟩ | h
    · exact absurd h13 hq_ne13
    · exact h
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_c2 hodd P hα1 hq_mem he1 hp_dvd_σq h
  -- Prove `11 ≤ r₁` (ruling out `r₁ ∈ {3, 5, 7}`)
  have hr₁11 : 11 ≤ r₁ := by
    have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁_p.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
    have hr₁_ne3 : r₁ ≠ 3 := fun h3 ↦ by
      rw [h3] at hd1
      have := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num : Nat.Prime 13)).mp hd1; omega
    have hr₁_ne5 : r₁ ≠ 5 := fun h5 ↦ by
      rw [h5] at hd1
      have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num : Nat.Prime 31)).mp hd1
      rw [hq31, show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] at hp_dvd_quad
      have hp4 := P.hp4
      rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime Nat.prime_three).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num : Nat.Prime 331)).mp h2; omega
    have hr₁_ne7 : r₁ ≠ 7 := fun h7 ↦ by
      rw [h7, show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] at hd1
      have hq19_eq : q = 19 := by
        rcases hq_p.dvd_mul.mp hd1 with h3 | h19
        · have := Nat.le_of_dvd (by decide) h3; omega
        · exact (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num : Nat.Prime 19)).mp h19
      rw [hq19_eq, show 19 ^ 2 + 19 + 1 = 3 * 127 by decide] at hp_dvd_quad
      have hp4 := P.hp4
      rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime Nat.prime_three).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num : Nat.Prime 127)).mp h2; omega
    have hr₁_ne9 : r₁ ≠ 9 := fun h9 ↦ by rw [h9] at hr₁_p; norm_num at hr₁_p
    have := Nat.odd_iff.mp hr₁_odd
    omega
  have h121q_133r1 : 121 * q ≤ 133 * r₁ ^ 2 := by
    have hle : q ≤ r₁ ^ 2 + r₁ + 1 := Nat.le_of_dvd (by omega) hd1
    have hid : 121 * (r₁ ^ 2 + r₁ + 1) + (r₁ - 11) * (12 * r₁ + 11) = 133 * r₁ ^ 2 := by zify [hr₁11]; ring
    omega
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd1))
      (two_mul_quad_lt_three_sq_c2 hr₁_p hr₁_odd)
  obtain ⟨_, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds_c2 hq_p hr₁_odd hr₂_odd hlt hd1 hd2
  have h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2 := by
    have hq2 : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    calc 361 * P.p ≤ 127 * q ^ 2 := h361
      _ < 127 * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
      _ = 508 * r₂ ^ 2 := by ring
  have hr₂_ne13 : r₂ ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hd2
    rcases hq_p.dvd_mul.mp hd2 with h3 | h61
    · have := Nat.le_of_dvd (by decide) h3; omega
    · have : q = 61 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num : Nat.Prime 61)).mp h61; omega
  -- Block C2-A.1: Rule out `r₂ ^ 2 ∣ h` in 3 lines!
  have hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2) := fun hr₂_sq_h ↦ by
    have h2r2 : 2 * r₂ ^ 2 ≤ P.p + 1 := by have := Nat.le_of_dvd hh_pos hr₂_sq_h; linarith
    omega
  -- Block C2-A.2: Split on `r₂ ∣ h`
  by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
  · -- Split on `r₁ ∣ h` vs `¬ (r₁ ∣ h)`
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · -- Block C2-B (`r₂ ∥ h ∧ r₁ ∣ h`)
      rcases c2_r2_par_h_r1_dvd_h_11_18 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
          hr₁_neq hr₂_neq hlt hp101 hq1 hq19 h3p_q h361 h361p_508r2 hr₁11 hr₂_ne13
          hp_dvd_σq hd1 hq_lt_2r₂ hq_nh hr₂_h hr₂_sq_nh hr₁_h with h18 | h92
      · exact Or.inr (Or.inl h18)
      · exact Or.inr (Or.inr (Or.inr h92))
    · -- Block C2-C (`r₂ ∥ h ∧ ¬ (r₁ ∣ h)`)
      rcases c2_r2_par_h_r1_ndvd_h_11_18 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
          hr₁_neq hr₂_neq hlt hp101 hq19 hr₁11 h361 h361p_508r2 h121q_133r1 h2q_3r1
          hp_dvd_σq hd1 hd2 hq_lt_2r₂ hq_nh hr₁_h hr₂_h hr₂_sq_nh with h18 | hK10
      · exact Or.inr (Or.inl h18)
      · exact Or.inr (Or.inr (Or.inl hK10))
  · -- Block C2-A (`¬ (r₂ ∣ h)`)
    exact Or.inr (Or.inl (c2_r2_ndvd_h_11_18 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
      hr₁_neq hr₂_neq hlt hp101 hq19 h361 hp_dvd_σq hd1 hq_lt_2r₂ hq_nh hr₂_h))

end Strategy.Proofs
