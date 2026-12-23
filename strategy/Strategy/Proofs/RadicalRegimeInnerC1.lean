module

public import Strategy.Proofs.RadicalRegimeOchemCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Inner Case `C1` (`q ^ 2 ∣ r ^ 2 + r + 1`, `r ∤ h`) at the `K ^ 18`-Preserving `11 / 18` Barrier

Refines Case `C1` (`r ∤ h = (p + 1) / 2`) for odd perfect numbers with `P.α = 1`, preserving all
18 powers of `K = P.m / radical P.m` on the `11 / 18` branches and isolating the `e_u ≥ 2`
preimage branch into `10 ^ 18 * (radical n) ^ 32 < n ^ 19`.

Main theorem (zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only):
- `odd_perfect_case_C1_ndvd_h_eleven_eighteenths`:
  For `P.α = 1`, `e_q = 1`, `P.p ∣ σ(q^2)`, `e_r = 1`, `r ≠ q`, `q^2 ∣ r^2 + r + 1`, and
  `r ∤ P.s * P.v ^ 2`, proves
  `K^2 * rad(n)^2 ≤ 97 * n ∨ 39 * K^18 * rad(n)^18 < n^11 ∨ 10^18 * rad(n)^32 < n^19`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Local elementary helpers -/

private theorem sigma_one_prime_sq_ic1 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_pos_ic1 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_ic1 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_ic1 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem prime_dvd_finset_prod_ic1 {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_ic1 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p ^ 2 ∣ f x) ∨ (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ p ∣ f y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self p (by decide)) hdvd) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hpa : p ∣ f a
    · by_cases hp2a : p ^ 2 ∣ f a
      · exact Or.inl ⟨a, Finset.mem_insert_self a s, hp2a⟩
      · obtain ⟨u, hu⟩ := hpa
        have hpu : ¬ (p ∣ u) := fun h ↦ hp2a (by rw [sq, hu]; exact mul_dvd_mul_left p h)
        have hp_rest : p ∣ ∏ x ∈ s, f x := by
          have h1 : p * p ∣ p * (u * ∏ x ∈ s, f x) := by
            rw [← sq, ← mul_assoc, ← hu]; exact hdvd
          have h2 : p ∣ u * ∏ x ∈ s, f x := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
          exact (hp.coprime_iff_not_dvd.mpr hpu).dvd_of_dvd_mul_left h2
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_ic1 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_ic1 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_ic1 hq_p] at hp_dvd_σq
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
  have hprod : (2 * q - 1) * (2 * q - 1) ≤ P.p * k :=
    Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : (2 * q - 1) * (2 * q - 1) + 4 * q = 4 * q ^ 2 + 1 := by
    zify [show 1 ≤ 2 * q by omega]; ring
  have hq2_ge : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
  omega

private theorem three_mul_sq_le_quad_of_sq_dvd_ic1 {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
    (hdvd : q ^ 2 ∣ r ^ 2 + r + 1) :
    3 * q ^ 2 ≤ r ^ 2 + r + 1 ∧ 3 * q ^ 2 < 2 * r ^ 2 := by
  obtain ⟨j, hj⟩ := hdvd
  have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hj; omega
  have hj_ne1 : j ≠ 1 := fun h1 ↦ by
    rw [h1, mul_one] at hj
    have hr_lt_q : r < q := by
      by_contra hle; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2; omega
    have hsq : (r + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hr_lt_q 2
    have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hj_ne2 : j ≠ 2 := fun h2 ↦ by
    rw [h2] at hj; obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  have hj3 : 3 ≤ j := by omega
  have h1 : 3 * q ^ 2 ≤ r ^ 2 + r + 1 := by
    rw [hj, mul_comm 3 (q ^ 2)]; exact Nat.mul_le_mul_left (q ^ 2) hj3
  have h2 : r ^ 2 + r + 1 < 2 * r ^ 2 := by
    have : 3 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr3
    omega
  exact ⟨h1, lt_of_le_of_lt h1 h2⟩

private theorem prime_dvd_quad_pair_bounds_ic1 {q r₁ r₂ : ℕ} (hq : q.Prime)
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

private theorem pow_pred_mul_radical_le_ic1 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem brauer_three_mul_r_le_K_ic1 {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2) :
    3 * r ≤ P.m / radical P.m := by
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
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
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
  rw [ht, mul_comm r t]; exact Nat.mul_le_mul_right r ht3

private theorem uniform_fiftyfour_lt_K_pow4_ic1 {n r t : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ht_mem : t ∈ P.m.primeFactors) (het2 : 2 ≤ P.m.factorization t)
    (hr_dvd : r ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    54 * r < (P.m / radical P.m) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  have h2r : 2 * r < 3 * t ^ (2 * e) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_ic1 ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_ic1 ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_K : 3 * t ≤ K := brauer_three_mul_r_le_K_ic1 hodd hperf P ht_mem he2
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
            rw [hK_eq]; exact pow_pred_mul_radical_le_ic1 hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

private theorem factorization_prod_primes_ic1 (A : Finset ℕ) (hA : ∀ y ∈ A, y.Prime) (x : ℕ) :
    (∏ y ∈ A, y).factorization x = if x ∈ A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply fun y hy ↦ (hA y hy).ne_zero]
  have hsum : ∑ y ∈ A, y.factorization x = ∑ y ∈ A, if x = y then 1 else 0 :=
    Finset.sum_congr rfl fun y hy ↦ by rw [(hA y hy).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

/-! ### Main Theorem — Case `C1` (`r ∤ h`) at the `K ^ 18`-Preserving `11 / 18` Barrier -/

/-- **[Inner Case `C1` (`r ∤ h`) — `K ^ 18`-Preserving `11 / 18` Theorem]**:
For any odd perfect `n` with `P.α = 1`, `q ∈ m.primeFactors` (`e_q = 1`, `P.p ∣ σ(q^2)`),
`r ∈ m.primeFactors` (`r ≠ q`, `e_r = 1`, `q^2 ∣ r^2 + r + 1`), and `r ∤ P.s * P.v ^ 2`, either:
1. `(P.m / radical P.m) ^ 2 * (radical n) ^ 2 ≤ 97 * n` (`P.p ≤ 97`), or
2. `39 * (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < n ^ 11` (subcases C1.1, C1.3, C1.4), or
3. `10 ^ 18 * (radical n) ^ 32 < n ^ 19` (subcase C1.2: higher-power preimage `e_u ≥ 2`). -/
theorem odd_perfect_case_C1_ndvd_h_eleven_eighteenths
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_ndvd : ¬ (r ∣ P.s * P.v ^ 2)) :
    ((P.m / radical P.m) ^ 2 * (radical n) ^ 2 ≤ 97 * n) ∨
    (39 * (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < n ^ 11) ∨
    (10 ^ 18 * (radical n) ^ 32 < n ^ 19) := by
  classical
  obtain ⟨_, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  by_cases hp97 : P.p ≤ 97
  · exact Or.inl (by rw [hK2_eq]; exact Nat.mul_le_mul_right n hp97)
  push Not at hp97
  set K : ℕ := P.m / radical P.m
  set h : ℕ := P.s * P.v ^ 2
  have hm_pos : 0 < P.m := m_pos_oc P
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hNpos : 0 < n := hperf.2
  have hPpos : 0 < P.p := P.hp_prime.pos
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hQpos : 0 < q := hq_p.pos
  have hRpos : 0 < r := hr_p.pos
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_ic1 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq1 : q % 3 = 1 := by
    have hq_dvd_r : q ∣ r ^ 2 + r + 1 := dvd_trans (dvd_pow_self q (by decide)) hq2_quad
    have hne0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 r hq_dvd_r
    omega
  obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
    rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with
      ⟨h13, _⟩ | hbound
    · exact absurd h13 hq_ne13
    · exact hbound
  have h3q2 : 3 * q ^ 2 < 2 * r ^ 2 := (three_mul_sq_le_quad_of_sq_dvd_ic1 hr_odd hr3 hq2_quad).2
  have h4p_lt_r2 : 4 * P.p < r ^ 2 := by
    have h1 : 3 * 361 * P.p < 2 * 127 * r ^ 2 := by
      calc 3 * 361 * P.p = 3 * (361 * P.p) := by ring
        _ ≤ 3 * (127 * q ^ 2) := Nat.mul_le_mul_left 3 h361
        _ = 127 * (3 * q ^ 2) := by ring
        _ < 127 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2 (by decide)
        _ = 2 * 127 * r ^ 2 := by ring
    omega
  have hq_nh : ¬ (q ∣ h) := fun hdvd ↦ q_dvd_h_contra_ic1 hodd P hα1 hq_mem he1 hp_dvd_σq hdvd
  -- Basic product bound `p^2 * q^2 * r^2 < 2 * n` from `q ∤ h` and `r ∤ h`
  have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  have hh_dvd_m2 : h ∣ P.m ^ 2 := ⟨P.index, hm2_eq⟩
  have hcop_qr2 : Nat.Coprime (q ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm).pow 2 2
  have hcop_qh2 : Nat.Coprime (q ^ 2) h := (hq_p.coprime_iff_not_dvd.mpr hq_nh).pow_left 2
  have hcop_rh2 : Nat.Coprime (r ^ 2) h := (hr_p.coprime_iff_not_dvd.mpr hr_ndvd).pow_left 2
  have hq2r2_dvd_m2 : q ^ 2 * r ^ 2 ∣ P.m ^ 2 := hcop_qr2.mul_dvd_of_dvd_of_dvd hq2_dvd_m2 hr2_dvd_m2
  have hq2r2h_le : q ^ 2 * r ^ 2 * h ≤ P.m ^ 2 :=
    Nat.le_of_dvd (pow_pos hm_pos 2)
      ((hcop_qh2.mul_left hcop_rh2).mul_dvd_of_dvd_of_dvd hq2r2_dvd_m2 hh_dvd_m2)
  have hpqr : P.p ^ 2 * q ^ 2 * r ^ 2 < 2 * n := by
    calc P.p ^ 2 * q ^ 2 * r ^ 2 = (P.p * q ^ 2 * r ^ 2) * P.p := by ring
      _ < (P.p * q ^ 2 * r ^ 2) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
      _ = 2 * P.p * (q ^ 2 * r ^ 2 * h) := by rw [hp1]; ring
      _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hq2r2h_le
      _ = 2 * (P.p * P.m ^ 2) := by ring
      _ = 2 * n := by rw [← hn1]
  -- Shared bridge `39 * p^9 < n^2 → 39 * K^18 * rad(n)^18 < n^11`
  have h39_of_p9 : 39 * P.p ^ 9 < n ^ 2 → 39 * K ^ 18 * (radical n) ^ 18 < n ^ 11 := by
    intro hp9
    calc 39 * K ^ 18 * (radical n) ^ 18
        = 39 * (K ^ 2 * (radical n) ^ 2) ^ 9 := by ring
      _ = 39 * (P.p * n) ^ 9 := by rw [hK2_eq]
      _ = (39 * P.p ^ 9) * n ^ 9 := by ring
      _ < n ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hNpos 9)
      _ = n ^ 11 := by ring
  -- Write `q^2 + q + 1 = k * P.p` and deduce `r^2 ∣ k * ∏ x ∈ S, σ(x^(2*e_x))`
  obtain ⟨k, hk_raw⟩ := hp_dvd_quad
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk_raw
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hk_eq; omega
  set S : Finset ℕ := (P.m.primeFactors.erase q).erase r
  set f : ℕ → ℕ := fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))
  have hr_er : r ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr_neq, hr_mem⟩
  have hidx_fac : P.index = k * (r ^ 2 + r + 1) * ∏ x ∈ S, f x := by
    refine Nat.eq_of_mul_eq_mul_left hPpos ?_
    calc P.p * P.index = σ 1 (P.m ^ 2) := hσm_eq.symm
      _ = ∏ x ∈ P.m.primeFactors, f x := sigma_m_prod_ic1 P
      _ = f q * ∏ x ∈ P.m.primeFactors.erase q, f x :=
          (Finset.mul_prod_erase P.m.primeFactors f hq_mem).symm
      _ = f q * (f r * ∏ x ∈ S, f x) := by rw [Finset.mul_prod_erase _ f hr_er]
      _ = (k * P.p) * ((r ^ 2 + r + 1) * ∏ x ∈ S, f x) := by
          dsimp only [f]
          rw [he1, hf1, mul_one, sigma_one_prime_sq_ic1 hq_p, sigma_one_prime_sq_ic1 hr_p, hk_eq]
      _ = P.p * (k * (r ^ 2 + r + 1) * ∏ x ∈ S, f x) := by ring
  have hr2_dvd_idx : r ^ 2 ∣ P.index := hcop_rh2.dvd_of_dvd_mul_left (hm2_eq ▸ hr2_dvd_m2)
  have hcop_r_quad : Nat.Coprime (r ^ 2) (r ^ 2 + r + 1) := by
    refine (hr_p.coprime_iff_not_dvd.mpr ?_).pow_left 2
    intro hdvd
    have h1 : r ∣ r * (r + 1) + 1 := by simpa only [show r * (r + 1) + 1 = r ^ 2 + r + 1 by ring] using hdvd
    exact hr_p.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right r (r + 1))).mp h1)
  have hr2_dvd_kF : r ^ 2 ∣ k * ∏ x ∈ S, f x := by
    rw [hidx_fac, show k * (r ^ 2 + r + 1) * ∏ x ∈ S, f x =
      (r ^ 2 + r + 1) * (k * ∏ x ∈ S, f x) by ring] at hr2_dvd_idx
    exact hcop_r_quad.dvd_of_dvd_mul_left hr2_dvd_idx
  -- Split `S` cleanly via two filter partitions: `S_ge2`, `S_w1`, `S_h1`
  set S_ge2 : Finset ℕ := S.filter (fun x ↦ 2 ≤ P.m.factorization x)
  set S_eq1 : Finset ℕ := S.filter (fun x ↦ ¬ (2 ≤ P.m.factorization x))
  set S_h1 : Finset ℕ := S_eq1.filter (fun x ↦ x ∣ h)
  set S_w1 : Finset ℕ := S_eq1.filter (fun x ↦ ¬ (x ∣ h))
  have hS_mem : ∀ x ∈ S, x ∈ P.m.primeFactors := fun x hx ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hSeq1_e : ∀ x ∈ S_eq1, P.m.factorization x = 1 := fun x hx ↦ by
    have hx_mem : x ∈ P.m.primeFactors := hS_mem x (Finset.mem_filter.mp hx).1
    have hx_ge1 : 1 ≤ P.m.factorization x :=
      ((Nat.prime_of_mem_primeFactors hx_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors hx_mem)
    have hnot2 := (Finset.mem_filter.mp hx).2
    omega
  have hSeq1_f : ∀ x ∈ S_eq1, f x = x ^ 2 + x + 1 := fun x hx ↦ by
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (hS_mem x (Finset.mem_filter.mp hx).1)
    dsimp only [f]
    rw [hSeq1_e x hx, mul_one, sigma_one_prime_sq_ic1 hx_p]
  -- Exhaustive 4-way case split: C1.1, C1.2, C1.3, C1.4
  by_cases hrk : r ∣ k
  · -- Subcase C1.1: `r ∣ k` ⇒ `p^6 < n` ⇒ `39 * K^18 * rad(n)^18 < n^11`
    have hr_le_k : r ≤ k := Nat.le_of_dvd hk_pos hrk
    have h361_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
      have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by
        zify [hq19]; ring
      omega
    have h361r : 361 * r * P.p ≤ 381 * q ^ 2 := by
      calc 361 * r * P.p = 361 * (r * P.p) := by ring
        _ ≤ 361 * (k * P.p) := Nat.mul_le_mul_left 361 (Nat.mul_le_mul_right P.p hr_le_k)
        _ = 361 * (q ^ 2 + q + 1) := by rw [← hk_eq]
        _ ≤ 381 * q ^ 2 := h361_quad
    have hp6_lt_n : P.p ^ 6 < n := by
      have h1 : 361 ^ 4 * 27 * P.p ^ 6 < 381 ^ 4 * 16 * n := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r ^ 6) ?_
        have hA := Nat.pow_le_pow_left h361r 4
        have hB := Nat.pow_lt_pow_left h3q2 (by decide : 3 ≠ 0)
        calc (q ^ 8 * r ^ 6) * (361 ^ 4 * 27 * P.p ^ 6)
            = (361 * r * P.p) ^ 4 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 2)) := by ring
          _ ≤ (381 * q ^ 2) ^ 4 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 2)) :=
              Nat.mul_le_mul_right _ hA
          _ < (381 * q ^ 2) ^ 4 * ((2 * r ^ 2) ^ 3 * (2 * n)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hB hpqr) (by positivity)
          _ = (q ^ 8 * r ^ 6) * (381 ^ 4 * 16 * n) := by ring
      have hcoef : 381 ^ 4 * 16 ≤ 361 ^ 4 * 27 := by norm_num
      have h2 : (381 ^ 4 * 16) * P.p ^ 6 < (381 ^ 4 * 16) * n :=
        lt_of_le_of_lt (Nat.mul_le_mul_right (P.p ^ 6) hcoef) (by simpa only [mul_assoc] using h1)
      exact Nat.lt_of_mul_lt_mul_left h2
    have h39sq_le_n : 39 ^ 2 ≤ n :=
      le_trans (by norm_num : 39 ^ 2 ≤ 98 ^ 6)
        (le_trans (Nat.pow_le_pow_left (by omega : 98 ≤ P.p) 6) hp6_lt_n.le)
    have hsq : (39 * P.p ^ 9) ^ 2 < (n ^ 2) ^ 2 := by
      have h3 := Nat.pow_lt_pow_left hp6_lt_n (by decide : 3 ≠ 0)
      calc (39 * P.p ^ 9) ^ 2 = 39 ^ 2 * (P.p ^ 6) ^ 3 := by ring
        _ ≤ n * (P.p ^ 6) ^ 3 := Nat.mul_le_mul_right _ h39sq_le_n
        _ < n * n ^ 3 := Nat.mul_lt_mul_of_pos_left h3 hNpos
        _ = (n ^ 2) ^ 2 := by ring
    exact Or.inr (Or.inl (h39_of_p9 (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq)))
  · by_cases hC12 : ∃ u ∈ S_ge2, r ∣ f u
    · -- Subcase C1.2: higher-power preimage `e_u ≥ 2` ⇒ `54 * r < K^4` ⇒ `10^18 * rad^32 < n^19`
      obtain ⟨u, hu_ge2, hr_fu⟩ := hC12
      have hu_mem : u ∈ P.m.primeFactors := hS_mem u (Finset.mem_filter.mp hu_ge2).1
      have heu2 : 2 ≤ P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
      have h54r : 54 * r < K ^ 4 := uniform_fiftyfour_lt_K_pow4_ic1 hodd hperf P hu_mem heu2 hr_fu
      have hp16 : 361 ^ 10 * 3 ^ 7 * 54 ^ 8 * P.p ^ 16 < 127 ^ 10 * 2 ^ 10 * n ^ 3 * K ^ 32 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 20 * r ^ 14) ?_
        have hA := Nat.pow_le_pow_left h361 10
        have hB := Nat.pow_lt_pow_left h3q2 (by decide : 7 ≠ 0)
        have hC := Nat.pow_lt_pow_left hpqr (by decide : 3 ≠ 0)
        have hD := Nat.pow_lt_pow_left h54r (by decide : 8 ≠ 0)
        have hBCD := Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hC hD)
        calc (q ^ 20 * r ^ 14) * (361 ^ 10 * 3 ^ 7 * 54 ^ 8 * P.p ^ 16)
            = (361 * P.p) ^ 10 * ((3 * q ^ 2) ^ 7 * ((P.p ^ 2 * q ^ 2 * r ^ 2) ^ 3 * (54 * r) ^ 8)) := by ring
          _ ≤ (127 * q ^ 2) ^ 10 * ((3 * q ^ 2) ^ 7 * ((P.p ^ 2 * q ^ 2 * r ^ 2) ^ 3 * (54 * r) ^ 8)) :=
              Nat.mul_le_mul_right _ hA
          _ < (127 * q ^ 2) ^ 10 * ((2 * r ^ 2) ^ 7 * ((2 * n) ^ 3 * (K ^ 4) ^ 8)) :=
              Nat.mul_lt_mul_of_pos_left hBCD (by positivity)
          _ = (q ^ 20 * r ^ 14) * (127 ^ 10 * 2 ^ 10 * n ^ 3 * K ^ 32) := by ring
      have hrad32 : 361 ^ 10 * 3 ^ 7 * 54 ^ 8 * (radical n) ^ 32 < 127 ^ 10 * 2 ^ 10 * n ^ 19 := by
        refine Nat.lt_of_mul_lt_mul_left (a := K ^ 32) ?_
        calc K ^ 32 * (361 ^ 10 * 3 ^ 7 * 54 ^ 8 * (radical n) ^ 32)
            = (361 ^ 10 * 3 ^ 7 * 54 ^ 8) * (K ^ 2 * (radical n) ^ 2) ^ 16 := by ring
          _ = (361 ^ 10 * 3 ^ 7 * 54 ^ 8) * (P.p * n) ^ 16 := by rw [hK2_eq]
          _ = (361 ^ 10 * 3 ^ 7 * 54 ^ 8 * P.p ^ 16) * n ^ 16 := by ring
          _ < (127 ^ 10 * 2 ^ 10 * n ^ 3 * K ^ 32) * n ^ 16 :=
              Nat.mul_lt_mul_of_pos_right hp16 (pow_pos hNpos 16)
          _ = K ^ 32 * (127 ^ 10 * 2 ^ 10 * n ^ 19) := by ring
      have hcoef : 10 ^ 18 * (127 ^ 10 * 2 ^ 10) ≤ 361 ^ 10 * 3 ^ 7 * 54 ^ 8 := by norm_num
      have hmul : (127 ^ 10 * 2 ^ 10) * (10 ^ 18 * (radical n) ^ 32) <
          (127 ^ 10 * 2 ^ 10) * n ^ 19 := by
        calc (127 ^ 10 * 2 ^ 10) * (10 ^ 18 * (radical n) ^ 32)
            = (10 ^ 18 * (127 ^ 10 * 2 ^ 10)) * (radical n) ^ 32 := by ring
          _ ≤ (361 ^ 10 * 3 ^ 7 * 54 ^ 8) * (radical n) ^ 32 := Nat.mul_le_mul_right _ hcoef
          _ < (127 ^ 10 * 2 ^ 10) * n ^ 19 := by simpa only [mul_assoc] using hrad32
      exact Or.inr (Or.inr (Nat.lt_of_mul_lt_mul_left hmul))
    · by_cases hC13 : ∃ a ∈ S_w1, r ∣ a ^ 2 + a + 1
      · -- Subcase C1.3: `a ∈ S_w1` (`a ∤ h`) with `r ∣ a^2 + a + 1` ⇒ `39 * K^18 * rad^18 < n^11`
        obtain ⟨a, ha_w1, hr_a⟩ := hC13
        have ha_eq1 : a ∈ S_eq1 := (Finset.mem_filter.mp ha_w1).1
        have ha_nh : ¬ (a ∣ h) := (Finset.mem_filter.mp ha_w1).2
        have ha_S : a ∈ S := (Finset.mem_filter.mp ha_eq1).1
        have ha_ner : a ≠ r := (Finset.mem_erase.mp ha_S).1
        have ha_neq : a ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_S).2).1
        have ha_mem : a ∈ P.m.primeFactors := hS_mem a ha_S
        have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
        have ha_pos : 0 < a := ha_p.pos
        have ha_odd : Odd a := odd_of_mem_m_primeFactors_oc hodd P ha_mem
        have ha3 : 3 ≤ a := by have := ha_p.two_le; have := Nat.odd_iff.mp ha_odd; omega
        have h2r : 2 * r < 3 * a ^ 2 := by
          have hr_le : r ≤ a ^ 2 + a + 1 := Nat.le_of_dvd (by omega) hr_a
          nlinarith only [hr_le, ha3]
        have ha2_dvd_m2 : a ^ 2 ∣ P.m ^ 2 :=
          pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors ha_mem) 2
        have hcop_qa2 : Nat.Coprime (q ^ 2) (a ^ 2) :=
          ((Nat.coprime_primes hq_p ha_p).mpr ha_neq.symm).pow 2 2
        have hcop_ra2 : Nat.Coprime (r ^ 2) (a ^ 2) :=
          ((Nat.coprime_primes hr_p ha_p).mpr ha_ner.symm).pow 2 2
        have hcop_ah2 : Nat.Coprime (a ^ 2) h := (ha_p.coprime_iff_not_dvd.mpr ha_nh).pow_left 2
        have hq2r2a2_dvd : q ^ 2 * r ^ 2 * a ^ 2 ∣ P.m ^ 2 :=
          (hcop_qa2.mul_left hcop_ra2).mul_dvd_of_dvd_of_dvd hq2r2_dvd_m2 ha2_dvd_m2
        have hq2r2a2h_le : q ^ 2 * r ^ 2 * a ^ 2 * h ≤ P.m ^ 2 :=
          Nat.le_of_dvd (pow_pos hm_pos 2)
            (((hcop_qh2.mul_left hcop_rh2).mul_left hcop_ah2).mul_dvd_of_dvd_of_dvd
              hq2r2a2_dvd hh_dvd_m2)
        have hpqra : P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 < 2 * n := by
          calc P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 = (P.p * q ^ 2 * r ^ 2 * a ^ 2) * P.p := by ring
            _ < (P.p * q ^ 2 * r ^ 2 * a ^ 2) * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * P.p * (q ^ 2 * r ^ 2 * a ^ 2 * h) := by rw [hp1]; ring
            _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hq2r2a2h_le
            _ = 2 * (P.p * P.m ^ 2) := by ring
            _ = 2 * n := by rw [← hn1]
        have hp9_raw : 361 ^ 5 * 108 * P.p ^ 9 < 127 ^ 5 * 288 * n ^ 2 := by
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r ^ 6 * a ^ 4) ?_
          have hA := Nat.pow_le_pow_left h361 5
          have hB := Nat.pow_lt_pow_left h3q2 (by decide : 3 ≠ 0)
          have hC := Nat.pow_lt_pow_left h2r (by decide : 2 ≠ 0)
          have hD := Nat.pow_lt_pow_left hpqra (by decide : 2 ≠ 0)
          have hBCD := Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hC hD)
          calc (q ^ 10 * r ^ 6 * a ^ 4) * (361 ^ 5 * 108 * P.p ^ 9)
              = (361 * P.p) ^ 5 * ((3 * q ^ 2) ^ 3 *
                  ((2 * r) ^ 2 * (P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2) ^ 2)) := by ring
            _ ≤ (127 * q ^ 2) ^ 5 * ((3 * q ^ 2) ^ 3 *
                  ((2 * r) ^ 2 * (P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2) ^ 2)) :=
                Nat.mul_le_mul_right _ hA
            _ < (127 * q ^ 2) ^ 5 * ((2 * r ^ 2) ^ 3 * ((3 * a ^ 2) ^ 2 * (2 * n) ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left hBCD (by positivity)
            _ = (q ^ 10 * r ^ 6 * a ^ 4) * (127 ^ 5 * 288 * n ^ 2) := by ring
        have hcoef : 39 * (127 ^ 5 * 288) ≤ 361 ^ 5 * 108 := by norm_num
        have hp9 : 39 * P.p ^ 9 < n ^ 2 :=
          Nat.lt_of_mul_lt_mul_left (a := 127 ^ 5 * 288) <| by
            calc (127 ^ 5 * 288) * (39 * P.p ^ 9)
                = (39 * (127 ^ 5 * 288)) * P.p ^ 9 := by ring
              _ ≤ (361 ^ 5 * 108) * P.p ^ 9 := Nat.mul_le_mul_right _ hcoef
              _ < (127 ^ 5 * 288) * n ^ 2 := by simpa only [mul_assoc] using hp9_raw
        exact Or.inr (Or.inl (h39_of_p9 hp9))
      · -- Subcase C1.4: `r^2 ∣ ∏ x ∈ S_h1, (x^2 + x + 1)` ⇒ `r < 2 * s₁` ⇒ `39 * K^18 * rad^18 < n^11`
        have hr2_dvd_F : r ^ 2 ∣ ∏ x ∈ S, f x :=
          ((hr_p.coprime_iff_not_dvd.mpr hrk).pow_left 2).dvd_of_dvd_mul_left hr2_dvd_kF
        have hF_split1 : (∏ x ∈ S_ge2, f x) * (∏ x ∈ S_eq1, f x) = ∏ x ∈ S, f x :=
          Finset.prod_filter_mul_prod_filter_not S (fun x ↦ 2 ≤ P.m.factorization x) f
        have hF_split2 : (∏ x ∈ S_h1, f x) * (∏ x ∈ S_w1, f x) = ∏ x ∈ S_eq1, f x :=
          Finset.prod_filter_mul_prod_filter_not S_eq1 (fun x ↦ x ∣ h) f
        have hnr_ge2 : ¬ (r ∣ ∏ x ∈ S_ge2, f x) := fun hdvd ↦
          hC12 (prime_dvd_finset_prod_ic1 S_ge2 f hr_p hdvd)
        have hnr_w1 : ¬ (r ∣ ∏ x ∈ S_w1, f x) := fun hdvd ↦ by
          obtain ⟨a, ha_w1, hra⟩ := prime_dvd_finset_prod_ic1 S_w1 f hr_p hdvd
          rw [hSeq1_f a (Finset.mem_filter.mp ha_w1).1] at hra
          exact hC13 ⟨a, ha_w1, hra⟩
        have hr2_dvd_eq1 : r ^ 2 ∣ ∏ x ∈ S_eq1, f x :=
          ((hr_p.coprime_iff_not_dvd.mpr hnr_ge2).pow_left 2).dvd_of_dvd_mul_left
            (hF_split1.symm ▸ hr2_dvd_F)
        have hr2_dvd_h1 : r ^ 2 ∣ ∏ x ∈ S_h1, (x ^ 2 + x + 1) := by
          have h1 : r ^ 2 ∣ ∏ x ∈ S_h1, f x :=
            ((hr_p.coprime_iff_not_dvd.mpr hnr_w1).pow_left 2).dvd_of_dvd_mul_right
              (hF_split2.symm ▸ hr2_dvd_eq1)
          have hcongr : ∏ x ∈ S_h1, f x = ∏ x ∈ S_h1, (x ^ 2 + x + 1) :=
            Finset.prod_congr rfl fun x hx ↦ hSeq1_f x (Finset.mem_filter.mp hx).1
          rwa [hcongr] at h1
        set S_s1 : Finset ℕ := S_h1.filter (fun x ↦ ¬ (x ^ 2 ∣ h))
        set s₁ : ℕ := ∏ x ∈ S_s1, x
        have hs1_p : ∀ x ∈ S_s1, x.Prime := fun x hx ↦
          Nat.prime_of_mem_primeFactors
            (hS_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
        have hs1_pos : 0 < s₁ := Finset.prod_pos fun x hx ↦ (hs1_p x hx).pos
        have hr_lt_2s1 : r < 2 * s₁ := by
          rcases prime_sq_dvd_finset_prod_ic1 S_h1 (fun x ↦ x ^ 2 + x + 1) hr_p hr2_dvd_h1 with
            ⟨x, hx, hr2_x⟩ | ⟨x, hx, y, hy, hxy, hr_x, hr_y⟩
          · have hx_mem : x ∈ P.m.primeFactors :=
              hS_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
            have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc hodd P hx_mem
            have hx3 : 3 ≤ x := by have := hx_p.two_le; have := Nat.odd_iff.mp hx_odd; omega
            have h3r2 : 3 * r ^ 2 < 2 * x ^ 2 :=
              (three_mul_sq_le_quad_of_sq_dvd_ic1 hx_odd hx3 hr2_x).2
            by_cases hx2 : x ^ 2 ∣ h
            · exfalso
              have hx2_le_h : x ^ 2 ≤ h := Nat.le_of_dvd hh_pos hx2
              omega
            · have hxs : x ∈ S_s1 := Finset.mem_filter.mpr ⟨hx, hx2⟩
              have hx_le_s1 : x ≤ s₁ := Nat.le_of_dvd hs1_pos (Finset.dvd_prod_of_mem (fun z ↦ z) hxs)
              have hr_lt_x : r < x := by nlinarith only [h3r2]
              omega
          · have hpair : ∀ {a b : ℕ}, a ∈ S_h1 → b ∈ S_h1 → a < b →
                r ∣ a ^ 2 + a + 1 → r ∣ b ^ 2 + b + 1 → r < 2 * s₁ := by
              intro a b ha hb hlt hra hrb
              have ha_mem : a ∈ P.m.primeFactors :=
                hS_mem a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              have hb_mem : b ∈ P.m.primeFactors :=
                hS_mem b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
              have hr_2b : r < 2 * b :=
                (prime_dvd_quad_pair_bounds_ic1 hr_p
                  (odd_of_mem_m_primeFactors_oc hodd P ha_mem)
                  (odd_of_mem_m_primeFactors_oc hodd P hb_mem) hlt hra hrb).2
              by_cases hb2 : b ^ 2 ∣ h
              · exfalso
                have hb2_le_h : b ^ 2 ≤ h := Nat.le_of_dvd hh_pos hb2
                have hr2_lt : r ^ 2 < 4 * b ^ 2 := by
                  calc r ^ 2 < (2 * b) ^ 2 := Nat.pow_lt_pow_left hr_2b (by decide)
                    _ = 4 * b ^ 2 := by ring
                omega
              · have hbs : b ∈ S_s1 := Finset.mem_filter.mpr ⟨hb, hb2⟩
                have hb_le_s1 : b ≤ s₁ :=
                  Nat.le_of_dvd hs1_pos (Finset.dvd_prod_of_mem (fun z ↦ z) hbs)
                omega
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · exact hpair hx hy hlt hr_x hr_y
            · exact hpair hy hx hgt hr_y hr_x
        -- `q^2 * r^2 * s₁ * h ∣ P.m ^ 2` by prime-by-prime factorization comparison
        have hq2r2s1h_dvd : q ^ 2 * r ^ 2 * s₁ * h ∣ P.m ^ 2 := by
          rw [← Nat.factorization_le_iff_dvd (by positivity) (pow_ne_zero 2 hm_pos.ne')]
          intro x
          have hf_h_le : h.factorization x ≤ 2 * P.m.factorization x := by
            have h1 := (Nat.factorization_le_iff_dvd hh_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr
              hh_dvd_m2 x
            rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
          rw [Nat.factorization_mul (by positivity) hh_pos.ne',
            Nat.factorization_mul (by positivity) hs1_pos.ne',
            Nat.factorization_mul (pow_ne_zero 2 hq_p.ne_zero) (pow_ne_zero 2 hr_p.ne_zero),
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
            FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply,
            FunLike.coe_add, Pi.add_apply,
            smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
            hq_p.factorization, hr_p.factorization, Finsupp.single_apply, Finsupp.single_apply,
            factorization_prod_primes_ic1 S_s1 hs1_p x]
          by_cases hxq : x = q
          · subst hxq
            have hxs1 : x ∉ S_s1 := fun hm ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).2).1 rfl
            have hh0 : h.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hq_nh
            simp only [hr_neq.symm, hxs1, ↓reduceIte, hh0, he1]; omega
          · by_cases hxr : x = r
            · subst hxr
              have hxs1 : x ∉ S_s1 := fun hm ↦
                (Finset.mem_erase.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).1 rfl
              have hh0 : h.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hr_ndvd
              simp only [hxq, hxs1, ↓reduceIte, hh0, hf1]; omega
            · by_cases hxs1 : x ∈ S_s1
              · have hx_e1 : P.m.factorization x = 1 :=
                  hSeq1_e x (Finset.mem_filter.mp (Finset.mem_filter.mp hxs1).1).1
                have hx_n2 : ¬ (x ^ 2 ∣ h) := (Finset.mem_filter.mp hxs1).2
                have hh_le1 : h.factorization x ≤ 1 := by
                  by_contra hgt
                  exact hx_n2 (((hs1_p x hxs1).pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega))
                simp only [hxq, hxr, hxs1, ↓reduceIte, hx_e1]; omega
              · simp only [hxq, hxr, hxs1, ↓reduceIte]; omega
        have hq2r2s1h_le : q ^ 2 * r ^ 2 * s₁ * h ≤ P.m ^ 2 :=
          Nat.le_of_dvd (pow_pos hm_pos 2) hq2r2s1h_dvd
        have hmain : P.p ^ 2 * q ^ 2 * r ^ 3 < 4 * n := by
          have hlin : P.p ^ 2 * q ^ 2 * r ^ 2 * s₁ < 2 * n := by
            calc P.p ^ 2 * q ^ 2 * r ^ 2 * s₁ = (P.p * q ^ 2 * r ^ 2 * s₁) * P.p := by ring
              _ < (P.p * q ^ 2 * r ^ 2 * s₁) * (P.p + 1) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
              _ = 2 * P.p * (q ^ 2 * r ^ 2 * s₁ * h) := by rw [hp1]; ring
              _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hq2r2s1h_le
              _ = 2 * (P.p * P.m ^ 2) := by ring
              _ = 2 * n := by rw [← hn1]
          calc P.p ^ 2 * q ^ 2 * r ^ 3 = (P.p ^ 2 * q ^ 2 * r ^ 2) * r := by ring
            _ < (P.p ^ 2 * q ^ 2 * r ^ 2) * (2 * s₁) :=
                Nat.mul_lt_mul_of_pos_left hr_lt_2s1 (by positivity)
            _ = 2 * (P.p ^ 2 * q ^ 2 * r ^ 2 * s₁) := by ring
            _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
            _ = 4 * n := by ring
        have hp9_raw : 361 ^ 5 * 27 * P.p ^ 9 < 127 ^ 5 * 128 * n ^ 2 := by
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r ^ 6) ?_
          have hA := Nat.pow_le_pow_left h361 5
          have hB := Nat.pow_lt_pow_left h3q2 (by decide : 3 ≠ 0)
          have hC := Nat.pow_lt_pow_left hmain (by decide : 2 ≠ 0)
          calc (q ^ 10 * r ^ 6) * (361 ^ 5 * 27 * P.p ^ 9)
              = (361 * P.p) ^ 5 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 3) ^ 2) := by ring
            _ ≤ (127 * q ^ 2) ^ 5 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 3) ^ 2) :=
                Nat.mul_le_mul_right _ hA
            _ < (127 * q ^ 2) ^ 5 * ((2 * r ^ 2) ^ 3 * (4 * n) ^ 2) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hB hC) (by positivity)
            _ = (q ^ 10 * r ^ 6) * (127 ^ 5 * 128 * n ^ 2) := by ring
        have hcoef : 39 * (127 ^ 5 * 128) ≤ 361 ^ 5 * 27 := by norm_num
        have hp9 : 39 * P.p ^ 9 < n ^ 2 :=
          Nat.lt_of_mul_lt_mul_left (a := 127 ^ 5 * 128) <| by
            calc (127 ^ 5 * 128) * (39 * P.p ^ 9)
                = (39 * (127 ^ 5 * 128)) * P.p ^ 9 := by ring
              _ ≤ (361 ^ 5 * 27) * P.p ^ 9 := Nat.mul_le_mul_right _ hcoef
              _ < (127 ^ 5 * 128) * n ^ 2 := by simpa only [mul_assoc] using hp9_raw
        exact Or.inr (Or.inl (h39_of_p9 hp9))

end Strategy.Proofs
