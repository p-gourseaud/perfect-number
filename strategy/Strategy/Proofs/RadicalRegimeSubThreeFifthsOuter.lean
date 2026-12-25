module

public import Strategy.Proofs.RadicalRegimeOchemCore
import Strategy.Proofs.RadicalRegimeC2BAnnihilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Sub-`3/5` Outer Radical Branches (`RadicalRegimeSubThreeFifthsOuter`)

Proves the three sub-`73/122` outer radical branches for odd perfect numbers (`P.α = 1`,
zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only):

1. `odd_perfect_branch_H2a_sub_73_122`:
   Branch `H2a` (`e_q = 1, f_r = 2`), achieving `(radical n) ^ 92 < n ^ 55` unconditionally
   (without `10^17`), plus `2^37 * rad^18 < n^11`, `2^30 * rad^13 < n^8`, `2^23 * rad^8 < n^5`
   under `10 ^ 17 ≤ n`, via Lemma `A2` (`lemma_A2_sq_not_dvd_h`) and Lemma `Aa` (`a ∈ {0..4}`).
2. `odd_perfect_branch_H2b_sub_73_122`:
   Branch `H2b` (`e_q = 1, f_r ≥ 3`), achieving `(radical n) ^ 72 < n ^ 43` unconditionally
   (without `10^17`), plus all six `10^17`-amplified bounds.
3. `odd_perfect_branch_C1_r_dvd_h_sub_73_122`:
   Branch `C1 (r ∥ h)` (`q^2 ∣ r^2 + r + 1, e_r = 1, r ∣ h`), achieving `(radical n) ^ 18 < n ^ 11`
   unconditionally and `(radical n) ^ 72 < n ^ 43` together with all six amplified bounds
   under `10 ^ 17 ≤ n`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Local Helpers & Target-Bundle Upgraders -/

private theorem n_ge_five_mul_6435_sq_s35 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 5 * 6435 ^ 2 ≤ n := by
  have hm := m_ge_6435 n hodd hperf P
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_le : P.p ≤ P.p ^ P.α := by
    simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
  calc 5 * 6435 ^ 2 ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm 2)
    _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hp_le
    _ = n := P.hn_eq.symm

private theorem radical_sq_le_225_s35 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc 225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem sigma_one_prime_sq_s35 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_four_s35 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_eight_fac_s35 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_s35 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_s35 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_s35 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem linear_sigma_prime_pow_lt_s35 {r c : ℕ} (hr : r.Prime) (hrc : c ≤ r) (hc2 : 2 ≤ c)
    (e : ℕ) : (c - 1) * σ 1 (r ^ e) < c * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hcr : (c - 1) * r ≤ c * (r - 1) := by
    have h1 : (c - 1) * r + r = c * r := by
      calc (c - 1) * r + r = (c - 1 + 1) * r := by ring
        _ = c * r := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : c * (r - 1) + c = c * r := by
      calc c * (r - 1) + c = c * (r - 1 + 1) := by ring
        _ = c * r := by rw [Nat.sub_add_cancel hr.pos]
    omega
  have hmul : (r - 1) * ((c - 1) * σ 1 (r ^ e)) < (r - 1) * (c * r ^ e) := by
    calc (r - 1) * ((c - 1) * σ 1 (r ^ e)) = (c - 1) * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < (c - 1) * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by omega)
      _ = ((c - 1) * r) * r ^ e := by ring
      _ ≤ (c * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hcr
      _ = (r - 1) * (c * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_pred_mul_radical_le_s35 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem mul_pow_pred_mul_radical_le_s35 {m r t : ℕ} (hm0 : m ≠ 0)
    (hr : r ∈ m.primeFactors) (ht : t ∈ m.primeFactors) (hne : r ≠ t) :
    r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ≤ m := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht
  have hr_ge1 : 1 ≤ m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hr)
  have ht_ge1 : 1 ≤ m.factorization t :=
    (ht_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors ht)
  have ht_er : t ∈ m.primeFactors.erase r := Finset.mem_erase.mpr ⟨Ne.symm hne, ht⟩
  have hdvd : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p) ht_er]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p ^ m.factorization p) ht_er]
    have hL : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) *
        (r * (t * ∏ x ∈ (m.primeFactors.erase r).erase t, x)) =
        (r ^ (m.factorization r - 1) * r) * ((t ^ (m.factorization t - 1) * t) *
          ∏ x ∈ (m.primeFactors.erase r).erase t, x) := by ring
    rw [hL, ← pow_succ, Nat.sub_add_cancel hr_ge1, ← pow_succ, Nat.sub_add_cancel ht_ge1]
    refine mul_dvd_mul_left _ (mul_dvd_mul_left _ ?_)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
    have hs_in : s ∈ m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hne' : m.factorization s ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
    exact dvd_pow_self s hne'
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem brauer_three_mul_r_rad_le_s35 {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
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
  have h3r_le : 3 * r ≤ K := by rw [ht, mul_comm r t]; exact Nat.mul_le_mul_right r ht3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc 3 * r * radical n = P.p * (3 * r * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (K * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3r_le)
    _ = P.p * P.m := by rw [hm_eq]

private theorem prime_dvd_finset_prod_s35 {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_s35 {α : Type*} (s : Finset α) (f : α → ℕ)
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
          have h1 : p * p ∣ p * (u * ∏ x ∈ s, f x) := by rw [← sq, ← mul_assoc, ← hu]; exact hdvd
          have h2 : p ∣ u * ∏ x ∈ s, f x := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
          exact (hp.coprime_iff_not_dvd.mpr hpu).dvd_of_dvd_mul_left h2
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_s35 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_s35 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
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

private theorem exists_prime_dvd_sigma_of_dvd_index_s35 {n r : ℕ}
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
    rw [sigma_m_prod_s35 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    (coprime_prime_sigma_one_prime_pow hr_prime _).dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_s35 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_s35 {r h A : ℕ} (hr : r.Prime)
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

private theorem rad72_of_rad_pow_lt_s35 {n a b : ℕ} (hn_pos : 0 < n)
    (hraw : (radical n) ^ b < n ^ a) (hgap : a * 62 ≤ b * 37) :
    (radical n) ^ 62 < n ^ 37 := by
  have hpow : ((radical n) ^ 62) ^ b < (n ^ 37) ^ b := by
    calc ((radical n) ^ 62) ^ b = ((radical n) ^ b) ^ 62 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ a) ^ 62 := Nat.pow_lt_pow_left hraw (by decide)
      _ = n ^ (a * 62) := by rw [← pow_mul]
      _ ≤ n ^ (b * 37) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) hgap
      _ = (n ^ 37) ^ b := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ b (Nat.zero_le _) hpow

private theorem rad72_of_rad62_s35 {n : ℕ} (hn_pos : 0 < n) (h62 : (radical n) ^ 62 < n ^ 37) :
    (radical n) ^ 72 < n ^ 43 := by
  have hpow : ((radical n) ^ 72) ^ 31 < (n ^ 43) ^ 31 := by
    calc ((radical n) ^ 72) ^ 31 = ((radical n) ^ 62) ^ 36 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 37) ^ 36 := Nat.pow_lt_pow_left h62 (by decide)
      _ = n ^ (37 * 36) := by rw [← pow_mul]
      _ ≤ n ^ (43 * 31) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 43) ^ 31 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 31 (Nat.zero_le _) hpow

private theorem rad82_of_rad72_s35 {n : ℕ} (hn_pos : 0 < n) (h72 : (radical n) ^ 72 < n ^ 43) :
    (radical n) ^ 82 < n ^ 49 := by
  have hpow : ((radical n) ^ 82) ^ 36 < (n ^ 49) ^ 36 := by
    calc ((radical n) ^ 82) ^ 36 = ((radical n) ^ 72) ^ 41 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 43) ^ 41 := Nat.pow_lt_pow_left h72 (by decide)
      _ = n ^ (43 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 36) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 49) ^ 36 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 36 (Nat.zero_le _) hpow

private theorem rad92_of_rad82_s35 {n : ℕ} (hn_pos : 0 < n) (h82 : (radical n) ^ 82 < n ^ 49) :
    (radical n) ^ 92 < n ^ 55 := by
  have hpow : ((radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
    calc ((radical n) ^ 92) ^ 41 = ((radical n) ^ 82) ^ 46 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 49) ^ 46 := Nat.pow_lt_pow_left h82 (by decide)
      _ = n ^ (49 * 46) := by rw [← pow_mul]
      _ ≤ n ^ (55 * 41) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow

private theorem rad18_of_rad92 {n : ℕ} (hn_pos : 0 < n) (h92 : (radical n) ^ 92 < n ^ 55) :
    (radical n) ^ 18 < n ^ 11 := by
  simpa only [one_mul] using
    upgrade_rad_pow_of_lower_oc (C_raw := 1) (D_raw := 1) (C := 1) (N₀ := 1)
      hn_pos hn_pos (by simpa only [one_mul] using h92) (by decide) (by decide) (by norm_num)

private theorem rad18_of_rad72 {n : ℕ} (hn_pos : 0 < n) (h72 : (radical n) ^ 72 < n ^ 43) :
    (radical n) ^ 18 < n ^ 11 := by
  have h1 : ((radical n) ^ 18) ^ 4 < (n ^ 11) ^ 4 := by
    calc ((radical n) ^ 18) ^ 4 = (radical n) ^ 72 := by rw [← pow_mul]
      _ < n ^ 43 := h72
      _ ≤ n ^ 44 := Nat.pow_le_pow_right hn_pos (by decide)
      _ = (n ^ 11) ^ 4 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h1

private theorem six_bounds_of_three {n : ℕ}
    (h18 : 2 ^ 37 * (radical n) ^ 18 < n ^ 11)
    (h13 : 2 ^ 30 * (radical n) ^ 13 < n ^ 8)
    (h8 : 2 ^ 23 * (radical n) ^ 8 < n ^ 5) :
    10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
    2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5 :=
  ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 10 ^ 11 ≤ 2 ^ 37)) h18, h18,
   h13, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 10 ^ 9 ≤ 2 ^ 30)) h13,
   h8, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 8000000 ≤ 2 ^ 23)) h8⟩

private theorem close_H2a_from_raw {n a b C_raw D_raw : ℕ}
    (hn_no17 : 5 * 6435 ^ 2 ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a) (hD_pos : 0 < D_raw)
    (hg62 : a * 62 ≤ b * 37) (hg18 : a * 18 ≤ b * 11)
    (hg13 : a * 13 ≤ b * 8) (hg8 : a * 8 ≤ b * 5)
    (hc62 : D_raw ^ 62 ≤ C_raw ^ 62 * (5 * 6435 ^ 2) ^ (b * 37 - a * 62))
    (hc18 : (2 ^ 37) ^ b * D_raw ^ 18 ≤ C_raw ^ 18 * (10 ^ 17) ^ (b * 11 - a * 18))
    (hc13 : (2 ^ 30) ^ b * D_raw ^ 13 ≤ C_raw ^ 13 * (10 ^ 17) ^ (b * 8 - a * 13))
    (hc8 : (2 ^ 23) ^ b * D_raw ^ 8 ≤ C_raw ^ 8 * (10 ^ 17) ^ (b * 5 - a * 8)) :
    (radical n) ^ 62 < n ^ 37 ∧ (radical n) ^ 92 < n ^ 55 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have h62 : (radical n) ^ 62 < n ^ 37 := by
    simpa only [one_mul] using
      upgrade_rad_pow_of_lower_oc (C := 1) hn_no17 hn_pos hraw hD_pos hg62
        (by simpa only [one_pow, one_mul] using hc62)
  have h92 : (radical n) ^ 92 < n ^ 55 :=
    rad92_of_rad82_s35 hn_pos (rad82_of_rad72_s35 hn_pos (rad72_of_rad62_s35 hn_pos h62))
  refine ⟨h62, h92, rad18_of_rad92 hn_pos h92, fun hn17 ↦ six_bounds_of_three
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg18 hc18)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg13 hc13)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg8 hc8)⟩

private theorem close_H2a_92_tail_from_raw {n a b C_raw D_raw : ℕ}
    (hn_no17 : 5 * 6435 ^ 2 ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a) (hD_pos : 0 < D_raw)
    (hg92 : a * 92 ≤ b * 55) (hg18 : a * 18 ≤ b * 11)
    (hg13 : a * 13 ≤ b * 8) (hg8 : a * 8 ≤ b * 5)
    (hc92 : D_raw ^ 92 ≤ C_raw ^ 92 * (5 * 6435 ^ 2) ^ (b * 55 - a * 92))
    (hc18 : (2 ^ 37) ^ b * D_raw ^ 18 ≤ C_raw ^ 18 * (10 ^ 17) ^ (b * 11 - a * 18))
    (hc13 : (2 ^ 30) ^ b * D_raw ^ 13 ≤ C_raw ^ 13 * (10 ^ 17) ^ (b * 8 - a * 13))
    (hc8 : (2 ^ 23) ^ b * D_raw ^ 8 ≤ C_raw ^ 8 * (10 ^ 17) ^ (b * 5 - a * 8)) :
    (radical n) ^ 92 < n ^ 55 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have h92 : (radical n) ^ 92 < n ^ 55 := by
    simpa only [one_mul] using
      upgrade_rad_pow_of_lower_oc (C := 1) hn_no17 hn_pos hraw hD_pos hg92
        (by simpa only [one_pow, one_mul] using hc92)
  refine ⟨h92, rad18_of_rad92 hn_pos h92, fun hn17 ↦ six_bounds_of_three
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg18 hc18)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg13 hc13)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg8 hc8)⟩

private theorem close_H2b_from_raw {n a b C_raw D_raw : ℕ}
    (hn_no17 : 5 * 6435 ^ 2 ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a) (hD_pos : 0 < D_raw)
    (hg62 : a * 62 ≤ b * 37) (hg18 : a * 18 ≤ b * 11)
    (hg13 : a * 13 ≤ b * 8) (hg8 : a * 8 ≤ b * 5)
    (hc62 : D_raw ^ 62 ≤ C_raw ^ 62 * (5 * 6435 ^ 2) ^ (b * 37 - a * 62))
    (hc18 : (2 ^ 37) ^ b * D_raw ^ 18 ≤ C_raw ^ 18 * (10 ^ 17) ^ (b * 11 - a * 18))
    (hc13 : (2 ^ 30) ^ b * D_raw ^ 13 ≤ C_raw ^ 13 * (10 ^ 17) ^ (b * 8 - a * 13))
    (hc8 : (2 ^ 23) ^ b * D_raw ^ 8 ≤ C_raw ^ 8 * (10 ^ 17) ^ (b * 5 - a * 8)) :
    (radical n) ^ 62 < n ^ 37 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have h62 : (radical n) ^ 62 < n ^ 37 := by
    simpa only [one_mul] using
      upgrade_rad_pow_of_lower_oc (C := 1) hn_no17 hn_pos hraw hD_pos hg62
        (by simpa only [one_pow, one_mul] using hc62)
  refine ⟨h62, rad18_of_rad72 hn_pos (rad72_of_rad62_s35 hn_pos h62), fun hn17 ↦ six_bounds_of_three
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg18 hc18)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg13 hc13)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg8 hc8)⟩

private theorem close_C1_17_from_raw {n a b C_raw D_raw : ℕ}
    (hn17 : 10 ^ 17 ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a) (hD_pos : 0 < D_raw)
    (hg62 : a * 62 ≤ b * 37) (hg18 : a * 18 ≤ b * 11)
    (hg13 : a * 13 ≤ b * 8) (hg8 : a * 8 ≤ b * 5)
    (hc62 : D_raw ^ 62 ≤ C_raw ^ 62 * (10 ^ 17) ^ (b * 37 - a * 62))
    (hc18 : (2 ^ 37) ^ b * D_raw ^ 18 ≤ C_raw ^ 18 * (10 ^ 17) ^ (b * 11 - a * 18))
    (hc13 : (2 ^ 30) ^ b * D_raw ^ 13 ≤ C_raw ^ 13 * (10 ^ 17) ^ (b * 8 - a * 13))
    (hc8 : (2 ^ 23) ^ b * D_raw ^ 8 ≤ C_raw ^ 8 * (10 ^ 17) ^ (b * 5 - a * 8)) :
    (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
    8000000 * (radical n) ^ 8 < n ^ 5 :=
  ⟨by simpa only [one_mul] using
        upgrade_rad_pow_of_lower_oc (C := 1) hn17 hn_pos hraw hD_pos hg62
          (by simpa only [one_pow, one_mul] using hc62),
   six_bounds_of_three
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg18 hc18)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg13 hc13)
    (upgrade_rad_pow_of_lower_oc hn17 hn_pos hraw hD_pos hg8 hc8)⟩

private theorem small_p_223_raw {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hp223 : P.p ≤ 223) :
    225 * (radical n) ^ 2 < 224 * n ^ 1 := by
  rw [pow_one]
  exact lt_of_le_of_lt (le_trans (radical_sq_le_225_s35 hodd hperf P) (Nat.mul_le_mul_right n hp223))
    (Nat.mul_lt_mul_of_pos_right (by decide) hperf.2)

/-! ### Block 1 — Branch `H2a` (`e_q = 1, f_r = 2`): Sub-`73/122` (`55/92`) -/

private theorem h2a_r_ge_thirteen_s35
    {q r : ℕ} (hq_p : q.Prime) (hq1 : q % 3 = 1) (hr_p : r.Prime) (hr_odd : Odd r)
    (hq_dvd : q ∣ σ 1 (r ^ 4)) : 13 ≤ r := by
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  by_contra hlt
  have hcases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
    have := Nat.odd_iff.mp hr_odd; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [sigma_one_prime_four_s35 (by norm_num), show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_dvd
    have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_dvd)
    omega
  · rw [sigma_one_prime_four_s35 (by norm_num), show 5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 11 * 71 by norm_num] at hq_dvd
    rcases hq_p.dvd_mul.mp hq_dvd with h1 | h2
    · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h1; omega
    · have : q = 71 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h2; omega
  · rw [sigma_one_prime_four_s35 (by norm_num), show 7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801 by norm_num] at hq_dvd
    have : q = 2801 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hq_dvd
    omega
  · exact absurd hr_p (by norm_num)
  · rw [sigma_one_prime_four_s35 (by norm_num), show 11 ^ 4 + 11 ^ 3 + 11 ^ 2 + 11 + 1 = 5 * 3221 by norm_num] at hq_dvd
    rcases hq_p.dvd_mul.mp hq_dvd with h1 | h2
    · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h1; omega
    · have : q = 3221 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h2; omega

/-- Helper for `H2a`: if `q ∣ σ(r^4)` and `q ∣ σ(t^4)` with `r ≠ t` odd primes, then `5 * q^2 ≤ σ(r^4) * σ(t^4)`. -/
private theorem five_mul_sq_le_sigma_four_prod_s35
    {q r t : ℕ} (hr_p : r.Prime) (hr_odd : Odd r) (ht_p : t.Prime) (ht_odd : Odd t)
    (hrt : r ≠ t) (hqr : q ∣ σ 1 (r ^ 4)) (hqt : q ∣ σ 1 (t ^ 4)) :
    5 * q ^ 2 ≤ σ 1 (r ^ 4) * σ 1 (t ^ 4) := by
  obtain ⟨cr, hcr⟩ := hqr
  obtain ⟨ct, hct⟩ := hqt
  have hodd_four : ∀ x : ℕ, Odd x → Odd (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    rintro x ⟨u, rfl⟩; exact ⟨8 * u ^ 4 + 20 * u ^ 3 + 20 * u ^ 2 + 10 * u + 2, by ring⟩
  have hnot3_four : ∀ x : ℕ, ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    intro x ⟨c, hc⟩
    obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, x = 3 * u ∨ x = 3 * u + 1 ∨ x = 3 * u + 2 := ⟨x / 3, by omega⟩
    · have : (3 * u) ^ 4 + (3 * u) ^ 3 + (3 * u) ^ 2 + (3 * u) + 1 =
          3 * (27 * u ^ 4 + 9 * u ^ 3 + 3 * u ^ 2 + u) + 1 := by ring
      omega
    · have : (3 * u + 1) ^ 4 + (3 * u + 1) ^ 3 + (3 * u + 1) ^ 2 + (3 * u + 1) + 1 =
          3 * (27 * u ^ 4 + 45 * u ^ 3 + 30 * u ^ 2 + 10 * u + 1) + 2 := by ring
      omega
    · have : (3 * u + 2) ^ 4 + (3 * u + 2) ^ 3 + (3 * u + 2) ^ 2 + (3 * u + 2) + 1 =
          3 * (27 * u ^ 4 + 81 * u ^ 3 + 93 * u ^ 2 + 49 * u + 10) + 1 := by ring
      omega
  have hcr_odd : Odd cr :=
    odd_of_dvd_odd_oc (b := σ 1 (r ^ 4))
      (by rw [sigma_one_prime_four_s35 hr_p]; exact hodd_four r hr_odd) ⟨q, by rw [hcr, mul_comm]⟩
  have hct_odd : Odd ct :=
    odd_of_dvd_odd_oc (b := σ 1 (t ^ 4))
      (by rw [sigma_one_prime_four_s35 ht_p]; exact hodd_four t ht_odd) ⟨q, by rw [hct, mul_comm]⟩
  have hcr_n3 : ¬ (3 ∣ cr) := fun h ↦ by
    apply hnot3_four r; rw [← sigma_one_prime_four_s35 hr_p, hcr]; exact dvd_mul_of_dvd_right h q
  have hct_n3 : ¬ (3 ∣ ct) := fun h ↦ by
    apply hnot3_four t; rw [← sigma_one_prime_four_s35 ht_p, hct]; exact dvd_mul_of_dvd_right h q
  have hcr_pos : 1 ≤ cr := by have := Nat.odd_iff.mp hcr_odd; omega
  have hct_pos : 1 ≤ ct := by have := Nat.odd_iff.mp hct_odd; omega
  have hnot_both1 : ¬ (cr = 1 ∧ ct = 1) := by
    rintro ⟨rfl, rfl⟩
    rw [mul_one, sigma_one_prime_four_s35 hr_p] at hcr
    rw [mul_one, sigma_one_prime_four_s35 ht_p] at hct
    have heq : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by rw [hcr, ← hct]
    rcases lt_or_gt_of_ne hrt with hlt | hgt
    · have h1 := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    · have h1 := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0)
      have h3 := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
      omega
  have h5_le : 5 ≤ cr * ct := by
    by_cases hcr1 : cr = 1
    · have hct_ne1 : ct ≠ 1 := fun h ↦ hnot_both1 ⟨hcr1, h⟩
      have hct5 : 5 ≤ ct := by
        have := Nat.odd_iff.mp hct_odd
        have hne3 : ct ≠ 3 := fun h ↦ hct_n3 (by rw [h])
        omega
      rw [hcr1, one_mul]; exact hct5
    · have hcr5 : 5 ≤ cr := by
        have := Nat.odd_iff.mp hcr_odd
        have hne3 : cr ≠ 3 := fun h ↦ hcr_n3 (by rw [h])
        omega
      calc 5 = 5 * 1 := by decide
        _ ≤ cr * ct := Nat.mul_le_mul hcr5 hct_pos
  calc 5 * q ^ 2 ≤ (cr * ct) * q ^ 2 := Nat.mul_le_mul_right _ h5_le
    _ = (q * cr) * (q * ct) := by ring
    _ = σ 1 (r ^ 4) * σ 1 (t ^ 4) := by rw [← hcr, ← hct]

/-- Helper for `H2a` leaf `(4,1)` (`r^4 ∣ h ∧ t ∥ h`): closes all 4 subcases of `t ∣ σ(w^(2*e_w))`. -/
private theorem h2a_leaf_41_s35
    {n q r t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp223 : 223 < P.p) (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_dvd_σr : q ∣ σ 1 (r ^ 4))
    (ht_mem : t ∈ P.m.primeFactors) (ht_neq : t ≠ q) (ht_ner : t ≠ r)
    (hq_dvd_t2 : q ∣ t ^ 2 + t + 1)
    (hq19 : 19 ≤ q) (hr13 : 13 ≤ r) (ht5 : 5 ≤ t)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2))
    (hr4_h : r ^ 4 ∣ P.s * P.v ^ 2) (ht_h : t ∣ P.s * P.v ^ 2) (ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n)
    (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hEt : 4 * P.p < 13 * t ^ 3)
    (hEr4_361 : 361 * P.p < 508 * r ^ 6)
    (hH41 : P.p ^ 2 * q ^ 2 * t < 2 * n) :
    (radical n) ^ 62 < n ^ 37 ∧ (radical n) ^ 92 < n ^ 55 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have hn_no17 := n_ge_five_mul_6435_sq_s35 hodd hperf P
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos; have hTpos := ht_p.pos
  have hEr4 : 2 * P.p < 3 * r ^ 6 := by omega
  obtain ⟨w, hw_mem, hw_net, ht_dvd_σw⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_s35 P hα1 ht_mem ht_h ht2_nh
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc hodd P hw_mem
  have hew_pos : 1 ≤ P.m.factorization w :=
    (hw_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_mem)
  by_cases hwr : w = r
  · -- Subcase 1: `w = r` => `12 * q * t < 13 * r^4` => `47/80`
    rw [hwr, hf2] at ht_dvd_σw
    have hqt_dvd : q * t ∣ σ 1 (r ^ 4) :=
      ((Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm).mul_dvd_of_dvd_of_dvd hq_dvd_σr ht_dvd_σw
    have h12qt : 12 * q * t < 13 * r ^ 4 := by
      have h1 := linear_sigma_prime_pow_lt_s35 hr_p hr13 (by decide) 4
      have h2 := Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hqt_dvd
      calc 12 * q * t = 12 * (q * t) := by ring
        _ ≤ 12 * σ 1 (r ^ 4) := Nat.mul_le_mul_left 12 h2
        _ < 13 * r ^ 4 := h1
    have h80 : (9 ^ 40 * 361 ^ 17 * 4 ^ 9 * 12 ^ 20) * (radical n) ^ 80 <
        (2 ^ 7 * 127 ^ 17 * 13 ^ 29) * n ^ 47 := by
      have hW40 := Nat.pow_le_pow_left hW2 40
      have h361_17 := Nat.pow_le_pow_left h361 17
      have hH7 := Nat.pow_lt_pow_left hH41 (by decide : 7 ≠ 0)
      have hEt9 := Nat.pow_lt_pow_left hEt (by decide : 9 ≠ 0)
      have h12_20 := Nat.pow_lt_pow_left h12qt (by decide : 20 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 40 * q ^ 34 * r ^ 80 * t ^ 27) ?_
      calc (P.p ^ 40 * q ^ 34 * r ^ 80 * t ^ 27) *
            ((9 ^ 40 * 361 ^ 17 * 4 ^ 9 * 12 ^ 20) * (radical n) ^ 80)
          = ((9 * r ^ 2 * (radical n) ^ 2) ^ 40 * (361 * P.p) ^ 17) *
              ((P.p ^ 2 * q ^ 2 * t) ^ 7 * (4 * P.p) ^ 9 * (12 * q * t) ^ 20) := by ring
        _ ≤ ((P.p * n) ^ 40 * (127 * q ^ 2) ^ 17) *
              ((P.p ^ 2 * q ^ 2 * t) ^ 7 * (4 * P.p) ^ 9 * (12 * q * t) ^ 20) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hW40 h361_17)
        _ < ((P.p * n) ^ 40 * (127 * q ^ 2) ^ 17) *
              ((2 * n) ^ 7 * (13 * t ^ 3) ^ 9 * (13 * r ^ 4) ^ 20) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH7 hEt9) h12_20) (by positivity)
        _ = (P.p ^ 40 * q ^ 34 * r ^ 80 * t ^ 27) *
              ((2 ^ 7 * 127 ^ 17 * 13 ^ 29) * n ^ 47) := by ring
    exact close_H2a_from_raw hn_no17 hperf.2 h80 (by positivity)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases hew2 : 2 ≤ P.m.factorization w
    · -- Subcase 2: `w ≠ r, 2 ≤ e_w` => `W = w^(e_w-1) ≥ 5`, `71/120`
      set W : ℕ := w ^ (P.m.factorization w - 1)
      have hW_ge5 : 5 ≤ W := by
        have hw3 : 3 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
        by_cases hw_eq3 : w = 3
        · by_cases hew_eq2 : P.m.factorization w = 2
          · exfalso
            rw [hew_eq2, hw_eq3, sigma_one_prime_four_s35 Nat.prime_three,
              show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at ht_dvd_σw
            have ht11 : t = 11 :=
              (Nat.prime_dvd_prime_iff_eq ht_p (by norm_num)).mp (ht_p.dvd_of_dvd_pow ht_dvd_σw)
            rw [ht11, show 11 ^ 2 + 11 + 1 = 7 * 19 by norm_num] at hq_dvd_t2
            have hq_eq19 : q = 19 := by
              rcases hq_p.dvd_mul.mp hq_dvd_t2 with h7 | h19
              · have := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h7; omega
              · exact (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h19
            rw [he1, mul_one, sigma_one_prime_sq_s35 hq_p, hq_eq19,
              show 19 ^ 2 + 19 + 1 = 3 * 127 by norm_num] at hp_dvd_σq
            rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h3 | h127
            · have := Nat.le_of_dvd (by decide) h3; omega
            · have := Nat.le_of_dvd (by decide) h127; omega
          · have h3_le : 2 ≤ P.m.factorization w - 1 := by omega
            calc 5 ≤ 3 ^ 2 := by decide
              _ ≤ 3 ^ (P.m.factorization w - 1) := Nat.pow_le_pow_right (by decide) h3_le
              _ = W := by dsimp only [W]; rw [hw_eq3]
        · have hw5 : 5 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
          calc 5 ≤ w ^ 1 := by simpa only [pow_one] using hw5
            _ ≤ W := Nat.pow_le_pow_right hw_p.pos (by omega)
      have hrW_rad : r * W * radical n ≤ P.p * P.m := by
        have h1 := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem hw_mem (Ne.symm hwr)
        rw [hf2, show 2 - 1 = 1 by decide, pow_one] at h1
        calc r * W * radical n = P.p * (r * W * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have hW2_W : r ^ 2 * W ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
        have hsq := Nat.pow_le_pow_left hrW_rad 2
        refine Nat.le_of_mul_le_mul_left ?_ hPpos
        calc P.p * (r ^ 2 * W ^ 2 * (radical n) ^ 2) = P.p * (r * W * radical n) ^ 2 := by ring
          _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
          _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
          _ = P.p * (P.p * n) := by rw [← hn1]
      have hW2_5 : 25 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
        have h25 : 25 ≤ W ^ 2 := by calc 25 = 5 ^ 2 := by decide
          _ ≤ W ^ 2 := Nat.pow_le_pow_left hW_ge5 2
        calc 25 * r ^ 2 * (radical n) ^ 2 = r ^ 2 * 25 * (radical n) ^ 2 := by ring
          _ ≤ r ^ 2 * W ^ 2 * (radical n) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h25)
          _ ≤ P.p * n := hW2_W
      have h2t_W4 : 2 * t < 3 * W ^ 4 := by
        have h1 := lt_of_le_of_lt
          (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hw_p) ht_dvd_σw))
          (two_mul_sigma_prime_pow_lt_three_mul_s35 hw_p hw_odd (2 * P.m.factorization w))
        have h2 : w ^ (2 * P.m.factorization w) ≤ W ^ 4 := by
          calc w ^ (2 * P.m.factorization w) ≤ w ^ (4 * (P.m.factorization w - 1)) :=
                Nat.pow_le_pow_right hw_p.pos (by omega)
            _ = W ^ 4 := by dsimp only [W]; rw [mul_comm 4 _, pow_mul]
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left 3 h2)
      have hWpos : 0 < W := by omega
      have h120 : (25 ^ 40 * 361 ^ 31 * 4 ^ 7 * 2 ^ 10) * (radical n) ^ 120 <
          (2 ^ 11 * 127 ^ 11 * 13 ^ 7 * 508 ^ 20 * 3 ^ 10) * n ^ 71 := by
        have hA40 := Nat.pow_le_pow_left hW2_5 40
        have hB20 := Nat.pow_le_pow_left hW2_W 20
        have h361_11 := Nat.pow_le_pow_left h361 11
        have hH11 := Nat.pow_lt_pow_left hH41 (by decide : 11 ≠ 0)
        have hEt7 := Nat.pow_lt_pow_left hEt (by decide : 7 ≠ 0)
        have hEr20 := Nat.pow_lt_pow_left hEr4_361 (by decide : 20 ≠ 0)
        have hW10 := Nat.pow_lt_pow_left h2t_W4 (by decide : 10 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 60 * q ^ 22 * r ^ 120 * t ^ 21 * W ^ 40) ?_
        calc (P.p ^ 60 * q ^ 22 * r ^ 120 * t ^ 21 * W ^ 40) *
              ((25 ^ 40 * 361 ^ 31 * 4 ^ 7 * 2 ^ 10) * (radical n) ^ 120)
            = ((25 * r ^ 2 * (radical n) ^ 2) ^ 40 * (r ^ 2 * W ^ 2 * (radical n) ^ 2) ^ 20 *
                (361 * P.p) ^ 11) *
              (((P.p ^ 2 * q ^ 2 * t) ^ 11 * (4 * P.p) ^ 7) *
                ((361 * P.p) ^ 20 * (2 * t) ^ 10)) := by ring
          _ ≤ ((P.p * n) ^ 40 * (P.p * n) ^ 20 * (127 * q ^ 2) ^ 11) *
              (((P.p ^ 2 * q ^ 2 * t) ^ 11 * (4 * P.p) ^ 7) *
                ((361 * P.p) ^ 20 * (2 * t) ^ 10)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hA40 hB20) h361_11)
          _ < ((P.p * n) ^ 40 * (P.p * n) ^ 20 * (127 * q ^ 2) ^ 11) *
              (((2 * n) ^ 11 * (13 * t ^ 3) ^ 7) * ((508 * r ^ 6) ^ 20 * (3 * W ^ 4) ^ 10)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH11 hEt7)
                  (Nat.mul_lt_mul_of_lt_of_lt hEr20 hW10)) (by positivity)
          _ = (P.p ^ 60 * q ^ 22 * r ^ 120 * t ^ 21 * W ^ 40) *
              ((2 ^ 11 * 127 ^ 11 * 13 ^ 7 * 508 ^ 20 * 3 ^ 10) * n ^ 71) := by ring
      exact close_H2a_from_raw hn_no17 hperf.2 h120 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hew1 : P.m.factorization w = 1 := by omega
      by_cases hwq : w = q
      · -- Subcase 3: `w = q` => `2 * p * t < 3 * q^2` => `13/22`
        rw [hwq, he1, mul_one, sigma_one_prime_sq_s35 hq_p] at ht_dvd_σw
        have hp_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
        have ht_nep : t ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ ht_mem)
        have hpt_dvd : P.p * t ∣ q ^ 2 + q + 1 :=
          ((Nat.coprime_primes P.hp_prime ht_p).mpr ht_nep.symm).mul_dvd_of_dvd_of_dvd hp_quad ht_dvd_σw
        have h2pt : 2 * P.p * t < 3 * q ^ 2 := by
          have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hq_p hq_odd 2
          rw [sigma_one_prime_sq_s35 hq_p] at h1
          have h2 := Nat.le_of_dvd (by omega) hpt_dvd
          calc 2 * P.p * t = 2 * (P.p * t) := by ring
            _ ≤ 2 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 2 h2
            _ < 3 * q ^ 2 := h1
        have h66 : (9 ^ 33 * 2 ^ 6 * 4 ^ 4 * 2 ^ 11) * (radical n) ^ 66 <
            (2 ^ 6 * 3 ^ 6 * 13 ^ 4 * 3 ^ 11) * n ^ 39 := by
          have hW33 := Nat.pow_le_pow_left hW2 33
          have hH6 := Nat.pow_lt_pow_left hH41 (by decide : 6 ≠ 0)
          have hW3t6 := Nat.pow_lt_pow_left h2pt (by decide : 6 ≠ 0)
          have hEt4 := Nat.pow_lt_pow_left hEt (by decide : 4 ≠ 0)
          have hEr11 := Nat.pow_lt_pow_left hEr4 (by decide : 11 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 33 * q ^ 12 * r ^ 66 * t ^ 12) ?_
          calc (P.p ^ 33 * q ^ 12 * r ^ 66 * t ^ 12) *
                ((9 ^ 33 * 2 ^ 6 * 4 ^ 4 * 2 ^ 11) * (radical n) ^ 66)
              = (9 * r ^ 2 * (radical n) ^ 2) ^ 33 *
                (((P.p ^ 2 * q ^ 2 * t) ^ 6 * (2 * P.p * t) ^ 6) *
                  ((4 * P.p) ^ 4 * (2 * P.p) ^ 11)) := by ring
            _ ≤ (P.p * n) ^ 33 *
                (((P.p ^ 2 * q ^ 2 * t) ^ 6 * (2 * P.p * t) ^ 6) *
                  ((4 * P.p) ^ 4 * (2 * P.p) ^ 11)) := Nat.mul_le_mul_right _ hW33
            _ < (P.p * n) ^ 33 *
                (((2 * n) ^ 6 * (3 * q ^ 2) ^ 6) * ((13 * t ^ 3) ^ 4 * (3 * r ^ 6) ^ 11)) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH6 hW3t6)
                    (Nat.mul_lt_mul_of_lt_of_lt hEt4 hEr11)) (by positivity)
            _ = (P.p ^ 33 * q ^ 12 * r ^ 66 * t ^ 12) *
                ((2 ^ 6 * 3 ^ 6 * 13 ^ 4 * 3 ^ 11) * n ^ 39) := by ring
        exact close_H2a_from_raw hn_no17 hperf.2 h66 (by positivity)
          (by decide) (by decide) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- Subcase 4: `w ∉ {q, r, t}`, `e_w = 1` => `2 * t < 3 * w^2`, `w^2 ∤ h` => `25/42`
        rw [hew1, mul_one, sigma_one_prime_sq_s35 hw_p] at ht_dvd_σw
        have h2t_w2 : 2 * t < 3 * w ^ 2 := by
          have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hw_p hw_odd 2
          rw [sigma_one_prime_sq_s35 hw_p] at h1
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ht_dvd_σw)) h1
        have hw2_nh : ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
          intro hw2_h
          have hcop_rt : Nat.Coprime (r ^ 4) t := ((Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm).pow_left 4
          have hcop_rw : Nat.Coprime (r ^ 4) (w ^ 2) := ((Nat.coprime_primes hr_p hw_p).mpr (Ne.symm hwr)).pow 4 2
          have hcop_tw : Nat.Coprime t (w ^ 2) := ((Nat.coprime_primes ht_p hw_p).mpr (Ne.symm hw_net)).pow_right 2
          have hdvd_h : r ^ 4 * t * w ^ 2 ∣ P.s * P.v ^ 2 :=
            (hcop_rw.mul_left hcop_tw).mul_dvd_of_dvd_of_dvd (hcop_rt.mul_dvd_of_dvd_of_dvd hr4_h ht_h) hw2_h
          have hle_p1 : 2 * r ^ 4 * t * w ^ 2 ≤ P.p + 1 := by
            have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hdvd_h
            linarith
          have hcub : 8 * r ^ 12 * t ^ 3 * w ^ 6 ≤ (P.p + 1) ^ 3 := by
            calc 8 * r ^ 12 * t ^ 3 * w ^ 6 = (2 * r ^ 4 * t * w ^ 2) ^ 3 := by ring
              _ ≤ (P.p + 1) ^ 3 := Nat.pow_le_pow_left hle_p1 3
          have h4p2 : 4 * P.p ^ 2 < 9 * r ^ 12 := by
            calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
              _ < (3 * r ^ 6) ^ 2 := Nat.pow_lt_pow_left hEr4 (by decide)
              _ = 9 * r ^ 12 := by ring
          have h16p2 : 16 * P.p ^ 2 < 169 * t ^ 6 := by
            calc 16 * P.p ^ 2 = (4 * P.p) ^ 2 := by ring
              _ < (13 * t ^ 3) ^ 2 := Nat.pow_lt_pow_left hEt (by decide)
              _ = 169 * t ^ 6 := by ring
          have h8t3 : 8 * t ^ 3 < 27 * w ^ 6 := by
            calc 8 * t ^ 3 = (2 * t) ^ 3 := by ring
              _ < (3 * w ^ 2) ^ 3 := Nat.pow_lt_pow_left h2t_w2 (by decide)
              _ = 27 * w ^ 6 := by ring
          have hWpos := hw_p.pos
          have h4096 : 4096 * P.p ^ 4 < 41067 * (P.p + 1) ^ 3 := by
            refine Nat.lt_of_mul_lt_mul_left (a := t ^ 3) ?_
            calc t ^ 3 * (4096 * P.p ^ 4) = (4 * P.p ^ 2) * (16 * P.p ^ 2) * (64 * t ^ 3) := by ring
              _ < (9 * r ^ 12) * (169 * t ^ 6) * (64 * t ^ 3) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h4p2 h16p2) (by positivity)
              _ = 9 * 169 * (8 * r ^ 12 * t ^ 6) * (8 * t ^ 3) := by ring
              _ < 9 * 169 * (8 * r ^ 12 * t ^ 6) * (27 * w ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left h8t3 (by positivity)
              _ = t ^ 3 * (41067 * (8 * r ^ 12 * t ^ 3 * w ^ 6)) := by ring
              _ ≤ t ^ 3 * (41067 * (P.p + 1) ^ 3) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 41067 hcub)
          have hp224 : 224 ≤ P.p := by omega
          have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
          have h3 : 224 ^ 3 * (P.p + 1) ^ 3 ≤ 225 ^ 3 * P.p ^ 3 := by
            calc 224 ^ 3 * (P.p + 1) ^ 3 = (224 * (P.p + 1)) ^ 3 := by ring
              _ ≤ (225 * P.p) ^ 3 := Nat.pow_le_pow_left hp1_le 3
              _ = 225 ^ 3 * P.p ^ 3 := by ring
          have hmul : P.p ^ 3 * (4096 * 224 ^ 3 * P.p) < P.p ^ 3 * (41067 * 225 ^ 3) := by
            calc P.p ^ 3 * (4096 * 224 ^ 3 * P.p) = 224 ^ 3 * (4096 * P.p ^ 4) := by ring
              _ < 224 ^ 3 * (41067 * (P.p + 1) ^ 3) := Nat.mul_lt_mul_of_pos_left h4096 (by positivity)
              _ = 41067 * (224 ^ 3 * (P.p + 1) ^ 3) := by ring
              _ ≤ 41067 * (225 ^ 3 * P.p ^ 3) := Nat.mul_le_mul_left 41067 h3
              _ = P.p ^ 3 * (41067 * 225 ^ 3) := by ring
          have hlt := Nat.lt_of_mul_lt_mul_left hmul
          have hc : 41067 * 225 ^ 3 ≤ 4096 * 224 ^ 3 * 224 := by norm_num
          have hle : 4096 * 224 ^ 3 * 224 ≤ 4096 * 224 ^ 3 * P.p := Nat.mul_le_mul_left _ hp224
          omega
        have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
        have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
        have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
        have hcop_qw : Nat.Coprime q w := (Nat.coprime_primes hq_p hw_p).mpr (Ne.symm hwq)
        have hcop_rw : Nat.Coprime r w := (Nat.coprime_primes hr_p hw_p).mpr (Ne.symm hwr)
        have hcop_tw : Nat.Coprime t w := (Nat.coprime_primes ht_p hw_p).mpr (Ne.symm hw_net)
        have hqrtw_dvd : q * r ^ 2 * t * w ∣ P.m := by
          have hr2_dvd : r ^ 2 ∣ P.m := by rw [← hf2]; exact Nat.ordProj_dvd P.m r
          have h1 := (hcop_qr.pow_right 2).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr2_dvd
          have h2 := (hcop_qt.mul_left (hcop_rt.pow_left 2)).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors ht_mem)
          exact ((hcop_qw.mul_left (hcop_rw.pow_left 2)).mul_left hcop_tw).mul_dvd_of_dvd_of_dvd h2
            (Nat.dvd_of_mem_primeFactors hw_mem)
        set M_W : ℕ := P.m / (q * r ^ 2 * t * w)
        have hm_fac : P.m = q * r ^ 2 * t * w * M_W := (Nat.mul_div_cancel' hqrtw_dvd).symm
        have hMW_pos : 0 < M_W := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
        have hh_dvd : P.s * P.v ^ 2 ∣ r ^ 4 * t * w * M_W ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (w ^ 2 * (r ^ 4 * M_W ^ 2))) := by
            have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (w ^ 2 * (r ^ 4 * M_W ^ 2))) := by rw [hm_fac]; ring
            rw [← this, hm2_eq]; exact dvd_mul_right _ _
          have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
          have h3 := dvd_prime_mul_of_dvd_prime_sq_mul_s35 ht_p h2 ht2_nh
          have h4 : P.s * P.v ^ 2 ∣ w ^ 2 * (t * (r ^ 4 * M_W ^ 2)) := by
            rwa [show t * (w ^ 2 * (r ^ 4 * M_W ^ 2)) = w ^ 2 * (t * (r ^ 4 * M_W ^ 2)) by ring] at h3
          have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_s35 hw_p h4 hw2_nh
          rwa [show w * (t * (r ^ 4 * M_W ^ 2)) = r ^ 4 * t * w * M_W ^ 2 by ring] at h5
        have hWpos := hw_p.pos
        have hh_le : P.s * P.v ^ 2 ≤ r ^ 4 * t * w * M_W ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
        have hH41w : P.p ^ 2 * q ^ 2 * t * w < 2 * n := by
          calc P.p ^ 2 * q ^ 2 * t * w = (P.p * q ^ 2 * t * w) * P.p := by ring
            _ < (P.p * q ^ 2 * t * w) * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * P.p * q ^ 2 * t * w * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * P.p * q ^ 2 * t * w * (r ^ 4 * t * w * M_W ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (P.p * (q * r ^ 2 * t * w * M_W) ^ 2) := by ring
            _ = 2 * n := by rw [← hm_fac, ← hn1]
        have h42 : (9 ^ 21 * 361 ^ 4 * 4 ^ 2 * 2 ^ 9) * (radical n) ^ 42 <
            (2 ^ 4 * 127 ^ 4 * 13 ^ 2 * 3 ^ 9) * n ^ 25 := by
          have hW21 := Nat.pow_le_pow_left hW2 21
          have h361_4 := Nat.pow_le_pow_left h361 4
          have hH4 := Nat.pow_lt_pow_left hH41w (by decide : 4 ≠ 0)
          have hEt2 := Nat.pow_lt_pow_left hEt (by decide : 2 ≠ 0)
          have hW2t := Nat.pow_lt_pow_left h2t_w2 (by decide : 2 ≠ 0)
          have hEr7 := Nat.pow_lt_pow_left hEr4 (by decide : 7 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 8 * r ^ 42 * t ^ 6 * w ^ 4) ?_
          calc (P.p ^ 21 * q ^ 8 * r ^ 42 * t ^ 6 * w ^ 4) *
                ((9 ^ 21 * 361 ^ 4 * 4 ^ 2 * 2 ^ 9) * (radical n) ^ 42)
              = ((9 * r ^ 2 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 4) *
                (((P.p ^ 2 * q ^ 2 * t * w) ^ 4 * (4 * P.p) ^ 2) *
                  ((2 * t) ^ 2 * (2 * P.p) ^ 7)) := by ring
            _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 4) *
                (((P.p ^ 2 * q ^ 2 * t * w) ^ 4 * (4 * P.p) ^ 2) *
                  ((2 * t) ^ 2 * (2 * P.p) ^ 7)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hW21 h361_4)
            _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 4) *
                (((2 * n) ^ 4 * (13 * t ^ 3) ^ 2) * ((3 * w ^ 2) ^ 2 * (3 * r ^ 6) ^ 7)) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hEt2)
                    (Nat.mul_lt_mul_of_lt_of_lt hW2t hEr7)) (by positivity)
            _ = (P.p ^ 21 * q ^ 8 * r ^ 42 * t ^ 6 * w ^ 4) *
                ((2 ^ 4 * 127 ^ 4 * 13 ^ 2 * 3 ^ 9) * n ^ 25) := by ring
        exact close_H2a_from_raw hn_no17 hperf.2 h42 (by positivity)
          (by decide) (by decide) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem gcd_mul_of_coprime_s35 {h a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd h (a * b) = Nat.gcd h a * Nat.gcd h b := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hg : Nat.gcd h (a * b) ∣ a * b := Nat.gcd_dvd_right h (a * b)
    have heq : Nat.gcd (Nat.gcd h (a * b)) a * Nat.gcd (Nat.gcd h (a * b)) b =
        Nat.gcd h (a * b) :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hg
    rw [← heq]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd
      ((hcop.gcd_both h h).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private theorem prod_sq_dvd_of_each_s35 {h : ℕ} {S : Finset ℕ}
    (hprime : ∀ x ∈ S, x.Prime) (hdvd : ∀ x ∈ S, x ^ 2 ∣ h) :
    (∏ x ∈ S, x) ^ 2 ∣ h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_pow, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_pow]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) := by
      refine (Nat.Coprime.prod_right fun x hx ↦ ?_).pow 2 2
      exact (Nat.coprime_primes ha_p (hprime x (Finset.mem_insert_of_mem hx))).mpr
        (fun heq ↦ ha (heq ▸ hx))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hprime x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx)))

private theorem gcd_prod_dvd_of_each_s35 {h : ℕ} {S : Finset ℕ}
    (hprime : ∀ x ∈ S, x.Prime) (hnsq : ∀ x ∈ S, ¬ (x ^ 2 ∣ h)) :
    Nat.gcd h ((∏ x ∈ S, x) ^ 2) ∣ ∏ x ∈ S, x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_pow, Nat.gcd_one_right, dvd_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_pow]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s, x) ^ 2) := by
      refine (Nat.Coprime.prod_right fun x hx ↦ ?_).pow 2 2
      exact (Nat.coprime_primes ha_p (hprime x (Finset.mem_insert_of_mem hx))).mpr
        (fun heq ↦ ha (heq ▸ hx))
    rw [gcd_mul_of_coprime_s35 hcop]
    refine mul_dvd_mul ?_ (ih (fun x hx ↦ hprime x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hnsq x (Finset.mem_insert_of_mem hx)))
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow ha_p).mp (Nat.gcd_dvd_right h (a ^ 2))
    rw [hk_eq]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp only [pow_zero, one_dvd]
    · simp only [pow_one, dvd_refl]
    · exfalso; exact hnsq a (Finset.mem_insert_self a s) (hk_eq ▸ Nat.gcd_dvd_left h (a ^ 2))

private theorem gcd_prime_sq_of_par_s35 {h t : ℕ} (ht : t.Prime)
    (ht_h : t ∣ h) (ht2_nh : ¬ (t ^ 2 ∣ h)) : Nat.gcd h (t ^ 2) = t := by
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow ht).mp (Nat.gcd_dvd_right h (t ^ 2))
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exfalso
    have h1 : t ∣ Nat.gcd h (t ^ 2) := Nat.dvd_gcd ht_h (dvd_pow_self t (by decide))
    rw [hk_eq, pow_zero] at h1
    exact ht.not_dvd_one h1
  · simpa only [pow_one] using hk_eq
  · exfalso; exact ht2_nh (hk_eq ▸ Nat.gcd_dvd_left h (t ^ 2))

/-- **[Generalized Unitary `V₁`-Absorbing Escape for `H2a (0, 1)` (`r^2 ∣ B`)]**:
Absorbs `B = q * r^2 * t * ∏ V₁` (with `A = P.m / B > 1` by `no_odd_perfect_brauer`),
yielding `x ∈ {P.p, q, r, t}` with `P.p^4 * q^4 * r^12 * t^2 * x < 6 * n^2 * K^4` uniformly
for both `e_z = 1` and `e_z ≥ 2`, and closes all 4 cases (`61/104, 29/49, 19/32, 223/374 < 43/72 < 49/82`)
to `(radical n) ^ 82 < n ^ 49` unconditionally! -/
private theorem h2a_leaf_01_rad72
    {n q r t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (ht_mem : t ∈ P.m.primeFactors) (het1 : P.m.factorization t = 1)
    (ht_neq : t ≠ q) (ht_ner : t ≠ r)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr_nh : ¬ (r ∣ P.s * P.v ^ 2))
    (ht_h : t ∣ P.s * P.v ^ 2) (ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (hW4r : 12 * q < 13 * r ^ 4) (hEt : 4 * P.p < 13 * t ^ 3) :
    (radical n) ^ 62 < n ^ 37 := by
  classical
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  set K : ℕ := P.m / radical P.m
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have hK_pos : 0 < K := by omega
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm0).2
  have hKm_eq : K * radical P.m = P.m := Nat.div_mul_cancel (radical_dvd_self hm0).1
  have h3r_le_K : 3 * r ≤ K := by
    have h1 := brauer_three_mul_r_rad_le_s35 hodd hperf P hr_mem hf2
    have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hmul : (P.p * radical P.m) * (3 * r) ≤ (P.p * radical P.m) * K := by
      calc (P.p * radical P.m) * (3 * r) = 3 * r * radical n := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := h1
        _ = P.p * (K * radical P.m) := by rw [hKm_eq]
        _ = (P.p * radical P.m) * K := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
  have h9r2_le_K2 : 9 * r ^ 2 ≤ K ^ 2 := by
    calc 9 * r ^ 2 = (3 * r) ^ 2 := by ring
      _ ≤ K ^ 2 := Nat.pow_le_pow_left h3r_le_K 2
  -- Step 1: Unitary split `P.m = B * A` for `B = q * r^2 * t * ∏ V₁`
  set V₁ : Finset ℕ := P.m.primeFactors.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ h)
  have hV₁_p : ∀ x ∈ V₁, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hq_notV1 : q ∉ V₁ := fun hqV ↦
    hq_nh (dvd_trans (dvd_pow_self q (by decide)) (Finset.mem_filter.mp hqV).2.2)
  have hr_notV1 : r ∉ V₁ := fun hrV ↦ by
    have := (Finset.mem_filter.mp hrV).2.1; omega
  have ht_notV1 : t ∉ V₁ := fun htV ↦ ht2_nh (Finset.mem_filter.mp htV).2.2
  set S : Finset ℕ := insert q (insert r (insert t V₁))
  have hS_sub : S ⊆ P.m.primeFactors := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hxV
    · exact hq_mem
    · exact hr_mem
    · exact ht_mem
    · exact (Finset.mem_filter.mp hxV).1
  have hS_p : ∀ x ∈ S, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hS_sub hx)
  set V : ℕ := ∏ x ∈ V₁, x
  have hV_pos : 0 < V := Finset.prod_pos fun x hx ↦ (hV₁_p x hx).pos
  set B : ℕ := q * r ^ 2 * t * V
  have hB_eq_S : B = ∏ x ∈ S, x ^ P.m.factorization x := by
    have hq_not : q ∉ insert r (insert t V₁) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hr_neq.symm, ht_neq.symm, hq_notV1⟩
    have hr_not : r ∉ insert t V₁ := by
      simp only [Finset.mem_insert, not_or]; exact ⟨ht_ner.symm, hr_notV1⟩
    have hV_pow : ∏ x ∈ V₁, x ^ P.m.factorization x = V :=
      Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, pow_one]
    change q * r ^ 2 * t * V = ∏ x ∈ insert q (insert r (insert t V₁)), x ^ P.m.factorization x
    rw [Finset.prod_insert hq_not, Finset.prod_insert hr_not, Finset.prod_insert ht_notV1,
      he1, hf2, het1, pow_one, pow_one, hV_pow]
    ring
  set A : ℕ := ∏ x ∈ P.m.primeFactors \ S, x ^ P.m.factorization x
  have hBA : B * A = P.m := by
    have hm_fac : ∏ x ∈ P.m.primeFactors, x ^ P.m.factorization x = P.m := by
      rw [← Nat.support_factorization, ← Finsupp.prod]
      exact Nat.prod_factorization_pow_eq_self hm0
    calc B * A = A * (∏ x ∈ S, x ^ P.m.factorization x) := by rw [hB_eq_S, mul_comm]
      _ = ∏ x ∈ P.m.primeFactors, x ^ P.m.factorization x := Finset.prod_sdiff hS_sub
      _ = P.m := hm_fac
  have hB_dvd : B ∣ P.m := ⟨A, hBA.symm⟩
  have hB_pos : 0 < B := Nat.pos_of_dvd_of_pos hB_dvd hm_pos
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hBA; exact hm0 hBA.symm
  have hA_eq_div : P.m / B = A := by rw [← hBA, Nat.mul_div_cancel_left A hB_pos]
  have hcop : Nat.Coprime B A := by
    rw [hB_eq_S]
    refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
    have hy_m : y ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hy).1
    have hy_not : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hne : x ≠ y := fun heq ↦ hy_not (heq ▸ hx)
    exact ((Nat.coprime_primes (hS_p x hx) (Nat.prime_of_mem_primeFactors hy_m)).mpr hne).pow _ _
  have hB_lt : B < P.m := by
    by_contra hge
    have hB_eq : B = P.m := le_antisymm (Nat.le_of_dvd hm_pos hB_dvd) (by omega)
    have hA1 : A = 1 := by
      have : B * A = B * 1 := by rw [hBA, hB_eq, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hB_pos this
    have hrest : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := by
      intro s hs hsr
      have hsS : s ∈ S := by
        by_contra hsnot
        have hs_sd : s ∈ P.m.primeFactors \ S := Finset.mem_sdiff.mpr ⟨hs, hsnot⟩
        have hs_dvd_A : s ^ P.m.factorization s ∣ A := Finset.dvd_prod_of_mem _ hs_sd
        have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs
        have hfs : 1 ≤ P.m.factorization s :=
          (hs_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hs)
        have : s ∣ 1 := hA1 ▸ dvd_trans (dvd_pow_self s (by omega)) hs_dvd_A
        exact hs_p.not_dvd_one this
      simp only [S, Finset.mem_insert] at hsS
      rcases hsS with rfl | rfl | rfl | hsV
      · exact he1
      · exact absurd rfl hsr
      · exact het1
      · exact (Finset.mem_filter.mp hsV).2.1
    exact no_odd_perfect_brauer n hodd hperf P hr_mem hf2 hrest
  have hA_pf : A.primeFactors = P.m.primeFactors \ S := by
    have hB_pf : B.primeFactors = S := by
      ext x
      rw [Nat.mem_primeFactors, hB_eq_S]
      constructor
      · rintro ⟨hx_p, hx_dvd, _⟩
        obtain ⟨y, hyS, hxy⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hx_dvd
        have hxy' : x ∣ y := hx_p.dvd_of_dvd_pow hxy
        rw [(Nat.prime_dvd_prime_iff_eq hx_p (hS_p y hyS)).mp hxy']; exact hyS
      · intro hxS
        have hx_p : x.Prime := hS_p x hxS
        have hfx : 1 ≤ P.m.factorization x :=
          (hx_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (hS_sub hxS))
        exact ⟨hx_p, dvd_trans (dvd_pow_self x (by omega)) (Finset.dvd_prod_of_mem _ hxS),
          hB_eq_S ▸ hB_pos.ne'⟩
    have hdisj : Disjoint B.primeFactors A.primeFactors := hcop.disjoint_primeFactors
    have hunion : P.m.primeFactors = B.primeFactors ∪ A.primeFactors := by
      rw [← hBA, Nat.primeFactors_mul hB_pos.ne' hA_pos.ne']
    rw [hunion, hB_pf, Finset.union_sdiff_cancel_left (hB_pf ▸ hdisj)]
  have hA_fac : ∀ z ∈ A.primeFactors, A.factorization z = P.m.factorization z := by
    intro z hz
    have hz_notS : z ∉ S := by rw [hA_pf] at hz; exact (Finset.mem_sdiff.mp hz).2
    have hBz0 : B.factorization z = 0 := by
      have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz
      by_contra hne
      have hz_dvd_B : z ∣ B := (hz_p.dvd_iff_one_le_factorization hB_pos.ne').mpr (by omega)
      rw [hB_eq_S] at hz_dvd_B
      obtain ⟨y, hyS, hzy⟩ := (hz_p.prime.dvd_finsetProd_iff _).mp hz_dvd_B
      have := (Nat.prime_dvd_prime_iff_eq hz_p (hS_p y hyS)).mp (hz_p.dvd_of_dvd_pow hzy)
      exact hz_notS (this ▸ hyS)
    rw [← hBA, Nat.factorization_mul hB_pos.ne' hA_pos.ne', add_apply, hBz0, zero_add]
  -- Step 2: Compute `h_B = t * V^2` and `d_B = q^2 * r^4 * t`
  set h_B : ℕ := Nat.gcd h (B ^ 2)
  set d_B : ℕ := B ^ 2 / h_B
  have hcop_qr_V : Nat.Coprime (q * r ^ 2) V := by
    refine Nat.Coprime.prod_right fun y hy ↦ ?_
    have hy_p : y.Prime := hV₁_p y hy
    exact ((Nat.coprime_primes hq_p hy_p).mpr (fun heq ↦ hq_notV1 (heq ▸ hy))).mul_left
      (((Nat.coprime_primes hr_p hy_p).mpr (fun heq ↦ hr_notV1 (heq ▸ hy))).pow_left 2)
  have hcop_t_V : Nat.Coprime t V :=
    Nat.Coprime.prod_right fun y hy ↦
      (Nat.coprime_primes ht_p (hV₁_p y hy)).mpr (fun heq ↦ ht_notV1 (heq ▸ hy))
  have hcop_qr_t : Nat.Coprime (q * r ^ 2) t :=
    ((Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm).mul_left
      (((Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm).pow_left 2)
  have hV2_dvd_h : V ^ 2 ∣ h :=
    prod_sq_dvd_of_each_s35 hV₁_p fun x hx ↦ (Finset.mem_filter.mp hx).2.2
  have hcop_h_qr : Nat.Coprime h ((q * r ^ 2) ^ 2) :=
    ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.mul_right
      ((hr_p.coprime_iff_not_dvd.mpr hr_nh).symm.pow_right 2)).pow_right 2
  have hhB_eq : h_B = t * V ^ 2 := by
    change Nat.gcd h ((q * r ^ 2 * t * V) ^ 2) = t * V ^ 2
    rw [mul_pow, gcd_mul_of_coprime_s35 ((hcop_qr_V.mul_left hcop_t_V).pow 2 2),
      mul_pow, gcd_mul_of_coprime_s35 (hcop_qr_t.pow 2 2),
      hcop_h_qr.gcd_eq_one, one_mul,
      gcd_prime_sq_of_par_s35 ht_p ht_h ht2_nh,
      Nat.gcd_eq_right hV2_dvd_h]
  have hdB_eq : d_B = q ^ 2 * r ^ 4 * t := by
    change (q * r ^ 2 * t * V) ^ 2 / h_B = q ^ 2 * r ^ 4 * t
    rw [hhB_eq]
    have hid : (q * r ^ 2 * t * V) ^ 2 = (q ^ 2 * r ^ 4 * t) * (t * V ^ 2) := by ring
    rw [hid, Nat.mul_div_cancel _ (Nat.mul_pos ht_p.pos (pow_pos hV_pos 2))]
  -- Step 3: Escape `(x, z)` with `x ∈ {P.p, q, r, t}` and `z ∈ A.primeFactors`
  set h_A : ℕ := Nat.gcd h (A ^ 2)
  set d_A : ℕ := A ^ 2 / h_A
  have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
    have : B ^ 2 * A ^ 2 = P.m ^ 2 := by rw [← mul_pow, hBA]
    rw [this, hm2_eq]; exact dvd_mul_right h P.index
  have hh_split : h_B * h_A = h :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop.pow 2 2)).mpr hh_dvd
  have hB2_split : h_B * d_B = B ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
  have hA2_split : h_A * d_A = A ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h (A ^ 2))
  have hidx_eq : P.index = d_B * d_A := by
    have hmul : h * P.index = h * (d_B * d_A) := by
      calc h * P.index = P.m ^ 2 := hm2_eq.symm
        _ = B ^ 2 * A ^ 2 := by rw [← hBA, mul_pow]
        _ = (h_B * d_B) * (h_A * d_A) := by rw [← hB2_split, ← hA2_split]
        _ = (h_B * h_A) * (d_B * d_A) := by ring
        _ = h * (d_B * d_A) := by rw [hh_split]
    exact Nat.eq_of_mul_eq_mul_left hh_pos hmul
  have hexists : ∃ x ∈ ({P.p, q, r, t} : Finset ℕ), ∃ z ∈ A.primeFactors,
      x ∣ σ 1 (z ^ (2 * P.m.factorization z)) := by
    have hσ_split : σ 1 (B ^ 2) * σ 1 (A ^ 2) = (P.p * d_B) * d_A := by
      calc σ 1 (B ^ 2) * σ 1 (A ^ 2)
          = σ 1 (B ^ 2 * A ^ 2) := (isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)).symm
        _ = σ 1 (P.m ^ 2) := by rw [← mul_pow, hBA]
        _ = P.p * P.index := hσm_eq
        _ = (P.p * d_B) * d_A := by rw [hidx_eq]; ring
    have hpdB_dvd : P.p * d_B ∣ σ 1 (B ^ 2) * σ 1 (A ^ 2) := ⟨d_A, hσ_split⟩
    have hpdB_ndvd : ¬ (P.p * d_B ∣ σ 1 (B ^ 2)) :=
      proper_unitary_not_dvd_sigma P hα1 hB_dvd (hA_eq_div.symm ▸ hcop) hB_lt
    have hnot_cop : ¬ Nat.Coprime (P.p * d_B) (σ 1 (A ^ 2)) := fun hcop' ↦
      hpdB_ndvd (hcop'.dvd_of_dvd_mul_right hpdB_dvd)
    set g := Nat.gcd (P.p * d_B) (σ 1 (A ^ 2))
    have hg_ne1 : g ≠ 1 := hnot_cop
    set x := g.minFac
    have hx_p : x.Prime := Nat.minFac_prime hg_ne1
    have hx_dvd_g : x ∣ g := Nat.minFac_dvd g
    have hx_dvd_pdB : x ∣ P.p * d_B := dvd_trans hx_dvd_g (Nat.gcd_dvd_left _ _)
    have hx_dvd_σA : x ∣ σ 1 (A ^ 2) := dvd_trans hx_dvd_g (Nat.gcd_dvd_right _ _)
    have hx_mem : x ∈ ({P.p, q, r, t} : Finset ℕ) := by
      rw [hdB_eq] at hx_dvd_pdB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx_p.dvd_mul.mp hx_dvd_pdB with hxp | hxqrt
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx_p P.hp_prime).mp hxp)
      · rcases hx_p.dvd_mul.mp hxqrt with hxqr | hxt
        · rcases hx_p.dvd_mul.mp hxqr with hxq | hxr
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx_p hq_p).mp (hx_p.dvd_of_dvd_pow hxq)))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx_p hr_p).mp (hx_p.dvd_of_dvd_pow hxr))))
        · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hx_p ht_p).mp hxt)))
    have hσA_prod : σ 1 (A ^ 2) = ∏ z ∈ A.primeFactors, σ 1 (z ^ (2 * P.m.factorization z)) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hA_pos.ne'), Nat.primeFactors_pow A (by decide)]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      rw [Nat.factorization_pow]
      simp only [smul_apply, smul_eq_mul, hA_fac z hz]
    rw [hσA_prod] at hx_dvd_σA
    obtain ⟨z, hzA, hxz⟩ := (hx_p.prime.dvd_finsetProd_iff _).mp hx_dvd_σA
    exact ⟨x, hx_mem, z, hzA, hxz⟩
  obtain ⟨x, hx_mem, z, hzA, hxz⟩ := hexists
  -- Step 4: Unified bound `P.p^4 * q^4 * r^12 * t^2 * x < 6 * n^2 * K^4` (both `e_z = 1` and `e_z ≥ 2`)
  set A₁ := A.primeFactors.filter (fun y ↦ P.m.factorization y = 1)
  set A₂ := A.primeFactors.filter (fun y ↦ 2 ≤ P.m.factorization y)
  set m₁ := ∏ y ∈ A₁, y
  set m₂ := ∏ y ∈ A₂, y ^ P.m.factorization y
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (Finset.mem_filter.mp hy1).2
    have h2 := (Finset.mem_filter.mp hy2).2
    omega
  have hA_union : A₁ ∪ A₂ = A.primeFactors := by
    ext y
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      have hy_m : y ∈ P.m.primeFactors := by rw [hA_pf] at hy; exact (Finset.mem_sdiff.mp hy).1
      have hy_ge1 : 1 ≤ P.m.factorization y :=
        ((Nat.prime_of_mem_primeFactors hy_m).dvd_iff_one_le_factorization hm0).mp
          (Nat.dvd_of_mem_primeFactors hy_m)
      by_cases h1 : P.m.factorization y = 1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, by omega⟩
  have hA_eq_m12 : A = m₁ * m₂ := by
    have hA_fac_prod : ∏ y ∈ A.primeFactors, y ^ P.m.factorization y = A := by
      have h1 : ∏ y ∈ A.primeFactors, y ^ A.factorization y = A := by
        rw [← Nat.support_factorization, ← Finsupp.prod]
        exact Nat.prod_factorization_pow_eq_self hA_pos.ne'
      calc ∏ y ∈ A.primeFactors, y ^ P.m.factorization y
          = ∏ y ∈ A.primeFactors, y ^ A.factorization y :=
            Finset.prod_congr rfl fun y hy ↦ by rw [hA_fac y hy]
        _ = A := h1
    have hm1_eq : ∏ y ∈ A₁, y ^ P.m.factorization y = m₁ :=
      Finset.prod_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, pow_one]
    calc A = ∏ y ∈ A.primeFactors, y ^ P.m.factorization y := hA_fac_prod.symm
      _ = (∏ y ∈ A₁, y ^ P.m.factorization y) * (∏ y ∈ A₂, y ^ P.m.factorization y) := by
          rw [← hA_union, Finset.prod_union hA_disj]
      _ = m₁ * m₂ := by rw [hm1_eq]
  have hcop_m12 : Nat.Coprime m₁ m₂ := by
    refine Nat.Coprime.prod_left fun u hu ↦ Nat.Coprime.prod_right fun v hv ↦ ?_
    have hu_p : u.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1
    have hv_p : v.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hv).1
    have hne : u ≠ v := fun heq ↦ (Finset.disjoint_left.mp hA_disj hu) (heq ▸ hv)
    exact ((Nat.coprime_primes hu_p hv_p).mpr hne).pow_right _
  have hm₁_pos : 0 < m₁ :=
    Finset.prod_pos fun y hy ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos
  have hm₂_pos : 0 < m₂ :=
    Finset.prod_pos fun y hy ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos _
  set h₁ := Nat.gcd h (m₁ ^ 2)
  set h₂ := Nat.gcd h (m₂ ^ 2)
  have hhA_split : h_A = h₁ * h₂ := by
    dsimp only [h_A, h₁, h₂]
    rw [hA_eq_m12, mul_pow, gcd_mul_of_coprime_s35 (hcop_m12.pow 2 2)]
  have hh₁_le : h₁ ≤ m₁ := by
    have hdvd : h₁ ∣ m₁ := by
      refine gcd_prod_dvd_of_each_s35
        (fun y hy ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1) ?_
      intro y hy hy2
      have hyA : y ∈ A.primeFactors := (Finset.mem_filter.mp hy).1
      have hy1 : P.m.factorization y = 1 := (Finset.mem_filter.mp hy).2
      rw [hA_pf] at hyA
      have hym : y ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hyA).1
      have hynotS : y ∉ S := (Finset.mem_sdiff.mp hyA).2
      have hyV₁ : y ∈ V₁ := Finset.mem_filter.mpr ⟨hym, hy1, hy2⟩
      exact hynotS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyV₁)))
    exact Nat.le_of_dvd hm₁_pos hdvd
  have hh₂_le : h₂ ≤ m₂ ^ 2 := Nat.le_of_dvd (pow_pos hm₂_pos 2) (Nat.gcd_dvd_right h (m₂ ^ 2))
  have hr4_m2_le_K4 : r ^ 4 * m₂ ^ 2 ≤ K ^ 4 := by
    have hrad_fac : ∀ w : ℕ, (radical P.m).factorization w = if w ∈ P.m.primeFactors then 1 else 0 := by
      intro w; unfold radical
      rw [Nat.factorization_prod_apply fun y hy ↦ (Nat.prime_of_mem_primeFactors hy).ne_zero]
      have hsum : ∑ y ∈ P.m.primeFactors, y.factorization w =
          ∑ y ∈ P.m.primeFactors, if w = y then 1 else 0 :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [(Nat.prime_of_mem_primeFactors hy).factorization, Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq]
    have hK_fac : ∀ y ∈ P.m.primeFactors, P.m.factorization y = K.factorization y + 1 := fun y hy ↦ by
      rw [← hKm_eq, Nat.factorization_mul hK_pos.ne' hrad_m_pos.ne', add_apply, hrad_fac y]
      simp only [hy, ↓reduceIte]
    have hr_notA2 : r ∉ A₂ := fun hrA2 ↦ by
      have hrA : r ∈ A.primeFactors := (Finset.mem_filter.mp hrA2).1
      rw [hA_pf] at hrA
      exact (Finset.mem_sdiff.mp hrA).2 (by simp [S])
    have hdvd : r ^ 4 * m₂ ^ 2 ∣ K ^ 4 := by
      rw [← Nat.factorization_le_iff_dvd
        (mul_ne_zero (pow_ne_zero 4 hr_p.ne_zero) (pow_ne_zero 2 hm₂_pos.ne'))
        (pow_ne_zero 4 hK_pos.ne')]
      intro w
      rw [Nat.factorization_mul (pow_ne_zero 4 hr_p.ne_zero) (pow_ne_zero 2 hm₂_pos.ne'), add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
        smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hm2_fac : m₂.factorization w = if w ∈ A₂ then P.m.factorization w else 0 := by
        dsimp only [m₂]
        rw [Nat.factorization_prod_apply fun y hy ↦
          (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos _).ne']
        have hsum : ∑ y ∈ A₂, (y ^ P.m.factorization y).factorization w =
            ∑ y ∈ A₂, if w = y then P.m.factorization y else 0 :=
          Finset.sum_congr rfl fun y hy ↦ by
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).factorization,
              Finsupp.single_apply]
            split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq]
      rw [hm2_fac]
      by_cases hwr : w = r
      · rw [hwr]
        simp only [hr_notA2, ↓reduceIte, hr_p.factorization_self]
        have := hK_fac r hr_mem; omega
      · rw [hr_p.factorization, Finsupp.single_eq_of_ne hwr, mul_zero, zero_add]
        split_ifs with hwA2
        · have hwA : w ∈ A.primeFactors := (Finset.mem_filter.mp hwA2).1
          rw [hA_pf] at hwA
          have hwm : w ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hwA).1
          have hw2 : 2 ≤ P.m.factorization w := (Finset.mem_filter.mp hwA2).2
          have := hK_fac w hwm; omega
        · omega
    exact Nat.le_of_dvd (pow_pos hK_pos 4) hdvd
  have hzm : z ∈ P.m.primeFactors := by rw [hA_pf] at hzA; exact (Finset.mem_sdiff.mp hzA).1
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hzm
  have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc hodd P hzm
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hzm)
  have hhA_pos : 0 < h_A := Nat.gcd_pos_of_pos_left _ hh_pos
  have h4hA : 4 * h_A ^ 2 * x * r ^ 4 < 6 * A ^ 4 * K ^ 4 := by
    by_cases hz1 : P.m.factorization z = 1
    · have h2x_lt : 2 * x < 3 * z ^ 2 := by
        have hx_le : x ≤ σ 1 (z ^ 2) := by
          rw [hz1, mul_one] at hxz; exact Nat.le_of_dvd (sigma_prime_pow_pos_s35 hz_p) hxz
        have h3 := two_mul_sigma_prime_pow_lt_three_mul_s35 hz_p hz_odd 2
        omega
      have hz_le_m1 : z ≤ m₁ :=
        Nat.le_of_dvd hm₁_pos (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hzA, hz1⟩))
      have hr4_le_K4 : r ^ 4 ≤ K ^ 4 :=
        Nat.pow_le_pow_left (by omega : r ≤ K) 4
      have h4_base : 4 * h_A ^ 2 * x < 6 * A ^ 4 := by
        calc 4 * h_A ^ 2 * x = 2 * h_A ^ 2 * (2 * x) := by ring
          _ < 2 * h_A ^ 2 * (3 * z ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h2x_lt (by positivity)
          _ = 6 * h₁ ^ 2 * h₂ ^ 2 * z ^ 2 := by rw [hhA_split]; ring
          _ ≤ 6 * m₁ ^ 2 * (m₂ ^ 2) ^ 2 * m₁ ^ 2 := by
              exact Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh₁_le 2))
                  (Nat.pow_le_pow_left hh₂_le 2))
                (Nat.pow_le_pow_left hz_le_m1 2)
          _ = 6 * (m₁ * m₂) ^ 4 := by ring
          _ = 6 * A ^ 4 := by rw [← hA_eq_m12]
      calc 4 * h_A ^ 2 * x * r ^ 4 < (6 * A ^ 4) * r ^ 4 :=
            Nat.mul_lt_mul_of_pos_right h4_base (pow_pos hr_p.pos 4)
        _ ≤ (6 * A ^ 4) * K ^ 4 := Nat.mul_le_mul_left _ hr4_le_K4
    · have hz2 : 2 ≤ P.m.factorization z := by omega
      have h2x_lt : 2 * x < 3 * z ^ (2 * P.m.factorization z) := by
        have hx_le : x ≤ σ 1 (z ^ (2 * P.m.factorization z)) :=
          Nat.le_of_dvd (sigma_prime_pow_pos_s35 hz_p) hxz
        have h3 := two_mul_sigma_prime_pow_lt_three_mul_s35 hz_p hz_odd (2 * P.m.factorization z)
        omega
      have hz_le_m2 : z ^ P.m.factorization z ≤ m₂ :=
        Nat.le_of_dvd hm₂_pos
          (Finset.dvd_prod_of_mem (fun y ↦ y ^ P.m.factorization y) (Finset.mem_filter.mpr ⟨hzA, hz2⟩))
      have hz2e_le : r ^ 4 * z ^ (2 * P.m.factorization z) ≤ K ^ 4 := by
        calc r ^ 4 * z ^ (2 * P.m.factorization z)
            = r ^ 4 * (z ^ P.m.factorization z) ^ 2 := by rw [mul_comm 2, pow_mul]
          _ ≤ r ^ 4 * m₂ ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz_le_m2 2)
          _ ≤ K ^ 4 := hr4_m2_le_K4
      have hm1_le : m₁ ^ 2 ≤ m₁ ^ 4 := by
        calc m₁ ^ 2 = m₁ ^ 2 * 1 := (mul_one _).symm
          _ ≤ m₁ ^ 2 * m₁ ^ 2 := Nat.mul_le_mul_left _ (pow_pos hm₁_pos 2)
          _ = m₁ ^ 4 := by ring
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_p.pos 4
      calc 4 * h_A ^ 2 * x * r ^ 4 = (2 * h_A ^ 2 * r ^ 4) * (2 * x) := by ring
        _ < (2 * h_A ^ 2 * r ^ 4) * (3 * z ^ (2 * P.m.factorization z)) :=
            Nat.mul_lt_mul_of_pos_left h2x_lt (by positivity)
        _ = 6 * h₁ ^ 2 * h₂ ^ 2 * (r ^ 4 * z ^ (2 * P.m.factorization z)) := by rw [hhA_split]; ring
        _ ≤ 6 * m₁ ^ 2 * (m₂ ^ 2) ^ 2 * K ^ 4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh₁_le 2))
                (Nat.pow_le_pow_left hh₂_le 2))
              hz2e_le
        _ ≤ 6 * m₁ ^ 4 * (m₂ ^ 2) ^ 2 * K ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hm1_le))
        _ = 6 * (m₁ * m₂) ^ 4 * K ^ 4 := by ring
        _ = 6 * A ^ 4 * K ^ 4 := by rw [← hA_eq_m12]
  have hLHS_id : P.p * (P.p + 1) * d_B = 2 * P.p * B ^ 2 * h_A := by
    calc P.p * (P.p + 1) * d_B = P.p * (2 * h) * d_B := by rw [hp1]
      _ = P.p * (2 * (h_B * h_A)) * d_B := by rw [← hh_split]
      _ = 2 * P.p * (h_B * d_B) * h_A := by ring
      _ = 2 * P.p * B ^ 2 * h_A := by rw [hB2_split]
  have hn_id : n = P.p * B ^ 2 * A ^ 2 := by
    calc n = P.p * P.m ^ 2 := hn1
      _ = P.p * (B * A) ^ 2 := by rw [← hBA]
      _ = P.p * B ^ 2 * A ^ 2 := by ring
  have hesc : P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * x < 6 * n ^ 2 * K ^ 4 := by
    have hp_le : P.p ^ 2 ≤ P.p * (P.p + 1) := by nlinarith only [P.hp_prime.pos]
    calc P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * x
        = (P.p ^ 2 * (q ^ 2 * r ^ 4 * t)) ^ 2 * x * r ^ 4 := by ring
      _ ≤ (P.p * (P.p + 1) * (q ^ 2 * r ^ 4 * t)) ^ 2 * x * r ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right x
            (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2))
      _ = (P.p * (P.p + 1) * d_B) ^ 2 * x * r ^ 4 := by rw [← hdB_eq]
      _ = (2 * P.p * B ^ 2 * h_A) ^ 2 * x * r ^ 4 := by rw [hLHS_id]
      _ = (P.p ^ 2 * B ^ 4) * (4 * h_A ^ 2 * x * r ^ 4) := by ring
      _ < (P.p ^ 2 * B ^ 4) * (6 * A ^ 4 * K ^ 4) :=
          Nat.mul_lt_mul_of_pos_left h4hA (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hB_pos 4))
      _ = 6 * (P.p * B ^ 2 * A ^ 2) ^ 2 * K ^ 4 := by ring
      _ = 6 * n ^ 2 * K ^ 4 := by rw [← hn_id]
  -- Helper: `(9 * r^2)^(V - 2u) * K^(4u) * rad^(2V) ≤ P.p^V * n^V` whenever `2 * u ≤ V`
  have hK_combine : ∀ u V : ℕ, 2 * u ≤ V →
      (9 * r ^ 2) ^ (V - 2 * u) * K ^ (4 * u) * (radical n) ^ (2 * V) ≤ P.p ^ V * n ^ V := by
    intro u V h2uV
    calc (9 * r ^ 2) ^ (V - 2 * u) * K ^ (4 * u) * (radical n) ^ (2 * V)
        ≤ (K ^ 2) ^ (V - 2 * u) * K ^ (4 * u) * (radical n) ^ (2 * V) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h9r2_le_K2 _))
      _ = (K ^ (2 * (V - 2 * u)) * K ^ (4 * u)) * (radical n) ^ (2 * V) := by
          rw [← pow_mul]
      _ = K ^ (2 * V) * (radical n) ^ (2 * V) := by
          rw [← pow_add, show 2 * (V - 2 * u) + 4 * u = 2 * V by omega]
      _ = (K ^ 2 * (radical n) ^ 2) ^ V := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (P.p * n) ^ V := by rw [hK2_eq]
      _ = P.p ^ V * n ^ V := by rw [mul_pow]
  -- Symbolic constant helper (zero big `norm_num`): `6^u * 127^WQ * 13^(WR + WT) ≤ 9^V9 * 361^WQ * 12^WR * 4^WT`
  have hconst_sym : ∀ u V9 WQ WR WT : ℕ, u + WT + (WR + 1) / 2 ≤ V9 →
      6 ^ u * 127 ^ WQ * 13 ^ (WR + WT) ≤ 9 ^ V9 * 361 ^ WQ * 12 ^ WR * 4 ^ WT := by
    intro u V9 WQ WR WT hsum
    have h6 : 6 ^ u ≤ 9 ^ u := Nat.pow_le_pow_left (by decide) u
    have h127 : 127 ^ WQ ≤ 361 ^ WQ := Nat.pow_le_pow_left (by decide) WQ
    have hWT : 13 ^ WT ≤ 9 ^ WT * 4 ^ WT := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) WT
    have hWR : 13 ^ WR ≤ 9 ^ ((WR + 1) / 2) * 12 ^ WR := by
      have h2 : 13 ^ (2 * (WR / 2)) ≤ 9 ^ (WR / 2) * 12 ^ (2 * (WR / 2)) := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide : 13 ^ 2 ≤ 9 * 12 ^ 2) (WR / 2)
      rcases Nat.even_or_odd WR with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv : WR / 2 = m := by omega
        have hdiv1 : (WR + 1) / 2 = m := by omega
        have h2m : 2 * (WR / 2) = WR := by omega
        rw [h2m, hdiv] at h2
        rw [hdiv1]
        exact h2
      · have hdiv : WR / 2 = m := by omega
        have hdiv1 : (WR + 1) / 2 = m + 1 := by omega
        have h2m : 2 * (WR / 2) + 1 = WR := by omega
        have h12 : 12 ^ WR = 12 ^ (2 * m) * 12 := by rw [hm, pow_succ]
        calc 13 ^ WR = 13 ^ (2 * (WR / 2)) * 13 := by rw [← pow_succ, h2m]
          _ ≤ (9 ^ (WR / 2) * 12 ^ (2 * (WR / 2))) * (9 * 12) :=
              Nat.mul_le_mul h2 (by decide)
          _ = 9 ^ ((WR + 1) / 2) * 12 ^ WR := by
              rw [hdiv1, hdiv, pow_succ, h12]; ring
    have h9pow : 9 ^ u * 9 ^ WT * 9 ^ ((WR + 1) / 2) ≤ 9 ^ V9 := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) hsum
    calc 6 ^ u * 127 ^ WQ * 13 ^ (WR + WT)
        = 6 ^ u * 127 ^ WQ * (13 ^ WR * 13 ^ WT) := by rw [pow_add]
      _ ≤ 9 ^ u * 361 ^ WQ * ((9 ^ ((WR + 1) / 2) * 12 ^ WR) * (9 ^ WT * 4 ^ WT)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6 h127) (Nat.mul_le_mul hWR hWT)
      _ = (9 ^ u * 9 ^ WT * 9 ^ ((WR + 1) / 2)) * 361 ^ WQ * 12 ^ WR * 4 ^ WT := by ring
      _ ≤ 9 ^ V9 * 361 ^ WQ * 12 ^ WR * 4 ^ WT :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h9pow))
  -- Step 5: 4-way closure for `x ∈ {P.p, q, r, t}` (all `≤ 223/374 < 43/72 < 49/82` with `D_raw ≤ C_raw`)
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos
  have hRpos := hr_p.pos; have hTpos := ht_p.pos; have hNpos := hperf.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with hx | hx | hx | hx
  · -- `x = P.p`: `61/104` (`u=9, V=104, WQ=53, WR=70, WT=6`)
    rw [hx] at hesc
    have hraw : (9 ^ 86 * 361 ^ 53 * 12 ^ 70 * 4 ^ 6) * (radical n) ^ 208 <
        (6 ^ 9 * 127 ^ 53 * 13 ^ 76) * n ^ 122 := by
      have hK_st := hK_combine 9 104 (by decide)
      have hQ := Nat.pow_le_pow_left h361 53
      have hE := Nat.pow_lt_pow_left hesc (by decide : 9 ≠ 0)
      have hR := Nat.pow_lt_pow_left hW4r (by decide : 70 ≠ 0)
      have hT := Nat.pow_lt_pow_left hEt (by decide : 6 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 104 * q ^ 106 * r ^ 280 * t ^ 18 * K ^ 36) ?_
      calc (P.p ^ 104 * q ^ 106 * r ^ 280 * t ^ 18 * K ^ 36) *
            ((9 ^ 86 * 361 ^ 53 * 12 ^ 70 * 4 ^ 6) * (radical n) ^ 208)
          = ((9 * r ^ 2) ^ (104 - 2 * 9) * K ^ (4 * 9) * (radical n) ^ (2 * 104)) *
            ((361 * P.p) ^ 53 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * P.p) ^ 9 *
              ((12 * q) ^ 70 * (4 * P.p) ^ 6))) := by ring
        _ ≤ (P.p ^ 104 * n ^ 104) *
            ((127 * q ^ 2) ^ 53 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * P.p) ^ 9 *
              ((12 * q) ^ 70 * (4 * P.p) ^ 6))) :=
            Nat.mul_le_mul hK_st (Nat.mul_le_mul_right _ hQ)
        _ < (P.p ^ 104 * n ^ 104) *
            ((127 * q ^ 2) ^ 53 * ((6 * n ^ 2 * K ^ 4) ^ 9 *
              ((13 * r ^ 4) ^ 70 * (13 * t ^ 3) ^ 6))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hE (Nat.mul_lt_mul_of_lt_of_lt hR hT))
                (by positivity)) (by positivity)
        _ = (P.p ^ 104 * q ^ 106 * r ^ 280 * t ^ 18 * K ^ 36) *
            ((6 ^ 9 * 127 ^ 53 * 13 ^ 76) * n ^ 122) := by ring
    have hD_le_C : 6 ^ 9 * 127 ^ 53 * 13 ^ 76 ≤ 9 ^ 86 * 361 ^ 53 * 12 ^ 70 * 4 ^ 6 :=
      hconst_sym 9 86 53 70 6 (by decide)
    have hlt : (radical n) ^ 208 < n ^ 122 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hD_le_C) hraw)
    exact rad72_of_rad_pow_lt_s35 hperf.2 hlt (by decide)
  · -- `x = q`: `29/49` (`u=9, V=98, WQ=56, WR=67, WT=6`)
    rw [hx] at hesc
    have hraw : (9 ^ 80 * 361 ^ 56 * 12 ^ 67 * 4 ^ 6) * (radical n) ^ 196 <
        (6 ^ 9 * 127 ^ 56 * 13 ^ 73) * n ^ 116 := by
      have hK_st := hK_combine 9 98 (by decide)
      have hQ := Nat.pow_le_pow_left h361 56
      have hE := Nat.pow_lt_pow_left hesc (by decide : 9 ≠ 0)
      have hR := Nat.pow_lt_pow_left hW4r (by decide : 67 ≠ 0)
      have hT := Nat.pow_lt_pow_left hEt (by decide : 6 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 98 * q ^ 112 * r ^ 268 * t ^ 18 * K ^ 36) ?_
      calc (P.p ^ 98 * q ^ 112 * r ^ 268 * t ^ 18 * K ^ 36) *
            ((9 ^ 80 * 361 ^ 56 * 12 ^ 67 * 4 ^ 6) * (radical n) ^ 196)
          = ((9 * r ^ 2) ^ (98 - 2 * 9) * K ^ (4 * 9) * (radical n) ^ (2 * 98)) *
            ((361 * P.p) ^ 56 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * q) ^ 9 *
              ((12 * q) ^ 67 * (4 * P.p) ^ 6))) := by ring
        _ ≤ (P.p ^ 98 * n ^ 98) *
            ((127 * q ^ 2) ^ 56 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * q) ^ 9 *
              ((12 * q) ^ 67 * (4 * P.p) ^ 6))) :=
            Nat.mul_le_mul hK_st (Nat.mul_le_mul_right _ hQ)
        _ < (P.p ^ 98 * n ^ 98) *
            ((127 * q ^ 2) ^ 56 * ((6 * n ^ 2 * K ^ 4) ^ 9 *
              ((13 * r ^ 4) ^ 67 * (13 * t ^ 3) ^ 6))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hE (Nat.mul_lt_mul_of_lt_of_lt hR hT))
                (by positivity)) (by positivity)
        _ = (P.p ^ 98 * q ^ 112 * r ^ 268 * t ^ 18 * K ^ 36) *
            ((6 ^ 9 * 127 ^ 56 * 13 ^ 73) * n ^ 116) := by ring
    have hD_le_C : 6 ^ 9 * 127 ^ 56 * 13 ^ 73 ≤ 9 ^ 80 * 361 ^ 56 * 12 ^ 67 * 4 ^ 6 :=
      hconst_sym 9 80 56 67 6 (by decide)
    have hlt : (radical n) ^ 196 < n ^ 116 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hD_le_C) hraw)
    exact rad72_of_rad_pow_lt_s35 hperf.2 hlt (by decide)
  · -- `x = r`: `223/374` (`u=18, V=187, WQ=103, WR=134, WT=12`)
    rw [hx] at hesc
    have hraw : (9 ^ 151 * 361 ^ 103 * 12 ^ 134 * 4 ^ 12) * (radical n) ^ 374 <
        (6 ^ 18 * 127 ^ 103 * 13 ^ 146) * n ^ 223 := by
      have hK_st := hK_combine 18 187 (by decide)
      have hQ := Nat.pow_le_pow_left h361 103
      have hE := Nat.pow_lt_pow_left hesc (by decide : 18 ≠ 0)
      have hR := Nat.pow_lt_pow_left hW4r (by decide : 134 ≠ 0)
      have hT := Nat.pow_lt_pow_left hEt (by decide : 12 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 187 * q ^ 206 * r ^ 536 * t ^ 36 * K ^ 72) ?_
      calc (P.p ^ 187 * q ^ 206 * r ^ 536 * t ^ 36 * K ^ 72) *
            ((9 ^ 151 * 361 ^ 103 * 12 ^ 134 * 4 ^ 12) * (radical n) ^ 374)
          = ((9 * r ^ 2) ^ (187 - 2 * 18) * K ^ (4 * 18) * (radical n) ^ (2 * 187)) *
            ((361 * P.p) ^ 103 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * r) ^ 18 *
              ((12 * q) ^ 134 * (4 * P.p) ^ 12))) := by ring
        _ ≤ (P.p ^ 187 * n ^ 187) *
            ((127 * q ^ 2) ^ 103 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * r) ^ 18 *
              ((12 * q) ^ 134 * (4 * P.p) ^ 12))) :=
            Nat.mul_le_mul hK_st (Nat.mul_le_mul_right _ hQ)
        _ < (P.p ^ 187 * n ^ 187) *
            ((127 * q ^ 2) ^ 103 * ((6 * n ^ 2 * K ^ 4) ^ 18 *
              ((13 * r ^ 4) ^ 134 * (13 * t ^ 3) ^ 12))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hE (Nat.mul_lt_mul_of_lt_of_lt hR hT))
                (by positivity)) (by positivity)
        _ = (P.p ^ 187 * q ^ 206 * r ^ 536 * t ^ 36 * K ^ 72) *
            ((6 ^ 18 * 127 ^ 103 * 13 ^ 146) * n ^ 223) := by ring
    have hD_le_C : 6 ^ 18 * 127 ^ 103 * 13 ^ 146 ≤ 9 ^ 151 * 361 ^ 103 * 12 ^ 134 * 4 ^ 12 :=
      hconst_sym 18 151 103 134 12 (by decide)
    have hlt : (radical n) ^ 374 < n ^ 223 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hD_le_C) hraw)
    exact rad72_of_rad_pow_lt_s35 hperf.2 hlt (by decide)
  · -- `x = t`: `19/32` (`u=3, V=32, WQ=17, WR=22, WT=3`)
    rw [hx] at hesc
    have hraw : (9 ^ 26 * 361 ^ 17 * 12 ^ 22 * 4 ^ 3) * (radical n) ^ 64 <
        (6 ^ 3 * 127 ^ 17 * 13 ^ 25) * n ^ 38 := by
      have hK_st := hK_combine 3 32 (by decide)
      have hQ := Nat.pow_le_pow_left h361 17
      have hE := Nat.pow_lt_pow_left hesc (by decide : 3 ≠ 0)
      have hR := Nat.pow_lt_pow_left hW4r (by decide : 22 ≠ 0)
      have hT := Nat.pow_lt_pow_left hEt (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 32 * q ^ 34 * r ^ 88 * t ^ 9 * K ^ 12) ?_
      calc (P.p ^ 32 * q ^ 34 * r ^ 88 * t ^ 9 * K ^ 12) *
            ((9 ^ 26 * 361 ^ 17 * 12 ^ 22 * 4 ^ 3) * (radical n) ^ 64)
          = ((9 * r ^ 2) ^ (32 - 2 * 3) * K ^ (4 * 3) * (radical n) ^ (2 * 32)) *
            ((361 * P.p) ^ 17 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * t) ^ 3 *
              ((12 * q) ^ 22 * (4 * P.p) ^ 3))) := by ring
        _ ≤ (P.p ^ 32 * n ^ 32) *
            ((127 * q ^ 2) ^ 17 * ((P.p ^ 4 * q ^ 4 * r ^ 12 * t ^ 2 * t) ^ 3 *
              ((12 * q) ^ 22 * (4 * P.p) ^ 3))) :=
            Nat.mul_le_mul hK_st (Nat.mul_le_mul_right _ hQ)
        _ < (P.p ^ 32 * n ^ 32) *
            ((127 * q ^ 2) ^ 17 * ((6 * n ^ 2 * K ^ 4) ^ 3 *
              ((13 * r ^ 4) ^ 22 * (13 * t ^ 3) ^ 3))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hE (Nat.mul_lt_mul_of_lt_of_lt hR hT))
                (by positivity)) (by positivity)
        _ = (P.p ^ 32 * q ^ 34 * r ^ 88 * t ^ 9 * K ^ 12) *
            ((6 ^ 3 * 127 ^ 17 * 13 ^ 25) * n ^ 38) := by ring
    have hD_le_C : 6 ^ 3 * 127 ^ 17 * 13 ^ 25 ≤ 9 ^ 26 * 361 ^ 17 * 12 ^ 22 * 4 ^ 3 :=
      hconst_sym 3 26 17 22 3 (by decide)
    have hlt : (radical n) ^ 64 < n ^ 38 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hD_le_C) hraw)
    exact rad72_of_rad_pow_lt_s35 hperf.2 hlt (by decide)

private theorem odd_perfect_branch_H2a_full
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_r : q ∣ σ 1 (r ^ 4))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 62 < n ^ 37 ∧ (radical n) ^ 92 < n ^ 55 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have hn_no17 := n_ge_five_mul_6435_sq_s35 hodd hperf P
  by_cases hp223 : P.p ≤ 223
  · exact close_H2a_from_raw hn_no17 hperf.2 (small_p_223_raw hodd hperf P hp223) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at hp223
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have h3r_rad : 3 * r * radical n ≤ P.p * P.m := brauer_three_mul_r_rad_le_s35 hodd hperf P hr_mem hf2
  have hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
    have hsq := Nat.pow_le_pow_left h3r_rad 2
    refine Nat.le_of_mul_le_mul_left ?_ P.hp_prime.pos
    calc P.p * (9 * r ^ 2 * (radical n) ^ 2) = P.p * (3 * r * radical n) ^ 2 := by ring
      _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne11 : q ≠ 11 := by
    intro h11; subst h11
    rw [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hr_ne3 : r ≠ 3 := by
    intro h3; subst h3
    rw [sigma_one_prime_four_s35 Nat.prime_three, show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_r
    exact hq_ne11 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_r))
  have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
    euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_s35 hodd P hα1 hq_mem he1 hp_dvd_σq h
  by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ 4)
  · -- Subcase 1: `q^2 ∣ σ(r^4)` => `7/12`
    have h2q2 : 2 * q ^ 2 < 3 * r ^ 4 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq2_r))
        (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd 4)
    have h2p : 2 * P.p < 3 * q ^ 2 := by
      have hp_le : P.p ≤ σ 1 (q ^ 2) := by
        rw [sigma_one_prime_sq_s35 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_s35 hq_p hq_odd 2)
    have h4p : 4 * P.p < 9 * r ^ 4 := by
      calc 4 * P.p = 2 * (2 * P.p) := by ring
        _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
        _ = 3 * (2 * q ^ 2) := by ring
        _ < 3 * (3 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
        _ = 9 * r ^ 4 := by ring
    have h36 : 36 * (radical n) ^ 4 < P.p * n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 9 * P.p) ?_
      calc 9 * P.p * (36 * (radical n) ^ 4) = (4 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
        _ < (9 * r ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
            Nat.mul_lt_mul_of_pos_right h4p (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
        _ = 9 * (3 * r * radical n) ^ 4 := by ring
        _ ≤ 9 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3r_rad 4)
        _ = 9 * P.p * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = 9 * P.p * (P.p * n ^ 2) := by rw [← hn1]
    have h12 : 36 ^ 3 * 1402843 * (radical n) ^ 12 < 7082 * n ^ 7 := by
      have h3 := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
      calc 36 ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (36 * (radical n) ^ 4) ^ 3 := by ring
        _ < 1402843 * (P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (1402843 * P.p ^ 3) * n ^ 6 := by ring
        _ < (7082 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 6)
        _ = 7082 * n ^ 7 := by ring
    exact close_H2a_from_raw hn_no17 hperf.2 h12 (by positivity)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- Subcase 2: `q ∥ σ(r^4)` => second prime `t ≠ r, q` with `q ∣ σ(t^(2*e_t))`
    have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
      have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ 4) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
        rw [sigma_m_prod_s35 P, ← Finset.mul_prod_erase _ _ hr_mem, hf2]
      rw [hsplit] at hq2_dvd_σm
      rcases hq_r with ⟨u, hu⟩
      have hq_nu : ¬ (q ∣ u) := fun h ↦ hq2_r (by rw [hu, sq]; exact mul_dvd_mul_left q h)
      rw [hu, sq, mul_assoc] at hq2_dvd_σm
      exact (hq_p.coprime_iff_not_dvd.mpr hq_nu).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq2_dvd_σm)
    obtain ⟨t, ht_er, hq_dvd_σt⟩ := prime_dvd_finset_prod_s35 _ _ hq_p hq_dvd_rest
    have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
    have ht_neq : t ≠ q := fun h ↦ by
      rw [h] at hq_dvd_σt
      exact (hq_p.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hq_p _)) hq_dvd_σt
    have het_pos : 1 ≤ P.m.factorization t :=
      (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
    have het_le2 : P.m.factorization t ≤ 2 := hno_h2b t ht_mem ht_neq ht_ner hq_dvd_σt
    by_cases het2 : P.m.factorization t = 2
    · -- Subcase 2a: `e_t = 2` => `5 * q^2 ≤ σ(r^4) * σ(t^4)` gives `80 * 3481` => `7/12`
      have ht_ne3 : t ≠ 3 := by
        intro h3; subst h3
        rw [het2, sigma_one_prime_four_s35 Nat.prime_three, show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_dvd_σt
        exact hq_ne11 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_dvd_σt))
      have ht5 : 5 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
      have hrt_rad : r * t * radical n ≤ P.p * P.m := by
        have h1 := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ner)
        rw [hf2, het2, show 2 - 1 = 1 by decide, pow_one, pow_one] at h1
        calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h5q2 : 5 * q ^ 2 ≤ σ 1 (r ^ 4) * σ 1 (t ^ 4) :=
        five_mul_sq_le_sigma_four_prod_s35 hr_p hr_odd ht_p ht_odd (Ne.symm ht_ner) hq_r
          (by simpa only [het2] using hq_dvd_σt)
      have h4r : 4 * σ 1 (r ^ 4) < 5 * r ^ 4 := linear_sigma_prime_pow_lt_s35 hr_p hr5 (by decide) 4
      have h4t : 4 * σ 1 (t ^ 4) < 5 * t ^ 4 := linear_sigma_prime_pow_lt_s35 ht_p ht5 (by decide) 4
      have h80p : 80 * 3481 * P.p < 25 * 3541 * (r * t) ^ 4 := by
        have hmul_q : 80 * q ^ 2 < 25 * (r * t) ^ 4 := by
          calc 80 * q ^ 2 = 16 * (5 * q ^ 2) := by ring
            _ ≤ 16 * (σ 1 (r ^ 4) * σ 1 (t ^ 4)) := Nat.mul_le_mul_left 16 h5q2
            _ = (4 * σ 1 (r ^ 4)) * (4 * σ 1 (t ^ 4)) := by ring
            _ < (5 * r ^ 4) * (5 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h4r h4t
            _ = 25 * (r * t) ^ 4 := by ring
        calc 80 * 3481 * P.p = 80 * (3481 * P.p) := by ring
          _ ≤ 80 * (3541 * q ^ 2) := Nat.mul_le_mul_left 80 h3481
          _ = 3541 * (80 * q ^ 2) := by ring
          _ < 3541 * (25 * (r * t) ^ 4) := Nat.mul_lt_mul_of_pos_left hmul_q (by positivity)
          _ = 25 * 3541 * (r * t) ^ 4 := by ring
      have hrad4 : 80 * 3481 * (radical n) ^ 4 < 25 * 3541 * P.p * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
        calc P.p * (80 * 3481 * (radical n) ^ 4) = (80 * 3481 * P.p) * (radical n) ^ 4 := by ring
          _ < (25 * 3541 * (r * t) ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h80p (pow_pos hrad_pos 4)
          _ = 25 * 3541 * (r * t * radical n) ^ 4 := by ring
          _ ≤ 25 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrt_rad 4)
          _ = P.p * (25 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (25 * 3541 * P.p * n ^ 2) := by rw [← hn1]
      have h12 : (80 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (25 * 3541) ^ 3 * 7082 * n ^ 7 := by
        have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
        calc (80 * 3481) ^ 3 * 1402843 * (radical n) ^ 12
            = 1402843 * (80 * 3481 * (radical n) ^ 4) ^ 3 := by ring
          _ < 1402843 * (25 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (25 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
          _ < (25 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
          _ = (25 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
      exact close_H2a_from_raw hn_no17 hperf.2 h12 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · -- Subcase 2b: `e_t = 1` => `(a, b) ∈ {0..4} × {0, 1}` via Lemma `A2` + Lemma `Aa`!
      have het1 : P.m.factorization t = 1 := by omega
      have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := by
        rwa [het1, mul_one, sigma_one_prime_sq_s35 ht_p] at hq_dvd_σt
      have hq1 : q % 3 = 1 := by
        have hne0 : q % 3 ≠ 0 := fun h0 ↦
          hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 t hq_dvd_t2
        omega
      obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
        rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
        · exact absurd h13 hq_ne13
        · exact h
      have hr13 : 13 ≤ r := h2a_r_ge_thirteen_s35 hq_p hq1 hr_p hr_odd hq_r
      have ht5 : 5 ≤ t := by
        have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
        by_contra hlt; have ht_eq3 : t = 3 := by have := Nat.odd_iff.mp ht_odd; omega
        rw [ht_eq3] at hq_dvd_t2
        exact hq_ne13 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hq_dvd_t2)
      have hW4r : 12 * q < 13 * r ^ 4 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq_r))
          (linear_sigma_prime_pow_lt_s35 hr_p hr13 (by decide) 4)
      have hW4t : 25 * q ≤ 31 * t ^ 2 := by
        have h1 : q ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hq_dvd_t2
        have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
        omega
      obtain ⟨k, hk⟩ := hp_dvd_quad
      have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
      have hk3 : 3 ≤ k := by
        have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
        have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
        exact Nat.le_of_mul_le_mul_right this P.hp_prime.pos
      have ⟨A, hA⟩ := hq_r
      have hA_eq : σ 1 (r ^ 4) = A * q := by rw [mul_comm]; exact hA
      have ⟨B, hB⟩ := hq_dvd_t2
      have hB_eq : t ^ 2 + t + 1 = B * q := by rw [mul_comm]; exact hB
      -- `t ^ 2 ∤ h` by Lemma `A2`!
      have ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2) := fun ht2_h ↦
        lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq_p hq1 ht_p ht5 hk_eq hB_eq
          (by rw [hp1]; exact mul_dvd_mul_left 2 ht2_h)
      -- Setup `m = q * r^2 * t * M_T` and `H_{a,b}: p^2 * q^2 * r^(4-a) * t^(2-b) < 2 * n`
      have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
      have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
      have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
      have hqrt_dvd : q * r ^ 2 * t ∣ P.m := by
        have hr2_dvd : r ^ 2 ∣ P.m := by rw [← hf2]; exact Nat.ordProj_dvd P.m r
        have h1 := (hcop_qr.pow_right 2).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr2_dvd
        exact (hcop_qt.mul_left (hcop_rt.pow_left 2)).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors ht_mem)
      set M_T : ℕ := P.m / (q * r ^ 2 * t)
      have hm_fac : P.m = q * r ^ 2 * t * M_T := (Nat.mul_div_cancel' hqrt_dvd).symm
      have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
      have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos; have hTpos := ht_p.pos
      have hh_dvd_rtMT : P.s * P.v ^ 2 ∣ r ^ 4 * t ^ 2 * M_T ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        exact ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hnr_MT : ¬ (r ∣ M_T) := fun ⟨c, hc⟩ ↦ by
        have h3 : r ^ 3 ∣ P.m := ⟨q * t * c, by rw [hm_fac, hc]; ring⟩
        have := (hr_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h3; omega
      have hnt_MT : ¬ (t ∣ M_T) := fun ⟨c, hc⟩ ↦ by
        have h2 : t ^ 2 ∣ P.m := ⟨q * r ^ 2 * c, by rw [hm_fac, hc]; ring⟩
        have := (ht_p.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
      have hfac_tri : ∀ (u v w x : ℕ), u ≠ 0 → v ≠ 0 → w ≠ 0 →
          (u * v * w).factorization x = u.factorization x + v.factorization x + w.factorization x := by
        intro u v w x hu hv hw
        rw [Nat.factorization_mul (mul_ne_zero hu hv) hw, add_apply,
          Nat.factorization_mul hu hv, add_apply]
      set a : ℕ := (P.s * P.v ^ 2).factorization r
      have ha_le4 : a ≤ 4 := by
        have hfac := (Nat.factorization_le_iff_dvd hh_pos.ne'
          (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero))
            (pow_ne_zero _ hMT_pos.ne'))).mpr hh_dvd_rtMT r
        rw [hfac_tri _ _ _ r (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero) (pow_ne_zero _ hMT_pos.ne'),
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
          smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hr_p.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (fun h ↦ ht_ner ((Nat.prime_dvd_prime_iff_eq hr_p ht_p).mp h).symm),
          Nat.factorization_eq_zero_of_not_dvd hnr_MT] at hfac
        omega
      have hHab : ∀ b : ℕ, b ≤ 1 → (b = 0 → ¬ (t ∣ P.s * P.v ^ 2)) →
          P.p ^ 2 * q ^ 2 * r ^ (4 - a) * t ^ (2 - b) < 2 * n := by
        intro b hb_le1 hb0
        have hh_dvd : P.s * P.v ^ 2 ∣ r ^ a * t ^ b * M_T ^ 2 := by
          rw [← Nat.factorization_le_iff_dvd hh_pos.ne'
            (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero))
              (pow_ne_zero _ hMT_pos.ne'))]
          intro x
          rw [hfac_tri _ _ _ x (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero) (pow_ne_zero _ hMT_pos.ne'),
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
            smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          by_cases hxr : x = r
          · rw [hxr, hr_p.factorization_self]; omega
          · by_cases hxt : x = t
            · rw [hxt, ht_p.factorization_self, mul_one]
              by_cases hbe0 : b = 0
              · rw [Nat.factorization_eq_zero_of_not_dvd (hb0 hbe0)]; omega
              · have hb1 : b = 1 := by omega
                have hft_le1 : (P.s * P.v ^ 2).factorization t ≤ 1 := by
                  by_contra hgt
                  exact ht2_nh (dvd_trans (Nat.pow_dvd_pow t (by omega : 2 ≤ _)) (Nat.ordProj_dvd _ t))
                omega
            · have hfull := (Nat.factorization_le_iff_dvd hh_pos.ne'
                (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero))
                  (pow_ne_zero _ hMT_pos.ne'))).mpr hh_dvd_rtMT x
              rw [hfac_tri _ _ _ x (pow_ne_zero _ hr_p.ne_zero) (pow_ne_zero _ ht_p.ne_zero) (pow_ne_zero _ hMT_pos.ne'),
                Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
                smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hfull
              have hx_nr : r.factorization x = 0 := by
                rw [hr_p.factorization, Finsupp.single_eq_of_ne hxr]
              have hx_nt : t.factorization x = 0 := by
                rw [ht_p.factorization, Finsupp.single_eq_of_ne hxt]
              rw [hx_nr, hx_nt] at hfull ⊢; omega
        have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
        have hsplit_r : r ^ (4 - a) * r ^ a = r ^ 4 := by rw [← pow_add, Nat.sub_add_cancel ha_le4]
        have hsplit_t : t ^ (2 - b) * t ^ b = t ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega : b ≤ 2)]
        calc P.p ^ 2 * q ^ 2 * r ^ (4 - a) * t ^ (2 - b)
            = (P.p * q ^ 2 * r ^ (4 - a) * t ^ (2 - b)) * P.p := by ring
          _ < (P.p * q ^ 2 * r ^ (4 - a) * t ^ (2 - b)) * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * q ^ 2 * r ^ (4 - a) * t ^ (2 - b) * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * P.p * q ^ 2 * r ^ (4 - a) * t ^ (2 - b) * (r ^ a * t ^ b * M_T ^ 2) :=
              Nat.mul_le_mul_left _ hh_le
          _ = 2 * P.p * q ^ 2 * (r ^ (4 - a) * r ^ a) * (t ^ (2 - b) * t ^ b) * M_T ^ 2 := by ring
          _ = 2 * P.p * q ^ 2 * r ^ 4 * t ^ 2 * M_T ^ 2 := by rw [hsplit_r, hsplit_t]
          _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases ha_cases with ha0 | ha1 | ha2 | ha3 | ha4
      · -- `a = 0`
        by_cases ht_h : t ∣ P.s * P.v ^ 2
        · -- `(0, 1)`: upgraded to `≤ 223/374 < 43/72 < 49/82` via generalized unitary `V₁`-escape!
          have hr_nh : ¬ (r ∣ P.s * P.v ^ 2) := fun hdvd ↦ by
            have := (hr_p.dvd_iff_one_le_factorization hh_pos.ne').mp hdvd; omega
          have hEt : 4 * P.p < 13 * t ^ 3 :=
            modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
          have h72_01 : (radical n) ^ 62 < n ^ 37 :=
            h2a_leaf_01_rad72 hodd hperf P hα1 hq_mem he1 hr_mem hr_neq hf2 ht_mem het1
              ht_neq ht_ner hq_nh hr_nh ht_h ht2_nh h361 hW4r hEt
          have hH01 : P.p ^ 2 * q ^ 2 * r ^ 4 * t < 2 * n := by
            simpa only [ha0, show 4 - 0 = 4 by decide, show 2 - 1 = 1 by decide, pow_one] using
              hHab 1 (le_refl 1) (by omega)
          have h92 : (9 ^ 46 * 361 ^ 25 * 12 ^ 32 * 4 ^ 3) * (radical n) ^ 92 <
              (2 ^ 9 * 127 ^ 25 * 13 ^ 35) * n ^ 55 := by
            have hW46 := Nat.pow_le_pow_left hW2 46
            have h361_25 := Nat.pow_le_pow_left h361 25
            have hH9 := Nat.pow_lt_pow_left hH01 (by decide : 9 ≠ 0)
            have hW4_32 := Nat.pow_lt_pow_left hW4r (by decide : 32 ≠ 0)
            have hEt3 := Nat.pow_lt_pow_left hEt (by decide : 3 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 46 * q ^ 50 * r ^ 128 * t ^ 9) ?_
            calc (P.p ^ 46 * q ^ 50 * r ^ 128 * t ^ 9) *
                  ((9 ^ 46 * 361 ^ 25 * 12 ^ 32 * 4 ^ 3) * (radical n) ^ 92)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 46 * (361 * P.p) ^ 25) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 4 * t) ^ 9 * (12 * q) ^ 32 * (4 * P.p) ^ 3) := by ring
              _ ≤ ((P.p * n) ^ 46 * (127 * q ^ 2) ^ 25) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 4 * t) ^ 9 * (12 * q) ^ 32 * (4 * P.p) ^ 3) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hW46 h361_25)
              _ < ((P.p * n) ^ 46 * (127 * q ^ 2) ^ 25) *
                  ((2 * n) ^ 9 * (13 * r ^ 4) ^ 32 * (13 * t ^ 3) ^ 3) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH9 hW4_32) hEt3) (by positivity)
              _ = (P.p ^ 46 * q ^ 50 * r ^ 128 * t ^ 9) *
                  ((2 ^ 9 * 127 ^ 25 * 13 ^ 35) * n ^ 55) := by ring
          exact ⟨h72_01, close_H2a_92_tail_from_raw hn_no17 hperf.2 h92 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
        · -- `(0, 0)`: `19/32`
          have hH00 : P.p ^ 2 * q ^ 2 * r ^ 4 * t ^ 2 < 2 * n := by
            have := hHab 0 (by decide) (fun _ ↦ ht_h); rwa [ha0] at this
          have h32 : (9 ^ 16 * 361 ^ 10 * 12 ^ 11 * 25 ^ 3) * (radical n) ^ 32 <
              (2 ^ 3 * 127 ^ 10 * 13 ^ 11 * 31 ^ 3) * n ^ 19 := by
            have hW16 := Nat.pow_le_pow_left hW2 16
            have h361_10 := Nat.pow_le_pow_left h361 10
            have h25_3 := Nat.pow_le_pow_left hW4t 3
            have hH3 := Nat.pow_lt_pow_left hH00 (by decide : 3 ≠ 0)
            have hW4_11 := Nat.pow_lt_pow_left hW4r (by decide : 11 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 16 * q ^ 20 * r ^ 44 * t ^ 6) ?_
            calc (P.p ^ 16 * q ^ 20 * r ^ 44 * t ^ 6) *
                  ((9 ^ 16 * 361 ^ 10 * 12 ^ 11 * 25 ^ 3) * (radical n) ^ 32)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 16 * (361 * P.p) ^ 10 * (25 * q) ^ 3) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 4 * t ^ 2) ^ 3 * (12 * q) ^ 11) := by ring
              _ ≤ ((P.p * n) ^ 16 * (127 * q ^ 2) ^ 10 * (31 * t ^ 2) ^ 3) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 4 * t ^ 2) ^ 3 * (12 * q) ^ 11) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW16 h361_10) h25_3)
              _ < ((P.p * n) ^ 16 * (127 * q ^ 2) ^ 10 * (31 * t ^ 2) ^ 3) *
                  ((2 * n) ^ 3 * (13 * r ^ 4) ^ 11) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH3 hW4_11) (by positivity)
              _ = (P.p ^ 16 * q ^ 20 * r ^ 44 * t ^ 6) *
                  ((2 ^ 3 * 127 ^ 10 * 13 ^ 11 * 31 ^ 3) * n ^ 19) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h32 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `a = 1`: `E_{r,1}: 2 * p < 5 * r^7`
        have hr_h : r ∣ P.s * P.v ^ 2 :=
          (hr_p.dvd_iff_one_le_factorization hh_pos.ne').mpr (by omega)
        have hEr1 : 2 * P.p < 5 * r ^ 7 :=
          modular_bridge_f2_mod3 hr_p hr13 hq19 hk3 hk_eq hA_eq (by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2)
        by_cases ht_h : t ∣ P.s * P.v ^ 2
        · -- `(1, 1)`: `94/158` (`47/79`)
          have hH11 : P.p ^ 2 * q ^ 2 * r ^ 3 * t < 2 * n := by
            simpa only [ha1, show 4 - 1 = 3 by decide, show 2 - 1 = 1 by decide, pow_one] using
              hHab 1 (le_refl 1) (by omega)
          have hEt : 4 * P.p < 13 * t ^ 3 :=
            modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
          have h158 : (9 ^ 79 * 361 ^ 15 * 4 ^ 5 * 2 ^ 29) * (radical n) ^ 158 <
              (2 ^ 15 * 127 ^ 15 * 13 ^ 5 * 5 ^ 29) * n ^ 94 := by
            have hW79 := Nat.pow_le_pow_left hW2 79
            have h361_15 := Nat.pow_le_pow_left h361 15
            have hH15 := Nat.pow_lt_pow_left hH11 (by decide : 15 ≠ 0)
            have hEt5 := Nat.pow_lt_pow_left hEt (by decide : 5 ≠ 0)
            have hEr29 := Nat.pow_lt_pow_left hEr1 (by decide : 29 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 79 * q ^ 30 * r ^ 203 * t ^ 15) ?_
            calc (P.p ^ 79 * q ^ 30 * r ^ 203 * t ^ 15) *
                  ((9 ^ 79 * 361 ^ 15 * 4 ^ 5 * 2 ^ 29) * (radical n) ^ 158)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 79 * (361 * P.p) ^ 15) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 3 * t) ^ 15 * (4 * P.p) ^ 5 * (2 * P.p) ^ 29) := by ring
              _ ≤ ((P.p * n) ^ 79 * (127 * q ^ 2) ^ 15) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 3 * t) ^ 15 * (4 * P.p) ^ 5 * (2 * P.p) ^ 29) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hW79 h361_15)
              _ < ((P.p * n) ^ 79 * (127 * q ^ 2) ^ 15) *
                  ((2 * n) ^ 15 * (13 * t ^ 3) ^ 5 * (5 * r ^ 7) ^ 29) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH15 hEt5) hEr29) (by positivity)
              _ = (P.p ^ 79 * q ^ 30 * r ^ 203 * t ^ 15) *
                  ((2 ^ 15 * 127 ^ 15 * 13 ^ 5 * 5 ^ 29) * n ^ 94) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h158 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- `(1, 0)`: `13/22`
          have hH10 : P.p ^ 2 * q ^ 2 * r ^ 3 * t ^ 2 < 2 * n := by
            have := hHab 0 (by decide) (fun _ ↦ ht_h); rwa [ha1] at this
          have h22 : (9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 2 ^ 4) * (radical n) ^ 22 <
              (2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 5 ^ 4) * n ^ 13 := by
            have hW11 := Nat.pow_le_pow_left hW2 11
            have h361_3 := Nat.pow_le_pow_left h361 3
            have h25_2 := Nat.pow_le_pow_left hW4t 2
            have hH2 := Nat.pow_lt_pow_left hH10 (by decide : 2 ≠ 0)
            have hEr4' := Nat.pow_lt_pow_left hEr1 (by decide : 4 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 11 * q ^ 6 * r ^ 28 * t ^ 4) ?_
            calc (P.p ^ 11 * q ^ 6 * r ^ 28 * t ^ 4) *
                  ((9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 2 ^ 4) * (radical n) ^ 22)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 11 * (361 * P.p) ^ 3 * (25 * q) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 3 * t ^ 2) ^ 2 * (2 * P.p) ^ 4) := by ring
              _ ≤ ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 3 * t ^ 2) ^ 2 * (2 * P.p) ^ 4) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW11 h361_3) h25_2)
              _ < ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                  ((2 * n) ^ 2 * (5 * r ^ 7) ^ 4) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH2 hEr4') (by positivity)
              _ = (P.p ^ 11 * q ^ 6 * r ^ 28 * t ^ 4) *
                  ((2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 5 ^ 4) * n ^ 13) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h22 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `a = 2`: `E_{r,2}: 4 * p < 15 * r^6`
        have hr2_h : r ^ 2 ∣ P.s * P.v ^ 2 :=
          dvd_trans (Nat.pow_dvd_pow r (by omega : 2 ≤ a)) (Nat.ordProj_dvd _ r)
        have hEr2 : 4 * P.p < 15 * r ^ 6 :=
          modular_bridge_a2_f2_bound hr_p hr13 hq19 hk3 h361 hk_eq hA_eq
            (by rw [hp1]; exact dvd_mul_of_dvd_right hr2_h 2)
        by_cases ht_h : t ∣ P.s * P.v ^ 2
        · -- `(2, 1)`: `39/66` (`13/22`)
          have hH21 : P.p ^ 2 * q ^ 2 * r ^ 2 * t < 2 * n := by
            simpa only [ha2, show 4 - 2 = 2 by decide, show 2 - 1 = 1 by decide, pow_one] using
              hHab 1 (le_refl 1) (by omega)
          have hEt : 4 * P.p < 13 * t ^ 3 :=
            modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
          have h66 : (9 ^ 33 * 361 ^ 6 * 4 ^ 15) * (radical n) ^ 66 <
              (2 ^ 6 * 127 ^ 6 * 13 ^ 2 * 15 ^ 13) * n ^ 39 := by
            have hW33 := Nat.pow_le_pow_left hW2 33
            have h361_6 := Nat.pow_le_pow_left h361 6
            have hH6 := Nat.pow_lt_pow_left hH21 (by decide : 6 ≠ 0)
            have hEt2 := Nat.pow_lt_pow_left hEt (by decide : 2 ≠ 0)
            have hEr13 := Nat.pow_lt_pow_left hEr2 (by decide : 13 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 33 * q ^ 12 * r ^ 78 * t ^ 6) ?_
            calc (P.p ^ 33 * q ^ 12 * r ^ 78 * t ^ 6) *
                  ((9 ^ 33 * 361 ^ 6 * 4 ^ 15) * (radical n) ^ 66)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 33 * (361 * P.p) ^ 6) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 2 * t) ^ 6 * (4 * P.p) ^ 2 * (4 * P.p) ^ 13) := by ring
              _ ≤ ((P.p * n) ^ 33 * (127 * q ^ 2) ^ 6) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 2 * t) ^ 6 * (4 * P.p) ^ 2 * (4 * P.p) ^ 13) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hW33 h361_6)
              _ < ((P.p * n) ^ 33 * (127 * q ^ 2) ^ 6) *
                  ((2 * n) ^ 6 * (13 * t ^ 3) ^ 2 * (15 * r ^ 6) ^ 13) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH6 hEt2) hEr13) (by positivity)
              _ = (P.p ^ 33 * q ^ 12 * r ^ 78 * t ^ 6) *
                  ((2 ^ 6 * 127 ^ 6 * 13 ^ 2 * 15 ^ 13) * n ^ 39) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h66 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- `(2, 0)`: `27/46`
          have hH20 : P.p ^ 2 * q ^ 2 * r ^ 2 * t ^ 2 < 2 * n := by
            have := hHab 0 (by decide) (fun _ ↦ ht_h); rwa [ha2] at this
          have h46 : (9 ^ 23 * 361 ^ 6 * 25 ^ 4 * 4 ^ 9) * (radical n) ^ 46 <
              (2 ^ 4 * 127 ^ 6 * 31 ^ 4 * 15 ^ 9) * n ^ 27 := by
            have hW23 := Nat.pow_le_pow_left hW2 23
            have h361_6 := Nat.pow_le_pow_left h361 6
            have h25_4 := Nat.pow_le_pow_left hW4t 4
            have hH4 := Nat.pow_lt_pow_left hH20 (by decide : 4 ≠ 0)
            have hEr9 := Nat.pow_lt_pow_left hEr2 (by decide : 9 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 23 * q ^ 12 * r ^ 54 * t ^ 8) ?_
            calc (P.p ^ 23 * q ^ 12 * r ^ 54 * t ^ 8) *
                  ((9 ^ 23 * 361 ^ 6 * 25 ^ 4 * 4 ^ 9) * (radical n) ^ 46)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 23 * (361 * P.p) ^ 6 * (25 * q) ^ 4) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 2 * t ^ 2) ^ 4 * (4 * P.p) ^ 9) := by ring
              _ ≤ ((P.p * n) ^ 23 * (127 * q ^ 2) ^ 6 * (31 * t ^ 2) ^ 4) *
                  ((P.p ^ 2 * q ^ 2 * r ^ 2 * t ^ 2) ^ 4 * (4 * P.p) ^ 9) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW23 h361_6) h25_4)
              _ < ((P.p * n) ^ 23 * (127 * q ^ 2) ^ 6 * (31 * t ^ 2) ^ 4) *
                  ((2 * n) ^ 4 * (15 * r ^ 6) ^ 9) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH4 hEr9) (by positivity)
              _ = (P.p ^ 23 * q ^ 12 * r ^ 54 * t ^ 8) *
                  ((2 ^ 4 * 127 ^ 6 * 31 ^ 4 * 15 ^ 9) * n ^ 27) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h46 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `a = 3`: `E_{r,2}: 4 * p < 15 * r^6`
        have hr2_h : r ^ 2 ∣ P.s * P.v ^ 2 :=
          dvd_trans (Nat.pow_dvd_pow r (by omega : 2 ≤ a)) (Nat.ordProj_dvd _ r)
        have hEr2 : 4 * P.p < 15 * r ^ 6 :=
          modular_bridge_a2_f2_bound hr_p hr13 hq19 hk3 h361 hk_eq hA_eq
            (by rw [hp1]; exact dvd_mul_of_dvd_right hr2_h 2)
        by_cases ht_h : t ∣ P.s * P.v ^ 2
        · -- `(3, 1)`: `75/126` (`25/42`)
          have hH31 : P.p ^ 2 * q ^ 2 * r * t < 2 * n := by
            simpa only [ha3, show 4 - 3 = 1 by decide, show 2 - 1 = 1 by decide, pow_one] using
              hHab 1 (le_refl 1) (by omega)
          have hEt : 4 * P.p < 13 * t ^ 3 :=
            modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
          have h126 : (9 ^ 63 * 361 ^ 12 * 4 ^ 27) * (radical n) ^ 126 <
              (2 ^ 12 * 127 ^ 12 * 13 ^ 4 * 15 ^ 23) * n ^ 75 := by
            have hW63 := Nat.pow_le_pow_left hW2 63
            have h361_12 := Nat.pow_le_pow_left h361 12
            have hH12 := Nat.pow_lt_pow_left hH31 (by decide : 12 ≠ 0)
            have hEt4 := Nat.pow_lt_pow_left hEt (by decide : 4 ≠ 0)
            have hEr23 := Nat.pow_lt_pow_left hEr2 (by decide : 23 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 63 * q ^ 24 * r ^ 138 * t ^ 12) ?_
            calc (P.p ^ 63 * q ^ 24 * r ^ 138 * t ^ 12) *
                  ((9 ^ 63 * 361 ^ 12 * 4 ^ 27) * (radical n) ^ 126)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 63 * (361 * P.p) ^ 12) *
                  ((P.p ^ 2 * q ^ 2 * r * t) ^ 12 * (4 * P.p) ^ 4 * (4 * P.p) ^ 23) := by ring
              _ ≤ ((P.p * n) ^ 63 * (127 * q ^ 2) ^ 12) *
                  ((P.p ^ 2 * q ^ 2 * r * t) ^ 12 * (4 * P.p) ^ 4 * (4 * P.p) ^ 23) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hW63 h361_12)
              _ < ((P.p * n) ^ 63 * (127 * q ^ 2) ^ 12) *
                  ((2 * n) ^ 12 * (13 * t ^ 3) ^ 4 * (15 * r ^ 6) ^ 23) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH12 hEt4) hEr23) (by positivity)
              _ = (P.p ^ 63 * q ^ 24 * r ^ 138 * t ^ 12) *
                  ((2 ^ 12 * 127 ^ 12 * 13 ^ 4 * 15 ^ 23) * n ^ 75) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h126 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- `(3, 0)`: `13/22`
          have hH30 : P.p ^ 2 * q ^ 2 * r * t ^ 2 < 2 * n := by
            have := hHab 0 (by decide) (fun _ ↦ ht_h); rwa [ha3, pow_one] at this
          have h22 : (9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 4 ^ 4) * (radical n) ^ 22 <
              (2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 15 ^ 4) * n ^ 13 := by
            have hW11 := Nat.pow_le_pow_left hW2 11
            have h361_3 := Nat.pow_le_pow_left h361 3
            have h25_2 := Nat.pow_le_pow_left hW4t 2
            have hH2 := Nat.pow_lt_pow_left hH30 (by decide : 2 ≠ 0)
            have hEr4' := Nat.pow_lt_pow_left hEr2 (by decide : 4 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 11 * q ^ 6 * r ^ 24 * t ^ 4) ?_
            calc (P.p ^ 11 * q ^ 6 * r ^ 24 * t ^ 4) *
                  ((9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 4 ^ 4) * (radical n) ^ 22)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 11 * (361 * P.p) ^ 3 * (25 * q) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2 * (4 * P.p) ^ 4) := by ring
              _ ≤ ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2 * (4 * P.p) ^ 4) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW11 h361_3) h25_2)
              _ < ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                  ((2 * n) ^ 2 * (15 * r ^ 6) ^ 4) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH2 hEr4') (by positivity)
              _ = (P.p ^ 11 * q ^ 6 * r ^ 24 * t ^ 4) *
                  ((2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 15 ^ 4) * n ^ 13) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h22 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `a = 4`: `E_{r,4}: 361 * p < 508 * r^6` (so `2 * p < 3 * r^6`)
        have hr4_h : r ^ 4 ∣ P.s * P.v ^ 2 :=
          dvd_trans (Nat.pow_dvd_pow r (by omega : 4 ≤ a)) (Nat.ordProj_dvd _ r)
        have hEr4_361 : 361 * P.p < 508 * r ^ 6 :=
          modular_bridge_a4_f2_bound hr_p (by omega) hq19 hk3 hk_eq hA_eq
            (by rw [hp1]; exact dvd_mul_of_dvd_right hr4_h 2)
        have hEr4 : 2 * P.p < 3 * r ^ 6 := by omega
        by_cases ht_h : t ∣ P.s * P.v ^ 2
        · -- `(4, 1)`: dispatch to `h2a_leaf_41_s35`
          have hH41 : P.p ^ 2 * q ^ 2 * t < 2 * n := by
            have := hHab 1 (le_refl 1) (by omega)
            rw [ha4, show 4 - 4 = 0 by decide, pow_zero, mul_one, show 2 - 1 = 1 by decide, pow_one] at this
            exact this
          have hEt : 4 * P.p < 13 * t ^ 3 :=
            modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
          exact h2a_leaf_41_s35 hodd hperf P hα1 hp223 hq_mem he1 hp_dvd_σq hr_mem hr_neq hf2 hq_r
            ht_mem ht_neq ht_ner hq_dvd_t2 hq19 hr13 ht5 hq_nh hr4_h ht_h ht2_nh
            hW2 h361 hEt hEr4_361 hH41
        · -- `(4, 0)`: `25/42`
          have hH40 : P.p ^ 2 * q ^ 2 * t ^ 2 < 2 * n := by
            have := hHab 0 (by decide) (fun _ ↦ ht_h)
            rw [ha4, show 4 - 4 = 0 by decide, pow_zero, mul_one] at this
            exact this
          have h42 : (9 ^ 21 * 361 ^ 6 * 25 ^ 4 * 2 ^ 7) * (radical n) ^ 42 <
              (2 ^ 4 * 127 ^ 6 * 31 ^ 4 * 3 ^ 7) * n ^ 25 := by
            have hW21 := Nat.pow_le_pow_left hW2 21
            have h361_6 := Nat.pow_le_pow_left h361 6
            have h25_4 := Nat.pow_le_pow_left hW4t 4
            have hH4 := Nat.pow_lt_pow_left hH40 (by decide : 4 ≠ 0)
            have hEr7 := Nat.pow_lt_pow_left hEr4 (by decide : 7 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 12 * r ^ 42 * t ^ 8) ?_
            calc (P.p ^ 21 * q ^ 12 * r ^ 42 * t ^ 8) *
                  ((9 ^ 21 * 361 ^ 6 * 25 ^ 4 * 2 ^ 7) * (radical n) ^ 42)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 6 * (25 * q) ^ 4) *
                  ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 4 * (2 * P.p) ^ 7) := by ring
              _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 6 * (31 * t ^ 2) ^ 4) *
                  ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 4 * (2 * P.p) ^ 7) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW21 h361_6) h25_4)
              _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 6 * (31 * t ^ 2) ^ 4) *
                  ((2 * n) ^ 4 * (3 * r ^ 6) ^ 7) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH4 hEr7) (by positivity)
              _ = (P.p ^ 21 * q ^ 12 * r ^ 42 * t ^ 8) *
                  ((2 ^ 4 * 127 ^ 6 * 31 ^ 4 * 3 ^ 7) * n ^ 25) := by ring
          exact close_H2a_from_raw hn_no17 hperf.2 h42 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **[Theorem 1C — Branch `H2a` (`e_q = 1, f_r = 2`), Sub-`37/62` (`rad^62 < n^37`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2a` unconditionally satisfies
`(radical n) ^ 62 < n ^ 37` (no `10 ^ 17 ≤ n` hypothesis needed). -/
theorem odd_perfect_branch_H2a_sub_37_62
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_r : q ∣ σ 1 (r ^ 4))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 62 < n ^ 37 :=
  (odd_perfect_branch_H2a_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf2 hq_r hq2_dvd_σm hno_h2b).1

/-- **[Theorem 1B — Branch `H2a` (`e_q = 1, f_r = 2`), Sub-`43/72` (`rad^72 < n^43`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2a` unconditionally satisfies
`(radical n) ^ 72 < n ^ 43` (no `10 ^ 17 ≤ n` hypothesis needed). -/
theorem odd_perfect_branch_H2a_sub_43_72
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_r : q ∣ σ 1 (r ^ 4))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_s35 hperf.2 (odd_perfect_branch_H2a_sub_37_62 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf2 hq_r hq2_dvd_σm hno_h2b)

/-- **[Theorem 1A — Branch `H2a` (`e_q = 1, f_r = 2`), Sub-`49/82` (`rad^82 < n^49`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2a` unconditionally satisfies
`(radical n) ^ 82 < n ^ 49` (no `10 ^ 17 ≤ n` hypothesis needed). -/
theorem odd_perfect_branch_H2a_sub_49_82
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_r : q ∣ σ 1 (r ^ 4))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_s35 hperf.2 (odd_perfect_branch_H2a_sub_43_72 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf2 hq_r hq2_dvd_σm hno_h2b)

/-- **[Theorem 1 — Branch `H2a` (`e_q = 1, f_r = 2`), Sub-`73/122` (`55/92`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2a` satisfies
`(radical n) ^ 92 < n ^ 55`, `(radical n) ^ 18 < n ^ 11`, and (under `10 ^ 17 ≤ n`)
all six amplified bounds `10^11 / 2^37` (`11/18`), `2^30 / 10^9` (`8/13`), and
`2^23 / 8000000` (`5/8`). -/
theorem odd_perfect_branch_H2a_sub_73_122
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_r : q ∣ σ 1 (r ^ 4))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 92 < n ^ 55 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) :=
  (odd_perfect_branch_H2a_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf2 hq_r hq2_dvd_σm hno_h2b).2

/-! ### Block 2 — Branch `H2b` (`e_q = 1, f_r ≥ 3`): Sub-`73/122` (`43/72`) -/

private theorem mem_m_primeFactors_of_dvd_sigma_s35 {n u : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hu_p : u.Prime) (hu_ne_p : u ≠ P.p) (hdvd : u ∣ σ 1 (P.m ^ 2)) :
    u ∈ P.m.primeFactors := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨_, _, hm2, hσm⟩ := alpha_one_basic_eqs_oc P hα1
  rw [hσm] at hdvd
  rcases hu_p.dvd_mul.mp hdvd with h1 | h2
  · exact absurd ((P.hp_prime.eq_one_or_self_of_dvd u h1).resolve_left hu_p.ne_one) hu_ne_p
  · have hu_m2 : u ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h2 _
    exact Nat.mem_primeFactors.mpr ⟨hu_p, hu_p.dvd_of_dvd_pow hu_m2, hm_pos.ne'⟩

private theorem three_dvd_sigma_sq_of_mod_three_eq_one_s35 {u : ℕ} (hu : u.Prime) (hu1 : u % 3 = 1) :
    3 ∣ σ 1 (u ^ 2) := by
  rw [sigma_one_prime_sq_s35 hu]
  have hu_eq : u = 3 * (u / 3) + 1 := by omega
  exact ⟨3 * (u / 3) ^ 2 + 3 * (u / 3) + 1, by nlinarith⟩

private theorem not_27_dvd_sigma_of_v3_eq_one_s35 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv3 : P.m.factorization 3 = 1) : ¬ (27 ∣ σ 1 (P.m ^ 2)) := by
  intro h27
  obtain ⟨_, _, hm2, hσm⟩ := alpha_one_basic_eqs_oc P hα1
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hcop : Nat.Coprime 27 P.p :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm).pow_left 3
  rw [hσm] at h27
  have h27_ind : 27 ∣ P.index := hcop.dvd_of_dvd_mul_left h27
  have h27_m2 : 3 ^ 3 ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h27_ind _
  have hm_pos : 0 < P.m := m_pos_oc P
  have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 3 ≠ 0) (pow_ne_zero 2 hm_pos.ne')).mpr h27_m2 3
  rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_three.factorization_self, hv3] at hle
  omega

private theorem contra_of_three_mod_three_eq_one_s35 {n u v w : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hv3 : P.m.factorization 3 = 1)
    (hu : u ∈ P.m.primeFactors) (hv : v ∈ P.m.primeFactors) (hw : w ∈ P.m.primeFactors)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfu : P.m.factorization u = 1) (hfv : P.m.factorization v = 1) (hfw : P.m.factorization w = 1)
    (hu1 : u % 3 = 1) (hv1 : v % 3 = 1) (hw1 : w % 3 = 1) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s35 P hα1 hv3
  have hsub : ({u, v, w} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod_dvd : ∏ t ∈ ({u, v, w} : Finset ℕ), σ 1 (t ^ (2 * P.m.factorization t)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_prod_s35 P]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hu_not : u ∉ ({v, w} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, huw⟩
  have hv_not : v ∉ ({w} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hvw
  rw [Finset.prod_insert hu_not, Finset.prod_insert hv_not, Finset.prod_singleton,
    hfu, hfv, hfw, mul_one] at hprod_dvd
  have h3u := three_dvd_sigma_sq_of_mod_three_eq_one_s35 (Nat.prime_of_mem_primeFactors hu) hu1
  have h3v := three_dvd_sigma_sq_of_mod_three_eq_one_s35 (Nat.prime_of_mem_primeFactors hv) hv1
  have h3w := three_dvd_sigma_sq_of_mod_three_eq_one_s35 (Nat.prime_of_mem_primeFactors hw) hw1
  have h27 : 27 ∣ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * σ 1 (w ^ 2)) := by
    simpa only [show (27 : ℕ) = 3 * (3 * 3) by decide] using mul_dvd_mul h3u (mul_dvd_mul h3v h3w)
  exact hnot27 (dvd_trans h27 hprod_dvd)

private theorem factorization_prod_apply_s35 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.factorization_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      FunLike.coe_add, Pi.add_apply, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Strengthened `r = 3, f ≥ 6` lower bound: since `S` has at least `12` distinct primes `≡ 1 [3]`
and at most `4` of them lie below `37` (`{7, 13, 19, 31}`), we get `5 * 3 ^ 12 * (7 ^ 4 * 37 ^ 8) ^ 2 ≤ n`. -/
private theorem r_eq_three_f_ge_six_n_lower_s35 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hf6 : 6 ≤ P.m.factorization 3)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ 3 → P.m.factorization t = 1) :
    5 * 3 ^ 12 * (7 ^ 4 * 37 ^ 8) ^ 2 ≤ n := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2, hσm⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_mod3_ne0 : P.p % 3 ≠ 0 := fun h0 ↦
    hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
  have hp_mod3 : P.p % 3 = 1 := by
    by_contra hne1
    have hp2 : P.p % 3 = 2 := by omega
    rw [sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
    exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 P.hp_prime hp2 q hp_dvd_σq
  have h3_ndvd_h : ¬ (3 ∣ P.s * P.v ^ 2) := by intro h3h; omega
  have h3_cop_h : Nat.Coprime (3 ^ (2 * P.m.factorization 3)) (P.s * P.v ^ 2) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_h).pow_left _
  have h3_m2 : 3 ^ (2 * P.m.factorization 3) ∣ P.m ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m 3) 2
  rw [hm2] at h3_m2
  have h3_ind : 3 ^ (2 * P.m.factorization 3) ∣ P.index := h3_cop_h.dvd_of_dvd_mul_left h3_m2
  have h3_σm : 3 ^ (2 * P.m.factorization 3) ∣ σ 1 (P.m ^ 2) := by rw [hσm]; exact dvd_mul_of_dvd_right h3_ind _
  have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
    rw [hσm]; dsimp only [OddPerfectParams.index]
    exact Nat.mul_ne_zero P.hp_prime.ne_zero (Nat.mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'))
  have hfac_ge : 2 * P.m.factorization 3 ≤ (σ 1 (P.m ^ 2)).factorization 3 := by
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : 3 ≠ 0)) hσm_ne0).mpr h3_σm 3
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.prime_three.factorization_self, mul_one] at h
  have hsum : (σ 1 (P.m ^ 2)).factorization 3 =
      ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 := by
    rw [sigma_m_prod_s35 P]
    exact factorization_prod_apply_s35 _ _ 3 (fun t ht ↦ (sigma_prime_pow_pos_s35 (Nat.prime_of_mem_primeFactors ht)).ne')
  set S : Finset ℕ := (P.m.primeFactors.erase 3).filter (fun t ↦ t % 3 = 1)
  have hsum_le : ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ S.card := by
    have hterm : ∀ t ∈ P.m.primeFactors,
        (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ if t ∈ S then 1 else 0 := by
      intro t ht_mem
      have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
      by_cases ht3 : t = 3
      · subst ht3
        have hnotS : (3 : ℕ) ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_erase]; omega
        simp only [hnotS, ↓reduceIte]
        have hndvd : ¬ (3 ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) := by
          rw [sigma_one_prime_pow Nat.prime_three]
          intro hd
          have hsum_mod : (∑ i ∈ Finset.range (2 * P.m.factorization 3 + 1), 3 ^ i) % 3 = 1 := by
            rw [Finset.sum_range_succ', pow_zero]
            have h3_dvd_rest : 3 ∣ ∑ k ∈ Finset.range (2 * P.m.factorization 3), 3 ^ (k + 1) :=
              Finset.dvd_sum fun k _ ↦ by rw [pow_succ]; exact dvd_mul_left 3 _
            rcases h3_dvd_rest with ⟨c, hc⟩; rw [hc]; omega
          omega
        exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
      · have hvt : P.m.factorization t = 1 := hall1 t ht_mem ht3
        rw [hvt, mul_one, sigma_one_prime_sq_s35 ht_p]
        by_cases ht1 : t % 3 = 1
        · have hmemS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht3, ht_mem⟩, ht1⟩
          simp only [hmemS, ↓reduceIte]
          have hnot9 : ¬ (3 ^ 2 ∣ t ^ 2 + t + 1) := by
            intro h9
            have ht_eq : t = 3 * (t / 3) + 1 := by omega
            have hfac : t ^ 2 + t + 1 = 3 * (3 * (t / 3) ^ 2 + 3 * (t / 3) + 1) := by nlinarith
            rcases h9 with ⟨c, hc⟩
            have : 3 * (t / 3) ^ 2 + 3 * (t / 3) + 1 = 3 * c := by nlinarith
            omega
          by_contra hgt
          have h2 : 2 ≤ (t ^ 2 + t + 1).factorization 3 := by omega
          exact hnot9 (dvd_trans (Nat.pow_dvd_pow 3 h2) (Nat.ordProj_dvd _ 3))
        · have hnotS : t ∉ S := by simp only [S, Finset.mem_filter]; intro h; exact ht1 h.2
          simp only [hnotS, ↓reduceIte]
          have hndvd : ¬ (3 ∣ t ^ 2 + t + 1) := by
            intro h3t
            have ht0 : t % 3 ≠ 0 := fun h0 ↦ ht3 ((ht_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
            have ht_eq : t = 3 * (t / 3) + 2 := by omega
            rcases h3t with ⟨c, hc⟩
            have : 3 * (3 * (t / 3) ^ 2 + 5 * (t / 3) + 2) + 1 = 3 * c := by nlinarith
            omega
          exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
    calc ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3
        ≤ ∑ t ∈ P.m.primeFactors, (if t ∈ S then 1 else 0) := Finset.sum_le_sum hterm
      _ = (P.m.primeFactors.filter (fun t ↦ t ∈ S)).card := by rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ S.card := Finset.card_le_card (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h12_card : 12 ≤ S.card := by omega
  -- Split `S` into `S1 = S.filter (· < 37)` (`⊆ {7, 13, 19, 31}`, card ≤ 4) and `S2 = S.filter (37 ≤ ·)`
  set S1 : Finset ℕ := S.filter (fun t ↦ t < 37)
  set S2 : Finset ℕ := S.filter (fun t ↦ ¬ (t < 37))
  have hS1_sub : S1 ⊆ ({7, 13, 19, 31} : Finset ℕ) := by
    intro t ht
    have htS := (Finset.mem_filter.mp ht).1
    have ht37 : t < 37 := (Finset.mem_filter.mp ht).2
    have hmem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp htS).1).2
    have ht1 : t % 3 = 1 := (Finset.mem_filter.mp htS).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors hmem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P hmem
    have ht_ge2 := ht_p.two_le
    have hmod2 := Nat.odd_iff.mp ht_odd
    have hne25 : t ≠ 25 := fun h ↦ by rw [h] at ht_p; norm_num at ht_p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hS1_le4 : S1.card ≤ 4 :=
    le_trans (Finset.card_le_card hS1_sub) (by decide)
  have hcard_split : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun t ↦ t < 37)
  have hprod_split : (∏ t ∈ S1, t) * (∏ t ∈ S2, t) = ∏ t ∈ S, t :=
    Finset.prod_filter_mul_prod_filter_not S (fun t ↦ t < 37) (fun t ↦ t)
  have hS1_ge : 7 ^ S1.card ≤ ∏ t ∈ S1, t := by
    rw [← Finset.prod_const 7]
    refine Finset.prod_le_prod fun t ht ↦ ?_
    have htS := (Finset.mem_filter.mp ht).1
    have hmem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp htS).1).2
    have ht1 : t % 3 = 1 := (Finset.mem_filter.mp htS).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors hmem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P hmem
    have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  have hS2_ge : 37 ^ S2.card ≤ ∏ t ∈ S2, t := by
    rw [← Finset.prod_const 37]
    refine Finset.prod_le_prod fun t ht ↦ ?_
    have := (Finset.mem_filter.mp ht).2; omega
  have hprod_ge : 7 ^ 4 * 37 ^ 8 ≤ ∏ t ∈ S, t := by
    set d : ℕ := 4 - S1.card
    have hd_add : S1.card + d = 4 := Nat.add_sub_of_le hS1_le4
    have hS2_ge8d : d + 8 ≤ S2.card := by omega
    calc 7 ^ 4 * 37 ^ 8 = 7 ^ (S1.card + d) * 37 ^ 8 := by rw [hd_add]
      _ = 7 ^ S1.card * (7 ^ d * 37 ^ 8) := by rw [pow_add]; ring
      _ ≤ 7 ^ S1.card * (37 ^ d * 37 ^ 8) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d))
      _ = 7 ^ S1.card * 37 ^ (d + 8) := by rw [← pow_add]
      _ ≤ 7 ^ S1.card * 37 ^ S2.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS2_ge8d)
      _ ≤ (∏ t ∈ S1, t) * (∏ t ∈ S2, t) := Nat.mul_le_mul hS1_ge hS2_ge
      _ = ∏ t ∈ S, t := hprod_split
  have hprodS_dvd : ∏ t ∈ S, t ∣ P.m := by
    have hsub : S ⊆ P.m.primeFactors := fun t ht ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (radical_dvd_self hm_pos.ne').1
  have h3_cop_S : Nat.Coprime (3 ^ 6) (∏ t ∈ S, t) := by
    refine Nat.Coprime.pow_left 6 (Nat.Coprime.prod_right fun t ht ↦ ?_)
    have ht_ne3 : t ≠ 3 := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      ht_ne3 ((ht_p.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  have h3_6_dvd : 3 ^ 6 ∣ P.m := dvd_trans (Nat.pow_dvd_pow 3 hf6) (Nat.ordProj_dvd P.m 3)
  have hm_ge : 3 ^ 6 * (7 ^ 4 * 37 ^ 8) ≤ P.m := by
    have hdvd : 3 ^ 6 * ∏ t ∈ S, t ∣ P.m := h3_cop_S.mul_dvd_of_dvd_of_dvd h3_6_dvd hprodS_dvd
    exact le_trans (Nat.mul_le_mul_left _ hprod_ge) (Nat.le_of_dvd hm_pos hdvd)
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  calc 5 * 3 ^ 12 * (7 ^ 4 * 37 ^ 8) ^ 2 = 5 * (3 ^ 6 * (7 ^ 4 * 37 ^ 8)) ^ 2 := by ring
    _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
    _ = n := hn1.symm

/-- **[Theorem 2 — Branch `H2b` (`e_q = 1, f_r ≥ 3`), Sub-`73/122` (`43/72`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2b` satisfies
`(radical n) ^ 72 < n ^ 43`, `(radical n) ^ 18 < n ^ 11`, and (under `10 ^ 17 ≤ n`)
all six amplified bounds `10^11 / 2^37` (`11/18`), `2^30 / 10^9` (`8/13`), and
`2^23 / 8000000` (`5/8`). -/
private theorem odd_perfect_branch_H2b_full
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf3 : 3 ≤ P.m.factorization r)
    (hq_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    (radical n) ^ 62 < n ^ 37 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have hn_no17 := n_ge_five_mul_6435_sq_s35 hodd hperf P
  by_cases hp223 : P.p ≤ 223
  · exact close_H2b_from_raw hn_no17 hperf.2 (small_p_223_raw hodd hperf P hp223) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at hp223
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
  have hp_mod3 : P.p % 3 = 1 := by
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have h0 : P.p % 3 ≠ 0 := fun h ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
    have h2 : P.p % 3 ≠ 2 := fun h ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 P.hp_prime h q hp_dvd_quad
    omega
  have hq_ne3 : q ≠ 3 := by intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
    euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_s35 hodd P hα1 hq_mem he1 hp_dvd_σq h
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
  by_cases hf_eq3 : f = 3
  · -- Subcase `f = 3`: `r ∤ h` (`25/42`) vs `r ∣ h` (`5/9`, `7/12`, `13/22`, `131/220`)
    have h3r2 : 3 * r ^ 2 * radical n ≤ P.p * P.m :=
      (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hr_mem hf_eq3).2
    have hW2 : 9 * r ^ 4 * (radical n) ^ 2 ≤ P.p * n := by
      have hsq := Nat.pow_le_pow_left h3r2 2
      refine Nat.le_of_mul_le_mul_left ?_ hPpos
      calc P.p * (9 * r ^ 4 * (radical n) ^ 2) = P.p * (3 * r ^ 2 * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    by_cases hr_h : r ∣ P.s * P.v ^ 2
    · -- `r ∣ h` => `3 ∤ p + 1` so `5 ≤ r`
      have hr_ne3 : r ≠ 3 := by
        intro h3; subst h3
        have : 3 ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2
        omega
      have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hq_r6 : q ∣ σ 1 (r ^ 6) := by simpa only [hf_eq3] using hq_r
      by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ 6)
      · -- `q^2 ∣ σ(r^6)` => `10/18` (`5/9`)
        have h2q2 : 2 * q ^ 2 < 3 * r ^ 6 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq2_r))
            (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd 6)
        have h4p : 4 * 3481 * P.p < 9 * 3541 * r ^ 6 := by
          calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
            _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 h3481
            _ = 2 * 3541 * (2 * q ^ 2) := by ring
            _ < 2 * 3541 * (3 * r ^ 6) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
            _ = 6 * 3541 * r ^ 6 := by ring
            _ ≤ 9 * 3541 * r ^ 6 := by nlinarith
        have hrad6 : 16 * 3481 ^ 2 * 9 ^ 3 * (radical n) ^ 6 < 81 * 3541 ^ 2 * P.p * n ^ 3 := by
          have hsq := Nat.pow_lt_pow_left h4p (by decide : 2 ≠ 0)
          have hW3 := Nat.pow_le_pow_left hW2 3
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2 * r ^ 12) ?_
          calc (P.p ^ 2 * r ^ 12) * (16 * 3481 ^ 2 * 9 ^ 3 * (radical n) ^ 6)
              = (4 * 3481 * P.p) ^ 2 * (9 * r ^ 4 * (radical n) ^ 2) ^ 3 := by ring
            _ ≤ (4 * 3481 * P.p) ^ 2 * (P.p * n) ^ 3 := Nat.mul_le_mul_left _ hW3
            _ < (9 * 3541 * r ^ 6) ^ 2 * (P.p * n) ^ 3 := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
            _ = (P.p ^ 2 * r ^ 12) * (81 * 3541 ^ 2 * P.p * n ^ 3) := by ring
        have h18 : (16 * 3481 ^ 2 * 9 ^ 3) ^ 3 * 1402843 * (radical n) ^ 18 <
            (81 * 3541 ^ 2) ^ 3 * 7082 * n ^ 10 := by
          have h3 := Nat.pow_lt_pow_left hrad6 (by decide : 3 ≠ 0)
          calc (16 * 3481 ^ 2 * 9 ^ 3) ^ 3 * 1402843 * (radical n) ^ 18
              = 1402843 * (16 * 3481 ^ 2 * 9 ^ 3 * (radical n) ^ 6) ^ 3 := by ring
            _ < 1402843 * (81 * 3541 ^ 2 * P.p * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
            _ = (81 * 3541 ^ 2) ^ 3 * (1402843 * P.p ^ 3) * n ^ 9 := by ring
            _ < (81 * 3541 ^ 2) ^ 3 * (7082 * n) * n ^ 9 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 9)
            _ = (81 * 3541 ^ 2) ^ 3 * 7082 * n ^ 10 := by ring
        exact close_H2b_from_raw hn_no17 hperf.2 h18 (by positivity)
          (by decide) (by decide) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `q ∥ σ(r^6)`: get second prime `t ≠ r, q` with `q ∣ σ(t^(2*e_t))`
        have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
          have hfr3 : P.m.factorization r = 3 := hf_eq3
          have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ 6) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
            rw [sigma_m_prod_s35 P, ← Finset.mul_prod_erase _ _ hr_mem, hfr3]
          rw [hsplit] at hq2_dvd_σm
          rcases hq_r6 with ⟨u, hu⟩
          have hq_nu : ¬ (q ∣ u) := fun h ↦ hq2_r (by rw [hu, sq]; exact mul_dvd_mul_left q h)
          rw [hu, sq, mul_assoc] at hq2_dvd_σm
          exact (hq_p.coprime_iff_not_dvd.mpr hq_nu).dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq2_dvd_σm)
        obtain ⟨t, ht_er, hq_dvd_σt⟩ := prime_dvd_finset_prod_s35 _ _ hq_p hq_dvd_rest
        have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
        have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
        have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
        have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
        have ht_neq : t ≠ q := fun h ↦ by
          rw [h] at hq_dvd_σt
          exact (hq_p.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hq_p _)) hq_dvd_σt
        have het_pos : 1 ≤ P.m.factorization t :=
          (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
        by_cases het2 : 2 ≤ P.m.factorization t
        · -- `e_t ≥ 2`: `25 * 8 * 3481` => `7/12`
          set Tt : ℕ := t ^ (P.m.factorization t - 1)
          have hr2Tt_rad : r ^ 2 * Tt * radical n ≤ P.p * P.m := by
            have hfr3 : P.m.factorization r = 3 := hf_eq3
            have h1 := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ner)
            rw [hfr3, show 3 - 1 = 2 by decide] at h1
            calc r ^ 2 * Tt * radical n = P.p * (r ^ 2 * Tt * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
          have h4q_r : 4 * q < 5 * r ^ 6 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq_r6))
              (linear_sigma_prime_pow_lt_s35 hr_p hr5 (by decide) 6)
          have h2q_t : 2 * q < 3 * Tt ^ 4 := by
            have h1 := lt_of_le_of_lt
              (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 ht_p) hq_dvd_σt))
              (two_mul_sigma_prime_pow_lt_three_mul_s35 ht_p ht_odd (2 * P.m.factorization t))
            have h2 : t ^ (2 * P.m.factorization t) ≤ Tt ^ 4 := by
              calc t ^ (2 * P.m.factorization t) ≤ t ^ (4 * (P.m.factorization t - 1)) :=
                    Nat.pow_le_pow_right ht_p.pos (by omega)
                _ = Tt ^ 4 := by dsimp only [Tt]; rw [mul_comm 4 _, pow_mul]
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left 3 h2)
          have h8p : 8 * 3481 * P.p < 15 * 3541 * r ^ 6 * Tt ^ 4 := by
            have hq2 : 8 * q ^ 2 < 15 * r ^ 6 * Tt ^ 4 := by
              calc 8 * q ^ 2 = (4 * q) * (2 * q) := by ring
                _ < (5 * r ^ 6) * (3 * Tt ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h4q_r h2q_t
                _ = 15 * r ^ 6 * Tt ^ 4 := by ring
            calc 8 * 3481 * P.p = 8 * (3481 * P.p) := by ring
              _ ≤ 8 * (3541 * q ^ 2) := Nat.mul_le_mul_left 8 h3481
              _ = 3541 * (8 * q ^ 2) := by ring
              _ < 3541 * (15 * r ^ 6 * Tt ^ 4) := Nat.mul_lt_mul_of_pos_left hq2 (by positivity)
              _ = 15 * 3541 * r ^ 6 * Tt ^ 4 := by ring
          have h25_r2 : 25 ≤ r ^ 2 := by
            calc 25 = 5 ^ 2 := by decide
              _ ≤ r ^ 2 := Nat.pow_le_pow_left hr5 2
          have hrad4 : 25 * 8 * 3481 * (radical n) ^ 4 < 15 * 3541 * P.p * n ^ 2 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
            calc P.p * (25 * 8 * 3481 * (radical n) ^ 4) = (8 * 3481 * P.p) * (25 * (radical n) ^ 4) := by ring
              _ ≤ (8 * 3481 * P.p) * (r ^ 2 * (radical n) ^ 4) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h25_r2)
              _ < (15 * 3541 * r ^ 6 * Tt ^ 4) * (r ^ 2 * (radical n) ^ 4) :=
                  Nat.mul_lt_mul_of_pos_right h8p (Nat.mul_pos (pow_pos hRpos 2) (pow_pos hrad_pos 4))
              _ = 15 * 3541 * (r ^ 2 * Tt * radical n) ^ 4 := by ring
              _ ≤ 15 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2Tt_rad 4)
              _ = P.p * (15 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = P.p * (15 * 3541 * P.p * n ^ 2) := by rw [← hn1]
          have h12 : (25 * 8 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (15 * 3541) ^ 3 * 7082 * n ^ 7 := by
            have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
            calc (25 * 8 * 3481) ^ 3 * 1402843 * (radical n) ^ 12
                = 1402843 * (25 * 8 * 3481 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (15 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = (15 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < (15 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
              _ = (15 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
          exact close_H2b_from_raw hn_no17 hperf.2 h12 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- `e_t = 1`: `E_{r,1}: 2*p < 7*r^11`, `t^2 ∤ h` (Lemma `A2`), `b = 0` (`13/22`) vs `b = 1` (`131/220`)
          have het1 : P.m.factorization t = 1 := by omega
          have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := by
            rwa [het1, mul_one, sigma_one_prime_sq_s35 ht_p] at hq_dvd_σt
          have hq1 : q % 3 = 1 := by
            have hne0 : q % 3 ≠ 0 := fun h0 ↦
              hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 t hq_dvd_t2
            omega
          obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
            rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
            · exact absurd h13 hq_ne13
            · exact h
          have ht5 : 5 ≤ t := by
            have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
            by_contra hlt; have ht_eq3 : t = 3 := by have := Nat.odd_iff.mp ht_odd; omega
            rw [ht_eq3] at hq_dvd_t2
            exact hq_ne13 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hq_dvd_t2)
          have ⟨k, hk⟩ := hp_dvd_quad
          have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
          have hk3 : 3 ≤ k := by
            have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
            have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
            exact Nat.le_of_mul_le_mul_right this hPpos
          have ⟨A, hA⟩ := hq_r6
          have hA_eq : σ 1 (r ^ (2 * 3)) = A * q := by rw [show 2 * 3 = 6 by decide, mul_comm]; exact hA
          have ⟨B, hB⟩ := hq_dvd_t2
          have hB_eq : t ^ 2 + t + 1 = B * q := by rw [mul_comm]; exact hB
          have hEr1 : 2 * P.p < 7 * r ^ 11 :=
            modular_bridge_a1_r5 hr_p hr5 (f := 3) (by decide) hq19 hk3 hk_eq hA_eq
              (by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2)
          have ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2) := fun ht2_h ↦
            lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq_p hq1 ht_p ht5 hk_eq hB_eq
              (by rw [hp1]; exact mul_dvd_mul_left 2 ht2_h)
          have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
          have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
          have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
          have hqrt_dvd : q * r ^ 3 * t ∣ P.m := by
            have hr3_dvd : r ^ 3 ∣ P.m := by rw [← hf_eq3]; exact Nat.ordProj_dvd P.m r
            have h1 := (hcop_qr.pow_right 3).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr3_dvd
            exact (hcop_qt.mul_left (hcop_rt.pow_left 3)).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors ht_mem)
          set M_T : ℕ := P.m / (q * r ^ 3 * t)
          have hm_fac : P.m = q * r ^ 3 * t * M_T := (Nat.mul_div_cancel' hqrt_dvd).symm
          have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
          have hTpos := ht_p.pos
          have hh_dvd_rtMT : P.s * P.v ^ 2 ∣ t ^ 2 * (r ^ 6 * M_T ^ 2) := by
            have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (r ^ 6 * M_T ^ 2)) := by
              have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (r ^ 6 * M_T ^ 2)) := by rw [hm_fac]; ring
              rw [← this, hm2_eq]; exact dvd_mul_right _ _
            exact ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
          by_cases ht_h : t ∣ P.s * P.v ^ 2
          · -- `b = 1` (`t ∥ h`): `131/220`
            have hh_dvd : P.s * P.v ^ 2 ∣ t * (r ^ 6 * M_T ^ 2) :=
              dvd_prime_mul_of_dvd_prime_sq_mul_s35 ht_p hh_dvd_rtMT ht2_nh
            have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
            have hH : P.p ^ 2 * q ^ 2 * t < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * t = (P.p * q ^ 2 * t) * P.p := by ring
                _ < (P.p * q ^ 2 * t) * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                _ = 2 * P.p * q ^ 2 * t * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * P.p * q ^ 2 * t * (t * (r ^ 6 * M_T ^ 2)) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (P.p * (q * r ^ 3 * t * M_T) ^ 2) := by ring
                _ = 2 * n := by rw [← hm_fac, ← hn1]
            have hEt : 4 * P.p < 13 * t ^ 3 :=
              modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq (by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2)
            have h220 : (9 ^ 110 * 361 ^ 21 * 4 ^ 7 * 2 ^ 40) * (radical n) ^ 220 <
                (2 ^ 21 * 127 ^ 21 * 13 ^ 7 * 7 ^ 40) * n ^ 131 := by
              have hW110 := Nat.pow_le_pow_left hW2 110
              have h361_21 := Nat.pow_le_pow_left h361 21
              have hH21 := Nat.pow_lt_pow_left hH (by decide : 21 ≠ 0)
              have hEt7 := Nat.pow_lt_pow_left hEt (by decide : 7 ≠ 0)
              have hEr40 := Nat.pow_lt_pow_left hEr1 (by decide : 40 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 110 * q ^ 42 * r ^ 440 * t ^ 21) ?_
              calc (P.p ^ 110 * q ^ 42 * r ^ 440 * t ^ 21) *
                    ((9 ^ 110 * 361 ^ 21 * 4 ^ 7 * 2 ^ 40) * (radical n) ^ 220)
                  = ((9 * r ^ 4 * (radical n) ^ 2) ^ 110 * (361 * P.p) ^ 21) *
                    ((P.p ^ 2 * q ^ 2 * t) ^ 21 * (4 * P.p) ^ 7 * (2 * P.p) ^ 40) := by ring
                _ ≤ ((P.p * n) ^ 110 * (127 * q ^ 2) ^ 21) *
                    ((P.p ^ 2 * q ^ 2 * t) ^ 21 * (4 * P.p) ^ 7 * (2 * P.p) ^ 40) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul hW110 h361_21)
                _ < ((P.p * n) ^ 110 * (127 * q ^ 2) ^ 21) *
                    ((2 * n) ^ 21 * (13 * t ^ 3) ^ 7 * (7 * r ^ 11) ^ 40) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH21 hEt7) hEr40) (by positivity)
                _ = (P.p ^ 110 * q ^ 42 * r ^ 440 * t ^ 21) *
                    ((2 ^ 21 * 127 ^ 21 * 13 ^ 7 * 7 ^ 40) * n ^ 131) := by ring
            exact close_H2b_from_raw hn_no17 hperf.2 h220 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · -- `b = 0` (`t ∤ h`): `13/22`
            have hh_dvd : P.s * P.v ^ 2 ∣ r ^ 6 * M_T ^ 2 :=
              ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_dvd_rtMT
            have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
            have hH : P.p ^ 2 * q ^ 2 * t ^ 2 < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * t ^ 2 = (P.p * q ^ 2 * t ^ 2) * P.p := by ring
                _ < (P.p * q ^ 2 * t ^ 2) * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                _ = 2 * P.p * q ^ 2 * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * P.p * q ^ 2 * t ^ 2 * (r ^ 6 * M_T ^ 2) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (P.p * (q * r ^ 3 * t * M_T) ^ 2) := by ring
                _ = 2 * n := by rw [← hm_fac, ← hn1]
            have hW4t : 25 * q ≤ 31 * t ^ 2 := by
              have h1 : q ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hq_dvd_t2
              have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
              omega
            have h22 : (9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 2 ^ 4) * (radical n) ^ 22 <
                (2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 7 ^ 4) * n ^ 13 := by
              have hW11 := Nat.pow_le_pow_left hW2 11
              have h361_3 := Nat.pow_le_pow_left h361 3
              have h25_2 := Nat.pow_le_pow_left hW4t 2
              have hH2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
              have hEr4' := Nat.pow_lt_pow_left hEr1 (by decide : 4 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 11 * q ^ 6 * r ^ 44 * t ^ 4) ?_
              calc (P.p ^ 11 * q ^ 6 * r ^ 44 * t ^ 4) *
                    ((9 ^ 11 * 361 ^ 3 * 25 ^ 2 * 2 ^ 4) * (radical n) ^ 22)
                  = ((9 * r ^ 4 * (radical n) ^ 2) ^ 11 * (361 * P.p) ^ 3 * (25 * q) ^ 2) *
                    ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 2 * (2 * P.p) ^ 4) := by ring
                _ ≤ ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                    ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 2 * (2 * P.p) ^ 4) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW11 h361_3) h25_2)
                _ < ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 3 * (31 * t ^ 2) ^ 2) *
                    ((2 * n) ^ 2 * (7 * r ^ 11) ^ 4) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH2 hEr4') (by positivity)
                _ = (P.p ^ 11 * q ^ 6 * r ^ 44 * t ^ 4) *
                    ((2 ^ 2 * 127 ^ 3 * 31 ^ 2 * 7 ^ 4) * n ^ 13) := by ring
            exact close_H2b_from_raw hn_no17 hperf.2 h22 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · -- `f = 3, r ∤ h`: `25/42` with `3481*p ≤ 3541*q^2`
      have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
      have hqr3_dvd : q * r ^ 3 ∣ P.m := by
        have hr3_dvd : r ^ 3 ∣ P.m := by rw [← hf_eq3]; exact Nat.ordProj_dvd P.m r
        exact (hcop_qr.pow_right 3).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr3_dvd
      set M_T : ℕ := P.m / (q * r ^ 3)
      have hm_fac : P.m = q * r ^ 3 * M_T := (Nat.mul_div_cancel' hqr3_dvd).symm
      have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
      have hh_dvd : P.s * P.v ^ 2 ∣ M_T ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 6 * M_T ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 6 * M_T ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
        exact ((hr_p.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 6).dvd_of_dvd_mul_left h2
      have hh_le : P.s * P.v ^ 2 ≤ M_T ^ 2 := Nat.le_of_dvd (pow_pos hMT_pos 2) hh_dvd
      have hHnr : P.p ^ 2 * q ^ 2 * r ^ 6 < 2 * n := by
        calc P.p ^ 2 * q ^ 2 * r ^ 6 = (P.p * q ^ 2 * r ^ 6) * P.p := by ring
          _ < (P.p * q ^ 2 * r ^ 6) * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * q ^ 2 * r ^ 6 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * P.p * q ^ 2 * r ^ 6 * M_T ^ 2 := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (P.p * (q * r ^ 3 * M_T) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have h4q2 : 4 * q ^ 2 < 9 * r ^ 12 := by
        have h2q : 2 * q < 3 * r ^ 6 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) (by simpa only [hf_eq3] using hq_r)))
            (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd 6)
        calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
          _ < (3 * r ^ 6) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
          _ = 9 * r ^ 12 := by ring
      have h42 : (9 ^ 12 * 3481 ^ 13 * 2 ^ 14) * (radical n) ^ 42 < 3541 ^ 13 * n ^ 25 := by
        have hW21 := Nat.pow_le_pow_left hW2 21
        have h3481_13 := Nat.pow_le_pow_left h3481 13
        have h4q_9 := Nat.pow_lt_pow_left h4q2 (by decide : 9 ≠ 0)
        have hH4 := Nat.pow_lt_pow_left hHnr (by decide : 4 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ 4 * 9 ^ 9 * P.p ^ 21 * q ^ 26 * r ^ 108) ?_
        calc (2 ^ 4 * 9 ^ 9 * P.p ^ 21 * q ^ 26 * r ^ 108) *
              ((9 ^ 12 * 3481 ^ 13 * 2 ^ 14) * (radical n) ^ 42)
            = ((9 * r ^ 4 * (radical n) ^ 2) ^ 21 * (3481 * P.p) ^ 13) *
              ((4 * q ^ 2) ^ 9 * (P.p ^ 2 * q ^ 2 * r ^ 6) ^ 4) := by ring
          _ ≤ ((P.p * n) ^ 21 * (3541 * q ^ 2) ^ 13) *
              ((4 * q ^ 2) ^ 9 * (P.p ^ 2 * q ^ 2 * r ^ 6) ^ 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hW21 h3481_13)
          _ < ((P.p * n) ^ 21 * (3541 * q ^ 2) ^ 13) * ((9 * r ^ 12) ^ 9 * (2 * n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4q_9 hH4) (by positivity)
          _ = (2 ^ 4 * 9 ^ 9 * P.p ^ 21 * q ^ 26 * r ^ 108) * (3541 ^ 13 * n ^ 25) := by ring
      exact close_H2b_from_raw hn_no17 hperf.2 h42 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases hf_eq4 : f = 4
    · -- Subcase `f = 4`: `729 * q ≤ 757 * T^2` => `7/12`
      have hT_eq : T = r ^ 3 := by dsimp only [T]; rw [hf_eq4]
      have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hq_le : 729 * q ≤ 757 * T ^ 2 := by
        have hσ8 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
          rw [hf_eq4]; exact sigma_one_prime_eight_fac_s35 hr_p
        rw [hσ8] at hq_r
        have hr3_ge : 27 ≤ r ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hr3 3)
        have h6_bound : 729 * (r ^ 6 + r ^ 3 + 1) ≤ 757 * r ^ 6 := by
          have : r ^ 6 = (r ^ 3) ^ 2 := by ring
          nlinarith
        rcases hq_p.dvd_mul.mp hq_r with h1 | h2
        · have hq1 := Nat.le_of_dvd (by positivity) h1
          have hle : r ^ 2 + r + 1 ≤ r ^ 6 + r ^ 3 + 1 := by
            have h1' : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_p.pos (by decide)
            have h2' : r ≤ r ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right hr_p.pos (by decide : 1 ≤ 3)
            omega
          rw [hT_eq]
          calc 729 * q ≤ 729 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left 729 hq1
            _ ≤ 729 * (r ^ 6 + r ^ 3 + 1) := Nat.mul_le_mul_left 729 hle
            _ ≤ 757 * r ^ 6 := h6_bound
            _ = 757 * (r ^ 3) ^ 2 := by ring
        · have hq2 := Nat.le_of_dvd (by positivity) h2
          rw [hT_eq]
          calc 729 * q ≤ 729 * (r ^ 6 + r ^ 3 + 1) := Nat.mul_le_mul_left 729 hq2
            _ ≤ 757 * r ^ 6 := h6_bound
            _ = 757 * (r ^ 3) ^ 2 := by ring
      have hp_T4 : 729 ^ 2 * 3481 * P.p ≤ 757 ^ 2 * 3541 * T ^ 4 := by
        have hsq : 729 ^ 2 * q ^ 2 ≤ 757 ^ 2 * T ^ 4 := by
          calc 729 ^ 2 * q ^ 2 = (729 * q) ^ 2 := by ring
            _ ≤ (757 * T ^ 2) ^ 2 := Nat.pow_le_pow_left hq_le 2
            _ = 757 ^ 2 * T ^ 4 := by ring
        calc 729 ^ 2 * 3481 * P.p = 729 ^ 2 * (3481 * P.p) := by ring
          _ ≤ 729 ^ 2 * (3541 * q ^ 2) := Nat.mul_le_mul_left _ h3481
          _ = 3541 * (729 ^ 2 * q ^ 2) := by ring
          _ ≤ 3541 * (757 ^ 2 * T ^ 4) := Nat.mul_le_mul_left _ hsq
          _ = 757 ^ 2 * 3541 * T ^ 4 := by ring
      have hrad4 : 729 ^ 2 * 3481 * (radical n) ^ 4 ≤ 757 ^ 2 * 3541 * P.p * n ^ 2 := by
        refine Nat.le_of_mul_le_mul_left (c := P.p) ?_ hPpos
        calc P.p * (729 ^ 2 * 3481 * (radical n) ^ 4) = (729 ^ 2 * 3481 * P.p) * (radical n) ^ 4 := by ring
          _ ≤ (757 ^ 2 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_le_mul_right _ hp_T4
          _ = 757 ^ 2 * 3541 * (T * radical n) ^ 4 := by ring
          _ ≤ 757 ^ 2 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
          _ = P.p * (757 ^ 2 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (757 ^ 2 * 3541 * P.p * n ^ 2) := by rw [← hn1]
      have h12 : (729 ^ 2 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (757 ^ 2 * 3541) ^ 3 * 7082 * n ^ 7 := by
        have h3 := Nat.pow_le_pow_left hrad4 3
        calc (729 ^ 2 * 3481) ^ 3 * 1402843 * (radical n) ^ 12
            = 1402843 * (729 ^ 2 * 3481 * (radical n) ^ 4) ^ 3 := by ring
          _ ≤ 1402843 * (757 ^ 2 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_le_mul_left _ h3
          _ = (757 ^ 2 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
          _ < (757 ^ 2 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
          _ = (757 ^ 2 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
      exact close_H2b_from_raw hn_no17 hperf.2 h12 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · -- Subcase `5 ≤ f`
      have hf5 : 5 ≤ f := by omega
      have hq_mod3_ne0 : q % 3 ≠ 0 := fun h0 ↦
        hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
      rcases (show q % 3 = 2 ∨ q % 3 = 1 by omega) with hq2 | hq1
      · -- `5 ≤ f, q % 3 = 2`: `16/30` (if `q^2 ∣ σ(r^(2f))`) or `7/12` (if `q ∥ σ(r^(2f))`)
        have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
          have hle : 4 * f ≤ 5 * (f - 1) := by omega
          calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
            _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
        by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * f))
        · have h2p : 2 * P.p < 3 * q ^ 2 := by
            have hp_le : P.p ≤ σ 1 (q ^ 2) := by
              rw [sigma_one_prime_sq_s35 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_s35 hq_p hq_odd 2)
          have h2q2 : 2 * q ^ 2 < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq2_r))
              (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd (2 * f))
          have h4p : 4 * P.p < 9 * r ^ (2 * f) := by
            calc 4 * P.p = 2 * (2 * P.p) := by ring
              _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
              _ = 3 * (2 * q ^ 2) := by ring
              _ < 3 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
              _ = 9 * r ^ (2 * f) := by ring
          have h16 : 16 * P.p ^ 2 < 81 * T ^ 5 := by
            calc 16 * P.p ^ 2 = (4 * P.p) ^ 2 := by ring
              _ < (9 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h4p (by decide)
              _ = 81 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              _ ≤ 81 * T ^ 5 := Nat.mul_le_mul_left 81 hr_exp
          have hrad10 : 256 * (radical n) ^ 10 < 6561 * P.p * n ^ 5 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 4) ?_
            calc P.p ^ 4 * (256 * (radical n) ^ 10) = (16 * P.p ^ 2) ^ 2 * (radical n) ^ 10 := by ring
              _ < (81 * T ^ 5) ^ 2 * (radical n) ^ 10 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h16 (by decide)) (pow_pos hrad_pos 10)
              _ = 6561 * (T * radical n) ^ 10 := by ring
              _ ≤ 6561 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
              _ = P.p ^ 4 * (6561 * P.p * (P.p * P.m ^ 2) ^ 5) := by ring
              _ = P.p ^ 4 * (6561 * P.p * n ^ 5) := by rw [← hn1]
          have h30 : 256 ^ 3 * 1402843 * (radical n) ^ 30 < 6561 ^ 3 * 7082 * n ^ 16 := by
            have h3 := Nat.pow_lt_pow_left hrad10 (by decide : 3 ≠ 0)
            calc 256 ^ 3 * 1402843 * (radical n) ^ 30 = 1402843 * (256 * (radical n) ^ 10) ^ 3 := by ring
              _ < 1402843 * (6561 * P.p * n ^ 5) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = 6561 ^ 3 * (1402843 * P.p ^ 3) * n ^ 15 := by ring
              _ < 6561 ^ 3 * (7082 * n) * n ^ 15 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 15)
              _ = 6561 ^ 3 * 7082 * n ^ 16 := by ring
          exact close_H2b_from_raw hn_no17 hperf.2 h30 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
            have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * f)) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              rw [sigma_m_prod_s35 P, ← Finset.mul_prod_erase _ _ hr_mem]
            rw [hsplit] at hq2_dvd_σm
            rcases hq_r with ⟨u, hu⟩
            have hq_nu : ¬ (q ∣ u) := fun h ↦ hq2_r (by rw [hu, sq]; exact mul_dvd_mul_left q h)
            rw [hu, sq, mul_assoc] at hq2_dvd_σm
            exact (hq_p.coprime_iff_not_dvd.mpr hq_nu).dvd_of_dvd_mul_left
              ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq2_dvd_σm)
          obtain ⟨t, ht_er, hq_dvd_σt⟩ := prime_dvd_finset_prod_s35 _ _ hq_p hq_dvd_rest
          have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
          have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
          have ht_e_pos : 1 ≤ P.m.factorization t :=
            (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          have ht_e2 : 2 ≤ P.m.factorization t := by
            by_contra hlt
            have h1 : P.m.factorization t = 1 := by omega
            rw [h1, mul_one, sigma_one_prime_sq_s35 ht_p] at hq_dvd_σt
            exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p hq2 t hq_dvd_σt
          set Tt : ℕ := t ^ (P.m.factorization t - 1)
          have hTTt_rad : T * Tt * radical n ≤ P.p * P.m := by
            have hrt := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
            calc T * Tt * radical n = P.p * (T * Tt * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
          have h2q_r : 2 * q < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq_r))
              (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd (2 * f))
          have h2q_t : 2 * q < 3 * Tt ^ 4 := by
            have h1 := lt_of_le_of_lt
              (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 ht_p) hq_dvd_σt))
              (two_mul_sigma_prime_pow_lt_three_mul_s35 ht_p ht_odd (2 * P.m.factorization t))
            have h2 : t ^ (2 * P.m.factorization t) ≤ Tt ^ 4 := by
              calc t ^ (2 * P.m.factorization t) ≤ t ^ (4 * (P.m.factorization t - 1)) :=
                    Nat.pow_le_pow_right ht_p.pos (by omega)
                _ = Tt ^ 4 := by dsimp only [Tt]; rw [mul_comm 4 _, pow_mul]
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left 3 h2)
          have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
          have h729_r : 729 * r ^ (2 * f) ≤ T ^ 4 := by
            have h729 : 729 ≤ r ^ 6 := le_trans (by decide) (Nat.pow_le_pow_left hr3 6)
            calc 729 * r ^ (2 * f) ≤ r ^ 6 * r ^ (2 * f) := Nat.mul_le_mul_right _ h729
              _ = r ^ (6 + 2 * f) := (pow_add r 6 (2 * f)).symm
              _ ≤ r ^ (4 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos (by omega)
              _ = T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (f - 1), pow_mul]
          have h729p : 729 * 4 * 3481 * P.p < 9 * 3541 * T ^ 4 * Tt ^ 4 := by
            have hq2' : 4 * q ^ 2 < 9 * r ^ (2 * f) * Tt ^ 4 := by
              calc 4 * q ^ 2 = (2 * q) * (2 * q) := by ring
                _ < (3 * r ^ (2 * f)) * (3 * Tt ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2q_r h2q_t
                _ = 9 * r ^ (2 * f) * Tt ^ 4 := by ring
            calc 729 * 4 * 3481 * P.p = 729 * 4 * (3481 * P.p) := by ring
              _ ≤ 729 * 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left _ h3481
              _ = 729 * 3541 * (4 * q ^ 2) := by ring
              _ < 729 * 3541 * (9 * r ^ (2 * f) * Tt ^ 4) := Nat.mul_lt_mul_of_pos_left hq2' (by positivity)
              _ = 9 * 3541 * (729 * r ^ (2 * f)) * Tt ^ 4 := by ring
              _ ≤ 9 * 3541 * T ^ 4 * Tt ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h729_r)
          have hrad4 : 729 * 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
            calc P.p * (729 * 4 * 3481 * (radical n) ^ 4) = (729 * 4 * 3481 * P.p) * (radical n) ^ 4 := by ring
              _ < (9 * 3541 * T ^ 4 * Tt ^ 4) * (radical n) ^ 4 :=
                  Nat.mul_lt_mul_of_pos_right h729p (pow_pos hrad_pos 4)
              _ = 9 * 3541 * (T * Tt * radical n) ^ 4 := by ring
              _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTTt_rad 4)
              _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
          have h12 : (729 * 4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (9 * 3541) ^ 3 * 7082 * n ^ 7 := by
            have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
            calc (729 * 4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12
                = 1402843 * (729 * 4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
              _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
          exact close_H2b_from_raw hn_no17 hperf.2 h12 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- `5 ≤ f, q % 3 = 1`
        obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
          rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
          · exact absurd h13 hq_ne13
          · exact h
        have h49 : 49 * P.p ≤ 19 * q ^ 2 :=
          (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).1.2
        have h2q : 2 * q < 3 * r ^ (2 * f) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq_r))
            (two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd (2 * f))
        by_cases hf_eq5 : f = 5
        · -- `f = 5, q % 3 = 1`: `r ∉ {3, 13, 61}` when `¬(3*T*rad ≤ p*m)` and `r ≠ 3` always => `9*r^8*rad^2 ≤ p*n` and `5 ≤ r`!
          have hr_ne3 : r ≠ 3 := by
            intro h3; subst h3
            have h3_10 : σ 1 (3 ^ (2 * f)) = 23 * 3851 := by
              rw [hf_eq5, show 2 * 5 = 10 by decide]
              have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three 10
              norm_num at h ⊢; omega
            rw [h3_10] at hq_r
            rcases hq_p.dvd_mul.mp hq_r with h1 | h2
            · have : q = 23 := ((by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
            · have : q = 3851 := ((by norm_num : Nat.Prime 3851).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
          have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
          have h3T : 3 * T * radical n ≤ P.p * P.m := by
            by_contra hnot3T
            have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
              intro t ht_mem ht_ne
              have ht_pos : 1 ≤ P.m.factorization t :=
                ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors ht_mem)
              by_contra hne1
              have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
              have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
              apply hnot3T
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have hr_in : r = 13 ∨ r = 61 := by
              by_contra hnot
              push Not at hnot
              exact hnot3T (three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one
                hodd P hα1 hq_mem he1 hq1 (by simpa only [he1, mul_one] using hp_dvd_σq)
                hr_mem (by omega) hr_ne3 hnot.1 hnot.2)
            have h3_mem : 3 ∈ P.m.primeFactors := by
              have h3q := three_dvd_sigma_sq_of_mod_three_eq_one_s35 hq_p hq1
              have hσq : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
                rw [sigma_m_prod_s35 P]
                simpa only [he1, mul_one] using Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
              exact mem_m_primeFactors_of_dvd_sigma_s35 P hα1 Nat.prime_three (by omega) (dvd_trans h3q hσq)
            have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (Ne.symm hr_ne3)
            rcases hr_in with rfl | rfl
            · have hσ13_10 : σ 1 (13 ^ (2 * f)) = 149346699503 := by
                rw [hf_eq5, show 2 * 5 = 10 by decide]
                have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                norm_num at h ⊢; omega
              have h23p : Nat.Prime 23 := by norm_num
              have h7p : Nat.Prime 7 := by norm_num
              have h79p : Nat.Prime 79 := by norm_num
              have h23_r : 23 ∣ σ 1 (13 ^ (2 * f)) := by rw [hσ13_10]; exact ⟨6493334761, by norm_num⟩
              have h23_dvd : 23 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h23_r
                  (by rw [sigma_m_prod_s35 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h23_mem : 23 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h23p (by have := P.hp4; omega) h23_dvd
              have hv23 : P.m.factorization 23 = 1 := hall1 23 h23_mem (by decide)
              have hσ23 : σ 1 (23 ^ (2 * P.m.factorization 23)) = 7 * 79 := by
                rw [hv23, mul_one, sigma_one_prime_sq_s35 h23p]; norm_num
              have hσ23_dvd : 7 * 79 ∣ σ 1 (P.m ^ 2) := by
                rw [← hσ23, sigma_m_prod_s35 P]
                exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h23_mem
              have h7_mem : 7 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h7p (by have := P.hp4; omega) (dvd_trans (dvd_mul_right 7 79) hσ23_dvd)
              have h79_mem : 79 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h79p (by have := P.hp4; omega) (dvd_trans (dvd_mul_left 79 7) hσ23_dvd)
              have hv7 : P.m.factorization 7 = 1 := hall1 7 h7_mem (by decide)
              have hv79 : P.m.factorization 79 = 1 := hall1 79 h79_mem (by decide)
              have hq_ne7 : q ≠ 7 := by intro h7; subst h7; rw [hσ13_10] at hq_r; rcases hq_r with ⟨c, hc⟩; omega
              have hq_ne79 : q ≠ 79 := by intro h79; subst h79; rw [hσ13_10] at hq_r; rcases hq_r with ⟨c, hc⟩; omega
              exact contra_of_three_mod_three_eq_one_s35 P hα1 hv3 hq_mem h7_mem h79_mem
                hq_ne7 hq_ne79 (by decide) he1 hv7 hv79 hq1 (by decide) (by decide)
            · have hσ61_10 : σ 1 (61 ^ (2 * f)) = 725231960190597311 := by
                rw [hf_eq5, show 2 * 5 = 10 by decide]
                have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                norm_num at h ⊢; omega
              have h13p : Nat.Prime 13 := by norm_num
              have h199p : Nat.Prime 199 := by norm_num
              have h859p : Nat.Prime 859 := by norm_num
              have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
                rw [sigma_m_prod_s35 P]
                have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
                have heq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
                  rw [hv3, mul_one, sigma_one_prime_sq_s35 Nat.prime_three]; norm_num
                rwa [heq] at h
              have h13_mem : 13 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h13p (by omega) h13_dvd
              have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (by decide)
              have h199_r : 199 ∣ σ 1 (61 ^ (2 * f)) := by rw [hσ61_10]; exact ⟨3644381709500489, by norm_num⟩
              have h199_dvd : 199 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h199_r
                  (by rw [sigma_m_prod_s35 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h859_r : 859 ∣ σ 1 (61 ^ (2 * f)) := by rw [hσ61_10]; exact ⟨844274691723629, by norm_num⟩
              have h859_dvd : 859 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h859_r
                  (by rw [sigma_m_prod_s35 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h199_mem : 199 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h199p (by have := P.hp4; omega) h199_dvd
              have h859_mem : 859 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_s35 P hα1 h859p (by have := P.hp4; omega) h859_dvd
              have hv199 : P.m.factorization 199 = 1 := hall1 199 h199_mem (by decide)
              have hv859 : P.m.factorization 859 = 1 := hall1 859 h859_mem (by decide)
              exact contra_of_three_mod_three_eq_one_s35 P hα1 hv3 h13_mem h199_mem h859_mem
                (by decide) (by decide) (by decide) hv13 hv199 hv859 (by decide) (by decide) (by decide)
          have hT_eq : T = r ^ 4 := by dsimp only [T]; rw [hf_eq5]
          have hW2 : 9 * r ^ 8 * (radical n) ^ 2 ≤ P.p * n := by
            have hsq := Nat.pow_le_pow_left h3T 2
            refine Nat.le_of_mul_le_mul_left ?_ hPpos
            calc P.p * (9 * r ^ 8 * (radical n) ^ 2) = P.p * (3 * T * radical n) ^ 2 := by rw [hT_eq]; ring
              _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
              _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
              _ = P.p * (P.p * n) := by rw [← hn1]
          by_cases hr_h : r ∣ P.s * P.v ^ 2
          · -- `f = 5, q % 3 = 1, r ∣ h`: `modular_bridge_a1_r5` => `68/114` (`34/57`)
            have ⟨k, hk⟩ := hp_dvd_quad
            have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
            have hk3 : 3 ≤ k := by
              have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
              have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
              exact Nat.le_of_mul_le_mul_right this hPpos
            have ⟨A, hA⟩ := hq_r
            have hA_eq : σ 1 (r ^ (2 * 5)) = A * q := by
              rw [mul_comm A q, ← hA]; exact congrArg (fun x ↦ σ 1 (r ^ (2 * x))) hf_eq5.symm
            have hEr1 : 2 * P.p < 7 * r ^ 19 :=
              modular_bridge_a1_r5 hr_p hr5 (f := 5) (by decide) hq19 hk3 hk_eq hA_eq
                (by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2)
            have h38 : 9 ^ 19 * 2 ^ 8 * (radical n) ^ 38 < 7 ^ 8 * P.p ^ 11 * n ^ 19 := by
              have hW19 := Nat.pow_le_pow_left hW2 19
              have hE8 := Nat.pow_lt_pow_left hEr1 (by decide : 8 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8 * r ^ 152) ?_
              calc (P.p ^ 8 * r ^ 152) * (9 ^ 19 * 2 ^ 8 * (radical n) ^ 38)
                  = (9 * r ^ 8 * (radical n) ^ 2) ^ 19 * (2 * P.p) ^ 8 := by ring
                _ ≤ (P.p * n) ^ 19 * (2 * P.p) ^ 8 := Nat.mul_le_mul_right _ hW19
                _ < (P.p * n) ^ 19 * (7 * r ^ 19) ^ 8 := Nat.mul_lt_mul_of_pos_left hE8 (by positivity)
                _ = (P.p ^ 8 * r ^ 152) * (7 ^ 8 * P.p ^ 11 * n ^ 19) := by ring
            have h114 : (9 ^ 19 * 2 ^ 8) ^ 3 * 1402843 ^ 11 * (radical n) ^ 114 <
                7 ^ 24 * 7082 ^ 11 * n ^ 68 := by
              have h3 := Nat.pow_lt_pow_left h38 (by decide : 3 ≠ 0)
              have hAp11 := Nat.pow_lt_pow_left hAp (by decide : 11 ≠ 0)
              calc (9 ^ 19 * 2 ^ 8) ^ 3 * 1402843 ^ 11 * (radical n) ^ 114
                  = 1402843 ^ 11 * (9 ^ 19 * 2 ^ 8 * (radical n) ^ 38) ^ 3 := by ring
                _ < 1402843 ^ 11 * (7 ^ 8 * P.p ^ 11 * n ^ 19) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                _ = 7 ^ 24 * (1402843 * P.p ^ 3) ^ 11 * n ^ 57 := by ring
                _ < 7 ^ 24 * (7082 * n) ^ 11 * n ^ 57 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp11 (by positivity)) (pow_pos hperf.2 57)
                _ = 7 ^ 24 * 7082 ^ 11 * n ^ 68 := by ring
            exact close_H2b_from_raw hn_no17 hperf.2 h114 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · -- `f = 5, q % 3 = 1, r ∤ h`: `41/70`
            have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
            have hqr5_dvd : q * r ^ 5 ∣ P.m := by
              have hr5_dvd : r ^ 5 ∣ P.m := by rw [← hf_eq5]; exact Nat.ordProj_dvd P.m r
              exact (hcop_qr.pow_right 5).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr5_dvd
            set M_T : ℕ := P.m / (q * r ^ 5)
            have hm_fac : P.m = q * r ^ 5 * M_T := (Nat.mul_div_cancel' hqr5_dvd).symm
            have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
            have hh_dvd : P.s * P.v ^ 2 ∣ M_T ^ 2 := by
              have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 10 * M_T ^ 2) := by
                have : P.m ^ 2 = q ^ 2 * (r ^ 10 * M_T ^ 2) := by rw [hm_fac]; ring
                rw [← this, hm2_eq]; exact dvd_mul_right _ _
              have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
              exact ((hr_p.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 10).dvd_of_dvd_mul_left h2
            have hh_le := Nat.le_of_dvd (pow_pos hMT_pos 2) hh_dvd
            have hHnr : P.p ^ 2 * q ^ 2 * r ^ 10 < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * r ^ 10 = (P.p * q ^ 2 * r ^ 10) * P.p := by ring
                _ < (P.p * q ^ 2 * r ^ 10) * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                _ = 2 * P.p * q ^ 2 * r ^ 10 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * P.p * q ^ 2 * r ^ 10 * M_T ^ 2 := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (P.p * (q * r ^ 5 * M_T) ^ 2) := by ring
                _ = 2 * n := by rw [← hm_fac, ← hn1]
            have h16q2 : 16 * q ^ 2 < 25 * r ^ 20 := by
              have h4q : 4 * q < 5 * r ^ 10 :=
                lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) (by simpa only [hf_eq5] using hq_r)))
                  (linear_sigma_prime_pow_lt_s35 hr_p hr5 (by decide) 10)
              calc 16 * q ^ 2 = (4 * q) ^ 2 := by ring
                _ < (5 * r ^ 10) ^ 2 := Nat.pow_lt_pow_left h4q (by decide)
                _ = 25 * r ^ 20 := by ring
            have h70 : (9 ^ 35 * 361 ^ 23 * 16 ^ 17) * (radical n) ^ 70 <
                (2 ^ 6 * 127 ^ 23 * 25 ^ 17) * n ^ 41 := by
              have hW35 := Nat.pow_le_pow_left hW2 35
              have h361_23 := Nat.pow_le_pow_left h361 23
              have hH6 := Nat.pow_lt_pow_left hHnr (by decide : 6 ≠ 0)
              have h16_17 := Nat.pow_lt_pow_left h16q2 (by decide : 17 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 35 * q ^ 46 * r ^ 340) ?_
              calc (P.p ^ 35 * q ^ 46 * r ^ 340) *
                    ((9 ^ 35 * 361 ^ 23 * 16 ^ 17) * (radical n) ^ 70)
                  = ((9 * r ^ 8 * (radical n) ^ 2) ^ 35 * (361 * P.p) ^ 23) *
                    ((P.p ^ 2 * q ^ 2 * r ^ 10) ^ 6 * (16 * q ^ 2) ^ 17) := by ring
                _ ≤ ((P.p * n) ^ 35 * (127 * q ^ 2) ^ 23) *
                    ((P.p ^ 2 * q ^ 2 * r ^ 10) ^ 6 * (16 * q ^ 2) ^ 17) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul hW35 h361_23)
                _ < ((P.p * n) ^ 35 * (127 * q ^ 2) ^ 23) *
                    ((2 * n) ^ 6 * (25 * r ^ 20) ^ 17) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH6 h16_17) (by positivity)
                _ = (P.p ^ 35 * q ^ 46 * r ^ 340) *
                    ((2 ^ 6 * 127 ^ 23 * 25 ^ 17) * n ^ 41) := by ring
            exact close_H2b_from_raw hn_no17 hperf.2 h70 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- `6 ≤ f, q % 3 = 1`: uniform `43/72` for no-`10^17`, then 3-way split for `10^17`!
          have hf6 : 6 ≤ f := by omega
          have hr_exp24 : r ^ (20 * f) ≤ T ^ 24 := by
            have hle : 20 * f ≤ 24 * (f - 1) := by omega
            calc r ^ (20 * f) ≤ r ^ (24 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
              _ = T ^ 24 := by dsimp only [T]; rw [mul_comm 24 (f - 1), pow_mul]
          have hq10 : 4 ^ 5 * q ^ 10 < 9 ^ 5 * r ^ (20 * f) := by
            calc 4 ^ 5 * q ^ 10 = (2 * q) ^ 10 := by ring
              _ < (3 * r ^ (2 * f)) ^ 10 := Nat.pow_lt_pow_left h2q (by decide)
              _ = 9 ^ 5 * r ^ (20 * f) := by rw [mul_pow, ← pow_mul]; ring
          have hp5_361 : (4 * 361) ^ 5 * P.p ^ 5 < (9 * 127) ^ 5 * T ^ 24 := by
            have h361_5 : 361 ^ 5 * P.p ^ 5 ≤ 127 ^ 5 * q ^ 10 := by
              calc 361 ^ 5 * P.p ^ 5 = (361 * P.p) ^ 5 := by ring
                _ ≤ (127 * q ^ 2) ^ 5 := Nat.pow_le_pow_left h361 5
                _ = 127 ^ 5 * q ^ 10 := by ring
            calc (4 * 361) ^ 5 * P.p ^ 5 = 4 ^ 5 * (361 ^ 5 * P.p ^ 5) := by ring
              _ ≤ 4 ^ 5 * (127 ^ 5 * q ^ 10) := Nat.mul_le_mul_left _ h361_5
              _ = 127 ^ 5 * (4 ^ 5 * q ^ 10) := by ring
              _ < 127 ^ 5 * (9 ^ 5 * r ^ (20 * f)) := Nat.mul_lt_mul_of_pos_left hq10 (by positivity)
              _ ≤ 127 ^ 5 * (9 ^ 5 * T ^ 24) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp24)
              _ = (9 * 127) ^ 5 * T ^ 24 := by ring
          have hrad24_361 : (4 * 361) ^ 5 * (radical n) ^ 24 < (9 * 127) ^ 5 * P.p ^ 7 * n ^ 12 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 5) ?_
            calc P.p ^ 5 * ((4 * 361) ^ 5 * (radical n) ^ 24) = ((4 * 361) ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
              _ < ((9 * 127) ^ 5 * T ^ 24) * (radical n) ^ 24 := Nat.mul_lt_mul_of_pos_right hp5_361 (pow_pos hrad_pos 24)
              _ = (9 * 127) ^ 5 * (T * radical n) ^ 24 := by ring
              _ ≤ (9 * 127) ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
              _ = P.p ^ 5 * ((9 * 127) ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
              _ = P.p ^ 5 * ((9 * 127) ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
          have h72_raw : (4 * 361) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72 < (9 * 127) ^ 15 * 7082 ^ 7 * n ^ 43 := by
            have h3 := Nat.pow_lt_pow_left hrad24_361 (by decide : 3 ≠ 0)
            have hAp7 := Nat.pow_lt_pow_left hAp (by decide : 7 ≠ 0)
            calc (4 * 361) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72
                = 1402843 ^ 7 * ((4 * 361) ^ 5 * (radical n) ^ 24) ^ 3 := by ring
              _ < 1402843 ^ 7 * ((9 * 127) ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = (9 * 127) ^ 15 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
              _ < (9 * 127) ^ 15 * (7082 * n) ^ 7 * n ^ 36 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp7 (by positivity)) (pow_pos hperf.2 36)
              _ = (9 * 127) ^ 15 * 7082 ^ 7 * n ^ 43 := by ring
          have h62_no17 : (radical n) ^ 62 < n ^ 37 := by
            by_cases hf7 : 7 ≤ f
            · -- `7 ≤ f`: `12 * f ≤ 14 * (f - 1)` ⇒ `25/42 < 37/62`
              have hr_exp14 : r ^ (12 * f) ≤ T ^ 14 := by
                have hle : 12 * f ≤ 14 * (f - 1) := by omega
                calc r ^ (12 * f) ≤ r ^ (14 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                  _ = T ^ 14 := by dsimp only [T]; rw [mul_comm 14 (f - 1), pow_mul]
              have hq6 : 4 ^ 3 * q ^ 6 < 9 ^ 3 * r ^ (12 * f) := by
                calc 4 ^ 3 * q ^ 6 = (2 * q) ^ 6 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 6 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 ^ 3 * r ^ (12 * f) := by rw [mul_pow, ← pow_mul]; ring
              have hp3_361 : (4 * 361) ^ 3 * P.p ^ 3 < (9 * 127) ^ 3 * T ^ 14 := by
                have h361_3 : 361 ^ 3 * P.p ^ 3 ≤ 127 ^ 3 * q ^ 6 := by
                  calc 361 ^ 3 * P.p ^ 3 = (361 * P.p) ^ 3 := by ring
                    _ ≤ (127 * q ^ 2) ^ 3 := Nat.pow_le_pow_left h361 3
                    _ = 127 ^ 3 * q ^ 6 := by ring
                calc (4 * 361) ^ 3 * P.p ^ 3 = 4 ^ 3 * (361 ^ 3 * P.p ^ 3) := by ring
                  _ ≤ 4 ^ 3 * (127 ^ 3 * q ^ 6) := Nat.mul_le_mul_left _ h361_3
                  _ = 127 ^ 3 * (4 ^ 3 * q ^ 6) := by ring
                  _ < 127 ^ 3 * (9 ^ 3 * r ^ (12 * f)) := Nat.mul_lt_mul_of_pos_left hq6 (by positivity)
                  _ ≤ 127 ^ 3 * (9 ^ 3 * T ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp14)
                  _ = (9 * 127) ^ 3 * T ^ 14 := by ring
              have hrad14 : (4 * 361) ^ 3 * (radical n) ^ 14 < (9 * 127) ^ 3 * P.p ^ 4 * n ^ 7 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 3) ?_
                calc P.p ^ 3 * ((4 * 361) ^ 3 * (radical n) ^ 14)
                    = ((4 * 361) ^ 3 * P.p ^ 3) * (radical n) ^ 14 := by ring
                  _ < ((9 * 127) ^ 3 * T ^ 14) * (radical n) ^ 14 :=
                      Nat.mul_lt_mul_of_pos_right hp3_361 (pow_pos hrad_pos 14)
                  _ = (9 * 127) ^ 3 * (T * radical n) ^ 14 := by ring
                  _ ≤ (9 * 127) ^ 3 * (P.p * P.m) ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 14)
                  _ = P.p ^ 3 * ((9 * 127) ^ 3 * P.p ^ 4 * (P.p * P.m ^ 2) ^ 7) := by ring
                  _ = P.p ^ 3 * ((9 * 127) ^ 3 * P.p ^ 4 * n ^ 7) := by rw [← hn1]
              have h42_raw : (4 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42 <
                  (9 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by
                have h3 := Nat.pow_lt_pow_left hrad14 (by decide : 3 ≠ 0)
                have hAp4 := Nat.pow_lt_pow_left hAp (by decide : 4 ≠ 0)
                calc (4 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42
                    = 1402843 ^ 4 * ((4 * 361) ^ 3 * (radical n) ^ 14) ^ 3 := by ring
                  _ < 1402843 ^ 4 * ((9 * 127) ^ 3 * P.p ^ 4 * n ^ 7) ^ 3 :=
                      Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                  _ = (9 * 127) ^ 9 * (1402843 * P.p ^ 3) ^ 4 * n ^ 21 := by ring
                  _ < (9 * 127) ^ 9 * (7082 * n) ^ 4 * n ^ 21 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp4 (by positivity)) (pow_pos hperf.2 21)
                  _ = (9 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by ring
              have hc : (9 * 127) ^ 9 * 7082 ^ 4 ≤ (4 * 361) ^ 9 * 1402843 ^ 4 := by norm_num
              have h42 : (radical n) ^ 42 < n ^ 25 :=
                Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h42_raw)
              exact rad72_of_rad_pow_lt_s35 hperf.2 h42 (by decide)
            · -- `f = 6`: split `r ∣ h` (`41/69`) vs `r ∤ h` (`7/12`)
              have hf_eq6 : f = 6 := by omega
              have hT_eq : T = r ^ 5 := by dsimp only [T]; rw [hf_eq6]
              have hW2 : r ^ 10 * (radical n) ^ 2 ≤ P.p * n := by
                have hsq := Nat.pow_le_pow_left hT_rad 2
                refine Nat.le_of_mul_le_mul_left ?_ hPpos
                calc P.p * (r ^ 10 * (radical n) ^ 2) = P.p * (T * radical n) ^ 2 := by rw [hT_eq]; ring
                  _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
                  _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
                  _ = P.p * (P.p * n) := by rw [← hn1]
              by_cases hr_h : r ∣ P.s * P.v ^ 2
              · -- `f = 6, r ∣ h`: `p % 3 = 1 ⇒ 3 ∤ p + 1 ⇒ 5 ≤ r`, `modular_bridge_a1_r5` ⇒ `41/69`
                have hr_ne3 : r ≠ 3 := by
                  intro h3; subst h3
                  have : 3 ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2
                  omega
                have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
                have ⟨k, hk⟩ := hp_dvd_quad
                have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
                have hk3 : 3 ≤ k := by
                  have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
                  have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
                  exact Nat.le_of_mul_le_mul_right this hPpos
                have ⟨A, hA⟩ := hq_r
                have hA_eq : σ 1 (r ^ (2 * 6)) = A * q := by
                  rw [mul_comm A q, ← hA]; exact congrArg (fun x ↦ σ 1 (r ^ (2 * x))) hf_eq6.symm
                have hEr1 : 2 * P.p < 7 * r ^ 23 :=
                  modular_bridge_a1_r5 hr_p hr5 (f := 6) (by decide) hq19 hk3 hk_eq hA_eq
                    (by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2)
                have h46 : 2 ^ 10 * (radical n) ^ 46 < 7 ^ 10 * P.p ^ 13 * n ^ 23 := by
                  have hW23 := Nat.pow_le_pow_left hW2 23
                  have hE10 := Nat.pow_lt_pow_left hEr1 (by decide : 10 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 10 * r ^ 230) ?_
                  calc (P.p ^ 10 * r ^ 230) * (2 ^ 10 * (radical n) ^ 46)
                      = (r ^ 10 * (radical n) ^ 2) ^ 23 * (2 * P.p) ^ 10 := by ring
                    _ ≤ (P.p * n) ^ 23 * (2 * P.p) ^ 10 := Nat.mul_le_mul_right _ hW23
                    _ < (P.p * n) ^ 23 * (7 * r ^ 23) ^ 10 := Nat.mul_lt_mul_of_pos_left hE10 (by positivity)
                    _ = (P.p ^ 10 * r ^ 230) * (7 ^ 10 * P.p ^ 13 * n ^ 23) := by ring
                have h138_raw : 2 ^ 30 * 1402843 ^ 13 * (radical n) ^ 138 < 7 ^ 30 * 7082 ^ 13 * n ^ 82 := by
                  have h3 := Nat.pow_lt_pow_left h46 (by decide : 3 ≠ 0)
                  have hAp13 := Nat.pow_lt_pow_left hAp (by decide : 13 ≠ 0)
                  calc 2 ^ 30 * 1402843 ^ 13 * (radical n) ^ 138
                      = 1402843 ^ 13 * (2 ^ 10 * (radical n) ^ 46) ^ 3 := by ring
                    _ < 1402843 ^ 13 * (7 ^ 10 * P.p ^ 13 * n ^ 23) ^ 3 :=
                        Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                    _ = 7 ^ 30 * (1402843 * P.p ^ 3) ^ 13 * n ^ 69 := by ring
                    _ < 7 ^ 30 * (7082 * n) ^ 13 * n ^ 69 :=
                        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp13 (by positivity)) (pow_pos hperf.2 69)
                    _ = 7 ^ 30 * 7082 ^ 13 * n ^ 82 := by ring
                have hc : 7 ^ 30 * 7082 ^ 13 ≤ 2 ^ 30 * 1402843 ^ 13 := by norm_num
                have h138 : (radical n) ^ 138 < n ^ 82 :=
                  Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h138_raw)
                exact rad72_of_rad_pow_lt_s35 hperf.2 h138 (by decide)
              · -- `f = 6, r ∤ h`: `7/12`
                have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
                have hqr6_dvd : q * r ^ 6 ∣ P.m := by
                  have hr6_dvd : r ^ 6 ∣ P.m := by rw [← hf_eq6]; exact Nat.ordProj_dvd P.m r
                  exact (hcop_qr.pow_right 6).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) hr6_dvd
                set M_T : ℕ := P.m / (q * r ^ 6)
                have hm_fac : P.m = q * r ^ 6 * M_T := (Nat.mul_div_cancel' hqr6_dvd).symm
                have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
                have hh_dvd : P.s * P.v ^ 2 ∣ M_T ^ 2 := by
                  have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 12 * M_T ^ 2) := by
                    have : P.m ^ 2 = q ^ 2 * (r ^ 12 * M_T ^ 2) := by rw [hm_fac]; ring
                    rw [← this, hm2_eq]; exact dvd_mul_right _ _
                  have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                  exact ((hr_p.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 12).dvd_of_dvd_mul_left h2
                have hh_le := Nat.le_of_dvd (pow_pos hMT_pos 2) hh_dvd
                have hHnr : P.p ^ 2 * q ^ 2 * r ^ 12 < 2 * n := by
                  calc P.p ^ 2 * q ^ 2 * r ^ 12 = (P.p * q ^ 2 * r ^ 12) * P.p := by ring
                    _ < (P.p * q ^ 2 * r ^ 12) * (P.p + 1) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                    _ = 2 * P.p * q ^ 2 * r ^ 12 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                    _ ≤ 2 * P.p * q ^ 2 * r ^ 12 * M_T ^ 2 := Nat.mul_le_mul_left _ hh_le
                    _ = 2 * (P.p * (q * r ^ 6 * M_T) ^ 2) := by ring
                    _ = 2 * n := by rw [← hm_fac, ← hn1]
                have h4q2 : 4 * q ^ 2 < 9 * r ^ 24 := by
                  calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                    _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                    _ = 9 * r ^ 24 := by rw [hf_eq6]; ring
                have h12_raw : (361 ^ 4 * 4 ^ 3) * (radical n) ^ 12 < (127 ^ 4 * 2 * 9 ^ 3) * n ^ 7 := by
                  have hW6 := Nat.pow_le_pow_left hW2 6
                  have h361_4 := Nat.pow_le_pow_left h361 4
                  have h4q2_3 := Nat.pow_lt_pow_left h4q2 (by decide : 3 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 6 * q ^ 8 * r ^ 72) ?_
                  calc (P.p ^ 6 * q ^ 8 * r ^ 72) * ((361 ^ 4 * 4 ^ 3) * (radical n) ^ 12)
                      = ((r ^ 10 * (radical n) ^ 2) ^ 6 * (361 * P.p) ^ 4) *
                        ((P.p ^ 2 * q ^ 2 * r ^ 12) * (4 * q ^ 2) ^ 3) := by ring
                    _ ≤ ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 4) *
                        ((P.p ^ 2 * q ^ 2 * r ^ 12) * (4 * q ^ 2) ^ 3) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul hW6 h361_4)
                    _ < ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 4) *
                        ((2 * n) * (9 * r ^ 24) ^ 3) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hHnr h4q2_3) (by positivity)
                    _ = (P.p ^ 6 * q ^ 8 * r ^ 72) * ((127 ^ 4 * 2 * 9 ^ 3) * n ^ 7) := by ring
                have hc : 127 ^ 4 * 2 * 9 ^ 3 ≤ 361 ^ 4 * 4 ^ 3 := by norm_num
                have h12 : (radical n) ^ 12 < n ^ 7 :=
                  Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h12_raw)
                exact rad72_of_rad_pow_lt_s35 hperf.2 h12 (by decide)
          refine ⟨h62_no17, rad18_of_rad72 hperf.2 (rad72_of_rad62_s35 hperf.2 h62_no17), fun hn17 ↦ ?_⟩
          by_cases h3T : 3 * T * radical n ≤ P.p * P.m
          · have hr_exp5 : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have hp_T5 : 4 * 49 * P.p < 9 * 19 * T ^ 5 := by
              have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
                calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 4 * 49 * P.p = 4 * (49 * P.p) := by ring
                _ ≤ 4 * (19 * q ^ 2) := Nat.mul_le_mul_left 4 h49
                _ = 19 * (4 * q ^ 2) := by ring
                _ < 19 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ ≤ 19 * (9 * T ^ 5) := Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 9 hr_exp5)
                _ = 9 * 19 * T ^ 5 := by ring
            have hrad10 : (4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10 < (9 * 19) ^ 2 * P.p ^ 3 * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
              calc P.p ^ 2 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10)
                  = (4 * 49 * P.p) ^ 2 * (3 ^ 10 * (radical n) ^ 10) := by ring
                _ < (9 * 19 * T ^ 5) ^ 2 * (3 ^ 10 * (radical n) ^ 10) :=
                    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_T5 (by decide)) (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
                _ = (9 * 19) ^ 2 * (3 * T * radical n) ^ 10 := by ring
                _ ≤ (9 * 19) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3T 10)
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            have h10 : (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10 < (9 * 19) ^ 2 * 7082 * n ^ 6 := by
              calc (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10
                  = 1402843 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10) := by ring
                _ < 1402843 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by positivity)
                _ = (9 * 19) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (9 * 19) ^ 2 * (7082 * n) * n ^ 5 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 5)
                _ = (9 * 19) ^ 2 * 7082 * n ^ 6 := by ring
            exact six_bounds_of_three
              (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))
              (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))
              (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))
          · have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
              intro t ht_mem ht_ne
              have ht_pos : 1 ≤ P.m.factorization t :=
                ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors ht_mem)
              by_contra hne1
              have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
              have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_s35 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
              apply h3T
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have hr_in : r = 3 ∨ r = 13 ∨ r = 61 := by
              by_contra hnot
              push Not at hnot
              exact h3T (three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one
                hodd P hα1 hq_mem he1 hq1 (by simpa only [he1, mul_one] using hp_dvd_σq)
                hr_mem (by omega) hnot.1 hnot.2.1 hnot.2.2)
            rcases hr_in with rfl | hr13_or_61
            · -- `r = 3`: use `5 * 3^12 * (7^4 * 37^8)^2 ≤ n`!
              have hn_big : 5 * 3 ^ 12 * (7 ^ 4 * 37 ^ 8) ^ 2 ≤ n :=
                r_eq_three_f_ge_six_n_lower_s35 hodd P hα1 hq_mem
                  (by simpa only [he1, mul_one] using hp_dvd_σq) hf6 hall1
              exact six_bounds_of_three
                (upgrade_rad_pow_of_lower_oc hn_big hperf.2 h72_raw (by positivity) (by decide) (by norm_num))
                (upgrade_rad_pow_of_lower_oc hn_big hperf.2 h72_raw (by positivity) (by decide) (by norm_num))
                (upgrade_rad_pow_of_lower_oc hn_big hperf.2 h72_raw (by positivity) (by decide) (by norm_num))
            · -- `r ∈ {13, 61}` (`13 ≤ r`): `6/10`
              have hr13 : 13 ≤ r := by rcases hr13_or_61 with rfl | rfl <;> decide
              have h12q : 12 * q < 13 * r ^ (2 * f) :=
                lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 hr_p) hq_r))
                  (linear_sigma_prime_pow_lt_s35 hr_p hr13 (by decide) (2 * f))
              have hr_exp : 13 * r ^ (4 * f) ≤ T ^ 5 := by
                have hle : 4 * f + 1 ≤ 5 * (f - 1) := by omega
                calc 13 * r ^ (4 * f) ≤ r * r ^ (4 * f) := Nat.mul_le_mul_right _ hr13
                  _ = r ^ (4 * f + 1) := by rw [pow_succ']
                  _ ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                  _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
              have hp_T5 : 13 * 144 * 361 * P.p < 169 * 127 * T ^ 5 := by
                have hq2' : 144 * q ^ 2 < 169 * r ^ (4 * f) := by
                  calc 144 * q ^ 2 = (12 * q) ^ 2 := by ring
                    _ < (13 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h12q (by decide)
                    _ = 169 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
                calc 13 * 144 * 361 * P.p = 13 * 144 * (361 * P.p) := by ring
                  _ ≤ 13 * 144 * (127 * q ^ 2) := Nat.mul_le_mul_left _ h361
                  _ = 13 * 127 * (144 * q ^ 2) := by ring
                  _ < 13 * 127 * (169 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hq2' (by positivity)
                  _ = 169 * 127 * (13 * r ^ (4 * f)) := by ring
                  _ ≤ 169 * 127 * T ^ 5 := Nat.mul_le_mul_left _ hr_exp
              have hrad10 : (13 * 144 * 361) ^ 2 * (radical n) ^ 10 < (169 * 127) ^ 2 * P.p ^ 3 * n ^ 5 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
                calc P.p ^ 2 * ((13 * 144 * 361) ^ 2 * (radical n) ^ 10)
                    = (13 * 144 * 361 * P.p) ^ 2 * (radical n) ^ 10 := by ring
                  _ < (169 * 127 * T ^ 5) ^ 2 * (radical n) ^ 10 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_T5 (by decide)) (pow_pos hrad_pos 10)
                  _ = (169 * 127) ^ 2 * (T * radical n) ^ 10 := by ring
                  _ ≤ (169 * 127) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                  _ = P.p ^ 2 * ((169 * 127) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                  _ = P.p ^ 2 * ((169 * 127) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
              have h10 : (13 * 144 * 361) ^ 2 * 1402843 * (radical n) ^ 10 < (169 * 127) ^ 2 * 7082 * n ^ 6 := by
                calc (13 * 144 * 361) ^ 2 * 1402843 * (radical n) ^ 10
                    = 1402843 * ((13 * 144 * 361) ^ 2 * (radical n) ^ 10) := by ring
                  _ < 1402843 * ((169 * 127) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by positivity)
                  _ = (169 * 127) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
                  _ < (169 * 127) ^ 2 * (7082 * n) * n ^ 5 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 5)
                  _ = (169 * 127) ^ 2 * 7082 * n ^ 6 := by ring
              exact six_bounds_of_three
                (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))
                (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))
                (upgrade_rad_pow_of_lower_oc hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num))

/-- **[Theorem 2B — Branch `H2b` (`e_q = 1, f_r ≥ 3`), Sub-`37/62` (`rad^62 < n^37`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2b` unconditionally satisfies
`(radical n) ^ 62 < n ^ 37` (no `10 ^ 17 ≤ n` hypothesis needed). -/
theorem odd_perfect_branch_H2b_sub_37_62
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf3 : 3 ≤ P.m.factorization r)
    (hq_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    (radical n) ^ 62 < n ^ 37 :=
  (odd_perfect_branch_H2b_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf3 hq_r hq2_dvd_σm).1

/-- **[Theorem 2 — Branch `H2b` (`e_q = 1, f_r ≥ 3`), Sub-`73/122` (`43/72`)]**:
Every odd perfect number with `P.α = 1` in Branch `H2b` satisfies
`(radical n) ^ 72 < n ^ 43`, `(radical n) ^ 18 < n ^ 11`, and (under `10 ^ 17 ≤ n`)
all six amplified bounds `10^11 / 2^37` (`11/18`), `2^30 / 10^9` (`8/13`), and
`2^23 / 8000000` (`5/8`). -/
theorem odd_perfect_branch_H2b_sub_73_122
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf3 : 3 ≤ P.m.factorization r)
    (hq_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    (radical n) ^ 72 < n ^ 43 ∧ (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have h := odd_perfect_branch_H2b_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf3 hq_r hq2_dvd_σm
  exact ⟨rad72_of_rad62_s35 hperf.2 h.1, h.2⟩

/-! ### Block 3 — Branch `C1 (r ∥ h)`: Sub-`73/122` (`43/72` under `10 ^ 17 ≤ n`) -/

private theorem three_mul_sq_le_quad_of_sq_dvd_s35 {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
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

private theorem prime_dvd_quad_pair_bounds_s35 {q r₁ r₂ : ℕ} (hq : q.Prime)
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

private theorem uniform_fiftyfour_lt_K_pow4_s35 {n r t : ℕ}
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
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s35 ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_s35 ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_rad := brauer_three_mul_r_rad_le_s35 hodd hperf P ht_mem he2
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
            rw [hK_eq]; exact pow_pred_mul_radical_le_s35 hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

private theorem small_p_30000_C1_17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hn17 : 10 ^ 17 ≤ n) (hp30000 : P.p ≤ 30000) :
    (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
    8000000 * (radical n) ^ 8 < n ^ 5 := by
  have hraw : 225 * (radical n) ^ 2 < 30001 * n ^ 1 := by
    rw [pow_one]
    exact lt_of_le_of_lt (le_trans (radical_sq_le_225_s35 hodd hperf P) (Nat.mul_le_mul_right n hp30000))
      (Nat.mul_lt_mul_of_pos_right (by decide) hperf.2)
  exact close_C1_17_from_raw hn17 hperf.2 hraw (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Helper for `C1 (r ∥ h)` subcase `(vi)`: `t ∣ r^2+r+1` and `t ∣ w₂^2+w₂+1` with `w₂ ∉ {q,r,t}`, `e_{w₂} = 1`. -/
private theorem c1_subcase_vi_s35
    {n q r t w₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hn17 : 10 ^ 17 ≤ n) (hp223 : 223 < P.p) (hp_mod3 : P.p % 3 = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_quad : P.p ∣ q ^ 2 + q + 1) (hq1 : q % 3 = 1) (hq19 : 19 ≤ q)
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1)
    (ht_mem : t ∈ P.m.primeFactors) (ht_neq : t ≠ q) (ht_ner : t ≠ r) (ht7 : 7 ≤ t)
    (hr_dvd_t2 : r ∣ t ^ 2 + t + 1) (ht_dvd_r2 : t ∣ r ^ 2 + r + 1)
    (hw₂_mem : w₂ ∈ P.m.primeFactors) (hw₂_neq : w₂ ≠ q) (hw₂_ner : w₂ ≠ r) (hw₂_net : w₂ ≠ t)
    (ht_dvd_w2 : t ∣ w₂ ^ 2 + w₂ + 1)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2))
    (ht_nh : ¬ (t ∣ P.s * P.v ^ 2))
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (hpq_7r2 : P.p * q < 7 * r ^ 2) (h361p3 : 361 * P.p ^ 3 < 6223 * r ^ 4) :
    (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
    8000000 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have h225 := radical_sq_le_225_s35 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have hw₂_p : w₂.Prime := Nat.prime_of_mem_primeFactors hw₂_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have hw₂_odd : Odd w₂ := odd_of_mem_m_primeFactors_oc hodd P hw₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
  have hTpos := ht_p.pos; have hW2pos := hw₂_p.pos
  -- Mutual reciprocity `r^2 < 3 * t^3` and `2 * t < 3 * w₂^2`
  have ⟨jt, hjt⟩ := hr_dvd_t2
  have hr2_3t3 : r ^ 2 < 3 * t ^ 3 :=
    (phi3_mutual_reciprocity_bound (by omega : 5 ≤ t) (by rw [mul_comm]; exact hjt) ht_dvd_r2).2
  have h2t_3w2 : 2 * t < 3 * w₂ ^ 2 := by
    have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hw₂_p hw₂_odd 2
    rw [sigma_one_prime_sq_s35 hw₂_p] at h1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ht_dvd_w2)) h1
  have h8r2_81w6 : 8 * r ^ 2 < 81 * w₂ ^ 6 := by
    have h8t3 : 8 * t ^ 3 < 27 * w₂ ^ 6 := by
      calc 8 * t ^ 3 = (2 * t) ^ 3 := by ring
        _ < (3 * w₂ ^ 2) ^ 3 := Nat.pow_lt_pow_left h2t_3w2 (by decide)
        _ = 27 * w₂ ^ 6 := by ring
    calc 8 * r ^ 2 < 8 * (3 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr2_3t3 (by decide)
      _ = 3 * (8 * t ^ 3) := by ring
      _ < 3 * (27 * w₂ ^ 6) := Nat.mul_lt_mul_of_pos_left h8t3 (by decide)
      _ = 81 * w₂ ^ 6 := by ring
  -- Rule out `w₂^2 ∣ h`
  have hw₂2_nh : ¬ (w₂ ^ 2 ∣ P.s * P.v ^ 2) := by
    intro hw₂2_h
    have hcop : Nat.Coprime r (w₂ ^ 2) := ((Nat.coprime_primes hr_p hw₂_p).mpr (Ne.symm hw₂_ner)).pow_right 2
    have h2rw2 : 2 * r * w₂ ^ 2 ≤ P.p + 1 := by
      have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) (hcop.mul_dvd_of_dvd_of_dvd hr_h hw₂2_h)
      linarith
    have hcub : 8 * r ^ 3 * w₂ ^ 6 ≤ (P.p + 1) ^ 3 := by
      calc 8 * r ^ 3 * w₂ ^ 6 = (2 * r * w₂ ^ 2) ^ 3 := by ring
        _ ≤ (P.p + 1) ^ 3 := Nat.pow_le_pow_left h2rw2 3
    have h64r5 : 64 * r ^ 5 < 81 * (P.p + 1) ^ 3 := by
      refine Nat.lt_of_mul_lt_mul_left (a := w₂ ^ 6) ?_
      calc w₂ ^ 6 * (64 * r ^ 5) = (8 * r ^ 2) * (8 * r ^ 3 * w₂ ^ 6) := by ring
        _ ≤ (8 * r ^ 2) * (P.p + 1) ^ 3 := Nat.mul_le_mul_left _ hcub
        _ < (81 * w₂ ^ 6) * (P.p + 1) ^ 3 := Nat.mul_lt_mul_of_pos_right h8r2_81w6 (by positivity)
        _ = w₂ ^ 6 * (81 * (P.p + 1) ^ 3) := by ring
    have hp15 : 64 ^ 4 * 361 ^ 5 * P.p ^ 15 < 81 ^ 4 * 6223 ^ 5 * (P.p + 1) ^ 12 := by
      have h4 := Nat.pow_lt_pow_left h64r5 (by decide : 4 ≠ 0)
      have h5 := Nat.pow_lt_pow_left h361p3 (by decide : 5 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := r ^ 20) ?_
      calc r ^ 20 * (64 ^ 4 * 361 ^ 5 * P.p ^ 15) = (64 * r ^ 5) ^ 4 * (361 * P.p ^ 3) ^ 5 := by ring
        _ < (81 * (P.p + 1) ^ 3) ^ 4 * (6223 * r ^ 4) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt h4 h5
        _ = r ^ 20 * (81 ^ 4 * 6223 ^ 5 * (P.p + 1) ^ 12) := by ring
    have hp224 : 224 ≤ P.p := by omega
    have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
    have h12 : 224 ^ 12 * (P.p + 1) ^ 12 ≤ 225 ^ 12 * P.p ^ 12 := by
      calc 224 ^ 12 * (P.p + 1) ^ 12 = (224 * (P.p + 1)) ^ 12 := by ring
        _ ≤ (225 * P.p) ^ 12 := Nat.pow_le_pow_left hp1_le 12
        _ = 225 ^ 12 * P.p ^ 12 := by ring
    have hmul : P.p ^ 12 * (64 ^ 4 * 361 ^ 5 * 224 ^ 12 * P.p ^ 3) < P.p ^ 12 * (81 ^ 4 * 6223 ^ 5 * 225 ^ 12) := by
      calc P.p ^ 12 * (64 ^ 4 * 361 ^ 5 * 224 ^ 12 * P.p ^ 3) = 224 ^ 12 * (64 ^ 4 * 361 ^ 5 * P.p ^ 15) := by ring
        _ < 224 ^ 12 * (81 ^ 4 * 6223 ^ 5 * (P.p + 1) ^ 12) := Nat.mul_lt_mul_of_pos_left hp15 (by positivity)
        _ = 81 ^ 4 * 6223 ^ 5 * (224 ^ 12 * (P.p + 1) ^ 12) := by ring
        _ ≤ 81 ^ 4 * 6223 ^ 5 * (225 ^ 12 * P.p ^ 12) := Nat.mul_le_mul_left _ h12
        _ = P.p ^ 12 * (81 ^ 4 * 6223 ^ 5 * 225 ^ 12) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_left hmul
    have hc : 81 ^ 4 * 6223 ^ 5 * 225 ^ 12 ≤ 64 ^ 4 * 361 ^ 5 * 224 ^ 12 * 224 ^ 3 := by norm_num
    have hle : 64 ^ 4 * 361 ^ 5 * 224 ^ 12 * 224 ^ 3 ≤ 64 ^ 4 * 361 ^ 5 * 224 ^ 12 * P.p ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp224 3)
    omega
  -- Setup `m = q * r * t * w₂ * c₂`
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
  have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
  have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
  have hcop_qw2 : Nat.Coprime q w₂ := (Nat.coprime_primes hq_p hw₂_p).mpr (Ne.symm hw₂_neq)
  have hcop_rw2 : Nat.Coprime r w₂ := (Nat.coprime_primes hr_p hw₂_p).mpr (Ne.symm hw₂_ner)
  have hcop_tw2 : Nat.Coprime t w₂ := (Nat.coprime_primes ht_p hw₂_p).mpr (Ne.symm hw₂_net)
  have hqrtw2_dvd : q * r * t * w₂ ∣ P.m := by
    have h1 := hcop_qr.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
    have h2 := (hcop_qt.mul_left hcop_rt).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors ht_mem)
    exact ((hcop_qw2.mul_left hcop_rw2).mul_left hcop_tw2).mul_dvd_of_dvd_of_dvd h2 (Nat.dvd_of_mem_primeFactors hw₂_mem)
  set c₂ : ℕ := P.m / (q * r * t * w₂)
  have hm_fac2 : P.m = q * r * t * w₂ * c₂ := (Nat.mul_div_cancel' hqrtw2_dvd).symm
  have hc₂_pos : 0 < c₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac2; omega
  have hh_dvd_base : P.s * P.v ^ 2 ∣ w₂ ^ 2 * (r * c₂ ^ 2) := by
    have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (r ^ 2 * (w₂ ^ 2 * c₂ ^ 2))) := by
      have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (r ^ 2 * (w₂ ^ 2 * c₂ ^ 2))) := by rw [hm_fac2]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
    have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
    have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h3 hr2_nh
    rwa [show r * (w₂ ^ 2 * c₂ ^ 2) = w₂ ^ 2 * (r * c₂ ^ 2) by ring] at h4
  by_cases hw₂_h : w₂ ∣ P.s * P.v ^ 2
  · -- `w₂ ∥ h`: trace `w₂ ∣ σ 1 (u ^ (2 * e_u))`
    have hh_dvd : P.s * P.v ^ 2 ∣ w₂ * (r * c₂ ^ 2) :=
      dvd_prime_mul_of_dvd_prime_sq_mul_s35 hw₂_p hh_dvd_base hw₂2_nh
    have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
    have hHw₂ : P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ < 2 * n := by
      calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ = (P.p * q ^ 2 * r * t ^ 2 * w₂) * P.p := by ring
        _ < (P.p * q ^ 2 * r * t ^ 2 * w₂) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ * (w₂ * (r * c₂ ^ 2)) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (P.p * (q * r * t * w₂ * c₂) ^ 2) := by ring
        _ = 2 * n := by rw [← hm_fac2, ← hn1]
    have hw₂_ne3 : w₂ ≠ 3 := by
      intro h3; subst h3
      have : 3 ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hw₂_h 2
      omega
    have hw₂_ge5 : 5 ≤ w₂ := by have := hw₂_p.two_le; have := Nat.odd_iff.mp hw₂_odd; omega
    obtain ⟨u, hu_mem, hu_new2, hw₂_dvd_σu⟩ :=
      exists_prime_dvd_sigma_of_dvd_index_s35 P hα1 hw₂_mem hw₂_h hw₂2_nh
    have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
    have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
    have heu_pos : 1 ≤ P.m.factorization u :=
      (hu_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hu_mem)
    by_cases heu2 : 2 ≤ P.m.factorization u
    · -- `2 ≤ e_u`: `54 * w₂ < K^4` => `39/66` (`13/22`, keeping `K^18 ≥ 15^18`)!
      have h54w2 : 54 * w₂ < K ^ 4 := uniform_fiftyfour_lt_K_pow4_s35 hodd hperf P hu_mem heu2 hw₂_dvd_σu
      have hKpos : 0 < K := by omega
      have h66_K : (361 ^ 11 * 2 ^ 9 * 54 ^ 12) * K ^ 18 * (radical n) ^ 66 <
          (2 ^ 6 * 127 ^ 11 * 7 ^ 10 * 3 ^ 16) * n ^ 39 := by
        have hK33 : (K ^ 2 * (radical n) ^ 2) ^ 33 = (P.p * n) ^ 33 := congrArg (· ^ 33) hK2_eq
        have h361_11 := Nat.pow_le_pow_left h361 11
        have hH6 := Nat.pow_lt_pow_left hHw₂ (by decide : 6 ≠ 0)
        have hB10 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 10 ≠ 0)
        have hR7 := Nat.pow_lt_pow_left hr2_3t3 (by decide : 7 ≠ 0)
        have hT9 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 9 ≠ 0)
        have h54_12 := Nat.pow_lt_pow_left h54w2 (by decide : 12 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 33 * q ^ 22 * r ^ 20 * t ^ 21 * w₂ ^ 18 * K ^ 48) ?_
        calc (P.p ^ 33 * q ^ 22 * r ^ 20 * t ^ 21 * w₂ ^ 18 * K ^ 48) *
              ((361 ^ 11 * 2 ^ 9 * 54 ^ 12) * K ^ 18 * (radical n) ^ 66)
            = ((K ^ 2 * (radical n) ^ 2) ^ 33 * (361 * P.p) ^ 11) *
              (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 6 * (P.p * q) ^ 10) *
                (((r ^ 2) ^ 7 * (2 * t) ^ 9) * (54 * w₂) ^ 12)) := by ring
          _ ≤ ((P.p * n) ^ 33 * (127 * q ^ 2) ^ 11) *
              (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 6 * (P.p * q) ^ 10) *
                (((r ^ 2) ^ 7 * (2 * t) ^ 9) * (54 * w₂) ^ 12)) := by
              rw [hK33]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h361_11)
          _ < ((P.p * n) ^ 33 * (127 * q ^ 2) ^ 11) *
              (((2 * n) ^ 6 * (7 * r ^ 2) ^ 10) * (((3 * t ^ 3) ^ 7 * (3 * w₂ ^ 2) ^ 9) * (K ^ 4) ^ 12)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH6 hB10)
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hR7 hT9) h54_12)) (by positivity)
          _ = (P.p ^ 33 * q ^ 22 * r ^ 20 * t ^ 21 * w₂ ^ 18 * K ^ 48) *
              ((2 ^ 6 * 127 ^ 11 * 7 ^ 10 * 3 ^ 16) * n ^ 39) := by ring
      have h66 : (15 ^ 18 * 361 ^ 11 * 2 ^ 9 * 54 ^ 12) * (radical n) ^ 66 <
          (2 ^ 6 * 127 ^ 11 * 7 ^ 10 * 3 ^ 16) * n ^ 39 := by
        calc (15 ^ 18 * 361 ^ 11 * 2 ^ 9 * 54 ^ 12) * (radical n) ^ 66
            = (361 ^ 11 * 2 ^ 9 * 54 ^ 12) * 15 ^ 18 * (radical n) ^ 66 := by ring
          _ ≤ (361 ^ 11 * 2 ^ 9 * 54 ^ 12) * K ^ 18 * (radical n) ^ 66 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15_K 18))
          _ < (2 ^ 6 * 127 ^ 11 * 7 ^ 10 * 3 ^ 16) * n ^ 39 := h66_K
      exact close_C1_17_from_raw hn17 hperf.2 h66 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have heu1 : P.m.factorization u = 1 := by omega
      rw [heu1, mul_one, sigma_one_prime_sq_s35 hu_p] at hw₂_dvd_σu
      by_cases huq : u = q
      · -- `u = q`: `361 * P.p * w₂ ≤ 127 * q^2` => `142/240` (`71/120`)
        rw [huq] at hw₂_dvd_σu
        have h3_quad : 3 ∣ q ^ 2 + q + 1 := by
          simpa only [sigma_one_prime_sq_s35 hq_p] using three_dvd_sigma_sq_of_mod_three_eq_one_s35 hq_p hq1
        have hw₂_nep : w₂ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hw₂_mem)
        have hp_ne3 : P.p ≠ 3 := by omega
        have hcop_3p : Nat.Coprime 3 P.p := (Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm
        have hcop_3w : Nat.Coprime 3 w₂ := (Nat.coprime_primes Nat.prime_three hw₂_p).mpr hw₂_ne3.symm
        have hcop_pw : Nat.Coprime P.p w₂ := (Nat.coprime_primes P.hp_prime hw₂_p).mpr hw₂_nep.symm
        have h3pw : 3 * P.p * w₂ ≤ q ^ 2 + q + 1 :=
          Nat.le_of_dvd (by omega)
            ((hcop_3w.mul_left hcop_pw).mul_dvd_of_dvd_of_dvd
              (hcop_3p.mul_dvd_of_dvd_of_dvd h3_quad hp_dvd_quad) hw₂_dvd_σu)
        have h361pw2 : 361 * P.p * w₂ ≤ 127 * q ^ 2 := by
          have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
            have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
            omega
          have h1 : 3 * (361 * P.p * w₂) ≤ 3 * (127 * q ^ 2) := by
            calc 3 * (361 * P.p * w₂) = 361 * (3 * P.p * w₂) := by ring
              _ ≤ 361 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 361 h3pw
              _ ≤ 381 * q ^ 2 := hq_quad
              _ = 3 * (127 * q ^ 2) := by ring
          omega
        have h240 : (225 ^ 120 * 361 ^ 40 * 2 ^ 31) * (radical n) ^ 240 <
            (2 ^ 22 * 127 ^ 40 * 7 ^ 36 * 3 ^ 56) * n ^ 142 := by
          have h225_120 := Nat.pow_le_pow_left h225 120
          have h361_40 := Nat.pow_le_pow_left h361pw2 40
          have hH22 := Nat.pow_lt_pow_left hHw₂ (by decide : 22 ≠ 0)
          have hB36 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 36 ≠ 0)
          have hR25 := Nat.pow_lt_pow_left hr2_3t3 (by decide : 25 ≠ 0)
          have hT31 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 31 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 120 * q ^ 80 * r ^ 72 * t ^ 75 * w₂ ^ 62) ?_
          calc (P.p ^ 120 * q ^ 80 * r ^ 72 * t ^ 75 * w₂ ^ 62) *
                ((225 ^ 120 * 361 ^ 40 * 2 ^ 31) * (radical n) ^ 240)
              = ((225 * (radical n) ^ 2) ^ 120 * (361 * P.p * w₂) ^ 40) *
                (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 22 * (P.p * q) ^ 36) *
                  ((r ^ 2) ^ 25 * (2 * t) ^ 31)) := by ring
            _ ≤ ((P.p * n) ^ 120 * (127 * q ^ 2) ^ 40) *
                (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 22 * (P.p * q) ^ 36) *
                  ((r ^ 2) ^ 25 * (2 * t) ^ 31)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_120 h361_40)
            _ < ((P.p * n) ^ 120 * (127 * q ^ 2) ^ 40) *
                (((2 * n) ^ 22 * (7 * r ^ 2) ^ 36) * ((3 * t ^ 3) ^ 25 * (3 * w₂ ^ 2) ^ 31)) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH22 hB36)
                    (Nat.mul_lt_mul_of_lt_of_lt hR25 hT31)) (by positivity)
            _ = (P.p ^ 120 * q ^ 80 * r ^ 72 * t ^ 75 * w₂ ^ 62) *
                ((2 ^ 22 * 127 ^ 40 * 7 ^ 36 * 3 ^ 56) * n ^ 142) := by ring
        exact close_C1_17_from_raw hn17 hperf.2 h240 (by positivity)
          (by decide) (by decide) (by decide) (by decide)
          (le_trans (Nat.pow_le_pow_left (by norm_num) 62) (Nat.le_mul_of_pos_right _ (by positivity)))
          (by
            have h1 : (2 ^ 37) ^ 14 * (2 ^ 22 * 127 ^ 40 * 7 ^ 36 * 3 ^ 56) ≤
                225 ^ 120 * 361 ^ 40 * 2 ^ 31 := by norm_num
            have h2 := Nat.pow_le_pow_left h1 18
            rw [mul_pow, ← pow_mul] at h2
            exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by decide)))
              (le_trans h2 (Nat.le_mul_of_pos_right _ (by positivity))))
          (by
            have h1 : (2 ^ 30) ^ 19 * (2 ^ 22 * 127 ^ 40 * 7 ^ 36 * 3 ^ 56) ≤
                225 ^ 120 * 361 ^ 40 * 2 ^ 31 := by norm_num
            have h2 := Nat.pow_le_pow_left h1 13
            rw [mul_pow, ← pow_mul] at h2
            exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by decide)))
              (le_trans h2 (Nat.le_mul_of_pos_right _ (by positivity))))
          (by
            have h1 : (2 ^ 23) ^ 30 * (2 ^ 22 * 127 ^ 40 * 7 ^ 36 * 3 ^ 56) ≤
                225 ^ 120 * 361 ^ 40 * 2 ^ 31 := by norm_num
            have h2 := Nat.pow_le_pow_left h1 8
            rw [mul_pow, ← pow_mul] at h2
            exact le_trans h2 (Nat.le_mul_of_pos_right _ (by positivity)))
      · by_cases hur : u = r
        · -- `u = r`: `q^2 * t * w₂ ∣ r^2 + r + 1` => `2 * q^2 * t * w₂ < 3 * r^2` => `40/68` (`10/17`)
          rw [hur] at hw₂_dvd_σu
          have hqtw_dvd : q ^ 2 * t * w₂ ∣ r ^ 2 + r + 1 :=
            (((hcop_qw2.pow_left 2).mul_left hcop_tw2).mul_dvd_of_dvd_of_dvd
              ((hcop_qt.pow_left 2).mul_dvd_of_dvd_of_dvd hq2_quad ht_dvd_r2) hw₂_dvd_σu)
          have h2qtw : 2 * q ^ 2 * t * w₂ < 3 * r ^ 2 := by
            have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd 2
            rw [sigma_one_prime_sq_s35 hr_p] at h1
            have h2 := Nat.le_of_dvd (by omega) hqtw_dvd
            calc 2 * q ^ 2 * t * w₂ = 2 * (q ^ 2 * t * w₂) := by ring
              _ ≤ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left 2 h2
              _ < 3 * r ^ 2 := h1
          have h68 : (225 ^ 34 * 361 ^ 22 * 2 ^ 27) * (radical n) ^ 68 <
              (2 ^ 6 * 127 ^ 22 * 3 ^ 40) * n ^ 40 := by
            have h225_34 := Nat.pow_le_pow_left h225 34
            have h361_22 := Nat.pow_le_pow_left h361 22
            have hH6 := Nat.pow_lt_pow_left hHw₂ (by decide : 6 ≠ 0)
            have hQ16 := Nat.pow_lt_pow_left h2qtw (by decide : 16 ≠ 0)
            have hT11 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 11 ≠ 0)
            have hR13 := Nat.pow_lt_pow_left hr2_3t3 (by decide : 13 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 34 * q ^ 44 * r ^ 32 * t ^ 39 * w₂ ^ 22) ?_
            calc (P.p ^ 34 * q ^ 44 * r ^ 32 * t ^ 39 * w₂ ^ 22) *
                  ((225 ^ 34 * 361 ^ 22 * 2 ^ 27) * (radical n) ^ 68)
                = ((225 * (radical n) ^ 2) ^ 34 * (361 * P.p) ^ 22) *
                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 6 * (2 * q ^ 2 * t * w₂) ^ 16) *
                    ((2 * t) ^ 11 * (r ^ 2) ^ 13)) := by ring
              _ ≤ ((P.p * n) ^ 34 * (127 * q ^ 2) ^ 22) *
                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 6 * (2 * q ^ 2 * t * w₂) ^ 16) *
                    ((2 * t) ^ 11 * (r ^ 2) ^ 13)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_34 h361_22)
              _ < ((P.p * n) ^ 34 * (127 * q ^ 2) ^ 22) *
                  (((2 * n) ^ 6 * (3 * r ^ 2) ^ 16) * ((3 * w₂ ^ 2) ^ 11 * (3 * t ^ 3) ^ 13)) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH6 hQ16)
                      (Nat.mul_lt_mul_of_lt_of_lt hT11 hR13)) (by positivity)
              _ = (P.p ^ 34 * q ^ 44 * r ^ 32 * t ^ 39 * w₂ ^ 22) *
                  ((2 ^ 6 * 127 ^ 22 * 3 ^ 40) * n ^ 40) := by ring
          exact close_C1_17_from_raw hn17 hperf.2 h68 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · by_cases hut : u = t
          · -- `u = t`: `2 * r * w₂ < 3 * t^2` and `t^2 < 3 * w₂^3` (Lemma C) => `25/42`
            rw [hut] at hw₂_dvd_σu
            have hrw2_dvd : r * w₂ ∣ t ^ 2 + t + 1 := hcop_rw2.mul_dvd_of_dvd_of_dvd hr_dvd_t2 hw₂_dvd_σu
            have h2rw2 : 2 * r * w₂ < 3 * t ^ 2 := by
              have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 ht_p ht_odd 2
              rw [sigma_one_prime_sq_s35 ht_p] at h1
              have h2 := Nat.le_of_dvd (by omega) hrw2_dvd
              calc 2 * r * w₂ = 2 * (r * w₂) := by ring
                _ ≤ 2 * (t ^ 2 + t + 1) := Nat.mul_le_mul_left 2 h2
                _ < 3 * t ^ 2 := h1
            have ⟨jw, hjw⟩ := ht_dvd_w2
            have ht2_3w3 : t ^ 2 < 3 * w₂ ^ 3 :=
              (phi3_mutual_reciprocity_bound hw₂_ge5 (by rw [mul_comm]; exact hjw) hw₂_dvd_σu).2
            have h42 : (225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42 <
                (2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 12) * n ^ 25 := by
              have h225_21 := Nat.pow_le_pow_left h225 21
              have h361_7 := Nat.pow_le_pow_left h361 7
              have hH4 := Nat.pow_lt_pow_left hHw₂ (by decide : 4 ≠ 0)
              have hB6 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 6 ≠ 0)
              have hE8 := Nat.pow_lt_pow_left h2rw2 (by decide : 8 ≠ 0)
              have hF4 := Nat.pow_lt_pow_left ht2_3w3 (by decide : 4 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w₂ ^ 12) ?_
              calc (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w₂ ^ 12) *
                    ((225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42)
                  = ((225 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 7) *
                    (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 4 * (P.p * q) ^ 6) *
                      ((2 * r * w₂) ^ 8 * (t ^ 2) ^ 4)) := by ring
                _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                    (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂) ^ 4 * (P.p * q) ^ 6) *
                      ((2 * r * w₂) ^ 8 * (t ^ 2) ^ 4)) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_21 h361_7)
                _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                    (((2 * n) ^ 4 * (7 * r ^ 2) ^ 6) * ((3 * t ^ 2) ^ 8 * (3 * w₂ ^ 3) ^ 4)) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hB6)
                        (Nat.mul_lt_mul_of_lt_of_lt hE8 hF4)) (by positivity)
                _ = (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w₂ ^ 12) *
                    ((2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 12) * n ^ 25) := by ring
            exact close_C1_17_from_raw hn17 hperf.2 h42 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · -- `u ∉ {q, r, t, w₂}`, `e_u = 1`: `2 * w₂ < 3 * u^2`; `u ∣ h => p ≤ 30000`, `u ∤ h => 25/42`
            have h2w2_3u2 : 2 * w₂ < 3 * u ^ 2 := by
              have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hu_p hu_odd 2
              rw [sigma_one_prime_sq_s35 hu_p] at h1
              exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw₂_dvd_σu)) h1
            by_cases hu_h : u ∣ P.s * P.v ^ 2
            · -- `u ∣ h`: `2 * r * w₂ * u ≤ p + 1` => `512^2 * 361^3 * p^9 < 729^2 * 6223^3 * (p+1)^8` => `p ≤ 30000`
              have hcop_ru : Nat.Coprime r u := (Nat.coprime_primes hr_p hu_p).mpr (Ne.symm hur)
              have hcop_w2u : Nat.Coprime w₂ u := (Nat.coprime_primes hw₂_p hu_p).mpr (Ne.symm hu_new2)
              have h2rwu : 2 * r * w₂ * u ≤ P.p + 1 := by
                have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
                  ((hcop_ru.mul_left hcop_w2u).mul_dvd_of_dvd_of_dvd (hcop_rw2.mul_dvd_of_dvd_of_dvd hr_h hw₂_h) hu_h)
                linarith
              have h8rw3 : 8 * r ^ 2 * w₂ ^ 3 < 3 * (P.p + 1) ^ 2 := by
                calc 8 * r ^ 2 * w₂ ^ 3 = (4 * r ^ 2 * w₂ ^ 2) * (2 * w₂) := by ring
                  _ < (4 * r ^ 2 * w₂ ^ 2) * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2w2_3u2 (by positivity)
                  _ = 3 * (2 * r * w₂ * u) ^ 2 := by ring
                  _ ≤ 3 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2rwu 2)
              have h512r6 : 512 * r ^ 6 < 729 * (P.p + 1) ^ 4 := by
                have hsq := Nat.pow_lt_pow_left h8rw3 (by decide : 2 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := w₂ ^ 6) ?_
                calc w₂ ^ 6 * (512 * r ^ 6) = (8 * r ^ 2) * (8 * r ^ 2 * w₂ ^ 3) ^ 2 := by ring
                  _ < (81 * w₂ ^ 6) * (3 * (P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h8r2_81w6 hsq
                  _ = w₂ ^ 6 * (729 * (P.p + 1) ^ 4) := by ring
              have hp9 : 512 ^ 2 * 361 ^ 3 * P.p ^ 9 < 729 ^ 2 * 6223 ^ 3 * (P.p + 1) ^ 8 := by
                have h2 := Nat.pow_lt_pow_left h512r6 (by decide : 2 ≠ 0)
                have h3 := Nat.pow_lt_pow_left h361p3 (by decide : 3 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := r ^ 12) ?_
                calc r ^ 12 * (512 ^ 2 * 361 ^ 3 * P.p ^ 9) = (512 * r ^ 6) ^ 2 * (361 * P.p ^ 3) ^ 3 := by ring
                  _ < (729 * (P.p + 1) ^ 4) ^ 2 * (6223 * r ^ 4) ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h2 h3
                  _ = r ^ 12 * (729 ^ 2 * 6223 ^ 3 * (P.p + 1) ^ 8) := by ring
              have hp30000 : P.p ≤ 30000 := by
                by_contra hgt
                have hp30001 : 30001 ≤ P.p := by omega
                have hp1_le : 30001 * (P.p + 1) ≤ 30002 * P.p := by omega
                have h8 : 30001 ^ 8 * (P.p + 1) ^ 8 ≤ 30002 ^ 8 * P.p ^ 8 := by
                  calc 30001 ^ 8 * (P.p + 1) ^ 8 = (30001 * (P.p + 1)) ^ 8 := by ring
                    _ ≤ (30002 * P.p) ^ 8 := Nat.pow_le_pow_left hp1_le 8
                    _ = 30002 ^ 8 * P.p ^ 8 := by ring
                have hmul : P.p ^ 8 * (512 ^ 2 * 361 ^ 3 * 30001 ^ 8 * P.p) <
                    P.p ^ 8 * (729 ^ 2 * 6223 ^ 3 * 30002 ^ 8) := by
                  calc P.p ^ 8 * (512 ^ 2 * 361 ^ 3 * 30001 ^ 8 * P.p)
                      = 30001 ^ 8 * (512 ^ 2 * 361 ^ 3 * P.p ^ 9) := by ring
                    _ < 30001 ^ 8 * (729 ^ 2 * 6223 ^ 3 * (P.p + 1) ^ 8) := Nat.mul_lt_mul_of_pos_left hp9 (by positivity)
                    _ = 729 ^ 2 * 6223 ^ 3 * (30001 ^ 8 * (P.p + 1) ^ 8) := by ring
                    _ ≤ 729 ^ 2 * 6223 ^ 3 * (30002 ^ 8 * P.p ^ 8) := Nat.mul_le_mul_left _ h8
                    _ = P.p ^ 8 * (729 ^ 2 * 6223 ^ 3 * 30002 ^ 8) := by ring
                have hlt := Nat.lt_of_mul_lt_mul_left hmul
                have hc : 729 ^ 2 * 6223 ^ 3 * 30002 ^ 8 ≤ 512 ^ 2 * 361 ^ 3 * 30001 ^ 8 * 30001 := by norm_num
                have hle : 512 ^ 2 * 361 ^ 3 * 30001 ^ 8 * 30001 ≤ 512 ^ 2 * 361 ^ 3 * 30001 ^ 8 * P.p :=
                  Nat.mul_le_mul_left _ hp30001
                omega
              exact small_p_30000_C1_17 hodd hperf P hn17 hp30000
            · -- `u ∤ h`: `P.p^2 * q^2 * r * t^2 * w₂ * u^2 < 2 * n` => `25/42`
              have hcop_qu : Nat.Coprime q u := (Nat.coprime_primes hq_p hu_p).mpr (Ne.symm huq)
              have hcop_ru : Nat.Coprime r u := (Nat.coprime_primes hr_p hu_p).mpr (Ne.symm hur)
              have hcop_tu : Nat.Coprime t u := (Nat.coprime_primes ht_p hu_p).mpr (Ne.symm hut)
              have hcop_w2u : Nat.Coprime w₂ u := (Nat.coprime_primes hw₂_p hu_p).mpr (Ne.symm hu_new2)
              have hqrtwu_dvd : q * r * t * w₂ * u ∣ P.m :=
                (((hcop_qu.mul_left hcop_ru).mul_left hcop_tu).mul_left hcop_w2u).mul_dvd_of_dvd_of_dvd
                  hqrtw2_dvd (Nat.dvd_of_mem_primeFactors hu_mem)
              set c₃ : ℕ := P.m / (q * r * t * w₂ * u)
              have hm_fac3 : P.m = q * r * t * w₂ * u * c₃ := (Nat.mul_div_cancel' hqrtwu_dvd).symm
              have hc₃_pos : 0 < c₃ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac3; omega
              have hUpos := hu_p.pos
              have hh_dvd3 : P.s * P.v ^ 2 ∣ r * w₂ * c₃ ^ 2 := by
                have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (u ^ 2 * (r ^ 2 * (w₂ ^ 2 * c₃ ^ 2)))) := by
                  have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (u ^ 2 * (r ^ 2 * (w₂ ^ 2 * c₃ ^ 2)))) := by rw [hm_fac3]; ring
                  rw [← this, hm2_eq]; exact dvd_mul_right _ _
                have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
                have h4 := ((hu_p.coprime_iff_not_dvd.mpr hu_h).symm.pow_right 2).dvd_of_dvd_mul_left h3
                have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h4 hr2_nh
                have h6 : P.s * P.v ^ 2 ∣ w₂ ^ 2 * (r * c₃ ^ 2) := by
                  rwa [show r * (w₂ ^ 2 * c₃ ^ 2) = w₂ ^ 2 * (r * c₃ ^ 2) by ring] at h5
                have h7 := dvd_prime_mul_of_dvd_prime_sq_mul_s35 hw₂_p h6 hw₂2_nh
                rwa [show w₂ * (r * c₃ ^ 2) = r * w₂ * c₃ ^ 2 by ring] at h7
              have hh_le3 := Nat.le_of_dvd (by positivity) hh_dvd3
              have hHu : P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2 < 2 * n := by
                calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2 = (P.p * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2) * P.p := by ring
                  _ < (P.p * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2) * (P.p + 1) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                  _ = 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                  _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2 * (r * w₂ * c₃ ^ 2) := Nat.mul_le_mul_left _ hh_le3
                  _ = 2 * (P.p * (q * r * t * w₂ * u * c₃) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac3, ← hn1]
              have h42 : (225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42 <
                  (2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 12) * n ^ 25 := by
                have h225_21 := Nat.pow_le_pow_left h225 21
                have h361_7 := Nat.pow_le_pow_left h361 7
                have hH4 := Nat.pow_lt_pow_left hHu (by decide : 4 ≠ 0)
                have hB6 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 6 ≠ 0)
                have hU4 := Nat.pow_lt_pow_left h2w2_3u2 (by decide : 4 ≠ 0)
                have hT4 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 4 ≠ 0)
                have hR4 := Nat.pow_lt_pow_left hr2_3t3 (by decide : 4 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8 * u ^ 8) ?_
                calc (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8 * u ^ 8) *
                      ((225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42)
                    = ((225 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 7) *
                      (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2) ^ 4 * (P.p * q) ^ 6) *
                        (((2 * w₂) ^ 4 * (2 * t) ^ 4) * (r ^ 2) ^ 4)) := by ring
                  _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                      (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ * u ^ 2) ^ 4 * (P.p * q) ^ 6) *
                        (((2 * w₂) ^ 4 * (2 * t) ^ 4) * (r ^ 2) ^ 4)) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_21 h361_7)
                  _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                      (((2 * n) ^ 4 * (7 * r ^ 2) ^ 6) * (((3 * u ^ 2) ^ 4 * (3 * w₂ ^ 2) ^ 4) * (3 * t ^ 3) ^ 4)) :=
                      Nat.mul_lt_mul_of_pos_left
                        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hB6)
                          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hU4 hT4) hR4)) (by positivity)
                  _ = (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8 * u ^ 8) *
                      ((2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 12) * n ^ 25) := by ring
              exact close_C1_17_from_raw hn17 hperf.2 h42 (by positivity)
                (by decide) (by decide) (by decide) (by decide)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- `w₂ ∤ h`: `P.p^2 * q^2 * r * t^2 * w₂^2 < 2 * n` => `25/42`
    have hh_dvd : P.s * P.v ^ 2 ∣ r * c₂ ^ 2 :=
      ((hw₂_p.coprime_iff_not_dvd.mpr hw₂_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_dvd_base
    have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
    have hHw₂ : P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2 < 2 * n := by
      calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2 = (P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2) * P.p := by ring
        _ < (P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2 * (r * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (P.p * (q * r * t * w₂ * c₂) ^ 2) := by ring
        _ = 2 * n := by rw [← hm_fac2, ← hn1]
    have h42 : (225 ^ 21 * 361 ^ 7 * 2 ^ 4) * (radical n) ^ 42 <
        (2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8) * n ^ 25 := by
      have h225_21 := Nat.pow_le_pow_left h225 21
      have h361_7 := Nat.pow_le_pow_left h361 7
      have hH4 := Nat.pow_lt_pow_left hHw₂ (by decide : 4 ≠ 0)
      have hB6 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 6 ≠ 0)
      have hR4 := Nat.pow_lt_pow_left hr2_3t3 (by decide : 4 ≠ 0)
      have hT4 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 4 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8) ?_
      calc (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8) *
            ((225 ^ 21 * 361 ^ 7 * 2 ^ 4) * (radical n) ^ 42)
          = ((225 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 7) *
            (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2) ^ 4 * (P.p * q) ^ 6) *
              ((r ^ 2) ^ 4 * (2 * t) ^ 4)) := by ring
        _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
            (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2) ^ 4 * (P.p * q) ^ 6) *
              ((r ^ 2) ^ 4 * (2 * t) ^ 4)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_21 h361_7)
        _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
            (((2 * n) ^ 4 * (7 * r ^ 2) ^ 6) * ((3 * t ^ 3) ^ 4 * (3 * w₂ ^ 2) ^ 4)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hB6)
                (Nat.mul_lt_mul_of_lt_of_lt hR4 hT4)) (by positivity)
        _ = (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 12 * w₂ ^ 8) *
            ((2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8) * n ^ 25) := by ring
    exact close_C1_17_from_raw hn17 hperf.2 h42 (by positivity)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **[Theorem 3 — Branch `C1 (r ∥ h)`, Sub-`73/122` (`43/72` under `10 ^ 17 ≤ n`)]**:
Every odd perfect number with `P.α = 1`, `q^2 ∣ r^2 + r + 1`, `e_r = 1`, and `r ∣ h` satisfies
`(radical n) ^ 18 < n ^ 11` unconditionally, and under `10 ^ 17 ≤ n` satisfies
`(radical n) ^ 72 < n ^ 43` together with all six amplified bounds. -/
private theorem odd_perfect_branch_C1_r_dvd_h_full
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_dvd_h : r ∣ P.s * P.v ^ 2) :
    (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → (radical n) ^ 62 < n ^ 37 ∧
      10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have _ := hf1
  have hn_no17 := n_ge_five_mul_6435_sq_s35 hodd hperf P
  by_cases hp223 : P.p ≤ 223
  · have h := close_H2b_from_raw hn_no17 hperf.2 (small_p_223_raw hodd hperf P hp223) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.2.1, fun hn17 ↦ ⟨h.1, h.2.2 hn17⟩⟩
  push Not at hp223
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have h225 := radical_sq_le_225_s35 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hp_dvd_σq
  have hp_mod3 : P.p % 3 = 1 := by
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have h0 : P.p % 3 ≠ 0 := fun h ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
    have h2 : P.p % 3 ≠ 2 := fun h ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 P.hp_prime h q hp_dvd_quad
    omega
  have hq_ne3 : q ≠ 3 := by intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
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
    rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
    · exact absurd h13 hq_ne13
    · exact h
  obtain ⟨h3q2_le, h3q2_lt⟩ := three_mul_sq_le_quad_of_sq_dvd_s35 hr_odd hr3 hq2_quad
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_s35 hodd P hα1 hq_mem he1 hp_dvd_σq h
  have h4p_lt_r2 : 4 * P.p < r ^ 2 := by
    have h1 : 3 * 361 * P.p < 2 * 127 * r ^ 2 := by
      calc 3 * 361 * P.p = 3 * (361 * P.p) := by ring
        _ ≤ 3 * (127 * q ^ 2) := Nat.mul_le_mul_left 3 h361
        _ = 127 * (3 * q ^ 2) := by ring
        _ < 127 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
        _ = 2 * 127 * r ^ 2 := by ring
    omega
  have hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2) := fun h2 ↦ by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) h2; omega
  have ⟨k, hk⟩ := hp_dvd_quad
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
  have hk3 : 3 ≤ k := by
    have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
    have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
    exact Nat.le_of_mul_le_mul_right this P.hp_prime.pos
  have ⟨j, hj⟩ := hq2_quad
  have hj_eq : r ^ 2 + r + 1 = j * q ^ 2 := by rw [mul_comm]; exact hj
  have hj3 : 3 ≤ j := by
    have : 3 * q ^ 2 ≤ j * q ^ 2 := by rw [← hj_eq]; exact h3q2_le
    exact Nat.le_of_mul_le_mul_right this (pow_pos hq_p.pos 2)
  have hr_2h : 2 * r ∣ P.p + 1 := by rw [hp1]; exact mul_dvd_mul_left 2 hr_dvd_h
  have hpq_7r2 : P.p * q < 7 * r ^ 2 :=
    c1_square_preimage_pq_lt_seven_mul_sq hq19 hk3 hj3 hk_eq hj_eq hr_2h
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
  have h361p3 : 361 * P.p ^ 3 < 6223 * r ^ 4 := by
    have hsq : P.p ^ 2 * q ^ 2 < 49 * r ^ 4 := by
      calc P.p ^ 2 * q ^ 2 = (P.p * q) ^ 2 := by ring
        _ < (7 * r ^ 2) ^ 2 := Nat.pow_lt_pow_left hpq_7r2 (by decide)
        _ = 49 * r ^ 4 := by ring
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 2) ?_
    calc q ^ 2 * (361 * P.p ^ 3) = (361 * P.p) * (P.p ^ 2 * q ^ 2) := by ring
      _ ≤ (127 * q ^ 2) * (P.p ^ 2 * q ^ 2) := Nat.mul_le_mul_right _ h361
      _ < (127 * q ^ 2) * (49 * r ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = q ^ 2 * (6223 * r ^ 4) := by ring
  obtain ⟨t, ht_mem, ht_ner, hr_dvd_σt⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_s35 P hα1 hr_mem hr_dvd_h hr2_nh
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have hr33 : 33 ≤ r := by
    have h1083 : 1083 ≤ r ^ 2 + r + 1 := by
      calc 1083 = 3 * 19 ^ 2 := by norm_num
        _ ≤ 3 * q ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq19 2)
        _ ≤ r ^ 2 + r + 1 := h3q2_le
    nlinarith only [h1083]
  by_cases ht_eq_q : t = q
  · exfalso
    rw [ht_eq_q, he1, mul_one, sigma_one_prime_sq_s35 hq_p] at hr_dvd_σt
    have hr_nep : r ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr_mem)
    have hpr_le : P.p * r ≤ q ^ 2 + q + 1 :=
      Nat.le_of_dvd (by omega)
        (((Nat.coprime_primes P.hp_prime hr_p).mpr hr_nep.symm).mul_dvd_of_dvd_of_dvd ⟨k, hk⟩ hr_dvd_σt)
    have h2r_le : 2 * r ≤ P.p + 1 := Nat.le_of_dvd (Nat.succ_pos P.p) hr_2h
    nlinarith only [hpr_le, h2r_le, h3q2_lt, hq19, hr33]
  · have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
    have hqr_dvd : q * r ∣ P.m :=
      hcop_qr.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
    set c₀ : ℕ := P.m / (q * r)
    have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd).symm
    have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
    have het_pos : 1 ≤ P.m.factorization t :=
      (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
    by_cases het2 : 2 ≤ P.m.factorization t
    · -- `2 ≤ e_t`: `54 * r < K^4` => `7/12` (exact `K` cancellation!)
      have h54r : 54 * r < K ^ 4 := uniform_fiftyfour_lt_K_pow4_s35 hodd hperf P ht_mem het2 hr_dvd_σt
      have hh_dvd : P.s * P.v ^ 2 ∣ r * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
        exact dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h2 hr2_nh
      have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
      have hH : P.p ^ 2 * q ^ 2 * r < 2 * n := by
        calc P.p ^ 2 * q ^ 2 * r = (P.p * q ^ 2 * r) * P.p := by ring
          _ < (P.p * q ^ 2 * r) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * q ^ 2 * r * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * P.p * q ^ 2 * r * (r * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (P.p * (q * r * c₀) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have hKpos : 0 < K := by omega
      have h12 : (361 ^ 2 * 54 ^ 3) * (radical n) ^ 12 < (2 * 127 ^ 2 * 7 ^ 2) * n ^ 7 := by
        have hK6 : (K ^ 2 * (radical n) ^ 2) ^ 6 = (P.p * n) ^ 6 := congrArg (· ^ 6) hK2_eq
        have h361_2 := Nat.pow_le_pow_left h361 2
        have hB2 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 2 ≠ 0)
        have h54_3 := Nat.pow_lt_pow_left h54r (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 6 * q ^ 4 * r ^ 4 * K ^ 12) ?_
        calc (P.p ^ 6 * q ^ 4 * r ^ 4 * K ^ 12) * ((361 ^ 2 * 54 ^ 3) * (radical n) ^ 12)
            = ((K ^ 2 * (radical n) ^ 2) ^ 6 * (361 * P.p) ^ 2) *
              ((P.p ^ 2 * q ^ 2 * r) * (P.p * q) ^ 2 * (54 * r) ^ 3) := by ring
          _ ≤ ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 2) *
              ((P.p ^ 2 * q ^ 2 * r) * (P.p * q) ^ 2 * (54 * r) ^ 3) := by
              rw [hK6]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h361_2)
          _ < ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 2) *
              ((2 * n) * (7 * r ^ 2) ^ 2 * (K ^ 4) ^ 3) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH hB2) h54_3) (by positivity)
          _ = (P.p ^ 6 * q ^ 4 * r ^ 4 * K ^ 12) * ((2 * 127 ^ 2 * 7 ^ 2) * n ^ 7) := by ring
      have h := close_H2b_from_raw hn_no17 hperf.2 h12 (by positivity)
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨h.2.1, fun hn17 ↦ ⟨h.1, h.2.2 hn17⟩⟩
    · -- `e_t = 1`: `r ∣ t^2 + t + 1`, `7 ≤ t`, `t ∣ h` impossible, `t ∤ h` => split `(i)–(vi)`
      have het1 : P.m.factorization t = 1 := by omega
      have hr_dvd_t2 : r ∣ t ^ 2 + t + 1 := by
        rwa [het1, mul_one, sigma_one_prime_sq_s35 ht_p] at hr_dvd_σt
      have hr_le_t2 : r ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hr_dvd_t2
      have ht7 : 7 ≤ t := by
        have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
        by_contra hlt
        have : t = 3 ∨ t = 5 := by have := Nat.odd_iff.mp ht_odd; omega
        rcases this with rfl | rfl <;> omega
      by_cases ht_h : t ∣ P.s * P.v ^ 2
      · exfalso
        have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
        have h2rt : 2 * r * t ≤ P.p + 1 := by
          have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
            (hcop_rt.mul_dvd_of_dvd_of_dvd hr_dvd_h ht_h)
          linarith
        have h49r : 49 * r ≤ 57 * t ^ 2 := by
          have hid : 49 * (t ^ 2 + t + 1) + (t - 7) * (8 * t + 7) = 57 * t ^ 2 := by zify [ht7]; ring
          omega
        have h196r3 : 196 * r ^ 3 ≤ 57 * (P.p + 1) ^ 2 := by
          calc 196 * r ^ 3 = (4 * r ^ 2) * (49 * r) := by ring
            _ ≤ (4 * r ^ 2) * (57 * t ^ 2) := Nat.mul_le_mul_left _ h49r
            _ = 57 * (2 * r * t) ^ 2 := by ring
            _ ≤ 57 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 57 (Nat.pow_le_pow_left h2rt 2)
        have hp9_lt : 196 ^ 4 * 361 ^ 3 * P.p ^ 9 < 57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8 := by
          have h3 := Nat.pow_lt_pow_left h361p3 (by decide : 3 ≠ 0)
          have h4 := Nat.pow_le_pow_left h196r3 4
          refine Nat.lt_of_mul_lt_mul_left (a := r ^ 12) ?_
          calc r ^ 12 * (196 ^ 4 * 361 ^ 3 * P.p ^ 9) = (196 * r ^ 3) ^ 4 * (361 * P.p ^ 3) ^ 3 := by ring
            _ ≤ (57 * (P.p + 1) ^ 2) ^ 4 * (361 * P.p ^ 3) ^ 3 := Nat.mul_le_mul_right _ h4
            _ < (57 * (P.p + 1) ^ 2) ^ 4 * (6223 * r ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
            _ = r ^ 12 * (57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8) := by ring
        have hp224 : 224 ≤ P.p := by omega
        have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
        have h8 : 224 ^ 8 * (P.p + 1) ^ 8 ≤ 225 ^ 8 * P.p ^ 8 := by
          calc 224 ^ 8 * (P.p + 1) ^ 8 = (224 * (P.p + 1)) ^ 8 := by ring
            _ ≤ (225 * P.p) ^ 8 := Nat.pow_le_pow_left hp1_le 8
            _ = 225 ^ 8 * P.p ^ 8 := by ring
        have hcontra : 196 ^ 4 * 361 ^ 3 * 224 ^ 8 * P.p < 57 ^ 4 * 6223 ^ 3 * 225 ^ 8 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8) ?_
          calc P.p ^ 8 * (196 ^ 4 * 361 ^ 3 * 224 ^ 8 * P.p)
              = 224 ^ 8 * (196 ^ 4 * 361 ^ 3 * P.p ^ 9) := by ring
            _ < 224 ^ 8 * (57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8) := Nat.mul_lt_mul_of_pos_left hp9_lt (by positivity)
            _ = 57 ^ 4 * 6223 ^ 3 * (224 ^ 8 * (P.p + 1) ^ 8) := by ring
            _ ≤ 57 ^ 4 * 6223 ^ 3 * (225 ^ 8 * P.p ^ 8) := Nat.mul_le_mul_left _ h8
            _ = P.p ^ 8 * (57 ^ 4 * 6223 ^ 3 * 225 ^ 8) := by ring
        have hc : 57 ^ 4 * 6223 ^ 3 * 225 ^ 8 ≤ 196 ^ 4 * 361 ^ 3 * 224 ^ 8 * 224 := by norm_num
        have hle : 196 ^ 4 * 361 ^ 3 * 224 ^ 8 * 224 ≤ 196 ^ 4 * 361 ^ 3 * 224 ^ 8 * P.p :=
          Nat.mul_le_mul_left _ hp224
        omega
      · -- `t ∤ h`: first prove `(radical n) ^ 18 < n ^ 11` unconditionally, then assume `10^17 ≤ n`!
        have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr (Ne.symm ht_eq_q)
        have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
        have hqrt_dvd : q * r * t ∣ P.m :=
          (hcop_qt.mul_left hcop_rt).mul_dvd_of_dvd_of_dvd hqr_dvd (Nat.dvd_of_mem_primeFactors ht_mem)
        set c₁ : ℕ := P.m / (q * r * t)
        have hm_fac1 : P.m = q * r * t * c₁ := (Nat.mul_div_cancel' hqrt_dvd).symm
        have hc₁_pos : 0 < c₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac1; omega
        have hh_dvd : P.s * P.v ^ 2 ∣ r * c₁ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (r ^ 2 * c₁ ^ 2)) := by
            have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (r ^ 2 * c₁ ^ 2)) := by rw [hm_fac1]; ring
            rw [← this, hm2_eq]; exact dvd_mul_right _ _
          have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
          have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
          exact dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h3 hr2_nh
        have hh_le := Nat.le_of_dvd (by positivity) hh_dvd
        have hTpos := ht_p.pos
        have hH : P.p ^ 2 * q ^ 2 * r * t ^ 2 < 2 * n := by
          calc P.p ^ 2 * q ^ 2 * r * t ^ 2 = (P.p * q ^ 2 * r * t ^ 2) * P.p := by ring
            _ < (P.p * q ^ 2 * r * t ^ 2) * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * P.p * q ^ 2 * r * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * (r * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (P.p * (q * r * t * c₁) ^ 2) := by ring
            _ = 2 * n := by rw [← hm_fac1, ← hn1]
        have h2r_3t2 : 2 * r < 3 * t ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_s35 ht_p]; exact hr_le_t2))
            (two_mul_sigma_prime_pow_lt_three_mul_s35 ht_p ht_odd 2)
        have h18_no17 : (radical n) ^ 18 < n ^ 11 := by
          have hp9 : 361 ^ 3 * P.p ^ 9 < 127 ^ 3 * 441 * n ^ 2 := by
            have h361_3 := Nat.pow_le_pow_left h361 3
            have hpq_2 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 2 ≠ 0)
            have h2r_2 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 2 ≠ 0)
            have hH_2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := 4 * q ^ 6 * r ^ 4 * t ^ 4) ?_
            calc (4 * q ^ 6 * r ^ 4 * t ^ 4) * (361 ^ 3 * P.p ^ 9)
                = (361 * P.p) ^ 3 * ((P.p * q) ^ 2 * (2 * r) ^ 2 * (P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2) := by ring
              _ ≤ (127 * q ^ 2) ^ 3 * ((P.p * q) ^ 2 * (2 * r) ^ 2 * (P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2) :=
                  Nat.mul_le_mul_right _ h361_3
              _ < (127 * q ^ 2) ^ 3 * ((7 * r ^ 2) ^ 2 * (3 * t ^ 2) ^ 2 * (2 * n) ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hpq_2 h2r_2) hH_2) (by positivity)
              _ = (4 * q ^ 6 * r ^ 4 * t ^ 4) * (127 ^ 3 * 441 * n ^ 2) := by ring
          have h18 : (225 ^ 9 * 361 ^ 3) * (radical n) ^ 18 < (127 ^ 3 * 441) * n ^ 11 := by
            have h9 := Nat.pow_le_pow_left h225 9
            calc (225 ^ 9 * 361 ^ 3) * (radical n) ^ 18 = 361 ^ 3 * (225 * (radical n) ^ 2) ^ 9 := by ring
              _ ≤ 361 ^ 3 * (P.p * n) ^ 9 := Nat.mul_le_mul_left _ h9
              _ = (361 ^ 3 * P.p ^ 9) * n ^ 9 := by ring
              _ < (127 ^ 3 * 441 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
              _ = (127 ^ 3 * 441) * n ^ 11 := by ring
          have hc : 127 ^ 3 * 441 ≤ 225 ^ 9 * 361 ^ 3 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h18)
        refine ⟨h18_no17, fun hn17 ↦ ?_⟩
        -- Now prove `t^2 ∣ ∏ w ∈ P.m.primeFactors.erase t, σ 1 (w ^ (2 * e_w))`
        have ht2_rest : t ^ 2 ∣ ∏ w ∈ P.m.primeFactors.erase t, σ 1 (w ^ (2 * P.m.factorization w)) := by
          have ht2_m2 : t ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors ht_mem) 2
          rw [hm2_eq] at ht2_m2
          have ht2_ind : t ^ 2 ∣ P.index :=
            ((ht_p.coprime_iff_not_dvd.mpr ht_h).pow_left 2).dvd_of_dvd_mul_left ht2_m2
          have ht2_σm : t ^ 2 ∣ σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact dvd_mul_of_dvd_right ht2_ind P.p
          have hsplit : σ 1 (P.m ^ 2) = σ 1 (t ^ (2 * P.m.factorization t)) *
              ∏ w ∈ P.m.primeFactors.erase t, σ 1 (w ^ (2 * P.m.factorization w)) := by
            rw [sigma_m_prod_s35 P, ← Finset.mul_prod_erase _ _ ht_mem]
          exact ((coprime_prime_sigma_one_prime_pow ht_p _).pow_left 2).dvd_of_dvd_mul_left (hsplit ▸ ht2_σm)
        -- Reusable handler (i): `∃ w ∈ P.m.primeFactors, 2 ≤ e_w ∧ t ∣ σ(w^(2*e_w))` => `85/144`
        have hcase_i : ∀ w ∈ P.m.primeFactors, 2 ≤ P.m.factorization w →
            t ∣ σ 1 (w ^ (2 * P.m.factorization w)) →
            (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
            2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
            10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
            8000000 * (radical n) ^ 8 < n ^ 5 := by
          intro w hw_mem hew2 ht_w
          have h54t : 54 * t < K ^ 4 := uniform_fiftyfour_lt_K_pow4_s35 hodd hperf P hw_mem hew2 ht_w
          have hKpos : 0 < K := by omega
          have h144 : (361 ^ 24 * 2 ^ 31 * 54 ^ 36) * (radical n) ^ 144 <
              (2 ^ 13 * 127 ^ 24 * 7 ^ 22 * 3 ^ 31) * n ^ 85 := by
            have hK72 : (K ^ 2 * (radical n) ^ 2) ^ 72 = (P.p * n) ^ 72 := congrArg (· ^ 72) hK2_eq
            have h361_24 := Nat.pow_le_pow_left h361 24
            have hH13 := Nat.pow_lt_pow_left hH (by decide : 13 ≠ 0)
            have hB22 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 22 ≠ 0)
            have h2r_31 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 31 ≠ 0)
            have h54_36 := Nat.pow_lt_pow_left h54t (by decide : 36 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 72 * q ^ 48 * r ^ 44 * t ^ 62 * K ^ 144) ?_
            calc (P.p ^ 72 * q ^ 48 * r ^ 44 * t ^ 62 * K ^ 144) *
                  ((361 ^ 24 * 2 ^ 31 * 54 ^ 36) * (radical n) ^ 144)
                = ((K ^ 2 * (radical n) ^ 2) ^ 72 * (361 * P.p) ^ 24) *
                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 13 * (P.p * q) ^ 22) *
                    ((2 * r) ^ 31 * (54 * t) ^ 36)) := by ring
              _ ≤ ((P.p * n) ^ 72 * (127 * q ^ 2) ^ 24) *
                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 13 * (P.p * q) ^ 22) *
                    ((2 * r) ^ 31 * (54 * t) ^ 36)) := by
                  rw [hK72]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h361_24)
              _ < ((P.p * n) ^ 72 * (127 * q ^ 2) ^ 24) *
                  (((2 * n) ^ 13 * (7 * r ^ 2) ^ 22) * ((3 * t ^ 2) ^ 31 * (K ^ 4) ^ 36)) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH13 hB22)
                      (Nat.mul_lt_mul_of_lt_of_lt h2r_31 h54_36)) (by positivity)
              _ = (P.p ^ 72 * q ^ 48 * r ^ 44 * t ^ 62 * K ^ 144) *
                  ((2 ^ 13 * 127 ^ 24 * 7 ^ 22 * 3 ^ 31) * n ^ 85) := by ring
          exact close_C1_17_from_raw hn17 hperf.2 h144 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        -- Reusable handler (ii-sq): `t^2 ∣ q^2 + q + 1` => `7/12`
        have hcase_ii_sq : t ^ 2 ∣ q ^ 2 + q + 1 →
            (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
            2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
            10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
            8000000 * (radical n) ^ 8 < n ^ 5 := by
          intro ht2_q
          have h3_quad : 3 ∣ q ^ 2 + q + 1 := by
            simpa only [sigma_one_prime_sq_s35 hq_p] using three_dvd_sigma_sq_of_mod_three_eq_one_s35 hq_p hq1
          have ht_nep : t ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ ht_mem)
          have hp_ne3 : P.p ≠ 3 := by omega
          have ht_ne3 : t ≠ 3 := by omega
          have h3pt2 : 3 * P.p * t ^ 2 ≤ q ^ 2 + q + 1 :=
            Nat.le_of_dvd (by omega)
              (((((Nat.coprime_primes Nat.prime_three ht_p).mpr ht_ne3.symm).mul_left
                ((Nat.coprime_primes P.hp_prime ht_p).mpr ht_nep.symm)).pow_right 2).mul_dvd_of_dvd_of_dvd
                (((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd
                  h3_quad hp_dvd_quad) ht2_q)
          have h361pt2 : 361 * P.p * t ^ 2 ≤ 127 * q ^ 2 := by
            have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
              have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
              omega
            have h1 : 3 * (361 * P.p * t ^ 2) ≤ 3 * (127 * q ^ 2) := by
              calc 3 * (361 * P.p * t ^ 2) = 361 * (3 * P.p * t ^ 2) := by ring
                _ ≤ 361 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 361 h3pt2
                _ ≤ 381 * q ^ 2 := hq_quad
                _ = 3 * (127 * q ^ 2) := by ring
            omega
          have h12 : (225 ^ 6 * 361 ^ 2 * 2 ^ 3) * (radical n) ^ 12 <
              (2 * 127 ^ 2 * 7 ^ 2 * 3 ^ 3) * n ^ 7 := by
            have h225_6 := Nat.pow_le_pow_left h225 6
            have h361_2 := Nat.pow_le_pow_left h361pt2 2
            have hB2 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 2 ≠ 0)
            have h2r_3 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 3 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 6 * q ^ 4 * r ^ 4 * t ^ 6) ?_
            calc (P.p ^ 6 * q ^ 4 * r ^ 4 * t ^ 6) *
                  ((225 ^ 6 * 361 ^ 2 * 2 ^ 3) * (radical n) ^ 12)
                = ((225 * (radical n) ^ 2) ^ 6 * (361 * P.p * t ^ 2) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r * t ^ 2) * (P.p * q) ^ 2 * (2 * r) ^ 3) := by ring
              _ ≤ ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 2) *
                  ((P.p ^ 2 * q ^ 2 * r * t ^ 2) * (P.p * q) ^ 2 * (2 * r) ^ 3) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_6 h361_2)
              _ < ((P.p * n) ^ 6 * (127 * q ^ 2) ^ 2) *
                  ((2 * n) * (7 * r ^ 2) ^ 2 * (3 * t ^ 2) ^ 3) :=
                  Nat.mul_lt_mul_of_pos_left
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH hB2) h2r_3) (by positivity)
              _ = (P.p ^ 6 * q ^ 4 * r ^ 4 * t ^ 6) *
                  ((2 * 127 ^ 2 * 7 ^ 2 * 3 ^ 3) * n ^ 7) := by ring
          exact close_C1_17_from_raw hn17 hperf.2 h12 (by positivity)
            (by decide) (by decide) (by decide) (by decide)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        -- Reusable handler (ii-other): `t ∣ q^2 + q + 1` and `t ∣ w₂^2 + w₂ + 1` (`w₂ ≠ q, t`, `e_{w₂} = 1`)
        have hcase_ii_other : ∀ w₂ ∈ P.m.primeFactors, w₂ ≠ q → w₂ ≠ t →
            t ∣ q ^ 2 + q + 1 → t ∣ w₂ ^ 2 + w₂ + 1 →
            (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
            2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
            10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
            8000000 * (radical n) ^ 8 < n ^ 5 := by
          intro w₂ hw2_mem hw2q hw2t ht_q ht_w2
          have h3_quad : 3 ∣ q ^ 2 + q + 1 := by
            simpa only [sigma_one_prime_sq_s35 hq_p] using three_dvd_sigma_sq_of_mod_three_eq_one_s35 hq_p hq1
          have ht_nep : t ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ ht_mem)
          have hp_ne3 : P.p ≠ 3 := by omega
          have ht_ne3 : t ≠ 3 := by omega
          have h3pt : 3 * P.p * t ≤ q ^ 2 + q + 1 :=
            Nat.le_of_dvd (by omega)
              ((((Nat.coprime_primes Nat.prime_three ht_p).mpr ht_ne3.symm).mul_left
                ((Nat.coprime_primes P.hp_prime ht_p).mpr ht_nep.symm)).mul_dvd_of_dvd_of_dvd
                (((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd
                  h3_quad hp_dvd_quad) ht_q)
          have h361pt : 361 * P.p * t ≤ 127 * q ^ 2 := by
            have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
              have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
              omega
            have h1 : 3 * (361 * P.p * t) ≤ 3 * (127 * q ^ 2) := by
              calc 3 * (361 * P.p * t) = 361 * (3 * P.p * t) := by ring
                _ ≤ 361 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 361 h3pt
                _ ≤ 381 * q ^ 2 := hq_quad
                _ = 3 * (127 * q ^ 2) := by ring
            omega
          by_cases hw2r : w₂ = r
          · -- `w₂ = r`: `q^2 * t ∣ r^2 + r + 1` ⇒ `2 * q^2 * t < 3 * r^2` ⇒ `13/22`
            rw [hw2r] at ht_w2
            have hq2t_dvd : q ^ 2 * t ∣ r ^ 2 + r + 1 :=
              (hcop_qt.pow_left 2).mul_dvd_of_dvd_of_dvd hq2_quad ht_w2
            have h2q2t : 2 * q ^ 2 * t < 3 * r ^ 2 := by
              have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hr_p hr_odd 2
              rw [sigma_one_prime_sq_s35 hr_p] at h1
              have h2 := Nat.le_of_dvd (by positivity) hq2t_dvd
              nlinarith only [h1, h2]
            have h22 : (225 ^ 11 * 361 ^ 7 * 2 ^ 13) * (radical n) ^ 22 <
                (2 ^ 2 * 127 ^ 7 * 3 ^ 13) * n ^ 13 := by
              have h225_11 := Nat.pow_le_pow_left h225 11
              have h361_7 := Nat.pow_le_pow_left h361pt 7
              have hH2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
              have h2r_8 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 8 ≠ 0)
              have h2q2t_5 := Nat.pow_lt_pow_left h2q2t (by decide : 5 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 11 * q ^ 14 * r ^ 10 * t ^ 16) ?_
              calc (P.p ^ 11 * q ^ 14 * r ^ 10 * t ^ 16) *
                    ((225 ^ 11 * 361 ^ 7 * 2 ^ 13) * (radical n) ^ 22)
                  = ((225 * (radical n) ^ 2) ^ 11 * (361 * P.p * t) ^ 7) *
                    ((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2 * (2 * r) ^ 8 * (2 * q ^ 2 * t) ^ 5) := by ring
                _ ≤ ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 7) *
                    ((P.p ^ 2 * q ^ 2 * r * t ^ 2) ^ 2 * (2 * r) ^ 8 * (2 * q ^ 2 * t) ^ 5) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_11 h361_7)
                _ < ((P.p * n) ^ 11 * (127 * q ^ 2) ^ 7) *
                    ((2 * n) ^ 2 * (3 * t ^ 2) ^ 8 * (3 * r ^ 2) ^ 5) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH2 h2r_8) h2q2t_5) (by positivity)
                _ = (P.p ^ 11 * q ^ 14 * r ^ 10 * t ^ 16) *
                    ((2 ^ 2 * 127 ^ 7 * 3 ^ 13) * n ^ 13) := by ring
            exact close_C1_17_from_raw hn17 hperf.2 h22 (by positivity)
              (by decide) (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · -- `w₂ ∉ {q, r, t}`: `2 * t < 3 * w₂^2`
            have hw2_p : w₂.Prime := Nat.prime_of_mem_primeFactors hw2_mem
            have hw2_odd : Odd w₂ := odd_of_mem_m_primeFactors_oc hodd P hw2_mem
            have hW2pos := hw2_p.pos
            have h2t_3w2 : 2 * t < 3 * w₂ ^ 2 := by
              have h1 := two_mul_sigma_prime_pow_lt_three_mul_s35 hw2_p hw2_odd 2
              rw [sigma_one_prime_sq_s35 hw2_p] at h1
              have h2 := Nat.le_of_dvd (by positivity) ht_w2
              nlinarith only [h1, h2]
            by_cases hw2_h : w₂ ∣ P.s * P.v ^ 2
            · -- `w₂ ∣ h`: `448 * r * w₂ ≤ 225 * P.p` ⇒ `P.p ≤ 30000`
              have hcop_rw2 : Nat.Coprime r w₂ := (Nat.coprime_primes hr_p hw2_p).mpr (Ne.symm hw2r)
              have h2rw2 : 2 * r * w₂ ≤ P.p + 1 := by
                have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
                  (hcop_rw2.mul_dvd_of_dvd_of_dvd hr_dvd_h hw2_h)
                linarith
              have h448rw2 : 448 * r * w₂ ≤ 225 * P.p := by
                have hp224 : 224 ≤ P.p := by omega
                nlinarith only [h2rw2, hp224]
              have hp_lt : (361 ^ 5 * 2 ^ 13 * 448 ^ 14) * P.p <
                  127 ^ 5 * 7 ^ 10 * 3 ^ 13 * 225 ^ 14 := by
                have h361_5 := Nat.pow_le_pow_left h361pt 5
                have h448_14 := Nat.pow_le_pow_left h448rw2 14
                have hB10 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 10 ≠ 0)
                have h2r_6 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 6 ≠ 0)
                have h2t_7 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 7 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 14 * q ^ 10 * r ^ 20 * t ^ 12 * w₂ ^ 14) ?_
                calc (P.p ^ 14 * q ^ 10 * r ^ 20 * t ^ 12 * w₂ ^ 14) *
                      ((361 ^ 5 * 2 ^ 13 * 448 ^ 14) * P.p)
                    = ((361 * P.p * t) ^ 5 * (448 * r * w₂) ^ 14) *
                      ((P.p * q) ^ 10 * (2 * r) ^ 6 * (2 * t) ^ 7) := by ring
                  _ ≤ ((127 * q ^ 2) ^ 5 * (225 * P.p) ^ 14) *
                      ((P.p * q) ^ 10 * (2 * r) ^ 6 * (2 * t) ^ 7) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul h361_5 h448_14)
                  _ < ((127 * q ^ 2) ^ 5 * (225 * P.p) ^ 14) *
                      ((7 * r ^ 2) ^ 10 * (3 * t ^ 2) ^ 6 * (3 * w₂ ^ 2) ^ 7) :=
                      Nat.mul_lt_mul_of_pos_left
                        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hB10 h2r_6) h2t_7) (by positivity)
                  _ = (P.p ^ 14 * q ^ 10 * r ^ 20 * t ^ 12 * w₂ ^ 14) *
                      (127 ^ 5 * 7 ^ 10 * 3 ^ 13 * 225 ^ 14) := by ring
              have hp30000 : P.p ≤ 30000 := by
                have hc : 127 ^ 5 * 7 ^ 10 * 3 ^ 13 * 225 ^ 14 ≤
                    (361 ^ 5 * 2 ^ 13 * 448 ^ 14) * 30000 := by norm_num
                by_contra hgt
                have hge : 30000 ≤ P.p := by omega
                have := Nat.mul_le_mul_left (361 ^ 5 * 2 ^ 13 * 448 ^ 14) hge
                omega
              exact small_p_30000_C1_17 hodd hperf P hn17 hp30000
            · -- `w₂ ∤ h`: `P.p^2 * q^2 * r * t^2 * w₂^2 < 2 * n` ⇒ `46/78` (`23/39`)
              have hcop_qw2 : Nat.Coprime q w₂ := (Nat.coprime_primes hq_p hw2_p).mpr (Ne.symm hw2q)
              have hcop_rw2 : Nat.Coprime r w₂ := (Nat.coprime_primes hr_p hw2_p).mpr (Ne.symm hw2r)
              have hcop_tw2 : Nat.Coprime t w₂ := (Nat.coprime_primes ht_p hw2_p).mpr (Ne.symm hw2t)
              have hqrtw2_dvd : q * r * t * w₂ ∣ P.m :=
                ((hcop_qw2.mul_left hcop_rw2).mul_left hcop_tw2).mul_dvd_of_dvd_of_dvd hqrt_dvd
                  (Nat.dvd_of_mem_primeFactors hw2_mem)
              set c₂ : ℕ := P.m / (q * r * t * w₂)
              have hm_fac2 : P.m = q * r * t * w₂ * c₂ := (Nat.mul_div_cancel' hqrtw2_dvd).symm
              have hc₂_pos : 0 < c₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac2; omega
              have hh_dvd2 : P.s * P.v ^ 2 ∣ r * c₂ ^ 2 := by
                have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (w₂ ^ 2 * (r ^ 2 * c₂ ^ 2))) := by
                  have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (w₂ ^ 2 * (r ^ 2 * c₂ ^ 2))) := by rw [hm_fac2]; ring
                  rw [← this, hm2_eq]; exact dvd_mul_right _ _
                have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                have h4 := ((hw2_p.coprime_iff_not_dvd.mpr hw2_h).symm.pow_right 2).dvd_of_dvd_mul_left h3
                exact dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h4 hr2_nh
              have hh_le2 := Nat.le_of_dvd (by positivity) hh_dvd2
              have hHw2 : P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2 < 2 * n := by
                calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2 = (P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2) * P.p := by ring
                  _ < (P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2) * (P.p + 1) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                  _ = 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                  _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * w₂ ^ 2 * (r * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le2
                  _ = 2 * (P.p * (q * r * t * w₂ * c₂) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac2, ← hn1]
              have h78 : (225 ^ 39 * 361 ^ 13 * 2 ^ 24) * (radical n) ^ 78 <
                  (2 ^ 7 * 127 ^ 13 * 7 ^ 12 * 3 ^ 24) * n ^ 46 := by
                have h225_39 := Nat.pow_le_pow_left h225 39
                have h361_13 := Nat.pow_le_pow_left h361pt 13
                have hH7 := Nat.pow_lt_pow_left hHw2 (by decide : 7 ≠ 0)
                have hB12 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 12 ≠ 0)
                have h2r_17 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 17 ≠ 0)
                have h2t_7 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 7 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 39 * q ^ 26 * r ^ 24 * t ^ 34 * w₂ ^ 14) ?_
                calc (P.p ^ 39 * q ^ 26 * r ^ 24 * t ^ 34 * w₂ ^ 14) *
                      ((225 ^ 39 * 361 ^ 13 * 2 ^ 24) * (radical n) ^ 78)
                    = ((225 * (radical n) ^ 2) ^ 39 * (361 * P.p * t) ^ 13) *
                      (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2) ^ 7 * (P.p * q) ^ 12) *
                        ((2 * r) ^ 17 * (2 * t) ^ 7)) := by ring
                  _ ≤ ((P.p * n) ^ 39 * (127 * q ^ 2) ^ 13) *
                      (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w₂ ^ 2) ^ 7 * (P.p * q) ^ 12) *
                        ((2 * r) ^ 17 * (2 * t) ^ 7)) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_39 h361_13)
                  _ < ((P.p * n) ^ 39 * (127 * q ^ 2) ^ 13) *
                      (((2 * n) ^ 7 * (7 * r ^ 2) ^ 12) * ((3 * t ^ 2) ^ 17 * (3 * w₂ ^ 2) ^ 7)) :=
                      Nat.mul_lt_mul_of_pos_left
                        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH7 hB12)
                          (Nat.mul_lt_mul_of_lt_of_lt h2r_17 h2t_7)) (by positivity)
                  _ = (P.p ^ 39 * q ^ 26 * r ^ 24 * t ^ 34 * w₂ ^ 14) *
                      ((2 ^ 7 * 127 ^ 13 * 7 ^ 12 * 3 ^ 24) * n ^ 46) := by ring
              have hDC : 2 ^ 7 * 127 ^ 13 * 7 ^ 12 * 3 ^ 24 ≤ 225 ^ 39 * 361 ^ 13 * 2 ^ 24 := by norm_num
              have hc62 : (2 ^ 7 * 127 ^ 13 * 7 ^ 12 * 3 ^ 24) ^ 62 ≤
                  (225 ^ 39 * 361 ^ 13 * 2 ^ 24) ^ 62 * (10 ^ 17) ^ (78 * 37 - 46 * 62) :=
                le_trans (Nat.pow_le_pow_left hDC 62) (Nat.le_mul_of_pos_right _ (by positivity))
              exact close_C1_17_from_raw hn17 hperf.2 h78 (by positivity)
                (by decide) (by decide) (by decide) (by decide)
                hc62 (by norm_num) (by norm_num) (by norm_num)
        -- Dispatch `prime_sq_dvd_finset_prod_s35` on `ht2_rest`
        rcases prime_sq_dvd_finset_prod_s35 _ _ ht_p ht2_rest with ⟨w, hw_er, ht2_σw⟩ | ⟨w₁, hw1_er, w₂, hw2_er, hw12, ht_σw1, ht_σw2⟩
        · have hw_net : w ≠ t := (Finset.mem_erase.mp hw_er).1
          have hw_mem : w ∈ P.m.primeFactors := (Finset.mem_erase.mp hw_er).2
          have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
          have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc hodd P hw_mem
          have hew_pos : 1 ≤ P.m.factorization w :=
            (hw_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_mem)
          by_cases hew2 : 2 ≤ P.m.factorization w
          · exact hcase_i w hw_mem hew2 (dvd_trans (dvd_pow_self t (by decide)) ht2_σw)
          · have hew1 : P.m.factorization w = 1 := by omega
            rw [hew1, mul_one, sigma_one_prime_sq_s35 hw_p] at ht2_σw
            by_cases hwq : w = q
            · rw [hwq] at ht2_σw; exact hcase_ii_sq ht2_σw
            · by_cases hwr : w = r
              · -- Subcase (iii): `t^2 ∣ r^2 + r + 1` => IMPOSSIBLE!
                exfalso
                rw [hwr] at ht2_σw
                have hqt2_dvd : (q * t) ^ 2 ∣ r ^ 2 + r + 1 := by
                  rw [mul_pow]; exact (hcop_qt.pow 2 2).mul_dvd_of_dvd_of_dvd hq2_quad ht2_σw
                have h3qt2 : 3 * (q * t) ^ 2 < 2 * r ^ 2 :=
                  (three_mul_sq_le_quad_of_sq_dvd_s35 hr_odd hr3 hqt2_dvd).2
                have h23t_r : 23 * t < r := by
                  have h1 : 1083 * t ^ 2 < 2 * r ^ 2 := by
                    calc 1083 * t ^ 2 = 3 * 19 ^ 2 * t ^ 2 := by norm_num
                      _ ≤ 3 * q ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq19 2))
                      _ = 3 * (q * t) ^ 2 := by ring
                      _ < 2 * r ^ 2 := h3qt2
                  nlinarith only [h1]
                obtain ⟨jt, hjt⟩ := hr_dvd_t2
                have hjt_pos : 1 ≤ jt := by
                  rcases Nat.eq_zero_or_pos jt with h0 | hp
                  · rw [h0, mul_zero] at hjt; omega
                  · exact hp
                have h49_t2 : 49 * (t ^ 2 + t + 1) ≤ 57 * t ^ 2 := by
                  have hid : 49 * (t ^ 2 + t + 1) + (t - 7) * (8 * t + 7) = 57 * t ^ 2 := by zify [ht7]; ring
                  omega
                have h19jt_t : 19 * jt < t := by
                  have hmul : (57 * t) * (19 * jt) < (57 * t) * t := by
                    have h1 : 49 * (jt * (23 * t)) < 49 * (t ^ 2 + t + 1) := by
                      rw [hjt]
                      exact Nat.mul_lt_mul_of_pos_left
                        (by rw [mul_comm r jt]; exact Nat.mul_lt_mul_of_pos_left h23t_r hjt_pos) (by decide)
                    calc (57 * t) * (19 * jt) = 1083 * jt * t := by ring
                      _ ≤ 1127 * jt * t := by nlinarith only [hjt_pos, hTpos]
                      _ = 49 * (jt * (23 * t)) := by ring
                      _ < 49 * (t ^ 2 + t + 1) := h1
                      _ ≤ 57 * t ^ 2 := h49_t2
                      _ = (57 * t) * t := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                have ht20 : 20 ≤ t := by omega
                have ht2_dvd_rem : t ^ 2 ∣ jt ^ 2 + jt + 1 + (jt + 2) * t := by
                  have hid : jt ^ 2 * (r ^ 2 + r + 1) =
                      t ^ 2 * (t ^ 2 + 2 * t + 3 + jt) + (jt ^ 2 + jt + 1 + (jt + 2) * t) := by
                    have h1 : jt ^ 2 * (r ^ 2 + r + 1) = (r * jt) ^ 2 + jt * (r * jt) + jt ^ 2 := by ring
                    rw [h1, ← hjt]; ring
                  exact (Nat.dvd_add_right (dvd_mul_right (t ^ 2) _)).mp
                    (hid ▸ dvd_mul_of_dvd_right ht2_σw (jt ^ 2))
                have ht2_le : t ^ 2 ≤ jt ^ 2 + jt + 1 + (jt + 2) * t := Nat.le_of_dvd (by positivity) ht2_dvd_rem
                have h361_lt : 361 * (jt ^ 2 + jt + 1 + (jt + 2) * t) < 361 * t ^ 2 := by
                  have h1 : (19 * jt) ^ 2 < t ^ 2 := Nat.pow_lt_pow_left h19jt_t (by decide)
                  have h2 : (19 * jt) * t < t ^ 2 := by
                    calc (19 * jt) * t < t * t := Nat.mul_lt_mul_of_pos_right h19jt_t hTpos
                      _ = t ^ 2 := (sq t).symm
                  have hexp : 361 * (jt ^ 2 + jt + 1 + (jt + 2) * t) =
                      (19 * jt) ^ 2 + 19 * (19 * jt) + 361 + 19 * ((19 * jt) * t) + 722 * t := by ring
                  nlinarith only [h1, h2, hexp, h19jt_t, ht20]
                omega
              · -- Subcase (iv): `t^2 ∣ w^2 + w + 1`, `w ∉ {q, r, t}`, `e_w = 1`
                have hw3 : 3 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
                have h3t2_w2 : 3 * t ^ 2 < 2 * w ^ 2 :=
                  (three_mul_sq_le_quad_of_sq_dvd_s35 hw_odd hw3 ht2_σw).2
                have hr_lt_w2 : r < w ^ 2 := by omega
                by_cases hw_h : w ∣ P.s * P.v ^ 2
                · exfalso
                  have hcop_rw : Nat.Coprime r w := (Nat.coprime_primes hr_p hw_p).mpr (Ne.symm hwr)
                  have h2rw : 2 * r * w ≤ P.p + 1 := by
                    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
                      (hcop_rw.mul_dvd_of_dvd_of_dvd hr_dvd_h hw_h)
                    linarith
                  have h4r3 : 4 * r ^ 3 < (P.p + 1) ^ 2 := by
                    calc 4 * r ^ 3 = (4 * r ^ 2) * r := by ring
                      _ < (4 * r ^ 2) * w ^ 2 := Nat.mul_lt_mul_of_pos_left hr_lt_w2 (by positivity)
                      _ = (2 * r * w) ^ 2 := by ring
                      _ ≤ (P.p + 1) ^ 2 := Nat.pow_le_pow_left h2rw 2
                  have hp9 : 256 * 361 ^ 3 * P.p ^ 9 < 6223 ^ 3 * (P.p + 1) ^ 8 := by
                    have h4 := Nat.pow_lt_pow_left h4r3 (by decide : 4 ≠ 0)
                    have h3 := Nat.pow_lt_pow_left h361p3 (by decide : 3 ≠ 0)
                    refine Nat.lt_of_mul_lt_mul_left (a := r ^ 12) ?_
                    calc r ^ 12 * (256 * 361 ^ 3 * P.p ^ 9) = (4 * r ^ 3) ^ 4 * (361 * P.p ^ 3) ^ 3 := by ring
                      _ < ((P.p + 1) ^ 2) ^ 4 * (6223 * r ^ 4) ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h4 h3
                      _ = r ^ 12 * (6223 ^ 3 * (P.p + 1) ^ 8) := by ring
                  have hp224 : 224 ≤ P.p := by omega
                  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
                  have h8 : 224 ^ 8 * (P.p + 1) ^ 8 ≤ 225 ^ 8 * P.p ^ 8 := by
                    calc 224 ^ 8 * (P.p + 1) ^ 8 = (224 * (P.p + 1)) ^ 8 := by ring
                      _ ≤ (225 * P.p) ^ 8 := Nat.pow_le_pow_left hp1_le 8
                      _ = 225 ^ 8 * P.p ^ 8 := by ring
                  have hmul : P.p ^ 8 * (256 * 361 ^ 3 * 224 ^ 8 * P.p) < P.p ^ 8 * (6223 ^ 3 * 225 ^ 8) := by
                    calc P.p ^ 8 * (256 * 361 ^ 3 * 224 ^ 8 * P.p) = 224 ^ 8 * (256 * 361 ^ 3 * P.p ^ 9) := by ring
                      _ < 224 ^ 8 * (6223 ^ 3 * (P.p + 1) ^ 8) := Nat.mul_lt_mul_of_pos_left hp9 (by positivity)
                      _ = 6223 ^ 3 * (224 ^ 8 * (P.p + 1) ^ 8) := by ring
                      _ ≤ 6223 ^ 3 * (225 ^ 8 * P.p ^ 8) := Nat.mul_le_mul_left _ h8
                      _ = P.p ^ 8 * (6223 ^ 3 * 225 ^ 8) := by ring
                  have hlt := Nat.lt_of_mul_lt_mul_left hmul
                  have hc : 6223 ^ 3 * 225 ^ 8 ≤ 256 * 361 ^ 3 * 224 ^ 8 * 224 := by norm_num
                  have hle : 256 * 361 ^ 3 * 224 ^ 8 * 224 ≤ 256 * 361 ^ 3 * 224 ^ 8 * P.p :=
                    Nat.mul_le_mul_left _ hp224
                  omega
                · -- `w ∤ h`: `P.p^2 * q^2 * r * t^2 * w^2 < 2 * n` => `25/42`
                  have hcop_qw : Nat.Coprime q w := (Nat.coprime_primes hq_p hw_p).mpr (Ne.symm hwq)
                  have hcop_rw : Nat.Coprime r w := (Nat.coprime_primes hr_p hw_p).mpr (Ne.symm hwr)
                  have hcop_tw : Nat.Coprime t w := (Nat.coprime_primes ht_p hw_p).mpr (Ne.symm hw_net)
                  have hqrtw_dvd : q * r * t * w ∣ P.m :=
                    ((hcop_qw.mul_left hcop_rw).mul_left hcop_tw).mul_dvd_of_dvd_of_dvd hqrt_dvd
                      (Nat.dvd_of_mem_primeFactors hw_mem)
                  set c₂ : ℕ := P.m / (q * r * t * w)
                  have hm_fac2 : P.m = q * r * t * w * c₂ := (Nat.mul_div_cancel' hqrtw_dvd).symm
                  have hc₂_pos : 0 < c₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac2; omega
                  have hWpos := hw_p.pos
                  have hh_dvd2 : P.s * P.v ^ 2 ∣ r * c₂ ^ 2 := by
                    have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (w ^ 2 * (r ^ 2 * c₂ ^ 2))) := by
                      have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (w ^ 2 * (r ^ 2 * c₂ ^ 2))) := by rw [hm_fac2]; ring
                      rw [← this, hm2_eq]; exact dvd_mul_right _ _
                    have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                    have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                    have h4 := ((hw_p.coprime_iff_not_dvd.mpr hw_h).symm.pow_right 2).dvd_of_dvd_mul_left h3
                    exact dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h4 hr2_nh
                  have hh_le2 := Nat.le_of_dvd (by positivity) hh_dvd2
                  have hHw : P.p ^ 2 * q ^ 2 * r * t ^ 2 * w ^ 2 < 2 * n := by
                    calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * w ^ 2 = (P.p * q ^ 2 * r * t ^ 2 * w ^ 2) * P.p := by ring
                      _ < (P.p * q ^ 2 * r * t ^ 2 * w ^ 2) * (P.p + 1) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                      _ = 2 * P.p * q ^ 2 * r * t ^ 2 * w ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                      _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * w ^ 2 * (r * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le2
                      _ = 2 * (P.p * (q * r * t * w * c₂) ^ 2) := by ring
                      _ = 2 * n := by rw [← hm_fac2, ← hn1]
                  have h42 : (225 ^ 21 * 361 ^ 7 * 2 ^ 8 * 3 ^ 4) * (radical n) ^ 42 <
                      (2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8 * 2 ^ 4) * n ^ 25 := by
                    have h225_21 := Nat.pow_le_pow_left h225 21
                    have h361_7 := Nat.pow_le_pow_left h361 7
                    have hH4 := Nat.pow_lt_pow_left hHw (by decide : 4 ≠ 0)
                    have hB6 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 6 ≠ 0)
                    have h2r_8 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 8 ≠ 0)
                    have h3t_4 := Nat.pow_lt_pow_left h3t2_w2 (by decide : 4 ≠ 0)
                    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w ^ 8) ?_
                    calc (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w ^ 8) *
                          ((225 ^ 21 * 361 ^ 7 * 2 ^ 8 * 3 ^ 4) * (radical n) ^ 42)
                        = ((225 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 7) *
                          (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w ^ 2) ^ 4 * (P.p * q) ^ 6) *
                            ((2 * r) ^ 8 * (3 * t ^ 2) ^ 4)) := by ring
                      _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                          (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * w ^ 2) ^ 4 * (P.p * q) ^ 6) *
                            ((2 * r) ^ 8 * (3 * t ^ 2) ^ 4)) :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_21 h361_7)
                      _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                          (((2 * n) ^ 4 * (7 * r ^ 2) ^ 6) * ((3 * t ^ 2) ^ 8 * (2 * w ^ 2) ^ 4)) :=
                          Nat.mul_lt_mul_of_pos_left
                            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hB6)
                              (Nat.mul_lt_mul_of_lt_of_lt h2r_8 h3t_4)) (by positivity)
                      _ = (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * w ^ 8) *
                          ((2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8 * 2 ^ 4) * n ^ 25) := by ring
                  exact close_C1_17_from_raw hn17 hperf.2 h42 (by positivity)
                    (by decide) (by decide) (by decide) (by decide)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · -- Two distinct primes `w₁ ≠ w₂` both `≠ t` with `t ∣ σ(w₁^(2*e₁))` and `t ∣ σ(w₂^(2*e₂))`
          have hw1_net : w₁ ≠ t := (Finset.mem_erase.mp hw1_er).1
          have hw1_mem : w₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hw1_er).2
          have hw2_net : w₂ ≠ t := (Finset.mem_erase.mp hw2_er).1
          have hw2_mem : w₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hw2_er).2
          have hw1_p : w₁.Prime := Nat.prime_of_mem_primeFactors hw1_mem
          have hw2_p : w₂.Prime := Nat.prime_of_mem_primeFactors hw2_mem
          have hew1_pos : 1 ≤ P.m.factorization w₁ :=
            (hw1_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw1_mem)
          have hew2_pos : 1 ≤ P.m.factorization w₂ :=
            (hw2_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw2_mem)
          by_cases hew1_2 : 2 ≤ P.m.factorization w₁
          · exact hcase_i w₁ hw1_mem hew1_2 ht_σw1
          · by_cases hew2_2 : 2 ≤ P.m.factorization w₂
            · exact hcase_i w₂ hw2_mem hew2_2 ht_σw2
            · have hew1_1 : P.m.factorization w₁ = 1 := by omega
              have hew2_1 : P.m.factorization w₂ = 1 := by omega
              rw [hew1_1, mul_one, sigma_one_prime_sq_s35 hw1_p] at ht_σw1
              rw [hew2_1, mul_one, sigma_one_prime_sq_s35 hw2_p] at ht_σw2
              by_cases hw1q : w₁ = q
              · rw [hw1q] at ht_σw1
                exact hcase_ii_other w₂ hw2_mem (hw1q ▸ Ne.symm hw12) hw2_net ht_σw1 ht_σw2
              · by_cases hw2q : w₂ = q
                · rw [hw2q] at ht_σw2
                  exact hcase_ii_other w₁ hw1_mem (hw2q ▸ hw12) hw1_net ht_σw2 ht_σw1
                · by_cases hw1r : w₁ = r
                  · rw [hw1r] at ht_σw1
                    exact c1_subcase_vi_s35 hodd hperf P hα1 hn17 hp223 hp_mod3
                      hq_mem hp_dvd_quad hq1 hq19 hr_mem hr_neq hq2_quad
                      ht_mem ht_eq_q ht_ner ht7 hr_dvd_t2 ht_σw1
                      hw2_mem hw2q (hw1r ▸ Ne.symm hw12) hw2_net ht_σw2
                      hq_nh hr_dvd_h hr2_nh ht_h h361 hpq_7r2 h361p3
                  · by_cases hw2r : w₂ = r
                    · rw [hw2r] at ht_σw2
                      exact c1_subcase_vi_s35 hodd hperf P hα1 hn17 hp223 hp_mod3
                        hq_mem hp_dvd_quad hq1 hq19 hr_mem hr_neq hq2_quad
                        ht_mem ht_eq_q ht_ner ht7 hr_dvd_t2 ht_σw2
                        hw1_mem hw1q (hw2r ▸ hw12) hw1_net ht_σw1
                        hq_nh hr_dvd_h hr2_nh ht_h h361 hpq_7r2 h361p3
                    · -- Subcase (v): both `w₁, w₂ ∉ {q, r, t}` with `e = 1`! WLOG `w₁ < w₂`
                      have hsub_v : ∀ a b : ℕ, a ∈ P.m.primeFactors → b ∈ P.m.primeFactors →
                          a < b → b ≠ q → b ≠ r → b ≠ t →
                          t ∣ a ^ 2 + a + 1 → t ∣ b ^ 2 + b + 1 →
                          (radical n) ^ 62 < n ^ 37 ∧ 10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
                          2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
                          10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
                          8000000 * (radical n) ^ 8 < n ^ 5 := by
                        intro a b ha_mem hb_mem hab hb_neq hb_ner hb_net ht_a ht_b
                        have ha_odd : Odd a := odd_of_mem_m_primeFactors_oc hodd P ha_mem
                        have hb_odd : Odd b := odd_of_mem_m_primeFactors_oc hodd P hb_mem
                        have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
                        have hBpos := hb_p.pos
                        have ht_2b : t < 2 * b := (prime_dvd_quad_pair_bounds_s35 ht_p ha_odd hb_odd hab ht_a ht_b).2
                        have ht2_4b2 : t ^ 2 < 4 * b ^ 2 := by
                          calc t ^ 2 < (2 * b) ^ 2 := Nat.pow_lt_pow_left ht_2b (by decide)
                            _ = 4 * b ^ 2 := by ring
                        have hr_6b2 : r < 6 * b ^ 2 := by omega
                        by_cases hb_h : b ∣ P.s * P.v ^ 2
                        · -- `b ∣ h`: `2 * r * b ≤ P.p + 1` => `2 * r^3 < 3 * (P.p + 1)^2` => `P.p ≤ 30000`
                          have hcop_rb : Nat.Coprime r b := (Nat.coprime_primes hr_p hb_p).mpr (Ne.symm hb_ner)
                          have h2rb : 2 * r * b ≤ P.p + 1 := by
                            have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
                              (hcop_rb.mul_dvd_of_dvd_of_dvd hr_dvd_h hb_h)
                            linarith
                          have h2r3 : 2 * r ^ 3 < 3 * (P.p + 1) ^ 2 := by
                            have h1 : 4 * r ^ 3 < 6 * (P.p + 1) ^ 2 := by
                              calc 4 * r ^ 3 = (4 * r ^ 2) * r := by ring
                                _ < (4 * r ^ 2) * (6 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hr_6b2 (by positivity)
                                _ = 6 * (2 * r * b) ^ 2 := by ring
                                _ ≤ 6 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2rb 2)
                            omega
                          have hp9 : 16 * 361 ^ 3 * P.p ^ 9 < 81 * 6223 ^ 3 * (P.p + 1) ^ 8 := by
                            have h4 := Nat.pow_lt_pow_left h2r3 (by decide : 4 ≠ 0)
                            have h3 := Nat.pow_lt_pow_left h361p3 (by decide : 3 ≠ 0)
                            refine Nat.lt_of_mul_lt_mul_left (a := r ^ 12) ?_
                            calc r ^ 12 * (16 * 361 ^ 3 * P.p ^ 9) = (2 * r ^ 3) ^ 4 * (361 * P.p ^ 3) ^ 3 := by ring
                              _ < (3 * (P.p + 1) ^ 2) ^ 4 * (6223 * r ^ 4) ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h4 h3
                              _ = r ^ 12 * (81 * 6223 ^ 3 * (P.p + 1) ^ 8) := by ring
                          have hp30000 : P.p ≤ 30000 := by
                            by_contra hgt
                            have hp30001 : 30001 ≤ P.p := by omega
                            have hp1_le : 30001 * (P.p + 1) ≤ 30002 * P.p := by omega
                            have h8 : 30001 ^ 8 * (P.p + 1) ^ 8 ≤ 30002 ^ 8 * P.p ^ 8 := by
                              calc 30001 ^ 8 * (P.p + 1) ^ 8 = (30001 * (P.p + 1)) ^ 8 := by ring
                                _ ≤ (30002 * P.p) ^ 8 := Nat.pow_le_pow_left hp1_le 8
                                _ = 30002 ^ 8 * P.p ^ 8 := by ring
                            have hmul : P.p ^ 8 * (16 * 361 ^ 3 * 30001 ^ 8 * P.p) <
                                P.p ^ 8 * (81 * 6223 ^ 3 * 30002 ^ 8) := by
                              calc P.p ^ 8 * (16 * 361 ^ 3 * 30001 ^ 8 * P.p)
                                  = 30001 ^ 8 * (16 * 361 ^ 3 * P.p ^ 9) := by ring
                                _ < 30001 ^ 8 * (81 * 6223 ^ 3 * (P.p + 1) ^ 8) := Nat.mul_lt_mul_of_pos_left hp9 (by positivity)
                                _ = 81 * 6223 ^ 3 * (30001 ^ 8 * (P.p + 1) ^ 8) := by ring
                                _ ≤ 81 * 6223 ^ 3 * (30002 ^ 8 * P.p ^ 8) := Nat.mul_le_mul_left _ h8
                                _ = P.p ^ 8 * (81 * 6223 ^ 3 * 30002 ^ 8) := by ring
                            have hlt := Nat.lt_of_mul_lt_mul_left hmul
                            have hc : 81 * 6223 ^ 3 * 30002 ^ 8 ≤ 16 * 361 ^ 3 * 30001 ^ 8 * 30001 := by norm_num
                            have hle : 16 * 361 ^ 3 * 30001 ^ 8 * 30001 ≤ 16 * 361 ^ 3 * 30001 ^ 8 * P.p :=
                              Nat.mul_le_mul_left _ hp30001
                            omega
                          exact small_p_30000_C1_17 hodd hperf P hn17 hp30000
                        · -- `b ∤ h`: `P.p^2 * q^2 * r * t^2 * b^2 < 2 * n` => `25/42`
                          have hcop_qb : Nat.Coprime q b := (Nat.coprime_primes hq_p hb_p).mpr (Ne.symm hb_neq)
                          have hcop_rb : Nat.Coprime r b := (Nat.coprime_primes hr_p hb_p).mpr (Ne.symm hb_ner)
                          have hcop_tb : Nat.Coprime t b := (Nat.coprime_primes ht_p hb_p).mpr (Ne.symm hb_net)
                          have hqrtb_dvd : q * r * t * b ∣ P.m :=
                            ((hcop_qb.mul_left hcop_rb).mul_left hcop_tb).mul_dvd_of_dvd_of_dvd hqrt_dvd
                              (Nat.dvd_of_mem_primeFactors hb_mem)
                          set c₂ : ℕ := P.m / (q * r * t * b)
                          have hm_fac2 : P.m = q * r * t * b * c₂ := (Nat.mul_div_cancel' hqrtb_dvd).symm
                          have hc₂_pos : 0 < c₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac2; omega
                          have hh_dvd2 : P.s * P.v ^ 2 ∣ r * c₂ ^ 2 := by
                            have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (b ^ 2 * (r ^ 2 * c₂ ^ 2))) := by
                              have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (b ^ 2 * (r ^ 2 * c₂ ^ 2))) := by rw [hm_fac2]; ring
                              rw [← this, hm2_eq]; exact dvd_mul_right _ _
                            have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                            have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                            have h4 := ((hb_p.coprime_iff_not_dvd.mpr hb_h).symm.pow_right 2).dvd_of_dvd_mul_left h3
                            exact dvd_prime_mul_of_dvd_prime_sq_mul_s35 hr_p h4 hr2_nh
                          have hh_le2 := Nat.le_of_dvd (by positivity) hh_dvd2
                          have hHb : P.p ^ 2 * q ^ 2 * r * t ^ 2 * b ^ 2 < 2 * n := by
                            calc P.p ^ 2 * q ^ 2 * r * t ^ 2 * b ^ 2 = (P.p * q ^ 2 * r * t ^ 2 * b ^ 2) * P.p := by ring
                              _ < (P.p * q ^ 2 * r * t ^ 2 * b ^ 2) * (P.p + 1) :=
                                  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                              _ = 2 * P.p * q ^ 2 * r * t ^ 2 * b ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                              _ ≤ 2 * P.p * q ^ 2 * r * t ^ 2 * b ^ 2 * (r * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le2
                              _ = 2 * (P.p * (q * r * t * b * c₂) ^ 2) := by ring
                              _ = 2 * n := by rw [← hm_fac2, ← hn1]
                          have h42 : (225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42 <
                              (2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8 * 4 ^ 4) * n ^ 25 := by
                            have h225_21 := Nat.pow_le_pow_left h225 21
                            have h361_7 := Nat.pow_le_pow_left h361 7
                            have hH4 := Nat.pow_lt_pow_left hHb (by decide : 4 ≠ 0)
                            have hB6 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 6 ≠ 0)
                            have h2r_8 := Nat.pow_lt_pow_left h2r_3t2 (by decide : 8 ≠ 0)
                            have ht2_4 := Nat.pow_lt_pow_left ht2_4b2 (by decide : 4 ≠ 0)
                            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * b ^ 8) ?_
                            calc (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * b ^ 8) *
                                  ((225 ^ 21 * 361 ^ 7 * 2 ^ 8) * (radical n) ^ 42)
                                = ((225 * (radical n) ^ 2) ^ 21 * (361 * P.p) ^ 7) *
                                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * b ^ 2) ^ 4 * (P.p * q) ^ 6) *
                                    ((2 * r) ^ 8 * (t ^ 2) ^ 4)) := by ring
                              _ ≤ ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                                  (((P.p ^ 2 * q ^ 2 * r * t ^ 2 * b ^ 2) ^ 4 * (P.p * q) ^ 6) *
                                    ((2 * r) ^ 8 * (t ^ 2) ^ 4)) :=
                                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h225_21 h361_7)
                              _ < ((P.p * n) ^ 21 * (127 * q ^ 2) ^ 7) *
                                  (((2 * n) ^ 4 * (7 * r ^ 2) ^ 6) * ((3 * t ^ 2) ^ 8 * (4 * b ^ 2) ^ 4)) :=
                                  Nat.mul_lt_mul_of_pos_left
                                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH4 hB6)
                                      (Nat.mul_lt_mul_of_lt_of_lt h2r_8 ht2_4)) (by positivity)
                              _ = (P.p ^ 21 * q ^ 14 * r ^ 12 * t ^ 16 * b ^ 8) *
                                  ((2 ^ 4 * 127 ^ 7 * 7 ^ 6 * 3 ^ 8 * 4 ^ 4) * n ^ 25) := by ring
                          exact close_C1_17_from_raw hn17 hperf.2 h42 (by positivity)
                            (by decide) (by decide) (by decide) (by decide)
                            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      rcases lt_or_gt_of_ne hw12 with hlt | hgt
                      · exact hsub_v w₁ w₂ hw1_mem hw2_mem hlt hw2q hw2r hw2_net ht_σw1 ht_σw2
                      · exact hsub_v w₂ w₁ hw2_mem hw1_mem hgt hw1q hw1r hw1_net ht_σw2 ht_σw1

/-- **[Theorem 3B — Branch `C1 (r ∥ h)`, Sub-`37/62` (`rad^62 < n^37`)]**:
Every odd perfect number with `P.α = 1`, `q^2 ∣ r^2 + r + 1`, `e_r = 1`, and `r ∣ h`
unconditionally satisfies `(radical n) ^ 62 < n ^ 37` (via `n_ge_10_pow_17_oc`). -/
theorem odd_perfect_branch_C1_r_dvd_h_sub_37_62
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_dvd_h : r ∣ P.s * P.v ^ 2) :
    (radical n) ^ 62 < n ^ 37 :=
  ((odd_perfect_branch_C1_r_dvd_h_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf1 hq2_quad hr_dvd_h).2 (n_ge_10_pow_17_oc hodd hperf)).1

/-- **[Theorem 3 — Branch `C1 (r ∥ h)`, Sub-`73/122` (`43/72` under `10 ^ 17 ≤ n`)]**:
Every odd perfect number with `P.α = 1`, `q^2 ∣ r^2 + r + 1`, `e_r = 1`, and `r ∣ h` satisfies
`(radical n) ^ 18 < n ^ 11` unconditionally, and under `10 ^ 17 ≤ n` satisfies
`(radical n) ^ 72 < n ^ 43` together with all six amplified bounds. -/
theorem odd_perfect_branch_C1_r_dvd_h_sub_73_122
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_dvd_h : r ∣ P.s * P.v ^ 2) :
    (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 17 ≤ n → (radical n) ^ 72 < n ^ 43 ∧
      10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
      2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
      2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) := by
  have h := odd_perfect_branch_C1_r_dvd_h_full hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf1 hq2_quad hr_dvd_h
  exact ⟨h.1, fun hn17 ↦ ⟨rad72_of_rad62_s35 hperf.2 (h.2 hn17).1, (h.2 hn17).2⟩⟩

end Strategy.Proofs
