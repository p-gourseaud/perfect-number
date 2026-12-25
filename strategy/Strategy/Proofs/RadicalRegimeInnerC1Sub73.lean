module

public import Strategy.Proofs.RadicalRegimeC2BAnnihilation
public import Strategy.Proofs.RadicalRegimeSub73Resultants
public import Strategy.Proofs.RadicalRegimeInnerC1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unconditional Sub-`73/122` Inner Case `C1` (`q ^ 2 ∣ r ^ 2 + r + 1`, `r ∤ h`)

Establishes the unconditional odd-perfect radical bound `(radical n) ^ 92 < n ^ 55`
(`55 / 92 < 73 / 122`) in Inner Case `C1` (`P.α = 1`, `e_q = 1`, `P.p ∣ σ(q^2)`, `e_r = 1`,
`r ≠ q`, `q^2 ∣ r^2 + r + 1`, and `r ∤ P.s * P.v ^ 2`), using only `15 ≤ K = P.m / radical P.m`
and requiring no `10 ^ 17 ≤ n` hypothesis.

Main exported theorem (zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only):
- `odd_perfect_case_C1_ndvd_h_sub_55_92`
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Core Arithmetic, `K`-Preserving `55/92` Bridge & Universal `m^2`-Product Bound -/

private theorem sigma_one_prime_sq_c1s {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_pos_c1s {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_c1s {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_c1s {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem two_mul_lt_three_sq_of_dvd_phi3_c1s {x z : ℕ} (hz_p : z.Prime) (hz_odd : Odd z)
    (hdvd : x ∣ z ^ 2 + z + 1) : 2 * x < 3 * z ^ 2 := by
  have hz3 : 3 ≤ z := by have := hz_p.two_le; have := Nat.odd_iff.mp hz_odd; omega
  have hx_le : x ≤ z ^ 2 + z + 1 := Nat.le_of_dvd (by positivity) hdvd
  nlinarith only [hx_le, hz3]

private theorem prime_dvd_finset_prod_c1s {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_c1s {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_c1s s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem rad_92_of_p_n_K
    {n a b c C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ c)
    (hD_pos : 0 < D₀) (hc : c ≤ 2 * a) (hgap : 31 * b ≤ 6 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - c)) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hNpos : 0 < n := hperf.2
  have hKpos : 0 < K := by omega
  have hstep1 : (C₀ * K ^ (2 * a - c) * (radical n) ^ (2 * a)) * K ^ c <
      (D₀ * n ^ (a + b)) * K ^ c := by
    calc (C₀ * K ^ (2 * a - c) * (radical n) ^ (2 * a)) * K ^ c
        = C₀ * ((K ^ c * K ^ (2 * a - c)) * (radical n) ^ (2 * a)) := by ring
      _ = C₀ * (K ^ (2 * a) * (radical n) ^ (2 * a)) := by
          rw [← pow_add, Nat.add_sub_of_le hc]
      _ = C₀ * (K ^ 2 * (radical n) ^ 2) ^ a := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = C₀ * (P.p * n) ^ a := by rw [hK2_eq]
      _ = (C₀ * P.p ^ a) * n ^ a := by rw [mul_pow]; ring
      _ < (D₀ * n ^ b * K ^ c) * n ^ a := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hNpos a)
      _ = D₀ * (n ^ a * n ^ b) * K ^ c := by ring
      _ = (D₀ * n ^ (a + b)) * K ^ c := by rw [← pow_add]
  have hstep2 : C₀ * K ^ (2 * a - c) * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) :=
    Nat.lt_of_mul_lt_mul_right hstep1
  have hK15 : D₀ ≤ C₀ * K ^ (2 * a - c) :=
    le_trans hconst (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h15_K (2 * a - c)))
  have hrad_lt : (radical n) ^ (2 * a) < n ^ (a + b) :=
    Nat.lt_of_mul_lt_mul_left (a := D₀)
      (lt_of_le_of_lt (Nat.mul_le_mul_right ((radical n) ^ (2 * a)) hK15) hstep2)
  have _ := hD_pos
  have h31 : ((radical n) ^ 62) ^ a < (n ^ 37) ^ a := by
    have hpow := Nat.pow_lt_pow_left hrad_lt (by decide : 31 ≠ 0)
    calc ((radical n) ^ 62) ^ a = ((radical n) ^ (2 * a)) ^ 31 := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ < (n ^ (a + b)) ^ 31 := hpow
      _ = n ^ (31 * a + 31 * b) := by rw [← pow_mul]; congr 1; ring
      _ ≤ n ^ (37 * a) := Nat.pow_le_pow_right hNpos (by omega)
      _ = (n ^ 37) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) h31

private theorem rad_92_of_p_n
    {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b)
    (hD_pos : 0 < D₀) (hgap : 31 * b ≤ 6 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a)) :
    (radical n) ^ 62 < n ^ 37 :=
  rad_92_of_p_n_K (c := 0) hodd hperf P hα1
    (by simpa only [pow_zero, mul_one] using hineq) hD_pos (Nat.zero_le _) hgap
    (by simpa only [Nat.sub_zero] using hconst)

private theorem pow_pred_mul_radical_le_c1s {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem brauer_three_mul_r_le_K_c1s {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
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

private theorem uniform_fiftyfour_lt_K_pow4_c1s {n r t : ℕ}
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
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_c1s ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_c1s ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_K : 3 * t ≤ K := brauer_three_mul_r_le_K_c1s hodd hperf P ht_mem he2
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
            rw [hK_eq]; exact pow_pred_mul_radical_le_c1s hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

private theorem factorization_prod_primes_c1s (A : Finset ℕ) (hA : ∀ y ∈ A, y.Prime) (x : ℕ) :
    (∏ y ∈ A, y).factorization x = if x ∈ A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply fun y hy ↦ (hA y hy).ne_zero]
  have hsum : ∑ y ∈ A, y.factorization x = ∑ y ∈ A, if x = y then 1 else 0 :=
    Finset.sum_congr rfl fun y hy ↦ by rw [(hA y hy).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem factorization_prod_prime_sq_c1s (A : Finset ℕ) (hA : ∀ y ∈ A, y.Prime) (x : ℕ) :
    (∏ y ∈ A, y ^ 2).factorization x = if x ∈ A then 2 else 0 := by
  classical
  rw [Finset.prod_pow, Nat.factorization_pow, smul_apply, smul_eq_mul,
    factorization_prod_primes_c1s A hA x]
  split_ifs <;> rfl

/-- Universal `m^2`-product inequality: for `W ⊆ P.m.primeFactors` avoiding `h = P.s * P.v^2` and
`T ⊆ P.m.primeFactors` with `y ∣ h` and `¬ (y^2 ∣ h)`, we have
`P.p^2 * (∏ x ∈ W, x^2) * (∏ y ∈ T, y) < 2 * n`. -/
private theorem p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n
    {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (W T : Finset ℕ)
    (hW : ∀ x ∈ W, x ∈ P.m.primeFactors ∧ ¬ (x ∣ P.s * P.v ^ 2))
    (hT : ∀ y ∈ T, y ∈ P.m.primeFactors ∧ (y ∣ P.s * P.v ^ 2) ∧ ¬ (y ^ 2 ∣ P.s * P.v ^ 2)) :
    P.p ^ 2 * (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y) < 2 * n := by
  classical
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  set h : ℕ := P.s * P.v ^ 2
  have hm_pos : 0 < P.m := m_pos_oc P
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hW_p : ∀ x ∈ W, x.Prime := fun x hx ↦ Nat.prime_of_mem_primeFactors (hW x hx).1
  have hT_p : ∀ y ∈ T, y.Prime := fun y hy ↦ Nat.prime_of_mem_primeFactors (hT y hy).1
  have hWp_pos : 0 < ∏ x ∈ W, x ^ 2 := Finset.prod_pos fun x hx ↦ pow_pos (hW_p x hx).pos 2
  have hTp_pos : 0 < ∏ y ∈ T, y := Finset.prod_pos fun y hy ↦ (hT_p y hy).pos
  have hh_dvd_m2 : h ∣ P.m ^ 2 := ⟨P.index, hm2_eq⟩
  have hdvd : (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y) * h ∣ P.m ^ 2 := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) (pow_ne_zero 2 hm_pos.ne')]
    intro z
    have hf_h_le : h.factorization z ≤ 2 * P.m.factorization z := by
      have h1 := (Nat.factorization_le_iff_dvd hh_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr hh_dvd_m2 z
      rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
    rw [Nat.factorization_mul (by positivity) hh_pos.ne',
      Nat.factorization_mul hWp_pos.ne' hTp_pos.ne',
      Nat.factorization_pow, FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply,
      smul_apply, smul_eq_mul,
      factorization_prod_prime_sq_c1s W hW_p z,
      factorization_prod_primes_c1s T hT_p z]
    by_cases hzW : z ∈ W
    · have hzT : z ∉ T := fun h' ↦ (hW z hzW).2 (hT z h').2.1
      have hhz0 : h.factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd (hW z hzW).2
      have hge1 : 1 ≤ P.m.factorization z :=
        ((hW_p z hzW).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors (hW z hzW).1)
      simp only [hzW, hzT, ↓reduceIte, hhz0]; omega
    · by_cases hzT : z ∈ T
      · have hge1 : 1 ≤ P.m.factorization z :=
          ((hT_p z hzT).dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors (hT z hzT).1)
        have hhz_le1 : h.factorization z ≤ 1 := by
          by_contra hgt
          exact (hT z hzT).2.2
            (((hT_p z hzT).pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega))
        simp only [hzW, hzT, ↓reduceIte]; omega
      · simp only [hzW, hzT, ↓reduceIte]; omega
  have hle : (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y) * h ≤ P.m ^ 2 :=
    Nat.le_of_dvd (pow_pos hm_pos 2) hdvd
  have hPpos : 0 < P.p := P.hp_prime.pos
  calc P.p ^ 2 * (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y)
      = (P.p * (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y)) * P.p := by ring
    _ < (P.p * (∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y)) * (P.p + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
    _ = 2 * P.p * ((∏ x ∈ W, x ^ 2) * (∏ y ∈ T, y) * h) := by rw [hp1]; ring
    _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hle
    _ = 2 * (P.p * P.m ^ 2) := by ring
    _ = 2 * n := by rw [← hn1]

private theorem q_dvd_h_contra_c1s {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c1s hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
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

private theorem three_mul_sq_le_quad_of_sq_dvd_c1s {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
    (hdvd : q ^ 2 ∣ r ^ 2 + r + 1) :
    (∃ j, 3 ≤ j ∧ r ^ 2 + r + 1 = j * q ^ 2) ∧ 3 * q ^ 2 < 2 * r ^ 2 := by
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
  exact ⟨⟨j, hj3, by rw [hj, mul_comm]⟩, lt_of_le_of_lt h1 h2⟩

private theorem prime_dvd_quad_pair_lt_two_c1s {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q < 2 * r₂ := by
  set δ : ℕ := r₂ - r₁
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hlt.le).symm
  have hδ_pos : 0 < δ := by omega
  have hδ_ge2 : 2 ≤ δ := by have := Nat.odd_iff.mp h1; have := Nat.odd_iff.mp h2; omega
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by rw [hr₂_eq]; ring
  have hq_mul : q ∣ δ * (r₁ + r₂ + 1) := (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  rcases hq.dvd_mul.mp hq_mul with hqδ | hqsum
  · have := Nat.le_of_dvd hδ_pos hqδ; omega
  · have := Nat.le_of_dvd (by omega) hqsum; omega

private theorem coprime_prime_quad_c1s {p : ℕ} (hp : p.Prime) :
    Nat.Coprime p (p ^ 2 + p + 1) := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have h1 : p ∣ p * (p + 1) + 1 := by
    simpa only [show p * (p + 1) + 1 = p ^ 2 + p + 1 by ring] using hdvd
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (p + 1))).mp h1)

private theorem prime_dvd_index_of_s1_c1s {n y : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hy_mem : y ∈ P.m.primeFactors) (hy_n2 : ¬ (y ^ 2 ∣ P.s * P.v ^ 2)) :
    y ∣ P.index := by
  obtain ⟨_, _, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hy_ge1 : 1 ≤ P.m.factorization y :=
    (hy_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hy_mem)
  have hh_le1 : (P.s * P.v ^ 2).factorization y ≤ 1 := by
    by_contra hgt
    exact hy_n2 ((hy_p.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega))
  have hfac : 2 * P.m.factorization y = (P.s * P.v ^ 2).factorization y + P.index.factorization y := by
    have h := congrArg (fun x ↦ x.factorization y) hm2_eq
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_mul hh_pos.ne' hidx_pos.ne', add_apply] at h
    exact h
  exact (hy_p.dvd_iff_one_le_factorization hidx_pos.ne').mpr (by omega)

private theorem prime_sq_dvd_index_of_ndvd_h_c1s {n a : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ha_mem : a ∈ P.m.primeFactors) (ha_nh : ¬ (a ∣ P.s * P.v ^ 2)) :
    a ^ 2 ∣ P.index := by
  obtain ⟨_, _, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have ha2_m2 : a ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors ha_mem) 2
  have hcop : Nat.Coprime (a ^ 2) (P.s * P.v ^ 2) := (ha_p.coprime_iff_not_dvd.mpr ha_nh).pow_left 2
  exact hcop.dvd_of_dvd_mul_left (hm2_eq ▸ ha2_m2)

/-! ### Block 2 — Universal `Phi3Chain` Engine & Exact Loop / `V₁` Annihilation -/

private inductive Phi3Chain : List ℕ → Prop
  | single (a : ℕ) : Phi3Chain [a]
  | cons (a b : ℕ) (t : List ℕ) (hdvd : a ∣ b ^ 2 + b + 1) (ht : Phi3Chain (b :: t)) :
      Phi3Chain (a :: b :: t)

private theorem phi3Chain_ne_nil {L : List ℕ} (h : Phi3Chain L) : L ≠ [] := by
  cases h <;> simp

private theorem phi3Chain_append_singleton {L : List ℕ} (h : Phi3Chain L) {z : ℕ}
    (hz : L.getLast (phi3Chain_ne_nil h) ∣ z ^ 2 + z + 1) :
    Phi3Chain (L ++ [z]) := by
  induction h with
  | single a =>
    simp only [List.getLast_singleton] at hz
    exact Phi3Chain.cons a z [] hz (Phi3Chain.single z)
  | cons a b t hdvd ht ih =>
    simp only [List.cons_append]
    have hlast : (b :: t).getLast (phi3Chain_ne_nil ht) =
        (a :: b :: t).getLast (by simp) := by simp
    exact Phi3Chain.cons a b (t ++ [z]) hdvd (ih (hlast ▸ hz))

private theorem phi3Chain_split {L₁ L₂ : List ℕ} {z : ℕ} (hL₁ : L₁ ≠ [])
    (h : Phi3Chain (L₁ ++ z :: L₂)) :
    Phi3Chain L₁ ∧ L₁.getLast hL₁ ∣ z ^ 2 + z + 1 ∧ Phi3Chain (z :: L₂) := by
  induction L₁ with
  | nil => exact (hL₁ rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases h with
      | cons _ _ _ hdvd ht =>
        exact ⟨Phi3Chain.single a, by simpa using hdvd, ht⟩
    | cons b rest' =>
      cases h with
      | cons _ _ _ hdvd ht =>
        obtain ⟨h1, h2, h3⟩ := ih (by simp) ht
        refine ⟨Phi3Chain.cons a b rest' hdvd h1, ?_, h3⟩
        simpa using h2

private theorem exists_maximal_phi3_chain (S : Finset ℕ) (y : ℕ) (hy : y ∈ S) :
    ∃ L : List ℕ, ∃ hch : Phi3Chain L,
      L.head (phi3Chain_ne_nil hch) = y ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧
      ∀ z ∈ S, z ∉ L → ¬ (L.getLast (phi3Chain_ne_nil hch) ∣ z ^ 2 + z + 1) := by
  classical
  suffices hstep : ∀ fuel : ℕ, ∀ L : List ℕ, ∀ hch : Phi3Chain L,
      L.head (phi3Chain_ne_nil hch) = y → L.Nodup → (∀ x ∈ L, x ∈ S) →
      S.card - L.length ≤ fuel →
      ∃ L' : List ℕ, ∃ hch' : Phi3Chain L',
        L'.head (phi3Chain_ne_nil hch') = y ∧ L'.Nodup ∧ (∀ x ∈ L', x ∈ S) ∧
        ∀ z ∈ S, z ∉ L' → ¬ (L'.getLast (phi3Chain_ne_nil hch') ∣ z ^ 2 + z + 1) by
    exact hstep S.card [y] (Phi3Chain.single y) rfl (List.nodup_singleton y)
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hy) (Nat.sub_le S.card 1)
  intro fuel
  induction fuel with
  | zero =>
    intro L hch hhd hnd hsub hle
    refine ⟨L, hch, hhd, hnd, hsub, fun z hzS hzL _ ↦ ?_⟩
    have hcard_lt : L.toFinset.card < S.card := by
      refine Finset.card_lt_card ⟨fun x hx ↦ hsub x (List.mem_toFinset.mp hx), fun hsub2 ↦ ?_⟩
      exact hzL (List.mem_toFinset.mp (hsub2 hzS))
    rw [List.toFinset_card_of_nodup hnd] at hcard_lt
    omega
  | succ k ih =>
    intro L hch hhd hnd hsub hle
    by_cases hex : ∃ z ∈ S, z ∉ L ∧ L.getLast (phi3Chain_ne_nil hch) ∣ z ^ 2 + z + 1
    · obtain ⟨z, hzS, hzL, hdvd⟩ := hex
      have hch' : Phi3Chain (L ++ [z]) := phi3Chain_append_singleton hch hdvd
      have hhd' : (L ++ [z]).head (phi3Chain_ne_nil hch') = y := by
        cases L with
        | nil => exact (phi3Chain_ne_nil hch rfl).elim
        | cons a t => simpa using hhd
      have hnd' : (L ++ [z]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton z, fun x hx w hw ↦ by
          rw [List.mem_singleton.mp hw]; intro heq; exact hzL (heq ▸ hx)⟩
      have hsub' : ∀ x ∈ L ++ [z], x ∈ S := fun x hx ↦ by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hsub x h1
        · rw [List.mem_singleton.mp h2]; exact hzS
      have hlen_le : (L ++ [z]).length ≤ S.card := by
        have h1 : (L ++ [z]).toFinset.card ≤ S.card :=
          Finset.card_le_card fun x hx ↦ hsub' x (List.mem_toFinset.mp hx)
        rwa [List.toFinset_card_of_nodup hnd'] at h1
      have hle' : S.card - (L ++ [z]).length ≤ k := by
        rw [List.length_append, List.length_singleton] at hlen_le ⊢
        omega
      exact ih (L ++ [z]) hch' hhd' hnd' hsub' hle'
    · push Not at hex
      exact ⟨L, hch, hhd, hnd, hsub, hex⟩

private theorem phi3_step_two_mul_lt_sq_of_ne_three {a b c : ℕ}
    (ha_p : a.Prime) (hb_p : b.Prime) (hb_odd : Odd b) (hb_ne3 : b ≠ 3)
    (hd1 : a ∣ b ^ 2 + b + 1) (hd2 : b ∣ c ^ 2 + c + 1) :
    2 * a < b ^ 2 := by
  have hb_mod3 : b % 3 = 1 := by
    have h0 : b % 3 ≠ 0 := fun h0 ↦
      hb_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hb_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have h2 : b % 3 ≠ 2 := fun h2 ↦
      not_dvd_phi3_of_prime_mod_three_eq_two_v4 hb_p h2 c hd2
    omega
  have hb7 : 7 ≤ b := by have := hb_p.two_le; have := Nat.odd_iff.mp hb_odd; omega
  have h3_dvd : 3 ∣ b ^ 2 + b + 1 := by
    have : (b ^ 2 + b + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.add_mod (b ^ 2), sq, Nat.mul_mod, hb_mod3]
    exact Nat.dvd_of_mod_eq_zero this
  by_cases ha3 : a = 3
  · subst ha3; nlinarith only [hb7]
  · have hcop : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_p).mpr (Ne.symm ha3)
    have h3a_le : 3 * a ≤ b ^ 2 + b + 1 :=
      Nat.le_of_dvd (by positivity) (hcop.mul_dvd_of_dvd_of_dvd h3_dvd hd1)
    nlinarith only [h3a_le, hb7]

private theorem list_prod_pos_of_pos {L : List ℕ} (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem coprime_prime_list_prod {a : ℕ} {L : List ℕ} (ha : a.Prime) (hnot : a ∉ L)
    (hL : ∀ x ∈ L, x.Prime) : Nat.Coprime a L.prod := by
  induction L with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons]
    have hne : a ≠ b := fun heq ↦ hnot (by simp [heq])
    exact ((Nat.coprime_primes ha (hL b (by simp))).mpr hne).mul_right
      (ih (fun hm ↦ hnot (List.mem_cons_of_mem b hm)) (fun x hx ↦ hL x (List.mem_cons_of_mem b hx)))

private theorem odd_prime_list_prod_mul_last_ge {M : List ℕ} (hM : M ≠ [])
    (hprime : ∀ x ∈ M, x.Prime ∧ Odd x) :
    7 ≤ M.head hM → 49 ≤ M.prod * M.getLast hM := by
  intro hhd7
  cases M with
  | nil => exact (hM rfl).elim
  | cons c rest =>
    simp only [List.head_cons] at hhd7
    cases rest with
    | nil =>
      simp only [List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton]
      nlinarith only [hhd7]
    | cons d rest' =>
      have hd_ge3 : 3 ≤ d := by
        have ⟨hdp, hdo⟩ := hprime d (by simp)
        have := hdp.two_le; have := Nat.odd_iff.mp hdo; omega
      have hlast_ge3 : 3 ≤ (c :: d :: rest').getLast (by simp) := by
        have hmem : (c :: d :: rest').getLast (by simp) ∈ c :: d :: rest' := List.getLast_mem _
        have ⟨hlp, hlo⟩ := hprime _ hmem
        have := hlp.two_le; have := Nat.odd_iff.mp hlo; omega
      have hrest_ge1 : 1 ≤ rest'.prod :=
        list_prod_pos_of_pos fun x hx ↦ (hprime x (by simp [hx])).1.pos
      simp only [List.prod_cons]
      have hdr : 3 ≤ d * rest'.prod := by nlinarith only [hd_ge3, hrest_ge1]
      have hcd : 21 ≤ c * (d * rest'.prod) := by nlinarith only [hhd7, hdr]
      nlinarith only [hcd, hlast_ge3]

/-- **[Universal `Φ₃`-Chain Bound]**:
For any `Phi3Chain (a :: M)` (`M ≠ []`) of odd primes, `2 * a < 3 * M.prod * M.getLast`. -/
private theorem phi3Chain_head_lt_three_mul_tail_prod
    {a : ℕ} {M : List ℕ} (hM : M ≠ [])
    (hchain : Phi3Chain (a :: M))
    (hprime : ∀ x ∈ a :: M, x.Prime ∧ Odd x) :
    2 * a < 3 * M.prod * M.getLast hM := by
  induction M generalizing a with
  | nil => exact (hM rfl).elim
  | cons b rest ih =>
    cases rest with
    | nil =>
      cases hchain with
      | cons _ _ _ hdvd _ =>
        have ⟨hbp, hbo⟩ := hprime b (by simp)
        simp only [List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton]
        have hlt := two_mul_lt_three_sq_of_dvd_phi3_c1s hbp hbo hdvd
        linarith only [hlt]
    | cons c rest' =>
      cases hchain with
      | cons _ _ _ hd1 htail =>
        have hprime_tail : ∀ x ∈ b :: c :: rest', x.Prime ∧ Odd x :=
          fun x hx ↦ hprime x (List.mem_cons_of_mem a hx)
        have hIH : 2 * b < 3 * (c :: rest').prod * (c :: rest').getLast (by simp) :=
          ih (by simp) htail hprime_tail
        have hlast_eq : (b :: c :: rest').getLast (by simp) = (c :: rest').getLast (by simp) := by
          simp
        have hprod_eq : (b :: c :: rest').prod = b * (c :: rest').prod := rfl
        rw [hprod_eq, hlast_eq]
        have hd2 : b ∣ c ^ 2 + c + 1 := by cases htail with | cons _ _ _ h _ => exact h
        have ⟨hap, _⟩ := hprime a (by simp)
        have ⟨hbp, hbo⟩ := hprime b (by simp)
        have ⟨hcp, hco⟩ := hprime c (by simp)
        by_cases hb3 : b = 3
        · subst hb3
          have ha13 : a = 13 :=
            (Nat.prime_dvd_prime_iff_eq hap (by norm_num : Nat.Prime 13)).mp hd1
          have hc_ne3 : c ≠ 3 := by
            intro hc3; subst hc3; norm_num at hd2
          have hc_mod3 : c % 3 = 1 := by
            have h0 : c % 3 ≠ 0 := fun h0 ↦
              hc_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hcp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            have h2 : c % 3 ≠ 2 := fun h2 ↦ by
              have : (c ^ 2 + c + 1) % 3 = 1 := by
                rw [Nat.add_mod, Nat.add_mod (c ^ 2), sq, Nat.mul_mod, h2]
              have h0' := Nat.mod_eq_zero_of_dvd hd2
              omega
            omega
          have hc7 : 7 ≤ c := by have := hcp.two_le; have := Nat.odd_iff.mp hco; omega
          have hge49 : 49 ≤ (c :: rest').prod * (c :: rest').getLast (by simp) :=
            odd_prime_list_prod_mul_last_ge (by simp)
              (fun x hx ↦ hprime x (List.mem_cons_of_mem a (List.mem_cons_of_mem 3 hx)))
              (by simpa using hc7)
          rw [ha13]
          nlinarith only [hge49]
        · have h2a_lt_b2 : 2 * a < b ^ 2 :=
            phi3_step_two_mul_lt_sq_of_ne_three hap hbp hbo hb3 hd1 hd2
          have h4a : 4 * a < 3 * (b * (c :: rest').prod) * (c :: rest').getLast (by simp) := by
            calc 4 * a = 2 * (2 * a) := by ring
              _ < 2 * b ^ 2 := Nat.mul_lt_mul_of_pos_left h2a_lt_b2 (by decide)
              _ = b * (2 * b) := by ring
              _ < b * (3 * (c :: rest').prod * (c :: rest').getLast (by simp)) :=
                  Nat.mul_lt_mul_of_pos_left hIH hbp.pos
              _ = 3 * (b * (c :: rest').prod) * (c :: rest').getLast (by simp) := by ring
          omega

private theorem phi3Chain_universal_sq_bound
    {L : List ℕ} (hch : Phi3Chain L)
    (hprime : ∀ x ∈ L, x.Prime ∧ Odd x) :
    2 * (L.head (phi3Chain_ne_nil hch)) ^ 2 ≤ 3 * L.prod * L.getLast (phi3Chain_ne_nil hch) := by
  cases hch with
  | single y =>
    simp only [List.head_cons, List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton]
    nlinarith
  | cons y b t hdvd ht =>
    have hlt := phi3Chain_head_lt_three_mul_tail_prod (a := y) (M := b :: t) (by simp)
      (Phi3Chain.cons y b t hdvd ht) hprime
    have hy_pos : 0 < y := (hprime y (by simp)).1.pos
    have hlast : (y :: b :: t).getLast (by simp) = (b :: t).getLast (by simp) := by simp
    simp only [List.head_cons, List.prod_cons, hlast]
    calc 2 * y ^ 2 = y * (2 * y) := by ring
      _ ≤ y * (3 * (b :: t).prod * (b :: t).getLast (by simp)) :=
          Nat.mul_le_mul_left y hlt.le
      _ = 3 * (y * (b :: t).prod) * (b :: t).getLast (by simp) := by ring

private theorem phi3Chain_prefix_prop
    {L : List ℕ} {z P_tail : ℕ} (hch : Phi3Chain L)
    (hprime : ∀ x ∈ L, x.Prime ∧ Odd x)
    (hz : L.getLast (phi3Chain_ne_nil hch) ∣ z ^ 2 + z + 1)
    (hP15 : 15 ≤ P_tail)
    (hlast_lt : 4 * L.getLast (phi3Chain_ne_nil hch) < 9 * P_tail) :
    4 * L.head (phi3Chain_ne_nil hch) < 9 * (L.tail.prod * P_tail) := by
  induction hch with
  | single a =>
    simp only [List.head_cons, List.tail_cons, List.prod_nil, one_mul]
    simpa only [List.getLast_singleton] using hlast_lt
  | cons a b t hdvd ht ih =>
    have hIH := ih (fun x hx ↦ hprime x (List.mem_cons_of_mem a hx))
      (by simpa using hz) (by simpa using hlast_lt)
    simp only [List.head_cons] at hIH
    have hQ_ge15 : 15 ≤ t.prod * P_tail := by
      have ht_ge1 : 1 ≤ t.prod :=
        list_prod_pos_of_pos fun x hx ↦ (hprime x (by simp [hx])).1.pos
      nlinarith only [ht_ge1, hP15]
    simp only [List.head_cons, List.tail_cons, List.prod_cons]
    have ⟨hap, _⟩ := hprime a (by simp)
    have ⟨hbp, hbo⟩ := hprime b (by simp)
    have hb_succ : ∃ c : ℕ, b ∣ c ^ 2 + c + 1 := by
      cases ht with
      | single _ => exact ⟨z, by simpa using hz⟩
      | cons _ c _ hbc _ => exact ⟨c, hbc⟩
    obtain ⟨c, hbc⟩ := hb_succ
    by_cases hb3 : b = 3
    · subst hb3
      have ha13 : a = 13 :=
        (Nat.prime_dvd_prime_iff_eq hap (by norm_num : Nat.Prime 13)).mp hdvd
      rw [ha13]
      nlinarith only [hQ_ge15]
    · have h2a_lt : 2 * a < b ^ 2 :=
        phi3_step_two_mul_lt_sq_of_ne_three hap hbp hbo hb3 hdvd hbc
      have h8a : 8 * a < 9 * (b * t.prod * P_tail) := by
        calc 8 * a = 4 * (2 * a) := by ring
          _ < 4 * b ^ 2 := Nat.mul_lt_mul_of_pos_left h2a_lt (by decide)
          _ = b * (4 * b) := by ring
          _ < b * (9 * (t.prod * P_tail)) := Nat.mul_lt_mul_of_pos_left hIH hbp.pos
          _ = 9 * (b * t.prod * P_tail) := by ring
      omega

private theorem list_prod_dvd_of_nodup_dvd {L : List ℕ} {h : ℕ}
    (hnd : L.Nodup) (hprime : ∀ x ∈ L, x.Prime) (hdvd : ∀ x ∈ L, x ∣ h) :
    L.prod ∣ h := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hcop : Nat.Coprime a t.prod :=
      coprime_prime_list_prod (hprime a (by simp)) hnd.1
        (fun x hx ↦ hprime x (List.mem_cons_of_mem a hx))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (by simp))
      (ih hnd.2 (fun x hx ↦ hprime x (by simp [hx])) (fun x hx ↦ hdvd x (by simp [hx])))

/-- Exit 6 (`u ∈ S_v1`) annihilation for any `Phi3Chain L` rooted at `y` with `2 * (P.p + 1) < y^2`. -/
private theorem phi3Chain_v1_exfalso {n y u : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {L : List ℕ} (hch : Phi3Chain L) (hhd : L.head (phi3Chain_ne_nil hch) = y)
    (hnd : L.Nodup) (hprime : ∀ x ∈ L, x.Prime ∧ Odd x)
    (hdvd_h : ∀ x ∈ L, x ∣ P.s * P.v ^ 2)
    (hu_p : u.Prime) (hu_odd : Odd u) (hu_notL : u ∉ L)
    (hu2_h : u ^ 2 ∣ P.s * P.v ^ 2)
    (hlast_u : L.getLast (phi3Chain_ne_nil hch) ∣ u ^ 2 + u + 1)
    (hy_big : 2 * (P.p + 1) < y ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hch_u : Phi3Chain (L ++ [u]) := phi3Chain_append_singleton hch hlast_u
  have hprime_u : ∀ x ∈ L ++ [u], x.Prime ∧ Odd x := fun x hx ↦ by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hprime x h1
    · rw [List.mem_singleton.mp h2]; exact ⟨hu_p, hu_odd⟩
  have hL_prod_h : L.prod ∣ P.s * P.v ^ 2 :=
    list_prod_dvd_of_nodup_dvd hnd (fun x hx ↦ (hprime x hx).1) hdvd_h
  have hcop_Lu : Nat.Coprime L.prod (u ^ 2) :=
    (coprime_prime_list_prod hu_p hu_notL (fun x hx ↦ (hprime x hx).1)).symm.pow_right 2
  have hLu2_le : L.prod * u ^ 2 ≤ P.s * P.v ^ 2 :=
    Nat.le_of_dvd hh_pos (hcop_Lu.mul_dvd_of_dvd_of_dvd hL_prod_h hu2_h)
  cases L with
  | nil => exact (phi3Chain_ne_nil hch rfl).elim
  | cons a M =>
    simp only [List.head_cons] at hhd
    subst hhd
    have hlt := phi3Chain_head_lt_three_mul_tail_prod (a := a) (M := M ++ [u]) (by simp)
      (by simpa only [List.cons_append] using hch_u)
      (by simpa only [List.cons_append] using hprime_u)
    have hlast_eq : (M ++ [u]).getLast (by simp) = u := List.getLast_append_singleton M
    have hprod_eq : (M ++ [u]).prod = M.prod * u := by simp
    rw [hlast_eq, hprod_eq] at hlt
    have ha_pos : 0 < a := (hprime a (by simp)).1.pos
    have h4a2 : 4 * a ^ 2 < 6 * ((a :: M).prod * u ^ 2) := by
      simp only [List.prod_cons]
      calc 4 * a ^ 2 = 2 * a * (2 * a) := by ring
        _ < 2 * a * (3 * (M.prod * u) * u) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        _ = 6 * (a * M.prod * u ^ 2) := by ring
    omega

/-- Exit 7a (internal loop `L.getLast ∣ z^2 + z + 1` for `z ∈ L`, `z ≠ y`, `z ≠ L.getLast`)
annihilation for any `Phi3Chain L` rooted at `y` with `2 * (P.p + 1) < y^2`. -/
private theorem phi3Chain_inner_loop_exfalso {n y z : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {L : List ℕ} (hch : Phi3Chain L) (hhd : L.head (phi3Chain_ne_nil hch) = y)
    (hnd : L.Nodup) (hprime : ∀ x ∈ L, x.Prime ∧ Odd x)
    (hdvd_h : ∀ x ∈ L, x ∣ P.s * P.v ^ 2)
    (hz_mem : z ∈ L) (hz_ney : z ≠ y) (hz_nelast : z ≠ L.getLast (phi3Chain_ne_nil hch))
    (hlast_z : L.getLast (phi3Chain_ne_nil hch) ∣ z ^ 2 + z + 1)
    (hy_big : 2 * (P.p + 1) < y ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hL_prod_le : L.prod ≤ P.s * P.v ^ 2 :=
    Nat.le_of_dvd hh_pos (list_prod_dvd_of_nodup_dvd hnd (fun x hx ↦ (hprime x hx).1) hdvd_h)
  obtain ⟨L₁, L₂, hL_eq⟩ := List.append_of_mem hz_mem
  have hL₁_ne : L₁ ≠ [] := by
    intro h0; subst h0; simp only [List.nil_append] at hL_eq
    have : L.head (phi3Chain_ne_nil hch) = z := by subst hL_eq; rfl
    exact hz_ney (this.symm.trans hhd)
  have hL₂_ne : L₂ ≠ [] := by
    intro h0; subst h0
    have : L.getLast (phi3Chain_ne_nil hch) = z := by
      subst hL_eq; exact List.getLast_append_singleton L₁
    exact hz_nelast this.symm
  have hch_split : Phi3Chain (L₁ ++ z :: L₂) := hL_eq ▸ hch
  obtain ⟨hch₁, hx_z, hch₂⟩ := phi3Chain_split hL₁_ne hch_split
  set x : ℕ := L₁.getLast hL₁_ne
  set w : ℕ := L₂.getLast hL₂_ne
  have hw_eq : w = L.getLast (phi3Chain_ne_nil hch) := by
    dsimp only [w]
    have h1 : (L₁ ++ z :: L₂).getLast (by simp) = L₂.getLast hL₂_ne := by
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      exact List.getLast_cons hL₂_ne
    rw [← h1]; congr 1; exact hL_eq.symm
  have hw_z : w ∣ z ^ 2 + z + 1 := hw_eq ▸ hlast_z
  have hnd_sp : (L₁ ++ z :: L₂).Nodup := hL_eq ▸ hnd
  have hx_new : x ≠ w := by
    intro heq
    have hx_in1 : x ∈ L₁ := List.getLast_mem hL₁_ne
    have hw_in2 : w ∈ z :: L₂ := List.mem_cons_of_mem z (List.getLast_mem hL₂_ne)
    exact (List.nodup_append.mp hnd_sp).2.2 x hx_in1 w hw_in2 heq
  have hx_p : x.Prime := (hprime x (hL_eq ▸ List.mem_append_left _ (List.getLast_mem hL₁_ne))).1
  have hw_p : w.Prime := (hprime w (hL_eq ▸ List.mem_append_right _
    (List.mem_cons_of_mem z (List.getLast_mem hL₂_ne)))).1
  have ⟨hz_p, hz_odd⟩ := hprime z hz_mem
  have hxw_z : x * w ∣ z ^ 2 + z + 1 :=
    ((Nat.coprime_primes hx_p hw_p).mpr hx_new).mul_dvd_of_dvd_of_dvd hx_z hw_z
  have h2xw : 2 * (x * w) < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hz_p hz_odd hxw_z
  have hprime₂ : ∀ t ∈ z :: L₂, t.Prime ∧ Odd t :=
    fun t ht ↦ hprime t (hL_eq ▸ List.mem_append_right _ ht)
  have hlt_cyc : 2 * z < 3 * L₂.prod * w :=
    phi3Chain_head_lt_three_mul_tail_prod hL₂_ne hch₂ hprime₂
  have hz_pos : 0 < z := hz_p.pos
  have h4x_w : (4 * x) * w < (9 * (z * L₂.prod)) * w := by
    calc (4 * x) * w = 2 * (2 * (x * w)) := by ring
      _ < 2 * (3 * z ^ 2) := Nat.mul_lt_mul_of_pos_left h2xw (by decide)
      _ = 3 * z * (2 * z) := by ring
      _ < 3 * z * (3 * L₂.prod * w) := Nat.mul_lt_mul_of_pos_left hlt_cyc (by positivity)
      _ = (9 * (z * L₂.prod)) * w := by ring
  have h4x : 4 * x < 9 * (z * L₂.prod) := Nat.lt_of_mul_lt_mul_right h4x_w
  have hP15 : 15 ≤ z * L₂.prod := by
    cases L₂ with
    | nil => exact (hL₂_ne rfl).elim
    | cons d rest =>
      have hzd : z ≠ d := fun heq ↦
        (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).1 (by simp [heq])
      have hz3 : 3 ≤ z := by have := hz_p.two_le; have := Nat.odd_iff.mp hz_odd; omega
      have ⟨hdp, hdo⟩ := hprime₂ d (by simp)
      have hd3 : 3 ≤ d := by have := hdp.two_le; have := Nat.odd_iff.mp hdo; omega
      have hzd15 : 15 ≤ z * d := by
        have := Nat.odd_iff.mp hz_odd; have := Nat.odd_iff.mp hdo
        by_cases h : z = 3
        · have : 5 ≤ d := by omega
          nlinarith only [h, this]
        · have : 5 ≤ z := by omega
          nlinarith only [hd3, this]
      have hrest_ge1 : 1 ≤ rest.prod :=
        list_prod_pos_of_pos fun u hu ↦ (hprime₂ u (by simp [hu])).1.pos
      simp only [List.prod_cons]
      nlinarith only [hzd15, hrest_ge1]
  have hprime₁ : ∀ t ∈ L₁, t.Prime ∧ Odd t :=
    fun t ht ↦ hprime t (hL_eq ▸ List.mem_append_left _ ht)
  have hhead_lt : 4 * L₁.head hL₁_ne < 9 * (L₁.tail.prod * (z * L₂.prod)) :=
    phi3Chain_prefix_prop hch₁ hprime₁ hx_z hP15 h4x
  have hhd₁ : L₁.head hL₁_ne = y := by
    have h1 : (L₁ ++ z :: L₂).head (by simp [hL₁_ne]) = L₁.head hL₁_ne :=
      List.head_append_of_ne_nil hL₁_ne
    rw [← h1]; exact (by subst hL_eq; exact hhd)
  rw [hhd₁] at hhead_lt
  have hprod_id : y * (L₁.tail.prod * (z * L₂.prod)) = L.prod := by
    rw [hL_eq, List.prod_append, List.prod_cons]
    cases L₁ with
    | nil => exact (hL₁_ne rfl).elim
    | cons a t =>
      simp only [List.head_cons] at hhd₁
      simp only [List.tail_cons, List.prod_cons, hhd₁]
      ring
  have hy_pos : 0 < y := (hprime y (by rw [← hhd]; exact List.head_mem _)).1.pos
  have h8y2 : 8 * y ^ 2 < 18 * L.prod := by
    calc 8 * y ^ 2 = 2 * y * (4 * y) := by ring
      _ < 2 * y * (9 * (L₁.tail.prod * (z * L₂.prod))) :=
          Nat.mul_lt_mul_of_pos_left hhead_lt (by positivity)
      _ = 18 * (y * (L₁.tail.prod * (z * L₂.prod))) := by ring
      _ = 18 * L.prod := by rw [hprod_id]
  omega

/-- Exit 7b (head loop `L.getLast ∣ y^2 + y + 1`) annihilation in `C1.4a` (`r^2 ∣ y^2 + y + 1`). -/
private theorem phi3Chain_head_loop_sq_exfalso {n r y : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {L : List ℕ} (hch : Phi3Chain L) (hhd : L.head (phi3Chain_ne_nil hch) = y)
    (hnd : L.Nodup) (hprime : ∀ x ∈ L, x.Prime ∧ Odd x)
    (hdvd_h : ∀ x ∈ L, x ∣ P.s * P.v ^ 2)
    (hr_p : r.Prime) (hr_nh : ¬ (r ∣ P.s * P.v ^ 2)) (hr2_y : r ^ 2 ∣ y ^ 2 + y + 1)
    (hlast_y : L.getLast (phi3Chain_ne_nil hch) ∣ y ^ 2 + y + 1)
    (h8p_lt_r2 : 8 * P.p < r ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hL_prod_le : L.prod ≤ P.s * P.v ^ 2 :=
    Nat.le_of_dvd hh_pos (list_prod_dvd_of_nodup_dvd hnd (fun x hx ↦ (hprime x hx).1) hdvd_h)
  set w : ℕ := L.getLast (phi3Chain_ne_nil hch)
  have hw_mem : w ∈ L := List.getLast_mem (phi3Chain_ne_nil hch)
  have hw_p : w.Prime := (hprime w hw_mem).1
  have hw_ner : w ≠ r := fun heq ↦ hr_nh (heq ▸ hdvd_h w hw_mem)
  have hcop : Nat.Coprime (r ^ 2) w :=
    ((Nat.coprime_primes hr_p hw_p).mpr hw_ner.symm).pow_left 2
  have hr2w_y : r ^ 2 * w ∣ y ^ 2 + y + 1 := hcop.mul_dvd_of_dvd_of_dvd hr2_y hlast_y
  have hy_mem : y ∈ L := by rw [← hhd]; exact List.head_mem (phi3Chain_ne_nil hch)
  have ⟨hy_p, hy_odd⟩ := hprime y hy_mem
  have h2r2w : 2 * (r ^ 2 * w) < 3 * y ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hy_p hy_odd hr2w_y
  have hsq : 2 * y ^ 2 ≤ 3 * L.prod * w := by
    have h := phi3Chain_universal_sq_bound hch hprime
    rwa [hhd] at h
  have h4r2_w : (4 * r ^ 2) * w < (9 * L.prod) * w := by
    calc (4 * r ^ 2) * w = 2 * (2 * (r ^ 2 * w)) := by ring
      _ < 2 * (3 * y ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2w (by decide)
      _ = 3 * (2 * y ^ 2) := by ring
      _ ≤ 3 * (3 * L.prod * w) := Nat.mul_le_mul_left 3 hsq
      _ = (9 * L.prod) * w := by ring
  have h4r2 : 4 * r ^ 2 < 9 * L.prod := Nat.lt_of_mul_lt_mul_right h4r2_w
  omega

/-! ### Block 3 — Bundled `C1` Context (`225 ≤ P.p`) & Subcase Engines -/

private structure C1Ctx (n q r : ℕ) where
  hodd : Odd n
  hperf : Nat.Perfect n
  P : OddPerfectParams n
  hα1 : P.α = 1
  hp225 : 225 ≤ P.p
  hq_mem : q ∈ P.m.primeFactors
  he1 : P.m.factorization q = 1
  hr_mem : r ∈ P.m.primeFactors
  hr_neq : r ≠ q
  hf1 : P.m.factorization r = 1
  hq_nh : ¬ (q ∣ P.s * P.v ^ 2)
  hr_nh : ¬ (r ∣ P.s * P.v ^ 2)
  k : ℕ
  j : ℕ
  hk3 : 3 ≤ k
  hj3 : 3 ≤ j
  hk_eq : q ^ 2 + q + 1 = k * P.p
  hj_eq : r ^ 2 + r + 1 = j * q ^ 2
  hq19 : 19 ≤ q
  hr33 : 33 ≤ r
  h361 : 361 * P.p ≤ 127 * q ^ 2
  h361k : 361 * (k * P.p) ≤ 381 * q ^ 2
  h3q2 : 3 * q ^ 2 < 2 * r ^ 2
  h82p : 82 * P.p < 10 * r ^ 2

private def C1Ctx.h {n q r : ℕ} (C : C1Ctx n q r) : ℕ := C.P.s * C.P.v ^ 2
private def C1Ctx.S {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ := (C.P.m.primeFactors.erase q).erase r
private def C1Ctx.f {n q r : ℕ} (C : C1Ctx n q r) (x : ℕ) : ℕ :=
  σ 1 (x ^ (2 * C.P.m.factorization x))
private def C1Ctx.S_ge2 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S.filter (fun x ↦ 2 ≤ C.P.m.factorization x)
private def C1Ctx.S_eq1 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S.filter (fun x ↦ ¬ (2 ≤ C.P.m.factorization x))
private def C1Ctx.S_h1 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S_eq1.filter (fun x ↦ x ∣ C.h)
private def C1Ctx.S_w1 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S_eq1.filter (fun x ↦ ¬ (x ∣ C.h))
private def C1Ctx.S_s1 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S_h1.filter (fun x ↦ ¬ (x ^ 2 ∣ C.h))
private def C1Ctx.S_v1 {n q r : ℕ} (C : C1Ctx n q r) : Finset ℕ :=
  C.S_h1.filter (fun x ↦ x ^ 2 ∣ C.h)

private theorem C1Ctx.hq_p {n q r : ℕ} (C : C1Ctx n q r) : q.Prime :=
  Nat.prime_of_mem_primeFactors C.hq_mem

private theorem C1Ctx.hr_p {n q r : ℕ} (C : C1Ctx n q r) : r.Prime :=
  Nat.prime_of_mem_primeFactors C.hr_mem

private theorem C1Ctx.hr_odd {n q r : ℕ} (C : C1Ctx n q r) : Odd r :=
  odd_of_mem_m_primeFactors_oc C.hodd C.P C.hr_mem

private theorem C1Ctx.h8p_lt_r2 {n q r : ℕ} (C : C1Ctx n q r) : 8 * C.P.p < r ^ 2 := by
  have := C.h82p; omega

private theorem C1Ctx.two_p1_lt_sq {n q r x : ℕ} (C : C1Ctx n q r) (hx : r < 2 * x) :
    2 * (C.P.p + 1) < x ^ 2 := by
  have hr2 : r ^ 2 < 4 * x ^ 2 := by
    calc r ^ 2 < (2 * x) ^ 2 := Nat.pow_lt_pow_left hx (by decide)
      _ = 4 * x ^ 2 := by ring
  have h82 := C.h82p
  have hp225 := C.hp225
  omega

private theorem C1Ctx.S_mem {n q r x : ℕ} (C : C1Ctx n q r) (hx : x ∈ C.S) :
    x ∈ C.P.m.primeFactors :=
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)

private theorem C1Ctx.S_neq {n q r x : ℕ} (C : C1Ctx n q r) (hx : x ∈ C.S) : x ≠ q :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1

private theorem C1Ctx.S_ner {n q r x : ℕ} (C : C1Ctx n q r) (hx : x ∈ C.S) : x ≠ r :=
  (Finset.mem_erase.mp hx).1

private theorem C1Ctx.Seq1_e {n q r x : ℕ} (C : C1Ctx n q r) (hx : x ∈ C.S_eq1) :
    C.P.m.factorization x = 1 := by
  have hx_mem : x ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hx).1
  have hm_pos : 0 < C.P.m := m_pos_oc C.P
  have hx_ge1 : 1 ≤ C.P.m.factorization x :=
    ((Nat.prime_of_mem_primeFactors hx_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors hx_mem)
  have hnot2 := (Finset.mem_filter.mp hx).2
  omega

private theorem C1Ctx.Seq1_f {n q r x : ℕ} (C : C1Ctx n q r) (hx : x ∈ C.S_eq1) :
    C.f x = x ^ 2 + x + 1 := by
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (C.S_mem (Finset.mem_filter.mp hx).1)
  dsimp only [C1Ctx.f]
  rw [C.Seq1_e hx, mul_one, sigma_one_prime_sq_c1s hx_p]

private theorem C1Ctx.Sw1_info {n q r a : ℕ} (C : C1Ctx n q r) (ha : a ∈ C.S_w1) :
    a ∈ C.P.m.primeFactors ∧ a.Prime ∧ Odd a ∧ a ≠ q ∧ a ≠ r ∧ ¬ (a ∣ C.P.s * C.P.v ^ 2) := by
  have ha_eq1 : a ∈ C.S_eq1 := (Finset.mem_filter.mp ha).1
  have ha_S : a ∈ C.S := (Finset.mem_filter.mp ha_eq1).1
  have ha_mem : a ∈ C.P.m.primeFactors := C.S_mem ha_S
  exact ⟨ha_mem, Nat.prime_of_mem_primeFactors ha_mem,
    odd_of_mem_m_primeFactors_oc C.hodd C.P ha_mem, C.S_neq ha_S, C.S_ner ha_S,
    (Finset.mem_filter.mp ha).2⟩

private theorem C1Ctx.Ss1_info {n q r y : ℕ} (C : C1Ctx n q r) (hy : y ∈ C.S_s1) :
    y ∈ C.P.m.primeFactors ∧ y.Prime ∧ Odd y ∧ y ≠ q ∧ y ≠ r ∧
      (y ∣ C.P.s * C.P.v ^ 2) ∧ ¬ (y ^ 2 ∣ C.P.s * C.P.v ^ 2) := by
  have hy_h1 : y ∈ C.S_h1 := (Finset.mem_filter.mp hy).1
  have hy_eq1 : y ∈ C.S_eq1 := (Finset.mem_filter.mp hy_h1).1
  have hy_S : y ∈ C.S := (Finset.mem_filter.mp hy_eq1).1
  have hy_mem : y ∈ C.P.m.primeFactors := C.S_mem hy_S
  exact ⟨hy_mem, Nat.prime_of_mem_primeFactors hy_mem,
    odd_of_mem_m_primeFactors_oc C.hodd C.P hy_mem, C.S_neq hy_S, C.S_ner hy_S,
    (Finset.mem_filter.mp hy_h1).2, (Finset.mem_filter.mp hy).2⟩

private theorem C1Ctx.Sv1_info {n q r z : ℕ} (C : C1Ctx n q r) (hz : z ∈ C.S_v1) :
    z ∈ C.P.m.primeFactors ∧ z.Prime ∧ Odd z ∧ z ^ 2 ∣ C.P.s * C.P.v ^ 2 := by
  have hz_h1 : z ∈ C.S_h1 := (Finset.mem_filter.mp hz).1
  have hz_S : z ∈ C.S := (Finset.mem_filter.mp (Finset.mem_filter.mp hz_h1).1).1
  have hz_mem : z ∈ C.P.m.primeFactors := C.S_mem hz_S
  exact ⟨hz_mem, Nat.prime_of_mem_primeFactors hz_mem,
    odd_of_mem_m_primeFactors_oc C.hodd C.P hz_mem, (Finset.mem_filter.mp hz).2⟩

private theorem C1Ctx.index_fac {n q r : ℕ} (C : C1Ctx n q r) :
    C.P.index = C.k * (r ^ 2 + r + 1) * ∏ x ∈ C.S, C.f x := by
  obtain ⟨_, _, _, hσm_eq⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hr_er : r ∈ C.P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨C.hr_neq, C.hr_mem⟩
  refine Nat.eq_of_mul_eq_mul_left C.P.hp_prime.pos ?_
  calc C.P.p * C.P.index = σ 1 (C.P.m ^ 2) := hσm_eq.symm
    _ = ∏ x ∈ C.P.m.primeFactors, C.f x := sigma_m_prod_c1s C.P
    _ = C.f q * ∏ x ∈ C.P.m.primeFactors.erase q, C.f x :=
        (Finset.mul_prod_erase C.P.m.primeFactors C.f C.hq_mem).symm
    _ = C.f q * (C.f r * ∏ x ∈ C.S, C.f x) := by
        dsimp only [C1Ctx.S]; rw [Finset.mul_prod_erase _ C.f hr_er]
    _ = (C.k * C.P.p) * ((r ^ 2 + r + 1) * ∏ x ∈ C.S, C.f x) := by
        dsimp only [C1Ctx.f]
        rw [C.he1, C.hf1, mul_one, sigma_one_prime_sq_c1s C.hq_p,
          sigma_one_prime_sq_c1s C.hr_p, C.hk_eq]
    _ = C.P.p * (C.k * (r ^ 2 + r + 1) * ∏ x ∈ C.S, C.f x) := by ring

private theorem C1Ctx.pqr_lt {n q r : ℕ} (C : C1Ctx n q r) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 < 2 * n := by
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {q, r} ∅
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun _ hy ↦ (Finset.notMem_empty _ hy).elim)
  rw [Finset.prod_pair C.hr_neq.symm, Finset.prod_empty, mul_one] at h
  linarith only [h]

private theorem C1Ctx.pqr_w_lt {n q r a : ℕ} (C : C1Ctx n q r) (ha : a ∈ C.S_w1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 < 2 * n := by
  obtain ⟨ha_mem, _, _, ha_neq, ha_ner, ha_nh⟩ := C.Sw1_info ha
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {a, q, r} ∅
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha_mem, ha_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun _ hy ↦ (Finset.notMem_empty _ hy).elim)
  have ha_not : a ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha_neq, ha_ner⟩
  rw [Finset.prod_insert ha_not, Finset.prod_pair C.hr_neq.symm, Finset.prod_empty, mul_one] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 = C.P.p ^ 2 * (a ^ 2 * (q ^ 2 * r ^ 2)) := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_ww_lt {n q r a b : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hb : b ∈ C.S_w1) (hab : a ≠ b) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * b ^ 2 < 2 * n := by
  obtain ⟨ha_mem, _, _, ha_neq, ha_ner, ha_nh⟩ := C.Sw1_info ha
  obtain ⟨hb_mem, _, _, hb_neq, hb_ner, hb_nh⟩ := C.Sw1_info hb
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {a, b, q, r} ∅
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ha_mem, ha_nh⟩
      · exact ⟨hb_mem, hb_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun _ hy ↦ (Finset.notMem_empty _ hy).elim)
  have ha_not : a ∉ ({b, q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, ha_neq, ha_ner⟩
  have hb_not : b ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb_neq, hb_ner⟩
  rw [Finset.prod_insert ha_not, Finset.prod_insert hb_not, Finset.prod_pair C.hr_neq.symm,
    Finset.prod_empty, mul_one] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * b ^ 2
      = C.P.p ^ 2 * (a ^ 2 * (b ^ 2 * (q ^ 2 * r ^ 2))) := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_ws_lt {n q r a y : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hy : y ∈ C.S_s1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y < 2 * n := by
  obtain ⟨ha_mem, _, _, ha_neq, ha_ner, ha_nh⟩ := C.Sw1_info ha
  obtain ⟨hy_mem, _, _, _, _, hy_h, hy_n2⟩ := C.Ss1_info hy
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {a, q, r} {y}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha_mem, ha_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact ⟨hy_mem, hy_h, hy_n2⟩)
  have ha_not : a ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha_neq, ha_ner⟩
  rw [Finset.prod_insert ha_not, Finset.prod_pair C.hr_neq.symm, Finset.prod_singleton] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y = C.P.p ^ 2 * (a ^ 2 * (q ^ 2 * r ^ 2)) * y := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_wws_lt {n q r a u y : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hu : u ∈ C.S_w1) (hau : a ≠ u) (hy : y ∈ C.S_s1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * u ^ 2 < 2 * n := by
  obtain ⟨ha_mem, _, _, ha_neq, ha_ner, ha_nh⟩ := C.Sw1_info ha
  obtain ⟨hu_mem, _, _, hu_neq, hu_ner, hu_nh⟩ := C.Sw1_info hu
  obtain ⟨hy_mem, _, _, _, _, hy_h, hy_n2⟩ := C.Ss1_info hy
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {a, u, q, r} {y}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ha_mem, ha_nh⟩
      · exact ⟨hu_mem, hu_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact ⟨hy_mem, hy_h, hy_n2⟩)
  have ha_not : a ∉ ({u, q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hau, ha_neq, ha_ner⟩
  have hu_not : u ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hu_neq, hu_ner⟩
  rw [Finset.prod_insert ha_not, Finset.prod_insert hu_not, Finset.prod_pair C.hr_neq.symm,
    Finset.prod_singleton] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * u ^ 2
      = C.P.p ^ 2 * (a ^ 2 * (u ^ 2 * (q ^ 2 * r ^ 2))) * y := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_wss_lt {n q r a y z : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hy : y ∈ C.S_s1) (hz : z ∈ C.S_s1) (hyz : y ≠ z) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * z < 2 * n := by
  obtain ⟨ha_mem, _, _, ha_neq, ha_ner, ha_nh⟩ := C.Sw1_info ha
  obtain ⟨hy_mem, _, _, _, _, hy_h, hy_n2⟩ := C.Ss1_info hy
  obtain ⟨hz_mem, _, _, _, _, hz_h, hz_n2⟩ := C.Ss1_info hz
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {a, q, r} {y, z}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha_mem, ha_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hy_mem, hy_h, hy_n2⟩
      · exact ⟨hz_mem, hz_h, hz_n2⟩)
  have ha_not : a ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha_neq, ha_ner⟩
  rw [Finset.prod_insert ha_not, Finset.prod_pair C.hr_neq.symm, Finset.prod_pair hyz] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * z
      = C.P.p ^ 2 * (a ^ 2 * (q ^ 2 * r ^ 2)) * (y * z) := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_ss_lt {n q r y₁ y₂ : ℕ} (C : C1Ctx n q r)
    (hy₁ : y₁ ∈ C.S_s1) (hy₂ : y₂ ∈ C.S_s1) (hne : y₁ ≠ y₂) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ < 2 * n := by
  obtain ⟨hy1_mem, _, _, _, _, hy1_h, hy1_n2⟩ := C.Ss1_info hy₁
  obtain ⟨hy2_mem, _, _, _, _, hy2_h, hy2_n2⟩ := C.Ss1_info hy₂
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {q, r} {y₁, y₂}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hy1_mem, hy1_h, hy1_n2⟩
      · exact ⟨hy2_mem, hy2_h, hy2_n2⟩)
  rw [Finset.prod_pair C.hr_neq.symm, Finset.prod_pair hne] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ = C.P.p ^ 2 * (q ^ 2 * r ^ 2) * (y₁ * y₂) := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_s_lt {n q r y : ℕ} (C : C1Ctx n q r) (hy : y ∈ C.S_s1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * y < 2 * n := by
  obtain ⟨hy_mem, _, _, _, _, hy_h, hy_n2⟩ := C.Ss1_info hy
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {q, r} {y}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hy_mem, hy_h, hy_n2⟩)
  rw [Finset.prod_pair C.hr_neq.symm, Finset.prod_singleton] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * y = C.P.p ^ 2 * (q ^ 2 * r ^ 2) * y := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_ssw_lt {n q r y₁ y₂ u : ℕ} (C : C1Ctx n q r)
    (hy₁ : y₁ ∈ C.S_s1) (hy₂ : y₂ ∈ C.S_s1) (hne : y₁ ≠ y₂) (hu : u ∈ C.S_w1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ * u ^ 2 < 2 * n := by
  obtain ⟨hu_mem, _, _, hu_neq, hu_ner, hu_nh⟩ := C.Sw1_info hu
  obtain ⟨hy1_mem, _, _, _, _, hy1_h, hy1_n2⟩ := C.Ss1_info hy₁
  obtain ⟨hy2_mem, _, _, _, _, hy2_h, hy2_n2⟩ := C.Ss1_info hy₂
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {u, q, r} {y₁, y₂}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hu_mem, hu_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hy1_mem, hy1_h, hy1_n2⟩
      · exact ⟨hy2_mem, hy2_h, hy2_n2⟩)
  have hu_not : u ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hu_neq, hu_ner⟩
  rw [Finset.prod_insert hu_not, Finset.prod_pair C.hr_neq.symm, Finset.prod_pair hne] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ * u ^ 2
      = C.P.p ^ 2 * (u ^ 2 * (q ^ 2 * r ^ 2)) * (y₁ * y₂) := by ring
    _ < 2 * n := h

private theorem prod_toFinset_eq_list_prod {L : List ℕ} (hnd : L.Nodup) :
    ∏ x ∈ L.toFinset, x = L.prod := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by rw [List.mem_toFinset]; exact hnd.1),
      List.prod_cons, ih hnd.2]

private theorem C1Ctx.pqr_chain_lt {n q r : ℕ} (C : C1Ctx n q r)
    {L : List ℕ} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C.S_s1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod < 2 * n := by
  classical
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {q, r} L.toFinset
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by
      obtain ⟨h1, _, _, _, _, h2, h3⟩ := C.Ss1_info (hsub w (List.mem_toFinset.mp hw))
      exact ⟨h1, h2, h3⟩)
  rw [Finset.prod_pair C.hr_neq.symm, prod_toFinset_eq_list_prod hnd] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod = C.P.p ^ 2 * (q ^ 2 * r ^ 2) * L.prod := by ring
    _ < 2 * n := h

private theorem C1Ctx.pqr_chain_w_lt {n q r u : ℕ} (C : C1Ctx n q r)
    {L : List ℕ} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C.S_s1) (hu : u ∈ C.S_w1) :
    C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod * u ^ 2 < 2 * n := by
  classical
  obtain ⟨hu_mem, _, _, hu_neq, hu_ner, hu_nh⟩ := C.Sw1_info hu
  have h := p_sq_mul_prod_w_sq_mul_prod_s_lt_two_n C.P C.hα1 {u, q, r} L.toFinset
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hu_mem, hu_nh⟩
      · exact ⟨C.hq_mem, C.hq_nh⟩
      · exact ⟨C.hr_mem, C.hr_nh⟩)
    (fun w hw ↦ by
      obtain ⟨h1, _, _, _, _, h2, h3⟩ := C.Ss1_info (hsub w (List.mem_toFinset.mp hw))
      exact ⟨h1, h2, h3⟩)
  have hu_not : u ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hu_neq, hu_ner⟩
  rw [Finset.prod_insert hu_not, Finset.prod_pair C.hr_neq.symm,
    prod_toFinset_eq_list_prod hnd] at h
  calc C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod * u ^ 2
      = C.P.p ^ 2 * (u ^ 2 * (q ^ 2 * r ^ 2)) * L.prod := by ring
    _ < 2 * n := h

/-- Exhaustive 6-way decomposition of `x ∣ C.P.index` for any `x ∈ C.S_eq1`. -/
private theorem C1Ctx.prime_dvd_index_cases {n q r x : ℕ} (C : C1Ctx n q r)
    (hx : x ∈ C.S_eq1) (hdvd : x ∣ C.P.index) :
    (x ∣ C.k) ∨ (x ∣ r ^ 2 + r + 1) ∨ (∃ u ∈ C.S_ge2, x ∣ C.f u) ∨
    (∃ u ∈ C.S_w1.erase x, x ∣ u ^ 2 + u + 1) ∨
    (∃ z ∈ C.S_s1.erase x, x ∣ z ^ 2 + z + 1) ∨
    (∃ z ∈ C.S_v1, x ∣ z ^ 2 + z + 1) := by
  classical
  have hx_S : x ∈ C.S := (Finset.mem_filter.mp hx).1
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors (C.S_mem hx_S)
  rw [C.index_fac] at hdvd
  rcases hx_p.dvd_mul.mp hdvd with hkr | hprod
  · rcases hx_p.dvd_mul.mp hkr with hxk | hxr
    · exact Or.inl hxk
    · exact Or.inr (Or.inl hxr)
  · rw [← Finset.mul_prod_erase C.S C.f hx_S, C.Seq1_f hx] at hprod
    have hrest : x ∣ ∏ u ∈ C.S.erase x, C.f u :=
      (coprime_prime_quad_c1s hx_p).dvd_of_dvd_mul_left hprod
    obtain ⟨u, hu_er, hxu⟩ := prime_dvd_finset_prod_c1s (C.S.erase x) C.f hx_p hrest
    have hu_ne : u ≠ x := (Finset.mem_erase.mp hu_er).1
    have hu_S : u ∈ C.S := (Finset.mem_erase.mp hu_er).2
    by_cases h2 : 2 ≤ C.P.m.factorization u
    · exact Or.inr (Or.inr (Or.inl ⟨u, Finset.mem_filter.mpr ⟨hu_S, h2⟩, hxu⟩))
    · have hu_eq1 : u ∈ C.S_eq1 := Finset.mem_filter.mpr ⟨hu_S, h2⟩
      rw [C.Seq1_f hu_eq1] at hxu
      by_cases huh : u ∣ C.h
      · have hu_h1 : u ∈ C.S_h1 := Finset.mem_filter.mpr ⟨hu_eq1, huh⟩
        by_cases hu2 : u ^ 2 ∣ C.h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, Finset.mem_filter.mpr ⟨hu_h1, hu2⟩, hxu⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_filter.mpr ⟨hu_h1, hu2⟩⟩, hxu⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_filter.mpr ⟨hu_eq1, huh⟩⟩, hxu⟩)))

/-- Exhaustive 5-way decomposition of `a^2 ∣ C.P.index` for any `a ∈ C.S_w1`. -/
private theorem C1Ctx.prime_sq_dvd_index_cases {n q r a : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) :
    (a ∣ C.k) ∨ (a ∣ r ^ 2 + r + 1) ∨ (∃ u ∈ C.S_ge2, a ∣ C.f u) ∨
    (∃ u ∈ C.S_w1.erase a, a ∣ u ^ 2 + u + 1) ∨
    (a ^ 2 ∣ ∏ z ∈ C.S_h1, (z ^ 2 + z + 1)) := by
  classical
  have ha_eq1 : a ∈ C.S_eq1 := (Finset.mem_filter.mp ha).1
  have ha_S : a ∈ C.S := (Finset.mem_filter.mp ha_eq1).1
  obtain ⟨ha_mem, ha_p, _, _, _, ha_nh⟩ := C.Sw1_info ha
  have ha2_idx : a ^ 2 ∣ C.P.index := prime_sq_dvd_index_of_ndvd_h_c1s C.P C.hα1 ha_mem ha_nh
  rw [C.index_fac] at ha2_idx
  by_cases hak : a ∣ C.k
  · exact Or.inl hak
  by_cases har : a ∣ r ^ 2 + r + 1
  · exact Or.inr (Or.inl har)
  by_cases hge2 : ∃ u ∈ C.S_ge2, a ∣ C.f u
  · exact Or.inr (Or.inr (Or.inl hge2))
  by_cases hw1 : ∃ u ∈ C.S_w1.erase a, a ∣ u ^ 2 + u + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl hw1)))
  right; right; right; right
  have ha2_S : a ^ 2 ∣ ∏ x ∈ C.S, C.f x := by
    have hcop1 : Nat.Coprime (a ^ 2) C.k := (ha_p.coprime_iff_not_dvd.mpr hak).pow_left 2
    have hcop2 : Nat.Coprime (a ^ 2) (r ^ 2 + r + 1) := (ha_p.coprime_iff_not_dvd.mpr har).pow_left 2
    exact (hcop1.mul_right hcop2).dvd_of_dvd_mul_left ha2_idx
  have hS_split1 : (∏ x ∈ C.S_ge2, C.f x) * (∏ x ∈ C.S_eq1, C.f x) = ∏ x ∈ C.S, C.f x :=
    Finset.prod_filter_mul_prod_filter_not C.S (fun x ↦ 2 ≤ C.P.m.factorization x) C.f
  have hS_split2 : (∏ x ∈ C.S_h1, C.f x) * (∏ x ∈ C.S_w1, C.f x) = ∏ x ∈ C.S_eq1, C.f x :=
    Finset.prod_filter_mul_prod_filter_not C.S_eq1 (fun x ↦ x ∣ C.h) C.f
  have hna_ge2 : ¬ (a ∣ ∏ x ∈ C.S_ge2, C.f x) := fun hdvd ↦
    hge2 (prime_dvd_finset_prod_c1s C.S_ge2 C.f ha_p hdvd)
  have hna_w1 : ¬ (a ∣ ∏ x ∈ C.S_w1, C.f x) := by
    intro hdvd
    rw [← Finset.mul_prod_erase C.S_w1 C.f ha, C.Seq1_f ha_eq1] at hdvd
    have hrest : a ∣ ∏ u ∈ C.S_w1.erase a, C.f u :=
      (coprime_prime_quad_c1s ha_p).dvd_of_dvd_mul_left hdvd
    obtain ⟨u, hu_er, hau⟩ := prime_dvd_finset_prod_c1s (C.S_w1.erase a) C.f ha_p hrest
    rw [C.Seq1_f (Finset.mem_filter.mp (Finset.mem_erase.mp hu_er).2).1] at hau
    exact hw1 ⟨u, hu_er, hau⟩
  have ha2_eq1 : a ^ 2 ∣ ∏ x ∈ C.S_eq1, C.f x :=
    ((ha_p.coprime_iff_not_dvd.mpr hna_ge2).pow_left 2).dvd_of_dvd_mul_left (hS_split1.symm ▸ ha2_S)
  have ha2_h1 : a ^ 2 ∣ ∏ x ∈ C.S_h1, C.f x :=
    ((ha_p.coprime_iff_not_dvd.mpr hna_w1).pow_left 2).dvd_of_dvd_mul_right (hS_split2.symm ▸ ha2_eq1)
  have hcongr : ∏ x ∈ C.S_h1, C.f x = ∏ x ∈ C.S_h1, (x ^ 2 + x + 1) :=
    Finset.prod_congr rfl fun x hx ↦ C.Seq1_f (Finset.mem_filter.mp hx).1
  rwa [hcongr] at ha2_h1

/-- Shared branch: ANY `x` with `r < 2 * x` and `x ∣ C.k` yields `(radical n) ^ 92 < n ^ 55`. -/
private theorem c1_sub_of_dvd_k {n q r x : ℕ} (C : C1Ctx n q r)
    (hx_big : r < 2 * x) (hxk : x ∣ C.k) :
    (radical n) ^ 62 < n ^ 37 := by
  have hx_le : x ≤ C.k := Nat.le_of_dvd (by have := C.hk3; omega) hxk
  have h361r : 361 * r * C.P.p < 762 * q ^ 2 := by
    calc 361 * r * C.P.p < 361 * (2 * x) * C.P.p :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hx_big (by decide)) C.P.hp_prime.pos
      _ = 2 * (361 * (x * C.P.p)) := by ring
      _ ≤ 2 * (361 * (C.k * C.P.p)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 361 (Nat.mul_le_mul_right C.P.p hx_le))
      _ ≤ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left 2 C.h361k
      _ = 762 * q ^ 2 := by ring
  have hp6 : 361 ^ 4 * 3 ^ 3 * C.P.p ^ 6 < 762 ^ 4 * 2 ^ 3 * 2 * n := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r ^ 6) ?_
    have hA := Nat.pow_lt_pow_left h361r (by decide : 4 ≠ 0)
    have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 3 ≠ 0)
    have hC := C.pqr_lt
    calc (q ^ 8 * r ^ 6) * (361 ^ 4 * 3 ^ 3 * C.P.p ^ 6)
        = (361 * r * C.P.p) ^ 4 * ((3 * q ^ 2) ^ 3 * (C.P.p ^ 2 * q ^ 2 * r ^ 2)) := by ring
      _ < (762 * q ^ 2) ^ 4 * ((2 * r ^ 2) ^ 3 * (2 * n)) :=
          Nat.mul_lt_mul_of_lt_of_lt hA (Nat.mul_lt_mul_of_lt_of_lt hB hC)
      _ = (q ^ 8 * r ^ 6) * (762 ^ 4 * 2 ^ 3 * 2 * n) := by ring
  exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp6)
    (by decide) (by decide) (by norm_num)

/-- Shared `V₁` depth-1 exclusion: `y ∈ S_s1`, `z ∈ S_v1`, `r < 2 * y`, `y ∣ z^2+z+1` is `False`. -/
private theorem c1_v1_depth1_exfalso {n q r y z : ℕ} (C : C1Ctx n q r)
    (hy : y ∈ C.S_s1) (hz : z ∈ C.S_v1) (hy_big : r < 2 * y) (hyz : y ∣ z ^ 2 + z + 1) :
    False := by
  obtain ⟨_, hy_p, _, _, _, hy_h, hy_n2⟩ := C.Ss1_info hy
  obtain ⟨_, hz_p, hz_odd, hz2_h⟩ := C.Sv1_info hz
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hh_pos : 0 < C.P.s * C.P.v ^ 2 := Nat.mul_pos C.P.hs_pos (pow_pos C.P.hv_pos 2)
  have hy_nez : y ≠ z := fun heq ↦ hy_n2 (heq ▸ hz2_h)
  have hcop : Nat.Coprime y (z ^ 2) := ((Nat.coprime_primes hy_p hz_p).mpr hy_nez).pow_right 2
  have hyz2_le : y * z ^ 2 ≤ C.P.s * C.P.v ^ 2 :=
    Nat.le_of_dvd hh_pos (hcop.mul_dvd_of_dvd_of_dvd hy_h hz2_h)
  have h2y : 2 * y < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hz_p hz_odd hyz
  have hy_pos : 0 < y := hy_p.pos
  have h4y2 : 4 * y ^ 2 < 6 * (y * z ^ 2) := by
    calc 4 * y ^ 2 = 2 * y * (2 * y) := by ring
      _ < 2 * y * (3 * z ^ 2) := Nat.mul_lt_mul_of_pos_left h2y (by positivity)
      _ = 6 * (y * z ^ 2) := by ring
  have hy_sq := C.two_p1_lt_sq hy_big
  omega

/-- Unified Subcases **C1.3a** and **C1.3c (`y < a`)**: any `a ∈ C.S_w1` with `r < 2 * a`. -/
private theorem c1_case_3a_or_3c_small_y {n q r a : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hra : r < 2 * a) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨_, ha_p, _, ha_neq, _, _⟩ := C.Sw1_info ha
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have ha_pos : 0 < a := ha_p.pos
  have hpqra := C.pqr_w_lt ha
  rcases C.prime_sq_dvd_index_cases ha with hak | har | ⟨u, hu_ge2, hau⟩ | ⟨u, hu_er, hau⟩ | ha2_h1
  · exact c1_sub_of_dvd_k C hra hak
  · -- Branch 3.2: `a ∣ r^2 + r + 1` ⇒ `q^2 * a ∣ r^2 + r + 1` ⇒ `q^2 < 3 * r` ⇒ `E = 7` (`4/7`)
    have hcop : Nat.Coprime (q ^ 2) a := ((Nat.coprime_primes C.hq_p ha_p).mpr ha_neq.symm).pow_left 2
    have hq2a_dvd : q ^ 2 * a ∣ r ^ 2 + r + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd ⟨C.j, by rw [C.hj_eq, mul_comm]⟩ har
    have h2q2a : 2 * (q ^ 2 * a) < 3 * r ^ 2 :=
      two_mul_lt_three_sq_of_dvd_phi3_c1s C.hr_p C.hr_odd hq2a_dvd
    have hq2_lt_3r : q ^ 2 < 3 * r := by
      have hmul : r * q ^ 2 < r * (3 * r) := by
        calc r * q ^ 2 < (2 * a) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hra (by positivity)
          _ = 2 * (q ^ 2 * a) := by ring
          _ < 3 * r ^ 2 := h2q2a
          _ = r * (3 * r) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp7 : 361 ^ 5 * C.P.p ^ 7 < 127 ^ 5 * 3 ^ 4 * 2 ^ 2 * 2 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r ^ 4 * a ^ 2) ?_
      have hA := Nat.pow_le_pow_left C.h361 5
      have hB := Nat.pow_lt_pow_left hq2_lt_3r (by decide : 4 ≠ 0)
      have hC := Nat.pow_lt_pow_left hra (by decide : 2 ≠ 0)
      calc (q ^ 10 * r ^ 4 * a ^ 2) * (361 ^ 5 * C.P.p ^ 7)
          = (361 * C.P.p) ^ 5 * ((q ^ 2) ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2))) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * ((q ^ 2) ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 5 * ((3 * r) ^ 4 * ((2 * a) ^ 2 * (2 * n))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hC hpqra)) (by positivity)
        _ = (q ^ 10 * r ^ 4 * a ^ 2) * (127 ^ 5 * 3 ^ 4 * 2 ^ 2 * 2 * n) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp7)
      (by decide) (by decide) (by norm_num)
  · -- Branch 3.3: `u ∈ S_ge2, a ∣ f u` ⇒ `27 * r < K^4` ⇒ `E = 6`, `K^4` free
    have hu_mem : u ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hu_ge2).1
    have heu2 : 2 ≤ C.P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
    have h54a : 54 * a < (C.P.m / radical C.P.m) ^ 4 :=
      uniform_fiftyfour_lt_K_pow4_c1s C.hodd C.hperf C.P hu_mem heu2 hau
    have h27r : 27 * r < (C.P.m / radical C.P.m) ^ 4 := by omega
    have hPpos : 0 < C.P.p := C.P.hp_prime.pos
    have hpqr4 : C.P.p ^ 2 * q ^ 2 * r ^ 4 < 8 * n := by
      have hr2_lt : r ^ 2 < 4 * a ^ 2 := by
        calc r ^ 2 < (2 * a) ^ 2 := Nat.pow_lt_pow_left hra (by decide)
          _ = 4 * a ^ 2 := by ring
      calc C.P.p ^ 2 * q ^ 2 * r ^ 4 = (C.P.p ^ 2 * q ^ 2 * r ^ 2) * r ^ 2 := by ring
        _ < (C.P.p ^ 2 * q ^ 2 * r ^ 2) * (4 * a ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr2_lt (by positivity)
        _ = 4 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2) := by ring
        _ < 4 * (2 * n) := Nat.mul_lt_mul_of_pos_left hpqra (by decide)
        _ = 8 * n := by ring
    have hp6 : 361 ^ 4 * 3 ^ 3 * 27 ^ 2 * C.P.p ^ 6 <
        127 ^ 4 * 2 ^ 3 * 8 * n * (C.P.m / radical C.P.m) ^ 8 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r ^ 6) ?_
      have hA := Nat.pow_le_pow_left C.h361 4
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 3 ≠ 0)
      have hC := Nat.pow_lt_pow_left h27r (by decide : 2 ≠ 0)
      calc (q ^ 8 * r ^ 6) * (361 ^ 4 * 3 ^ 3 * 27 ^ 2 * C.P.p ^ 6)
          = (361 * C.P.p) ^ 4 * ((3 * q ^ 2) ^ 3 * ((27 * r) ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 4))) := by ring
        _ ≤ (127 * q ^ 2) ^ 4 * ((3 * q ^ 2) ^ 3 * ((27 * r) ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 4))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 4 * ((2 * r ^ 2) ^ 3 * (((C.P.m / radical C.P.m) ^ 4) ^ 2 * (8 * n))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hC hpqr4)) (by positivity)
        _ = (q ^ 8 * r ^ 6) * (127 ^ 4 * 2 ^ 3 * 8 * n * (C.P.m / radical C.P.m) ^ 8) := by ring
    exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp6)
      (by decide) (by decide) (by decide) (by norm_num)
  · -- Branch 3.4: `u ∈ S_w1.erase a, a ∣ u^2 + u + 1` ⇒ `r < 3 * u^2` ⇒ `E = 11/2` (`13/22`)
    have hu_nea : u ≠ a := (Finset.mem_erase.mp hu_er).1
    have hu_w1 : u ∈ C.S_w1 := (Finset.mem_erase.mp hu_er).2
    obtain ⟨_, hu_p, hu_odd, _, _, _⟩ := C.Sw1_info hu_w1
    have hu_pos : 0 < u := hu_p.pos
    have hr_lt_3u2 : r < 3 * u ^ 2 :=
      lt_trans hra (two_mul_lt_three_sq_of_dvd_phi3_c1s hu_p hu_odd hau)
    have hpqrau := C.pqr_ww_lt ha hu_w1 hu_nea.symm
    have hp11 : 361 ^ 7 * 3 ^ 5 * C.P.p ^ 11 < 127 ^ 7 * 2 ^ 5 * 2 ^ 4 * 3 ^ 2 * 2 ^ 2 * n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * a ^ 4 * u ^ 4) ?_
      have hA := Nat.pow_le_pow_left C.h361 7
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
      have hC := Nat.pow_lt_pow_left hra (by decide : 4 ≠ 0)
      have hD := Nat.pow_lt_pow_left hr_lt_3u2 (by decide : 2 ≠ 0)
      have hE := Nat.pow_lt_pow_left hpqrau (by decide : 2 ≠ 0)
      calc (q ^ 14 * r ^ 10 * a ^ 4 * u ^ 4) * (361 ^ 7 * 3 ^ 5 * C.P.p ^ 11)
          = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
              (r ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * u ^ 2) ^ 2))) := by ring
        _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
              (r ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * u ^ 2) ^ 2))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
              ((2 * a) ^ 4 * ((3 * u ^ 2) ^ 2 * (2 * n) ^ 2))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE))) (by positivity)
        _ = (q ^ 14 * r ^ 10 * a ^ 4 * u ^ 4) *
              (127 ^ 7 * 2 ^ 5 * 2 ^ 4 * 3 ^ 2 * 2 ^ 2 * n ^ 2) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by norm_num)
  · -- Branch 3.5: `a^2 ∣ ∏ z ∈ S_h1, (z^2 + z + 1)` ⇒ `∃ y ∈ S_s1, a < 2 * y` ⇒ `E = 11/2` (`13/22`)
    have ha2_big : 2 * (C.P.p + 1) < a ^ 2 := C.two_p1_lt_sq hra
    obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc C.P C.hα1
    have hh_pos : 0 < C.P.s * C.P.v ^ 2 := Nat.mul_pos C.P.hs_pos (pow_pos C.P.hv_pos 2)
    have hex_y : ∃ y ∈ C.S_s1, a < 2 * y := by
      rcases prime_sq_dvd_finset_prod_c1s C.S_h1 (fun z ↦ z ^ 2 + z + 1) ha_p ha2_h1 with
        ⟨y, hy_h1, ha2_y⟩ | ⟨x, hx_h1, y, hy_h1, hxy, hax, hay⟩
      · have hy_mem : y ∈ C.P.m.primeFactors :=
          C.S_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hy_h1).1).1
        have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
        have hy_odd : Odd y := odd_of_mem_m_primeFactors_oc C.hodd C.P hy_mem
        have hy3 : 3 ≤ y := by have := hy_p.two_le; have := Nat.odd_iff.mp hy_odd; omega
        have h3a2 : 3 * a ^ 2 < 2 * y ^ 2 :=
          (three_mul_sq_le_quad_of_sq_dvd_c1s hy_odd hy3 ha2_y).2
        have hy_n2 : ¬ (y ^ 2 ∣ C.h) := by
          intro hy2
          have : y ^ 2 ≤ C.P.s * C.P.v ^ 2 := Nat.le_of_dvd hh_pos hy2
          omega
        have ha_lt_y : a < y := by nlinarith only [h3a2]
        exact ⟨y, Finset.mem_filter.mpr ⟨hy_h1, hy_n2⟩, by omega⟩
      · have hpair : ∀ {u v : ℕ}, u ∈ C.S_h1 → v ∈ C.S_h1 → u < v →
            a ∣ u ^ 2 + u + 1 → a ∣ v ^ 2 + v + 1 → ∃ y ∈ C.S_s1, a < 2 * y := by
          intro u v hu hv hlt hau hav
          have hu_mem : u ∈ C.P.m.primeFactors :=
            C.S_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
          have hv_mem : v ∈ C.P.m.primeFactors :=
            C.S_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have ha_2v : a < 2 * v :=
            prime_dvd_quad_pair_lt_two_c1s ha_p (odd_of_mem_m_primeFactors_oc C.hodd C.P hu_mem)
              (odd_of_mem_m_primeFactors_oc C.hodd C.P hv_mem) hlt hau hav
          have hv_n2 : ¬ (v ^ 2 ∣ C.h) := by
            intro hv2
            have hv2_le : v ^ 2 ≤ C.P.s * C.P.v ^ 2 := Nat.le_of_dvd hh_pos hv2
            have ha2_lt : a ^ 2 < 4 * v ^ 2 := by
              calc a ^ 2 < (2 * v) ^ 2 := Nat.pow_lt_pow_left ha_2v (by decide)
                _ = 4 * v ^ 2 := by ring
            omega
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv_n2⟩, ha_2v⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact hpair hx_h1 hy_h1 hlt hax hay
        · exact hpair hy_h1 hx_h1 hgt hay hax
    obtain ⟨y, hy_s1, ha_lt_2y⟩ := hex_y
    have hr_lt_4y : r < 4 * y := by omega
    have hy_pos : 0 < y := (C.Ss1_info hy_s1).2.1.pos
    have hpqray := C.pqr_ws_lt ha hy_s1
    have hp11 : 361 ^ 7 * 3 ^ 5 * C.P.p ^ 11 < 127 ^ 7 * 2 ^ 5 * 2 ^ 4 * 4 ^ 2 * 2 ^ 2 * n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) ?_
      have hA := Nat.pow_le_pow_left C.h361 7
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
      have hC := Nat.pow_lt_pow_left hra (by decide : 4 ≠ 0)
      have hD := Nat.pow_lt_pow_left hr_lt_4y (by decide : 2 ≠ 0)
      have hE := Nat.pow_lt_pow_left hpqray (by decide : 2 ≠ 0)
      calc (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) * (361 ^ 7 * 3 ^ 5 * C.P.p ^ 11)
          = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
              (r ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y) ^ 2))) := by ring
        _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
              (r ^ 4 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y) ^ 2))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
              ((2 * a) ^ 4 * ((4 * y) ^ 2 * (2 * n) ^ 2))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE))) (by positivity)
        _ = (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) *
              (127 ^ 7 * 2 ^ 5 * 2 ^ 4 * 4 ^ 2 * 2 ^ 2 * n ^ 2) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by norm_num)

/-- Subcase **C1.3b**: distinct `a < b` in `C.S_w1` with `r ∣ a^2+a+1` and `r ∣ b^2+b+1`. -/
private theorem c1_case_3b {n q r a b : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hb : b ∈ C.S_w1) (hlt : a < b)
    (hra : r ∣ a ^ 2 + a + 1) (hrb : r ∣ b ^ 2 + b + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨_, ha_p, ha_odd, _, _, _⟩ := C.Sw1_info ha
  obtain ⟨_, hb_p, hb_odd, _, _, _⟩ := C.Sw1_info hb
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have ha_pos : 0 < a := ha_p.pos
  have hb_pos : 0 < b := hb_p.pos
  have h2r_a : 2 * r < 3 * a ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s ha_p ha_odd hra
  have hr_2b : r < 2 * b := prime_dvd_quad_pair_lt_two_c1s C.hr_p ha_odd hb_odd hlt hra hrb
  have hpqrab := C.pqr_ww_lt ha hb hlt.ne
  have hp11 : 361 ^ 7 * 3 ^ 5 * 2 ^ 2 * C.P.p ^ 11 <
      127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 4 * 2 ^ 2 * n ^ 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * a ^ 4 * b ^ 4) ?_
    have hA := Nat.pow_le_pow_left C.h361 7
    have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
    have hC := Nat.pow_lt_pow_left h2r_a (by decide : 2 ≠ 0)
    have hD := Nat.pow_lt_pow_left hr_2b (by decide : 4 ≠ 0)
    have hE := Nat.pow_lt_pow_left hpqrab (by decide : 2 ≠ 0)
    calc (q ^ 14 * r ^ 10 * a ^ 4 * b ^ 4) * (361 ^ 7 * 3 ^ 5 * 2 ^ 2 * C.P.p ^ 11)
        = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
            ((2 * r) ^ 2 * (r ^ 4 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * b ^ 2) ^ 2))) := by ring
      _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
            ((2 * r) ^ 2 * (r ^ 4 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * b ^ 2) ^ 2))) :=
          Nat.mul_le_mul_right _ hA
      _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
            ((3 * a ^ 2) ^ 2 * ((2 * b) ^ 4 * (2 * n) ^ 2))) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_lt_of_lt hB
              (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE))) (by positivity)
      _ = (q ^ 14 * r ^ 10 * a ^ 4 * b ^ 4) *
            (127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 4 * 2 ^ 2 * n ^ 2) := by ring
  exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by norm_num)

/-- Subcase **C1.3c (`a < y`)**: `a ∈ C.S_w1`, `y ∈ C.S_h1`, `a < y`, `r ∣ a^2+a+1`, `r ∣ y^2+y+1`. -/
private theorem c1_case_3c_large_y {n q r a y : ℕ} (C : C1Ctx n q r)
    (ha : a ∈ C.S_w1) (hy : y ∈ C.S_h1) (hlt : a < y)
    (hra : r ∣ a ^ 2 + a + 1) (hry : r ∣ y ^ 2 + y + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  obtain ⟨_, ha_p, ha_odd, _, _, ha_nh⟩ := C.Sw1_info ha
  have hy_eq1 : y ∈ C.S_eq1 := (Finset.mem_filter.mp hy).1
  have hy_mem : y ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hy_eq1).1
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hy_odd : Odd y := odd_of_mem_m_primeFactors_oc C.hodd C.P hy_mem
  have hr_2y : r < 2 * y := prime_dvd_quad_pair_lt_two_c1s C.hr_p ha_odd hy_odd hlt hra hry
  have hy_big : 2 * (C.P.p + 1) < y ^ 2 := C.two_p1_lt_sq hr_2y
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hh_pos : 0 < C.P.s * C.P.v ^ 2 := Nat.mul_pos C.P.hs_pos (pow_pos C.P.hv_pos 2)
  have hy_n2 : ¬ (y ^ 2 ∣ C.h) := by
    intro hy2; have : y ^ 2 ≤ C.P.s * C.P.v ^ 2 := Nat.le_of_dvd hh_pos hy2; omega
  have hy_s1 : y ∈ C.S_s1 := Finset.mem_filter.mpr ⟨hy, hy_n2⟩
  obtain ⟨_, _, _, hy_neq, hy_ner, hy_h, _⟩ := C.Ss1_info hy_s1
  have h2r_a : 2 * r < 3 * a ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s ha_p ha_odd hra
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have ha_pos : 0 < a := ha_p.pos
  have hy_pos : 0 < y := hy_p.pos
  have hpqray := C.pqr_ws_lt ha hy_s1
  have hy_idx : y ∣ C.P.index := prime_dvd_index_of_s1_c1s C.P C.hα1 hy_mem hy_n2
  rcases C.prime_dvd_index_cases hy_eq1 hy_idx with
    hyk | hyr | ⟨u, hu_ge2, hyu⟩ | ⟨u, hu_er, hyu⟩ | ⟨z, hz_er, hyz⟩ | ⟨z, hz_v1, hyz⟩
  · exact c1_sub_of_dvd_k C hr_2y hyk
  · -- Branch 4.2: `y ∣ r^2 + r + 1` ⇒ `q^2 < 3 * r` ⇒ `E = 7` (`4/7`)
    have hcop : Nat.Coprime (q ^ 2) y := ((Nat.coprime_primes C.hq_p hy_p).mpr hy_neq.symm).pow_left 2
    have hq2y : q ^ 2 * y ∣ r ^ 2 + r + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd ⟨C.j, by rw [C.hj_eq, mul_comm]⟩ hyr
    have h2q2y : 2 * (q ^ 2 * y) < 3 * r ^ 2 :=
      two_mul_lt_three_sq_of_dvd_phi3_c1s C.hr_p C.hr_odd hq2y
    have hq2_lt_3r : q ^ 2 < 3 * r := by
      have hmul : r * q ^ 2 < r * (3 * r) := by
        calc r * q ^ 2 < (2 * y) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hr_2y (by positivity)
          _ = 2 * (q ^ 2 * y) := by ring
          _ < 3 * r ^ 2 := h2q2y
          _ = r * (3 * r) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp7 : 361 ^ 5 * 2 * C.P.p ^ 7 < 127 ^ 5 * 3 ^ 4 * 3 * 2 * 2 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r ^ 4 * a ^ 2 * y) ?_
      have hA := Nat.pow_le_pow_left C.h361 5
      have hB := Nat.pow_lt_pow_left hq2_lt_3r (by decide : 4 ≠ 0)
      calc (q ^ 10 * r ^ 4 * a ^ 2 * y) * (361 ^ 5 * 2 * C.P.p ^ 7)
          = (361 * C.P.p) ^ 5 * ((q ^ 2) ^ 4 *
              ((2 * r) * (r * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y)))) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * ((q ^ 2) ^ 4 *
              ((2 * r) * (r * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y)))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 5 * ((3 * r) ^ 4 * ((3 * a ^ 2) * ((2 * y) * (2 * n)))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt h2r_a (Nat.mul_lt_mul_of_lt_of_lt hr_2y hpqray)))
              (by positivity)
        _ = (q ^ 10 * r ^ 4 * a ^ 2 * y) * (127 ^ 5 * 3 ^ 4 * 3 * 2 * 2 * n) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp7)
      (by decide) (by decide) (by norm_num)
  · -- Branch 4.4: `u ∈ S_ge2, y ∣ f u` ⇒ `27 * r < K^4` ⇒ `E = 6`, `K^4` free
    have hu_mem : u ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hu_ge2).1
    have heu2 : 2 ≤ C.P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
    have h54y : 54 * y < (C.P.m / radical C.P.m) ^ 4 :=
      uniform_fiftyfour_lt_K_pow4_c1s C.hodd C.hperf C.P hu_mem heu2 hyu
    have h27r : 27 * r < (C.P.m / radical C.P.m) ^ 4 := by omega
    have hp6 : 361 ^ 4 * 3 ^ 3 * 2 * 27 ^ 2 * C.P.p ^ 6 <
        127 ^ 4 * 2 ^ 3 * 3 * 2 * 2 * n * (C.P.m / radical C.P.m) ^ 8 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r ^ 6 * a ^ 2 * y) ?_
      have hA := Nat.pow_le_pow_left C.h361 4
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 3 ≠ 0)
      have hC := Nat.pow_lt_pow_left h27r (by decide : 2 ≠ 0)
      calc (q ^ 8 * r ^ 6 * a ^ 2 * y) * (361 ^ 4 * 3 ^ 3 * 2 * 27 ^ 2 * C.P.p ^ 6)
          = (361 * C.P.p) ^ 4 * ((3 * q ^ 2) ^ 3 *
              ((2 * r) * (r * ((27 * r) ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y))))) := by ring
        _ ≤ (127 * q ^ 2) ^ 4 * ((3 * q ^ 2) ^ 3 *
              ((2 * r) * (r * ((27 * r) ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y))))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 4 * ((2 * r ^ 2) ^ 3 *
              ((3 * a ^ 2) * ((2 * y) * (((C.P.m / radical C.P.m) ^ 4) ^ 2 * (2 * n))))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt h2r_a
                  (Nat.mul_lt_mul_of_lt_of_lt hr_2y (Nat.mul_lt_mul_of_lt_of_lt hC hpqray))))
              (by positivity)
        _ = (q ^ 8 * r ^ 6 * a ^ 2 * y) *
              (127 ^ 4 * 2 ^ 3 * 3 * 2 * 2 * n * (C.P.m / radical C.P.m) ^ 8) := by ring
    exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp6)
      (by decide) (by decide) (by decide) (by norm_num)
  · -- Branch 4.3 (`u = a`) and Branch 4.5 (`u ∈ S_w1 \ {a}`)
    have hu_w1 : u ∈ C.S_w1 := (Finset.mem_erase.mp hu_er).2
    by_cases hua : u = a
    · -- Branch 4.3: `y ∣ a^2 + a + 1` ⇒ `r * y ∣ a^2 + a + 1` ⇒ `r^2 < 3 * a^2` ⇒ `E = 11/2`
      rw [hua] at hyu
      have hcop : Nat.Coprime r y := (Nat.coprime_primes C.hr_p hy_p).mpr hy_ner.symm
      have hry_a : r * y ∣ a ^ 2 + a + 1 := hcop.mul_dvd_of_dvd_of_dvd hra hyu
      have h2ry : 2 * (r * y) < 3 * a ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s ha_p ha_odd hry_a
      have hr2_lt : r ^ 2 < 3 * a ^ 2 := by
        calc r ^ 2 = r * r := by ring
          _ < r * (2 * y) := Nat.mul_lt_mul_of_pos_left hr_2y hRpos
          _ = 2 * (r * y) := by ring
          _ < 3 * a ^ 2 := h2ry
      have hp11 : 361 ^ 7 * 3 ^ 5 * C.P.p ^ 11 <
          127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 2 * 2 ^ 2 * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) ?_
        have hA := Nat.pow_le_pow_left C.h361 7
        have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
        have hC := Nat.pow_lt_pow_left hr2_lt (by decide : 2 ≠ 0)
        have hD := Nat.pow_lt_pow_left hr_2y (by decide : 2 ≠ 0)
        have hE := Nat.pow_lt_pow_left hpqray (by decide : 2 ≠ 0)
        calc (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) * (361 ^ 7 * 3 ^ 5 * C.P.p ^ 11)
            = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
                ((r ^ 2) ^ 2 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y) ^ 2))) := by ring
          _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
                ((r ^ 2) ^ 2 * (r ^ 2 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y) ^ 2))) :=
              Nat.mul_le_mul_right _ hA
          _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
                ((3 * a ^ 2) ^ 2 * ((2 * y) ^ 2 * (2 * n) ^ 2))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hB
                  (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE)))
                (by positivity)
          _ = (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2) *
                (127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 2 * 2 ^ 2 * n ^ 2) := by ring
      exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by norm_num)
    · -- Branch 4.5: `u ∈ S_w1, u ≠ a, y ∣ u^2 + u + 1` ⇒ `r < 3 * u^2` ⇒ `E = 11/2`
      obtain ⟨_, hu_p, hu_odd, _, _, _⟩ := C.Sw1_info hu_w1
      have hu_pos : 0 < u := hu_p.pos
      have hr_lt_3u2 : r < 3 * u ^ 2 :=
        lt_trans hr_2y (two_mul_lt_three_sq_of_dvd_phi3_c1s hu_p hu_odd hyu)
      have hpqrayu := C.pqr_wws_lt ha hu_w1 (Ne.symm hua) hy_s1
      have hp11 : 361 ^ 7 * 3 ^ 5 * 2 ^ 2 * C.P.p ^ 11 <
          127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 2 * 3 ^ 2 * 2 ^ 2 * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2 * u ^ 4) ?_
        have hA := Nat.pow_le_pow_left C.h361 7
        have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
        have hC := Nat.pow_lt_pow_left h2r_a (by decide : 2 ≠ 0)
        have hD := Nat.pow_lt_pow_left hr_2y (by decide : 2 ≠ 0)
        have hE := Nat.pow_lt_pow_left hr_lt_3u2 (by decide : 2 ≠ 0)
        have hF := Nat.pow_lt_pow_left hpqrayu (by decide : 2 ≠ 0)
        calc (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2 * u ^ 4) * (361 ^ 7 * 3 ^ 5 * 2 ^ 2 * C.P.p ^ 11)
            = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
                ((2 * r) ^ 2 * (r ^ 2 * (r ^ 2 *
                  (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * u ^ 2) ^ 2)))) := by ring
          _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
                ((2 * r) ^ 2 * (r ^ 2 * (r ^ 2 *
                  (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * u ^ 2) ^ 2)))) :=
              Nat.mul_le_mul_right _ hA
          _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
                ((3 * a ^ 2) ^ 2 * ((2 * y) ^ 2 * ((3 * u ^ 2) ^ 2 * (2 * n) ^ 2)))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hB
                  (Nat.mul_lt_mul_of_lt_of_lt hC
                    (Nat.mul_lt_mul_of_lt_of_lt hD (Nat.mul_lt_mul_of_lt_of_lt hE hF))))
                (by positivity)
          _ = (q ^ 14 * r ^ 10 * a ^ 4 * y ^ 2 * u ^ 4) *
                (127 ^ 7 * 2 ^ 5 * 3 ^ 2 * 2 ^ 2 * 3 ^ 2 * 2 ^ 2 * n ^ 2) := by ring
      exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by norm_num)
  · -- Branch 4.6: `z ∈ S_s1.erase y, y ∣ z^2 + z + 1` ⇒ `E = 21/4` (`25/42`)
    have hz_ney : z ≠ y := (Finset.mem_erase.mp hz_er).1
    have hz_s1 : z ∈ C.S_s1 := (Finset.mem_erase.mp hz_er).2
    obtain ⟨_, hz_p, hz_odd, _, _, _, _⟩ := C.Ss1_info hz_s1
    have hz_pos : 0 < z := hz_p.pos
    have h2y_z : 2 * y < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hz_p hz_odd hyz
    have hpqrayz := C.pqr_wss_lt ha hy_s1 hz_s1 hz_ney.symm
    have hp21 : 361 ^ 13 * 3 ^ 9 * 2 ^ 4 * 2 ^ 2 * C.P.p ^ 21 <
        127 ^ 13 * 2 ^ 9 * 3 ^ 4 * 3 ^ 2 * 2 ^ 6 * 2 ^ 4 * n ^ 4 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26 * r ^ 18 * a ^ 8 * y ^ 6 * z ^ 4) ?_
      have hA := Nat.pow_le_pow_left C.h361 13
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 9 ≠ 0)
      have hC := Nat.pow_lt_pow_left h2r_a (by decide : 4 ≠ 0)
      have hD := Nat.pow_lt_pow_left h2y_z (by decide : 2 ≠ 0)
      have hE := Nat.pow_lt_pow_left hr_2y (by decide : 6 ≠ 0)
      have hF := Nat.pow_lt_pow_left hpqrayz (by decide : 4 ≠ 0)
      calc (q ^ 26 * r ^ 18 * a ^ 8 * y ^ 6 * z ^ 4) *
              (361 ^ 13 * 3 ^ 9 * 2 ^ 4 * 2 ^ 2 * C.P.p ^ 21)
          = (361 * C.P.p) ^ 13 * ((3 * q ^ 2) ^ 9 *
              ((2 * r) ^ 4 * ((2 * y) ^ 2 * (r ^ 6 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * z) ^ 4)))) := by ring
        _ ≤ (127 * q ^ 2) ^ 13 * ((3 * q ^ 2) ^ 9 *
              ((2 * r) ^ 4 * ((2 * y) ^ 2 * (r ^ 6 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * a ^ 2 * y * z) ^ 4)))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 13 * ((2 * r ^ 2) ^ 9 *
              ((3 * a ^ 2) ^ 4 * ((3 * z ^ 2) ^ 2 * ((2 * y) ^ 6 * (2 * n) ^ 4)))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt hC
                  (Nat.mul_lt_mul_of_lt_of_lt hD (Nat.mul_lt_mul_of_lt_of_lt hE hF))))
              (by positivity)
        _ = (q ^ 26 * r ^ 18 * a ^ 8 * y ^ 6 * z ^ 4) *
              (127 ^ 13 * 2 ^ 9 * 3 ^ 4 * 3 ^ 2 * 2 ^ 6 * 2 ^ 4 * n ^ 4) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp21 (by decide) (by decide) (by norm_num)
  · exact (c1_v1_depth1_exfalso C hy_s1 hz_v1 hr_2y hyz).elim

private theorem gcd_mul_of_coprime_c1s {h a b : ℕ} (hcop : Nat.Coprime a b) :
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

private theorem gcd_list_prod_sq_of_s1_c1s {L : List ℕ} {h : ℕ}
    (hnd : L.Nodup) (hprime : ∀ x ∈ L, x.Prime)
    (hdvd : ∀ x ∈ L, x ∣ h) (hndvd2 : ∀ x ∈ L, ¬ (x ^ 2 ∣ h)) :
    Nat.gcd h (L.prod ^ 2) = L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha_p : a.Prime := hprime a (by simp)
    have hcop_at : Nat.Coprime a t.prod :=
      coprime_prime_list_prod ha_p hnd.1 (fun x hx ↦ hprime x (List.mem_cons_of_mem a hx))
    have hcop_sq : Nat.Coprime (a ^ 2) (t.prod ^ 2) := (hcop_at.pow_left 2).pow_right 2
    have hgcd_a : Nat.gcd h (a ^ 2) = a := by
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow ha_p).mp (Nat.gcd_dvd_right h (a ^ 2))
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hk_eq
        have ha_g : a ∣ Nat.gcd h (a ^ 2) := Nat.dvd_gcd (hdvd a (by simp)) (dvd_pow_self a (by decide))
        rw [hk_eq] at ha_g; exact ha_p.not_dvd_one ha_g
      have hk2 : k ≠ 2 := by
        intro h2; rw [h2] at hk_eq
        exact hndvd2 a (by simp) (hk_eq ▸ Nat.gcd_dvd_left h (a ^ 2))
      have hk1 : k = 1 := by omega
      rw [hk_eq, hk1, pow_one]
    rw [List.prod_cons, mul_pow, gcd_mul_of_coprime_c1s hcop_sq, hgcd_a,
      ih hnd.2 (fun x hx ↦ hprime x (by simp [hx])) (fun x hx ↦ hdvd x (by simp [hx]))
        (fun x hx ↦ hndvd2 x (by simp [hx]))]

private theorem phi3Chain_exists_succ_dvd_c1s {L : List ℕ} {u : ℕ} (hch : Phi3Chain L)
    (hlast : L.getLast (phi3Chain_ne_nil hch) ∣ u ^ 2 + u + 1) :
    ∀ x ∈ L, ∃ s ∈ insert u L.toFinset, x ∣ s ^ 2 + s + 1 := by
  induction hch with
  | single a =>
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨u, Finset.mem_insert_self u _, by simpa using hlast⟩
  | cons a b t hdvd ht ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ⟨b, Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp)), hdvd⟩
    · have hlast' : (b :: t).getLast (phi3Chain_ne_nil ht) ∣ u ^ 2 + u + 1 := by simpa using hlast
      obtain ⟨s, hs, hxs⟩ := ih hlast' x hxt
      refine ⟨s, ?_, hxs⟩
      rcases Finset.mem_insert.mp hs with hsu | hs'
      · rw [hsu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hs')))

/-- Helper for `c1_case_4a` Exit 4 when `|L| ∈ {1, 2, 3}`: unique `V₁`-escape `x = u` closes to `37/62`. -/
private theorem c1_case_4a_exit4_short {n q r y u : ℕ} {L : List ℕ} (C : C1Ctx n q r)
    (hy : y ∈ C.S_h1) (hr2_y : r ^ 2 ∣ y ^ 2 + y + 1) (hR1 : C.P.p ^ 4 ≤ 7 * y ^ 7)
    (hch : Phi3Chain L) (hhd : L.head (phi3Chain_ne_nil hch) = y)
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C.S_s1)
    (hu_w1 : u ∈ C.S_w1) (hwu : L.getLast (phi3Chain_ne_nil hch) ∣ u ^ 2 + u + 1)
    (hchain_79 : 2 ^ 79 * y ^ 49 < 3 ^ 79 * (L.prod ^ 2 * u ^ 5) ^ 12) :
    (radical n) ^ 62 < n ^ 37 := by
  classical
  have hy_eq1 : y ∈ C.S_eq1 := (Finset.mem_filter.mp hy).1
  have hy_mem : y ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hy_eq1).1
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hu_eq1 : u ∈ C.S_eq1 := (Finset.mem_filter.mp hu_w1).1
  obtain ⟨hu_mem, hu_p, _, hu_neq, hu_ner, hu_nh⟩ := C.Sw1_info hu_w1
  have hu_e1 : C.P.m.factorization u = 1 := C.Seq1_e hu_eq1
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hprime : ∀ x ∈ L, x.Prime ∧ Odd x := fun x hx ↦
    ⟨(C.Ss1_info (hsub x hx)).2.1, (C.Ss1_info (hsub x hx)).2.2.1⟩
  have hdvd_h : ∀ x ∈ L, x ∣ C.P.s * C.P.v ^ 2 := fun x hx ↦
    (C.Ss1_info (hsub x hx)).2.2.2.2.2.1
  have hndvd2_h : ∀ x ∈ L, ¬ (x ^ 2 ∣ C.P.s * C.P.v ^ 2) := fun x hx ↦
    (C.Ss1_info (hsub x hx)).2.2.2.2.2.2
  have hPpos : 0 < C.P.p := C.P.hp_prime.pos
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have hy_pos : 0 < y := hy_p.pos
  have hu_pos : 0 < u := hu_p.pos
  have hL_pos : 0 < L.prod := list_prod_pos_of_pos fun x hx ↦ (hprime x hx).1.pos
  set S₀ : Finset ℕ := insert q (insert r (insert u L.toFinset))
  have hq_notL : q ∉ L := fun hqL ↦ C.hq_nh (hdvd_h q hqL)
  have hr_notL : r ∉ L := fun hrL ↦ C.hr_nh (hdvd_h r hrL)
  have hu_notL : u ∉ L := fun huL ↦ hu_nh (hdvd_h u huL)
  have hS₀ : ∀ x ∈ S₀, x ∈ C.P.m.primeFactors ∧ C.P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ C.P.s * C.P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, List.mem_toFinset] at hx
    rcases hx with hxq | hxr | hxu | hxL
    · rw [hxq]; exact ⟨C.hq_mem, C.he1, fun h2 ↦ C.hq_nh (dvd_trans (dvd_pow_self q (by decide)) h2)⟩
    · rw [hxr]; exact ⟨C.hr_mem, C.hf1, fun h2 ↦ C.hr_nh (dvd_trans (dvd_pow_self r (by decide)) h2)⟩
    · rw [hxu]; exact ⟨hu_mem, hu_e1, fun h2 ↦ hu_nh (dvd_trans (dvd_pow_self u (by decide)) h2)⟩
    · have hx_s1 := hsub x hxL
      exact ⟨(C.Ss1_info hx_s1).1, C.Seq1_e (Finset.mem_filter.mp (Finset.mem_filter.mp hx_s1).1).1,
        (C.Ss1_info hx_s1).2.2.2.2.2.2⟩
  obtain ⟨⟨hcop_BA, hBA_eq, _⟩, hdB_eq, ⟨x_esc, hx_esc_mem, z_esc, hz_esc_A, hx_dvd_z⟩, hbound_all, _⟩ :=
    master_unitary_v1_escape_bound C.hodd C.hperf C.P C.hα1 S₀ hS₀
  have hprod_S₀ : ∏ x ∈ S₀, x = q * r * u * L.prod := by
    have h1 : u ∉ L.toFinset := by rwa [List.mem_toFinset]
    have h2 : r ∉ insert u L.toFinset := by
      simp only [Finset.mem_insert, List.mem_toFinset, not_or]; exact ⟨hu_ner.symm, hr_notL⟩
    have h3 : q ∉ insert r (insert u L.toFinset) := by
      simp only [Finset.mem_insert, List.mem_toFinset, not_or]
      exact ⟨C.hr_neq.symm, hu_neq.symm, hq_notL⟩
    dsimp only [S₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h2, Finset.prod_insert h1,
      prod_toFinset_eq_list_prod hnd]
    ring
  have hgcd_S₀ : Nat.gcd (C.P.s * C.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) = L.prod := by
    rw [hprod_S₀, show (q * r * u * L.prod) ^ 2 = (q * r * u) ^ 2 * L.prod ^ 2 by ring]
    have hcop_qru : Nat.Coprime (C.P.s * C.P.v ^ 2) ((q * r * u) ^ 2) := by
      have h1 : Nat.Coprime (C.P.s * C.P.v ^ 2) q := (C.hq_p.coprime_iff_not_dvd.mpr C.hq_nh).symm
      have h2 : Nat.Coprime (C.P.s * C.P.v ^ 2) r := (C.hr_p.coprime_iff_not_dvd.mpr C.hr_nh).symm
      have h3 : Nat.Coprime (C.P.s * C.P.v ^ 2) u := (hu_p.coprime_iff_not_dvd.mpr hu_nh).symm
      exact ((h1.mul_right h2).mul_right h3).pow_right 2
    have hcop_disj : Nat.Coprime ((q * r * u) ^ 2) (L.prod ^ 2) := by
      have h1 : Nat.Coprime q L.prod := coprime_prime_list_prod C.hq_p hq_notL (fun x hx ↦ (hprime x hx).1)
      have h2 : Nat.Coprime r L.prod := coprime_prime_list_prod C.hr_p hr_notL (fun x hx ↦ (hprime x hx).1)
      have h3 : Nat.Coprime u L.prod := coprime_prime_list_prod hu_p hu_notL (fun x hx ↦ (hprime x hx).1)
      exact (((h1.mul_left h2).mul_left h3).pow_left 2).pow_right 2
    rw [gcd_mul_of_coprime_c1s hcop_disj, hcop_qru.gcd_eq_one, one_mul]
    exact gcd_list_prod_sq_of_s1_c1s hnd (fun x hx ↦ (hprime x hx).1) hdvd_h hndvd2_h
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (C.P.s * C.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      q ^ 2 * r ^ 2 * u ^ 2 * L.prod := by
    rw [hgcd_S₀, hprod_S₀, show (q * r * u * L.prod) ^ 2 = (q ^ 2 * r ^ 2 * u ^ 2 * L.prod) * L.prod by ring]
    exact Nat.mul_div_cancel _ hL_pos
  have hz_p : z_esc.Prime := Nat.prime_of_mem_primeFactors hz_esc_A
  have hz_mem_m : z_esc ∈ C.P.m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hz_p, dvd_trans (Nat.dvd_of_mem_primeFactors hz_esc_A) ⟨_, by rw [mul_comm, hBA_eq]⟩,
      (m_pos_oc C.P).ne'⟩
  have hz_notS₀ : z_esc ∉ S₀ := by
    intro hzS
    have hzdvdB : z_esc ∣ (∏ x ∈ S₀, x) *
        (∏ x ∈ C.P.m.primeFactors.filter (fun x ↦ C.P.m.factorization x = 1 ∧ x ^ 2 ∣ C.P.s * C.P.v ^ 2), x) :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x ↦ x) hzS) _
    have hzdvdA : z_esc ∣ C.P.m / ((∏ x ∈ S₀, x) *
        (∏ x ∈ C.P.m.primeFactors.filter (fun x ↦ C.P.m.factorization x = 1 ∧ x ^ 2 ∣ C.P.s * C.P.v ^ 2), x)) :=
      Nat.dvd_of_mem_primeFactors hz_esc_A
    exact hz_p.not_dvd_one (hcop_BA.gcd_eq_one ▸ Nat.dvd_gcd hzdvdB hzdvdA)
  have htwo_σ : ∀ s ∈ C.P.m.primeFactors, s ≠ z_esc →
      σ 1 (s ^ (2 * C.P.m.factorization s)) * σ 1 (z_esc ^ (2 * C.P.m.factorization z_esc)) ∣
        σ 1 (C.P.m ^ 2) := by
    intro s hs hne
    rw [sigma_m_prod_c1s C.P, ← Finset.mul_prod_erase _ _ hs]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hz_mem_m⟩))
  have hx_eq_u : x_esc = u := by
    simp only [Finset.mem_insert, S₀, List.mem_toFinset] at hx_esc_mem
    rcases hx_esc_mem with hxp | hxq | hxr | hxu | hxL
    · exfalso
      rw [hxp] at hx_dvd_z
      have hq_ne_z : q ≠ z_esc := fun h ↦ hz_notS₀ (h ▸ Finset.mem_insert_self q _)
      have hp_q : C.P.p ∣ σ 1 (q ^ (2 * C.P.m.factorization q)) := by
        rw [C.he1, mul_one, sigma_one_prime_sq_c1s C.hq_p]; exact ⟨C.k, by rw [C.hk_eq, mul_comm]⟩
      have hp2_σ : C.P.p ^ 2 ∣ σ 1 (C.P.m ^ 2) := by
        rw [sq]; exact dvd_trans (mul_dvd_mul hp_q hx_dvd_z) (htwo_σ q C.hq_mem hq_ne_z)
      rw [hσm_eq, sq] at hp2_σ
      have hp_idx : C.P.p ∣ C.P.index := (Nat.mul_dvd_mul_iff_left hPpos).mp hp2_σ
      have hp_m2 : C.P.p ∣ C.P.m ^ 2 := dvd_trans hp_idx ⟨C.P.s * C.P.v ^ 2, by rw [hm2_eq, mul_comm]⟩
      have hp_m : C.P.p ∣ C.P.m := C.P.hp_prime.dvd_of_dvd_pow hp_m2
      exact (omega_and_radical_eq_of_params n C.P).2.1
        (Nat.mem_primeFactors.mpr ⟨C.P.hp_prime, hp_m, (m_pos_oc C.P).ne'⟩)
    · exfalso
      rw [hxq] at hx_dvd_z
      have hr_ne_z : r ≠ z_esc := fun h ↦ hz_notS₀ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
      have hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * C.P.m.factorization r)) := by
        rw [C.hf1, mul_one, sigma_one_prime_sq_c1s C.hr_p]; exact ⟨C.j, by rw [C.hj_eq, mul_comm]⟩
      have hq3_σ : q ^ 3 ∣ C.P.p * C.P.m ^ 2 := by
        have h1 : q ^ 3 ∣ σ 1 (C.P.m ^ 2) := by
          rw [show q ^ 3 = q ^ 2 * q by ring]
          exact dvd_trans (mul_dvd_mul hq2_r hx_dvd_z) (htwo_σ r C.hr_mem hr_ne_z)
        rw [hσm_eq] at h1
        exact dvd_trans h1 (mul_dvd_mul_left C.P.p ⟨C.P.s * C.P.v ^ 2, by rw [hm2_eq, mul_comm]⟩)
      have hq_nep : q ≠ C.P.p := fun h ↦ (omega_and_radical_eq_of_params n C.P).2.1 (h ▸ C.hq_mem)
      have hq3_m2 : q ^ 3 ∣ C.P.m ^ 2 :=
        (((Nat.coprime_primes C.hq_p C.P.hp_prime).mpr hq_nep).pow_left 3).dvd_of_dvd_mul_left hq3_σ
      have hle := (C.hq_p.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_oc C.P).ne')).mp hq3_m2
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, C.he1] at hle; omega
    · exfalso
      rw [hxr] at hx_dvd_z
      have hy_mem_L : y ∈ L := by rw [← hhd]; exact List.head_mem (phi3Chain_ne_nil hch)
      have hy_ne_z : y ≠ z_esc := fun h ↦
        hz_notS₀ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy_mem_L))))
      have hr2_σy : r ^ 2 ∣ σ 1 (y ^ (2 * C.P.m.factorization y)) := by
        rw [C.Seq1_e hy_eq1, mul_one, sigma_one_prime_sq_c1s hy_p]; exact hr2_y
      have hr3_σ : r ^ 3 ∣ C.P.p * C.P.m ^ 2 := by
        have h1 : r ^ 3 ∣ σ 1 (C.P.m ^ 2) := by
          rw [show r ^ 3 = r ^ 2 * r by ring]
          exact dvd_trans (mul_dvd_mul hr2_σy hx_dvd_z) (htwo_σ y hy_mem hy_ne_z)
        rw [hσm_eq] at h1
        exact dvd_trans h1 (mul_dvd_mul_left C.P.p ⟨C.P.s * C.P.v ^ 2, by rw [hm2_eq, mul_comm]⟩)
      have hr_nep : r ≠ C.P.p := fun h ↦ (omega_and_radical_eq_of_params n C.P).2.1 (h ▸ C.hr_mem)
      have hr3_m2 : r ^ 3 ∣ C.P.m ^ 2 :=
        (((Nat.coprime_primes C.hr_p C.P.hp_prime).mpr hr_nep).pow_left 3).dvd_of_dvd_mul_left hr3_σ
      have hle := (C.hr_p.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_oc C.P).ne')).mp hr3_m2
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, C.hf1] at hle; omega
    · exact hxu
    · exfalso
      obtain ⟨s, hs_in, hxs⟩ := phi3Chain_exists_succ_dvd_c1s hch hwu x_esc hxL
      have hs_S₀ : s ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs_in)
      have hs_ne_z : s ≠ z_esc := fun h ↦ hz_notS₀ (h ▸ hs_S₀)
      have hs_mem : s ∈ C.P.m.primeFactors := (hS₀ s hs_S₀).1
      have hs_e1 : C.P.m.factorization s = 1 := (hS₀ s hs_S₀).2.1
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
      have hx_σs : x_esc ∣ σ 1 (s ^ (2 * C.P.m.factorization s)) := by
        rw [hs_e1, mul_one, sigma_one_prime_sq_c1s hs_p]; exact hxs
      have hx2_σ : x_esc ^ 2 ∣ C.P.p * C.P.index := by
        rw [← hσm_eq, sq]
        exact dvd_trans (mul_dvd_mul hx_σs hx_dvd_z) (htwo_σ s hs_mem hs_ne_z)
      have hx_mem : x_esc ∈ C.P.m.primeFactors := (C.Ss1_info (hsub x_esc hxL)).1
      have hx_p : x_esc.Prime := (C.Ss1_info (hsub x_esc hxL)).2.1
      have hx_e1 : C.P.m.factorization x_esc = 1 :=
        C.Seq1_e (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub x_esc hxL)).1).1
      have hx_nep : x_esc ≠ C.P.p := fun h ↦ (omega_and_radical_eq_of_params n C.P).2.1 (h ▸ hx_mem)
      have hx2_idx : x_esc ^ 2 ∣ C.P.index :=
        (((Nat.coprime_primes hx_p C.P.hp_prime).mpr hx_nep).pow_left 2).dvd_of_dvd_mul_left hx2_σ
      have hx3_m2 : x_esc ^ 3 ∣ C.P.m ^ 2 := by
        rw [hm2_eq, show x_esc ^ 3 = x_esc * x_esc ^ 2 by ring]
        exact mul_dvd_mul (hdvd_h x_esc hxL) hx2_idx
      have hle := (hx_p.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_oc C.P).ne')).mp hx3_m2
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hx_e1] at hle; omega
  have hesc_raw := (hbound_all x_esc z_esc hz_esc_A hx_dvd_z).1
  rw [hx_eq_u, hdB_eq, hdB_val] at hesc_raw
  have hesc : C.P.p ^ 4 * q ^ 4 * r ^ 4 * L.prod ^ 2 * u ^ 5 <
      6 * n ^ 2 * (C.P.m / radical C.P.m) ^ 4 := by
    have hp_le : C.P.p ^ 2 ≤ C.P.p * (C.P.p + 1) := by nlinarith only [hPpos]
    calc C.P.p ^ 4 * q ^ 4 * r ^ 4 * L.prod ^ 2 * u ^ 5
        = (C.P.p ^ 2 * (q ^ 2 * r ^ 2 * u ^ 2 * L.prod)) ^ 2 * u := by ring
      _ ≤ (C.P.p * (C.P.p + 1) * (q ^ 2 * r ^ 2 * u ^ 2 * L.prod)) ^ 2 * u :=
          Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
      _ < 6 * n ^ 2 * (C.P.m / radical C.P.m) ^ 4 := hesc_raw
  have hp124 : 361 ^ 48 * 3 ^ 24 * 2 ^ 79 * C.P.p ^ 124 <
      127 ^ 48 * 2 ^ 24 * 7 ^ 7 * 3 ^ 79 * 6 ^ 12 * n ^ 24 * (C.P.m / radical C.P.m) ^ 48 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 96 * r ^ 48 * y ^ 49 * (L.prod ^ 2 * u ^ 5) ^ 12) ?_
    have hA := Nat.pow_le_pow_left C.h361 48
    have hB := Nat.pow_le_pow_left hR1 7
    have hC := Nat.pow_lt_pow_left C.h3q2 (by decide : 24 ≠ 0)
    have hE := Nat.pow_lt_pow_left hesc (by decide : 12 ≠ 0)
    calc (q ^ 96 * r ^ 48 * y ^ 49 * (L.prod ^ 2 * u ^ 5) ^ 12) *
            (361 ^ 48 * 3 ^ 24 * 2 ^ 79 * C.P.p ^ 124)
        = ((361 * C.P.p) ^ 48 * (C.P.p ^ 4) ^ 7) *
            ((3 * q ^ 2) ^ 24 * ((2 ^ 79 * y ^ 49) *
              (C.P.p ^ 4 * q ^ 4 * r ^ 4 * L.prod ^ 2 * u ^ 5) ^ 12)) := by ring
      _ ≤ ((127 * q ^ 2) ^ 48 * (7 * y ^ 7) ^ 7) *
            ((3 * q ^ 2) ^ 24 * ((2 ^ 79 * y ^ 49) *
              (C.P.p ^ 4 * q ^ 4 * r ^ 4 * L.prod ^ 2 * u ^ 5) ^ 12)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB)
      _ < ((127 * q ^ 2) ^ 48 * (7 * y ^ 7) ^ 7) *
            ((2 * r ^ 2) ^ 24 * ((3 ^ 79 * (L.prod ^ 2 * u ^ 5) ^ 12) *
              (6 * n ^ 2 * (C.P.m / radical C.P.m) ^ 4) ^ 12)) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hchain_79 hE)) (by positivity)
      _ = (q ^ 96 * r ^ 48 * y ^ 49 * (L.prod ^ 2 * u ^ 5) ^ 12) *
            (127 ^ 48 * 2 ^ 24 * 7 ^ 7 * 3 ^ 79 * 6 ^ 12 * n ^ 24 * (C.P.m / radical C.P.m) ^ 48) := by ring
  exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 hp124 (by decide) (by decide) (by decide)
    (by norm_num)

/-- Helper for `c1_case_4a` Exit 4 (`u ∈ S_w1, w ∣ u^2 + u + 1`): splits `|L| ∈ {1, 2, 3}` vs `|L| ≥ 4`. -/
private theorem c1_case_4a_exit4 {n q r y u : ℕ} {L : List ℕ} (C : C1Ctx n q r)
    (hy : y ∈ C.S_h1) (hr2_y : r ^ 2 ∣ y ^ 2 + y + 1) (hR1 : C.P.p ^ 4 ≤ 7 * y ^ 7)
    (hch : Phi3Chain L) (hhd : L.head (phi3Chain_ne_nil hch) = y)
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C.S_s1)
    (hpqrL : C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod < 2 * n)
    (h448L : 448 * L.prod ≤ 225 * C.P.p)
    (hu_w1 : u ∈ C.S_w1) (hwu : L.getLast (phi3Chain_ne_nil hch) ∣ u ^ 2 + u + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors (C.S_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
  obtain ⟨_, hu_p, hu_odd, _, _, _⟩ := C.Sw1_info hu_w1
  have hprime : ∀ x ∈ L, x.Prime ∧ Odd x := fun x hx ↦
    ⟨(C.Ss1_info (hsub x hx)).2.1, (C.Ss1_info (hsub x hx)).2.2.1⟩
  have hPpos : 0 < C.P.p := C.P.hp_prime.pos
  have hy_pos : 0 < y := hy_p.pos
  have hu_pos : 0 < u := hu_p.pos
  have hL_pos : 0 < L.prod := list_prod_pos_of_pos fun x hx ↦ (hprime x hx).1.pos
  have h2w : 2 * L.getLast (phi3Chain_ne_nil hch) < 3 * u ^ 2 :=
    two_mul_lt_three_sq_of_dvd_phi3_c1s hu_p hu_odd hwu
  cases hch with
  | single a =>
    have hay : a = y := by simpa using hhd
    subst hay
    have h2y_u : 2 * a < 3 * u ^ 2 := by simpa using h2w
    refine c1_case_4a_exit4_short C hy hr2_y hR1 (Phi3Chain.single a) hhd hnd hsub hu_w1 hwu ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have h25 := Nat.pow_lt_pow_left h2y_u (by decide : 25 ≠ 0)
    have h54 : 2 ^ 54 ≤ 3 ^ 54 := Nat.pow_le_pow_left (by decide) 54
    have hu10 : 1 ≤ u ^ 10 := Nat.one_le_pow 10 u hu_pos
    calc 2 ^ 79 * a ^ 49 = 2 ^ 54 * (2 * a) ^ 25 * a ^ 24 := by ring
      _ ≤ 3 ^ 54 * (2 * a) ^ 25 * a ^ 24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h54)
      _ < 3 ^ 54 * (3 * u ^ 2) ^ 25 * a ^ 24 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h25 (by positivity)) (by positivity)
      _ = (3 ^ 79 * a ^ 24 * u ^ 50) * 1 := by ring
      _ ≤ (3 ^ 79 * a ^ 24 * u ^ 50) * u ^ 10 := Nat.mul_le_mul_left _ hu10
      _ = 3 ^ 79 * (a ^ 2 * u ^ 5) ^ 12 := by ring
  | cons a x₂ rest₁ hdvd₁ hch₁ =>
    have hay : a = y := by simpa using hhd
    subst hay
    have hx₂_p : x₂.Prime := (hprime x₂ (by simp)).1
    have hx₂_odd : Odd x₂ := (hprime x₂ (by simp)).2
    have hx₂_pos : 0 < x₂ := hx₂_p.pos
    have h2y_x₂ : 2 * a < 3 * x₂ ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hx₂_p hx₂_odd hdvd₁
    cases hch₁ with
    | single _ =>
      have h2x₂_u : 2 * x₂ < 3 * u ^ 2 := by simpa using h2w
      refine c1_case_4a_exit4_short C hy hr2_y hR1
        (Phi3Chain.cons a x₂ [] hdvd₁ (Phi3Chain.single x₂)) hhd hnd hsub hu_w1 hwu ?_
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have h25 := Nat.pow_lt_pow_left h2y_x₂ (by decide : 25 ≠ 0)
      have h26 := Nat.pow_lt_pow_left h2x₂_u (by decide : 26 ≠ 0)
      have h28 : 2 ^ 28 ≤ 3 ^ 28 := Nat.pow_le_pow_left (by decide) 28
      have hu8 : 1 ≤ u ^ 8 := Nat.one_le_pow 8 u hu_pos
      refine Nat.lt_of_mul_lt_mul_left (a := x₂ ^ 26) ?_
      calc x₂ ^ 26 * (2 ^ 79 * a ^ 49) = 2 ^ 28 * a ^ 24 * ((2 * a) ^ 25 * (2 * x₂) ^ 26) := by ring
        _ ≤ 3 ^ 28 * a ^ 24 * ((2 * a) ^ 25 * (2 * x₂) ^ 26) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h28)
        _ < 3 ^ 28 * a ^ 24 * ((3 * x₂ ^ 2) ^ 25 * (3 * u ^ 2) ^ 26) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h25 h26) (by positivity)
        _ = (x₂ ^ 26 * (3 ^ 79 * a ^ 24 * x₂ ^ 24 * u ^ 52)) * 1 := by ring
        _ ≤ (x₂ ^ 26 * (3 ^ 79 * a ^ 24 * x₂ ^ 24 * u ^ 52)) * u ^ 8 := Nat.mul_le_mul_left _ hu8
        _ = x₂ ^ 26 * (3 ^ 79 * ((a * x₂) ^ 2 * u ^ 5) ^ 12) := by ring
    | cons _ x₃ rest₂ hdvd₂ hch₂ =>
      have hx₃_p : x₃.Prime := (hprime x₃ (by simp)).1
      have hx₃_odd : Odd x₃ := (hprime x₃ (by simp)).2
      have hx₃_pos : 0 < x₃ := hx₃_p.pos
      have h2x₂_x₃ : 2 * x₂ < 3 * x₃ ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hx₃_p hx₃_odd hdvd₂
      cases hch₂ with
      | single _ =>
        have h2x₃_u : 2 * x₃ < 3 * u ^ 2 := by simpa using h2w
        refine c1_case_4a_exit4_short C hy hr2_y hR1
          (Phi3Chain.cons a x₂ [x₃] hdvd₁ (Phi3Chain.cons x₂ x₃ [] hdvd₂ (Phi3Chain.single x₃)))
          hhd hnd hsub hu_w1 hwu ?_
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have h25 := Nat.pow_lt_pow_left h2y_x₂ (by decide : 25 ≠ 0)
        have h26 := Nat.pow_lt_pow_left h2x₂_x₃ (by decide : 26 ≠ 0)
        have h28 := Nat.pow_lt_pow_left h2x₃_u (by decide : 28 ≠ 0)
        have hu4 : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u hu_pos
        refine Nat.lt_of_mul_lt_mul_left (a := x₂ ^ 26 * x₃ ^ 28) ?_
        calc (x₂ ^ 26 * x₃ ^ 28) * (2 ^ 79 * a ^ 49)
            = a ^ 24 * ((2 * a) ^ 25 * ((2 * x₂) ^ 26 * (2 * x₃) ^ 28)) := by ring
          _ < a ^ 24 * ((3 * x₂ ^ 2) ^ 25 * ((3 * x₃ ^ 2) ^ 26 * (3 * u ^ 2) ^ 28)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt h25 (Nat.mul_lt_mul_of_lt_of_lt h26 h28)) (by positivity)
          _ = ((x₂ ^ 26 * x₃ ^ 28) * (3 ^ 79 * a ^ 24 * x₂ ^ 24 * x₃ ^ 24 * u ^ 56)) * 1 := by ring
          _ ≤ ((x₂ ^ 26 * x₃ ^ 28) * (3 ^ 79 * a ^ 24 * x₂ ^ 24 * x₃ ^ 24 * u ^ 56)) * u ^ 4 :=
              Nat.mul_le_mul_left _ hu4
          _ = (x₂ ^ 26 * x₃ ^ 28) * (3 ^ 79 * ((a * (x₂ * x₃)) ^ 2 * u ^ 5) ^ 12) := by ring
      | cons _ x₄ rest₃ hdvd₃ hch₃ =>
        have hx₄_p : x₄.Prime := (hprime x₄ (by simp)).1
        have hx₄_odd : Odd x₄ := (hprime x₄ (by simp)).2
        have hx₄_pos : 0 < x₄ := hx₄_p.pos
        have h2x₃_x₄ : 2 * x₃ < 3 * x₄ ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hx₄_p hx₄_odd hdvd₃
        have hrest_pos : 1 ≤ rest₃.prod :=
          list_prod_pos_of_pos fun x hx ↦ (hprime x (by simp [hx])).1.pos
        have h4prod_le : a * x₂ * x₃ * x₄ ≤ (a :: x₂ :: x₃ :: x₄ :: rest₃).prod := by
          have hL_eq : (a :: x₂ :: x₃ :: x₄ :: rest₃).prod = (a * x₂ * x₃ * x₄) * rest₃.prod := by
            simp only [List.prod_cons]; ring
          rw [hL_eq]; exact Nat.le_mul_of_pos_right _ hrest_pos
        have h448_4 : 448 * (a * x₂ * x₃ * x₄) ≤ 225 * C.P.p :=
          le_trans (Nat.mul_le_mul_left 448 h4prod_le) h448L
        have h17_y15 : 2 ^ 17 * a ^ 15 < 3 ^ 17 * (a * x₂ * x₃ * x₄) ^ 8 := by
          have h7 := Nat.pow_lt_pow_left h2y_x₂ (by decide : 7 ≠ 0)
          have h6 := Nat.pow_lt_pow_left h2x₂_x₃ (by decide : 6 ≠ 0)
          have h4 := Nat.pow_lt_pow_left h2x₃_x₄ (by decide : 4 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := x₂ ^ 6 * x₃ ^ 4) ?_
          calc (x₂ ^ 6 * x₃ ^ 4) * (2 ^ 17 * a ^ 15)
              = a ^ 8 * ((2 * a) ^ 7 * ((2 * x₂) ^ 6 * (2 * x₃) ^ 4)) := by ring
            _ < a ^ 8 * ((3 * x₂ ^ 2) ^ 7 * ((3 * x₃ ^ 2) ^ 6 * (3 * x₄ ^ 2) ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt h7 (Nat.mul_lt_mul_of_lt_of_lt h6 h4)) (by positivity)
            _ = (x₂ ^ 6 * x₃ ^ 4) * (3 ^ 17 * (a * x₂ * x₃ * x₄) ^ 8) := by ring
        have hy15_p8 : 2 ^ 17 * 448 ^ 8 * a ^ 15 < 3 ^ 17 * 225 ^ 8 * C.P.p ^ 8 := by
          calc 2 ^ 17 * 448 ^ 8 * a ^ 15 = 448 ^ 8 * (2 ^ 17 * a ^ 15) := by ring
            _ < 448 ^ 8 * (3 ^ 17 * (a * x₂ * x₃ * x₄) ^ 8) :=
                Nat.mul_lt_mul_of_pos_left h17_y15 (by positivity)
            _ = 3 ^ 17 * (448 * (a * x₂ * x₃ * x₄)) ^ 8 := by ring
            _ ≤ 3 ^ 17 * (225 * C.P.p) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h448_4 8)
            _ = 3 ^ 17 * 225 ^ 8 * C.P.p ^ 8 := by ring
        have hp4_lt : (2 ^ 119 * 448 ^ 56) * C.P.p ^ 4 < 7 ^ 15 * 3 ^ 119 * 225 ^ 56 := by
          have hR15 := Nat.pow_le_pow_left hR1 15
          have hy7 := Nat.pow_lt_pow_left hy15_p8 (by decide : 7 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := C.P.p ^ 56 * a ^ 105) ?_
          calc (C.P.p ^ 56 * a ^ 105) * ((2 ^ 119 * 448 ^ 56) * C.P.p ^ 4)
              = (C.P.p ^ 4) ^ 15 * (2 ^ 17 * 448 ^ 8 * a ^ 15) ^ 7 := by ring
            _ ≤ (7 * a ^ 7) ^ 15 * (2 ^ 17 * 448 ^ 8 * a ^ 15) ^ 7 := Nat.mul_le_mul_right _ hR15
            _ < (7 * a ^ 7) ^ 15 * (3 ^ 17 * 225 ^ 8 * C.P.p ^ 8) ^ 7 :=
                Nat.mul_lt_mul_of_pos_left hy7 (by positivity)
            _ = (C.P.p ^ 56 * a ^ 105) * (7 ^ 15 * 3 ^ 119 * 225 ^ 56) := by ring
        have hp_le : C.P.p ≤ 16614 := by
          have hc : 7 ^ 15 * 3 ^ 119 * 225 ^ 56 ≤ (2 ^ 119 * 448 ^ 56) * 16615 ^ 4 := by norm_num
          by_contra hgt
          have hge : 16615 ^ 4 ≤ C.P.p ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have := Nat.mul_le_mul_left (2 ^ 119 * 448 ^ 56) hge
          omega
        have h2p4_n : 2 * C.P.p ^ 4 < n := by
          have h2p_q2 : 2 * C.P.p < q ^ 2 := by have := C.h361; omega
          have hq2_r2 : q ^ 2 < r ^ 2 := by have := C.h3q2; omega
          have h4p4 : 4 * C.P.p ^ 4 < 2 * n := by
            calc 4 * C.P.p ^ 4 = C.P.p ^ 2 * (2 * C.P.p) * (2 * C.P.p) := by ring
              _ < C.P.p ^ 2 * q ^ 2 * r ^ 2 :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_pos_left h2p_q2 (pow_pos hPpos 2)) (lt_trans h2p_q2 hq2_r2)
              _ ≤ C.P.p ^ 2 * q ^ 2 * r ^ 2 * (a :: x₂ :: x₃ :: x₄ :: rest₃).prod :=
                  Nat.le_mul_of_pos_right _ hL_pos
              _ < 2 * n := hpqrL
          omega
        have hp31 : 64 * C.P.p ^ 31 < 16614 ^ 7 * n ^ 6 := by
          have h7 := Nat.pow_le_pow_left hp_le 7
          have h6 := Nat.pow_lt_pow_left h2p4_n (by decide : 6 ≠ 0)
          calc 64 * C.P.p ^ 31 = C.P.p ^ 7 * (2 * C.P.p ^ 4) ^ 6 := by ring
            _ ≤ 16614 ^ 7 * (2 * C.P.p ^ 4) ^ 6 := Nat.mul_le_mul_right _ h7
            _ < 16614 ^ 7 * n ^ 6 := Nat.mul_lt_mul_of_pos_left h6 (by positivity)
        exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp31 (by positivity) (by decide) (by norm_num)

/-- Subcase **C1.4a**: `y ∈ C.S_h1` with `r^2 ∣ y^2 + y + 1`.
Uses `depth2_resultant_R1` (`p^4 ≤ 7 * y^7`) + Maximal `Phi3Chain` rooted at `y` inside `C.S_s1`.
Exits 2 and 3 are direct 5-line contradictions using `3 * r^2 < 2 * y^2` and `448 * L.prod ≤ 225 * p`;
Exit 1 closes to `19/32`; Exit 4 closes via `c1_case_4a_exit4`. -/
private theorem c1_case_4a {n q r y : ℕ} (C : C1Ctx n q r)
    (hy : y ∈ C.S_h1) (hr2_y : r ^ 2 ∣ y ^ 2 + y + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  classical
  have hy_eq1 : y ∈ C.S_eq1 := (Finset.mem_filter.mp hy).1
  have hy_mem : y ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hy_eq1).1
  have hy_p : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hy_odd : Odd y := odd_of_mem_m_primeFactors_oc C.hodd C.P hy_mem
  have hy3 : 3 ≤ y := by have := hy_p.two_le; have := Nat.odd_iff.mp hy_odd; omega
  obtain ⟨⟨c₀, hc₀3, hy_eq⟩, h3r2_lt⟩ := three_mul_sq_le_quad_of_sq_dvd_c1s hy_odd hy3 hr2_y
  have hr_lt_y : r < y := by nlinarith only [h3r2_lt]
  have hr_2y : r < 2 * y := by omega
  have hy_big : 2 * (C.P.p + 1) < y ^ 2 := C.two_p1_lt_sq hr_2y
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hh_pos : 0 < C.P.s * C.P.v ^ 2 := Nat.mul_pos C.P.hs_pos (pow_pos C.P.hv_pos 2)
  have hy_n2 : ¬ (y ^ 2 ∣ C.h) := by
    intro hy2; have : y ^ 2 ≤ C.P.s * C.P.v ^ 2 := Nat.le_of_dvd hh_pos hy2; omega
  have hy_s1 : y ∈ C.S_s1 := Finset.mem_filter.mpr ⟨hy, hy_n2⟩
  have hy_p1 : y ∣ C.P.p + 1 := by
    rw [hp1]; exact dvd_mul_of_dvd_right (Finset.mem_filter.mp hy).2 2
  have hR1 : C.P.p ^ 4 ≤ 7 * y ^ 7 :=
    depth2_resultant_R1 C.hq19 C.hr33 C.hk3 C.hj3 (by omega) C.hk_eq C.hj_eq hy_eq hy_p1
  obtain ⟨L, hch, hhd, hnd, hsub, hmax⟩ := exists_maximal_phi3_chain C.S_s1 y hy_s1
  have hprime : ∀ x ∈ L, x.Prime ∧ Odd x := fun x hx ↦
    ⟨(C.Ss1_info (hsub x hx)).2.1, (C.Ss1_info (hsub x hx)).2.2.1⟩
  have hdvd_h : ∀ x ∈ L, x ∣ C.P.s * C.P.v ^ 2 := fun x hx ↦
    (C.Ss1_info (hsub x hx)).2.2.2.2.2.1
  set w : ℕ := L.getLast (phi3Chain_ne_nil hch)
  have hw_mem_L : w ∈ L := List.getLast_mem (phi3Chain_ne_nil hch)
  have hw_s1 : w ∈ C.S_s1 := hsub w hw_mem_L
  have hw_eq1 : w ∈ C.S_eq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_s1).1).1
  obtain ⟨hw_mem, hw_p, _, hw_neq, _, _, hw_n2⟩ := C.Ss1_info hw_s1
  have hw_idx : w ∣ C.P.index := prime_dvd_index_of_s1_c1s C.P C.hα1 hw_mem hw_n2
  have hsq_inv : 2 * y ^ 2 ≤ 3 * L.prod * w := by
    have h := phi3Chain_universal_sq_bound hch hprime
    rwa [hhd] at h
  have hPpos : 0 < C.P.p := C.P.hp_prime.pos
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have hy_pos : 0 < y := hy_p.pos
  have hL_pos : 0 < L.prod := list_prod_pos_of_pos fun x hx ↦ (hprime x hx).1.pos
  have hpqrL : C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod < 2 * n := C.pqr_chain_lt hnd hsub
  have hL_dvd_h : L.prod ∣ C.P.s * C.P.v ^ 2 :=
    list_prod_dvd_of_nodup_dvd hnd (fun x hx ↦ (hprime x hx).1) hdvd_h
  have h2L_le_p1 : 2 * L.prod ≤ C.P.p + 1 := by
    have := Nat.le_of_dvd hh_pos hL_dvd_h; omega
  have h448L : 448 * L.prod ≤ 225 * C.P.p := by
    have hp225 := C.hp225; nlinarith only [h2L_le_p1, hp225]
  rcases C.prime_dvd_index_cases hw_eq1 hw_idx with
    hwk | hwr | ⟨u, hu_ge2, hwu⟩ | ⟨u, hu_er, hwu⟩ | ⟨z, hz_er, hwz⟩ | ⟨z, hz_v1, hwz⟩
  · -- Exit 2: `w ∣ C.k` ⇒ 5-line `EXFALSO` (`12996 * p < 4572 * (p + 1)`)!
    exfalso
    have hw_le_k : w ≤ C.k := Nat.le_of_dvd (by have := C.hk3; omega) hwk
    have h722 : 722 * y ^ 2 * C.P.p ≤ 1143 * q ^ 2 * L.prod := by
      calc 722 * y ^ 2 * C.P.p = 361 * C.P.p * (2 * y ^ 2) := by ring
        _ ≤ 361 * C.P.p * (3 * L.prod * w) := Nat.mul_le_mul_left _ hsq_inv
        _ = 3 * L.prod * (361 * (w * C.P.p)) := by ring
        _ ≤ 3 * L.prod * (361 * (C.k * C.P.p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 361 (Nat.mul_le_mul_right C.P.p hw_le_k))
        _ ≤ 3 * L.prod * (381 * q ^ 2) := Nat.mul_le_mul_left _ C.h361k
        _ = 1143 * q ^ 2 * L.prod := by ring
    have hcontra : (q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * (12996 * C.P.p) <
        (q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * (4572 * (C.P.p + 1)) := by
      calc (q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * (12996 * C.P.p)
          = (722 * y ^ 2 * C.P.p) * (2 * L.prod) * ((3 * q ^ 2) * (3 * r ^ 2)) := by ring
        _ ≤ (1143 * q ^ 2 * L.prod) * (C.P.p + 1) * ((3 * q ^ 2) * (3 * r ^ 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h722 h2L_le_p1)
        _ < (1143 * q ^ 2 * L.prod) * (C.P.p + 1) * ((2 * r ^ 2) * (2 * y ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt C.h3q2 h3r2_lt) (by positivity)
        _ = (q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * (4572 * (C.P.p + 1)) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_left hcontra
    omega
  · -- Exit 3: `w ∣ r^2 + r + 1` ⇒ 5-line `EXFALSO` (`1940736 < 514350`)!
    exfalso
    have hcop : Nat.Coprime (q ^ 2) w := ((Nat.coprime_primes C.hq_p hw_p).mpr hw_neq.symm).pow_left 2
    have hq2w : q ^ 2 * w ∣ r ^ 2 + r + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd ⟨C.j, by rw [C.hj_eq, mul_comm]⟩ hwr
    have h2q2w : 2 * (q ^ 2 * w) < 3 * r ^ 2 :=
      two_mul_lt_three_sq_of_dvd_phi3_c1s C.hr_p C.hr_odd hq2w
    have h4q2y2 : 4 * q ^ 2 * y ^ 2 < 9 * r ^ 2 * L.prod := by
      calc 4 * q ^ 2 * y ^ 2 = 2 * q ^ 2 * (2 * y ^ 2) := by ring
        _ ≤ 2 * q ^ 2 * (3 * L.prod * w) := Nat.mul_le_mul_left _ hsq_inv
        _ = 3 * L.prod * (2 * (q ^ 2 * w)) := by ring
        _ < 3 * L.prod * (3 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h2q2w (by positivity)
        _ = 9 * r ^ 2 * L.prod := by ring
    have hcontra : (C.P.p * q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * 1940736 <
        (C.P.p * q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * 514350 := by
      calc (C.P.p * q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * 1940736
          = ((361 * C.P.p) * (448 * L.prod)) * ((4 * q ^ 2 * y ^ 2) * (3 * r ^ 2)) := by ring
        _ ≤ ((127 * q ^ 2) * (225 * C.P.p)) * ((4 * q ^ 2 * y ^ 2) * (3 * r ^ 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul C.h361 h448L)
        _ < ((127 * q ^ 2) * (225 * C.P.p)) * ((9 * r ^ 2 * L.prod) * (2 * y ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4q2y2 h3r2_lt) (by positivity)
        _ = (C.P.p * q ^ 2 * r ^ 2 * y ^ 2 * L.prod) * 514350 := by ring
    have hlt := Nat.lt_of_mul_lt_mul_left hcontra
    omega
  · -- Exit 1: `u ∈ S_ge2, w ∣ f u` ⇒ `36 * y^2 < L.prod * K^4` + `448 * L.prod ≤ 225 * p` ⇒ `19/32`!
    have hu_mem : u ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hu_ge2).1
    have heu2 : 2 ≤ C.P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
    have h54w : 54 * w < (C.P.m / radical C.P.m) ^ 4 :=
      uniform_fiftyfour_lt_K_pow4_c1s C.hodd C.hperf C.P hu_mem heu2 hwu
    have h36y2 : 36 * y ^ 2 < L.prod * (C.P.m / radical C.P.m) ^ 4 := by
      have hmul : 3 * (36 * y ^ 2) < 3 * (L.prod * (C.P.m / radical C.P.m) ^ 4) := by
        calc 3 * (36 * y ^ 2) = 54 * (2 * y ^ 2) := by ring
          _ ≤ 54 * (3 * L.prod * w) := Nat.mul_le_mul_left 54 hsq_inv
          _ = 3 * L.prod * (54 * w) := by ring
          _ < 3 * L.prod * (C.P.m / radical C.P.m) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h54w (by positivity)
          _ = 3 * (L.prod * (C.P.m / radical C.P.m) ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp16 : 361 ^ 6 * 3 ^ 3 * 36 ^ 7 * 448 ^ 4 * C.P.p ^ 16 <
        127 ^ 6 * 2 ^ 3 * 7 ^ 2 * 225 ^ 4 * 2 ^ 3 * n ^ 3 * (C.P.m / radical C.P.m) ^ 28 := by
      refine Nat.lt_of_mul_lt_mul_left (a := C.P.p ^ 4 * q ^ 12 * r ^ 6 * y ^ 14 * L.prod ^ 7) ?_
      have hA := Nat.pow_le_pow_left C.h361 6
      have hB := Nat.pow_le_pow_left hR1 2
      have hF := Nat.pow_le_pow_left h448L 4
      have hC := Nat.pow_lt_pow_left C.h3q2 (by decide : 3 ≠ 0)
      have hD := Nat.pow_lt_pow_left h36y2 (by decide : 7 ≠ 0)
      have hE := Nat.pow_lt_pow_left hpqrL (by decide : 3 ≠ 0)
      calc (C.P.p ^ 4 * q ^ 12 * r ^ 6 * y ^ 14 * L.prod ^ 7) *
              (361 ^ 6 * 3 ^ 3 * 36 ^ 7 * 448 ^ 4 * C.P.p ^ 16)
          = ((361 * C.P.p) ^ 6 * ((C.P.p ^ 4) ^ 2 * (448 * L.prod) ^ 4)) *
              ((3 * q ^ 2) ^ 3 * ((36 * y ^ 2) ^ 7 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod) ^ 3)) := by ring
        _ ≤ ((127 * q ^ 2) ^ 6 * ((7 * y ^ 7) ^ 2 * (225 * C.P.p) ^ 4)) *
              ((3 * q ^ 2) ^ 3 * ((36 * y ^ 2) ^ 7 * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * L.prod) ^ 3)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (Nat.mul_le_mul hB hF))
        _ < ((127 * q ^ 2) ^ 6 * ((7 * y ^ 7) ^ 2 * (225 * C.P.p) ^ 4)) *
              ((2 * r ^ 2) ^ 3 * ((L.prod * (C.P.m / radical C.P.m) ^ 4) ^ 7 * (2 * n) ^ 3)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE)) (by positivity)
        _ = (C.P.p ^ 4 * q ^ 12 * r ^ 6 * y ^ 14 * L.prod ^ 7) *
              (127 ^ 6 * 2 ^ 3 * 7 ^ 2 * 225 ^ 4 * 2 ^ 3 * n ^ 3 * (C.P.m / radical C.P.m) ^ 28) := by ring
    exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 hp16 (by decide) (by decide) (by decide)
      (by norm_num)
  · -- Exit 4: `u ∈ S_w1, w ∣ u^2 + u + 1` → `c1_case_4a_exit4`
    exact c1_case_4a_exit4 C hy hr2_y hR1 hch hhd hnd hsub hpqrL h448L
      (Finset.mem_erase.mp hu_er).2 hwu
  · -- Exit 7: `z ∈ S_s1.erase w, w ∣ z^2 + z + 1` → maximality or `EXFALSO` (loop 7a / 7b)
    have hz_new : z ≠ w := (Finset.mem_erase.mp hz_er).1
    have hz_s1 : z ∈ C.S_s1 := (Finset.mem_erase.mp hz_er).2
    by_cases hzL : z ∈ L
    · by_cases hzy : z = y
      · rw [hzy] at hwz
        exact (phi3Chain_head_loop_sq_exfalso C.P C.hα1 hch hhd hnd hprime hdvd_h
          C.hr_p C.hr_nh hr2_y hwz C.h8p_lt_r2).elim
      · exact (phi3Chain_inner_loop_exfalso C.P C.hα1 hch hhd hnd hprime hdvd_h
          hzL hzy hz_new hwz hy_big).elim
    · exact (hmax z hz_s1 hzL hwz).elim
  · -- Exit 6: `z ∈ S_v1, w ∣ z^2 + z + 1` → `EXFALSO`
    obtain ⟨_, hz_p, hz_odd, hz2_h⟩ := C.Sv1_info hz_v1
    have hz_notL : z ∉ L := fun hzL ↦ (C.Ss1_info (hsub z hzL)).2.2.2.2.2.2 hz2_h
    exact (phi3Chain_v1_exfalso C.P C.hα1 hch hhd hnd hprime hdvd_h
      hz_p hz_odd hz_notL hz2_h hwz hy_big).elim

/-- Subcase **C1.4b**: `y₁ < y₂` in `C.S_h1` with `r ∣ y₁^2+y₁+1` and `r ∣ y₂^2+y₂+1`.
Uses `depth2_resultant_R2` (`p^2 ≤ 6 * y₁^7`) to kill ALL `S_h1` preimages of `y₂` cleanly! -/
private theorem c1_case_4b {n q r y₁ y₂ : ℕ} (C : C1Ctx n q r)
    (hy₁ : y₁ ∈ C.S_h1) (hy₂ : y₂ ∈ C.S_h1) (hlt : y₁ < y₂)
    (hry₁ : r ∣ y₁ ^ 2 + y₁ + 1) (hry₂ : r ∣ y₂ ^ 2 + y₂ + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  have hy1_eq1 : y₁ ∈ C.S_eq1 := (Finset.mem_filter.mp hy₁).1
  have hy2_eq1 : y₂ ∈ C.S_eq1 := (Finset.mem_filter.mp hy₂).1
  have hy1_mem : y₁ ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hy1_eq1).1
  have hy2_mem : y₂ ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hy2_eq1).1
  have hy1_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy1_mem
  have hy2_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy2_mem
  have hy1_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc C.hodd C.P hy1_mem
  have hy2_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc C.hodd C.P hy2_mem
  have hr_2y2 : r < 2 * y₂ := prime_dvd_quad_pair_lt_two_c1s C.hr_p hy1_odd hy2_odd hlt hry₁ hry₂
  have hy2_big : 2 * (C.P.p + 1) < y₂ ^ 2 := C.two_p1_lt_sq hr_2y2
  have h2r_y1 : 2 * r < 3 * y₁ ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hy1_p hy1_odd hry₁
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc C.P C.hα1
  have hh_pos : 0 < C.P.s * C.P.v ^ 2 := Nat.mul_pos C.P.hs_pos (pow_pos C.P.hv_pos 2)
  have hy2_n2 : ¬ (y₂ ^ 2 ∣ C.h) := by
    intro hy2; have : y₂ ^ 2 ≤ C.P.s * C.P.v ^ 2 := Nat.le_of_dvd hh_pos hy2; omega
  have hy2_s1 : y₂ ∈ C.S_s1 := Finset.mem_filter.mpr ⟨hy₂, hy2_n2⟩
  have hy1_n2 : ¬ (y₁ ^ 2 ∣ C.h) := by
    intro hy1_2
    have hcop : Nat.Coprime (y₁ ^ 2) y₂ := ((Nat.coprime_primes hy1_p hy2_p).mpr hlt.ne).pow_left 2
    have hle : y₁ ^ 2 * y₂ ≤ C.P.s * C.P.v ^ 2 :=
      Nat.le_of_dvd hh_pos (hcop.mul_dvd_of_dvd_of_dvd hy1_2 (Finset.mem_filter.mp hy₂).2)
    have h2r2 : 2 * r ^ 2 < 6 * (y₁ ^ 2 * y₂) := by
      calc 2 * r ^ 2 = (2 * r) * r := by ring
        _ < (3 * y₁ ^ 2) * (2 * y₂) := Nat.mul_lt_mul_of_lt_of_lt h2r_y1 hr_2y2
        _ = 6 * (y₁ ^ 2 * y₂) := by ring
    have h8p := C.h8p_lt_r2
    omega
  have hy1_s1 : y₁ ∈ C.S_s1 := Finset.mem_filter.mpr ⟨hy₁, hy1_n2⟩
  obtain ⟨_, _, _, _, _, hy1_h, _⟩ := C.Ss1_info hy1_s1
  obtain ⟨_, _, _, hy2_neq, hy2_ner, hy2_h, _⟩ := C.Ss1_info hy2_s1
  have hy1_ge7 : 7 ≤ y₁ := by
    have hle : 33 ≤ y₁ ^ 2 + y₁ + 1 := le_trans C.hr33 (Nat.le_of_dvd (by positivity) hry₁)
    have h6 : 6 ≤ y₁ := by nlinarith only [hle]
    have := Nat.odd_iff.mp hy1_odd
    omega
  have ⟨c₀, hc₀_raw⟩ := hry₁
  have hc₀_eq : y₁ ^ 2 + y₁ + 1 = c₀ * r := by rw [mul_comm]; exact hc₀_raw
  have hc₀_ge1 : 1 ≤ c₀ := by
    by_contra h0; have : c₀ = 0 := by omega
    rw [this, zero_mul] at hc₀_eq; nlinarith only [hc₀_eq]
  have hy1_p1 : y₁ ∣ C.P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hy1_h 2
  have hR2 : C.P.p ^ 2 ≤ 6 * y₁ ^ 7 :=
    depth2_resultant_R2 C.hq19 C.hr33 hy1_ge7 C.hk3 C.hj3 hc₀_ge1 C.hk_eq C.hj_eq hc₀_eq hy1_p1
  have hPpos : 0 < C.P.p := C.P.hp_prime.pos
  have hQpos : 0 < q := C.hq_p.pos
  have hRpos : 0 < r := C.hr_p.pos
  have hy1_pos : 0 < y₁ := hy1_p.pos
  have hy2_pos : 0 < y₂ := hy2_p.pos
  have hy2_idx : y₂ ∣ C.P.index := prime_dvd_index_of_s1_c1s C.P C.hα1 hy2_mem hy2_n2
  rcases C.prime_dvd_index_cases hy2_eq1 hy2_idx with
    hy2k | hy2r | ⟨u, hu_ge2, hy2u⟩ | ⟨u, hu_er, hy2u⟩ | ⟨z, hz_er, hy2z⟩ | ⟨z, hz_v1, hy2z⟩
  · exact c1_sub_of_dvd_k C hr_2y2 hy2k
  · -- Branch 5.2: `y₂ ∣ r^2 + r + 1` ⇒ `q^2 < 3 * r` ⇒ `E = 6` (`7/12`)
    have hcop : Nat.Coprime (q ^ 2) y₂ :=
      ((Nat.coprime_primes C.hq_p hy2_p).mpr hy2_neq.symm).pow_left 2
    have hq2y2 : q ^ 2 * y₂ ∣ r ^ 2 + r + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd ⟨C.j, by rw [C.hj_eq, mul_comm]⟩ hy2r
    have h2q2y2 : 2 * (q ^ 2 * y₂) < 3 * r ^ 2 :=
      two_mul_lt_three_sq_of_dvd_phi3_c1s C.hr_p C.hr_odd hq2y2
    have hq2_lt_3r : q ^ 2 < 3 * r := by
      have hmul : r * q ^ 2 < r * (3 * r) := by
        calc r * q ^ 2 < (2 * y₂) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hr_2y2 (by positivity)
          _ = 2 * (q ^ 2 * y₂) := by ring
          _ < 3 * r ^ 2 := h2q2y2
          _ = r * (3 * r) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hpqry2 := C.pqr_s_lt hy2_s1
    have hp6 : 361 ^ 4 * C.P.p ^ 6 < 127 ^ 4 * 3 ^ 3 * 2 * 2 * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 8 * r ^ 3 * y₂) ?_
      have hA := Nat.pow_le_pow_left C.h361 4
      have hB := Nat.pow_lt_pow_left hq2_lt_3r (by decide : 3 ≠ 0)
      calc (q ^ 8 * r ^ 3 * y₂) * (361 ^ 4 * C.P.p ^ 6)
          = (361 * C.P.p) ^ 4 * ((q ^ 2) ^ 3 * (r * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₂))) := by ring
        _ ≤ (127 * q ^ 2) ^ 4 * ((q ^ 2) ^ 3 * (r * (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₂))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 4 * ((3 * r) ^ 3 * ((2 * y₂) * (2 * n))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hr_2y2 hpqry2))
              (by positivity)
        _ = (q ^ 8 * r ^ 3 * y₂) * (127 ^ 4 * 3 ^ 3 * 2 * 2 * n) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 (b := 1) (by simpa only [pow_one] using hp6)
      (by decide) (by decide) (by norm_num)
  · -- Branch 5.3: `u ∈ S_ge2, y₂ ∣ f u` ⇒ `27 * r < K^4` ⇒ `E = 11/2`, `K^10` free
    have hu_mem : u ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hu_ge2).1
    have heu2 : 2 ≤ C.P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
    have h54y2 : 54 * y₂ < (C.P.m / radical C.P.m) ^ 4 :=
      uniform_fiftyfour_lt_K_pow4_c1s C.hodd C.hperf C.P hu_mem heu2 hy2u
    have h27r : 27 * r < (C.P.m / radical C.P.m) ^ 4 := by omega
    have hpqry12 := C.pqr_ss_lt hy1_s1 hy2_s1 hlt.ne
    have hp11 : 361 ^ 7 * 3 ^ 5 * 2 * 27 ^ 3 * C.P.p ^ 11 <
        127 ^ 7 * 2 ^ 5 * 3 * 2 ^ 2 * 2 ^ 2 * n ^ 2 * (C.P.m / radical C.P.m) ^ 12 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r ^ 10 * y₁ ^ 2 * y₂ ^ 2) ?_
      have hA := Nat.pow_le_pow_left C.h361 7
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 5 ≠ 0)
      have hC := Nat.pow_lt_pow_left hr_2y2 (by decide : 2 ≠ 0)
      have hD := Nat.pow_lt_pow_left h27r (by decide : 3 ≠ 0)
      have hE := Nat.pow_lt_pow_left hpqry12 (by decide : 2 ≠ 0)
      calc (q ^ 14 * r ^ 10 * y₁ ^ 2 * y₂ ^ 2) * (361 ^ 7 * 3 ^ 5 * 2 * 27 ^ 3 * C.P.p ^ 11)
          = (361 * C.P.p) ^ 7 * ((3 * q ^ 2) ^ 5 *
              ((2 * r) * (r ^ 2 * ((27 * r) ^ 3 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂) ^ 2)))) := by ring
        _ ≤ (127 * q ^ 2) ^ 7 * ((3 * q ^ 2) ^ 5 *
              ((2 * r) * (r ^ 2 * ((27 * r) ^ 3 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂) ^ 2)))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 7 * ((2 * r ^ 2) ^ 5 *
              ((3 * y₁ ^ 2) * ((2 * y₂) ^ 2 * (((C.P.m / radical C.P.m) ^ 4) ^ 3 * (2 * n) ^ 2)))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt h2r_y1
                  (Nat.mul_lt_mul_of_lt_of_lt hC (Nat.mul_lt_mul_of_lt_of_lt hD hE))))
              (by positivity)
        _ = (q ^ 14 * r ^ 10 * y₁ ^ 2 * y₂ ^ 2) *
              (127 ^ 7 * 2 ^ 5 * 3 * 2 ^ 2 * 2 ^ 2 * n ^ 2 * (C.P.m / radical C.P.m) ^ 12) := by ring
    exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 hp11 (by decide) (by decide) (by decide)
      (by norm_num)
  · -- Branch 5.4: `u ∈ S_w1, y₂ ∣ u^2 + u + 1` ⇒ `E = 21/4` (`25/42`)
    have hu_w1 : u ∈ C.S_w1 := (Finset.mem_erase.mp hu_er).2
    obtain ⟨_, hu_p, hu_odd, _, _, _⟩ := C.Sw1_info hu_w1
    have hu_pos : 0 < u := hu_p.pos
    have h2y2_u : 2 * y₂ < 3 * u ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hu_p hu_odd hy2u
    have hpqryu := C.pqr_ssw_lt hy1_s1 hy2_s1 hlt.ne hu_w1
    have hp21 : 361 ^ 13 * 3 ^ 9 * 2 ^ 2 * 2 ^ 4 * C.P.p ^ 21 <
        127 ^ 13 * 2 ^ 9 * 3 ^ 2 * 3 ^ 4 * 2 ^ 8 * 2 ^ 4 * n ^ 4 := by
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26 * r ^ 18 * y₁ ^ 4 * y₂ ^ 8 * u ^ 8) ?_
      have hA := Nat.pow_le_pow_left C.h361 13
      have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 9 ≠ 0)
      have hC := Nat.pow_lt_pow_left h2r_y1 (by decide : 2 ≠ 0)
      have hD := Nat.pow_lt_pow_left h2y2_u (by decide : 4 ≠ 0)
      have hE := Nat.pow_lt_pow_left hr_2y2 (by decide : 8 ≠ 0)
      have hF := Nat.pow_lt_pow_left hpqryu (by decide : 4 ≠ 0)
      calc (q ^ 26 * r ^ 18 * y₁ ^ 4 * y₂ ^ 8 * u ^ 8) *
              (361 ^ 13 * 3 ^ 9 * 2 ^ 2 * 2 ^ 4 * C.P.p ^ 21)
          = (361 * C.P.p) ^ 13 * ((3 * q ^ 2) ^ 9 *
              ((2 * r) ^ 2 * ((2 * y₂) ^ 4 * (r ^ 8 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ * u ^ 2) ^ 4)))) := by ring
        _ ≤ (127 * q ^ 2) ^ 13 * ((3 * q ^ 2) ^ 9 *
              ((2 * r) ^ 2 * ((2 * y₂) ^ 4 * (r ^ 8 *
                (C.P.p ^ 2 * q ^ 2 * r ^ 2 * y₁ * y₂ * u ^ 2) ^ 4)))) :=
            Nat.mul_le_mul_right _ hA
        _ < (127 * q ^ 2) ^ 13 * ((2 * r ^ 2) ^ 9 *
              ((3 * y₁ ^ 2) ^ 2 * ((3 * u ^ 2) ^ 4 * ((2 * y₂) ^ 8 * (2 * n) ^ 4)))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt hB
                (Nat.mul_lt_mul_of_lt_of_lt hC
                  (Nat.mul_lt_mul_of_lt_of_lt hD (Nat.mul_lt_mul_of_lt_of_lt hE hF))))
              (by positivity)
        _ = (q ^ 26 * r ^ 18 * y₁ ^ 4 * y₂ ^ 8 * u ^ 8) *
              (127 ^ 13 * 2 ^ 9 * 3 ^ 2 * 3 ^ 4 * 2 ^ 8 * 2 ^ 4 * n ^ 4) := by ring
    exact rad_92_of_p_n C.hodd C.hperf C.P C.hα1 hp21 (by decide) (by decide) (by norm_num)
  · -- Branch 5.5 (`z = y₁` EXFALSO) and Branch 5.6 (`z ∉ {y₁, y₂}` EXFALSO via `R2`)
    have hz_ney2 : z ≠ y₂ := (Finset.mem_erase.mp hz_er).1
    have hz_s1 : z ∈ C.S_s1 := (Finset.mem_erase.mp hz_er).2
    by_cases hzy1 : z = y₁
    · exfalso
      rw [hzy1] at hy2z
      have hcop_ry2 : Nat.Coprime r y₂ := (Nat.coprime_primes C.hr_p hy2_p).mpr hy2_ner.symm
      have hry2 : r * y₂ ∣ y₁ ^ 2 + y₁ + 1 := hcop_ry2.mul_dvd_of_dvd_of_dvd hry₁ hy2z
      have h2ry2 : 2 * (r * y₂) < 3 * y₁ ^ 2 :=
        two_mul_lt_three_sq_of_dvd_phi3_c1s hy1_p hy1_odd hry2
      have h2r_lt : 2 * r < 3 * y₁ := by
        have hmul : (2 * r) * y₂ < (3 * y₁) * y₂ := by
          calc (2 * r) * y₂ = 2 * (r * y₂) := by ring
            _ < 3 * y₁ ^ 2 := h2ry2
            _ = (3 * y₁) * y₁ := by ring
            _ < (3 * y₁) * y₂ := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hcop12 : Nat.Coprime y₁ y₂ := (Nat.coprime_primes hy1_p hy2_p).mpr hlt.ne
      have hy12_le : y₁ * y₂ ≤ C.P.s * C.P.v ^ 2 :=
        Nat.le_of_dvd hh_pos (hcop12.mul_dvd_of_dvd_of_dvd hy1_h hy2_h)
      have h2r2 : 2 * r ^ 2 < 6 * (y₁ * y₂) := by
        calc 2 * r ^ 2 = (2 * r) * r := by ring
          _ < (3 * y₁) * (2 * y₂) := Nat.mul_lt_mul_of_lt_of_lt h2r_lt hr_2y2
          _ = 6 * (y₁ * y₂) := by ring
      have h8p := C.h8p_lt_r2
      omega
    · exfalso
      obtain ⟨_, hz_p, hz_odd, _, _, hz_h, _⟩ := C.Ss1_info hz_s1
      have h2y2_z : 2 * y₂ < 3 * z ^ 2 := two_mul_lt_three_sq_of_dvd_phi3_c1s hz_p hz_odd hy2z
      have hcop12 : Nat.Coprime y₁ y₂ := (Nat.coprime_primes hy1_p hy2_p).mpr hlt.ne
      have hcop1z : Nat.Coprime y₁ z := (Nat.coprime_primes hy1_p hz_p).mpr (Ne.symm hzy1)
      have hcop2z : Nat.Coprime y₂ z := (Nat.coprime_primes hy2_p hz_p).mpr hz_ney2.symm
      have h12z_le : y₁ * y₂ * z ≤ C.P.s * C.P.v ^ 2 :=
        Nat.le_of_dvd hh_pos
          ((hcop1z.mul_left hcop2z).mul_dvd_of_dvd_of_dvd
            (hcop12.mul_dvd_of_dvd_of_dvd hy1_h hy2_h) hz_h)
      have h2prod_le : 2 * (y₁ * y₂ * z) ≤ C.P.p + 1 := by omega
      have h32p : 32 * (C.P.p + 1) ^ 3 < 9 * (y₂ * z) ^ 4 := by
        have h1 : 8 * (C.P.p + 1) ^ 3 < y₂ ^ 6 := by
          have := Nat.pow_lt_pow_left hy2_big (by decide : 3 ≠ 0)
          calc 8 * (C.P.p + 1) ^ 3 = (2 * (C.P.p + 1)) ^ 3 := by ring
            _ < (y₂ ^ 2) ^ 3 := this
            _ = y₂ ^ 6 := by ring
        have h2 : 2 * y₂ ^ 3 < 3 * (y₂ * z) ^ 2 := by
          calc 2 * y₂ ^ 3 = y₂ ^ 2 * (2 * y₂) := by ring
            _ < y₂ ^ 2 * (3 * z ^ 2) := Nat.mul_lt_mul_of_pos_left h2y2_z (by positivity)
            _ = 3 * (y₂ * z) ^ 2 := by ring
        have h3 := Nat.pow_lt_pow_left h2 (by decide : 2 ≠ 0)
        calc 32 * (C.P.p + 1) ^ 3 = 4 * (8 * (C.P.p + 1) ^ 3) := by ring
          _ < 4 * y₂ ^ 6 := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = (2 * y₂ ^ 3) ^ 2 := by ring
          _ < (3 * (y₂ * z) ^ 2) ^ 2 := h3
          _ = 9 * (y₂ * z) ^ 4 := by ring
      have hstep : 2 ^ 63 * (C.P.p + 1) ^ 21 * C.P.p ^ 8 < 9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 28 := by
        have hA := Nat.pow_lt_pow_left h32p (by decide : 7 ≠ 0)
        have hB := Nat.pow_le_pow_left hR2 4
        have hC := Nat.pow_le_pow_left h2prod_le 28
        calc 2 ^ 63 * (C.P.p + 1) ^ 21 * C.P.p ^ 8
            = 2 ^ 28 * ((32 * (C.P.p + 1) ^ 3) ^ 7 * (C.P.p ^ 2) ^ 4) := by ring
          _ < 2 ^ 28 * ((9 * (y₂ * z) ^ 4) ^ 7 * (6 * y₁ ^ 7) ^ 4) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le' hA hB (by positivity))
                (by decide)
          _ = 9 ^ 7 * 6 ^ 4 * (2 * (y₁ * y₂ * z)) ^ 28 := by ring
          _ ≤ 9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 28 := Nat.mul_le_mul_left _ hC
      have hcancel : 2 ^ 63 * C.P.p ^ 8 < 9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 7 := by
        refine Nat.lt_of_mul_lt_mul_left (a := (C.P.p + 1) ^ 21) ?_
        calc (C.P.p + 1) ^ 21 * (2 ^ 63 * C.P.p ^ 8)
            = 2 ^ 63 * (C.P.p + 1) ^ 21 * C.P.p ^ 8 := by ring
          _ < 9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 28 := hstep
          _ = (C.P.p + 1) ^ 21 * (9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 7) := by ring
      have hp1_le : C.P.p + 1 ≤ 2 * C.P.p := by omega
      have hfinal : 2 ^ 63 * C.P.p ^ 8 < 9 ^ 7 * 6 ^ 4 * 2 ^ 7 * C.P.p ^ 7 := by
        calc 2 ^ 63 * C.P.p ^ 8 < 9 ^ 7 * 6 ^ 4 * (C.P.p + 1) ^ 7 := hcancel
          _ ≤ 9 ^ 7 * 6 ^ 4 * (2 * C.P.p) ^ 7 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_le 7)
          _ = 9 ^ 7 * 6 ^ 4 * 2 ^ 7 * C.P.p ^ 7 := by ring
      have hcontra : 2 ^ 63 * C.P.p < 9 ^ 7 * 6 ^ 4 * 2 ^ 7 := by
        refine Nat.lt_of_mul_lt_mul_right (a := C.P.p ^ 7) ?_
        calc (2 ^ 63 * C.P.p) * C.P.p ^ 7 = 2 ^ 63 * C.P.p ^ 8 := by ring
          _ < 9 ^ 7 * 6 ^ 4 * 2 ^ 7 * C.P.p ^ 7 := hfinal
      have hnum : 9 ^ 7 * 6 ^ 4 * 2 ^ 7 ≤ 2 ^ 63 := by norm_num
      have : 2 ^ 63 * 1 ≤ 2 ^ 63 * C.P.p := Nat.mul_le_mul_left _ hPpos
      omega
  · exact (c1_v1_depth1_exfalso C hy2_s1 hz_v1 hr_2y2 hy2z).elim

/-! ### Block 4 — Main Exported Theorem: Unconditional `(radical n) ^ 92 < n ^ 55` in Inner Case `C1` -/

/-- **[Unconditional Sub-`37/62` Inner Case `C1` (`r ∤ h`) — `(radical n) ^ 62 < n ^ 37`]**:
For any odd perfect `n` with `P.α = 1`, `q ∈ m.primeFactors` (`e_q = 1`, `P.p ∣ σ(q^2)`),
`r ∈ m.primeFactors` (`r ≠ q`, `e_r = 1`, `q^2 ∣ r^2 + r + 1`), and `r ∤ P.s * P.v ^ 2`,
we unconditionally have `(radical n) ^ 62 < n ^ 37` (with no `10 ^ 17 ≤ n` hypothesis). -/
theorem odd_perfect_case_C1_ndvd_h_sub_37_62
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  classical
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have hNpos : 0 < n := hperf.2
  -- Step 1: Small `P.p ≤ 224` closes immediately from `15 ≤ K`!
  by_cases hp224 : P.p ≤ 224
  · have hrad2_lt_n : (radical n) ^ 2 < n := by
      have hmul : 225 * (radical n) ^ 2 < 225 * n := by
        calc 225 * (radical n) ^ 2 = 15 ^ 2 * (radical n) ^ 2 := by norm_num
          _ ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h15_K 2)
          _ = P.p * n := hK2_eq
          _ ≤ 224 * n := Nat.mul_le_mul_right n hp224
          _ < 225 * n := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    calc (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
      _ < n ^ 31 := Nat.pow_lt_pow_left hrad2_lt_n (by decide : 31 ≠ 0)
      _ ≤ n ^ 37 := Nat.pow_le_pow_right hNpos (by decide)
  -- Step 2: `225 ≤ P.p` — construct the bundled `C1Ctx`
  have hp225 : 225 ≤ P.p := by omega
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_oc hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c1s hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq1 : q % 3 = 1 := by
    have hq_dvd_r : q ∣ r ^ 2 + r + 1 := dvd_trans (dvd_pow_self q (by decide)) hq2_quad
    have hne0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 r hq_dvd_r
    omega
  obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
    rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with
      ⟨h13, _⟩ | hbound
    · exact absurd h13 hq_ne13
    · exact hbound
  obtain ⟨k, hk_raw⟩ := hp_dvd_quad
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk_raw
  have hk3 : 3 ≤ k := by
    have h3_dvd : 3 ∣ q ^ 2 + q + 1 := by
      have : (q ^ 2 + q + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.add_mod (q ^ 2), sq, Nat.mul_mod, hq1]
      exact Nat.dvd_of_mod_eq_zero this
    rw [hk_eq] at h3_dvd
    have hp_ne3 : P.p ≠ 3 := by omega
    have h3k : 3 ∣ k :=
      ((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).dvd_of_dvd_mul_right h3_dvd
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, zero_mul] at hk_eq; nlinarith only [hk_eq]
    exact Nat.le_of_dvd hk_pos h3k
  have h361k : 361 * (k * P.p) ≤ 381 * q ^ 2 := by rw [← hk_eq]; nlinarith only [hq19]
  obtain ⟨⟨j, hj3, hj_eq⟩, h3q2⟩ := three_mul_sq_le_quad_of_sq_dvd_c1s hr_odd hr3 hq2_quad
  have hr33 : 33 ≤ r := by
    have h1 : 3 * 19 ^ 2 ≤ r ^ 2 + r + 1 := by
      rw [hj_eq]; exact Nat.mul_le_mul hj3 (Nat.pow_le_pow_left hq19 2)
    nlinarith only [h1]
  have h82p : 82 * P.p < 10 * r ^ 2 := by
    have hr1089 : 1089 * (r ^ 2 + r + 1) ≤ 1123 * r ^ 2 := by nlinarith only [hr33]
    have h3267 : 3267 * q ^ 2 ≤ 1123 * r ^ 2 := by
      calc 3267 * q ^ 2 = 1089 * (3 * q ^ 2) := by ring
        _ ≤ 1089 * (j * q ^ 2) := Nat.mul_le_mul_left 1089 (Nat.mul_le_mul_right (q ^ 2) hj3)
        _ = 1089 * (r ^ 2 + r + 1) := by rw [← hj_eq]
        _ ≤ 1123 * r ^ 2 := hr1089
    have hprod : 361 * 3267 * P.p ≤ 127 * 1123 * r ^ 2 := by
      calc 361 * 3267 * P.p = 3267 * (361 * P.p) := by ring
        _ ≤ 3267 * (127 * q ^ 2) := Nat.mul_le_mul_left 3267 h361
        _ = 127 * (3267 * q ^ 2) := by ring
        _ ≤ 127 * (1123 * r ^ 2) := Nat.mul_le_mul_left 127 h3267
        _ = 127 * 1123 * r ^ 2 := by ring
    omega
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun hdvd ↦
    q_dvd_h_contra_c1s hodd P hα1 hq_mem he1 hp_dvd_σq hdvd
  let C : C1Ctx n q r :=
    { hodd, hperf, P, hα1, hp225, hq_mem, he1, hr_mem, hr_neq, hf1, hq_nh,
      hr_nh := hr_ndvd_h, k, j, hk3, hj3, hk_eq, hj_eq, hq19, hr33, h361, h361k, h3q2, h82p }
  -- Step 3: `r^2 ∣ C.k * ∏ x ∈ C.S, C.f x` and 4-way dispatch
  have hr2_idx : r ^ 2 ∣ C.P.index := prime_sq_dvd_index_of_ndvd_h_c1s C.P C.hα1 C.hr_mem C.hr_nh
  have hr2_dvd_kF : r ^ 2 ∣ C.k * ∏ x ∈ C.S, C.f x := by
    rw [C.index_fac, show C.k * (r ^ 2 + r + 1) * ∏ x ∈ C.S, C.f x =
      (r ^ 2 + r + 1) * (C.k * ∏ x ∈ C.S, C.f x) by ring] at hr2_idx
    exact ((coprime_prime_quad_c1s C.hr_p).pow_left 2).dvd_of_dvd_mul_left hr2_idx
  by_cases hrk : r ∣ C.k
  · -- Subcase C1.1: `r ∣ k`
    exact c1_sub_of_dvd_k C (by have := hr_p.pos; omega) hrk
  · by_cases hC12 : ∃ u ∈ C.S_ge2, r ∣ C.f u
    · -- Subcase C1.2: `u ∈ S_ge2, r ∣ f u` ⇒ `19/32 < 55/92`
      obtain ⟨u, hu_ge2, hr_fu⟩ := hC12
      have hu_mem : u ∈ C.P.m.primeFactors := C.S_mem (Finset.mem_filter.mp hu_ge2).1
      have heu2 : 2 ≤ C.P.m.factorization u := (Finset.mem_filter.mp hu_ge2).2
      have h54r : 54 * r < (C.P.m / radical C.P.m) ^ 4 :=
        uniform_fiftyfour_lt_K_pow4_c1s C.hodd C.hperf C.P hu_mem heu2 hr_fu
      have hQpos : 0 < q := C.hq_p.pos
      have hRpos : 0 < r := C.hr_p.pos
      have hp16 : 361 ^ 10 * 3 ^ 7 * 54 ^ 8 * C.P.p ^ 16 <
          127 ^ 10 * 2 ^ 10 * n ^ 3 * (C.P.m / radical C.P.m) ^ 32 := by
        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 20 * r ^ 14) ?_
        have hA := Nat.pow_le_pow_left C.h361 10
        have hB := Nat.pow_lt_pow_left C.h3q2 (by decide : 7 ≠ 0)
        have hC := Nat.pow_lt_pow_left C.pqr_lt (by decide : 3 ≠ 0)
        have hD := Nat.pow_lt_pow_left h54r (by decide : 8 ≠ 0)
        calc (q ^ 20 * r ^ 14) * (361 ^ 10 * 3 ^ 7 * 54 ^ 8 * C.P.p ^ 16)
            = (361 * C.P.p) ^ 10 * ((3 * q ^ 2) ^ 7 *
                ((C.P.p ^ 2 * q ^ 2 * r ^ 2) ^ 3 * (54 * r) ^ 8)) := by ring
          _ ≤ (127 * q ^ 2) ^ 10 * ((3 * q ^ 2) ^ 7 *
                ((C.P.p ^ 2 * q ^ 2 * r ^ 2) ^ 3 * (54 * r) ^ 8)) :=
              Nat.mul_le_mul_right _ hA
          _ < (127 * q ^ 2) ^ 10 * ((2 * r ^ 2) ^ 7 *
                ((2 * n) ^ 3 * ((C.P.m / radical C.P.m) ^ 4) ^ 8)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hB (Nat.mul_lt_mul_of_lt_of_lt hC hD)) (by positivity)
          _ = (q ^ 20 * r ^ 14) *
                (127 ^ 10 * 2 ^ 10 * n ^ 3 * (C.P.m / radical C.P.m) ^ 32) := by ring
      exact rad_92_of_p_n_K C.hodd C.hperf C.P C.hα1 hp16 (by decide) (by decide) (by decide)
        (by norm_num)
    · -- Now `r^2 ∣ ∏ x ∈ C.S_eq1, (x^2 + x + 1)`
      have hr2_F : r ^ 2 ∣ ∏ x ∈ C.S, C.f x :=
        ((C.hr_p.coprime_iff_not_dvd.mpr hrk).pow_left 2).dvd_of_dvd_mul_left hr2_dvd_kF
      have hF_split1 : (∏ x ∈ C.S_ge2, C.f x) * (∏ x ∈ C.S_eq1, C.f x) = ∏ x ∈ C.S, C.f x :=
        Finset.prod_filter_mul_prod_filter_not C.S (fun x ↦ 2 ≤ C.P.m.factorization x) C.f
      have hnr_ge2 : ¬ (r ∣ ∏ x ∈ C.S_ge2, C.f x) := fun hdvd ↦
        hC12 (prime_dvd_finset_prod_c1s C.S_ge2 C.f C.hr_p hdvd)
      have hr2_eq1 : r ^ 2 ∣ ∏ x ∈ C.S_eq1, (x ^ 2 + x + 1) := by
        have h1 : r ^ 2 ∣ ∏ x ∈ C.S_eq1, C.f x :=
          ((C.hr_p.coprime_iff_not_dvd.mpr hnr_ge2).pow_left 2).dvd_of_dvd_mul_left
            (hF_split1.symm ▸ hr2_F)
        have hcongr : ∏ x ∈ C.S_eq1, C.f x = ∏ x ∈ C.S_eq1, (x ^ 2 + x + 1) :=
          Finset.prod_congr rfl fun x hx ↦ C.Seq1_f hx
        rwa [hcongr] at h1
      by_cases hC13 : ∃ a ∈ C.S_w1, r ∣ a ^ 2 + a + 1
      · -- Subcase C1.3: `a ∈ S_w1, r ∣ a^2 + a + 1` → split into C1.3a, C1.3b, C1.3c
        obtain ⟨a, ha_w1, hra⟩ := hC13
        have ha_eq1 : a ∈ C.S_eq1 := (Finset.mem_filter.mp ha_w1).1
        obtain ⟨_, ha_p, ha_odd, _, _, ha_nh⟩ := C.Sw1_info ha_w1
        by_cases hr2_a : r ^ 2 ∣ a ^ 2 + a + 1
        · -- Subcase C1.3a: `r^2 ∣ a^2 + a + 1` ⇒ `r < a < 2 * a`
          have ha3 : 3 ≤ a := by have := ha_p.two_le; have := Nat.odd_iff.mp ha_odd; omega
          have h3r2 := (three_mul_sq_le_quad_of_sq_dvd_c1s ha_odd ha3 hr2_a).2
          have hra_lt : r < 2 * a := by nlinarith only [h3r2]
          exact c1_case_3a_or_3c_small_y C ha_w1 hra_lt
        · -- Second factor of `r` divides `b^2 + b + 1` for some `b ∈ S_eq1.erase a`
          rw [← Finset.mul_prod_erase C.S_eq1 (fun x ↦ x ^ 2 + x + 1) ha_eq1] at hr2_eq1
          have ⟨t, ht⟩ := hra
          have hrt : ¬ (r ∣ t) := fun h ↦ hr2_a (by rw [sq, ht]; exact mul_dvd_mul_left r h)
          have hr_rest : r ∣ ∏ x ∈ C.S_eq1.erase a, (x ^ 2 + x + 1) := by
            have h1 : r * r ∣ r * (t * ∏ x ∈ C.S_eq1.erase a, (x ^ 2 + x + 1)) := by
              rw [← sq, ← mul_assoc, ← ht]; exact hr2_eq1
            have h2 : r ∣ t * ∏ x ∈ C.S_eq1.erase a, (x ^ 2 + x + 1) :=
              (Nat.mul_dvd_mul_iff_left C.hr_p.pos).mp h1
            exact (C.hr_p.coprime_iff_not_dvd.mpr hrt).dvd_of_dvd_mul_left h2
          obtain ⟨b, hb_er, hrb⟩ :=
            prime_dvd_finset_prod_c1s (C.S_eq1.erase a) (fun x ↦ x ^ 2 + x + 1) C.hr_p hr_rest
          have hb_nea : b ≠ a := (Finset.mem_erase.mp hb_er).1
          have hb_eq1 : b ∈ C.S_eq1 := (Finset.mem_erase.mp hb_er).2
          by_cases hbh : b ∣ C.h
          · -- Subcase C1.3c: `b ∈ S_h1`
            have hb_h1 : b ∈ C.S_h1 := Finset.mem_filter.mpr ⟨hb_eq1, hbh⟩
            rcases lt_or_gt_of_ne hb_nea with hba | hab
            · have hb_odd : Odd b :=
                odd_of_mem_m_primeFactors_oc C.hodd C.P (C.S_mem (Finset.mem_filter.mp hb_eq1).1)
              have hr_2a : r < 2 * a :=
                prime_dvd_quad_pair_lt_two_c1s C.hr_p hb_odd ha_odd hba hrb hra
              exact c1_case_3a_or_3c_small_y C ha_w1 hr_2a
            · exact c1_case_3c_large_y C ha_w1 hb_h1 hab hra hrb
          · -- Subcase C1.3b: `b ∈ S_w1`
            have hb_w1 : b ∈ C.S_w1 := Finset.mem_filter.mpr ⟨hb_eq1, hbh⟩
            rcases lt_or_gt_of_ne hb_nea with hba | hab
            · exact c1_case_3b C hb_w1 ha_w1 hba hrb hra
            · exact c1_case_3b C ha_w1 hb_w1 hab hra hrb
      · -- Subcase C1.4: `r^2 ∣ ∏ x ∈ C.S_h1, (x^2 + x + 1)` → split into C1.4a and C1.4b
        have hF_split2 : (∏ x ∈ C.S_h1, (x ^ 2 + x + 1)) * (∏ x ∈ C.S_w1, (x ^ 2 + x + 1)) =
            ∏ x ∈ C.S_eq1, (x ^ 2 + x + 1) :=
          Finset.prod_filter_mul_prod_filter_not C.S_eq1 (fun x ↦ x ∣ C.h) (fun x ↦ x ^ 2 + x + 1)
        have hnr_w1 : ¬ (r ∣ ∏ x ∈ C.S_w1, (x ^ 2 + x + 1)) := fun hdvd ↦
          hC13 (prime_dvd_finset_prod_c1s C.S_w1 (fun x ↦ x ^ 2 + x + 1) C.hr_p hdvd)
        have hr2_h1 : r ^ 2 ∣ ∏ x ∈ C.S_h1, (x ^ 2 + x + 1) :=
          ((C.hr_p.coprime_iff_not_dvd.mpr hnr_w1).pow_left 2).dvd_of_dvd_mul_right
            (hF_split2.symm ▸ hr2_eq1)
        rcases prime_sq_dvd_finset_prod_c1s C.S_h1 (fun x ↦ x ^ 2 + x + 1) C.hr_p hr2_h1 with
          ⟨y, hy_h1, hr2_y⟩ | ⟨x, hx_h1, y, hy_h1, hxy, hrx, hry⟩
        · exact c1_case_4a C hy_h1 hr2_y
        · rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact c1_case_4b C hx_h1 hy_h1 hlt hrx hry
          · exact c1_case_4b C hy_h1 hx_h1 hgt hry hrx

/-- **[Unconditional Sub-`43/72` Inner Case `C1` (`r ∤ h`) — `(radical n) ^ 72 < n ^ 43`]**:
Immediate corollary of `odd_perfect_case_C1_ndvd_h_sub_37_62` (`37 / 62 < 43 / 72`). -/
theorem odd_perfect_case_C1_ndvd_h_sub_43_72
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have h62 := odd_perfect_case_C1_ndvd_h_sub_37_62 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf1 hq2_quad hr_ndvd_h
  have hpow : ((radical n) ^ 72) ^ 31 < (n ^ 43) ^ 31 := by
    calc ((radical n) ^ 72) ^ 31 = ((radical n) ^ 62) ^ 36 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 37) ^ 36 := Nat.pow_lt_pow_left h62 (by decide)
      _ = n ^ (37 * 36) := by rw [← pow_mul]
      _ ≤ n ^ (43 * 31) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 43) ^ 31 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 31 (Nat.zero_le _) hpow

/-- **[Unconditional Sub-`49/82` Inner Case `C1` (`r ∤ h`) — `(radical n) ^ 82 < n ^ 49`]**:
Immediate corollary of `odd_perfect_case_C1_ndvd_h_sub_43_72` (`43 / 72 < 49 / 82`). -/
theorem odd_perfect_case_C1_ndvd_h_sub_49_82
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 82 < n ^ 49 := by
  have h72 := odd_perfect_case_C1_ndvd_h_sub_43_72 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf1 hq2_quad hr_ndvd_h
  have hpow : ((radical n) ^ 82) ^ 36 < (n ^ 49) ^ 36 := by
    calc ((radical n) ^ 82) ^ 36 = ((radical n) ^ 72) ^ 41 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 43) ^ 41 := Nat.pow_lt_pow_left h72 (by decide)
      _ = n ^ (43 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 36) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 49) ^ 36 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 36 (Nat.zero_le _) hpow

/-- **[Unconditional Sub-`73/122` Inner Case `C1` (`r ∤ h`) — `(radical n) ^ 92 < n ^ 55`]**:
Immediate corollary of `odd_perfect_case_C1_ndvd_h_sub_49_82` (`49 / 82 < 55 / 92`). -/
theorem odd_perfect_case_C1_ndvd_h_sub_55_92
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1) (hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 92 < n ^ 55 := by
  have h82 := odd_perfect_case_C1_ndvd_h_sub_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr_mem hr_neq hf1 hq2_quad hr_ndvd_h
  have hpow : ((radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
    calc ((radical n) ^ 92) ^ 41 = ((radical n) ^ 82) ^ 46 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 49) ^ 46 := Nat.pow_lt_pow_left h82 (by decide)
      _ = n ^ (49 * 46) := by rw [← pow_mul]
      _ ≤ n ^ (55 * 41) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by decide)
      _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow

end Strategy.Proofs
