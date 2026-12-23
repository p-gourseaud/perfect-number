module

public import Strategy.Proofs.RadicalRegimeTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Track 4 — Unconditional `8/13` Radical Bound for Odd Perfect Numbers (`rad(n)^13 < n^8`)

Breaks the `5/8 = 0.625` radical barrier unconditionally down to `8/13 ≈ 0.61538`
strictly for **odd perfect numbers** (`Odd n → Nat.Perfect n`), using two elementary
modular bridges (`r ∣ (p + 1) / 2`):
- **Lemma A (`modular_bridge_dvd_of_dvd_h`)**: `q^2 + q + 1 = k * p`, `σ(r^(2f)) = A * q`,
  `r ∣ (p + 1) / 2` implies `r ∣ A^2 * (k + 1) + A + 1`, yielding explicit `p ≪ r^(4f - 1)`.
- **Lemma B (`c1_square_preimage_pq_lt_seven_mul_sq`)**: in Case `C1` (`q^2 ∣ r^2 + r + 1`),
  `r ∣ (p + 1) / 2` implies `p * q < 7 * r^2`, eliminating the entire `C1` chain descent
  for `p > 97`.
- **Lemma C (`phi3_mutual_reciprocity_bound`)**: if `r₂ ∣ t^2 + t + 1` and `t ∣ r₂^2 + r₂ + 1`,
  then `r₂^2 < 3 * t^3`.

Main theorems (zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only;
zero Pocklington primality certificates in this module, while upstream supporting modules
use `decide`-checked finite prime-configuration tables and `EvenExponentsTight`'s helper):
1. `odd_perfect_radical_pow_thirteen_lt_pow_eight`: `(radical n) ^ 13 < n ^ 8`
   (kernel-verified zero dependence on `no_odd_perfect_below_10_pow_17`; uses `m ≥ 6435`).
2. `odd_perfect_radical_pow_thirteen_tight`: `2 ^ 21 * (radical n) ^ 13 < n ^ 8`
   (incorporating the Lean-proved lower bound `10^17 ≤ n`, zero `H2b` Pocklington checks).
3. `odd_perfect_radical_pow_eight_upgraded`: `3000000 * (radical n) ^ 8 < n ^ 5`
   (strictly sharpening `2621440` on odd perfect numbers).
4. `odd_perfect_radical_pow_eight_of_ochem_rao` & `..._elementary`:
   machine-checked corollaries under Ochem–Rao's explicit hypothesis `10 ^ 1500 ≤ n`
   (`10 ^ 119 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 396 * (radical n) ^ 8 < n ^ 5`, and
   `10 ^ 115 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 383 * (radical n) ^ 8 < n ^ 5` from `rad^13 < n^8`).
5. `eight_thirteenths_lp_certificates` & `descartesSpoof_eight_thirteenths_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Local foundation helpers -/

private theorem m_pos_e13 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

private theorem n_ge_five_mul_6435_sq_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 5 * 6435 ^ 2 ≤ n := by
  have hm := m_ge_6435 n hodd hperf P
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_le : P.p ≤ P.p ^ P.α := by
    simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
  calc 5 * 6435 ^ 2 ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm 2)
    _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hp_le
    _ = n := P.hn_eq.symm

private theorem odd_of_dvd_odd_e13 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_e13 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_e13 hodd hqdvd

private theorem alpha_one_basic_eqs_e13 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_e13 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_four_e13 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_eight_fac_e13 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_pos_e13 {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_m_prod_e13 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem two_mul_sigma_prime_pow_lt_three_mul_e13 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem linear_sigma_prime_pow_lt_e13 {r c : ℕ} (hr : r.Prime) (hrc : c ≤ r) (hc2 : 2 ≤ c)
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

private theorem radical_sq_le_225_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc 225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem K_sq_mul_rad_sq_eq_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    15 ≤ P.m / radical P.m ∧ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 = P.p * n := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_e13 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have hK_rad : K * radical n = P.p * P.m := by
    calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
      _ = P.p * P.m := by rw [hK_eq]
  have hsq : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    calc P.p * (K ^ 2 * (radical n) ^ 2) = P.p * (K * radical n) ^ 2 := by ring
      _ = P.p * (P.p * P.m) ^ 2 := by rw [hK_rad]
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  exact ⟨h15_K, hsq⟩

private theorem pow_pred_mul_radical_le_e13 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem mul_pow_pred_mul_radical_le_e13 {m r t : ℕ} (hm0 : m ≠ 0)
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

private theorem brauer_three_mul_r_rad_le_e13 {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2) :
    3 * r * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_e13 P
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
  have ht_odd : Odd t := odd_of_dvd_odd_e13 hodd (dvd_trans ⟨r, by rw [ht, mul_comm]⟩ hK_dvd_n)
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

private theorem prime_dvd_finset_prod_e13 {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_e13 {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_e13 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_e13 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_e13 P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_e13 hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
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

/-- Generic conversion helper: from `C_raw * rad(n)^b < D_raw * n^a` and `N₀ ≤ n`,
produce `C * rad(n)^t < n^s` whenever `a*t ≤ b*s` and the exact integer inequality holds. -/
private theorem upgrade_rad_pow_of_lower_e13 {n a b s t C_raw D_raw C N₀ : ℕ}
    (hn : N₀ ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a)
    (hD_pos : 0 < D_raw) (hgap : a * t ≤ b * s)
    (hconst : C ^ b * D_raw ^ t ≤ C_raw ^ t * N₀ ^ (b * s - a * t))
    (ht_pos : 0 < t := by decide) :
    C * (radical n) ^ t < n ^ s := by
  have hpow := Nat.pow_lt_pow_left hraw ht_pos.ne'
  have hN_pow : N₀ ^ (b * s - a * t) ≤ n ^ (b * s - a * t) := Nat.pow_le_pow_left hn _
  have hsplit : b * s - a * t + a * t = b * s := Nat.sub_add_cancel hgap
  have hmul : D_raw ^ t * (C * (radical n) ^ t) ^ b < D_raw ^ t * (n ^ s) ^ b := by
    calc D_raw ^ t * (C * (radical n) ^ t) ^ b
        = (C ^ b * D_raw ^ t) * (radical n) ^ (t * b) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (C_raw ^ t * N₀ ^ (b * s - a * t)) * (radical n) ^ (t * b) :=
          Nat.mul_le_mul_right _ hconst
      _ ≤ (C_raw ^ t * n ^ (b * s - a * t)) * (radical n) ^ (t * b) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_pow)
      _ = n ^ (b * s - a * t) * (C_raw * (radical n) ^ b) ^ t := by
          rw [mul_pow, ← pow_mul, mul_comm b t]; ring
      _ < n ^ (b * s - a * t) * (D_raw * n ^ a) ^ t :=
          Nat.mul_lt_mul_of_pos_left hpow (pow_pos hn_pos _)
      _ = D_raw ^ t * (n ^ (b * s - a * t) * n ^ (a * t)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = D_raw ^ t * n ^ (b * s) := by rw [← pow_add, hsplit]
      _ = D_raw ^ t * (n ^ s) ^ b := by rw [← pow_mul, mul_comm s b]
  have _ : 0 < D_raw ^ t := pow_pos hD_pos t
  exact lt_of_pow_lt_pow_left₀ b (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

private theorem upgrade_rad_pow_one_of_lower_e13 {n a b s t C_raw D_raw N₀ : ℕ}
    (hn : N₀ ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a)
    (hD_pos : 0 < D_raw) (hgap : a * t ≤ b * s)
    (hconst : D_raw ^ t ≤ C_raw ^ t * N₀ ^ (b * s - a * t))
    (ht_pos : 0 < t := by decide) :
    (radical n) ^ t < n ^ s := by
  simpa only [one_mul] using
    upgrade_rad_pow_of_lower_e13 (C := 1) hn hn_pos hraw hD_pos hgap
      (by simpa only [one_pow, one_mul] using hconst) ht_pos

/-! ### Block 1 — The Two Elementary Modular Bridges (Lemmas A & B), Reciprocity (Lemma C) & `p ≤ 97` -/

/-- **[Lemma A — General Modular Bridge (`r ∣ h`)]**:
If `q ^ 2 + q + 1 = k * p`, `σ(r ^ (2 * f)) = A * q`, and `r ∣ (p + 1) / 2` (equivalently
`r ∣ p + 1` with `r` odd), then `r ∣ A ^ 2 * (k + 1) + A + 1`. -/
theorem modular_bridge_dvd_of_dvd_h
    {p q r f k A : ℕ} (hr_p : r.Prime)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q)
    (hr_p1 : r ∣ p + 1) :
    r ∣ A ^ 2 * (k + 1) + A + 1 := by
  have hr_dvd_Aq1 : r ∣ A * q - 1 := by
    rw [← hA, sigma_one_prime_pow hr_p, Finset.sum_range_succ', pow_zero]
    have hsub : (∑ i ∈ Finset.range (2 * f), r ^ (i + 1)) + 1 - 1 =
        ∑ i ∈ Finset.range (2 * f), r ^ (i + 1) := Nat.add_sub_cancel _ 1
    rw [hsub]
    exact Finset.dvd_sum fun i _ ↦ by rw [pow_succ]; exact dvd_mul_left r _
  have hAq_pos : 1 ≤ A * q := by
    rw [← hA]; exact sigma_prime_pow_pos_e13 hr_p
  set D : ℕ := A * q - 1
  have hAq_eq : A * q = D + 1 := (Nat.sub_add_cancel hAq_pos).symm
  have hid : A ^ 2 * k * (p + 1) =
      D * (D + 2 + A) + (A ^ 2 * (k + 1) + A + 1) := by
    have h1 : A ^ 2 * (k * p) = A ^ 2 * (q ^ 2 + q + 1) := congrArg (A ^ 2 * ·) hk.symm
    have h2 : A ^ 2 * (q ^ 2 + q + 1) = (A * q) ^ 2 + A * (A * q) + A ^ 2 := by ring
    rw [h2, hAq_eq] at h1
    calc A ^ 2 * k * (p + 1) = A ^ 2 * (k * p) + A ^ 2 * k := by ring
      _ = ((D + 1) ^ 2 + A * (D + 1) + A ^ 2) + A ^ 2 * k := by rw [h1]
      _ = D * (D + 2 + A) + (A ^ 2 * (k + 1) + A + 1) := by ring
  have hL : r ∣ A ^ 2 * k * (p + 1) := dvd_mul_of_dvd_right hr_p1 _
  have hD : r ∣ D * (D + 2 + A) := dvd_mul_of_dvd_left hr_dvd_Aq1 _
  exact (Nat.dvd_add_right hD).mp (hid ▸ hL)

/-- **[Lemma A — Corollary 1 (`f = 1, q ≡ 1 [3], q ≥ 19, r ≥ 5`)]**:
Under `r ∣ p + 1`, `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`), and `r^2 + r + 1 = A * q` (`r ≥ 5`),
we have `4 * p < 13 * r ^ 3`. -/
theorem modular_bridge_f1_mod3
    {p q r k A : ℕ} (hr_p : r.Prime) (hr5 : 5 ≤ r) (hq19 : 19 ≤ q) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (hA : r ^ 2 + r + 1 = A * q) (hr_p1 : r ∣ p + 1) :
    4 * p < 13 * r ^ 3 := by
  have hA_σ : σ 1 (r ^ (2 * 1)) = A * q := by rw [mul_one, sigma_one_prime_sq_e13 hr_p]; exact hA
  have hdvd := modular_bridge_dvd_of_dvd_h hr_p hk hA_σ hr_p1
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | hp
    · rw [h0, zero_mul] at hA; omega
    · exact hp
  have hr_le : r ≤ A ^ 2 * (k + 1) + A + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hle_2 : A ^ 2 * (k + 1) + A + 1 ≤ 2 * A ^ 2 * k := by
    have h1 : A + 1 ≤ 2 * A ^ 2 := by nlinarith
    have h2 : A ^ 2 * 2 ≤ A ^ 2 * (k - 1) := Nat.mul_le_mul_left (A ^ 2) (by omega)
    have h3 : A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * k := by
      calc A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * (k - 1 + 1) := by ring
        _ = A ^ 2 * k := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hr_le2 : r ≤ 2 * A ^ 2 * k := le_trans hr_le hle_2
  have hr_quad : 25 * (r ^ 2 + r + 1) ≤ 31 * r ^ 2 := by
    have hid : 25 * (r ^ 2 + r + 1) + (r - 5) * (6 * r + 5) = 31 * r ^ 2 := by zify [hr5]; ring
    omega
  have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
    have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
    omega
  have hq_pos : 0 < q := by omega
  have hmul : (625 * 361 * q ^ 2 * r) * (4 * p) < (625 * 361 * q ^ 2 * r) * (13 * r ^ 3) := by
    have hc : 4 * 2 * 31 ^ 2 * 381 < 13 * 625 * 361 := by norm_num
    calc (625 * 361 * q ^ 2 * r) * (4 * p)
        = 4 * 625 * 361 * p * q ^ 2 * r := by ring
      _ ≤ 4 * 625 * 361 * p * q ^ 2 * (2 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le2
      _ = 8 * (25 * (A * q)) ^ 2 * (361 * (k * p)) := by ring
      _ = 8 * (25 * (r ^ 2 + r + 1)) ^ 2 * (361 * (q ^ 2 + q + 1)) := by rw [← hA, ← hk]
      _ ≤ 8 * (31 * r ^ 2) ^ 2 * (381 * q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hr_quad 2)) hq_quad
      _ = (4 * 2 * 31 ^ 2 * 381) * (q ^ 2 * r ^ 4) := by ring
      _ < (13 * 625 * 361) * (q ^ 2 * r ^ 4) :=
          Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (pow_pos hq_pos 2) (pow_pos hr_p.pos 4))
      _ = (625 * 361 * q ^ 2 * r) * (13 * r ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma A — Corollary 2 (`f = 2, q ≡ 1 [3], q ≥ 19, r ≥ 13`)]**:
Under `r ∣ p + 1`, `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`), and `σ(r^4) = A * q` (`r ≥ 13`),
we have `2 * p < 5 * r ^ 7`. -/
theorem modular_bridge_f2_mod3
    {p q r k A : ℕ} (hr_p : r.Prime) (hr13 : 13 ≤ r) (hq19 : 19 ≤ q) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ 4) = A * q) (hr_p1 : r ∣ p + 1) :
    2 * p < 5 * r ^ 7 := by
  have hdvd := modular_bridge_dvd_of_dvd_h (f := 2) hr_p hk hA hr_p1
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | hp
    · rw [h0, zero_mul] at hA; have := sigma_prime_pow_pos_e13 (e := 4) hr_p; omega
    · exact hp
  have hr_le : r ≤ A ^ 2 * (k + 1) + A + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hle_2 : A ^ 2 * (k + 1) + A + 1 ≤ 2 * A ^ 2 * k := by
    have h1 : A + 1 ≤ 2 * A ^ 2 := by nlinarith
    have h2 : A ^ 2 * 2 ≤ A ^ 2 * (k - 1) := Nat.mul_le_mul_left (A ^ 2) (by omega)
    have h3 : A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * k := by
      calc A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * (k - 1 + 1) := by ring
        _ = A ^ 2 * k := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hr_le2 : r ≤ 2 * A ^ 2 * k := le_trans hr_le hle_2
  have hr_lin : 12 * σ 1 (r ^ 4) < 13 * r ^ 4 :=
    linear_sigma_prime_pow_lt_e13 hr_p hr13 (by decide) 4
  have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
    have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
    omega
  have hq_pos : 0 < q := by omega
  have hmul : (144 * 361 * q ^ 2 * r) * (2 * p) < (144 * 361 * q ^ 2 * r) * (5 * r ^ 7) := by
    have hc : 4 * 169 * 381 ≤ 5 * 144 * 361 := by norm_num
    have hsq := Nat.pow_lt_pow_left hr_lin (by decide : 2 ≠ 0)
    calc (144 * 361 * q ^ 2 * r) * (2 * p)
        = 2 * 144 * 361 * p * q ^ 2 * r := by ring
      _ ≤ 2 * 144 * 361 * p * q ^ 2 * (2 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le2
      _ = 4 * (12 * (A * q)) ^ 2 * (361 * (k * p)) := by ring
      _ = 4 * (12 * σ 1 (r ^ 4)) ^ 2 * (361 * (q ^ 2 + q + 1)) := by rw [← hA, ← hk]
      _ < 4 * (13 * r ^ 4) ^ 2 * (361 * (q ^ 2 + q + 1)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
      _ ≤ 4 * (13 * r ^ 4) ^ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq_quad
      _ = (4 * 169 * 381) * (q ^ 2 * r ^ 8) := by ring
      _ ≤ (5 * 144 * 361) * (q ^ 2 * r ^ 8) := Nat.mul_le_mul_right _ hc
      _ = (144 * 361 * q ^ 2 * r) * (5 * r ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma A — Corollary 3 (general `f ≥ 1`)]**:
(1) Unconditionally (`k ≥ 1`, `r, q` odd primes): `2 * p < 27 * r ^ (4 * f - 1)`;
(2) When `k ≥ 3`, `q ≥ 19`, `r ≥ 13`: `2 * p < 5 * r ^ (4 * f - 1)`. -/
theorem modular_bridge_general
    {p q r f k A : ℕ} (hq_p : q.Prime) (hq_odd : Odd q)
    (hr_p : r.Prime) (hr_odd : Odd r) (hf1 : 1 ≤ f)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q) (hr_p1 : r ∣ p + 1) :
    2 * p < 27 * r ^ (4 * f - 1) ∧
    (3 ≤ k → 19 ≤ q → 13 ≤ r → 2 * p < 5 * r ^ (4 * f - 1)) := by
  have hdvd := modular_bridge_dvd_of_dvd_h hr_p hk hA hr_p1
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | hp
    · rw [h0, zero_mul] at hA; have := sigma_prime_pow_pos_e13 (e := 2 * f) hr_p; omega
    · exact hp
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hk; omega
    · exact hp
  have hr_le : r ≤ A ^ 2 * (k + 1) + A + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hsplit : r * r ^ (4 * f - 1) = r ^ (4 * f) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 4 * f)]
  have hq_lt : 2 * (q ^ 2 + q + 1) < 3 * q ^ 2 := by
    simpa only [sigma_one_prime_sq_e13 hq_p] using two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2
  have hr_lt : 2 * σ 1 (r ^ (2 * f)) < 3 * r ^ (2 * f) :=
    two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd (2 * f)
  refine ⟨?_, fun hk3 hq19 hr13 ↦ ?_⟩
  · have hle_4 : A ^ 2 * (k + 1) + A + 1 ≤ 4 * A ^ 2 * k := by
      have h1 : A + 1 ≤ 2 * A ^ 2 := by nlinarith
      have h2 : A ^ 2 * 2 ≤ A ^ 2 * (3 * k - 1) := Nat.mul_le_mul_left (A ^ 2) (by omega)
      have h3 : A ^ 2 * (3 * k - 1) + A ^ 2 = 3 * A ^ 2 * k := by
        calc A ^ 2 * (3 * k - 1) + A ^ 2 = A ^ 2 * (3 * k - 1 + 1) := by ring
          _ = A ^ 2 * (3 * k) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 3 * A ^ 2 * k := by ring
      nlinarith
    have hr_le4 : r ≤ 4 * A ^ 2 * k := le_trans hr_le hle_4
    have hsq := Nat.pow_lt_pow_left hr_lt (by decide : 2 ≠ 0)
    have hmul : (q ^ 2 * r) * (2 * p) < (q ^ 2 * r) * (27 * r ^ (4 * f - 1)) := by
      calc (q ^ 2 * r) * (2 * p) = 2 * p * q ^ 2 * r := by ring
        _ ≤ 2 * p * q ^ 2 * (4 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le4
        _ = (2 * (A * q)) ^ 2 * (2 * (k * p)) := by ring
        _ = (2 * σ 1 (r ^ (2 * f))) ^ 2 * (2 * (q ^ 2 + q + 1)) := by rw [← hA, ← hk]
        _ < (3 * r ^ (2 * f)) ^ 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hsq hq_lt
        _ = 27 * q ^ 2 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
        _ = 27 * q ^ 2 * (r * r ^ (4 * f - 1)) := by rw [hsplit]
        _ = (q ^ 2 * r) * (27 * r ^ (4 * f - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hle_2 : A ^ 2 * (k + 1) + A + 1 ≤ 2 * A ^ 2 * k := by
      have h1 : A + 1 ≤ 2 * A ^ 2 := by nlinarith
      have h2 : A ^ 2 * 2 ≤ A ^ 2 * (k - 1) := Nat.mul_le_mul_left (A ^ 2) (by omega)
      have h3 : A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * k := by
        calc A ^ 2 * (k - 1) + A ^ 2 = A ^ 2 * (k - 1 + 1) := by ring
          _ = A ^ 2 * k := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    have hr_le2 : r ≤ 2 * A ^ 2 * k := le_trans hr_le hle_2
    have hr_lin : 12 * σ 1 (r ^ (2 * f)) < 13 * r ^ (2 * f) :=
      linear_sigma_prime_pow_lt_e13 hr_p hr13 (by decide) (2 * f)
    have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
      have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
      omega
    have hsq := Nat.pow_lt_pow_left hr_lin (by decide : 2 ≠ 0)
    have hc : 4 * 169 * 381 ≤ 5 * 144 * 361 := by norm_num
    have hmul : (144 * 361 * q ^ 2 * r) * (2 * p) < (144 * 361 * q ^ 2 * r) * (5 * r ^ (4 * f - 1)) := by
      calc (144 * 361 * q ^ 2 * r) * (2 * p) = 2 * 144 * 361 * p * q ^ 2 * r := by ring
        _ ≤ 2 * 144 * 361 * p * q ^ 2 * (2 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le2
        _ = 4 * (12 * (A * q)) ^ 2 * (361 * (k * p)) := by ring
        _ = 4 * (12 * σ 1 (r ^ (2 * f))) ^ 2 * (361 * (q ^ 2 + q + 1)) := by rw [← hA, ← hk]
        _ < 4 * (13 * r ^ (2 * f)) ^ 2 * (361 * (q ^ 2 + q + 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
        _ ≤ 4 * (13 * r ^ (2 * f)) ^ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq_quad
        _ = (4 * 169 * 381) * (q ^ 2 * r ^ (4 * f)) := by
            rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
        _ ≤ (5 * 144 * 361) * (q ^ 2 * r ^ (4 * f)) := Nat.mul_le_mul_right _ hc
        _ = (5 * 144 * 361) * (q ^ 2 * (r * r ^ (4 * f - 1))) := by rw [hsplit]
        _ = (144 * 361 * q ^ 2 * r) * (5 * r ^ (4 * f - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma B — Square-Preimage Modular Bridge in Case `C1` (`r ∣ h`)]**:
If `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`), `r^2 + r + 1 = j * q^2` (`j ≥ 3`),
and `2 * r ∣ p + 1` (i.e. `r ∣ h = (p + 1) / 2`), then `p * q < 7 * r ^ 2`. -/
theorem c1_square_preimage_pq_lt_seven_mul_sq
    {p q r k j : ℕ} (hq19 : 19 ≤ q) (hk3 : 3 ≤ k) (hj3 : 3 ≤ j)
    (hk : q ^ 2 + q + 1 = k * p) (hj : r ^ 2 + r + 1 = j * q ^ 2)
    (hr_h : 2 * r ∣ p + 1) :
    p * q < 7 * r ^ 2 := by
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | hp
    · rw [h0, mul_zero] at hk; omega
    · exact hp
  have hr_ge_q : q < r := by
    have h1 : q ^ 2 < r ^ 2 + r + 1 := by
      calc q ^ 2 < 3 * q ^ 2 := by nlinarith
        _ ≤ j * q ^ 2 := Nat.mul_le_mul_right _ hj3
        _ = r ^ 2 + r + 1 := hj.symm
    nlinarith
  have hr20 : 20 ≤ r := by omega
  have h2r_le_p1 : 2 * r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hr_h
  have h3p_le : 3 * p ≤ q ^ 2 + q + 1 := by
    calc 3 * p ≤ k * p := Nat.mul_le_mul_right p hk3
      _ = q ^ 2 + q + 1 := hk.symm
  have h5r_le_q2 : 5 * r < q ^ 2 := by nlinarith
  obtain ⟨A, hA⟩ := hr_h
  have hr_dvd_expr : r ∣ j * (q + k + 1) + 1 := by
    have hid : 2 * j * k * A * r = r * (r + 1) + (j * (q + k + 1) + 1) := by
      have h1 : j * (k * p) = j * (q ^ 2 + q + 1) := congrArg (j * ·) hk.symm
      calc 2 * j * k * A * r = j * k * (2 * r * A) := by ring
        _ = j * k * (p + 1) := by rw [← hA]
        _ = j * (k * p) + j * k := by ring
        _ = j * (q ^ 2 + q + 1) + j * k := by rw [h1]
        _ = (j * q ^ 2) + (j * (q + k + 1)) := by ring
        _ = (r ^ 2 + r + 1) + j * (q + k + 1) := by rw [← hj]
        _ = r * (r + 1) + (j * (q + k + 1) + 1) := by ring
    exact (Nat.dvd_add_right (dvd_mul_right r (r + 1))).mp
      (hid ▸ dvd_mul_left r (2 * j * k * A))
  obtain ⟨M, hM⟩ := hr_dvd_expr
  set B : ℕ := j * (k + 1) + 1
  have hMr_eq : M * r = j * q + B := by
    dsimp only [B]; linarith
  have hM2_gt_j : j + 1 ≤ M ^ 2 := by
    by_contra hle
    have hM2_le : M ^ 2 ≤ j := by omega
    have hlt1 : j * q < M * r := by dsimp only [B] at hMr_eq; omega
    have hsq1 : (j * q) ^ 2 < (M * r) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide : 2 ≠ 0)
    have h2 : (M * r) ^ 2 ≤ j * r ^ 2 := by
      calc (M * r) ^ 2 = M ^ 2 * r ^ 2 := by ring
        _ ≤ j * r ^ 2 := Nat.mul_le_mul_right _ hM2_le
    have h3 : (j * q) ^ 2 = j * (r ^ 2 + r + 1) := by
      calc (j * q) ^ 2 = j * (j * q ^ 2) := by ring
        _ = j * (r ^ 2 + r + 1) := by rw [← hj]
    nlinarith
  have hsq_id : M ^ 2 * r ^ 2 = j * (r ^ 2 + r + 1) + 2 * B * j * q + B ^ 2 := by
    have h1 : (M * r) ^ 2 = (j * q + B) ^ 2 := congrArg (· ^ 2) hMr_eq
    have h2 : (j * q) ^ 2 = j * (r ^ 2 + r + 1) := by
      calc (j * q) ^ 2 = j * (j * q ^ 2) := by ring
        _ = j * (r ^ 2 + r + 1) := by rw [← hj]
    calc M ^ 2 * r ^ 2 = (M * r) ^ 2 := by ring
      _ = (j * q + B) ^ 2 := h1
      _ = (j * q) ^ 2 + 2 * B * j * q + B ^ 2 := by ring
      _ = j * (r ^ 2 + r + 1) + 2 * B * j * q + B ^ 2 := by rw [h2]
  have hr2_le : r ^ 2 ≤ j * r + j + 2 * B * j * q + B ^ 2 := by
    have h1 : (j + 1) * r ^ 2 ≤ M ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ hM2_gt_j
    nlinarith
  -- Step 1: bound `j * r + j` strictly below `(1/3) * r^2` using `5 * r < q^2`
  have h3jr : 3 * (j * r + j) < r ^ 2 := by
    have hmul : q ^ 2 * (3 * (j * r + j)) < q ^ 2 * r ^ 2 := by
      calc q ^ 2 * (3 * (j * r + j)) = 3 * (r + 1) * (j * q ^ 2) := by ring
        _ = 3 * (r + 1) * (r ^ 2 + r + 1) := by rw [← hj]
        _ < (5 * r) * r ^ 2 := by nlinarith
        _ < q ^ 2 * r ^ 2 := Nat.mul_lt_mul_of_pos_right h5r_le_q2 (by positivity)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2r2_le : 2 * r ^ 2 < 3 * (2 * B * j * q + B ^ 2) := by omega
  -- Step 2: bound `B` in terms of `j * k` and `j * q`
  have h9B : 9 * B ≤ 13 * j * k := by dsimp only [B]; nlinarith
  have h2k_lt_q : 2 * k < q := by
    have h3q_2r : 3 * q < 2 * r := by
      have hq3 : 3 * q ^ 2 ≤ r ^ 2 + r + 1 := by
        calc 3 * q ^ 2 ≤ j * q ^ 2 := Nat.mul_le_mul_right _ hj3
          _ = r ^ 2 + r + 1 := hj.symm
      nlinarith
    have h3q_p1 : 3 * q < p + 1 := by omega
    have hp_ge : 3 * q ≤ p := by omega
    have hmul' : p * (2 * k) < p * q := by
      calc p * (2 * k) = 2 * (k * p) := by ring
        _ = 2 * (q ^ 2 + q + 1) := by rw [← hk]
        _ < (3 * q) * q := by nlinarith
        _ ≤ p * q := Nat.mul_le_mul_right q hp_ge
    exact Nat.lt_of_mul_lt_mul_left hmul'
  have h18B_lt : 18 * B < 13 * j * q := by
    calc 18 * B = 2 * (9 * B) := by ring
      _ ≤ 2 * (13 * j * k) := Nat.mul_le_mul_left 2 h9B
      _ = 13 * j * (2 * k) := by ring
      _ < 13 * j * q := Nat.mul_lt_mul_of_pos_left h2k_lt_q (by positivity)
  -- So `18 * (2 * B * j * q + B^2) = B * (36 * j * q + 18 * B) < B * (49 * j * q)`,
  -- hence `162 * (2 * B * j * q + B^2) < (9 * B) * (49 * j * q) ≤ 13 * 49 * j^2 * k * q = 637 * j^2 * k * q`
  have h324r2 : 324 * r ^ 2 < 1911 * j ^ 2 * k * q := by
    have h1 : 18 * (2 * B * j * q + B ^ 2) < 49 * B * j * q := by
      have : B * (18 * B) < B * (13 * j * q) :=
        Nat.mul_lt_mul_of_pos_left h18B_lt (by dsimp only [B]; positivity)
      linarith
    have h2 : 162 * (2 * B * j * q + B ^ 2) < 637 * j ^ 2 * k * q := by
      calc 162 * (2 * B * j * q + B ^ 2) = 9 * (18 * (2 * B * j * q + B ^ 2)) := by ring
        _ < 9 * (49 * B * j * q) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 49 * (9 * B) * j * q := by ring
        _ ≤ 49 * (13 * j * k) * j * q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 49 h9B))
        _ = 637 * j ^ 2 * k * q := by ring
    calc 324 * r ^ 2 = 162 * (2 * r ^ 2) := by ring
      _ < 162 * (3 * (2 * B * j * q + B ^ 2)) := Nat.mul_lt_mul_of_pos_left h2r2_le (by decide)
      _ = 3 * (162 * (2 * B * j * q + B ^ 2)) := by ring
      _ < 3 * (637 * j ^ 2 * k * q) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 1911 * j ^ 2 * k * q := by ring
  -- Multiply by `p * q^3` and cancel `q^2 * r^2`:
  have hr_quad : 400 * (r ^ 2 + r + 1) ≤ 421 * r ^ 2 := by
    have hid : 400 * (r ^ 2 + r + 1) + (r - 20) * (21 * r + 20) = 421 * r ^ 2 := by zify [hr20]; ring
    omega
  have hq_quad : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by
    have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 381 * q ^ 2 := by zify [hq19]; ring
    omega
  have hc : 1911 * 421 ^ 2 * 381 ≤ 7 * 324 * 400 ^ 2 * 361 := by norm_num
  have hmul : (324 * 400 ^ 2 * 361 * q ^ 2 * r ^ 2) * (p * q) <
      (324 * 400 ^ 2 * 361 * q ^ 2 * r ^ 2) * (7 * r ^ 2) := by
    calc (324 * 400 ^ 2 * 361 * q ^ 2 * r ^ 2) * (p * q)
        = (400 ^ 2 * 361 * p * q ^ 3) * (324 * r ^ 2) := by ring
      _ < (400 ^ 2 * 361 * p * q ^ 3) * (1911 * j ^ 2 * k * q) :=
          Nat.mul_lt_mul_of_pos_left h324r2 (by positivity)
      _ = 1911 * (400 * (j * q ^ 2)) ^ 2 * (361 * (k * p)) := by ring
      _ = 1911 * (400 * (r ^ 2 + r + 1)) ^ 2 * (361 * (q ^ 2 + q + 1)) := by rw [← hj, ← hk]
      _ ≤ 1911 * (421 * r ^ 2) ^ 2 * (381 * q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1911 (Nat.pow_le_pow_left hr_quad 2)) hq_quad
      _ = (1911 * 421 ^ 2 * 381) * (q ^ 2 * r ^ 4) := by ring
      _ ≤ (7 * 324 * 400 ^ 2 * 361) * (q ^ 2 * r ^ 4) := Nat.mul_le_mul_right _ hc
      _ = (324 * 400 ^ 2 * 361 * q ^ 2 * r ^ 2) * (7 * r ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma C — `Φ₃` Mutual Reciprocity (`r₂ ∣ t^2 + t + 1` and `t ∣ r₂^2 + r₂ + 1`)]**:
If `t^2 + t + 1 = j * r₂` and `t ∣ r₂^2 + r₂ + 1` with `t ≥ 5`, then
`t ∣ j^2 + j + 1` and consequently `r₂ ^ 2 < 3 * t ^ 3`. -/
theorem phi3_mutual_reciprocity_bound
    {r₂ t j : ℕ} (ht5 : 5 ≤ t)
    (hj : t ^ 2 + t + 1 = j * r₂) (ht_dvd : t ∣ r₂ ^ 2 + r₂ + 1) :
    t ∣ j ^ 2 + j + 1 ∧ r₂ ^ 2 < 3 * t ^ 3 := by
  have hj_pos : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | hp
    · rw [h0, zero_mul] at hj; omega
    · exact hp
  have ht_dvd_j : t ∣ j ^ 2 + j + 1 := by
    have hid : j ^ 2 * (r₂ ^ 2 + r₂ + 1) =
        t * (t ^ 3 + 2 * t ^ 2 + (3 + j) * t + (2 + j)) + (j ^ 2 + j + 1) := by
      have h1 : j ^ 2 * (r₂ ^ 2 + r₂ + 1) = (j * r₂) ^ 2 + j * (j * r₂) + j ^ 2 := by ring
      rw [h1, ← hj]; ring
    exact (Nat.dvd_add_right (dvd_mul_right t _)).mp
      (hid ▸ dvd_mul_of_dvd_right ht_dvd (j ^ 2))
  have ht_le : t ≤ j ^ 2 + j + 1 := Nat.le_of_dvd (by positivity) ht_dvd_j
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj1 : j = 1 := by omega
    rw [hj1] at ht_le; omega
  have h4t : 4 * t ≤ 7 * j ^ 2 := by nlinarith
  have ht_quad : 25 * (t ^ 2 + t + 1) ≤ 31 * t ^ 2 := by
    have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
    omega
  have hc : 7 * 31 ^ 2 < 3 * 4 * 25 ^ 2 := by norm_num
  have hmul : (4 * 25 ^ 2 * t) * r₂ ^ 2 < (4 * 25 ^ 2 * t) * (3 * t ^ 3) := by
    calc (4 * 25 ^ 2 * t) * r₂ ^ 2 = 25 ^ 2 * r₂ ^ 2 * (4 * t) := by ring
      _ ≤ 25 ^ 2 * r₂ ^ 2 * (7 * j ^ 2) := Nat.mul_le_mul_left _ h4t
      _ = 7 * (25 * (j * r₂)) ^ 2 := by ring
      _ = 7 * (25 * (t ^ 2 + t + 1)) ^ 2 := by rw [← hj]
      _ ≤ 7 * (31 * t ^ 2) ^ 2 := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left ht_quad 2)
      _ = (7 * 31 ^ 2) * t ^ 4 := by ring
      _ < (3 * 4 * 25 ^ 2) * t ^ 4 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = (4 * 25 ^ 2 * t) * (3 * t ^ 3) := by ring
  exact ⟨ht_dvd_j, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- Small-`p` shortcut (`p ≤ 97`): closes all three target bounds immediately
(with `rad(n)^13 < n^8` using zero `10^17`, and `2^21 * rad^13 < n^8` & `3000000 * rad^8 < n^5`
using `10^17 ≤ n`). -/
private theorem small_p_all_bounds_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hp97 : P.p ≤ 97) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have h97 : 225 * (radical n) ^ 2 < 98 * n ^ 1 := by
    rw [pow_one]
    have h1 : 225 * (radical n) ^ 2 ≤ 97 * n :=
      le_trans h225 (Nat.mul_le_mul_right n hp97)
    have h2 : 97 * n < 98 * n := Nat.mul_lt_mul_of_pos_right (by decide) hperf.2
    exact lt_of_le_of_lt h1 h2
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  refine ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h97 (by decide) (by decide) (by norm_num),
    fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h97 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h97 (by decide) (by decide) (by norm_num)⟩⟩

/-! ### Block 2 — Branch `H2a` (`f_r = 2`) & Branch `H2b` (`f_r ≥ 3`) -/

/-- In `H2a` with `q ≡ 1 [3]`, `r ∈ {3, 5, 7, 11}` cannot satisfy `q ∣ σ(r^4)`, so `13 ≤ r`. -/
private theorem h2a_r_ge_thirteen_of_mod_three_eq_one_e13
    {q r : ℕ} (hq_p : q.Prime) (hq1 : q % 3 = 1) (hr_p : r.Prime) (hr_odd : Odd r)
    (hq_dvd : q ∣ σ 1 (r ^ 4)) : 13 ≤ r := by
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  by_contra hlt
  have hcases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
    have := Nat.odd_iff.mp hr_odd; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [sigma_one_prime_four_e13 (by norm_num), show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_dvd
    have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_dvd)
    omega
  · rw [sigma_one_prime_four_e13 (by norm_num), show 5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 11 * 71 by norm_num] at hq_dvd
    rcases hq_p.dvd_mul.mp hq_dvd with h1 | h2
    · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h1; omega
    · have : q = 71 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h2; omega
  · rw [sigma_one_prime_four_e13 (by norm_num), show 7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801 by norm_num] at hq_dvd
    have : q = 2801 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hq_dvd
    omega
  · exact absurd hr_p (by norm_num)
  · rw [sigma_one_prime_four_e13 (by norm_num), show 11 ^ 4 + 11 ^ 3 + 11 ^ 2 + 11 + 1 = 5 * 3221 by norm_num] at hq_dvd
    rcases hq_p.dvd_mul.mp hq_dvd with h1 | h2
    · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h1; omega
    · have : q = 3221 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h2; omega

/-- **[Block 2 — Branch `H2a` (`e_q = 1, f_r = 2`)]**:
Closes Branch `H2a` (when `e_t ≤ 2` for any second `q`-preimage `t`; `e_t ≥ 3` dispatches to `H2b`)
using Lemma A on the 3-way split `(r ∤ h)` (`17/28`), `(t ∤ h ∧ r ∣ h)` (`59/98`),
and `(t ∣ h ∧ r ∣ h)` (`83/136`), yielding:
- `(radical n) ^ 13 < n ^ 8` (ZERO `10^17`, ZERO Pocklington),
- `2 ^ 21 * (radical n) ^ 13 < n ^ 8` (with `10^17`),
- `3000000 * (radical n) ^ 8 < n ^ 5` (with `10^17`, ZERO Pocklington). -/
theorem odd_perfect_branch_H2a_eight_thirteenths
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_dvd_σr : q ∣ σ 1 (r ^ 4))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
      q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  by_cases hp97 : P.p ≤ 97
  · exact small_p_all_bounds_e13 hodd hperf P hp97
  push Not at hp97
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_e13 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_e13 hodd P hr_mem
  have h3r_rad : 3 * r * radical n ≤ P.p * P.m := brauer_three_mul_r_rad_le_e13 hodd hperf P hr_mem hf2
  have hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
    have hsq := Nat.pow_le_pow_left h3r_rad 2
    refine Nat.le_of_mul_le_mul_left ?_ P.hp_prime.pos
    calc P.p * (9 * r ^ 2 * (radical n) ^ 2) = P.p * (3 * r * radical n) ^ 2 := by ring
      _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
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
    rw [sigma_one_prime_four_e13 Nat.prime_three, show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_dvd_σr
    exact hq_ne11 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_dvd_σr))
  have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
    euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
  by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ 4)
  · -- Subcase 1: q^2 | σ(r^4) => 36^3 * 1402843 * rad^12 < 7082 * n^7
    have h2q2 : 2 * q ^ 2 < 3 * r ^ 4 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq2_r))
        (two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd 4)
    have h2p : 2 * P.p < 3 * q ^ 2 := by
      have hp_le : P.p ≤ σ 1 (q ^ 2) := by
        rw [sigma_one_prime_sq_e13 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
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
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by decide) (by decide) (by norm_num)⟩⟩
  · -- Subcase 2: q ∥ σ(r^4), so there is a second prime t ≠ r, q with q ∣ σ(t^(2*e_t))
    have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
      have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ 4) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
        rw [sigma_m_prod_e13 P, ← Finset.mul_prod_erase _ _ hr_mem, hf2]
      rw [hsplit] at hq_sq_dvd
      rcases hq_dvd_σr with ⟨u, hu⟩
      have hq_nu : ¬ (q ∣ u) := fun h ↦ hq2_r (by rw [hu, sq]; exact mul_dvd_mul_left q h)
      rw [hu, sq, mul_assoc] at hq_sq_dvd
      exact (hq_p.coprime_iff_not_dvd.mpr hq_nu).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
    obtain ⟨t, ht_er, hq_dvd_σt⟩ := prime_dvd_finset_prod_e13 _ _ hq_p hq_dvd_rest
    have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
    have ht_neq : t ≠ q := fun h ↦ by
      rw [h] at hq_dvd_σt
      exact (hq_p.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hq_p _)) hq_dvd_σt
    have het_pos : 1 ≤ P.m.factorization t :=
      (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
    have het_le2 : P.m.factorization t ≤ 2 := hno_h2b t ht_mem ht_neq ht_ner hq_dvd_σt
    by_cases het2 : P.m.factorization t = 2
    · -- Subcase 2a: e_t = 2 (both r, t ≥ 5 => 7/12 with C_13 > 10^8 and C_8 > 6e6!)
      have ht_ne3 : t ≠ 3 := by
        intro h3; subst h3
        rw [het2, sigma_one_prime_four_e13 Nat.prime_three, show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by norm_num] at hq_dvd_σt
        exact hq_ne11 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp (hq_p.dvd_of_dvd_pow hq_dvd_σt))
      have ht5 : 5 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
      have hrt_rad : r * t * radical n ≤ P.p * P.m := by
        have h1 := mul_pow_pred_mul_radical_le_e13 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ner)
        rw [hf2, het2, show 2 - 1 = 1 by decide, pow_one, pow_one] at h1
        calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h4q_r : 4 * q < 5 * r ^ 4 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq_dvd_σr))
          (linear_sigma_prime_pow_lt_e13 hr_p hr5 (by decide) 4)
      have h4q_t : 4 * q < 5 * t ^ 4 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 ht_p) (by simpa only [het2] using hq_dvd_σt)))
          (linear_sigma_prime_pow_lt_e13 ht_p ht5 (by decide) 4)
      have h16p : 16 * 3481 * P.p < 25 * 3541 * (r * t) ^ 4 := by
        have hmul_q : 16 * q ^ 2 < 25 * (r * t) ^ 4 := by
          calc 16 * q ^ 2 = (4 * q) * (4 * q) := by ring
            _ < (5 * r ^ 4) * (5 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h4q_r h4q_t
            _ = 25 * (r * t) ^ 4 := by ring
        calc 16 * 3481 * P.p = 16 * (3481 * P.p) := by ring
          _ ≤ 16 * (3541 * q ^ 2) := Nat.mul_le_mul_left 16 h3481
          _ = 3541 * (16 * q ^ 2) := by ring
          _ < 3541 * (25 * (r * t) ^ 4) := Nat.mul_lt_mul_of_pos_left hmul_q (by positivity)
          _ = 25 * 3541 * (r * t) ^ 4 := by ring
      have hrad4 : 16 * 3481 * (radical n) ^ 4 < 25 * 3541 * P.p * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
        calc P.p * (16 * 3481 * (radical n) ^ 4) = (16 * 3481 * P.p) * (radical n) ^ 4 := by ring
          _ < (25 * 3541 * (r * t) ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h16p (pow_pos hrad_pos 4)
          _ = 25 * 3541 * (r * t * radical n) ^ 4 := by ring
          _ ≤ 25 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrt_rad 4)
          _ = P.p * (25 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (25 * 3541 * P.p * n ^ 2) := by rw [← hn1]
      have h12 : (16 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (25 * 3541) ^ 3 * 7082 * n ^ 7 := by
        have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
        calc (16 * 3481) ^ 3 * 1402843 * (radical n) ^ 12
            = 1402843 * (16 * 3481 * (radical n) ^ 4) ^ 3 := by ring
          _ < 1402843 * (25 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (25 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
          _ < (25 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
          _ = (25 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
      exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
        fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
          upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num)⟩⟩
    · -- Subcase 2b: e_t = 1 => q | t^2+t+1 => q ≡ 1 (mod 3), q ≥ 19, r ≥ 13, t ≥ 5!
      have het1 : P.m.factorization t = 1 := by omega
      have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := by
        rwa [het1, mul_one, sigma_one_prime_sq_e13 ht_p] at hq_dvd_σt
      have hq1 : q % 3 = 1 := by
        have hne0 : q % 3 ≠ 0 := fun h0 ↦
          hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 t hq_dvd_t2
        omega
      have hq19_361 : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
        rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
        · exact absurd h13 hq_ne13
        · exact h
      obtain ⟨hq19, h361⟩ := hq19_361
      have hr13 : 13 ≤ r := h2a_r_ge_thirteen_of_mod_three_eq_one_e13 hq_p hq1 hr_p hr_odd hq_dvd_σr
      have ht5 : 5 ≤ t := by
        have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
        by_contra hlt; have ht_eq3 : t = 3 := by have := Nat.odd_iff.mp ht_odd; omega
        rw [ht_eq3] at hq_dvd_t2
        exact hq_ne13 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hq_dvd_t2)
      -- Upgraded direct 5/8 bound with `r ≥ 13` (ZERO `10^17`, gives `3,148,000 > 3,000,000`!)
      have h12q_r4 : 12 * q < 13 * r ^ 4 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq_dvd_σr))
          (linear_sigma_prime_pow_lt_e13 hr_p hr13 (by decide) 4)
      have h3M : 3000000 * (radical n) ^ 8 < n ^ 5 := by
        have hp_r8 : 144 * 361 * P.p < 169 * 127 * r ^ 8 := by
          have hsq : 144 * q ^ 2 < 169 * r ^ 8 := by
            calc 144 * q ^ 2 = (12 * q) ^ 2 := by ring
              _ < (13 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h12q_r4 (by decide)
              _ = 169 * r ^ 8 := by ring
          calc 144 * 361 * P.p = 144 * (361 * P.p) := by ring
            _ ≤ 144 * (127 * q ^ 2) := Nat.mul_le_mul_left 144 h361
            _ = 127 * (144 * q ^ 2) := by ring
            _ < 127 * (169 * r ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
            _ = 169 * 127 * r ^ 8 := by ring
        have hrad8 : 144 * 361 * 3 ^ 8 * (radical n) ^ 8 < 169 * 127 * P.p ^ 3 * n ^ 4 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
          calc P.p * (144 * 361 * 3 ^ 8 * (radical n) ^ 8) = (144 * 361 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (169 * 127 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right hp_r8 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 8))
            _ = 169 * 127 * (3 * r * radical n) ^ 8 := by ring
            _ ≤ 169 * 127 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3r_rad 8)
            _ = P.p * (169 * 127 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p * (169 * 127 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
        have hmul : 144 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8 < 169 * 127 * 7082 * n ^ 5 := by
          calc 144 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8
              = 1402843 * (144 * 361 * 3 ^ 8 * (radical n) ^ 8) := by ring
            _ < 1402843 * (169 * 127 * P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hrad8 (by positivity)
            _ = 169 * 127 * (1402843 * P.p ^ 3) * n ^ 4 := by ring
            _ < 169 * 127 * (7082 * n) * n ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 4)
            _ = 169 * 127 * 7082 * n ^ 5 := by ring
        have hc : 3000000 * (169 * 127 * 7082) ≤ 144 * 361 * 3 ^ 8 * 1402843 := by norm_num
        refine Nat.lt_of_mul_lt_mul_left (a := 169 * 127 * 7082) ?_
        calc 169 * 127 * 7082 * (3000000 * (radical n) ^ 8)
            = (3000000 * (169 * 127 * 7082)) * (radical n) ^ 8 := by ring
          _ ≤ (144 * 361 * 3 ^ 8 * 1402843) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
          _ < 169 * 127 * 7082 * n ^ 5 := hmul
      -- Now prove BOTH `rad^13 < n^8` (no 10^17) and `2^21 * rad^13 < n^8` (with 10^17) via Lemma A!
      have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
      have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_p ht_p).mpr ht_neq.symm
      have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_p ht_p).mpr ht_ner.symm
      have hqrt_dvd : q * r ^ 2 * t ∣ P.m := by
        have hr2_dvd : r ^ 2 ∣ P.m := by rw [← hf2]; exact Nat.ordProj_dvd P.m r
        have h1 : q * r ^ 2 ∣ P.m := (hcop_qr.pow_right 2).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hq_mem) hr2_dvd
        exact (hcop_qt.mul_left (hcop_rt.pow_left 2)).mul_dvd_of_dvd_of_dvd h1
          (Nat.dvd_of_mem_primeFactors ht_mem)
      set M_T : ℕ := P.m / (q * r ^ 2 * t)
      have hm_fac : P.m = q * r ^ 2 * t * M_T := (Nat.mul_div_cancel' hqrt_dvd).symm
      have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
      have hM0 : P.p * q ^ 2 * r ^ 4 * t ^ 2 ≤ n := by
        calc P.p * q ^ 2 * r ^ 4 * t ^ 2 = P.p * (q * r ^ 2 * t) ^ 2 * 1 := by ring
          _ ≤ P.p * (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 M_T hMT_pos)
          _ = P.p * (q * r ^ 2 * t * M_T) ^ 2 := by ring
          _ = n := by rw [← hm_fac, ← hn1]
      have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos; have hTpos := ht_p.pos
      have hh_dvd_rtMT : P.s * P.v ^ 2 ∣ r ^ 4 * t ^ 2 * M_T ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by
          have : P.m ^ 2 = q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by rw [hm_fac]; ring
          rw [← this, hm2_eq]; exact dvd_mul_right _ _
        exact ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have h13_both : (radical n) ^ 13 < n ^ 8 ∧ (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8) := by
        by_cases hr_h : r ∣ P.s * P.v ^ 2
        · -- `r ∣ h` => Lemma A gives `2 * p < 5 * r^7`
          obtain ⟨k, hk⟩ := hp_dvd_quad
          have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
          have hk3 : 3 ≤ k := by
            have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
            have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
            exact Nat.le_of_mul_le_mul_right this hPpos
          obtain ⟨A, hA⟩ := hq_dvd_σr
          have hA_eq : σ 1 (r ^ 4) = A * q := by rw [mul_comm]; exact hA
          have hr_p1 : r ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2
          have hEr : 2 * P.p < 5 * r ^ 7 :=
            modular_bridge_f2_mod3 hr_p hr13 hq19 hk3 hk_eq hA_eq hr_p1
          by_cases ht_h : t ∣ P.s * P.v ^ 2
          · -- `r ∣ h ∧ t ∣ h` => Lemma A gives `4 * p < 13 * t^3` => `83/136`!
            obtain ⟨B, hB⟩ := hq_dvd_t2
            have hB_eq : t ^ 2 + t + 1 = B * q := by rw [mul_comm]; exact hB
            have ht_p1 : t ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right ht_h 2
            have hEt : 4 * P.p < 13 * t ^ 3 :=
              modular_bridge_f1_mod3 ht_p ht5 hq19 hk3 hk_eq hB_eq ht_p1
            -- Dual: `15*M0 + 68*W2 + 15*W3 + 10*Et + 28*Er => 136*rad < 83*n`
            have hM15 := Nat.pow_le_pow_left hM0 15
            have hW68 := Nat.pow_le_pow_left hW2 68
            have h361_15 := Nat.pow_le_pow_left h361 15
            have hEt_10 := Nat.pow_lt_pow_left hEt (by decide : 10 ≠ 0)
            have hEr_28 := Nat.pow_lt_pow_left hEr (by decide : 28 ≠ 0)
            have h136 : (9 ^ 68 * 361 ^ 15 * 4 ^ 10 * 2 ^ 28) * (radical n) ^ 136 <
                (127 ^ 15 * 13 ^ 10 * 5 ^ 28) * n ^ 83 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 68 * q ^ 30 * r ^ 196 * t ^ 30) ?_
              calc (P.p ^ 68 * q ^ 30 * r ^ 196 * t ^ 30) *
                    ((9 ^ 68 * 361 ^ 15 * 4 ^ 10 * 2 ^ 28) * (radical n) ^ 136)
                  = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 15 * (9 * r ^ 2 * (radical n) ^ 2) ^ 68) *
                      ((361 * P.p) ^ 15 * ((4 * P.p) ^ 10 * (2 * P.p) ^ 28)) := by ring
                _ ≤ (n ^ 15 * (P.p * n) ^ 68) *
                      ((127 * q ^ 2) ^ 15 * ((4 * P.p) ^ 10 * (2 * P.p) ^ 28)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul hM15 hW68) (Nat.mul_le_mul_right _ h361_15)
                _ < (n ^ 15 * (P.p * n) ^ 68) *
                      ((127 * q ^ 2) ^ 15 * ((13 * t ^ 3) ^ 10 * (5 * r ^ 7) ^ 28)) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hEt_10 hEr_28) (by positivity))
                      (by positivity)
                _ = (P.p ^ 68 * q ^ 30 * r ^ 196 * t ^ 30) *
                      ((127 ^ 15 * 13 ^ 10 * 5 ^ 28) * n ^ 83) := by ring
            exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h136 (by positivity) (by decide) (by norm_num),
              fun hn17 ↦ upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h136 (by positivity) (by decide) (by norm_num)⟩
          · -- `r ∣ h ∧ t ∤ h` => `h ∣ r^4 * M_T^2` => `p^2 * q^2 * t^2 < 2 * n` => `59/98`!
            have hh_dvd : P.s * P.v ^ 2 ∣ r ^ 4 * M_T ^ 2 := by
              have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r ^ 4 * M_T ^ 2) := by
                rwa [show r ^ 4 * t ^ 2 * M_T ^ 2 = t ^ 2 * (r ^ 4 * M_T ^ 2) by ring] at hh_dvd_rtMT
              exact ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
            have hh_le : P.s * P.v ^ 2 ≤ r ^ 4 * M_T ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
            have hHnt : P.p ^ 2 * q ^ 2 * t ^ 2 < 2 * n := by
              calc P.p ^ 2 * q ^ 2 * t ^ 2 = (P.p * q ^ 2 * t ^ 2) * P.p := by ring
                _ < (P.p * q ^ 2 * t ^ 2) * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                _ = 2 * P.p * q ^ 2 * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * P.p * q ^ 2 * t ^ 2 * (r ^ 4 * M_T ^ 2) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
                _ = 2 * n := by rw [← hm_fac, ← hn1]
            have h25q : 25 * q ≤ 31 * t ^ 2 := by
              have h1 : q ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hq_dvd_t2
              have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
              omega
            -- Dual: `10*Hnt + 49*W2 + 15*W3 + 10*W4t + 14*Er => 98*rad < 59*n`
            have hH10 := Nat.pow_lt_pow_left hHnt (by decide : 10 ≠ 0)
            have hW49 := Nat.pow_le_pow_left hW2 49
            have h361_15 := Nat.pow_le_pow_left h361 15
            have h25_10 := Nat.pow_le_pow_left h25q 10
            have hEr_14 := Nat.pow_lt_pow_left hEr (by decide : 14 ≠ 0)
            have h98 : (9 ^ 49 * 361 ^ 15 * 25 ^ 10 * 2 ^ 14) * (radical n) ^ 98 <
                (2 ^ 10 * 127 ^ 15 * 31 ^ 10 * 5 ^ 14) * n ^ 59 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 49 * q ^ 30 * r ^ 98 * t ^ 20) ?_
              calc (P.p ^ 49 * q ^ 30 * r ^ 98 * t ^ 20) *
                    ((9 ^ 49 * 361 ^ 15 * 25 ^ 10 * 2 ^ 14) * (radical n) ^ 98)
                  = ((9 * r ^ 2 * (radical n) ^ 2) ^ 49 * (361 * P.p) ^ 15 * (25 * q) ^ 10) *
                      ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 10 * (2 * P.p) ^ 14) := by ring
                _ ≤ ((P.p * n) ^ 49 * (127 * q ^ 2) ^ 15 * (31 * t ^ 2) ^ 10) *
                      ((P.p ^ 2 * q ^ 2 * t ^ 2) ^ 10 * (2 * P.p) ^ 14) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hW49 h361_15) h25_10)
                _ < ((P.p * n) ^ 49 * (127 * q ^ 2) ^ 15 * (31 * t ^ 2) ^ 10) *
                      ((2 * n) ^ 10 * (5 * r ^ 7) ^ 14) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH10 hEr_14) (by positivity)
                _ = (P.p ^ 49 * q ^ 30 * r ^ 98 * t ^ 20) *
                      ((2 ^ 10 * 127 ^ 15 * 31 ^ 10 * 5 ^ 14) * n ^ 59) := by ring
            exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h98 (by positivity) (by decide) (by norm_num),
              fun hn17 ↦ upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h98 (by positivity) (by decide) (by norm_num)⟩
        · -- `r ∤ h` => `h ∣ t^2 * M_T^2` => `p^2 * q^2 * r^4 < 2 * n` => `17/28` (for ANY `t`)!
          have hh_dvd : P.s * P.v ^ 2 ∣ t ^ 2 * M_T ^ 2 := by
            have h1 : P.s * P.v ^ 2 ∣ r ^ 4 * (t ^ 2 * M_T ^ 2) := by
              rwa [mul_assoc] at hh_dvd_rtMT
            exact ((hr_p.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 4).dvd_of_dvd_mul_left h1
          have hh_le : P.s * P.v ^ 2 ≤ t ^ 2 * M_T ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
          have hHnr : P.p ^ 2 * q ^ 2 * r ^ 4 < 2 * n := by
            calc P.p ^ 2 * q ^ 2 * r ^ 4 = (P.p * q ^ 2 * r ^ 4) * P.p := by ring
              _ < (P.p * q ^ 2 * r ^ 4) * (P.p + 1) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
              _ = 2 * P.p * q ^ 2 * r ^ 4 * (P.s * P.v ^ 2) := by rw [hp1]; ring
              _ ≤ 2 * P.p * q ^ 2 * r ^ 4 * (t ^ 2 * M_T ^ 2) := Nat.mul_le_mul_left _ hh_le
              _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
              _ = 2 * n := by rw [← hm_fac, ← hn1]
          -- Dual: `3*Hnr + 14*W2 + 8*W3 + 10*W4 => 28*rad < 17*n`
          have hH3 := Nat.pow_lt_pow_left hHnr (by decide : 3 ≠ 0)
          have hW14 := Nat.pow_le_pow_left hW2 14
          have h361_8 := Nat.pow_le_pow_left h361 8
          have h12_10 := Nat.pow_lt_pow_left h12q_r4 (by decide : 10 ≠ 0)
          have h28 : (9 ^ 14 * 361 ^ 8 * 12 ^ 10) * (radical n) ^ 28 <
              (2 ^ 3 * 127 ^ 8 * 13 ^ 10) * n ^ 17 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 14 * q ^ 16 * r ^ 40) ?_
            calc (P.p ^ 14 * q ^ 16 * r ^ 40) * ((9 ^ 14 * 361 ^ 8 * 12 ^ 10) * (radical n) ^ 28)
                = ((9 * r ^ 2 * (radical n) ^ 2) ^ 14 * (361 * P.p) ^ 8) *
                    ((P.p ^ 2 * q ^ 2 * r ^ 4) ^ 3 * (12 * q) ^ 10) := by ring
              _ ≤ ((P.p * n) ^ 14 * (127 * q ^ 2) ^ 8) *
                    ((P.p ^ 2 * q ^ 2 * r ^ 4) ^ 3 * (12 * q) ^ 10) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hW14 h361_8)
              _ < ((P.p * n) ^ 14 * (127 * q ^ 2) ^ 8) *
                    ((2 * n) ^ 3 * (13 * r ^ 4) ^ 10) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hH3 h12_10) (by positivity)
              _ = (P.p ^ 14 * q ^ 16 * r ^ 40) * ((2 ^ 3 * 127 ^ 8 * 13 ^ 10) * n ^ 17) := by ring
          exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h28 (by positivity) (by decide) (by norm_num),
            fun hn17 ↦ upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h28 (by positivity) (by decide) (by norm_num)⟩
      exact ⟨h13_both.1, fun hn17 ↦ ⟨h13_both.2 hn17, h3M⟩⟩

/-- **[Block 2 — Branch `H2b` (`e_q = 1, f_r ≥ 3`), ZERO `10^17` & ZERO Pocklington]**:
Directly from `odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three` (`1020 * rad^18 < n^11`),
every odd perfect number in Branch `H2b` satisfies `(radical n) ^ 13 < n ^ 8` (and in fact
`400 * (radical n) ^ 13 < n ^ 8`) with ZERO `10^17` and ZERO Pocklington certificates. -/
theorem odd_perfect_branch_H2b_eight_thirteenths_no17
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    (radical n) ^ 13 < n ^ 8 := by
  have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
    hq_mem he1 hp_dvd_σq hr_mem hf3 hq_dvd_r).1
  have h18' : 1020 * (radical n) ^ 18 < 1 * n ^ 11 := by simpa only [one_mul] using h18
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  exact upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18' (by decide) (by decide) (by norm_num)

/-! ### Block 2b — Tight `H2b` (`2^21 * rad^13 < n^8 ∧ 3000000 * rad^8 < n^5`, ZERO Pocklington) -/

private theorem mem_m_primeFactors_of_dvd_sigma_e13 {n u : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hu_p : u.Prime) (hu_ne_p : u ≠ P.p) (hdvd : u ∣ σ 1 (P.m ^ 2)) :
    u ∈ P.m.primeFactors := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨_, _, hm2, hσm⟩ := alpha_one_basic_eqs_e13 P hα1
  rw [hσm] at hdvd
  rcases hu_p.dvd_mul.mp hdvd with h1 | h2
  · exact absurd ((P.hp_prime.eq_one_or_self_of_dvd u h1).resolve_left hu_p.ne_one) hu_ne_p
  · have hu_m2 : u ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h2 _
    exact Nat.mem_primeFactors.mpr ⟨hu_p, hu_p.dvd_of_dvd_pow hu_m2, hm_pos.ne'⟩

private theorem three_dvd_sigma_sq_of_mod_three_eq_one_e13 {u : ℕ} (hu : u.Prime) (hu1 : u % 3 = 1) :
    3 ∣ σ 1 (u ^ 2) := by
  rw [sigma_one_prime_sq_e13 hu]
  have hu_eq : u = 3 * (u / 3) + 1 := by omega
  exact ⟨3 * (u / 3) ^ 2 + 3 * (u / 3) + 1, by nlinarith⟩

private theorem not_27_dvd_sigma_of_v3_eq_one_e13 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv3 : P.m.factorization 3 = 1) : ¬ (27 ∣ σ 1 (P.m ^ 2)) := by
  intro h27
  obtain ⟨_, _, hm2, hσm⟩ := alpha_one_basic_eqs_e13 P hα1
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hcop : Nat.Coprime 27 P.p :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm).pow_left 3
  rw [hσm] at h27
  have h27_ind : 27 ∣ P.index := hcop.dvd_of_dvd_mul_left h27
  have h27_m2 : 3 ^ 3 ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h27_ind _
  have hm_pos : 0 < P.m := m_pos_e13 P
  have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 3 ≠ 0) (pow_ne_zero 2 hm_pos.ne')).mpr h27_m2 3
  rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_three.factorization_self, hv3] at hle
  omega

private theorem contra_of_three_mod_three_eq_one_e13 {n u v w : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hv3 : P.m.factorization 3 = 1)
    (hu : u ∈ P.m.primeFactors) (hv : v ∈ P.m.primeFactors) (hw : w ∈ P.m.primeFactors)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfu : P.m.factorization u = 1) (hfv : P.m.factorization v = 1) (hfw : P.m.factorization w = 1)
    (hu1 : u % 3 = 1) (hv1 : v % 3 = 1) (hw1 : w % 3 = 1) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_e13 P hα1 hv3
  have hsub : ({u, v, w} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod_dvd : ∏ t ∈ ({u, v, w} : Finset ℕ), σ 1 (t ^ (2 * P.m.factorization t)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_prod_e13 P]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hu_not : u ∉ ({v, w} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, huw⟩
  have hv_not : v ∉ ({w} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hvw
  rw [Finset.prod_insert hu_not, Finset.prod_insert hv_not, Finset.prod_singleton,
    hfu, hfv, hfw, mul_one] at hprod_dvd
  have h3u := three_dvd_sigma_sq_of_mod_three_eq_one_e13 (Nat.prime_of_mem_primeFactors hu) hu1
  have h3v := three_dvd_sigma_sq_of_mod_three_eq_one_e13 (Nat.prime_of_mem_primeFactors hv) hv1
  have h3w := three_dvd_sigma_sq_of_mod_three_eq_one_e13 (Nat.prime_of_mem_primeFactors hw) hw1
  have h27 : 27 ∣ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * σ 1 (w ^ 2)) := by
    simpa only [show (27 : ℕ) = 3 * (3 * 3) by decide] using mul_dvd_mul h3u (mul_dvd_mul h3v h3w)
  exact hnot27 (dvd_trans h27 hprod_dvd)

private theorem factorization_prod_apply_e13 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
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

private theorem r_eq_three_f_ge_six_n_lower_e13 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hf6 : 6 ≤ P.m.factorization 3)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ 3 → P.m.factorization t = 1) :
    5 * 3 ^ 12 * 7 ^ 24 ≤ n := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2, hσm⟩ := alpha_one_basic_eqs_e13 P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_mod3_ne0 : P.p % 3 ≠ 0 := fun h0 ↦
    hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
  have hp_mod3 : P.p % 3 = 1 := by
    by_contra hne1
    have hp2 : P.p % 3 = 2 := by omega
    rw [sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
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
    rw [sigma_m_prod_e13 P]
    exact factorization_prod_apply_e13 _ _ 3 (fun t ht ↦ (sigma_prime_pow_pos_e13 (Nat.prime_of_mem_primeFactors ht)).ne')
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
        rw [hvt, mul_one, sigma_one_prime_sq_e13 ht_p]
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
  have h7_le : 7 ^ 12 ≤ ∏ t ∈ S, t := by
    calc 7 ^ 12 ≤ 7 ^ S.card := Nat.pow_le_pow_right (by decide) h12_card
      _ = ∏ _t ∈ S, (7 : ℕ) := (Finset.prod_const 7).symm
      _ ≤ ∏ t ∈ S, t := by
          refine Finset.prod_le_prod fun t ht ↦ ?_
          have hmem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
          have ht1 : t % 3 = 1 := (Finset.mem_filter.mp ht).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors hmem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P hmem
          have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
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
  have hm_ge : 3 ^ 6 * 7 ^ 12 ≤ P.m := by
    have hdvd : 3 ^ 6 * ∏ t ∈ S, t ∣ P.m := h3_cop_S.mul_dvd_of_dvd_of_dvd h3_6_dvd hprodS_dvd
    exact le_trans (Nat.mul_le_mul_left _ h7_le) (Nat.le_of_dvd hm_pos hdvd)
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  calc 5 * 3 ^ 12 * 7 ^ 24 = 5 * (3 ^ 6 * 7 ^ 12) ^ 2 := by ring
    _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
    _ = n := hn1.symm

/-- **[Block 2b — Branch `H2b` (`e_q = 1, f_r ≥ 3`), tight `2^21` & `3,000,000`, ZERO Pocklington]**:
Every odd perfect number in Branch `H2b` satisfies both
`2 ^ 21 * (radical n) ^ 13 < n ^ 8` and `3000000 * (radical n) ^ 8 < n ^ 5`,
using Lemma A at `f = 3`, `σ(r^8)` factorization at `f = 4`, the uniform `13 * r^(4f) ≤ T^5`
shortcut for `r ≥ 13, f ≥ 6`, and purely small-prime 3-adic eliminations (`{23, 7, 79}` for
`r = 13, f = 5`; `{13, 199, 859}` for `r = 61, f = 5`) — ZERO Pocklington certificates! -/
theorem odd_perfect_branch_H2b_eight_thirteenths_tight
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2)) :
    2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5 := by
  by_cases hp97 : P.p ≤ 97
  · exact (small_p_all_bounds_e13 hodd hperf P hp97).2 (n_ge_10_pow_17_e13 hodd hperf)
  push Not at hp97
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_e13 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_e13 hodd P hr_mem
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_e13 hodd hperf
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq3 : 3 < q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 :=
    euler_prime_le_3541_div_3481_mul_sq_of_gt_three P.hp_prime P.hp4 hq_p hq_odd hq3 hp_dvd_quad
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
  have hr_neq : r ≠ q := fun h ↦ by
    rw [h] at hq_dvd_σr
    exact (hq_p.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hq_p _)) hq_dvd_σr
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_e13 hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  by_cases hf_eq3 : f = 3
  · -- Subcase f = 3: Lemma A (r ∣ h => 20/33) vs (r ∤ h => 25/42)
    have h3r2 : 3 * r ^ 2 * radical n ≤ P.p * P.m :=
      (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hr_mem hf_eq3).2
    have hW2 : 9 * r ^ 4 * (radical n) ^ 2 ≤ P.p * n := by
      have hsq := Nat.pow_le_pow_left h3r2 2
      refine Nat.le_of_mul_le_mul_left ?_ P.hp_prime.pos
      calc P.p * (9 * r ^ 4 * (radical n) ^ 2) = P.p * (3 * r ^ 2 * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    by_cases hr_h : r ∣ P.s * P.v ^ 2
    · obtain ⟨k, hk⟩ := hp_dvd_quad
      have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
      obtain ⟨A, hA⟩ := hq_dvd_σr
      have hA_eq : σ 1 (r ^ (2 * 3)) = A * q := by
        rw [mul_comm A q, ← hA]; exact congrArg (fun x ↦ σ 1 (r ^ (2 * x))) hf_eq3.symm
      have hr_p1 : r ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2
      have hEr : 2 * P.p < 27 * r ^ 11 :=
        (modular_bridge_general hq_p hq_odd hr_p hr_odd (by decide : 1 ≤ 3) hk_eq hA_eq hr_p1).1
      -- Combine `(9*r^4*rad^2)^11 ≤ (p*n)^11` and `(2*p)^4 < (27*r^11)^4` => `22*rad < 7*p + 11*n` => `20/33`!
      have hW11 := Nat.pow_le_pow_left hW2 11
      have hE4 := Nat.pow_lt_pow_left hEr (by decide : 4 ≠ 0)
      have h22 : 9 ^ 11 * 2 ^ 4 * (radical n) ^ 22 < 27 ^ 4 * P.p ^ 7 * n ^ 11 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 4 * r ^ 44) ?_
        calc (P.p ^ 4 * r ^ 44) * (9 ^ 11 * 2 ^ 4 * (radical n) ^ 22)
            = (9 * r ^ 4 * (radical n) ^ 2) ^ 11 * (2 * P.p) ^ 4 := by ring
          _ ≤ (P.p * n) ^ 11 * (2 * P.p) ^ 4 := Nat.mul_le_mul_right _ hW11
          _ < (P.p * n) ^ 11 * (27 * r ^ 11) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left hE4 (by positivity)
          _ = (P.p ^ 4 * r ^ 44) * (27 ^ 4 * P.p ^ 7 * n ^ 11) := by ring
      have h66 : (9 ^ 11 * 2 ^ 4) ^ 3 * 1402843 ^ 7 * (radical n) ^ 66 <
          (27 ^ 4) ^ 3 * 7082 ^ 7 * n ^ 40 := by
        have h3 := Nat.pow_lt_pow_left h22 (by decide : 3 ≠ 0)
        have hAp7 := Nat.pow_lt_pow_left hAp (by decide : 7 ≠ 0)
        calc (9 ^ 11 * 2 ^ 4) ^ 3 * 1402843 ^ 7 * (radical n) ^ 66
            = 1402843 ^ 7 * (9 ^ 11 * 2 ^ 4 * (radical n) ^ 22) ^ 3 := by ring
          _ < 1402843 ^ 7 * (27 ^ 4 * P.p ^ 7 * n ^ 11) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (27 ^ 4) ^ 3 * (1402843 * P.p ^ 3) ^ 7 * n ^ 33 := by ring
          _ < (27 ^ 4) ^ 3 * (7082 * n) ^ 7 * n ^ 33 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp7 (by positivity)) (pow_pos hperf.2 33)
          _ = (27 ^ 4) ^ 3 * 7082 ^ 7 * n ^ 40 := by ring
      exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h66 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h66 (by positivity) (by decide) (by norm_num)⟩
    · -- `r ∤ h` => `p^2 * q^2 * r^6 < 2 * n` => `25/42`!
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
        have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
        calc P.p ^ 2 * q ^ 2 * r ^ 6 = (P.p * q ^ 2 * r ^ 6) * P.p := by ring
          _ < (P.p * q ^ 2 * r ^ 6) * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * q ^ 2 * r ^ 6 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * P.p * q ^ 2 * r ^ 6 * M_T ^ 2 := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (P.p * (q * r ^ 3 * M_T) ^ 2) := by ring
          _ = 2 * n := by rw [← hm_fac, ← hn1]
      have h2p : 2 * P.p < 3 * q ^ 2 := by
        have hp_le : P.p ≤ σ 1 (q ^ 2) := by
          rw [sigma_one_prime_sq_e13 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
      have h4q2 : 4 * q ^ 2 < 9 * r ^ 12 := by
        have h2q : 2 * q < 3 * r ^ 6 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) (by simpa only [hf_eq3] using hq_dvd_σr)))
            (two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd 6)
        calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
          _ < (3 * r ^ 6) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
          _ = 9 * r ^ 12 := by ring
      -- Dual: `21*W2 + 13*W3 + 9*W4 + 4*Hnr => 42*rad < 25*n`
      have hW21 := Nat.pow_le_pow_left hW2 21
      have h2p_13 := Nat.pow_lt_pow_left h2p (by decide : 13 ≠ 0)
      have h4q_9 := Nat.pow_lt_pow_left h4q2 (by decide : 9 ≠ 0)
      have hH4 := Nat.pow_lt_pow_left hHnr (by decide : 4 ≠ 0)
      have h42 : (9 ^ 21 * 2 ^ 13 * 4 ^ 9) * (radical n) ^ 42 < (2 ^ 4 * 3 ^ 13 * 9 ^ 9) * n ^ 25 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 21 * q ^ 26 * r ^ 108) ?_
        calc (P.p ^ 21 * q ^ 26 * r ^ 108) * ((9 ^ 21 * 2 ^ 13 * 4 ^ 9) * (radical n) ^ 42)
            = (9 * r ^ 4 * (radical n) ^ 2) ^ 21 * ((2 * P.p) ^ 13 * (4 * q ^ 2) ^ 9 * (P.p ^ 2 * q ^ 2 * r ^ 6) ^ 4) := by ring
          _ ≤ (P.p * n) ^ 21 * ((2 * P.p) ^ 13 * (4 * q ^ 2) ^ 9 * (P.p ^ 2 * q ^ 2 * r ^ 6) ^ 4) :=
              Nat.mul_le_mul_right _ hW21
          _ < (P.p * n) ^ 21 * ((3 * q ^ 2) ^ 13 * (9 * r ^ 12) ^ 9 * (2 * n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2p_13 h4q_9) hH4) (by positivity)
          _ = (P.p ^ 21 * q ^ 26 * r ^ 108) * ((2 ^ 4 * 3 ^ 13 * 9 ^ 9) * n ^ 25) := by ring
      exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h42 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h42 (by positivity) (by decide) (by norm_num)⟩
  · by_cases hf_eq4 : f = 4
    · -- Subcase f = 4: σ(r^8) = (r^2+r+1)(r^6+r^3+1) => 7/12
      have hT_eq : T = r ^ 3 := by dsimp only [T]; rw [hf_eq4]
      have hq_le : 2 * q < 3 * T ^ 2 := by
        have hσ8 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
          rw [hf_eq4]; exact sigma_one_prime_eight_fac_e13 hr_p
        rw [hσ8] at hq_dvd_σr
        have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
        rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
        · have hq1 := Nat.le_of_dvd (by positivity) h1
          have h27 : 27 ≤ r ^ 6 := le_trans (by decide : 27 ≤ 3 ^ 6) (Nat.pow_le_pow_left hr3 6)
          have hle2 : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_p.pos (by decide)
          have hle1 : r ≤ r ^ 6 := le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hr_p.pos (by decide : 1 ≤ 2)) hle2
          rw [hT_eq]
          calc 2 * q ≤ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left 2 hq1
            _ < 3 * r ^ 6 := by nlinarith
            _ = 3 * (r ^ 3) ^ 2 := by ring
        · have hq2 := Nat.le_of_dvd (by positivity) h2
          have hr3_ge : 27 ≤ r ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hr3 3)
          rw [hT_eq]
          calc 2 * q ≤ 2 * (r ^ 6 + r ^ 3 + 1) := Nat.mul_le_mul_left 2 hq2
            _ < 3 * r ^ 6 := by nlinarith
            _ = 3 * (r ^ 3) ^ 2 := by ring
      have hp_T4 : 4 * 3481 * P.p < 9 * 3541 * T ^ 4 := by
        have hsq : 4 * q ^ 2 < 9 * T ^ 4 := by
          calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
            _ < (3 * T ^ 2) ^ 2 := Nat.pow_lt_pow_left hq_le (by decide)
            _ = 9 * T ^ 4 := by ring
        calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
          _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 h3481
          _ = 3541 * (4 * q ^ 2) := by ring
          _ < 3541 * (9 * T ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 9 * 3541 * T ^ 4 := by ring
      have hrad4 : 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
        calc P.p * (4 * 3481 * (radical n) ^ 4) = (4 * 3481 * P.p) * (radical n) ^ 4 := by ring
          _ < (9 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right hp_T4 (pow_pos hrad_pos 4)
          _ = 9 * 3541 * (T * radical n) ^ 4 := by ring
          _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
          _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
      have h12 : (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (9 * 3541) ^ 3 * 7082 * n ^ 7 := by
        have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
        calc (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
          _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
          _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
          _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
      exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num)⟩
    · -- Subcase f ≥ 5
      have hf5 : 5 ≤ f := by omega
      have hq_mod3_ne0 : q % 3 ≠ 0 := fun h0 ↦
        hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
      rcases (show q % 3 = 2 ∨ q % 3 = 1 by omega) with hq2 | hq1
      · have h2p : 2 * P.p < 3 * q ^ 2 := by
          have hp_le : P.p ≤ σ 1 (q ^ 2) := by
            rw [sigma_one_prime_sq_e13 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
        have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
          have hle : 4 * f ≤ 5 * (f - 1) := by omega
          calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
            _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
        by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * f))
        · have h2q2 : 2 * q ^ 2 < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq2_r))
              (two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd (2 * f))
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
          exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h30 (by positivity) (by decide) (by norm_num),
            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h30 (by positivity) (by decide) (by norm_num)⟩
        · have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
            have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * f)) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              rw [sigma_m_prod_e13 P, ← Finset.mul_prod_erase _ _ hr_mem]
            rw [hsplit] at hq_sq_dvd
            rcases hq_dvd_σr with ⟨u, hu⟩
            have hq_nu : ¬ (q ∣ u) := fun h ↦ hq2_r (by rw [hu, sq]; exact mul_dvd_mul_left q h)
            rw [hu, sq, mul_assoc] at hq_sq_dvd
            exact (hq_p.coprime_iff_not_dvd.mpr hq_nu).dvd_of_dvd_mul_left
              ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
          obtain ⟨t, ht_er, hq_dvd_σt⟩ := prime_dvd_finset_prod_e13 _ _ hq_p hq_dvd_rest
          have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
          have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
          have ht_e_pos : 1 ≤ P.m.factorization t :=
            (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          have ht_e2 : 2 ≤ P.m.factorization t := by
            by_contra hlt
            have h1 : P.m.factorization t = 1 := by omega
            rw [h1, mul_one, sigma_one_prime_sq_e13 ht_p] at hq_dvd_σt
            exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p hq2 t hq_dvd_σt
          have h3T_rad : 3 * T * radical n ≤ P.p * P.m := by
            have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
            have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
              le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
            have hrt := mul_pow_pred_mul_radical_le_e13 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
            calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                  Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
          have h2q : 2 * q < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq_dvd_σr))
              (two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd (2 * f))
          have h8p : 8 * P.p < 27 * r ^ (4 * f) := by
            have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
              calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
            calc 8 * P.p = 4 * (2 * P.p) := by ring
              _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
              _ = 3 * (4 * q ^ 2) := by ring
              _ < 3 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 27 * r ^ (4 * f) := by ring
          have h64 : 64 * P.p ^ 2 < 729 * T ^ 10 := by
            calc 64 * P.p ^ 2 = (8 * P.p) ^ 2 := by ring
              _ < (27 * r ^ (4 * f)) ^ 2 := Nat.pow_lt_pow_left h8p (by decide)
              _ = 729 * (r ^ (4 * f)) ^ 2 := by ring
              _ ≤ 729 * (T ^ 5) ^ 2 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left hr_exp 2)
              _ = 729 * T ^ 10 := by ring
          have h5184 : 5184 * (radical n) ^ 10 < P.p ^ 3 * n ^ 5 := by
            refine Nat.lt_of_mul_lt_mul_left (a := 729 * P.p ^ 2) ?_
            calc 729 * P.p ^ 2 * (5184 * (radical n) ^ 10) = (64 * P.p ^ 2) * (3 ^ 10 * (radical n) ^ 10) := by ring
              _ < (729 * T ^ 10) * (3 ^ 10 * (radical n) ^ 10) :=
                  Nat.mul_lt_mul_of_pos_right h64 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
              _ = 729 * (3 * T * radical n) ^ 10 := by ring
              _ ≤ 729 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left h3T_rad 10)
              _ = 729 * P.p ^ 2 * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
              _ = 729 * P.p ^ 2 * (P.p ^ 3 * n ^ 5) := by rw [← hn1]
          have h10 : 5184 * 1402843 * (radical n) ^ 10 < 7082 * n ^ 6 := by
            calc 5184 * 1402843 * (radical n) ^ 10 = 1402843 * (5184 * (radical n) ^ 10) := by ring
              _ < 1402843 * (P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left h5184 (by positivity)
              _ = (1402843 * P.p ^ 3) * n ^ 5 := by ring
              _ < (7082 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 5)
              _ = 7082 * n ^ 6 := by ring
          exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num)⟩
      · -- q ≡ 1 (mod 3)
        have h49 : 49 * P.p ≤ 19 * q ^ 2 :=
          (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).1.2
        have h361 : 361 * P.p ≤ 127 * q ^ 2 := by
          rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | ⟨_, h⟩
          · exact absurd h13 hq_ne13
          · exact h
        have h2q : 2 * q < 3 * r ^ (2 * f) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq_dvd_σr))
            (two_mul_sigma_prime_pow_lt_three_mul_e13 hr_p hr_odd (2 * f))
        by_cases h3T : 3 * T * radical n ≤ P.p * P.m
        · have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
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
              _ ≤ 19 * (9 * T ^ 5) := Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 9 hr_exp)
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
          exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num)⟩
        · -- `¬(3 * T * rad ≤ p * m)` => `∀ t ≠ r, e_t = 1` and `r ∈ {3, 13, 61}`!
          have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
            intro t ht_mem ht_ne
            have ht_pos : 1 ≤ P.m.factorization t :=
              ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors ht_mem)
            by_contra hne1
            have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
            have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
            have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
            have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
              le_trans ht3 (by simpa only [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
            have hrt := mul_pow_pred_mul_radical_le_e13 hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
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
              hr_mem hp97 hnot.1 hnot.2.1 hnot.2.2)
          have h3_mem : 3 ∈ P.m.primeFactors := by
            have h3q := three_dvd_sigma_sq_of_mod_three_eq_one_e13 hq_p hq1
            have hσq : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
              rw [sigma_m_prod_e13 P]
              simpa only [he1, mul_one] using Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
            exact mem_m_primeFactors_of_dvd_sigma_e13 P hα1 Nat.prime_three (by omega) (dvd_trans h3q hσq)
          -- Uniform `r ≥ 13, f ≥ 6` shortcut: `13 * r^(4f) ≤ T^5` => `6/10` with `C_13 > 10^10` & `C_8 > 4e7`!
          have hdone_r13_f6 : 13 ≤ r → 6 ≤ f →
              2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5 := by
            intro hr13 hf6
            have h12q : 12 * q < 13 * r ^ (2 * f) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 hr_p) hq_dvd_σr))
                (linear_sigma_prime_pow_lt_e13 hr_p hr13 (by decide) (2 * f))
            have hr_exp : 13 * r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f + 1 ≤ 5 * (f - 1) := by omega
              calc 13 * r ^ (4 * f) ≤ r * r ^ (4 * f) := Nat.mul_le_mul_right _ hr13
                _ = r ^ (4 * f + 1) := by rw [pow_succ']
                _ ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have hp_T5 : 13 * 144 * 361 * P.p < 169 * 127 * T ^ 5 := by
              have hq2 : 144 * q ^ 2 < 169 * r ^ (4 * f) := by
                calc 144 * q ^ 2 = (12 * q) ^ 2 := by ring
                  _ < (13 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h12q (by decide)
                  _ = 169 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 13 * 144 * 361 * P.p = 13 * 144 * (361 * P.p) := by ring
                _ ≤ 13 * 144 * (127 * q ^ 2) := Nat.mul_le_mul_left _ h361
                _ = 13 * 127 * (144 * q ^ 2) := by ring
                _ < 13 * 127 * (169 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hq2 (by positivity)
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
            exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
              upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num)⟩
          rcases hr_in with rfl | rfl | rfl
          · -- r = 3
            by_cases hf5_eq : f = 5
            · exfalso
              have h3_10 : σ 1 (3 ^ (2 * f)) = 23 * 3851 := by
                rw [hf5_eq, show 2 * 5 = 10 by decide]
                have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three 10
                norm_num at h ⊢; omega
              rw [h3_10] at hq_dvd_σr
              rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
              · have : q = 23 := ((by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
              · have : q = 3851 := ((by norm_num : Nat.Prime 3851).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
            · have hf6 : 6 ≤ f := by omega
              have hn_big : 5 * 3 ^ 12 * 7 ^ 24 ≤ n :=
                r_eq_three_f_ge_six_n_lower_e13 hodd P hα1 hq_mem
                  (by simpa only [he1, mul_one] using hp_dvd_σq) hf6 hall1
              have hr_exp : 3 ^ (20 * f) ≤ T ^ 24 := by
                have hle : 20 * f ≤ 24 * (f - 1) := by omega
                calc 3 ^ (20 * f) ≤ 3 ^ (24 * (f - 1)) := Nat.pow_le_pow_right (by decide) hle
                  _ = T ^ 24 := by dsimp only [T]; rw [mul_comm 24 (f - 1), pow_mul]
              have hp5 : (4 * 49) ^ 5 * P.p ^ 5 < (9 * 19) ^ 5 * T ^ 24 := by
                have hq10 : 4 ^ 5 * q ^ 10 < 9 ^ 5 * 3 ^ (20 * f) := by
                  calc 4 ^ 5 * q ^ 10 = (2 * q) ^ 10 := by ring
                    _ < (3 * 3 ^ (2 * f)) ^ 10 := Nat.pow_lt_pow_left h2q (by decide)
                    _ = 9 ^ 5 * 3 ^ (20 * f) := by rw [mul_pow, ← pow_mul]; ring
                have h49_5 : 49 ^ 5 * P.p ^ 5 ≤ 19 ^ 5 * q ^ 10 := by
                  calc 49 ^ 5 * P.p ^ 5 = (49 * P.p) ^ 5 := by ring
                    _ ≤ (19 * q ^ 2) ^ 5 := Nat.pow_le_pow_left h49 5
                    _ = 19 ^ 5 * q ^ 10 := by ring
                calc (4 * 49) ^ 5 * P.p ^ 5 = 4 ^ 5 * (49 ^ 5 * P.p ^ 5) := by ring
                  _ ≤ 4 ^ 5 * (19 ^ 5 * q ^ 10) := Nat.mul_le_mul_left _ h49_5
                  _ = 19 ^ 5 * (4 ^ 5 * q ^ 10) := by ring
                  _ < 19 ^ 5 * (9 ^ 5 * 3 ^ (20 * f)) := Nat.mul_lt_mul_of_pos_left hq10 (by positivity)
                  _ ≤ 19 ^ 5 * (9 ^ 5 * T ^ 24) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp)
                  _ = (9 * 19) ^ 5 * T ^ 24 := by ring
              have hrad24 : (4 * 49) ^ 5 * (radical n) ^ 24 < (9 * 19) ^ 5 * P.p ^ 7 * n ^ 12 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 5) ?_
                calc P.p ^ 5 * ((4 * 49) ^ 5 * (radical n) ^ 24) = ((4 * 49) ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
                  _ < ((9 * 19) ^ 5 * T ^ 24) * (radical n) ^ 24 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hrad_pos 24)
                  _ = (9 * 19) ^ 5 * (T * radical n) ^ 24 := by ring
                  _ ≤ (9 * 19) ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
                  _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
                  _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
              have h72 : (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72 < (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by
                have h3 := Nat.pow_lt_pow_left hrad24 (by decide : 3 ≠ 0)
                have hAp7 := Nat.pow_lt_pow_left hAp (by decide : 7 ≠ 0)
                calc (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72
                    = 1402843 ^ 7 * ((4 * 49) ^ 5 * (radical n) ^ 24) ^ 3 := by ring
                  _ < 1402843 ^ 7 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                  _ = (9 * 19) ^ 15 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
                  _ < (9 * 19) ^ 15 * (7082 * n) ^ 7 * n ^ 36 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp7 (by positivity)) (pow_pos hperf.2 36)
                  _ = (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by ring
              exact ⟨upgrade_rad_pow_of_lower_e13 hn_big hperf.2 h72 (by positivity) (by decide) (by norm_num),
                upgrade_rad_pow_of_lower_e13 hn_big hperf.2 h72 (by positivity) (by decide) (by norm_num)⟩
          · -- r = 13: `f ≥ 6` closed by `hdone_r13_f6`; `f = 5` impossible via `{23, 7, 79}` (ZERO Pocklington!)
            by_cases hf5_eq : f = 5
            · exfalso
              have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hσ13_10 : σ 1 (13 ^ (2 * f)) = 149346699503 := by
                rw [hf5_eq, show 2 * 5 = 10 by decide]
                have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                norm_num at h ⊢; omega
              have h23p : Nat.Prime 23 := by norm_num
              have h7p : Nat.Prime 7 := by norm_num
              have h79p : Nat.Prime 79 := by norm_num
              have h23_r : 23 ∣ σ 1 (13 ^ (2 * f)) := by rw [hσ13_10]; exact ⟨6493334761, by norm_num⟩
              have h23_dvd : 23 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h23_r
                  (by rw [sigma_m_prod_e13 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h23_mem : 23 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h23p (by have := P.hp4; omega) h23_dvd
              have hv23 : P.m.factorization 23 = 1 := hall1 23 h23_mem (by decide)
              have hσ23 : σ 1 (23 ^ (2 * P.m.factorization 23)) = 7 * 79 := by
                rw [hv23, mul_one, sigma_one_prime_sq_e13 h23p]; norm_num
              have hσ23_dvd : 7 * 79 ∣ σ 1 (P.m ^ 2) := by
                rw [← hσ23, sigma_m_prod_e13 P]
                exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h23_mem
              have h7_mem : 7 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h7p (by have := P.hp4; omega) (dvd_trans (dvd_mul_right 7 79) hσ23_dvd)
              have h79_mem : 79 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h79p (by have := P.hp4; omega) (dvd_trans (dvd_mul_left 79 7) hσ23_dvd)
              have hv7 : P.m.factorization 7 = 1 := hall1 7 h7_mem (by decide)
              have hv79 : P.m.factorization 79 = 1 := hall1 79 h79_mem (by decide)
              have hq_ne7 : q ≠ 7 := by
                intro h7; subst h7; rw [hσ13_10] at hq_dvd_σr; rcases hq_dvd_σr with ⟨c, hc⟩; omega
              have hq_ne79 : q ≠ 79 := by
                intro h79; subst h79; rw [hσ13_10] at hq_dvd_σr; rcases hq_dvd_σr with ⟨c, hc⟩; omega
              exact contra_of_three_mod_three_eq_one_e13 P hα1 hv3 hq_mem h7_mem h79_mem
                hq_ne7 hq_ne79 (by decide) he1 hv7 hv79 hq1 (by decide) (by decide)
            · exact hdone_r13_f6 (by decide) (by omega)
          · -- r = 61: `f ≥ 6` closed by `hdone_r13_f6`; `f = 5` impossible via `{13, 199, 859}` (ZERO Pocklington!)
            by_cases hf5_eq : f = 5
            · exfalso
              have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hσ61_10 : σ 1 (61 ^ (2 * f)) = 725231960190597311 := by
                rw [hf5_eq, show 2 * 5 = 10 by decide]
                have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10
                norm_num at h ⊢; omega
              have h13p : Nat.Prime 13 := by norm_num
              have h199p : Nat.Prime 199 := by norm_num
              have h859p : Nat.Prime 859 := by norm_num
              have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
                rw [sigma_m_prod_e13 P]
                have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
                have heq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
                  rw [hv3, mul_one, sigma_one_prime_sq_e13 Nat.prime_three]; norm_num
                rwa [heq] at h
              have h13_mem : 13 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h13p (by omega) h13_dvd
              have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (by decide)
              have h199_r : 199 ∣ σ 1 (61 ^ (2 * f)) := by rw [hσ61_10]; exact ⟨3644381709500489, by norm_num⟩
              have h199_dvd : 199 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h199_r
                  (by rw [sigma_m_prod_e13 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h859_r : 859 ∣ σ 1 (61 ^ (2 * f)) := by rw [hσ61_10]; exact ⟨844274691723629, by norm_num⟩
              have h859_dvd : 859 ∣ σ 1 (P.m ^ 2) :=
                dvd_trans h859_r
                  (by rw [sigma_m_prod_e13 P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
              have h199_mem : 199 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h199p (by have := P.hp4; omega) h199_dvd
              have h859_mem : 859 ∈ P.m.primeFactors :=
                mem_m_primeFactors_of_dvd_sigma_e13 P hα1 h859p (by have := P.hp4; omega) h859_dvd
              have hv199 : P.m.factorization 199 = 1 := hall1 199 h199_mem (by decide)
              have hv859 : P.m.factorization 859 = 1 := hall1 859 h859_mem (by decide)
              exact contra_of_three_mod_three_eq_one_e13 P hα1 hv3 h13_mem h199_mem h859_mem
                (by decide) (by decide) (by decide) hv13 hv199 hv859 (by decide) (by decide) (by decide)
            · exact hdone_r13_f6 (by decide) (by omega)

/-! ### Block 3 — Complete Case `C1` (`q^2 ∣ r^2 + r + 1`, `e_r = 1`), ZERO `10^17` for `rad^13 < n^8` -/

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_e13 {r h A : ℕ} (hr : r.Prime)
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

private theorem prime_dvd_quad_pair_bounds_e13 {q r₁ r₂ : ℕ} (hq : q.Prime)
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

private theorem three_mul_sq_le_quad_of_sq_dvd_e13 {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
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

private theorem exists_prime_dvd_sigma_of_dvd_index_e13 {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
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
    rw [sigma_m_prod_e13 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    (coprime_prime_sigma_one_prime_pow hr_prime _).dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_e13 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

/-- Uniform higher-power `K`-bound (shared by C1 `e_t ≥ 2`, C2 `e_t ≥ 2`, and C2 `e_w ≥ 2`):
if `t ∈ m.primeFactors` has `2 ≤ e_t` and `r ∣ σ(t^(2*e_t))`, then `54 * r < (m / rad(m)) ^ 4`. -/
private theorem uniform_fiftyfour_lt_K_pow4_e13 {n r t : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ht_mem : t ∈ P.m.primeFactors) (het2 : 2 ≤ P.m.factorization t)
    (hr_dvd : r ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    54 * r < (P.m / radical P.m) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  have h2r : 2 * r < 3 * t ^ (2 * e) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_e13 ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_rad := brauer_three_mul_r_rad_le_e13 hodd hperf P ht_mem he2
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
            rw [hK_eq]; exact pow_pred_mul_radical_le_e13 hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

private theorem factorization_prod_prime_pow_e13 (A : Finset ℕ) (g : ℕ → ℕ)
    (hA : ∀ y ∈ A, y.Prime) (x : ℕ) :
    (∏ y ∈ A, y ^ g y).factorization x = if x ∈ A then g x else 0 := by
  classical
  have hne : ∀ y ∈ A, y ^ g y ≠ 0 := fun y hy ↦ pow_ne_zero _ (hA y hy).ne_zero
  rw [factorization_prod_apply_e13 A (fun y ↦ y ^ g y) x hne]
  have hsum : ∑ y ∈ A, (y ^ g y).factorization x = ∑ y ∈ A, if x = y then g y else 0 := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hA y hy).factorization, Finsupp.single_apply]
    split_ifs <;> ring
  rw [hsum]
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
    · intro y _ hyx; simp only [Ne.symm hyx, ↓reduceIte]
    · intro h; exact absurd hx h
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_eq_zero fun y hy ↦ by simp only [show x ≠ y from fun h ↦ hx (h ▸ hy), ↓reduceIte]

/-- **[Block 3a — Case `C1` with `r ∤ h`]**:
Decomposing `m = q * r * s₁ * v₁ * w₁ * m₂` gives `P_s1 * P_v1 ∣ r^2 * A`, splitting cleanly
into `r < 2 * s₁` (`p^2 * q^2 * r^3 < 4 * n`, `11/18`) and `r^2 ∤ P_s1 * P_v1`
(`p^3 * q^2 * r < 4 * n * K^4`, `11/18`), closing all three bounds! -/
private theorem c1_r_ndvd_h_eight_thirteenths
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_dvd_r : q ^ 2 ∣ r ^ 2 + r + 1)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h3q2 : 3 * q ^ 2 < 2 * r ^ 2)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr_nh : ¬ (r ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  classical
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_e13 hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have hK_pos : 0 < K := by omega
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have h4p_lt_r2 : 4 * P.p < r ^ 2 := by
    have h1 : 3 * 361 * P.p < 2 * 127 * r ^ 2 := by
      calc 3 * 361 * P.p = 3 * (361 * P.p) := by ring
        _ ≤ 3 * (127 * q ^ 2) := Nat.mul_le_mul_left 3 h361
        _ = 127 * (3 * q ^ 2) := by ring
        _ < 127 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2 (by decide)
        _ = 2 * 127 * r ^ 2 := by ring
    omega
  set h : ℕ := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hh_dvd_m2 : h ∣ P.m ^ 2 := ⟨P.index, hm2_eq⟩
  set S : Finset ℕ := (P.m.primeFactors.erase q).erase r
  set S_s1 : Finset ℕ := S.filter (fun x ↦ P.m.factorization x = 1 ∧ x ∣ h ∧ ¬ (x ^ 2 ∣ h))
  set S_v1 : Finset ℕ := S.filter (fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ h)
  set S_w1 : Finset ℕ := S.filter (fun x ↦ P.m.factorization x = 1 ∧ ¬ (x ∣ h))
  set S_ge2 : Finset ℕ := S.filter (fun x ↦ 2 ≤ P.m.factorization x)
  set s₁ : ℕ := ∏ x ∈ S_s1, x ^ 1
  set v₁ : ℕ := ∏ x ∈ S_v1, x ^ 1
  set w₁ : ℕ := ∏ x ∈ S_w1, x ^ 1
  set m₂ : ℕ := ∏ x ∈ S_ge2, x ^ P.m.factorization x
  have hS_p : ∀ x ∈ S, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have hs1_p : ∀ x ∈ S_s1, x.Prime := fun x hx ↦ hS_p x (Finset.mem_filter.mp hx).1
  have hv1_p : ∀ x ∈ S_v1, x.Prime := fun x hx ↦ hS_p x (Finset.mem_filter.mp hx).1
  have hw1_p : ∀ x ∈ S_w1, x.Prime := fun x hx ↦ hS_p x (Finset.mem_filter.mp hx).1
  have hm2_p : ∀ x ∈ S_ge2, x.Prime := fun x hx ↦ hS_p x (Finset.mem_filter.mp hx).1
  have hs1_pos : 0 < s₁ := Finset.prod_pos fun x hx ↦ pow_pos (hs1_p x hx).pos 1
  have hv1_pos : 0 < v₁ := Finset.prod_pos fun x hx ↦ pow_pos (hv1_p x hx).pos 1
  have hw1_pos : 0 < w₁ := Finset.prod_pos fun x hx ↦ pow_pos (hw1_p x hx).pos 1
  have hm2_pos : 0 < m₂ := Finset.prod_pos fun x hx ↦ pow_pos (hm2_p x hx).pos _
  -- Factorization formulas
  have hfs1 := factorization_prod_prime_pow_e13 S_s1 (fun _ ↦ 1) hs1_p
  have hfv1 := factorization_prod_prime_pow_e13 S_v1 (fun _ ↦ 1) hv1_p
  have hfw1 := factorization_prod_prime_pow_e13 S_w1 (fun _ ↦ 1) hw1_p
  have hfm2 := factorization_prod_prime_pow_e13 S_ge2 (fun x ↦ P.m.factorization x) hm2_p
  -- 1. `P.m = q * r * s₁ * v₁ * w₁ * m₂`
  have hm_decomp : P.m = q * r * s₁ * v₁ * w₁ * m₂ := by
    have hq_pos := hq_p.pos; have hr_pos := hr_p.pos
    refine Nat.eq_of_factorization_eq hm_pos.ne' (by positivity) fun x ↦ ?_
    rw [Nat.factorization_mul (by positivity) hm2_pos.ne',
      Nat.factorization_mul (by positivity) hw1_pos.ne',
      Nat.factorization_mul (by positivity) hv1_pos.ne',
      Nat.factorization_mul (by positivity) hs1_pos.ne',
      Nat.factorization_mul hq_p.ne_zero hr_p.ne_zero]
    simp only [FunLike.coe_add, Pi.add_apply, hq_p.factorization, hr_p.factorization,
      Finsupp.single_apply]
    dsimp only [s₁, v₁, w₁, m₂]
    rw [hfs1 x, hfv1 x, hfw1 x, hfm2 x]
    by_cases hxq : x = q
    · subst hxq
      have h1 : x ∉ S := by simp only [S, Finset.mem_erase]; tauto
      have h2 : x ∉ S_s1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
      have h3 : x ∉ S_v1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
      have h4 : x ∉ S_w1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
      have h5 : x ∉ S_ge2 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
      simp only [h2, h3, h4, h5, hr_neq.symm, ↓reduceIte, he1, add_zero]
    · by_cases hxr : x = r
      · subst hxr
        have h1 : x ∉ S := by simp only [S, Finset.mem_erase]; tauto
        have h2 : x ∉ S_s1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
        have h3 : x ∉ S_v1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
        have h4 : x ∉ S_w1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
        have h5 : x ∉ S_ge2 := fun hm ↦ h1 (Finset.mem_filter.mp hm).1
        simp only [h2, h3, h4, h5, hxq, ↓reduceIte, hf1, zero_add, add_zero]
      · simp only [hxq, hxr, ↓reduceIte, zero_add]
        by_cases hx_mem : x ∈ P.m.primeFactors
        · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxq, hx_mem⟩⟩
          have hx_ge1 : 1 ≤ P.m.factorization x :=
            ((Nat.prime_of_mem_primeFactors hx_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors hx_mem)
          simp only [S_s1, S_v1, S_w1, S_ge2, Finset.mem_filter, hxS, true_and]
          by_cases hx1 : P.m.factorization x = 1
          · by_cases hxh : x ∣ h
            · by_cases hx2h : x ^ 2 ∣ h
              · simp only [hx1, hxh, hx2h, not_true_eq_false, and_false, and_true,
                  Nat.not_ofNat_le_one, ↓reduceIte, zero_add, add_zero]
              · simp only [hx1, hxh, hx2h, not_false_eq_true, not_true_eq_false, and_self,
                  and_false, Nat.not_ofNat_le_one, ↓reduceIte, add_zero]
            · have hx2h : ¬ (x ^ 2 ∣ h) := fun h2 ↦ hxh (dvd_trans (dvd_pow_self x (by decide)) h2)
              simp only [hx1, hxh, hx2h, not_false_eq_true, and_false, and_true,
                Nat.not_ofNat_le_one, ↓reduceIte, zero_add, add_zero]
          · have hx2 : 2 ≤ P.m.factorization x := by omega
            simp only [hx1, hx2, false_and, ↓reduceIte, zero_add]
        · have hxS : x ∉ S := fun hm ↦ hx_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
          have hx0 : P.m.factorization x = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hx_mem
          have h2 : x ∉ S_s1 := fun hm ↦ hxS (Finset.mem_filter.mp hm).1
          have h3 : x ∉ S_v1 := fun hm ↦ hxS (Finset.mem_filter.mp hm).1
          have h4 : x ∉ S_w1 := fun hm ↦ hxS (Finset.mem_filter.mp hm).1
          have h5 : x ∉ S_ge2 := fun hm ↦ hxS (Finset.mem_filter.mp hm).1
          simp only [h2, h3, h4, h5, ↓reduceIte, hx0, add_zero]
  -- 2. `m₂ ∣ K ^ 2`, hence `m₂ ≤ K ^ 2`
  have hm2_le_K2 : m₂ ≤ K ^ 2 := by
    have hK_fact : ∀ x : ℕ, K.factorization x =
        if x ∈ P.m.primeFactors then P.m.factorization x - 1 else 0 := by
      intro x
      have hrad_fact : (radical P.m).factorization x = if x ∈ P.m.primeFactors then 1 else 0 := by
        unfold radical
        have h := factorization_prod_prime_pow_e13 P.m.primeFactors (fun _ ↦ 1)
          (fun y hy ↦ Nat.prime_of_mem_primeFactors hy) x
        simpa only [pow_one] using h
      have h1 : (K * radical P.m).factorization x = K.factorization x + (radical P.m).factorization x := by
        rw [Nat.factorization_mul hK_pos.ne' (radical_dvd_self hm_pos.ne').2.ne', FunLike.coe_add, Pi.add_apply]
      rw [hK_eq, hrad_fact] at h1
      by_cases hx : x ∈ P.m.primeFactors
      · simp only [hx, ↓reduceIte] at h1 ⊢; omega
      · have hx0 : P.m.factorization x = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hx
        simp only [hx, ↓reduceIte, hx0] at h1 ⊢; omega
    have hdvd : m₂ ∣ K ^ 2 := by
      rw [← Nat.factorization_le_iff_dvd hm2_pos.ne' (pow_ne_zero 2 hK_pos.ne')]
      intro x
      rw [hfm2 x, Nat.factorization_pow, smul_apply, smul_eq_mul, hK_fact x]
      split_ifs with h1 h2
      · have he2 : 2 ≤ P.m.factorization x := (Finset.mem_filter.mp h1).2
        omega
      · exact absurd (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)) h2
      · omega
      · omega
    exact Nat.le_of_dvd (pow_pos hK_pos 2) hdvd
  -- 3. `s₁ * v₁^2 ∣ h` and `h₂ := h / (s₁ * v₁^2)` divides `m₂^2`
  have hsv_dvd_h : s₁ * v₁ ^ 2 ∣ h := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) hh_pos.ne']
    intro x
    rw [Nat.factorization_mul hs1_pos.ne' (pow_ne_zero 2 hv1_pos.ne'), FunLike.coe_add, Pi.add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, hfs1 x, hfv1 x]
    by_cases hxs : x ∈ S_s1
    · have hxv : x ∉ S_v1 := fun hv ↦ (Finset.mem_filter.mp hxs).2.2.2 (Finset.mem_filter.mp hv).2.2
      simp only [hxs, hxv, ↓reduceIte, mul_zero, add_zero]
      exact ((hs1_p x hxs).dvd_iff_one_le_factorization hh_pos.ne').mp (Finset.mem_filter.mp hxs).2.2.1
    · by_cases hxv : x ∈ S_v1
      · simp only [hxs, hxv, ↓reduceIte, zero_add, mul_one]
        exact ((hv1_p x hxv).pow_dvd_iff_le_factorization hh_pos.ne').mp (Finset.mem_filter.mp hxv).2.2
      · simp only [hxs, hxv, ↓reduceIte, mul_zero, add_zero, Nat.zero_le]
  set h₂ : ℕ := h / (s₁ * v₁ ^ 2)
  have hh_fac : h = s₁ * v₁ ^ 2 * h₂ := (Nat.mul_div_cancel' hsv_dvd_h).symm
  have hh2_pos : 0 < h₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hh_fac; omega
  have hh2_dvd_m2sq : h₂ ∣ m₂ ^ 2 := by
    rw [← Nat.factorization_le_iff_dvd hh2_pos.ne' (pow_ne_zero 2 hm2_pos.ne')]
    intro x
    have hf_h : h.factorization x = (s₁ * v₁ ^ 2).factorization x + h₂.factorization x := by
      conv_lhs => rw [hh_fac]
      rw [Nat.factorization_mul (by positivity) hh2_pos.ne', FunLike.coe_add, Pi.add_apply]
    have hf_le_m2 : h.factorization x ≤ 2 * P.m.factorization x := by
      have h1 := (Nat.factorization_le_iff_dvd hh_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr hh_dvd_m2 x
      rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfm2 x]
    rw [Nat.factorization_mul hs1_pos.ne' (pow_ne_zero 2 hv1_pos.ne'), FunLike.coe_add, Pi.add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, hfs1 x, hfv1 x] at hf_h
    by_cases hxg : x ∈ S_ge2
    · simp only [hxg, ↓reduceIte]; omega
    · simp only [hxg, ↓reduceIte, mul_zero]
      by_cases hx_mem : x ∈ P.m.primeFactors
      · by_cases hxq : x = q
        · subst hxq
          have h0 : h.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hq_nh
          omega
        · by_cases hxr : x = r
          · subst hxr
            have h0 : h.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hr_nh
            omega
          · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxq, hx_mem⟩⟩
            have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
            have hx_ge1 : 1 ≤ P.m.factorization x :=
              (hx_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hx_mem)
            have hx1 : P.m.factorization x = 1 := by
              by_contra hne1; exact hxg (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
            by_cases hxh : x ∣ h
            · by_cases hx2h : x ^ 2 ∣ h
              · have hxv : x ∈ S_v1 := Finset.mem_filter.mpr ⟨hxS, hx1, hx2h⟩
                simp only [hxv, ↓reduceIte] at hf_h; omega
              · have hxs : x ∈ S_s1 := Finset.mem_filter.mpr ⟨hxS, hx1, hxh, hx2h⟩
                have hf_lt2 : h.factorization x < 2 := by
                  by_contra hge2; exact hx2h ((hx_p.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega))
                simp only [hxs, ↓reduceIte] at hf_h; omega
            · have h0 : h.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd hxh
              omega
      · have hx0 : P.m.factorization x = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hx_mem
        omega
  -- 4. `P.index = q^2 * r^2 * A` where `A = s₁ * w₁^2 * (m₂^2 / h₂)`
  set m2q : ℕ := m₂ ^ 2 / h₂
  have hm2sq_eq : h₂ * m2q = m₂ ^ 2 := Nat.mul_div_cancel' hh2_dvd_m2sq
  set A : ℕ := s₁ * w₁ ^ 2 * m2q
  have hidx_eq : P.index = q ^ 2 * r ^ 2 * A := by
    refine Nat.eq_of_mul_eq_mul_left hh_pos ?_
    calc h * P.index = P.m ^ 2 := hm2_eq.symm
      _ = (q * r * s₁ * v₁ * w₁ * m₂) ^ 2 := by rw [hm_decomp]
      _ = (s₁ * v₁ ^ 2) * (q ^ 2 * r ^ 2 * s₁ * w₁ ^ 2) * m₂ ^ 2 := by ring
      _ = (s₁ * v₁ ^ 2) * (q ^ 2 * r ^ 2 * s₁ * w₁ ^ 2) * (h₂ * m2q) := by rw [← hm2sq_eq]
      _ = h * (q ^ 2 * r ^ 2 * A) := by dsimp only [A]; rw [hh_fac]; ring
  -- 5. `P_s1 * P_v1 ∣ r^2 * A`
  set P_s1 : ℕ := ∏ x ∈ S_s1, σ 1 (x ^ 2)
  set P_v1 : ℕ := ∏ x ∈ S_v1, σ 1 (x ^ 2)
  have hdisj_sv : Disjoint S_s1 S_v1 := Finset.disjoint_left.mpr fun x hxs hxv ↦
    (Finset.mem_filter.mp hxs).2.2.2 (Finset.mem_filter.mp hxv).2.2
  have hq_nsv : q ∉ S_s1 ∪ S_v1 := by
    intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).2).1 rfl
  have hr_nsv : r ∉ S_s1 ∪ S_v1 := by
    intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).1 rfl
  have hsub_all : insert q (insert r (S_s1 ∪ S_v1)) ⊆ P.m.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hq_mem
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hr_mem
      · rcases Finset.mem_union.mp hx2 with h1 | h2
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1)
  have hPsv_dvd_r2A : P_s1 * P_v1 ∣ r ^ 2 * A := by
    have hprod_dvd : ∏ x ∈ insert q (insert r (S_s1 ∪ S_v1)), σ 1 (x ^ (2 * P.m.factorization x)) ∣
        σ 1 (P.m ^ 2) := by
      rw [sigma_m_prod_e13 P]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub_all
    have hq_ni : q ∉ insert r (S_s1 ∪ S_v1) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hr_neq.symm, hq_nsv⟩
    rw [Finset.prod_insert hq_ni, Finset.prod_insert hr_nsv, Finset.prod_union hdisj_sv,
      he1, hf1, mul_one] at hprod_dvd
    have hP1 : ∏ x ∈ S_s1, σ 1 (x ^ (2 * P.m.factorization x)) = P_s1 :=
      Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, mul_one]
    have hP2 : ∏ x ∈ S_v1, σ 1 (x ^ (2 * P.m.factorization x)) = P_v1 :=
      Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, mul_one]
    rw [hP1, hP2, hσm_eq, hidx_eq] at hprod_dvd
    have hp_dvd : P.p ∣ σ 1 (q ^ 2) := by simpa only [he1, mul_one] using hp_dvd_σq
    have hq2_dvd : q ^ 2 ∣ σ 1 (r ^ 2) := by rwa [sigma_one_prime_sq_e13 hr_p]
    have hmul_dvd : (P.p * q ^ 2) * (P_s1 * P_v1) ∣ (P.p * q ^ 2) * (r ^ 2 * A) := by
      have h1 : (P.p * q ^ 2) * (P_s1 * P_v1) ∣ (σ 1 (q ^ 2) * σ 1 (r ^ 2)) * (P_s1 * P_v1) :=
        mul_dvd_mul (mul_dvd_mul hp_dvd hq2_dvd) dvd_rfl
      rw [mul_assoc (σ 1 (q ^ 2))] at h1
      have hprod' : σ 1 (q ^ 2) * (σ 1 (r ^ 2) * (P_s1 * P_v1)) ∣ (P.p * q ^ 2) * (r ^ 2 * A) := by
        rwa [show P.p * (q ^ 2 * r ^ 2 * A) = (P.p * q ^ 2) * (r ^ 2 * A) by ring] at hprod_dvd
      exact dvd_trans h1 hprod'
    exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos P.hp_prime.pos (pow_pos hq_p.pos 2))).mp hmul_dvd
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
  by_cases hr2_Psv : r ^ 2 ∣ P_s1 * P_v1
  · -- Case 1: `r^2 ∣ P_s1 * P_v1` => `r < 2 * s₁` => `p^2 * q^2 * r^3 < 4 * n` => `11/18`!
    have hPsv_eq : P_s1 * P_v1 = ∏ x ∈ S_s1 ∪ S_v1, (x ^ 2 + x + 1) := by
      rw [Finset.prod_union hdisj_sv]
      congr 1
      · exact Finset.prod_congr rfl fun x hx ↦ sigma_one_prime_sq_e13 (hs1_p x hx)
      · exact Finset.prod_congr rfl fun x hx ↦ sigma_one_prime_sq_e13 (hv1_p x hx)
    rw [hPsv_eq] at hr2_Psv
    have hr_lt_2s1 : r < 2 * s₁ := by
      rcases prime_sq_dvd_finset_prod_e13 (S_s1 ∪ S_v1) (fun x ↦ x ^ 2 + x + 1) hr_p hr2_Psv with
        ⟨x, hx, hr2_x⟩ | ⟨x, hx, y, hy, hxy, hr_x, hr_y⟩
      · have hx_mem : x ∈ P.m.primeFactors := by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1)
        have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
        have hx_odd : Odd x := odd_of_mem_m_primeFactors_e13 hodd P hx_mem
        have hx3 : 3 ≤ x := by have := hx_p.two_le; have := Nat.odd_iff.mp hx_odd; omega
        have h3r2 : 3 * r ^ 2 < 2 * x ^ 2 := (three_mul_sq_le_quad_of_sq_dvd_e13 hx_odd hx3 hr2_x).2
        rcases Finset.mem_union.mp hx with hxs | hxv
        · have hx_le_s1 : x ≤ s₁ := by
            have hdvd : x ^ 1 ∣ s₁ := Finset.dvd_prod_of_mem (fun z ↦ z ^ 1) hxs
            rw [pow_one] at hdvd; exact Nat.le_of_dvd hs1_pos hdvd
          have hr_lt_x : r < x := by nlinarith
          omega
        · exfalso
          have hx2_le_h : x ^ 2 ≤ h := Nat.le_of_dvd hh_pos (Finset.mem_filter.mp hxv).2.2
          omega
      · have hpair : ∀ {a b : ℕ}, a ∈ S_s1 ∪ S_v1 → b ∈ S_s1 ∪ S_v1 → a < b →
            r ∣ a ^ 2 + a + 1 → r ∣ b ^ 2 + b + 1 → r < 2 * s₁ := by
          intro a b ha hb hlt hra hrb
          have ha_mem : a ∈ P.m.primeFactors := by
            rcases Finset.mem_union.mp ha with h1 | h2
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1)
          have hb_mem : b ∈ P.m.primeFactors := by
            rcases Finset.mem_union.mp hb with h1 | h2
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1)
          have hr_2b : r < 2 * b :=
            (prime_dvd_quad_pair_bounds_e13 hr_p (odd_of_mem_m_primeFactors_e13 hodd P ha_mem)
              (odd_of_mem_m_primeFactors_e13 hodd P hb_mem) hlt hra hrb).2
          rcases Finset.mem_union.mp hb with hbs | hbv
          · have hb_le_s1 : b ≤ s₁ := by
              have hdvd : b ^ 1 ∣ s₁ := Finset.dvd_prod_of_mem (fun z ↦ z ^ 1) hbs
              rw [pow_one] at hdvd; exact Nat.le_of_dvd hs1_pos hdvd
            omega
          · exfalso
            have hb2_le_h : b ^ 2 ≤ h := Nat.le_of_dvd hh_pos (Finset.mem_filter.mp hbv).2.2
            have hr2_lt : r ^ 2 < 4 * b ^ 2 := by
              calc r ^ 2 < (2 * b) ^ 2 := Nat.pow_lt_pow_left hr_2b (by decide)
                _ = 4 * b ^ 2 := by ring
            omega
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact hpair hx hy hlt hr_x hr_y
        · exact hpair hy hx hgt hr_y hr_x
    have hq2r2s1h : q ^ 2 * r ^ 2 * s₁ * h ≤ P.m ^ 2 := by
      have hh2_le : h₂ ≤ m₂ ^ 2 := Nat.le_of_dvd (pow_pos hm2_pos 2) hh2_dvd_m2sq
      calc q ^ 2 * r ^ 2 * s₁ * h = q ^ 2 * r ^ 2 * s₁ ^ 2 * v₁ ^ 2 * h₂ := by rw [hh_fac]; ring
        _ ≤ q ^ 2 * r ^ 2 * s₁ ^ 2 * v₁ ^ 2 * m₂ ^ 2 := Nat.mul_le_mul_left _ hh2_le
        _ ≤ q ^ 2 * r ^ 2 * s₁ ^ 2 * v₁ ^ 2 * m₂ ^ 2 * w₁ ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hw1_pos 2)
        _ = (q * r * s₁ * v₁ * w₁ * m₂) ^ 2 := by ring
        _ = P.m ^ 2 := by rw [← hm_decomp]
    have hmain : P.p ^ 2 * q ^ 2 * r ^ 3 < 4 * n := by
      have hlin : P.p ^ 2 * q ^ 2 * r ^ 2 * s₁ < 2 * n := by
        calc P.p ^ 2 * q ^ 2 * r ^ 2 * s₁ = (P.p * q ^ 2 * r ^ 2 * s₁) * P.p := by ring
          _ < (P.p * q ^ 2 * r ^ 2 * s₁) * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * (q ^ 2 * r ^ 2 * s₁ * h) := by rw [hp1]; ring
          _ ≤ 2 * P.p * P.m ^ 2 := Nat.mul_le_mul_left _ hq2r2s1h
          _ = 2 * (P.p * P.m ^ 2) := by ring
          _ = 2 * n := by rw [← hn1]
      calc P.p ^ 2 * q ^ 2 * r ^ 3 = (P.p ^ 2 * q ^ 2 * r ^ 2) * r := by ring
        _ < (P.p ^ 2 * q ^ 2 * r ^ 2) * (2 * s₁) := Nat.mul_lt_mul_of_pos_left hr_lt_2s1 (by positivity)
        _ = 2 * (P.p ^ 2 * q ^ 2 * r ^ 2 * s₁) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 4 * n := by ring
    have hp9 : 361 ^ 5 * 27 * P.p ^ 9 < 127 ^ 5 * 128 * n ^ 2 := by
      have h361_5 := Nat.pow_le_pow_left h361 5
      have h3q_3 := Nat.pow_lt_pow_left h3q2 (by decide : 3 ≠ 0)
      have hm_2 := Nat.pow_lt_pow_left hmain (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r ^ 6) ?_
      calc (q ^ 10 * r ^ 6) * (361 ^ 5 * 27 * P.p ^ 9)
          = (361 * P.p) ^ 5 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 3) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 5 * ((3 * q ^ 2) ^ 3 * (P.p ^ 2 * q ^ 2 * r ^ 3) ^ 2) :=
            Nat.mul_le_mul_right _ h361_5
        _ < (127 * q ^ 2) ^ 5 * ((2 * r ^ 2) ^ 3 * (4 * n) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h3q_3 hm_2) (by positivity)
        _ = (q ^ 10 * r ^ 6) * (127 ^ 5 * 128 * n ^ 2) := by ring
    have h18 : (225 ^ 9 * 361 ^ 5 * 27) * (radical n) ^ 18 < (127 ^ 5 * 128) * n ^ 11 := by
      have h9 := Nat.pow_le_pow_left h225 9
      calc (225 ^ 9 * 361 ^ 5 * 27) * (radical n) ^ 18 = (361 ^ 5 * 27) * (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (361 ^ 5 * 27) * (P.p * n) ^ 9 := Nat.mul_le_mul_left _ h9
        _ = (361 ^ 5 * 27 * P.p ^ 9) * n ^ 9 := by ring
        _ < (127 ^ 5 * 128 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = (127 ^ 5 * 128) * n ^ 11 := by ring
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
  · -- Case 2: `¬(r^2 ∣ P_s1 * P_v1)` => `P_s1 * P_v1 ∣ r * A` => `p^3 * q^2 * r < 4 * n * K^4` => `11/18`!
    have hPsv_dvd_rA : P_s1 * P_v1 ∣ r * A := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr_p hPsv_dvd_r2A hr2_Psv
    have hs1sq_le : s₁ ^ 2 ≤ P_s1 := by
      dsimp only [s₁, P_s1]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun x hx ↦ ?_
      rw [pow_one, sigma_one_prime_sq_e13 (hs1_p x hx)]; omega
    have hv1sq_le : v₁ ^ 2 ≤ P_v1 := by
      dsimp only [v₁, P_v1]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun x hx ↦ ?_
      rw [pow_one, sigma_one_prime_sq_e13 (hv1_p x hx)]; omega
    have hA_pos : 0 < A := by
      have hm2q_pos : 0 < m2q := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm2sq_eq; have := pow_pos hm2_pos 2; omega
      dsimp only [A]; positivity
    have hs1v1_le : s₁ ^ 2 * v₁ ^ 2 ≤ r * A :=
      le_trans (Nat.mul_le_mul hs1sq_le hv1sq_le) (Nat.le_of_dvd (Nat.mul_pos hr_p.pos hA_pos) hPsv_dvd_rA)
    have hh_le_rwm : h ≤ r * w₁ ^ 2 * m₂ ^ 2 := by
      have h1 : s₁ * (s₁ * v₁ ^ 2) ≤ s₁ * (r * w₁ ^ 2 * m2q) := by
        calc s₁ * (s₁ * v₁ ^ 2) = s₁ ^ 2 * v₁ ^ 2 := by ring
          _ ≤ r * A := hs1v1_le
          _ = s₁ * (r * w₁ ^ 2 * m2q) := by dsimp only [A]; ring
      have h2 : s₁ * v₁ ^ 2 ≤ r * w₁ ^ 2 * m2q := Nat.le_of_mul_le_mul_left h1 hs1_pos
      calc h = (s₁ * v₁ ^ 2) * h₂ := hh_fac
        _ ≤ (r * w₁ ^ 2 * m2q) * h₂ := Nat.mul_le_mul_right h₂ h2
        _ = r * w₁ ^ 2 * (h₂ * m2q) := by ring
        _ = r * w₁ ^ 2 * m₂ ^ 2 := by rw [hm2sq_eq]
    have hq2rh2 : q ^ 2 * r * h ^ 2 ≤ P.m ^ 2 * K ^ 4 := by
      have hh2_le_K4 : h₂ ≤ K ^ 4 :=
        le_trans (Nat.le_of_dvd (pow_pos hm2_pos 2) hh2_dvd_m2sq)
          (by calc m₂ ^ 2 ≤ (K ^ 2) ^ 2 := Nat.pow_le_pow_left hm2_le_K2 2
                _ = K ^ 4 := by ring)
      have hs1_le_sq : s₁ ≤ s₁ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left s₁ hs1_pos
      refine Nat.le_of_mul_le_mul_left (c := r) ?_ hr_p.pos
      calc r * (q ^ 2 * r * h ^ 2) = q ^ 2 * r ^ 2 * (s₁ * v₁ ^ 2 * h₂) * h := by rw [hh_fac]; ring
        _ ≤ q ^ 2 * r ^ 2 * (s₁ * v₁ ^ 2 * h₂) * (r * w₁ ^ 2 * m₂ ^ 2) := Nat.mul_le_mul_left _ hh_le_rwm
        _ = r * (q ^ 2 * r ^ 2 * s₁ * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2) * h₂ := by ring
        _ ≤ r * (q ^ 2 * r ^ 2 * s₁ ^ 2 * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2) * h₂ :=
            Nat.mul_le_mul_right h₂ (Nat.mul_le_mul_left r
              (by calc q ^ 2 * r ^ 2 * s₁ * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2
                    = (q ^ 2 * r ^ 2 * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2) * s₁ := by ring
                  _ ≤ (q ^ 2 * r ^ 2 * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2) * s₁ ^ 2 := Nat.mul_le_mul_left _ hs1_le_sq
                  _ = q ^ 2 * r ^ 2 * s₁ ^ 2 * v₁ ^ 2 * w₁ ^ 2 * m₂ ^ 2 := by ring))
        _ = r * (q * r * s₁ * v₁ * w₁ * m₂) ^ 2 * h₂ := by ring
        _ = r * P.m ^ 2 * h₂ := by rw [← hm_decomp]
        _ ≤ r * P.m ^ 2 * K ^ 4 := Nat.mul_le_mul_left _ hh2_le_K4
        _ = r * (P.m ^ 2 * K ^ 4) := by ring
    have hmain : P.p ^ 3 * q ^ 2 * r < 4 * n * K ^ 4 := by
      have hp2_4h2 : P.p ^ 2 < 4 * h ^ 2 := by
        have h1 : P.p < 2 * h := by omega
        calc P.p ^ 2 < (2 * h) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 4 * h ^ 2 := by ring
      calc P.p ^ 3 * q ^ 2 * r = (P.p * q ^ 2 * r) * P.p ^ 2 := by ring
        _ < (P.p * q ^ 2 * r) * (4 * h ^ 2) := Nat.mul_lt_mul_of_pos_left hp2_4h2 (by positivity)
        _ = 4 * P.p * (q ^ 2 * r * h ^ 2) := by ring
        _ ≤ 4 * P.p * (P.m ^ 2 * K ^ 4) := Nat.mul_le_mul_left _ hq2rh2
        _ = 4 * (P.p * P.m ^ 2) * K ^ 4 := by ring
        _ = 4 * n * K ^ 4 := by rw [← hn1]
    have hp9 : 3 * 361 ^ 3 * P.p ^ 9 < 32 * 127 ^ 3 * n ^ 2 * K ^ 8 := by
      have h361_3 := Nat.pow_le_pow_left h361 3
      have hm_2 := Nat.pow_lt_pow_left hmain (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 6 * r ^ 2) ?_
      calc (q ^ 6 * r ^ 2) * (3 * 361 ^ 3 * P.p ^ 9)
          = (361 * P.p) ^ 3 * ((3 * q ^ 2) * (P.p ^ 3 * q ^ 2 * r) ^ 2) := by ring
        _ ≤ (127 * q ^ 2) ^ 3 * ((3 * q ^ 2) * (P.p ^ 3 * q ^ 2 * r) ^ 2) := Nat.mul_le_mul_right _ h361_3
        _ < (127 * q ^ 2) ^ 3 * ((2 * r ^ 2) * (4 * n * K ^ 4) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h3q2 hm_2) (by positivity)
        _ = (q ^ 6 * r ^ 2) * (32 * 127 ^ 3 * n ^ 2 * K ^ 8) := by ring
    have h18_K : 3 * 361 ^ 3 * K ^ 10 * (radical n) ^ 18 < 32 * 127 ^ 3 * n ^ 11 := by
      refine Nat.lt_of_mul_lt_mul_left (a := K ^ 8) ?_
      calc K ^ 8 * (3 * 361 ^ 3 * K ^ 10 * (radical n) ^ 18)
          = (3 * 361 ^ 3) * (K ^ 2 * (radical n) ^ 2) ^ 9 := by ring
        _ = (3 * 361 ^ 3) * (P.p * n) ^ 9 := by rw [hK2_eq]
        _ = (3 * 361 ^ 3 * P.p ^ 9) * n ^ 9 := by ring
        _ < (32 * 127 ^ 3 * n ^ 2 * K ^ 8) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = K ^ 8 * (32 * 127 ^ 3 * n ^ 11) := by ring
    have h18 : (3 * 361 ^ 3 * 15 ^ 10) * (radical n) ^ 18 < (32 * 127 ^ 3) * n ^ 11 := by
      calc (3 * 361 ^ 3 * 15 ^ 10) * (radical n) ^ 18
          ≤ (3 * 361 ^ 3 * K ^ 10) * (radical n) ^ 18 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15_K 10))
        _ < (32 * 127 ^ 3) * n ^ 11 := h18_K
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩

/-- **[Block 3 — Complete Case `C1` (`q^2 ∣ r^2 + r + 1`, `e_r = 1`)]**:
Closes Case `C1` unconditionally for all three bounds (`rad^13 < n^8` ZERO `10^17`;
`2^21 * rad^13 < n^8` and `3000000 * rad^8 < n^5` with `10^17`), eliminating the entire
infinite chain descent via Lemma B (`p * q < 7 * r^2`)! -/
theorem odd_perfect_case_C1_eight_thirteenths
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_dvd_r : q ^ 2 ∣ r ^ 2 + r + 1) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  by_cases hp97 : P.p ≤ 97
  · exact small_p_all_bounds_e13 hodd hperf P hp97
  push Not at hp97
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_e13 P hα1
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_e13 hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_e13 hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq1 : q % 3 = 1 := by
    have hq_dvd_r : q ∣ r ^ 2 + r + 1 := dvd_trans (dvd_pow_self q (by decide)) hq2_dvd_r
    have hne0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 r hq_dvd_r
    omega
  obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
    rcases (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad).2 with ⟨h13, _⟩ | h
    · exact absurd h13 hq_ne13
    · exact h
  obtain ⟨h3q2_le, h3q2_lt⟩ := three_mul_sq_le_quad_of_sq_dvd_e13 hr_odd hr3 hq2_dvd_r
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
  by_cases hr_h : r ∣ P.s * P.v ^ 2
  · -- `r ∣ h`: first rule out `r^2 ∣ h`, then apply Lemma B (`p * q < 7 * r^2`)!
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
    obtain ⟨k, hk⟩ := hp_dvd_quad
    have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
    have hk3 : 3 ≤ k := by
      have h3p := (euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 ⟨k, hk⟩).1.1
      have : 3 * P.p ≤ k * P.p := by rw [← hk_eq]; exact h3p
      exact Nat.le_of_mul_le_mul_right this P.hp_prime.pos
    obtain ⟨j, hj⟩ := hq2_dvd_r
    have hj_eq : r ^ 2 + r + 1 = j * q ^ 2 := by rw [mul_comm]; exact hj
    have hj3 : 3 ≤ j := by
      have : 3 * q ^ 2 ≤ j * q ^ 2 := by rw [← hj_eq]; exact h3q2_le
      exact Nat.le_of_mul_le_mul_right this (pow_pos hq_p.pos 2)
    have hr_2h : 2 * r ∣ P.p + 1 := by rw [hp1]; exact mul_dvd_mul_left 2 hr_h
    have hpq_7r2 : P.p * q < 7 * r ^ 2 :=
      c1_square_preimage_pq_lt_seven_mul_sq hq19 hk3 hj3 hk_eq hj_eq hr_2h
    obtain ⟨t, ht_mem, ht_ner, hr_dvd_σt⟩ :=
      exists_prime_dvd_sigma_of_dvd_index_e13 P hα1 hr_mem hr_h hr2_nh
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
    have hr33 : 33 ≤ r := by
      have h1083 : 1083 ≤ r ^ 2 + r + 1 := by
        calc 1083 = 3 * 19 ^ 2 := by norm_num
          _ ≤ 3 * q ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq19 2)
          _ ≤ r ^ 2 + r + 1 := h3q2_le
      nlinarith
    have hq_lt_r : q < r := by nlinarith
    by_cases ht_eq_q : t = q
    · -- `t = q` impossible: `r * p ≤ q^2 + q + 1` vs `2*r ≤ p + 1` and `3*q^2 ≤ r^2 + r + 1`
      exfalso
      rw [ht_eq_q, he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hr_dvd_σt
      have hr_nep : r ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr_mem)
      have hpr_le : P.p * r ≤ q ^ 2 + q + 1 :=
        Nat.le_of_dvd (by omega)
          (((Nat.coprime_primes P.hp_prime hr_p).mpr hr_nep.symm).mul_dvd_of_dvd_of_dvd ⟨k, hk⟩ hr_dvd_σt)
      have h2r_le : 2 * r ≤ P.p + 1 := Nat.le_of_dvd (Nat.succ_pos P.p) hr_2h
      nlinarith
    · have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm
      have hqr_dvd : q * r ∣ P.m :=
        hcop_qr.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
      set c₀ : ℕ := P.m / (q * r)
      have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd).symm
      have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
      have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
      have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hRpos := hr_p.pos
      have het_pos : 1 ≤ P.m.factorization t :=
        (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
      by_cases het2 : 2 ≤ P.m.factorization t
      · -- `e_t ≥ 2`: `54 * r < K^4` + `p^2 * q^2 * r < 2 * n` => `8/13` with `K^50` left!
        have h54r : 54 * r < K ^ 4 := uniform_fiftyfour_lt_K_pow4_e13 hodd hperf P ht_mem het2 hr_dvd_σt
        have hh_dvd : P.s * P.v ^ 2 ∣ r * c₀ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
            have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
            rw [← this, hm2_eq]; exact dvd_mul_right _ _
          have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
          exact dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr_p h2 hr2_nh
        have hh_le : P.s * P.v ^ 2 ≤ r * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
        have hH : P.p ^ 2 * q ^ 2 * r < 2 * n := by
          calc P.p ^ 2 * q ^ 2 * r = (P.p * q ^ 2 * r) * P.p := by ring
            _ < (P.p * q ^ 2 * r) * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * P.p * q ^ 2 * r * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * P.p * q ^ 2 * r * (r * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (P.p * (q * r * c₀) ^ 2) := by ring
            _ = 2 * n := by rw [← hm_fac, ← hn1]
        have hp39 : (361 ^ 13 * 54 ^ 7) * P.p ^ 39 < (127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 9 * K ^ 28 := by
          have h361_13 := Nat.pow_le_pow_left h361 13
          have hpq_8 := Nat.pow_lt_pow_left hpq_7r2 (by decide : 8 ≠ 0)
          have h54_7 := Nat.pow_lt_pow_left h54r (by decide : 7 ≠ 0)
          have hH_9 := Nat.pow_lt_pow_left hH (by decide : 9 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 26 * r ^ 16) ?_
          calc (q ^ 26 * r ^ 16) * ((361 ^ 13 * 54 ^ 7) * P.p ^ 39)
              = (361 * P.p) ^ 13 * ((P.p * q) ^ 8 * (54 * r) ^ 7 * (P.p ^ 2 * q ^ 2 * r) ^ 9) := by ring
            _ ≤ (127 * q ^ 2) ^ 13 * ((P.p * q) ^ 8 * (54 * r) ^ 7 * (P.p ^ 2 * q ^ 2 * r) ^ 9) :=
                Nat.mul_le_mul_right _ h361_13
            _ < (127 * q ^ 2) ^ 13 * ((7 * r ^ 2) ^ 8 * (K ^ 4) ^ 7 * (2 * n) ^ 9) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hpq_8 h54_7) hH_9) (by positivity)
            _ = (q ^ 26 * r ^ 16) * ((127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 9 * K ^ 28) := by ring
        have h78_K : (361 ^ 13 * 54 ^ 7) * K ^ 50 * (radical n) ^ 78 < (127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 48 := by
          refine Nat.lt_of_mul_lt_mul_left (a := K ^ 28) ?_
          calc K ^ 28 * ((361 ^ 13 * 54 ^ 7) * K ^ 50 * (radical n) ^ 78)
              = (361 ^ 13 * 54 ^ 7) * (K ^ 2 * (radical n) ^ 2) ^ 39 := by ring
            _ = (361 ^ 13 * 54 ^ 7) * (P.p * n) ^ 39 := by rw [hK2_eq]
            _ = ((361 ^ 13 * 54 ^ 7) * P.p ^ 39) * n ^ 39 := by ring
            _ < ((127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 9 * K ^ 28) * n ^ 39 :=
                Nat.mul_lt_mul_of_pos_right hp39 (pow_pos hperf.2 39)
            _ = K ^ 28 * ((127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 48) := by ring
        have h78 : (15 ^ 50 * 361 ^ 13 * 54 ^ 7) * (radical n) ^ 78 < (127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 48 := by
          calc (15 ^ 50 * 361 ^ 13 * 54 ^ 7) * (radical n) ^ 78
              = (361 ^ 13 * 54 ^ 7) * 15 ^ 50 * (radical n) ^ 78 := by ring
            _ ≤ (361 ^ 13 * 54 ^ 7) * K ^ 50 * (radical n) ^ 78 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15_K 50))
            _ < (127 ^ 13 * 7 ^ 8 * 2 ^ 9) * n ^ 48 := h78_K
        exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h78 (by positivity) (by decide) (by norm_num),
          fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h78 (by positivity) (by decide) (by norm_num),
            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h78 (by positivity) (by decide) (by norm_num)⟩⟩
      · -- `e_t = 1`: `r ∣ t^2 + t + 1`, `7 ≤ t`, so `t ∣ h` contradicts `p > 97` and `t ∤ h` gives `11/18`!
        have het1 : P.m.factorization t = 1 := by omega
        have hr_dvd_t2 : r ∣ t ^ 2 + t + 1 := by
          rwa [het1, mul_one, sigma_one_prime_sq_e13 ht_p] at hr_dvd_σt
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
            have h1 := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
              (hcop_rt.mul_dvd_of_dvd_of_dvd hr_h ht_h)
            linarith
          have h49r : 49 * r ≤ 57 * t ^ 2 := by
            have hid : 49 * (t ^ 2 + t + 1) + (t - 7) * (8 * t + 7) = 57 * t ^ 2 := by zify [ht7]; ring
            omega
          have h196r3 : 196 * r ^ 3 ≤ 57 * (P.p + 1) ^ 2 := by
            calc 196 * r ^ 3 = (4 * r ^ 2) * (49 * r) := by ring
              _ ≤ (4 * r ^ 2) * (57 * t ^ 2) := Nat.mul_le_mul_left _ h49r
              _ = 57 * (2 * r * t) ^ 2 := by ring
              _ ≤ 57 * (P.p + 1) ^ 2 := Nat.mul_le_mul_left 57 (Nat.pow_le_pow_left h2rt 2)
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
          have hp9_lt : 196 ^ 4 * 361 ^ 3 * P.p ^ 9 < 57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8 := by
            have h3 := Nat.pow_lt_pow_left h361p3 (by decide : 3 ≠ 0)
            have h4 := Nat.pow_le_pow_left h196r3 4
            refine Nat.lt_of_mul_lt_mul_left (a := r ^ 12) ?_
            calc r ^ 12 * (196 ^ 4 * 361 ^ 3 * P.p ^ 9) = (196 * r ^ 3) ^ 4 * (361 * P.p ^ 3) ^ 3 := by ring
              _ ≤ (57 * (P.p + 1) ^ 2) ^ 4 * (361 * P.p ^ 3) ^ 3 := Nat.mul_le_mul_right _ h4
              _ < (57 * (P.p + 1) ^ 2) ^ 4 * (6223 * r ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = r ^ 12 * (57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8) := by ring
          have hp101 : 101 ≤ P.p := by have := P.hp4; omega
          have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
          have h8 : 101 ^ 8 * (P.p + 1) ^ 8 ≤ 102 ^ 8 * P.p ^ 8 := by
            calc 101 ^ 8 * (P.p + 1) ^ 8 = (101 * (P.p + 1)) ^ 8 := by ring
              _ ≤ (102 * P.p) ^ 8 := Nat.pow_le_pow_left hp1_le 8
              _ = 102 ^ 8 * P.p ^ 8 := by ring
          have hcontra : 196 ^ 4 * 361 ^ 3 * 101 ^ 8 * P.p < 57 ^ 4 * 6223 ^ 3 * 102 ^ 8 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 8) ?_
            calc P.p ^ 8 * (196 ^ 4 * 361 ^ 3 * 101 ^ 8 * P.p)
                = 101 ^ 8 * (196 ^ 4 * 361 ^ 3 * P.p ^ 9) := by ring
              _ < 101 ^ 8 * (57 ^ 4 * 6223 ^ 3 * (P.p + 1) ^ 8) := Nat.mul_lt_mul_of_pos_left hp9_lt (by positivity)
              _ = 57 ^ 4 * 6223 ^ 3 * (101 ^ 8 * (P.p + 1) ^ 8) := by ring
              _ ≤ 57 ^ 4 * 6223 ^ 3 * (102 ^ 8 * P.p ^ 8) := Nat.mul_le_mul_left _ h8
              _ = P.p ^ 8 * (57 ^ 4 * 6223 ^ 3 * 102 ^ 8) := by ring
          have hc : 57 ^ 4 * 6223 ^ 3 * 102 ^ 8 ≤ 196 ^ 4 * 361 ^ 3 * 101 ^ 8 * 101 := by norm_num
          have hle : 196 ^ 4 * 361 ^ 3 * 101 ^ 8 * 101 ≤ 196 ^ 4 * 361 ^ 3 * 101 ^ 8 * P.p :=
            Nat.mul_le_mul_left _ hp101
          omega
        · -- `t ∤ h`: `p^2 * q^2 * r * t^2 < 2 * n` => `11/18`!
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
            exact dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr_p h3 hr2_nh
          have hh_le : P.s * P.v ^ 2 ≤ r * c₁ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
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
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 ht_p]; exact hr_le_t2))
              (two_mul_sigma_prime_pow_lt_three_mul_e13 ht_p ht_odd 2)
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
          exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
            fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
              upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
  · exact c1_r_ndvd_h_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq hr_mem hr_neq hf1
      hq2_dvd_r h361 h3q2_lt hq_nh hr_h

/-! ### Block 4 — Complete Case `C2` (`q ∣ r₁^2+r₁+1, r₂^2+r₂+1`, `r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`) -/

private theorem sigma_coprime_dvd_m_sq_lt_two_mul_e13 {n M : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hM_dvd : M ∣ P.m) (hcop : Nat.Coprime M (P.m / M)) :
    σ 1 (M ^ 2) < 2 * M ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨_, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
  set C : ℕ := P.m / M
  have hm_eq : M * C = P.m := Nat.mul_div_cancel' hM_dvd
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_eq; omega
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

private theorem c2_r2_sq_dvd_h_e13
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq19 : 19 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hq_lt_2r₂ : q < 2 * r₂) (hq_lt_6r₁ : q < 6 * r₁) (h4r₂_lt : 4 * r₂ < 3 * q)
    (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2)) (hq4p_72 : q ^ 4 * P.p < 72 * P.m ^ 2) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_e13 hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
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
    exact sigma_coprime_dvd_m_sq_lt_two_mul_e13 P hα1 hc0_dvd (by rw [hdiv]; exact hcop_c0.symm)
  have hp_dvd_quad_save : P.p ∣ q ^ 2 + q + 1 := hp_dvd_quad
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_c0.pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₂.mul_left hcop_r₁r₂).pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_qr₁.pow 2 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_e13 hq_p, hk]; ring
  have hr1sq_dvd : r₁ ^ 2 ∣ k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hr1sq_idx : r₁ ^ 2 ∣ P.index :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).pow_left 2).dvd_of_dvd_mul_left
        (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₁_mem) 2)
    have h1 : r₁ ^ 2 ∣ σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr1sq_idx
    exact ((coprime_prime_sigma_one_prime_pow hr₁_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  by_cases hr1_k : r₁ ∣ k
  · have hr1_le_k : r₁ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr1_k
    have hp_9q : P.p < 9 * q := by
      have h2pr1 : 2 * (P.p * r₁) < 3 * q ^ 2 := by
        have h1 : P.p * r₁ ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_e13 hq_p, hk]; exact Nat.mul_le_mul_left P.p hr1_le_k
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
      refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
      calc q * P.p = P.p * q := by ring
        _ < P.p * (6 * r₁) := Nat.mul_lt_mul_of_pos_left hq_lt_6r₁ P.hp_prime.pos
        _ = 3 * (2 * (P.p * r₁)) := by ring
        _ < 3 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2pr1 (by decide)
        _ = q * (9 * q) := by ring
    have hp6 : P.p ^ 6 < 472392 * n := by
      have h4 := Nat.pow_lt_pow_left hp_9q (by decide : 4 ≠ 0)
      calc P.p ^ 6 = P.p ^ 4 * P.p ^ 2 := by ring
        _ < (9 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
        _ = 6561 * (q ^ 4 * P.p) * P.p := by ring
        _ < 6561 * (72 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p_72 (by norm_num)) P.hp_prime.pos
        _ = 472392 * (P.p * P.m ^ 2) := by ring
        _ = 472392 * n := by rw [← hn1]
    have h12 : 225 ^ 6 * (radical n) ^ 12 < 472392 * n ^ 7 := by
      calc 225 ^ 6 * (radical n) ^ 12 = (225 * (radical n) ^ 2) ^ 6 := by ring
        _ ≤ (P.p * n) ^ 6 := Nat.pow_le_pow_left h225 6
        _ = P.p ^ 6 * n ^ 6 := by ring
        _ < (472392 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 6)
        _ = 472392 * n ^ 7 := by ring
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num)⟩⟩
  · have hr1sq_sc : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr1_k).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr1sq_dvd)
    have hr1sq_nr2 : ¬ (r₁ ^ 2 ∣ σ 1 (r₂ ^ 2)) := by
      intro hsq
      have hle := Nat.le_of_dvd (by omega) ((hcop_qr₁.pow_right 2).mul_dvd_of_dvd_of_dvd hd2 (sigma_one_prime_sq_e13 hr₂_p ▸ hsq))
      have hr2_gt : r₂ ^ 2 + r₂ + 1 < 2 * r₂ ^ 2 := by
        have hr2_3 : 3 ≤ r₂ := by have := hr₁_p.two_le; omega
        have : 3 * r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₂ hr2_3
        omega
      have h16r2 : 16 * r₂ ^ 2 < 9 * q ^ 2 := by
        calc 16 * r₂ ^ 2 = (4 * r₂) ^ 2 := by ring
          _ < (3 * q) ^ 2 := Nat.pow_lt_pow_left h4r₂_lt (by decide)
          _ = 9 * q ^ 2 := by ring
      have h8r12 : 8 * r₁ ^ 2 < 9 * q := by
        refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
        calc q * (8 * r₁ ^ 2) = 8 * (q * r₁ ^ 2) := by ring
          _ ≤ 8 * (r₂ ^ 2 + r₂ + 1) := Nat.mul_le_mul_left 8 hle
          _ < 8 * (2 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_gt (by decide)
          _ = 16 * r₂ ^ 2 := by ring
          _ < 9 * q ^ 2 := h16r2
          _ = q * (9 * q) := by ring
      have hr1_le6 : r₁ ≤ 6 := by
        have : 8 * r₁ ^ 2 < 54 * r₁ := by omega
        by_contra hgt; push Not at hgt
        have : 7 * r₁ ≤ r₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₁ (by omega)
        omega
      have hr1_cases : r₁ = 3 ∨ r₁ = 5 := by have := hr₁_p.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
      rcases hr1_cases with rfl | rfl
      · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hd1; omega
      · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hd1
        rw [hq31] at hp_dvd_quad_save
        rcases P.hp_prime.dvd_mul.mp (by simpa only [show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] using hp_dvd_quad_save) with h3 | h331
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h331; have := P.hp4; omega
    have hr1_c0 : r₁ ∣ σ 1 (c₀ ^ 2) := by
      by_cases hr1_r2 : r₁ ∣ σ 1 (r₂ ^ 2)
      · obtain ⟨w, hw⟩ := hr1_r2
        have hnw : ¬ (r₁ ∣ w) := fun h ↦ hr1sq_nr2 (by rw [sq, hw]; exact mul_dvd_mul_left r₁ h)
        have h1 : r₁ * r₁ ∣ r₁ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr1sq_sc
        exact (hr₁_p.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₁_p.pos).mp h1)
      · exact dvd_trans (dvd_pow_self r₁ (by decide))
          (((hr₁_p.coprime_iff_not_dvd.mpr hr1_r2).pow_left 2).dvd_of_dvd_mul_left hr1sq_sc)
    have hr1_lt_2c0 : r₁ < 2 * c₀ ^ 2 := by
      have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr1_c0) hσc0_lt
    have hq7 : q ^ 7 < 1728 * P.m ^ 2 := by
      have hq_pos := hq_p.pos; have hr1_pos := hr₁_p.pos; have hr2_pos := hr₂_p.pos
      have h1 : q ^ 3 < 216 * r₁ ^ 3 := by
        calc q ^ 3 < (6 * r₁) ^ 3 := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide)
          _ = 216 * r₁ ^ 3 := by ring
      have h2 : q ^ 2 < 4 * r₂ ^ 2 := by
        calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
          _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 7 = q ^ 2 * q ^ 3 * q ^ 2 := by ring
        _ < q ^ 2 * (216 * r₁ ^ 3) * (4 * r₂ ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq_p.pos 2)) h2
        _ = 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₁ := by ring
        _ < 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr1_lt_2c0 (by positivity)
        _ = 1728 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 1728 * P.m ^ 2 := by rw [← hm_fac]
    have hp9 : P.p ^ 9 < 51018336 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7 (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := 128) ?_
      calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
        _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
        _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
        _ < 2187 * (1728 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
        _ = 128 * (51018336 * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = 128 * (51018336 * n ^ 2) := by rw [← hn1]
    have h18 : 225 ^ 9 * (radical n) ^ 18 < 51018336 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := Nat.pow_le_pow_left h225 9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (51018336 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 51018336 * n ^ 11 := by ring
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩

private theorem c2_r2_ndvd_h_e13
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq19 : 19 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_e13 hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos; have hR2pos := hr₂_p.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hq_p]; exact Nat.le_of_dvd (by omega) hp_dvd_quad))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hr₁_p]; exact Nat.le_of_dvd (by omega) hd1))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 hr₁_p hr₁_odd 2)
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
    exact sigma_coprime_dvd_m_sq_lt_two_mul_e13 P hα1 hc0_dvd (by rw [hdiv]; exact hcop_c0.symm)
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_c0.pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₂.mul_left hcop_r₁r₂).pow 2 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_qr₁.pow 2 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_e13 hq_p, hk]; ring
  have hr2sq_dvd : r₂ ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hr2sq_idx : r₂ ^ 2 ∣ P.index :=
      ((hr₂_p.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left
        (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2)
    have h1 : r₂ ^ 2 ∣ σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr2sq_idx
    exact ((coprime_prime_sigma_one_prime_pow hr₂_p 2).pow_left 2).dvd_of_dvd_mul_left h1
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
    have h12 : (2 * 225 ^ 6) * (radical n) ^ 12 < 625 * n ^ 7 := by
      calc (2 * 225 ^ 6) * (radical n) ^ 12 = 2 * (225 * (radical n) ^ 2) ^ 6 := by ring
        _ ≤ 2 * (P.p * n) ^ 6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h225 6)
        _ = (2 * P.p ^ 6) * n ^ 6 := by ring
        _ < (625 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right h2p6 (pow_pos hperf.2 6)
        _ = 625 * n ^ 7 := by ring
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12 (by positivity) (by decide) (by norm_num)⟩⟩
  · have hr2sq_sc : r₂ ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) :=
      ((hr₂_p.coprime_iff_not_dvd.mpr hr2_k).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr2sq_dvd)
    have hq7_lt : q ^ 7 < 48 * P.m ^ 2 := by
      by_cases hr2_r1 : r₂ ∣ σ 1 (r₁ ^ 2)
      · have hqr2_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
          Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_e13 hr₁_p ▸ hr2_r1))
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
          have hle := Nat.le_of_dvd (by omega) ((hcop_qr₂.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_e13 hr₁_p ▸ hsq))
          have : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          have : r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left r₂ hr₂_p.pos
          have : 2 * r₂ ^ 2 ≤ q * r₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hr2_c0 : r₂ ∣ σ 1 (c₀ ^ 2) := by
          obtain ⟨w, hw⟩ := hr2_r1
          have hnw : ¬ (r₂ ∣ w) := fun h ↦ hr2_sq_ndvd (by rw [sq, hw]; exact mul_dvd_mul_left r₂ h)
          have h1 : r₂ * r₂ ∣ r₂ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr2sq_sc
          exact (hr₂_p.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₂_p.pos).mp h1)
        have hr2_lt_2c0 : r₂ < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2_c0) hσc0_lt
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
        have hr2sq_lt : r₂ ^ 2 < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2sq_c0) hσc0_lt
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
    have hp9 : P.p ^ 9 < 39366 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7_lt (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := 128) ?_
      calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
        _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
        _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
        _ < 2187 * (48 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
        _ = 128 * (39366 * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = 128 * (39366 * n ^ 2) := by rw [← hn1]
    have h18 : 225 ^ 9 * (radical n) ^ 18 < 39366 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := Nat.pow_le_pow_left h225 9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (39366 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 39366 * n ^ 11 := by ring
    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩

/-- **[Block 4 — Complete Case `C2` (`q ∣ r₁^2+r₁+1, r₂^2+r₂+1`, `r₁ < r₂`, `e_{r₁} = e_{r₂} = 1`)]**:
Closes Case `C2` unconditionally for all three bounds (`rad^13 < n^8` ZERO `10^17`;
`2^21 * rad^13 < n^8` and `3000000 * rad^8 < n^5` with `10^17`), combining Lemma A (`r₁ ∣ h`),
Lemma C (`w = r₂` reciprocity), the `t ≡ 1 [3]` contradiction for `w^2 ∣ h`, and the uniform
`43/70` bound on fresh `w`! -/
theorem odd_perfect_case_C2_eight_thirteenths
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    (radical n) ^ 13 < n ^ 8 ∧
    (10 ^ 17 ≤ n → 2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5) := by
  by_cases hp97 : P.p ≤ 97
  · exact small_p_all_bounds_e13 hodd hperf P hp97
  push Not at hp97
  have hm_pos : 0 < P.m := m_pos_e13 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_e13 P hα1
  obtain ⟨h15_K, hK2_eq⟩ := K_sq_mul_rad_sq_eq_e13 hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have h225 := radical_sq_le_225_e13 hodd hperf P
  have hn_no17 := n_ge_five_mul_6435_sq_e13 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_e13 hodd P hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_e13 hodd P hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_e13 hodd P hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_p.pos; have hR1pos := hr₁_p.pos; have hR2pos := hr₂_p.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by rwa [he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  have hq_ne3 : q ≠ 3 := fun h3 ↦ by subst h3; have := Nat.le_of_dvd (by decide) hp_dvd_quad; omega
  have hq_ne13 : q ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hp_dvd_quad
    rcases P.hp_prime.dvd_mul.mp hp_dvd_quad with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
  have hq1 : q % 3 = 1 := by
    have hne0 : q % 3 ≠ 0 := fun h0 ↦
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : q % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 hq_p h2 r₁ hd1
    omega
  obtain ⟨⟨h3p_q, h49⟩, hq_disj⟩ := euler_prime_mod_three_eq_one_bounds P.hp_prime P.hp4 hq_p hq1 hp_dvd_quad
  obtain ⟨hq19, h361⟩ : 19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2 := by
    rcases hq_disj with ⟨h13, _⟩ | h
    · exact absurd h13 hq_ne13
    · exact h
  obtain ⟨hq_le_sum, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds_e13 hq_p hr₁_odd hr₂_odd hlt hd1 hd2
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hq_p]; exact hp_le_quad))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hr₁_p]; exact Nat.le_of_dvd (by omega) hd1))
      (two_mul_sigma_prime_pow_lt_three_mul_e13 hr₁_p hr₁_odd 2)
  have h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2 := by
    have hq2 : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    calc 361 * P.p ≤ 127 * q ^ 2 := h361
      _ < 127 * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
      _ = 508 * r₂ ^ 2 := by ring
  have hr₁5 : 5 ≤ r₁ := by
    have h3 : 3 ≤ r₁ := by have := hr₁_p.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
    by_contra hlt5; have : r₁ = 3 := by have := Nat.odd_iff.mp hr₁_odd; omega
    rw [this] at hd1; exact hq_ne13 ((Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp hd1)
  have hr₂11 : 11 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
  have hr₂_ne13 : r₂ ≠ 13 := by
    intro h13; subst h13
    rw [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] at hd2
    rcases hq_p.dvd_mul.mp hd2 with h3 | h61
    · have := Nat.le_of_dvd (by decide) h3; omega
    · have : q = 61 := (Nat.prime_dvd_prime_iff_eq hq_p (by norm_num)).mp h61; omega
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
  have hh_dvd_r12c : P.s * P.v ^ 2 ∣ r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 := by
    have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    exact ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
  by_cases hr₂_sq_h : r₂ ^ 2 ∣ P.s * P.v ^ 2
  · -- Subcase 1: `r₂^2 ∣ h`
    have hr₂_le_h : r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr₂_sq_h
    have h4r₂_lt : 4 * r₂ < 3 * q := by
      have h16 : (4 * r₂) ^ 2 < (3 * q) ^ 2 := by
        have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
        have h2r2 : 2 * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by omega
        calc (4 * r₂) ^ 2 = 8 * (2 * r₂ ^ 2) := by ring
          _ ≤ 8 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 8 h2r2
          _ < 9 * q ^ 2 := by omega
          _ = (3 * q) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h16
    have hq_lt_6r₁ : q < 6 * r₁ := by omega
    have hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2) := by
      intro hr₁_h
      have hle : 2 * r₁ * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by
        have := Nat.le_of_dvd hh_pos ((hcop_r₁r₂.pow_right 2).mul_dvd_of_dvd_of_dvd hr₁_h hr₂_sq_h); linarith
      have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
        calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide)
          _ = 4 * r₂ ^ 2 := by ring
      have hq3_lt : q ^ 3 < 12 * (q ^ 2 + q + 2) := by
        calc q ^ 3 = q * q ^ 2 := by ring
          _ < (6 * r₁) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq_lt_6r₁ hq2_4r2
          _ = 12 * (2 * r₁ * r₂ ^ 2) := by ring
          _ ≤ 12 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 12 hle
      have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
      have hq3_ge : 19 * q ^ 2 ≤ q ^ 3 := by
        calc 19 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq19
          _ = q ^ 3 := by ring
      omega
    have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * c₀ ^ 2 :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm.pow_right 2).dvd_of_dvd_mul_left
        (by simpa only [mul_assoc] using hh_dvd_r12c)
    have hh_le : P.s * P.v ^ 2 ≤ r₂ ^ 2 * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_nor1
    have hq4p : q ^ 4 * P.p < 72 * P.m ^ 2 := by
      have hlin : q ^ 2 * r₁ ^ 2 * P.p < 2 * P.m ^ 2 := by
        calc q ^ 2 * r₁ ^ 2 * P.p < q ^ 2 * r₁ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * q ^ 2 * r₁ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
      have hq2_36 : q ^ 2 < 36 * r₁ ^ 2 := by
        calc q ^ 2 < (6 * r₁) ^ 2 := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide)
          _ = 36 * r₁ ^ 2 := by ring
      calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
        _ < (q ^ 2 * P.p) * (36 * r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_36 (by positivity)
        _ = 36 * (q ^ 2 * r₁ ^ 2 * P.p) := by ring
        _ < 36 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 72 * P.m ^ 2 := by ring
    exact c2_r2_sq_dvd_h_e13 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
      hr₁_neq hr₂_neq hlt hq19 hp_dvd_σq hd1 hd2 hq_lt_2r₂ hq_lt_6r₁ h4r₂_lt hr₁_nh hq4p
  · by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
    · -- Subcase 2: `r₂ ∥ h`
      have hh_dvd_r2 : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * c₀ ^ 2) :=
        dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p
          (by rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c) hr₂_sq_h
      have hh_le_r2 : P.s * P.v ^ 2 ≤ r₂ * (r₁ ^ 2 * c₀ ^ 2) := Nat.le_of_dvd (by positivity) hh_dvd_r2
      have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
        have hlin : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
          calc q ^ 2 * r₂ * P.p < q ^ 2 * r₂ * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = 2 * q ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * q ^ 2 * r₂ * (r₂ * (r₁ ^ 2 * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le_r2
            _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
        calc q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
          _ < (q ^ 2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
          _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 4 * P.m ^ 2 := by ring
      obtain ⟨t, ht_mem, ht_ner₂, hr₂_dvd_σt⟩ :=
        exists_prime_dvd_sigma_of_dvd_index_e13 P hα1 hr₂_mem hr₂_h hr₂_sq_h
      have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
      have ht_odd : Odd t := odd_of_mem_m_primeFactors_e13 hodd P ht_mem
      by_cases ht_eq_q : t = q
      · -- `t = q`: `2 * 225^5 * rad^10 < 125 * n^6` (3/5)
        rw [ht_eq_q, he1, mul_one, sigma_one_prime_sq_e13 hq_p] at hr₂_dvd_σt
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
        have h2p5 : 2 * P.p ^ 5 < 125 * n := by
          have h3 := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
          refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
          calc 4 * (2 * P.p ^ 5) = (2 * P.p) ^ 3 * P.p ^ 2 := by ring
            _ < (5 * q) ^ 3 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos P.hp_prime.pos 2)
            _ = 125 * (q ^ 3 * P.p) * P.p := by ring
            _ < 125 * (4 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq3p (by decide)) P.hp_prime.pos
            _ = 4 * (125 * (P.p * P.m ^ 2)) := by ring
            _ = 4 * (125 * n) := by rw [← hn1]
        have h10 : (2 * 225 ^ 5) * (radical n) ^ 10 < 125 * n ^ 6 := by
          calc (2 * 225 ^ 5) * (radical n) ^ 10 = 2 * (225 * (radical n) ^ 2) ^ 5 := by ring
            _ ≤ 2 * (P.p * n) ^ 5 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h225 5)
            _ = (2 * P.p ^ 5) * n ^ 5 := by ring
            _ < (125 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right h2p5 (pow_pos hperf.2 5)
            _ = 125 * n ^ 6 := by ring
        exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
          fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num)⟩⟩
      · by_cases ht_eq_r₁ : t = r₁
        · -- `t = r₁`: `8 * 225^9 * rad^18 < 243 * n^11` (11/18)
          rw [ht_eq_r₁, hf₁1, mul_one, sigma_one_prime_sq_e13 hr₁_p] at hr₂_dvd_σt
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
          have hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2) := by
            intro hr₁_h
            have hle : 2 * (r₁ * r₂) ≤ q ^ 2 + q + 2 := by
              have := Nat.le_of_dvd hh_pos (hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h); omega
            have hq2_lt : q ^ 2 < r₁ * r₂ := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hq_lt_r₁ hq_lt_r₂
            have hq2_ge : 19 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq19
            omega
          have hh_dvd : P.s * P.v ^ 2 ∣ r₂ * c₀ ^ 2 := by
            have h1 := ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm.pow_right 2).dvd_of_dvd_mul_left
              (by simpa only [mul_assoc] using hh_dvd_r12c)
            exact dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p h1 hr₂_sq_h
          have hh_le : P.s * P.v ^ 2 ≤ r₂ * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
          have hq5p : q ^ 5 * P.p < 2 * P.m ^ 2 := by
            have hq3_lt : q ^ 3 < r₁ ^ 2 * r₂ := by
              calc q ^ 3 = q ^ 2 * q := by ring
                _ < r₁ ^ 2 * r₂ := Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hq_lt_r₁ (by decide)) hq_lt_r₂
            calc q ^ 5 * P.p = (q ^ 2 * P.p) * q ^ 3 := by ring
              _ < (q ^ 2 * P.p) * (r₁ ^ 2 * r₂) := Nat.mul_lt_mul_of_pos_left hq3_lt (by positivity)
              _ = (q ^ 2 * r₁ ^ 2 * r₂) * P.p := by ring
              _ < (q ^ 2 * r₁ ^ 2 * r₂) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
              _ = 2 * q ^ 2 * r₁ ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
              _ ≤ 2 * q ^ 2 * r₁ ^ 2 * r₂ * (r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
              _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
          have h8p9 : 8 * P.p ^ 9 < 243 * n ^ 2 := by
            have h5 := Nat.pow_lt_pow_left h2p_q2 (by decide : 5 ≠ 0)
            have hsq := Nat.pow_lt_pow_left hq5p (by decide : 2 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
            calc 4 * (8 * P.p ^ 9) = (2 * P.p) ^ 5 * P.p ^ 4 := by ring
              _ < (3 * q ^ 2) ^ 5 * P.p ^ 4 := Nat.mul_lt_mul_of_pos_right h5 (pow_pos P.hp_prime.pos 4)
              _ = 243 * (q ^ 5 * P.p) ^ 2 * P.p ^ 2 := by ring
              _ < 243 * (2 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
              _ = 4 * (243 * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = 4 * (243 * n ^ 2) := by rw [← hn1]
          have h18 : (8 * 225 ^ 9) * (radical n) ^ 18 < 243 * n ^ 11 := by
            calc (8 * 225 ^ 9) * (radical n) ^ 18 = 8 * (225 * (radical n) ^ 2) ^ 9 := by ring
              _ ≤ 8 * (P.p * n) ^ 9 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h225 9)
              _ = (8 * P.p ^ 9) * n ^ 9 := by ring
              _ < (243 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right h8p9 (pow_pos hperf.2 9)
              _ = 243 * n ^ 11 := by ring
          exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
            fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
              upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
        · -- Fresh `t ∉ {q, r₁, r₂}`!
          have het_pos : 1 ≤ P.m.factorization t :=
            (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          by_cases het2 : 2 ≤ P.m.factorization t
          · -- `e_t ≥ 2`: `54 * r₂ < K^4` + `p^2 * q^3 < 4 * n` => `11/18` (for `rad^13` & `2^21`),
            -- plus `1294246656 * rad^8 < n^5` directly from `odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul`!
            have h54r2 : 54 * r₂ < K ^ 4 := uniform_fiftyfour_lt_K_pow4_e13 hodd hperf P ht_mem het2 hr₂_dvd_σt
            have hp2q3 : P.p ^ 2 * q ^ 3 < 4 * n := by
              calc P.p ^ 2 * q ^ 3 = P.p * (q ^ 3 * P.p) := by ring
                _ < P.p * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq3p P.hp_prime.pos
                _ = 4 * (P.p * P.m ^ 2) := by ring
                _ = 4 * n := by rw [← hn1]
            have hp9 : (361 ^ 5 * 54 ^ 4) * P.p ^ 9 < (127 ^ 5 * 256) * n ^ 2 * K ^ 16 := by
              have h361_5 := Nat.pow_le_pow_left h361 5
              have hq4 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
              have h54_4 := Nat.pow_lt_pow_left h54r2 (by decide : 4 ≠ 0)
              have hp2_2 := Nat.pow_lt_pow_left hp2q3 (by decide : 2 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₂ ^ 4) ?_
              calc (q ^ 10 * r₂ ^ 4) * ((361 ^ 5 * 54 ^ 4) * P.p ^ 9)
                  = (361 * P.p) ^ 5 * (q ^ 4 * (54 * r₂) ^ 4 * (P.p ^ 2 * q ^ 3) ^ 2) := by ring
                _ ≤ (127 * q ^ 2) ^ 5 * (q ^ 4 * (54 * r₂) ^ 4 * (P.p ^ 2 * q ^ 3) ^ 2) := Nat.mul_le_mul_right _ h361_5
                _ < (127 * q ^ 2) ^ 5 * ((2 * r₂) ^ 4 * (K ^ 4) ^ 4 * (4 * n) ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq4 h54_4) hp2_2) (by positivity)
                _ = (q ^ 10 * r₂ ^ 4) * ((127 ^ 5 * 256) * n ^ 2 * K ^ 16) := by ring
            have h18_K : (361 ^ 5 * 54 ^ 4) * K ^ 2 * (radical n) ^ 18 < (127 ^ 5 * 256) * n ^ 11 := by
              refine Nat.lt_of_mul_lt_mul_left (a := K ^ 16) ?_
              calc K ^ 16 * ((361 ^ 5 * 54 ^ 4) * K ^ 2 * (radical n) ^ 18)
                  = (361 ^ 5 * 54 ^ 4) * (K ^ 2 * (radical n) ^ 2) ^ 9 := by ring
                _ = (361 ^ 5 * 54 ^ 4) * (P.p * n) ^ 9 := by rw [hK2_eq]
                _ = ((361 ^ 5 * 54 ^ 4) * P.p ^ 9) * n ^ 9 := by ring
                _ < ((127 ^ 5 * 256) * n ^ 2 * K ^ 16) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
                _ = K ^ 16 * ((127 ^ 5 * 256) * n ^ 11) := by ring
            have h18 : (15 ^ 2 * 361 ^ 5 * 54 ^ 4) * (radical n) ^ 18 < (127 ^ 5 * 256) * n ^ 11 := by
              calc (15 ^ 2 * 361 ^ 5 * 54 ^ 4) * (radical n) ^ 18
                  = (361 ^ 5 * 54 ^ 4) * 15 ^ 2 * (radical n) ^ 18 := by ring
                _ ≤ (361 ^ 5 * 54 ^ 4) * K ^ 2 * (radical n) ^ 18 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15_K 2))
                _ < (127 ^ 5 * 256) * n ^ 11 := h18_K
            have h129B := (odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul hodd hperf P hα1
              hq_mem hr₁_mem hr₂_mem ht_mem he1 hf₁1 hf₂1 hr₁_neq hr₂_neq hlt ht_eq_q ht_eq_r₁ ht_ner₂
              hp_dvd_σq h49 h361 hd1 hq_lt_2r₂ hr₂_dvd_σt
              (fun ht2 ↦ brauer_three_mul_r_rad_le_e13 hodd hperf P ht_mem ht2)).1.2.2
            have h3M : 3000000 * (radical n) ^ 8 < n ^ 5 :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 3000000 ≤ 1294246656)) h129B
            exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
              fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num), h3M⟩⟩
          · -- `e_t = 1`: `r₂ ∣ t^2 + t + 1`, `5 ≤ t`, `¬(t^2 ∣ h)`!
            have het1 : P.m.factorization t = 1 := by omega
            have hr₂_dvd_t2 : r₂ ∣ t ^ 2 + t + 1 := by rwa [het1, mul_one, sigma_one_prime_sq_e13 ht_p] at hr₂_dvd_σt
            have hr₂_le_t2 : r₂ ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by omega) hr₂_dvd_t2
            have ht5 : 5 ≤ t := by
              have h3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              by_contra hlt5; have : t = 3 := by have := Nat.odd_iff.mp ht_odd; omega
              rw [this] at hr₂_dvd_t2; exact hr₂_ne13 ((Nat.prime_dvd_prime_iff_eq hr₂_p (by norm_num)).mp hr₂_dvd_t2)
            have h25r2_31t2 : 25 * r₂ ≤ 31 * t ^ 2 := by
              have hid : 25 * (t ^ 2 + t + 1) + (t - 5) * (6 * t + 5) = 31 * t ^ 2 := by zify [ht5]; ring
              omega
            have h2r2_3t2 : 2 * r₂ < 3 * t ^ 2 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 ht_p]; exact hr₂_le_t2))
                (two_mul_sigma_prime_pow_lt_three_mul_e13 ht_p ht_odd 2)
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
            -- Rule out `t^2 ∣ h` in 5 lines!
            have ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2) := by
              intro ht2_h
              have h2r2t2 : 2 * r₂ * t ^ 2 ≤ P.p + 1 := by
                have h1 := Nat.le_of_dvd hh_pos ((hcop_r₂t.pow_right 2).mul_dvd_of_dvd_of_dvd hr₂_h ht2_h)
                linarith
              have h18050 : 18050 * r₂ ^ 2 < 15748 * r₂ ^ 2 + 11191 := by
                calc 18050 * r₂ ^ 2 = 722 * r₂ * (25 * r₂) := by ring
                  _ ≤ 722 * r₂ * (31 * t ^ 2) := Nat.mul_le_mul_left _ h25r2_31t2
                  _ = 31 * 361 * (2 * r₂ * t ^ 2) := by ring
                  _ ≤ 31 * 361 * (P.p + 1) := Nat.mul_le_mul_left _ h2r2t2
                  _ = 31 * (361 * P.p) + 11191 := by ring
                  _ < 31 * (508 * r₂ ^ 2) + 11191 := by linarith
                  _ = 15748 * r₂ ^ 2 + 11191 := by ring
              have : 121 ≤ r₂ ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hr₂11 2)
              omega
            have hp101 : 101 ≤ P.p := by have := P.hp4; omega
            have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
            by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
            · -- Branch A: `r₁ ∣ h` => Lemma A gives `4 * p < 13 * r₁^3`!
              obtain ⟨k, hk⟩ := hp_dvd_quad
              have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [mul_comm]; exact hk
              have hk3 : 3 ≤ k := Nat.le_of_mul_le_mul_right (by rw [← hk_eq]; exact h3p_q) hPpos
              obtain ⟨A₁, hA₁⟩ := hd1
              have hA₁_eq : r₁ ^ 2 + r₁ + 1 = A₁ * q := by rw [mul_comm]; exact hA₁
              have hr₁_p1 : r₁ ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hr₁_h 2
              have h4p_13r1 : 4 * P.p < 13 * r₁ ^ 3 :=
                modular_bridge_f1_mod3 hr₁_p hr₁5 hq19 hk3 hk_eq hA₁_eq hr₁_p1
              -- Rule out `r₁^2 ∣ h`
              have hr₁_sq_nh : ¬ (r₁ ^ 2 ∣ P.s * P.v ^ 2) := by
                intro hr₁2_h
                have h2r12r2 : 2 * r₁ ^ 2 * r₂ ≤ P.p + 1 := by
                  have h1 := Nat.le_of_dvd hh_pos ((hcop_r₁r₂.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁2_h hr₂_h)
                  linarith
                have hp7_lt : 64 * 256 * 361 ^ 3 * P.p ^ 7 < 13 ^ 4 * 508 ^ 3 * (P.p + 1) ^ 6 := by
                  have h6 := Nat.pow_le_pow_left h2r12r2 6
                  have h4 := Nat.pow_lt_pow_left h4p_13r1 (by decide : 4 ≠ 0)
                  have h3 := Nat.pow_lt_pow_left h361p_508r2 (by decide : 3 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := r₁ ^ 12 * r₂ ^ 6) ?_
                  calc (r₁ ^ 12 * r₂ ^ 6) * (64 * 256 * 361 ^ 3 * P.p ^ 7)
                      = (2 * r₁ ^ 2 * r₂) ^ 6 * ((4 * P.p) ^ 4 * (361 * P.p) ^ 3) := by ring
                    _ ≤ (P.p + 1) ^ 6 * ((4 * P.p) ^ 4 * (361 * P.p) ^ 3) := Nat.mul_le_mul_right _ h6
                    _ < (P.p + 1) ^ 6 * ((13 * r₁ ^ 3) ^ 4 * (508 * r₂ ^ 2) ^ 3) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4 h3) (by positivity)
                    _ = (r₁ ^ 12 * r₂ ^ 6) * (13 ^ 4 * 508 ^ 3 * (P.p + 1) ^ 6) := by ring
                have h6p : 101 ^ 6 * (P.p + 1) ^ 6 ≤ 102 ^ 6 * P.p ^ 6 := by
                  calc 101 ^ 6 * (P.p + 1) ^ 6 = (101 * (P.p + 1)) ^ 6 := by ring
                    _ ≤ (102 * P.p) ^ 6 := Nat.pow_le_pow_left hp1_le 6
                    _ = 102 ^ 6 * P.p ^ 6 := by ring
                have hcontra : 64 * 256 * 361 ^ 3 * 101 ^ 6 * P.p < 13 ^ 4 * 508 ^ 3 * 102 ^ 6 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 6) ?_
                  calc P.p ^ 6 * (64 * 256 * 361 ^ 3 * 101 ^ 6 * P.p)
                      = 101 ^ 6 * (64 * 256 * 361 ^ 3 * P.p ^ 7) := by ring
                    _ < 101 ^ 6 * (13 ^ 4 * 508 ^ 3 * (P.p + 1) ^ 6) := Nat.mul_lt_mul_of_pos_left hp7_lt (by positivity)
                    _ = 13 ^ 4 * 508 ^ 3 * (101 ^ 6 * (P.p + 1) ^ 6) := by ring
                    _ ≤ 13 ^ 4 * 508 ^ 3 * (102 ^ 6 * P.p ^ 6) := Nat.mul_le_mul_left _ h6p
                    _ = P.p ^ 6 * (13 ^ 4 * 508 ^ 3 * 102 ^ 6) := by ring
                have hc : 13 ^ 4 * 508 ^ 3 * 102 ^ 6 ≤ 64 * 256 * 361 ^ 3 * 101 ^ 6 * 101 := by norm_num
                have hle : 64 * 256 * 361 ^ 3 * 101 ^ 6 * 101 ≤ 64 * 256 * 361 ^ 3 * 101 ^ 6 * P.p :=
                  Nat.mul_le_mul_left _ hp101
                omega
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
                have hle : 4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12 * 101 ≤ 4096 * 25 ^ 6 * 256 * 361 ^ 9 * 101 ^ 12 * P.p :=
                  Nat.mul_le_mul_left _ hp101
                omega
              -- Surviving subcase `r₁ ∥ h ∧ r₂ ∥ h ∧ t ∤ h`: `p^2 * q^2 * r₁ * r₂ * t^2 < 2 * n` => `8/13`!
              have hh_dvd : P.s * P.v ^ 2 ∣ r₁ * r₂ * c₁ ^ 2 := by
                have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (t ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by
                  have : P.m ^ 2 = q ^ 2 * (t ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by rw [hm_fac1]; ring
                  rw [← this, hm2_eq]; exact dvd_mul_right _ _
                have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                have h3 := ((ht_p.coprime_iff_not_dvd.mpr ht_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
                have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₁_p h3 hr₁_sq_nh
                have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p
                  (by rwa [show r₁ * (r₂ ^ 2 * c₁ ^ 2) = r₂ ^ 2 * (r₁ * c₁ ^ 2) by ring] at h4) hr₂_sq_h
                rwa [show r₂ * (r₁ * c₁ ^ 2) = r₁ * r₂ * c₁ ^ 2 by ring] at h5
              have hh_le : P.s * P.v ^ 2 ≤ r₁ * r₂ * c₁ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
              have hH : P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2 < 2 * n := by
                calc P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2 = (P.p * q ^ 2 * r₁ * r₂ * t ^ 2) * P.p := by ring
                  _ < (P.p * q ^ 2 * r₁ * r₂ * t ^ 2) * (P.p + 1) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                  _ = 2 * P.p * q ^ 2 * r₁ * r₂ * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                  _ ≤ 2 * P.p * q ^ 2 * r₁ * r₂ * t ^ 2 * (r₁ * r₂ * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                  _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac1, ← hn1]
              have hp13 : (361 ^ 6 * 32) * P.p ^ 13 < (127 ^ 6 * 13 * 27 * 64 * 8) * n ^ 3 := by
                have h361_6 := Nat.pow_le_pow_left h361 6
                have hH_3 := Nat.pow_lt_pow_left hH (by decide : 3 ≠ 0)
                have ht_3 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 3 ≠ 0)
                have hq_6 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 6 ≠ 0)
                refine Nat.lt_of_mul_lt_mul_left (a := q ^ 12 * r₁ ^ 3 * r₂ ^ 6 * t ^ 6) ?_
                calc (q ^ 12 * r₁ ^ 3 * r₂ ^ 6 * t ^ 6) * ((361 ^ 6 * 32) * P.p ^ 13)
                    = (361 * P.p) ^ 6 * ((4 * P.p) * (2 * r₂) ^ 3 * q ^ 6 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2) ^ 3) := by ring
                  _ ≤ (127 * q ^ 2) ^ 6 * ((4 * P.p) * (2 * r₂) ^ 3 * q ^ 6 * (P.p ^ 2 * q ^ 2 * r₁ * r₂ * t ^ 2) ^ 3) :=
                      Nat.mul_le_mul_right _ h361_6
                  _ < (127 * q ^ 2) ^ 6 * ((13 * r₁ ^ 3) * (3 * t ^ 2) ^ 3 * (2 * r₂) ^ 6 * (2 * n) ^ 3) :=
                      Nat.mul_lt_mul_of_pos_left
                        (Nat.mul_lt_mul_of_lt_of_lt
                          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h4p_13r1 ht_3) hq_6) hH_3) (by positivity)
                  _ = (q ^ 12 * r₁ ^ 3 * r₂ ^ 6 * t ^ 6) * ((127 ^ 6 * 13 * 27 * 64 * 8) * n ^ 3) := by ring
              have h26 : (225 ^ 13 * 361 ^ 6 * 32) * (radical n) ^ 26 < (127 ^ 6 * 13 * 27 * 64 * 8) * n ^ 16 := by
                calc (225 ^ 13 * 361 ^ 6 * 32) * (radical n) ^ 26
                    = (361 ^ 6 * 32) * (225 * (radical n) ^ 2) ^ 13 := by ring
                  _ ≤ (361 ^ 6 * 32) * (P.p * n) ^ 13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h225 13)
                  _ = ((361 ^ 6 * 32) * P.p ^ 13) * n ^ 13 := by ring
                  _ < ((127 ^ 6 * 13 * 27 * 64 * 8) * n ^ 3) * n ^ 13 := Nat.mul_lt_mul_of_pos_right hp13 (pow_pos hperf.2 13)
                  _ = (127 ^ 6 * 13 * 27 * 64 * 8) * n ^ 16 := by ring
              exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h26 (by positivity) (by decide) (by norm_num),
                fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h26 (by positivity) (by decide) (by norm_num),
                  upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h26 (by positivity) (by decide) (by norm_num)⟩⟩
            · -- Branch B: `r₁ ∤ h`
              by_cases ht_h : t ∣ P.s * P.v ^ 2
              · -- `r₁ ∤ h ∧ t ∥ h`: `p^2 * q^2 * r₁^2 * r₂ * t < 2 * n`, find `w ≠ t` with `t ∣ σ(w^(2*e_w))`!
                have hh_dvd : P.s * P.v ^ 2 ∣ r₂ * t * c₁ ^ 2 := by
                  have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * (t ^ 2 * c₁ ^ 2))) := by
                    have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * (t ^ 2 * c₁ ^ 2))) := by rw [hm_fac1]; ring
                    rw [← this, hm2_eq]; exact dvd_mul_right _ _
                  have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                  have h3 := ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                  have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p h3 hr₂_sq_h
                  have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 ht_p
                    (by rwa [show r₂ * (t ^ 2 * c₁ ^ 2) = t ^ 2 * (r₂ * c₁ ^ 2) by ring] at h4) ht2_nh
                  rwa [show t * (r₂ * c₁ ^ 2) = r₂ * t * c₁ ^ 2 by ring] at h5
                have hh_le : P.s * P.v ^ 2 ≤ r₂ * t * c₁ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
                have hH : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t < 2 * n := by
                  calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t = (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t) * P.p := by ring
                    _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t) * (P.p + 1) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                    _ = 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * (P.s * P.v ^ 2) := by rw [hp1]; ring
                    _ ≤ 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * (r₂ * t * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                    _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
                    _ = 2 * n := by rw [← hm_fac1, ← hn1]
                obtain ⟨w, hw_mem, hw_net, ht_dvd_σw⟩ :=
                  exists_prime_dvd_sigma_of_dvd_index_e13 P hα1 ht_mem ht_h ht2_nh
                have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
                have hw_odd : Odd w := odd_of_mem_m_primeFactors_e13 hodd P hw_mem
                have hew_pos : 1 ≤ P.m.factorization w :=
                  (hw_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_mem)
                by_cases hew2 : 2 ≤ P.m.factorization w
                · -- `e_w ≥ 2`: `54 * t < K^4` => `11/18` with `K^10`!
                  have h54t : 54 * t < K ^ 4 := uniform_fiftyfour_lt_K_pow4_e13 hodd hperf P hw_mem hew2 ht_dvd_σw
                  have hp9 : (361 ^ 5 * 16 * 54 ^ 2) * P.p ^ 9 < (127 ^ 5 * 81 * 16 * 4) * n ^ 2 * K ^ 8 := by
                    have h361_5 := Nat.pow_le_pow_left h361 5
                    have hH_2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
                    have hr1_2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 2 ≠ 0)
                    have ht_2 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 2 ≠ 0)
                    have hw_2 := Nat.pow_lt_pow_left h54t (by decide : 2 ≠ 0)
                    have hq_4 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
                    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) ?_
                    calc (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((361 ^ 5 * 16 * 54 ^ 2) * P.p ^ 9)
                        = (361 * P.p) ^ 5 *
                            ((2 * q) ^ 2 * (2 * r₂) ^ 2 * (54 * t) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := by ring
                      _ ≤ (127 * q ^ 2) ^ 5 *
                            ((2 * q) ^ 2 * (2 * r₂) ^ 2 * (54 * t) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) :=
                          Nat.mul_le_mul_right _ h361_5
                      _ < (127 * q ^ 2) ^ 5 *
                            ((3 * r₁ ^ 2) ^ 2 * (3 * t ^ 2) ^ 2 * (K ^ 4) ^ 2 * (2 * r₂) ^ 4 * (2 * n) ^ 2) :=
                          Nat.mul_lt_mul_of_pos_left
                            (Nat.mul_lt_mul_of_lt_of_lt
                              (Nat.mul_lt_mul_of_lt_of_lt
                                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hr1_2 ht_2) hw_2) hq_4) hH_2) (by positivity)
                      _ = (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((127 ^ 5 * 81 * 16 * 4) * n ^ 2 * K ^ 8) := by ring
                  have h18_K : (361 ^ 5 * 16 * 54 ^ 2) * K ^ 10 * (radical n) ^ 18 < (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by
                    refine Nat.lt_of_mul_lt_mul_left (a := K ^ 8) ?_
                    calc K ^ 8 * ((361 ^ 5 * 16 * 54 ^ 2) * K ^ 10 * (radical n) ^ 18)
                        = (361 ^ 5 * 16 * 54 ^ 2) * (K ^ 2 * (radical n) ^ 2) ^ 9 := by ring
                      _ = (361 ^ 5 * 16 * 54 ^ 2) * (P.p * n) ^ 9 := by rw [hK2_eq]
                      _ = ((361 ^ 5 * 16 * 54 ^ 2) * P.p ^ 9) * n ^ 9 := by ring
                      _ < ((127 ^ 5 * 81 * 16 * 4) * n ^ 2 * K ^ 8) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
                      _ = K ^ 8 * ((127 ^ 5 * 81 * 16 * 4) * n ^ 11) := by ring
                  have h18 : (15 ^ 10 * 361 ^ 5 * 16 * 54 ^ 2) * (radical n) ^ 18 < (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by
                    calc (15 ^ 10 * 361 ^ 5 * 16 * 54 ^ 2) * (radical n) ^ 18
                        = (361 ^ 5 * 16 * 54 ^ 2) * 15 ^ 10 * (radical n) ^ 18 := by ring
                      _ ≤ (361 ^ 5 * 16 * 54 ^ 2) * K ^ 10 * (radical n) ^ 18 :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15_K 10))
                      _ < (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := h18_K
                  exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                    fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                      upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
                · -- `e_w = 1`: split on `w = q`, `w = r₁`, `w = r₂`, or `w` fresh!
                  have hew1 : P.m.factorization w = 1 := by omega
                  have ht_dvd_w2 : t ∣ w ^ 2 + w + 1 := by rwa [hew1, mul_one, sigma_one_prime_sq_e13 hw_p] at ht_dvd_σw
                  by_cases hw_q : w = q
                  · -- `w = q`: `2 * p * t < 3 * q^2` => `3/5`!
                    rw [hw_q] at ht_dvd_w2
                    have ht_nep : t ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ ht_mem)
                    have hpt_le : P.p * t ≤ q ^ 2 + q + 1 :=
                      Nat.le_of_dvd (by omega)
                        (((Nat.coprime_primes P.hp_prime ht_p).mpr ht_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd_quad ht_dvd_w2)
                    have h2pt : 2 * (P.p * t) < 3 * q ^ 2 :=
                      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hq_p]; exact hpt_le))
                        (two_mul_sigma_prime_pow_lt_three_mul_e13 hq_p hq_odd 2)
                    have hp5 : 64 * P.p ^ 5 < (2 * 3 * 9 * 27 * 8) * n := by
                      have ht_2 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 2 ≠ 0)
                      have hpt_3 := Nat.pow_lt_pow_left h2pt (by decide : 3 ≠ 0)
                      have hq_3 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
                      refine Nat.lt_of_mul_lt_mul_left (a := q ^ 6 * r₁ ^ 2 * r₂ ^ 3 * t ^ 4) ?_
                      calc (q ^ 6 * r₁ ^ 2 * r₂ ^ 3 * t ^ 4) * (64 * P.p ^ 5)
                          = (2 * q) * (2 * r₂) ^ 2 * (2 * (P.p * t)) ^ 3 * q ^ 3 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) := by ring
                        _ < (3 * r₁ ^ 2) * (3 * t ^ 2) ^ 2 * (3 * q ^ 2) ^ 3 * (2 * r₂) ^ 3 * (2 * n) :=
                            Nat.mul_lt_mul_of_lt_of_lt
                              (Nat.mul_lt_mul_of_lt_of_lt
                                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2q_3r1 ht_2) hpt_3) hq_3) hH
                        _ = (q ^ 6 * r₁ ^ 2 * r₂ ^ 3 * t ^ 4) * ((2 * 3 * 9 * 27 * 8) * n) := by ring
                    have h10 : (225 ^ 5 * 64) * (radical n) ^ 10 < (2 * 3 * 9 * 27 * 8) * n ^ 6 := by
                      calc (225 ^ 5 * 64) * (radical n) ^ 10 = 64 * (225 * (radical n) ^ 2) ^ 5 := by ring
                        _ ≤ 64 * (P.p * n) ^ 5 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h225 5)
                        _ = (64 * P.p ^ 5) * n ^ 5 := by ring
                        _ < ((2 * 3 * 9 * 27 * 8) * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hperf.2 5)
                        _ = (2 * 3 * 9 * 27 * 8) * n ^ 6 := by ring
                    exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
                      fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num),
                        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h10 (by positivity) (by decide) (by norm_num)⟩⟩
                  · by_cases hw_r1 : w = r₁
                    · -- `w = r₁`: `2 * q * t < 3 * r₁^2` => `11/18`!
                      rw [hw_r1] at ht_dvd_w2
                      have hqt_le : q * t ≤ r₁ ^ 2 + r₁ + 1 :=
                        Nat.le_of_dvd (by omega) (hcop_qt.mul_dvd_of_dvd_of_dvd hd1 ht_dvd_w2)
                      have h2qt : 2 * (q * t) < 3 * r₁ ^ 2 :=
                        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hr₁_p]; exact hqt_le))
                          (two_mul_sigma_prime_pow_lt_three_mul_e13 hr₁_p hr₁_odd 2)
                      have hp9 : (361 ^ 5 * 16) * P.p ^ 9 < (127 ^ 5 * 81 * 16 * 4) * n ^ 2 := by
                        have h361_5 := Nat.pow_le_pow_left h361 5
                        have hqt_2 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
                        have ht_2 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 2 ≠ 0)
                        have hq_4 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
                        have hH_2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
                        refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) ?_
                        calc (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((361 ^ 5 * 16) * P.p ^ 9)
                            = (361 * P.p) ^ 5 * ((2 * (q * t)) ^ 2 * (2 * r₂) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) := by ring
                          _ ≤ (127 * q ^ 2) ^ 5 * ((2 * (q * t)) ^ 2 * (2 * r₂) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 2) :=
                              Nat.mul_le_mul_right _ h361_5
                          _ < (127 * q ^ 2) ^ 5 * ((3 * r₁ ^ 2) ^ 2 * (3 * t ^ 2) ^ 2 * (2 * r₂) ^ 4 * (2 * n) ^ 2) :=
                              Nat.mul_lt_mul_of_pos_left
                                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hqt_2 ht_2) hq_4) hH_2)
                                (by positivity)
                          _ = (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((127 ^ 5 * 81 * 16 * 4) * n ^ 2) := by ring
                      have h18 : (225 ^ 9 * 361 ^ 5 * 16) * (radical n) ^ 18 < (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by
                        calc (225 ^ 9 * 361 ^ 5 * 16) * (radical n) ^ 18 = (361 ^ 5 * 16) * (225 * (radical n) ^ 2) ^ 9 := by ring
                          _ ≤ (361 ^ 5 * 16) * (P.p * n) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h225 9)
                          _ = ((361 ^ 5 * 16) * P.p ^ 9) * n ^ 9 := by ring
                          _ < ((127 ^ 5 * 81 * 16 * 4) * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
                          _ = (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by ring
                      exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                        fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                          upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
                    · by_cases hw_r2 : w = r₂
                      · -- `w = r₂`: Lemma C (`r₂^2 < 3 * t^3`) => `8/13`!
                        rw [hw_r2] at ht_dvd_w2
                        obtain ⟨j, hj⟩ := hr₂_dvd_t2
                        have hj_eq : t ^ 2 + t + 1 = j * r₂ := by rw [mul_comm]; exact hj
                        have hr2_sq_lt : r₂ ^ 2 < 3 * t ^ 3 := (phi3_mutual_reciprocity_bound ht5 hj_eq ht_dvd_w2).2
                        have hp13 : (361 ^ 7 * 8) * P.p ^ 13 < (127 ^ 7 * 27 * 3 * 32 * 8) * n ^ 3 := by
                          have h361_7 := Nat.pow_le_pow_left h361 7
                          have hr1_3 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 3 ≠ 0)
                          have hq_5 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 5 ≠ 0)
                          have hH_3 := Nat.pow_lt_pow_left hH (by decide : 3 ≠ 0)
                          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 14 * r₁ ^ 6 * r₂ ^ 5 * t ^ 3) ?_
                          calc (q ^ 14 * r₁ ^ 6 * r₂ ^ 5 * t ^ 3) * ((361 ^ 7 * 8) * P.p ^ 13)
                              = (361 * P.p) ^ 7 * ((2 * q) ^ 3 * r₂ ^ 2 * q ^ 5 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 3) := by ring
                            _ ≤ (127 * q ^ 2) ^ 7 * ((2 * q) ^ 3 * r₂ ^ 2 * q ^ 5 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t) ^ 3) :=
                                Nat.mul_le_mul_right _ h361_7
                            _ < (127 * q ^ 2) ^ 7 * ((3 * r₁ ^ 2) ^ 3 * (3 * t ^ 3) * (2 * r₂) ^ 5 * (2 * n) ^ 3) :=
                                Nat.mul_lt_mul_of_pos_left
                                  (Nat.mul_lt_mul_of_lt_of_lt
                                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hr1_3 hr2_sq_lt) hq_5) hH_3) (by positivity)
                            _ = (q ^ 14 * r₁ ^ 6 * r₂ ^ 5 * t ^ 3) * ((127 ^ 7 * 27 * 3 * 32 * 8) * n ^ 3) := by ring
                        have h26 : (225 ^ 13 * 361 ^ 7 * 8) * (radical n) ^ 26 < (127 ^ 7 * 27 * 3 * 32 * 8) * n ^ 16 := by
                          calc (225 ^ 13 * 361 ^ 7 * 8) * (radical n) ^ 26 = (361 ^ 7 * 8) * (225 * (radical n) ^ 2) ^ 13 := by ring
                            _ ≤ (361 ^ 7 * 8) * (P.p * n) ^ 13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h225 13)
                            _ = ((361 ^ 7 * 8) * P.p ^ 13) * n ^ 13 := by ring
                            _ < ((127 ^ 7 * 27 * 3 * 32 * 8) * n ^ 3) * n ^ 13 := Nat.mul_lt_mul_of_pos_right hp13 (pow_pos hperf.2 13)
                            _ = (127 ^ 7 * 27 * 3 * 32 * 8) * n ^ 16 := by ring
                        exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h26 (by positivity) (by decide) (by norm_num),
                          fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h26 (by positivity) (by decide) (by norm_num),
                            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h26 (by positivity) (by decide) (by norm_num)⟩⟩
                      · -- Fresh `w ∉ {q, r₁, r₂, t}` with `e_w = 1`!
                        have h2t_3w2 : 2 * t < 3 * w ^ 2 :=
                          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [sigma_one_prime_sq_e13 hw_p]; exact Nat.le_of_dvd (by omega) ht_dvd_w2))
                            (two_mul_sigma_prime_pow_lt_three_mul_e13 hw_p hw_odd 2)
                        have hcop_qw : Nat.Coprime q w := (Nat.coprime_primes hq_p hw_p).mpr (Ne.symm hw_q)
                        have hcop_r₁w : Nat.Coprime r₁ w := (Nat.coprime_primes hr₁_p hw_p).mpr (Ne.symm hw_r1)
                        have hcop_r₂w : Nat.Coprime r₂ w := (Nat.coprime_primes hr₂_p hw_p).mpr (Ne.symm hw_r2)
                        have hcop_tw : Nat.Coprime t w := (Nat.coprime_primes ht_p hw_p).mpr hw_net.symm
                        -- Rule out `w^2 ∣ h` via `t ∣ w^2+w+1 => t ≡ 1 [3] => 3*r₂ ∣ t^2+t+1 => 3*r₂ < 2*t^2 => 2*r₂^2 < p+1`!
                        have hw2_nh : ¬ (w ^ 2 ∣ P.s * P.v ^ 2) := by
                          intro hw2_h
                          have ht1 : t % 3 = 1 := by
                            have hne0 : t % 3 ≠ 0 := fun h0 ↦ by
                              have := (Nat.prime_dvd_prime_iff_eq (by norm_num) ht_p).mp (Nat.dvd_of_mod_eq_zero h0)
                              omega
                            have hne2 : t % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two_v4 ht_p h2 w ht_dvd_w2
                            omega
                          have h3_dvd_t2 : 3 ∣ t ^ 2 + t + 1 := by
                            simpa only [sigma_one_prime_sq_e13 ht_p] using three_dvd_sigma_sq_of_mod_three_eq_one_e13 ht_p ht1
                          have h3r2_le : 3 * r₂ ≤ t ^ 2 + t + 1 :=
                            Nat.le_of_dvd (by omega)
                              (((Nat.coprime_primes Nat.prime_three hr₂_p).mpr (by omega)).mul_dvd_of_dvd_of_dvd h3_dvd_t2 hr₂_dvd_t2)
                          have h3r2_2t2 : 3 * r₂ < 2 * t ^ 2 := by
                            have : 5 * t ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right t ht5
                            omega
                          have h2r2tw2 : 2 * r₂ * t * w ^ 2 ≤ P.p + 1 := by
                            have h1 := Nat.le_of_dvd hh_pos
                              (((hcop_r₂w.pow_right 2).mul_left (hcop_tw.pow_right 2)).mul_dvd_of_dvd_of_dvd
                                (hcop_r₂t.mul_dvd_of_dvd_of_dvd hr₂_h ht_h) hw2_h)
                            linarith
                          have h2r2sq : 2 * r₂ ^ 2 < P.p + 1 := by
                            refine Nat.lt_of_mul_lt_mul_left (a := 3) ?_
                            calc 3 * (2 * r₂ ^ 2) = 2 * r₂ * (3 * r₂) := by ring
                              _ < 2 * r₂ * (2 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h3r2_2t2 (by positivity)
                              _ = 2 * r₂ * t * (2 * t) := by ring
                              _ < 2 * r₂ * t * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2t_3w2 (by positivity)
                              _ = 3 * (2 * r₂ * t * w ^ 2) := by ring
                              _ ≤ 3 * (P.p + 1) := Nat.mul_le_mul_left 3 h2r2tw2
                          omega
                        -- Uniform `¬(w^2 ∣ h)` => `p^2 * q^2 * r₁^2 * r₂ * t * w < 2 * n` => `43/70`!
                        have hqrtw_dvd : q * r₁ * r₂ * t * w ∣ P.m :=
                          (((hcop_qw.mul_left hcop_r₁w).mul_left hcop_r₂w).mul_left hcop_tw).mul_dvd_of_dvd_of_dvd
                            hqrt_dvd (Nat.dvd_of_mem_primeFactors hw_mem)
                        set c₂ : ℕ := P.m / (q * r₁ * r₂ * t * w)
                        have hm_fac2 : P.m = q * r₁ * r₂ * t * w * c₂ := (Nat.mul_div_cancel' hqrtw_dvd).symm
                        have hc₂_pos : 0 < c₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac2; omega
                        have hh_dvd2 : P.s * P.v ^ 2 ∣ r₂ * t * w * c₂ ^ 2 := by
                          have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * (t ^ 2 * (w ^ 2 * c₂ ^ 2)))) := by
                            have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * (t ^ 2 * (w ^ 2 * c₂ ^ 2)))) := by rw [hm_fac2]; ring
                            rw [← this, hm2_eq]; exact dvd_mul_right _ _
                          have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                          have h3 := ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                          have h4 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p h3 hr₂_sq_h
                          have h5 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 ht_p
                            (by rwa [show r₂ * (t ^ 2 * (w ^ 2 * c₂ ^ 2)) = t ^ 2 * (r₂ * (w ^ 2 * c₂ ^ 2)) by ring] at h4) ht2_nh
                          have h6 := dvd_prime_mul_of_dvd_prime_sq_mul_e13 hw_p
                            (by rwa [show t * (r₂ * (w ^ 2 * c₂ ^ 2)) = w ^ 2 * (r₂ * t * c₂ ^ 2) by ring] at h5) hw2_nh
                          rwa [show w * (r₂ * t * c₂ ^ 2) = r₂ * t * w * c₂ ^ 2 by ring] at h6
                        have hWpos := hw_p.pos
                        have hh_le2 : P.s * P.v ^ 2 ≤ r₂ * t * w * c₂ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd2
                        have hH2 : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t * w < 2 * n := by
                          calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t * w = (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * w) * P.p := by ring
                            _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * w) * (P.p + 1) :=
                                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                            _ = 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * w * (P.s * P.v ^ 2) := by rw [hp1]; ring
                            _ ≤ 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t * w * (r₂ * t * w * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le2
                            _ = 2 * (P.p * (q * r₁ * r₂ * t * w * c₂) ^ 2) := by ring
                            _ = 2 * n := by rw [← hm_fac2, ← hn1]
                        have hp35 : (361 ^ 19 * 2 ^ 18) * P.p ^ 35 < (127 ^ 19 * 3 ^ 18 * 2 ^ 22) * n ^ 8 := by
                          have h361_19 := Nat.pow_le_pow_left h361 19
                          have hw_4 := Nat.pow_lt_pow_left h2t_3w2 (by decide : 4 ≠ 0)
                          have ht_6 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 6 ≠ 0)
                          have hr1_8 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 8 ≠ 0)
                          have hq_14 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 14 ≠ 0)
                          have hH_8 := Nat.pow_lt_pow_left hH2 (by decide : 8 ≠ 0)
                          refine Nat.lt_of_mul_lt_mul_left (a := q ^ 38 * r₁ ^ 16 * r₂ ^ 14 * t ^ 12 * w ^ 8) ?_
                          calc (q ^ 38 * r₁ ^ 16 * r₂ ^ 14 * t ^ 12 * w ^ 8) * ((361 ^ 19 * 2 ^ 18) * P.p ^ 35)
                              = (361 * P.p) ^ 19 *
                                  ((2 * t) ^ 4 * (2 * r₂) ^ 6 * (2 * q) ^ 8 * q ^ 14 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t * w) ^ 8) := by ring
                            _ ≤ (127 * q ^ 2) ^ 19 *
                                  ((2 * t) ^ 4 * (2 * r₂) ^ 6 * (2 * q) ^ 8 * q ^ 14 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t * w) ^ 8) :=
                                Nat.mul_le_mul_right _ h361_19
                            _ < (127 * q ^ 2) ^ 19 *
                                  ((3 * w ^ 2) ^ 4 * (3 * t ^ 2) ^ 6 * (3 * r₁ ^ 2) ^ 8 * (2 * r₂) ^ 14 * (2 * n) ^ 8) :=
                                Nat.mul_lt_mul_of_pos_left
                                  (Nat.mul_lt_mul_of_lt_of_lt
                                    (Nat.mul_lt_mul_of_lt_of_lt
                                      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hw_4 ht_6) hr1_8) hq_14) hH_8)
                                  (by positivity)
                            _ = (q ^ 38 * r₁ ^ 16 * r₂ ^ 14 * t ^ 12 * w ^ 8) * ((127 ^ 19 * 3 ^ 18 * 2 ^ 22) * n ^ 8) := by ring
                        have h70 : (225 ^ 35 * 361 ^ 19 * 2 ^ 18) * (radical n) ^ 70 < (127 ^ 19 * 3 ^ 18 * 2 ^ 22) * n ^ 43 := by
                          calc (225 ^ 35 * 361 ^ 19 * 2 ^ 18) * (radical n) ^ 70
                              = (361 ^ 19 * 2 ^ 18) * (225 * (radical n) ^ 2) ^ 35 := by ring
                            _ ≤ (361 ^ 19 * 2 ^ 18) * (P.p * n) ^ 35 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h225 35)
                            _ = ((361 ^ 19 * 2 ^ 18) * P.p ^ 35) * n ^ 35 := by ring
                            _ < ((127 ^ 19 * 3 ^ 18 * 2 ^ 22) * n ^ 8) * n ^ 35 := Nat.mul_lt_mul_of_pos_right hp35 (pow_pos hperf.2 35)
                            _ = (127 ^ 19 * 3 ^ 18 * 2 ^ 22) * n ^ 43 := by ring
                        exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h70 (by positivity) (by decide) (by norm_num),
                          fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h70 (by positivity) (by decide) (by norm_num),
                            upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h70 (by positivity) (by decide) (by norm_num)⟩⟩
              · -- `r₁ ∤ h ∧ t ∤ h`: `p^2 * q^2 * r₁^2 * r₂ * t^2 < 2 * n` => `11/18`!
                have hh_dvd : P.s * P.v ^ 2 ∣ r₂ * c₁ ^ 2 := by
                  have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (t ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by
                    have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (t ^ 2 * (r₂ ^ 2 * c₁ ^ 2))) := by rw [hm_fac1]; ring
                    rw [← this, hm2_eq]; exact dvd_mul_right _ _
                  have h2 := ((hq_p.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
                  have h3 := ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h2
                  have h4 := ((ht_p.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h3
                  exact dvd_prime_mul_of_dvd_prime_sq_mul_e13 hr₂_p h4 hr₂_sq_h
                have hh_le : P.s * P.v ^ 2 ≤ r₂ * c₁ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
                have hH : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2 < 2 * n := by
                  calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2 = (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2) * P.p := by ring
                    _ < (P.p * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2) * (P.p + 1) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
                    _ = 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                    _ ≤ 2 * P.p * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2 * (r₂ * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                    _ = 2 * (P.p * (q * r₁ * r₂ * t * c₁) ^ 2) := by ring
                    _ = 2 * n := by rw [← hm_fac1, ← hn1]
                have hp9 : (361 ^ 5 * 16) * P.p ^ 9 < (127 ^ 5 * 81 * 16 * 4) * n ^ 2 := by
                  have h361_5 := Nat.pow_le_pow_left h361 5
                  have ht_2 := Nat.pow_lt_pow_left h2r2_3t2 (by decide : 2 ≠ 0)
                  have hr1_2 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 2 ≠ 0)
                  have hq_4 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
                  have hH_2 := Nat.pow_lt_pow_left hH (by decide : 2 ≠ 0)
                  refine Nat.lt_of_mul_lt_mul_left (a := q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) ?_
                  calc (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((361 ^ 5 * 16) * P.p ^ 9)
                      = (361 * P.p) ^ 5 * ((2 * r₂) ^ 2 * (2 * q) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2) ^ 2) := by ring
                    _ ≤ (127 * q ^ 2) ^ 5 * ((2 * r₂) ^ 2 * (2 * q) ^ 2 * q ^ 4 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ * t ^ 2) ^ 2) :=
                        Nat.mul_le_mul_right _ h361_5
                    _ < (127 * q ^ 2) ^ 5 * ((3 * t ^ 2) ^ 2 * (3 * r₁ ^ 2) ^ 2 * (2 * r₂) ^ 4 * (2 * n) ^ 2) :=
                        Nat.mul_lt_mul_of_pos_left
                          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht_2 hr1_2) hq_4) hH_2)
                          (by positivity)
                    _ = (q ^ 10 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4) * ((127 ^ 5 * 81 * 16 * 4) * n ^ 2) := by ring
                have h18 : (225 ^ 9 * 361 ^ 5 * 16) * (radical n) ^ 18 < (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by
                  calc (225 ^ 9 * 361 ^ 5 * 16) * (radical n) ^ 18 = (361 ^ 5 * 16) * (225 * (radical n) ^ 2) ^ 9 := by ring
                    _ ≤ (361 ^ 5 * 16) * (P.p * n) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h225 9)
                    _ = ((361 ^ 5 * 16) * P.p ^ 9) * n ^ 9 := by ring
                    _ < ((127 ^ 5 * 81 * 16 * 4) * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
                    _ = (127 ^ 5 * 81 * 16 * 4) * n ^ 11 := by ring
                exact ⟨upgrade_rad_pow_one_of_lower_e13 hn_no17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                  fun hn17 ↦ ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num),
                    upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h18 (by positivity) (by decide) (by norm_num)⟩⟩
    · -- Subcase 3: `r₂ ∤ h`
      exact c2_r2_ndvd_h_e13 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem he1 hf₁1 hf₂1
        hr₁_neq hr₂_neq hlt hq19 hp_dvd_σq hd1 hq_lt_2r₂ hq_nh hr₂_h

/-! ### Block 5 — Master Unconditional `8/13` Theorems & Ochem–Rao Corollaries -/

private theorem euler_prime_cube_lt_three_mul_e13 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

/-- Zero-`10^17` proof of `(radical n) ^ 12 < n ^ 7` on Branch `H1` (`α = 1`, `e_q ≥ 2`),
using only `m ≥ 6435` (never invoking `no_odd_perfect_below_10_pow_17`). -/
private theorem h1_rad_pow12_lt_n_pow7_no17_e13
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (he2 : 2 ≤ P.m.factorization q) :
    (radical n) ^ 12 < n ^ 7 := by
  have hm_pos : 0 < P.m := m_pos_e13 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_e13 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_e13 hodd hperf P
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have h3q := brauer_three_mul_r_rad_le_e13 hodd hperf P hq_mem he_eq2
    have h2p_q4 : 2 * P.p < 3 * q ^ 4 := by simpa only [he_eq2] using h2p_lt
    have h54 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 3 * P.p) ?_
      calc (3 * P.p) * (54 * (radical n) ^ 4) = (2 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
        _ < (3 * q ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
            Nat.mul_lt_mul_of_pos_right h2p_q4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
        _ = 3 * (3 * q * radical n) ^ 4 := by ring
        _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3q 4)
        _ = (3 * P.p) * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = (3 * P.p) * (P.p * n ^ 2) := by rw [← hn1]
    have hmul : 54 ^ 3 * (radical n) ^ 12 < 3 * n ^ 7 := by
      calc 54 ^ 3 * (radical n) ^ 12 = (54 * (radical n) ^ 4) ^ 3 := by ring
        _ < (P.p * n ^ 2) ^ 3 := Nat.pow_lt_pow_left h54 (by decide)
        _ = P.p ^ 3 * n ^ 6 := by ring
        _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
        _ = 3 * n ^ 7 := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 3 ≤ 54 ^ 3)) hmul)
  · by_cases he_eq3 : e = 3
    · have h3q2 : 3 * q ^ 2 * radical n ≤ P.p * P.m :=
        (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hq_mem he_eq3).2
      have h2p_q6 : 2 * P.p < 3 * q ^ 6 := by simpa only [he_eq3] using h2p_lt
      have h4p2 : 4 * P.p ^ 2 < 9 * (q ^ 2) ^ 6 := by
        calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
          _ < (3 * q ^ 6) ^ 2 := Nat.pow_lt_pow_left h2p_q6 (by decide)
          _ = 9 * (q ^ 2) ^ 6 := by ring
      have h324 : 324 * (radical n) ^ 6 < P.p * n ^ 3 := by
        refine Nat.lt_of_mul_lt_mul_left (a := 9 * P.p ^ 2) ?_
        calc (9 * P.p ^ 2) * (324 * (radical n) ^ 6) = (4 * P.p ^ 2) * (3 ^ 6 * (radical n) ^ 6) := by ring
          _ < (9 * (q ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
              Nat.mul_lt_mul_of_pos_right h4p2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
          _ = 9 * (3 * q ^ 2 * radical n) ^ 6 := by ring
          _ ≤ 9 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3q2 6)
          _ = (9 * P.p ^ 2) * (P.p * (P.p * P.m ^ 2) ^ 3) := by ring
          _ = (9 * P.p ^ 2) * (P.p * n ^ 3) := by rw [← hn1]
      have h18 : 11337408 * (radical n) ^ 18 < n ^ 10 := by
        refine Nat.lt_of_mul_lt_mul_left (a := 3) ?_
        calc 3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
          _ < (P.p * n ^ 3) ^ 3 := Nat.pow_lt_pow_left h324 (by decide)
          _ = P.p ^ 3 * n ^ 9 := by ring
          _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
          _ = 3 * n ^ 10 := by ring
      have hcube : ((radical n) ^ 12) ^ 3 < (n ^ 7) ^ 3 := by
        have hmul : 11337408 ^ 2 * ((radical n) ^ 12) ^ 3 < 11337408 ^ 2 * (n ^ 7) ^ 3 := by
          calc 11337408 ^ 2 * ((radical n) ^ 12) ^ 3 = (11337408 * (radical n) ^ 18) ^ 2 := by ring
            _ < (n ^ 10) ^ 2 := Nat.pow_lt_pow_left h18 (by decide)
            _ = 1 * n ^ 20 := by ring
            _ ≤ (11337408 ^ 2 * n) * n ^ 20 := Nat.mul_le_mul_right _ (Nat.mul_pos (by positivity) hperf.2)
            _ = 11337408 ^ 2 * (n ^ 7) ^ 3 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hcube
    · have he4 : 4 ≤ e := by omega
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_e13 hm_pos.ne' hq_mem
        calc q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p3 : 8 * P.p ^ 3 < 27 * (q ^ (e - 1)) ^ 8 := by
        have h3 := Nat.pow_lt_pow_left h2p_lt (by decide : 3 ≠ 0)
        have hexp : q ^ (6 * e) ≤ (q ^ (e - 1)) ^ 8 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hq_p.pos (by omega)
        calc 8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ < (3 * q ^ (2 * e)) ^ 3 := h3
          _ = 27 * q ^ (6 * e) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ 27 * (q ^ (e - 1)) ^ 8 := Nat.mul_le_mul_left 27 hexp
      have hrad8 : 8 * (radical n) ^ 8 < 27 * P.p * n ^ 4 := by
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 3) ?_
        calc P.p ^ 3 * (8 * (radical n) ^ 8) = (8 * P.p ^ 3) * (radical n) ^ 8 := by ring
          _ < (27 * (q ^ (e - 1)) ^ 8) * (radical n) ^ 8 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos hrad_pos 8)
          _ = 27 * (q ^ (e - 1) * radical n) ^ 8 := by ring
          _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_rad 8)
          _ = P.p ^ 3 * (27 * P.p * (P.p * P.m ^ 2) ^ 4) := by ring
          _ = P.p ^ 3 * (27 * P.p * n ^ 4) := by rw [← hn1]
      have h24 : 512 * (radical n) ^ 24 < 59049 * n ^ 13 := by
        calc 512 * (radical n) ^ 24 = (8 * (radical n) ^ 8) ^ 3 := by ring
          _ < (27 * P.p * n ^ 4) ^ 3 := Nat.pow_lt_pow_left hrad8 (by decide)
          _ = 19683 * P.p ^ 3 * n ^ 12 := by ring
          _ < 19683 * (3 * n) * n ^ 12 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 12)
          _ = 59049 * n ^ 13 := by ring
      have hn_ge : 5 * 6435 ^ 2 ≤ n := n_ge_five_mul_6435_sq_e13 hodd hperf P
      exact upgrade_rad_pow_one_of_lower_e13 hn_ge hperf.2 h24 (by decide) (by decide) (by norm_num)

/-- **[Main Theorem 1A — Elementary `8/13` Radical Bound (ZERO `10^17`, ZERO Pocklington)]**:
Every odd perfect number `n` unconditionally satisfies
`(radical n) ^ 13 < n ^ 8` (`8/13 = 0.61538... < 31/50 < 5/8`),
proved without invoking `no_odd_perfect_below_10_pow_17` and without any Pocklington primality
certificates! -/
theorem odd_perfect_radical_pow_thirteen_lt_pow_eight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 13 < n ^ 8 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_e13 P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · have h12 := h1_rad_pow12_lt_n_pow7_no17_e13 n hodd hperf P hα1 hq_mem h2p_lt he2
      have h12' : 1 * (radical n) ^ 12 < 1 * n ^ 7 := by simpa only [one_mul] using h12
      exact upgrade_rad_pow_one_of_lower_e13 (Nat.succ_le_of_lt hperf.2)
        hperf.2 h12' (by decide) (by decide) (by norm_num)
    · have he1 : P.m.factorization q = 1 := by omega
      have hqh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        have hq2_d : q ^ 2 ∣ P.index :=
          ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
        rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
      by_cases hH2b : ∃ r ∈ P.m.primeFactors.erase q,
          3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b
        exact odd_perfect_branch_H2b_eight_thirteenths_no17 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          (Finset.mem_erase.mp hr_er).2 hf3 hq_r
      · by_cases hH2a : ∃ r ∈ P.m.primeFactors.erase q,
            P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
        · obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a
          have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
              q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
            intro t ht_mem ht_neq _ hq_t
            by_contra hgt
            exact hH2b ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
          exact (odd_perfect_branch_H2a_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
            hr_mem hr_neq hf2 (by simpa only [hf2] using hq_r) hq2_dvd_σm hno_h2b).1
        · -- Every `r ≠ q` with `q ∣ σ(r^(2*e_r))` has `e_r = 1`: Case C1 or Case C2!
          have hall1_q : ∀ r ∈ P.m.primeFactors.erase q,
              q ∣ σ 1 (r ^ (2 * P.m.factorization r)) → P.m.factorization r = 1 := by
            intro r hr_er hq_r
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hr_ge1 : 1 ≤ P.m.factorization r :=
              ((Nat.prime_of_mem_primeFactors hr_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hr_mem)
            by_contra hne1
            by_cases hf2 : P.m.factorization r = 2
            · exact hH2a ⟨r, hr_er, hf2, hq_r⟩
            · exact hH2b ⟨r, hr_er, by omega, hq_r⟩
          have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
              rw [sigma_m_prod_e13 P, ← Finset.mul_prod_erase _ _ hq_mem]
            exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_e13 (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hf1 : P.m.factorization r = 1 := hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
            have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
              rwa [hf1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
            exact (odd_perfect_case_C1_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
              hr_mem hr_neq hf1 hq2_quad).1
          · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
            have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rwa [hf₁1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rwa [hf₂1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact (odd_perfect_case_C2_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2).1
            · exact (odd_perfect_case_C2_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1).1
  · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hraw : 968876 * (radical n) ^ 2 < 1 * n ^ 1 := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      rw [one_mul, pow_one]; nlinarith
    exact upgrade_rad_pow_one_of_lower_e13 (n_ge_five_mul_6435_sq_e13 hodd hperf P)
      hperf.2 hraw (by decide) (by decide) (by norm_num)

/-- Internal joint tight dispatch (`2^21 * rad^13 < n^8 ∧ 3000000 * rad^8 < n^5`,
using `10^17 ≤ n` and ZERO Pocklington certificates). -/
private theorem odd_perfect_radical_eight_thirteenths_and_three_million_e13
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧ 3000000 * (radical n) ^ 8 < n ^ 5 := by
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_e13 hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_e13 P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_e13 P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · have h12 := (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two n hodd hperf P hα1
        hq_mem h2p_lt he2).1
      have h12' : 52488 * (radical n) ^ 12 < 1 * n ^ 7 := by simpa only [one_mul] using h12
      exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12' (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_e13 hn17 hperf.2 h12' (by decide) (by decide) (by norm_num)⟩
    · have he1 : P.m.factorization q = 1 := by omega
      have hqh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_e13 hodd P hα1 hq_mem he1 hp_dvd_σq h
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        have hq2_d : q ^ 2 ∣ P.index :=
          ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
        rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
      by_cases hH2b : ∃ r ∈ P.m.primeFactors.erase q,
          3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b
        exact odd_perfect_branch_H2b_eight_thirteenths_tight hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          (Finset.mem_erase.mp hr_er).2 hf3 hq_r hq2_dvd_σm
      · by_cases hH2a : ∃ r ∈ P.m.primeFactors.erase q,
            P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
        · obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a
          have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
              q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
            intro t ht_mem ht_neq _ hq_t
            by_contra hgt
            exact hH2b ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
          exact (odd_perfect_branch_H2a_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
            hr_mem hr_neq hf2 (by simpa only [hf2] using hq_r) hq2_dvd_σm hno_h2b).2 hn17
        · have hall1_q : ∀ r ∈ P.m.primeFactors.erase q,
              q ∣ σ 1 (r ^ (2 * P.m.factorization r)) → P.m.factorization r = 1 := by
            intro r hr_er hq_r
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hr_ge1 : 1 ≤ P.m.factorization r :=
              ((Nat.prime_of_mem_primeFactors hr_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hr_mem)
            by_contra hne1
            by_cases hf2 : P.m.factorization r = 2
            · exact hH2a ⟨r, hr_er, hf2, hq_r⟩
            · exact hH2b ⟨r, hr_er, by omega, hq_r⟩
          have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
              rw [sigma_m_prod_e13 P, ← Finset.mul_prod_erase _ _ hq_mem]
            exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_e13 (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hf1 : P.m.factorization r = 1 := hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
            have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
              rwa [hf1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
            exact (odd_perfect_case_C1_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
              hr_mem hr_neq hf1 hq2_quad).2 hn17
          · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
            have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rwa [hf₁1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rwa [hf₂1, mul_one, sigma_one_prime_sq_e13 (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact (odd_perfect_case_C2_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2).2 hn17
            · exact (odd_perfect_case_C2_eight_thirteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1).2 hn17
  · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hraw : 968876 * (radical n) ^ 2 < 1 * n ^ 1 := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      rw [one_mul, pow_one]; nlinarith
    exact ⟨upgrade_rad_pow_of_lower_e13 hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_e13 hn17 hperf.2 hraw (by decide) (by decide) (by norm_num)⟩

/-- **[Main Theorem 1B — Tight Explicit `8/13` Radical Bound (ZERO Pocklington)]**:
Every odd perfect number `n` unconditionally satisfies
`2 ^ 21 * (radical n) ^ 13 < n ^ 8` (outperforming Taylor's Dec. 2026 `73/122` bound up to
`n = 2^(1303199/27) ≈ 10^14529.70`). -/
theorem odd_perfect_radical_pow_thirteen_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2 ^ 21 * (radical n) ^ 13 < n ^ 8 :=
  (odd_perfect_radical_eight_thirteenths_and_three_million_e13 n hodd hperf).1

/-- **[Main Theorem 2 — Upgraded Explicit `5/8` Radical Bound for Odd Perfect Numbers (ZERO Pocklington)]**:
Every odd perfect number `n` unconditionally satisfies
`3000000 * (radical n) ^ 8 < n ^ 5` (strictly sharpening `2621440` and `2^21 = 2097152`). -/
theorem odd_perfect_radical_pow_eight_upgraded
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    3000000 * (radical n) ^ 8 < n ^ 5 :=
  (odd_perfect_radical_eight_thirteenths_and_three_million_e13 n hodd hperf).2

/-- **[Corollary — Ochem–Rao (`10^1500 ≤ n`) Amplification of `2^21 * rad^13 < n^8`]**:
Assuming Ochem–Rao's explicit computational lower bound `10 ^ 1500 ≤ n` (passed as an explicit
hypothesis, zero axioms), every odd perfect number satisfies
`10 ^ 119 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 396 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_pow_eight_of_ochem_rao
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn : 10 ^ 1500 ≤ n) :
    10 ^ 119 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 396 * (radical n) ^ 8 < n ^ 5 := by
  have h13 : 2 ^ 21 * (radical n) ^ 13 < 1 * n ^ 8 := by
    simpa only [one_mul] using odd_perfect_radical_pow_thirteen_tight n hodd hperf
  have hc1 : (10 ^ 119) ^ 13 * 1 ^ 8 ≤ (2 ^ 21) ^ 8 * (10 ^ 1500) ^ (13 * 5 - 8 * 8) := by
    rw [show 13 * 5 - 8 * 8 = 1 by decide, pow_one, one_pow, mul_one, ← pow_mul, ← pow_mul,
      show 119 * 13 = 47 + 1500 by decide, pow_add, show 21 * 8 = 168 by decide]
    exact Nat.mul_le_mul_right _ (by norm_num : 10 ^ 47 ≤ 2 ^ 168)
  have hc2 : (2 ^ 396) ^ 13 * 1 ^ 8 ≤ (2 ^ 21) ^ 8 * (10 ^ 1500) ^ (13 * 5 - 8 * 8) := by
    rw [show 13 * 5 - 8 * 8 = 1 by decide, pow_one, one_pow, mul_one, ← pow_mul, ← pow_mul,
      show 396 * 13 = 168 + 4980 by decide, pow_add, show 21 * 8 = 168 by decide]
    refine Nat.mul_le_mul_left _ ?_
    have h166 : 2 ^ 166 ≤ 10 ^ 50 := by norm_num
    calc 2 ^ 4980 = (2 ^ 166) ^ 30 := by rw [← pow_mul, show 166 * 30 = 4980 by decide]
      _ ≤ (10 ^ 50) ^ 30 := Nat.pow_le_pow_left h166 30
      _ = 10 ^ 1500 := by rw [← pow_mul, show 50 * 30 = 1500 by decide]
  exact ⟨upgrade_rad_pow_of_lower_e13 hn hperf.2 h13 (by decide) (by decide) hc1,
    upgrade_rad_pow_of_lower_e13 hn hperf.2 h13 (by decide) (by decide) hc2⟩

/-- **[Corollary — Elementary Ochem–Rao Amplification of `rad^13 < n^8` (ZERO `10^17`)]**:
Directly from `odd_perfect_radical_pow_thirteen_lt_pow_eight` and `10 ^ 1500 ≤ n`,
`10 ^ 115 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 383 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_pow_eight_of_ochem_rao_elementary
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn : 10 ^ 1500 ≤ n) :
    10 ^ 115 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 383 * (radical n) ^ 8 < n ^ 5 := by
  have h13 : 1 * (radical n) ^ 13 < 1 * n ^ 8 := by
    simpa only [one_mul] using odd_perfect_radical_pow_thirteen_lt_pow_eight n hodd hperf
  have hc1 : (10 ^ 115) ^ 13 * 1 ^ 8 ≤ 1 ^ 8 * (10 ^ 1500) ^ (13 * 5 - 8 * 8) := by
    rw [show 13 * 5 - 8 * 8 = 1 by decide, pow_one, one_pow, mul_one, one_mul, ← pow_mul,
      show 115 * 13 = 1495 by decide]
    calc 10 ^ 1495 = 10 ^ 1495 * 1 := (mul_one _).symm
      _ ≤ 10 ^ 1495 * 10 ^ 5 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 10 ^ 1500 := by rw [← pow_add, show 1495 + 5 = 1500 by decide]
  have hc2 : (2 ^ 383) ^ 13 * 1 ^ 8 ≤ 1 ^ 8 * (10 ^ 1500) ^ (13 * 5 - 8 * 8) := by
    rw [show 13 * 5 - 8 * 8 = 1 by decide, pow_one, one_pow, mul_one, one_mul, ← pow_mul,
      show 383 * 13 = 4979 by decide]
    have h166 : 2 ^ 166 ≤ 10 ^ 50 := by norm_num
    calc 2 ^ 4979 = 2 ^ 4979 * 1 := (mul_one _).symm
      _ ≤ 2 ^ 4979 * 2 ^ 1 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ 4980 := by rw [← pow_add, show 4979 + 1 = 4980 by decide]
      _ = (2 ^ 166) ^ 30 := by rw [← pow_mul, show 166 * 30 = 4980 by decide]
      _ ≤ (10 ^ 50) ^ 30 := Nat.pow_le_pow_left h166 30
      _ = 10 ^ 1500 := by rw [← pow_mul, show 50 * 30 = 1500 by decide]
  exact ⟨upgrade_rad_pow_of_lower_e13 hn hperf.2 h13 (by decide) (by decide) hc1,
    upgrade_rad_pow_of_lower_e13 hn hperf.2 h13 (by decide) (by decide) hc2⟩

/-! ### Block 6 — Exact Rational LP Collapse Certificates & `8/13` Descartes Anti-Spoof Filter -/

/-- **[Theorem — Exact Rational LP Collapse Certificates for `8/13`]**
Verifies exact nonnegative rational dual identities showing how Lemmas A, B, and C collapse
the `5/8` barrier down to `≤ 8/13` on every critical branch (`H2a` at `83/136`, `C1` at `8/13`
and `11/18`, `C2 r₁ ∥ h` at `8/13`, `C2 w = r₂` at `8/13`, and `C2 w` fresh at `43/70`). -/
theorem eight_thirteenths_lp_certificates :
    -- 1. H2a (`r ∣ h ∧ t ∣ h`) via Lemma A: `83/136 < 8/13`
    (∀ xp xq xr xt xrad : ℚ,
      let M0 := xp + 2 * xq + 4 * xr + 2 * xt
      let W2 := 2 * xrad + 2 * xr - xp
      let W3 := xp - 2 * xq
      let Et := xp - 3 * xt
      let Er := xp - 7 * xr
      15 * M0 + 68 * W2 + 15 * W3 + 10 * Et + 28 * Er = 136 * xrad ∧
      (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → Et ≤ 0 → Er ≤ 0 → xrad ≤ 83 / 136)) ∧
    -- 2. C1 (`r ∥ h`, `e_t ≥ 2`) via Lemma B (`p*q < 7*r^2`) + `54*r < K^4`: `8/13` (with `50 * xK` spare!)
    (∀ xp xq xr xK xrad : ℚ,
      let K2 := 2 * xK + 2 * xrad - xp
      let W3 := xp - 2 * xq
      let B := xp + xq - 2 * xr
      let R4 := xr - 4 * xK
      let H := 2 * xp + 2 * xq + xr
      39 * K2 + 13 * W3 + 8 * B + 7 * R4 + 9 * H = 78 * xrad + 50 * xK ∧
      (K2 ≤ 1 → W3 ≤ 0 → B ≤ 0 → R4 ≤ 0 → H ≤ 1 → 0 ≤ xK → xrad ≤ 8 / 13)) ∧
    -- 3. C1 (`r ∥ h`, `t ∤ h`) via Lemma B: `11/18 < 8/13`
    (∀ xp xq xr xt xrad : ℚ,
      let W2 := 2 * xrad - xp
      let W3 := xp - 2 * xq
      let B := xp + xq - 2 * xr
      let T := xr - 2 * xt
      let H := 2 * xp + 2 * xq + xr + 2 * xt
      9 * W2 + 3 * W3 + 2 * B + 2 * T + 2 * H = 18 * xrad ∧
      (W2 ≤ 1 → W3 ≤ 0 → B ≤ 0 → T ≤ 0 → H ≤ 1 → xrad ≤ 11 / 18)) ∧
    -- 4. C2 (`r₂ ∥ h`, `r₁ ∥ h`, `t ∤ h`) via Lemma A (`4*p < 13*r₁^3`): `8/13`
    (∀ xp xq xr1 xr2 xt xrad : ℚ,
      let W2 := 2 * xrad - xp
      let W3 := xp - 2 * xq
      let A1 := xp - 3 * xr1
      let T := xr2 - 2 * xt
      let Q := xq - xr2
      let H := 2 * xp + 2 * xq + xr1 + xr2 + 2 * xt
      13 * W2 + 6 * W3 + A1 + 3 * T + 6 * Q + 3 * H = 26 * xrad ∧
      (W2 ≤ 1 → W3 ≤ 0 → A1 ≤ 0 → T ≤ 0 → Q ≤ 0 → H ≤ 1 → xrad ≤ 8 / 13)) ∧
    -- 5. C2 (`r₂ ∥ h`, `r₁ ∤ h`, `t ∥ h`, `w = r₂`) via Lemma C (`r₂^2 < 3*t^3`): `8/13`
    (∀ xp xq xr1 xr2 xt xrad : ℚ,
      let W2 := 2 * xrad - xp
      let W3 := xp - 2 * xq
      let R1 := xq - 2 * xr1
      let C := 2 * xr2 - 3 * xt
      let Q := xq - xr2
      let H := 2 * xp + 2 * xq + 2 * xr1 + xr2 + xt
      13 * W2 + 7 * W3 + 3 * R1 + C + 5 * Q + 3 * H = 26 * xrad ∧
      (W2 ≤ 1 → W3 ≤ 0 → R1 ≤ 0 → C ≤ 0 → Q ≤ 0 → H ≤ 1 → xrad ≤ 8 / 13)) ∧
    -- 6. C2 (`r₂ ∥ h`, `r₁ ∤ h`, `t ∥ h`, fresh `w`): uniform `43/70 < 8/13`
    (∀ xp xq xr1 xr2 xt xw xrad : ℚ,
      let W2 := 2 * xrad - xp
      let W3 := xp - 2 * xq
      let R1 := xq - 2 * xr1
      let T := xr2 - 2 * xt
      let W := xt - 2 * xw
      let Q := xq - xr2
      let H := 2 * xp + 2 * xq + 2 * xr1 + xr2 + xt + xw
      35 * W2 + 19 * W3 + 8 * R1 + 6 * T + 4 * W + 14 * Q + 8 * H = 70 * xrad ∧
      (W2 ≤ 1 → W3 ≤ 0 → R1 ≤ 0 → T ≤ 0 → W ≤ 0 → Q ≤ 0 → H ≤ 1 → xrad ≤ 43 / 70)) ∧
    -- 7. Strict ordering of exponents
    ((83 : ℚ) / 136 < 11 / 18 ∧ (11 : ℚ) / 18 < 43 / 70 ∧ (43 : ℚ) / 70 < 8 / 13 ∧
      (8 : ℚ) / 13 < 31 / 50 ∧ (31 : ℚ) / 50 < 5 / 8 ∧ (5 : ℚ) / 8 < 9 / 14 ∧ (9 : ℚ) / 14 < 17 / 26) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro xp xq xr xt xrad M0 W2 W3 Et Er
    exact ⟨by dsimp only [M0, W2, W3, Et, Er]; ring,
      fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W3, Et, Er] at *; linarith⟩
  · intro xp xq xr xK xrad K2 W3 B R4 H
    exact ⟨by dsimp only [K2, W3, B, R4, H]; ring,
      fun h1 h2 h3 h4 h5 hK ↦ by dsimp only [K2, W3, B, R4, H] at *; linarith⟩
  · intro xp xq xr xt xrad W2 W3 B T H
    exact ⟨by dsimp only [W2, W3, B, T, H]; ring,
      fun h1 h2 h3 h4 h5 ↦ by dsimp only [W2, W3, B, T, H] at *; linarith⟩
  · intro xp xq xr1 xr2 xt xrad W2 W3 A1 T Q H
    exact ⟨by dsimp only [W2, W3, A1, T, Q, H]; ring,
      fun h1 h2 h3 h4 h5 h6 ↦ by dsimp only [W2, W3, A1, T, Q, H] at *; linarith⟩
  · intro xp xq xr1 xr2 xt xrad W2 W3 R1 C Q H
    exact ⟨by dsimp only [W2, W3, R1, C, Q, H]; ring,
      fun h1 h2 h3 h4 h5 h6 ↦ by dsimp only [W2, W3, R1, C, Q, H] at *; linarith⟩
  · intro xp xq xr1 xr2 xt xw xrad W2 W3 R1 T W Q H
    exact ⟨by dsimp only [W2, W3, R1, T, W, Q, H]; ring,
      fun h1 h2 h3 h4 h5 h6 h7 ↦ by dsimp only [W2, W3, R1, T, W, Q, H] at *; linarith⟩

/-- **[Proposition — `8/13` Descartes Anti-Spoof Filter]**:
Evaluates our `8/13` bounds on Descartes' odd spoof `N = 22021 * 3003^2 = 198585576189`
with formal base product `F = 66129063` and true radical `rad(N) = 3480477`:
- Formal radical `F` violates `rad^13 < N^8` by a factor exceeding `10^11`: `10^11 * N^8 < F^13`;
- True radical `rad(N)` satisfies `rad(N)^13 < N^8` (`N^8 / rad(N)^13 ≈ 219,926.53 < 220,000`),
  but violates `2^21 * rad(N)^13 < N^8` by a factor exceeding `9`: `9 * N^8 < 2^21 * rad(N)^13`. -/
theorem descartesSpoof_eight_thirteenths_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (10 ^ 11 * N ^ 8 < F ^ 13) ∧
    (radical N = 3480477 ∧ (radical N) ^ 13 < N ^ 8 ∧
      N ^ 8 < 220000 * (radical N) ^ 13 ∧ 9 * N ^ 8 < 2 ^ 21 * (radical N) ^ 13) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_true_radical_eq_and_not_perfect.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have hF13 : 10 ^ 11 * N ^ 8 < F ^ 13 := by
    have hcore : 10 ^ 11 * a ^ 3 < b ^ 5 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 13 * b ^ 8 := by dsimp only [a, b]; positivity
    calc 10 ^ 11 * N ^ 8 = (a ^ 13 * b ^ 8) * (10 ^ 11 * a ^ 3) := by rw [hN]; ring
      _ < (a ^ 13 * b ^ 8) * b ^ 5 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 13 := by rw [hF]; ring
  have hR_pass : (radical N) ^ 13 < N ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 3480477 ^ 13 < (34805 * 10 ^ 2) ^ 13 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (34805 * 10 ^ 2) ^ 13 < (19858 * 10 ^ 7) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 34805 ^ 13 < 19858 ^ 8 * 10 ^ 30 := by norm_num
      calc 34805 ^ 13 * 10 ^ (2 * 13) < (19858 ^ 8 * 10 ^ 30) * 10 ^ 26 :=
            Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 19858 ^ 8 * 10 ^ (7 * 8) := by ring
    have h3 : (19858 * 10 ^ 7) ^ 8 < 198585576189 ^ 8 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  have h220k : N ^ 8 < 220000 * (radical N) ^ 13 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 8 < (198586 * 10 ^ 6) ^ 8 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (198586 * 10 ^ 6) ^ 8 < 220000 * (348047 * 10 ^ 1) ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 198586 ^ 8 * 10 ^ 35 < 220000 * 348047 ^ 13 := by norm_num
      calc 198586 ^ 8 * 10 ^ (6 * 8) = (198586 ^ 8 * 10 ^ 35) * 10 ^ 13 := by ring
        _ < (220000 * 348047 ^ 13) * 10 ^ 13 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 220000 * (348047 ^ 13 * 10 ^ (1 * 13)) := by ring
    have h3 : 220000 * (348047 * 10 ^ 1) ^ 13 < 220000 * 3480477 ^ 13 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h9_viol : 9 * N ^ 8 < 2 ^ 21 * (radical N) ^ 13 := by
    calc 9 * N ^ 8 < 9 * (220000 * (radical N) ^ 13) := Nat.mul_lt_mul_of_pos_left h220k (by decide)
      _ = 1980000 * (radical N) ^ 13 := by ring
      _ ≤ 2 ^ 21 * (radical N) ^ 13 := Nat.mul_le_mul_right _ (by norm_num)
  exact ⟨hF13, hradN, hR_pass, h220k, h9_viol⟩

end Strategy.Proofs
