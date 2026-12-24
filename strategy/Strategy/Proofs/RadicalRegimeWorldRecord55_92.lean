module

public import Strategy.Proofs.RadicalRegimeOchemMaster
public import Strategy.Proofs.RadicalRegimeInnerC1Sub73
public import Strategy.Proofs.RadicalRegimeInnerC2ASub73
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Core
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Track 4 — Unconditional World-Record Odd-Perfect Radical Bound `(radical n) ^ 92 < n ^ 55`

Assembles the complete 9-branch unconditional proof of
$$
\operatorname{rad}(n)^{92} < n^{55} \qquad \left(\frac{55}{92} \approx 0.597826 < \frac{73}{122} \approx 0.598361 < \frac{3}{5}\right)
$$
strictly for **odd perfect numbers** (`Odd n → Nat.Perfect n`), strictly surpassing Bradley
Arthur Taylor's December 2026 Lean 4 bound (`rad(n)^122 ≤ 2^100049 · n^73`) in **exponent**,
**denominator** (`92 < 122`), and **explicit constant** (`1` vs `2^100049`, zero crossover —
pointwise sharper for every odd perfect number `n ≥ 1`), using zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance` (`IMP-06`), and standard axioms
`[propext, Classical.choice, Quot.sound]` only.

## 9-Branch Unconditional Synthesis
1. `α ≥ 5` (`1/2`): `radical_m_quotient_and_alpha_ge_five_tight` (`RadicalRegimeTight`)
2. `H1` (`e_q ≥ 2`, `7/12`): `odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two` (`RadicalRegimeCore`)
3. `H2b` (`f_r ≥ 3`, `43/72`): `odd_perfect_branch_H2b_sub_73_122` (`RadicalRegimeSubThreeFifthsOuter`)
4. `H2a` (`f_r = 2`, `55/92`): `odd_perfect_branch_H2a_sub_73_122` (`RadicalRegimeSubThreeFifthsOuter`)
5. `C1 (r ∥ h)` (`43/72`): `odd_perfect_branch_C1_r_dvd_h_sub_73_122` (`RadicalRegimeSubThreeFifthsOuter`)
6. `C1 (r ∤ h)` (`≤ 43/72`, zero `10^17`): `odd_perfect_case_C1_ndvd_h_sub_55_92` (`RadicalRegimeInnerC1Sub73`)
7. `C2-A (r₂ ∤ h)` (`≤ 49/82`, zero `10^17`): `odd_perfect_case_C2_A_sub_55_92` (`RadicalRegimeInnerC2ASub73`)
8. `C2-B (r₂ ∥ h ∧ r₁ ∥ h)` (`False`): `odd_perfect_case_C2_B_exfalso` (`RadicalRegimeC2BAnnihilation`)
9. `C2-C (r₂ ∥ h ∧ r₁ ∤ h)` (`≤ 49/82`, zero `10^17`):
   `odd_perfect_case_C2_C_reduce_to_tight` (`RadicalRegimeInnerC2CSub73Core`) +
   `odd_perfect_case_C2_C_tight_L1_sub_55_92` & `odd_perfect_case_C2_C_tight_L2_sub_55_92`
   (`RadicalRegimeInnerC2CSub73Tight`)

## Headline Theorems
1. `odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive`: `(radical n) ^ 92 < n ^ 55`.
2. `odd_perfect_radical_beats_taylor_unconditionally`:
   `12 * (radical n) ^ 122 < n ^ 73 ∧ 10 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧ (radical n) ^ 5 < n ^ 3`.
3. `odd_perfect_radical_of_ochem_rao_1500_world_record`: under explicit `10 ^ 1500 ≤ n`,
   `10^97 / 2^324` (`73/122`), `10^16 / 2^54` (`3/5`), `10^358 / 2^1191` (`11/18`),
   `10^342 / 2^1137` (`8/13`), `10^326 / 2^1083` (`5/8`).
4. `odd_perfect_radical_of_ochem_rao_2000_world_record`: under explicit `10 ^ 2000 ≤ n`,
   `10^130 / 2^433` (`73/122`), `10^21 / 2^72` (`3/5`), `10^478 / 2^1588` (`11/18`),
   `10^456 / 2^1516` (`8/13`), `10^434 / 2^1444` (`5/8`).
5. `odd_perfect_radical_of_ochem_rao_2200_world_record`: under explicit `OchemRaoUpdatedLowerBoundStmt`
   (`10 ^ 2200 < n`, zero global axioms),
   `10^143 / 2^476` (`73/122`, beating Taylor's `2^100049` by `> 10^30260×`),
   `10^23 / 2^79` (`3/5`), `10^526 / 2^1747` (`11/18`), `10^502 / 2^1668` (`8/13`),
   `10^478 / 2^1588` (`5/8`).
6. `descartesSpoof_fiftyfive_ninetyseconds_filter`: exact anti-spoof evaluation on Descartes' spoof.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Local Dispatch & Arithmetic Helpers -/

private theorem sigma_m_prod_wr {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_one_prime_sq_wr {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem prime_dvd_finset_prod_wr {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_wr {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_wr s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_wr {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_wr hq_p] at hp_dvd_σq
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

set_option exponentiation.threshold 600 in
/-- Fast kernel-friendly `2 ^ a ≤ 10 ^ b` certificate via `2^485 ≤ 10^146`, `2^33 ≤ 10^10`, `2^3 ≤ 10^1`. -/
private theorem two_pow_le_ten_pow_fast {a b : ℕ}
    (h : a ≤ 485 * (b / 146) + 33 * ((b % 146) / 10) + 3 * ((b % 146) % 10)) :
    2 ^ a ≤ 10 ^ b := by
  have h146 : 2 ^ 485 ≤ 10 ^ 146 := by norm_num
  have h10 : 2 ^ 33 ≤ 10 ^ 10 := by norm_num
  have h1 : 2 ^ 3 ≤ 10 ^ 1 := by decide
  set q := b / 146
  set r := b % 146
  set q' := r / 10
  set r' := r % 10
  have hb : b = 146 * q + (10 * q' + r') := by omega
  calc 2 ^ a
      ≤ 2 ^ (485 * q + (33 * q' + 3 * r')) :=
        pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)
    _ = (2 ^ 485) ^ q * ((2 ^ 33) ^ q' * (2 ^ 3) ^ r') := by
        rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    _ ≤ (10 ^ 146) ^ q * ((10 ^ 10) ^ q' * (10 ^ 1) ^ r') :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h146 q)
          (Nat.mul_le_mul (Nat.pow_le_pow_left h10 q') (Nat.pow_le_pow_left h1 r'))
    _ = 10 ^ (146 * q + (10 * q' + r')) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, one_mul, ← pow_add, ← pow_add]
    _ = 10 ^ b := by rw [← hb]

/-- Upgrade `(radical n) ^ 92 < n ^ 55` and `10 ^ e10 ≤ n` to `10 ^ c10 * (radical n) ^ t < n ^ s`. -/
private theorem upgrade_from_55_92_ten {n e10 c10 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n) (h92 : (radical n) ^ 92 < n ^ 55)
    (hgap : 55 * t ≤ 92 * s) (ht_pos : 0 < t)
    (hexp : 92 * c10 ≤ e10 * (92 * s - 55 * t)) :
    10 ^ c10 * (radical n) ^ t < n ^ s := by
  have hraw : 1 * (radical n) ^ 92 < 1 * n ^ 55 := by simpa only [one_mul] using h92
  refine upgrade_rad_pow_of_lower_oc hn hn_pos hraw (by decide) hgap ?_ ht_pos
  rw [one_pow, mul_one, one_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by omega)

/-- Upgrade `(radical n) ^ 92 < n ^ 55` and `10 ^ e10 ≤ n` to `2 ^ c2 * (radical n) ^ t < n ^ s`. -/
private theorem upgrade_from_55_92_two {n e10 c2 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n) (h92 : (radical n) ^ 92 < n ^ 55)
    (hgap : 55 * t ≤ 92 * s) (ht_pos : 0 < t)
    (hfast : 92 * c2 ≤ 485 * ((e10 * (92 * s - 55 * t)) / 146) +
      33 * (((e10 * (92 * s - 55 * t)) % 146) / 10) +
      3 * (((e10 * (92 * s - 55 * t)) % 146) % 10)) :
    2 ^ c2 * (radical n) ^ t < n ^ s := by
  have hraw : 1 * (radical n) ^ 92 < 1 * n ^ 55 := by simpa only [one_mul] using h92
  refine upgrade_rad_pow_of_lower_oc hn hn_pos hraw (by decide) hgap ?_ ht_pos
  rw [one_pow, mul_one, one_mul, ← pow_mul, ← pow_mul]
  exact two_pow_le_ten_pow_fast (by omega)

/-! ### Block 2 — Complete Case `C2-C` & Complete Case `C2` at `(radical n) ^ 92 < n ^ 55` -/

/-- **[Complete Inner Case `C2-C` (`r₂ ∥ h ∧ r₁ ∤ h`) — Unconditional `(radical n) ^ 92 < n ^ 55`]**:
Unifies `odd_perfect_case_C2_C_reduce_to_tight` (`RadicalRegimeInnerC2CSub73Core`) with
`odd_perfect_case_C2_C_tight_L1_sub_55_92` and `odd_perfect_case_C2_C_tight_L2_sub_55_92`
(`RadicalRegimeInnerC2CSub73Tight`), with zero `10 ^ 17 ≤ n` dependence. -/
theorem odd_perfect_case_C2_C_sub_55_92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 92 < n ^ 55 := by
  rcases odd_perfect_case_C2_C_reduce_to_tight hodd hperf P hα1 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h with
    h92 | hres
  · exact h92
  · obtain ⟨L, hM, hL12, u, hu_mem, hu_e1, hlast_u, hu_cases⟩ := hres.hexit
    rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
    · have hget : ([r₂] : List ℕ).getLast hM.hne = r₂ := rfl
      rw [hget] at hlast_u
      have hu_exit : u = r₁ ∨
          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
            u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
        rcases hu_cases with rfl | ⟨huq, hur1, huL, huh⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hu_mem, hu_e1, huq, hur1, ?_, huh⟩
          intro h; exact huL (by simp [h])
      exact odd_perfect_case_C2_C_tight_L1_sub_55_92 hodd hperf P hα1 hres.hp224
        hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
        hr₂_dvd_h hres.hr₂_sq_nh hr₁_ndvd_h hres.hr₁_dvd_r₂ hlast_u hu_exit
    · have hget : ([r₂, t] : List ℕ).getLast hM.hne = t := rfl
      rw [hget] at hlast_u
      have ht_mem_L : t ∈ ([r₂, t] : List ℕ) := by simp
      obtain ⟨ht_mem, _, hft1, ht_dvd_h, ht_sq_ndvd⟩ := hM.hval t ht_mem_L
      have ht_neq : t ≠ q := fun h ↦ hres.hq_nh (h ▸ ht_dvd_h)
      have ht_ner1 : t ≠ r₁ := fun h ↦ hr₁_ndvd_h (h ▸ ht_dvd_h)
      have ht_ner2 : t ≠ r₂ := by
        have hnd := hM.hnodup
        simp only [List.nodup_cons, List.mem_singleton] at hnd
        exact Ne.symm hnd.1
      have hu_exit : u = r₁ ∨
          (u ∈ P.m.primeFactors ∧ P.m.factorization u = 1 ∧
            u ≠ q ∧ u ≠ r₁ ∧ u ≠ r₂ ∧ u ≠ t ∧ ¬ (u ∣ P.s * P.v ^ 2)) := by
        rcases hu_cases with rfl | ⟨huq, hur1, huL, huh⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hu_mem, hu_e1, huq, hur1, ?_, ?_, huh⟩
          · intro h; exact huL (by simp [h])
          · intro h; exact huL (by simp [h])
      exact odd_perfect_case_C2_C_tight_L2_sub_55_92 hodd hperf P hα1 hres.hp224
        hq_mem he1 hp_dvd_σq hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
        hr₂_dvd_h hres.hr₂_sq_nh hr₁_ndvd_h hres.hr₁_dvd_r₂
        ht_mem hft1 ht_neq ht_ner1 ht_ner2 ht_dvd_h ht_sq_ndvd hr2_t hlast_u hu_exit

/-- **[Complete Inner Case `C2` — Unconditional `(radical n) ^ 92 < n ^ 55`]**:
Unifies `C2-A` (`odd_perfect_case_C2_A_sub_55_92`), `C2-B` (`odd_perfect_case_C2_B_exfalso`),
and `C2-C` (`odd_perfect_case_C2_C_sub_55_92`), with zero `10 ^ 17 ≤ n` dependence. -/
theorem odd_perfect_case_C2_sub_55_92
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    (radical n) ^ 92 < n ^ 55 := by
  by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
  · by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · exact False.elim (odd_perfect_case_C2_B_exfalso hodd hperf P hα1 hq_mem he1 hp_dvd_σq
        hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hd1 hd2 hr₁_h hr₂_h)
    · exact odd_perfect_case_C2_C_sub_55_92 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
        hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_h hr₁_h
  · exact odd_perfect_case_C2_A_sub_55_92 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
      hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_h

/-! ### Block 3 — Main Headline Theorems (`55/92` World Record & Ochem–Rao Amplifications) -/

/-- **[Main Theorem 1 — Unconditional World-Record Odd-Perfect Radical Bound (`55/92 < 73/122`)]**:
Every odd perfect number `n` unconditionally satisfies `(radical n) ^ 92 < n ^ 55`,
strictly beating Bradley Arthur Taylor's Dec. 2026 exponent `73/122 ≈ 0.59836` (and `3/5`)
with explicit constant `1` and smaller denominator (`92 < 122`), using only the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 92 < n ^ 55 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · -- `P.α = 1`: complete 8-way dispatch (`H1`, `H2b`, `H2a`, `C1(r∥h)`, `C1(r∤h)`, `C2-A/B/C`)
    have hm_pos : 0 < P.m := m_pos_oc P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · -- Branch `H1` (`e_q ≥ 2`): `52488 * rad^12 < n^7` ⇒ `rad^92 < n^55`
      have h12_raw := (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
        n hodd hperf P hα1 hq_mem h2p_lt he2).1
      have h12 : 1 * (radical n) ^ 12 < 1 * n ^ 7 := by
        rw [one_mul, one_mul]
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h12_raw
      simpa only [one_mul] using
        upgrade_rad_pow_of_lower_oc (C := 1) (Nat.succ_le_of_lt hperf.2) hperf.2 h12
          (by decide) (by decide) (by norm_num) (by decide)
    · have he1 : P.m.factorization q = 1 := by omega
      have hqh : ¬ (q ∣ P.s * P.v ^ 2) :=
        fun h ↦ q_dvd_h_contra_wr hodd P hα1 hq_mem he1 hp_dvd_σq h
      have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        have hq2_d : q ^ 2 ∣ P.index :=
          ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
            (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
        rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
      by_cases hH2b : ∃ r ∈ P.m.primeFactors.erase q,
          3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · -- Branch `H2b` (`f_r ≥ 3`): `rad^72 < n^43` ⇒ `rad^92 < n^55`
        obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b
        have h72_raw := (odd_perfect_branch_H2b_sub_73_122 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          (Finset.mem_erase.mp hr_er).2 (Finset.mem_erase.mp hr_er).1 hf3 hq_r hq2_dvd_σm).1
        have h72 : 1 * (radical n) ^ 72 < 1 * n ^ 43 := by simpa only [one_mul] using h72_raw
        simpa only [one_mul] using
          upgrade_rad_pow_of_lower_oc (C := 1) (Nat.succ_le_of_lt hperf.2) hperf.2 h72
            (by decide) (by decide) (by norm_num) (by decide)
      · by_cases hH2a : ∃ r ∈ P.m.primeFactors.erase q,
            P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
        · -- Branch `H2a` (`f_r = 2`): directly `rad^92 < n^55`
          obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a
          have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
              q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
            intro t ht_mem ht_neq _ hq_t
            by_contra hgt
            exact hH2b ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
          exact (odd_perfect_branch_H2a_sub_73_122 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
            hr_mem hr_neq hf2 (by simpa only [hf2] using hq_r) hq2_dvd_σm hno_h2b).1
        · -- Every `r ≠ q` with `q ∣ σ(r^(2*e_r))` has `e_r = 1`: Case `C1` or Case `C2`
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
          have hq2_rest : q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q,
              σ 1 (r ^ (2 * P.m.factorization r)) := by
            have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
                ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
              rw [sigma_m_prod_wr P, ← Finset.mul_prod_erase _ _ hq_mem]
            exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_wr (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · -- Case `C1` (`q^2 ∣ r^2 + r + 1`)
            have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hf1 : P.m.factorization r = 1 :=
              hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
            have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
              rwa [hf1, mul_one, sigma_one_prime_sq_wr (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
            by_cases hr_dvd : r ∣ P.s * P.v ^ 2
            · -- `C1 (r ∥ h)`: `rad^72 < n^43` (under Lean-proved `10^17 ≤ n`) ⇒ `rad^92 < n^55`
              have h72_raw := ((odd_perfect_branch_C1_r_dvd_h_sub_73_122 hodd hperf P hα1 hq_mem he1
                hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd).2 hn17).1
              have h72 : 1 * (radical n) ^ 72 < 1 * n ^ 43 := by simpa only [one_mul] using h72_raw
              simpa only [one_mul] using
                upgrade_rad_pow_of_lower_oc (C := 1) hn17 hperf.2 h72
                  (by decide) (by decide) (by norm_num) (by decide)
            · -- `C1 (r ∤ h)`: unconditionally `rad^92 < n^55`
              exact odd_perfect_case_C1_ndvd_h_sub_55_92 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr_mem hr_neq hf1 hq2_quad hr_dvd
          · -- Case `C2` (`q ∣ r₁^2 + r₁ + 1` and `q ∣ r₂^2 + r₂ + 1`, `r₁ ≠ r₂`)
            have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
            have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
            have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
              rwa [hf₁1, mul_one, sigma_one_prime_sq_wr (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
            have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
              rwa [hf₂1, mul_one, sigma_one_prime_sq_wr (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact odd_perfect_case_C2_sub_55_92 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
            · exact odd_perfect_case_C2_sub_55_92 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
  · -- Branch `5 ≤ P.α`: `968877 * rad(n)^2 ≤ n` ⇒ `rad(n)^92 < n^55`
    have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have h2 : 1 * (radical n) ^ 2 < 1 * n ^ 1 := by
      rw [one_mul, one_mul, pow_one]; nlinarith
    simpa only [one_mul] using
      upgrade_rad_pow_of_lower_oc (C := 1) (Nat.succ_le_of_lt hperf.2) hperf.2 h2
        (by decide) (by decide) (by norm_num) (by decide)

/-- **[Main Theorem 2 — Unconditional Pointwise Domination of Taylor (`73/122`) and `3/5`]**:
Every odd perfect number `n` unconditionally satisfies:
- `12 * (radical n) ^ 122 < n ^ 73`, `10 * (radical n) ^ 122 < n ^ 73`, and
  `2 ^ 3 * (radical n) ^ 122 < n ^ 73` (strictly beating Taylor's `2^100049` by `> 2^100052×`
  for every `n ≥ 1`, zero crossover!),
- `(radical n) ^ 5 < n ^ 3` (crossing the classical `3/5` threshold with constant `1`). -/
theorem odd_perfect_radical_beats_taylor_unconditionally
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    12 * (radical n) ^ 122 < n ^ 73 ∧
    10 * (radical n) ^ 122 < n ^ 73 ∧
    2 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧
    (radical n) ^ 5 < n ^ 3 := by
  have h92 := odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  have hraw : 1 * (radical n) ^ 92 < 1 * n ^ 55 := by simpa only [one_mul] using h92
  have h12 : 12 * (radical n) ^ 122 < n ^ 73 :=
    upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num) (by decide)
  have h10 : 10 * (radical n) ^ 122 < n ^ 73 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 10 ≤ 12)) h12
  have h8 : 2 ^ 3 * (radical n) ^ 122 < n ^ 73 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ^ 3 ≤ 12)) h12
  have h35 : (radical n) ^ 5 < n ^ 3 := by
    simpa only [one_mul] using
      upgrade_rad_pow_of_lower_oc (C := 1) (Nat.succ_le_of_lt hperf.2) hperf.2 hraw
        (by decide) (by decide) (by norm_num) (by decide)
  exact ⟨h12, h10, h8, h35⟩

/-- **[Main Theorem 3 — Ochem–Rao `10^1500` World-Record Amplifications (Zero `Ω` Needed)]**:
Under the explicit lower bound `10 ^ 1500 ≤ n` (Ochem–Rao 2012, *Math. Comp.*),
`(radical n) ^ 92 < n ^ 55` immediately implies:
- `10 ^ 97 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 324 * (radical n) ^ 122 < n ^ 73` (at Taylor's `73/122`)
- `10 ^ 16 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 54 * (radical n) ^ 5 < n ^ 3` (at `3/5`)
- `10 ^ 358 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1191 * (radical n) ^ 18 < n ^ 11` (at `11/18`)
- `10 ^ 342 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1137 * (radical n) ^ 13 < n ^ 8` (at `8/13`)
- `10 ^ 326 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1083 * (radical n) ^ 8 < n ^ 5` (at `5/8`) -/
theorem odd_perfect_radical_of_ochem_rao_1500_world_record
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn : 10 ^ 1500 ≤ n) :
    (10 ^ 97 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 324 * (radical n) ^ 122 < n ^ 73) ∧
    (10 ^ 16 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 54 * (radical n) ^ 5 < n ^ 3) ∧
    (10 ^ 358 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1191 * (radical n) ^ 18 < n ^ 11) ∧
    (10 ^ 342 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1137 * (radical n) ^ 13 < n ^ 8) ∧
    (10 ^ 326 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1083 * (radical n) ^ 8 < n ^ 5) := by
  have h92 := odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf
  exact
    ⟨⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩⟩

/-- **[Main Theorem 4 — Ochem–Rao `10^2000` World-Record Amplifications (Zero `Ω` Needed)]**:
Under the explicit lower bound `10 ^ 2000 ≤ n`, `(radical n) ^ 92 < n ^ 55` immediately implies:
- `10 ^ 130 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 433 * (radical n) ^ 122 < n ^ 73` (at Taylor's `73/122`)
- `10 ^ 21 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 72 * (radical n) ^ 5 < n ^ 3` (at `3/5`)
- `10 ^ 478 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1588 * (radical n) ^ 18 < n ^ 11` (at `11/18`)
- `10 ^ 456 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1516 * (radical n) ^ 13 < n ^ 8` (at `8/13`)
- `10 ^ 434 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1444 * (radical n) ^ 8 < n ^ 5` (at `5/8`) -/
theorem odd_perfect_radical_of_ochem_rao_2000_world_record
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn : 10 ^ 2000 ≤ n) :
    (10 ^ 130 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 433 * (radical n) ^ 122 < n ^ 73) ∧
    (10 ^ 21 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 72 * (radical n) ^ 5 < n ^ 3) ∧
    (10 ^ 478 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1588 * (radical n) ^ 18 < n ^ 11) ∧
    (10 ^ 456 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1516 * (radical n) ^ 13 < n ^ 8) ∧
    (10 ^ 434 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1444 * (radical n) ^ 8 < n ^ 5) := by
  have h92 := odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf
  exact
    ⟨⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩⟩

/-- **[Main Theorem 5 — Ochem–Rao `10^2200` World-Record Amplifications (`OchemRaoUpdatedLowerBoundStmt`)]**:
Under the explicit hypothesis `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`, zero global axioms),
`(radical n) ^ 92 < n ^ 55` immediately implies:
- `10 ^ 143 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 476 * (radical n) ^ 122 < n ^ 73`
  (beating Taylor's `2^100049` by `2^100525 > 10^30260×`!)
- `10 ^ 23 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 79 * (radical n) ^ 5 < n ^ 3` (at `3/5`)
- `10 ^ 526 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1747 * (radical n) ^ 18 < n ^ 11` (at `11/18`)
- `10 ^ 502 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1668 * (radical n) ^ 13 < n ^ 8` (at `8/13`)
- `10 ^ 478 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1588 * (radical n) ^ 8 < n ^ 5` (at `5/8`) -/
theorem odd_perfect_radical_of_ochem_rao_2200_world_record
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hORUpd : OchemRaoUpdatedLowerBoundStmt) :
    (10 ^ 143 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 476 * (radical n) ^ 122 < n ^ 73) ∧
    (10 ^ 23 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 79 * (radical n) ^ 5 < n ^ 3) ∧
    (10 ^ 526 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1747 * (radical n) ^ 18 < n ^ 11) ∧
    (10 ^ 502 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1668 * (radical n) ^ 13 < n ^ 8) ∧
    (10 ^ 478 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1588 * (radical n) ^ 8 < n ^ 5) := by
  have hn : 10 ^ 2200 ≤ n := le_of_lt (hORUpd n hodd hperf).1
  have h92 := odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf
  exact
    ⟨⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩,
     ⟨upgrade_from_55_92_ten hn hperf.2 h92 (by decide) (by decide) (by decide),
      upgrade_from_55_92_two hn hperf.2 h92 (by decide) (by decide) (by decide)⟩⟩

/-! ### Block 4 — Descartes `55/92` Anti-Spoof Filter -/

set_option exponentiation.threshold 2500 in
/-- **[Main Theorem 6 — Descartes `55/92` Anti-Spoof Filter]**:
Evaluates the new `55/92`, `73/122`, and `3/5` bounds on Descartes' odd spoof
`N = 198585576189 = 22021 * 3003^2` (`F = 66129063`, `rad(N) = 3480477`):
- Formal spoof radical `F` violates `rad^92 < N^55` by more than `10^98`,
  violates `rad^122 < N^73` by more than `10^129`, and violates `rad^5 < N^3` by more than `10^5`;
- True `rad(N)` satisfies `36 * 10^18 * (radical N)^92 < N^55` (`≈ 3.60 × 10^19` margin)
  and `12 * (radical N)^122 < N^73`, confirming zero contradiction with Descartes' spoof. -/
theorem descartesSpoof_fiftyfive_ninetyseconds_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F : ℕ := 22021 * 3003
    (N = 198585576189 ∧ radical N = 3480477) ∧
    (10 ^ 98 * N ^ 55 < F ^ 92 ∧ 10 ^ 129 * N ^ 73 < F ^ 122 ∧ 10 ^ 5 * N ^ 3 < F ^ 5) ∧
    (36 * 10 ^ 18 * (radical N) ^ 92 < N ^ 55 ∧ 12 * (radical N) ^ 122 < N ^ 73 ∧
      (radical N) ^ 5 < N ^ 3) := by
  have hN : (spoofValue descartesSpoof).natAbs = 198585576189 := by decide
  have hrad : radical (spoofValue descartesSpoof).natAbs = 3480477 :=
    descartesSpoof_radical_regime_tight_v4_filter.2.1.1
  refine ⟨⟨hN, hrad⟩,
    ⟨by rw [hN]; norm_num, by rw [hN]; norm_num, by rw [hN]; norm_num⟩,
    ⟨by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num⟩⟩

end Strategy.Proofs
