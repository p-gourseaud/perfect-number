module

public import Strategy.Proofs.RadicalRegimeSubThreeFifthsOuter
public import Strategy.Proofs.RadicalRegimeInnerC1
public import Strategy.Proofs.RadicalRegimeInnerC2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Track 4 — Unconditional `11/18` Radical Bound & Ochem–Rao Amplifications for Odd Perfect Numbers

Master assembly unifying:
- `RadicalRegimeOchemCore` (Free-`K` linear-`Ω` bridge, `K^A`-preserving conversion,
  universal `σ(v₁²) < p/(s₁h₂)`, Lemma `Aa`, and Lemma `A2` `t^2 ∤ h` with zero exceptions),
- `RadicalRegimeSubThreeFifthsOuter` (all 4 outer branches `α ≥ 5`, `H1`, `H2b`, `H2a`,
  `C1 (r ∥ h)` proved strictly below Taylor's `73/122` with explicit constants),
- `RadicalRegimeInnerC1` (`C1 (r ∤ h)` at `11/18` with full `K^18` conservation),
- `RadicalRegimeInnerC2` (`C2` at `11/18` via the Maximal `Φ₃`-Chain Theorem with `K^18`/`K^10`
  conservation).

Headline theorems (strictly for **odd perfect numbers**, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`odd_perfect_radical_pow_eighteen_lt_pow_eleven`**: `(radical n) ^ 18 < n ^ 11`
   (`11/18 ≈ 0.61111 < 8/13 < 5/8`), proved with ZERO dependence on `10^17 ≤ n`.
2. **`odd_perfect_radical_pow_eighteen_tight`**:
   `10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11` (unconditional,
   beating Taylor's Dec. 2026 `73/122` bound up to `n < 10 ^ 19409.94`).
3. **`odd_perfect_radical_pow_thirteen_ochem_blast`**:
   `2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8`
   (unconditional **512×** improvement over `2^21`).
4. **`odd_perfect_radical_pow_eight_ochem_blast`**:
   `2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5`
   (unconditional **4×** improvement over `2^21` and **2.67×** over `3,000,000`).
5. **`odd_perfect_radical_of_ochem_rao_1500_only`** (explicit `10^1500 ≤ n`):
   `10 ^ 91 * rad^13 < n^8 ∧ 2 ^ 303 * rad^13 < n^8 ∧ 10 ^ 171 * rad^8 < n^5 ∧ 2 ^ 569 * rad^8 < n^5`.
6. **`odd_perfect_radical_of_ochem_rao_2012_2014`** (explicit `OchemRaoLowerBoundStmt` +
   `OchemRao2014OmegaLinearStmt`, *Math. Comp.* 2012 & 2014a, zero `axiom`):
   - `10 ^ 127 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 422 * (radical n) ^ 18 < n ^ 11`
   - `10 ^ 175 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 582 * (radical n) ^ 13 < n ^ 8`
   - `10 ^ 223 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 741 * (radical n) ^ 8 < n ^ 5`
7. **`odd_perfect_radical_of_ochem_rao_updated`** (explicit `OchemRaoUpdatedLowerBoundStmt`,
   `10^2200` and `Ω ≥ 2ω + 55`, zero `axiom`):
   - `10 ^ 136 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 454 * (radical n) ^ 18 < n ^ 11`
   - `10 ^ 221 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 734 * (radical n) ^ 13 < n ^ 8`
   - `10 ^ 305 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1014 * (radical n) ^ 8 < n ^ 5`
8. **`descartesSpoof_eleven_eighteenths_filter`**: exact Descartes anti-spoof verification.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Local Dispatch & Arithmetic Conversion Helpers -/

private theorem n_ge_five_mul_6435_sq_om {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 5 * 6435 ^ 2 ≤ n := by
  have hm := m_ge_6435 n hodd hperf P
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_le : P.p ≤ P.p ^ P.α := by
    simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
  calc 5 * 6435 ^ 2 ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm 2)
    _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hp_le
    _ = n := P.hn_eq.symm

private theorem sigma_m_prod_om {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_one_prime_sq_om {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem prime_dvd_finset_prod_om {α : Type*} (s : Finset α) (f : α → ℕ)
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

private theorem prime_sq_dvd_finset_prod_om {α : Type*} (s : Finset α) (f : α → ℕ)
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
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_om s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem q_dvd_h_contra_om {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_om hq_p] at hp_dvd_σq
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

private theorem upgrade_rad_pow_one_oc
    {n a b s t C_raw D_raw N₀ : ℕ}
    (hn : N₀ ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a)
    (hD_pos : 0 < D_raw) (hgap : a * t ≤ b * s)
    (hconst : D_raw ^ t ≤ C_raw ^ t * N₀ ^ (b * s - a * t))
    (ht_pos : 0 < t := by decide) :
    (radical n) ^ t < n ^ s := by
  simpa only [one_mul] using
    upgrade_rad_pow_of_lower_oc (C := 1) hn hn_pos hraw hD_pos hgap
      (by simpa only [one_pow, one_mul] using hconst) ht_pos

/-- Zero-`10^17` proof of Branch `H1` (`α = 1`, `e_q ≥ 2`): proves `(radical n) ^ 12 < n ^ 7`
using only `m ≥ 6435` (zero transitive reference to `no_odd_perfect_below_10_pow_17`) AND
`10 ^ 17 ≤ n → 52488 * (radical n) ^ 12 < n ^ 7`. -/
private theorem h1_rad12_lt_n7_om {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q)) (he2 : 2 ≤ P.m.factorization q) :
    (radical n) ^ 12 < n ^ 7 ∧ (10 ^ 17 ≤ n → 52488 * (radical n) ^ 12 < n ^ 7) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self P.p P.m.primeFactors
  have hp3 : P.p ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hp_mem
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hK_eq : (P.m / radical P.m) * radical n = P.p * P.m := K_mul_rad_eq_p_mul_m_oc P
  set K : ℕ := P.m / radical P.m
  obtain ⟨hrad_m_dvd, hrad_m_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_m_dvd
  have hK_pos : 0 < K := by
    by_contra h0; have hz : K = 0 := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at hKm_eq; omega
  have hK_odd : Odd K := by
    have hK_dvd_n : K ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hKm_eq.symm⟩ (by decide)) _
    exact odd_of_dvd_odd_oc hodd hK_dvd_n
  have hK_fact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = K.factorization r + 1 := by
    intro r hr
    have hrad_f : (radical P.m).factorization r = 1 := by
      unfold radical
      rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
      have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
          ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq]; simp [hr]
    rw [← hKm_eq, Nat.factorization_mul hK_pos.ne' hrad_m_pos.ne', add_apply, hrad_f]
  have hK_not_prime : ∀ r : ℕ, r.Prime → K ≠ r := by
    intro r hr heq
    have hr_mem : r ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, heq ▸ ⟨radical P.m, hKm_eq.symm⟩, hm_pos.ne'⟩
    have hr_e : P.m.factorization r = 2 := by rw [hK_fact r hr_mem, heq, hr.factorization_self]
    have hrest : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := by
      intro s hs hsr
      have hks : K.factorization s = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]; right; left
        intro hdvd; exact hsr ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hs) hr).mp hdvd)
      rw [hK_fact s hs, hks, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hr_mem hr_e hrest
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have hq_dvd_K : q ∣ K := by
      have hfq : K.factorization q = 1 := by have := hK_fact q hq_mem; omega
      exact (hq_p.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
    obtain ⟨u, hu⟩ := hq_dvd_K
    have hu_odd : Odd u := odd_of_dvd_odd_oc hK_odd ⟨q, by rw [hu, mul_comm]⟩
    have hu3 : 3 ≤ u := by
      have hu_ne0 : u ≠ 0 := fun h ↦ by simp [h] at hu; omega
      have hu_ne1 : u ≠ 1 := fun h ↦ hK_not_prime q hq_p (by rw [hu, h, mul_one])
      have := Nat.odd_iff.mp hu_odd; omega
    have h3q : 3 * q * radical n ≤ P.p * P.m := by
      calc 3 * q * radical n ≤ u * q * radical n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hu3)
        _ = K * radical n := by rw [hu]; ring
        _ = P.p * P.m := hK_eq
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
    have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 3) ?_
      calc 3 * (52488 * (radical n) ^ 12) = (54 * (radical n) ^ 4) ^ 3 := by ring
        _ < (P.p * n ^ 2) ^ 3 := Nat.pow_lt_pow_left h54 (by decide)
        _ = P.p ^ 3 * n ^ 6 := by ring
        _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
        _ = 3 * n ^ 7 := by ring
    exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h52488, fun _ ↦ h52488⟩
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
      have h18 : 11337408 * (radical n) ^ 18 < 1 * n ^ 10 := by
        rw [one_mul]
        refine Nat.lt_of_mul_lt_mul_left (a := 3) ?_
        calc 3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
          _ < (P.p * n ^ 3) ^ 3 := Nat.pow_lt_pow_left h324 (by decide)
          _ = P.p ^ 3 * n ^ 9 := by ring
          _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
          _ = 3 * n ^ 10 := by ring
      exact ⟨upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 h18 (by decide) (by decide) (by norm_num),
        fun hn17 ↦ upgrade_rad_pow_of_lower_oc hn17 hperf.2 h18 (by decide) (by decide) (by norm_num)⟩
    · have he4 : 4 ≤ e := by omega
      have hq_dvd_K : q ^ (e - 1) ∣ K := by
        have hfq : K.factorization q = e - 1 := by have := hK_fact q hq_mem; omega
        rw [← hfq]; exact Nat.ordProj_dvd K q
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        calc q ^ (e - 1) * radical n ≤ K * radical n :=
              Nat.mul_le_mul_right _ (Nat.le_of_dvd hK_pos hq_dvd_K)
          _ = P.p * P.m := hK_eq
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
      have hn_ge : 5 * 6435 ^ 2 ≤ n := n_ge_five_mul_6435_sq_om hodd hperf P
      exact ⟨upgrade_rad_pow_one_oc hn_ge hperf.2 h24 (by decide) (by decide) (by norm_num),
        fun hn17 ↦ upgrade_rad_pow_of_lower_oc hn17 hperf.2 h24 (by decide) (by decide) (by norm_num)⟩

/-- Master structural dichotomy for any odd perfect number `n` with `P.α = 1`:
either `n` lies in one of the outer branches (`rad^92 < n^55` under `10^17`, and `rad^18 < n^11`
plus all 6 unconditional `10^17` bounds), OR `n` lies in the `K`-conserving inner core
(`C1(r∤h)` or `C2`). -/
private theorem alpha_one_structural_dichotomy_om
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    ((radical n) ^ 18 < n ^ 11 ∧
      (10 ^ 17 ≤ n →
        (radical n) ^ 92 < n ^ 55 ∧
        10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
        2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
        2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
        10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
        2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
        8000000 * (radical n) ^ 8 < n ^ 5)) ∨
    ((P.m / radical P.m) ^ 2 * (radical n) ^ 2 ≤ 97 * n) ∨
    ((P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11) ∨
    (1675 * (P.m / radical P.m) ^ 10 * (radical n) ^ 18 < n ^ 11) ∨
    (10 ^ 18 * (radical n) ^ 32 < n ^ 19) ∨
    (2 * 10 ^ 37 * (radical n) ^ 92 < n ^ 55) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  by_cases he2 : 2 ≤ P.m.factorization q
  · -- Branch H1 (`e_q ≥ 2`): `rad^12 < n^7` (zero `10^17`) and `52488 * rad^12 < n^7` (under `10^17`)
    left
    have h12_both := h1_rad12_lt_n7_om hodd hperf P hα1 hq_mem h2p_lt he2
    have h12_0 : 1 * (radical n) ^ 12 < 1 * n ^ 7 := by simpa only [one_mul] using h12_both.1
    refine ⟨upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 h12_0 (by decide) (by decide) (by norm_num),
      fun hn17 ↦ ?_⟩
    have h12 : 52488 * (radical n) ^ 12 < 1 * n ^ 7 := by simpa only [one_mul] using h12_both.2 hn17
    exact ⟨upgrade_rad_pow_one_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 h12 (by decide) (by decide) (by norm_num)⟩
  · have he1 : P.m.factorization q = 1 := by omega
    have hqh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_om hodd P hα1 hq_mem he1 hp_dvd_σq h
    have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
      have hq2_d : q ^ 2 ∣ P.index :=
        ((hq_p.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
          (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
      rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
    by_cases hH2b : ∃ r ∈ P.m.primeFactors.erase q,
        3 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
    · -- Branch H2b (`f ≥ 3`): `rad^72 < n^43` (43/72 < 55/92!)
      obtain ⟨r, hr_er, hf3, hq_r⟩ := hH2b
      have hres := odd_perfect_branch_H2b_sub_73_122 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
        (Finset.mem_erase.mp hr_er).2 (Finset.mem_erase.mp hr_er).1 hf3 hq_r hq2_dvd_σm
      left
      have h72 : 1 * (radical n) ^ 72 < 1 * n ^ 43 := by simpa only [one_mul] using hres.1
      refine ⟨hres.2.1, fun hn17 ↦ ?_⟩
      have h6 := hres.2.2 hn17
      exact ⟨upgrade_rad_pow_one_oc hn17 hperf.2 h72 (by decide) (by decide) (by norm_num),
        h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    · by_cases hH2a : ∃ r ∈ P.m.primeFactors.erase q,
          P.m.factorization r = 2 ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r))
      · -- Branch H2a (`f = 2`): `rad^92 < n^55`!
        obtain ⟨r, hr_er, hf2, hq_r⟩ := hH2a
        have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
        have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
        have hno_h2b : ∀ t ∈ P.m.primeFactors, t ≠ q → t ≠ r →
            q ∣ σ 1 (t ^ (2 * P.m.factorization t)) → P.m.factorization t ≤ 2 := by
          intro t ht_mem ht_neq _ hq_t
          by_contra hgt
          exact hH2b ⟨t, Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩, by omega, hq_t⟩
        have hres := odd_perfect_branch_H2a_sub_73_122 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
          hr_mem hr_neq hf2 (by simpa only [hf2] using hq_r) hq2_dvd_σm hno_h2b
        left
        refine ⟨hres.2.1, fun hn17 ↦ ?_⟩
        have h6 := hres.2.2 hn17
        exact ⟨hres.1, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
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
            rw [sigma_m_prod_om P, ← Finset.mul_prod_erase _ _ hq_mem]
          exact ((coprime_prime_sigma_one_prime_pow hq_p _).pow_left 2).dvd_of_dvd_mul_left
            (hσm_split ▸ hq2_dvd_σm)
        rcases prime_sq_dvd_finset_prod_om (P.m.primeFactors.erase q)
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_p hq2_rest with
          ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
        · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hf1 : P.m.factorization r = 1 :=
            hall1_q r hr_er (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
          have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
            rwa [hf1, mul_one, sigma_one_prime_sq_om (Nat.prime_of_mem_primeFactors hr_mem)] at hq2_r
          by_cases hr_dvd : r ∣ P.s * P.v ^ 2
          · -- Branch C1 (r ∥ h): `rad^72 < n^43` (under `10^17`)!
            left
            have hres := odd_perfect_branch_C1_r_dvd_h_sub_73_122 hodd hperf P hα1 hq_mem he1
              hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd
            refine ⟨hres.1, fun hn17 ↦ ?_⟩
            have h7 := hres.2 hn17
            have h72 : 1 * (radical n) ^ 72 < 1 * n ^ 43 := by simpa only [one_mul] using h7.1
            exact ⟨upgrade_rad_pow_one_oc hn17 hperf.2 h72 (by decide) (by decide) (by norm_num),
              h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2⟩
          · -- Branch C1 (r ∤ h): `K^18` inner core!
            rcases odd_perfect_case_C1_ndvd_h_eleven_eighteenths hodd hperf P hα1 hq_mem he1
              hp_dvd_σq hr_mem hr_neq hf1 hq2_quad hr_dvd with h97 | h39 | h32
            · exact Or.inr (Or.inl h97)
            · refine Or.inr (Or.inr (Or.inl ?_))
              calc (P.m / radical P.m) ^ 18 * (radical n) ^ 18
                  ≤ 39 * ((P.m / radical P.m) ^ 18 * (radical n) ^ 18) :=
                    Nat.le_mul_of_pos_left _ (by decide)
                _ = 39 * (P.m / radical P.m) ^ 18 * (radical n) ^ 18 := by ring
                _ < n ^ 11 := h39
                _ ≤ 511 * n ^ 11 := Nat.le_mul_of_pos_left _ (by decide)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
        · -- Branch C2: `K^18` / `K^10` / `2*10^37 * rad^92 < n^55` inner core!
          have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
          have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
          have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
          have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
          have hf₁1 : P.m.factorization r₁ = 1 := hall1_q r₁ hr₁_er hq_r₁
          have hf₂1 : P.m.factorization r₂ = 1 := hall1_q r₂ hr₂_er hq_r₂
          have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
            rwa [hf₁1, mul_one, sigma_one_prime_sq_om (Nat.prime_of_mem_primeFactors hr₁_mem)] at hq_r₁
          have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
            rwa [hf₂1, mul_one, sigma_one_prime_sq_om (Nat.prime_of_mem_primeFactors hr₂_mem)] at hq_r₂
          have hc2 :
              ((P.m / radical P.m) ^ 2 * (radical n) ^ 2 ≤ 97 * n) ∨
              ((P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11) ∨
              (1675 * (P.m / radical P.m) ^ 10 * (radical n) ^ 18 < n ^ 11) ∨
              (2 * 10 ^ 37 * (radical n) ^ 92 < n ^ 55) := by
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · exact odd_perfect_case_C2_eleven_eighteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
            · exact odd_perfect_case_C2_eleven_eighteenths hodd hperf P hα1 hq_mem he1 hp_dvd_σq
                hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
          rcases hc2 with h97 | h511 | h1675 | h92
          · exact Or.inr (Or.inl h97)
          · exact Or.inr (Or.inr (Or.inl h511))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1675)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h92))))

/-! ### Block 2 — Unconditional `11/18` & Upgraded `8/13`, `5/8` Main Theorems (ZERO External Hypotheses) -/

/-- **[Main Theorem 1 — Elementary `11/18` Radical Bound (ZERO `10^17`, ZERO Pocklington)]**:
Every odd perfect number `n` unconditionally satisfies
`(radical n) ^ 18 < n ^ 11` (`11/18 = 0.61111... < 8/13 < 5/8`),
proved without invoking `no_odd_perfect_below_10_pow_17`. -/
theorem odd_perfect_radical_pow_eighteen_lt_pow_eleven
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 18 < n ^ 11 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hK15 : 15 ≤ P.m / radical P.m := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).1
    rcases alpha_one_structural_dichotomy_om hodd hperf P hα1 with
      hOut | h97 | h511 | h1675 | h32 | h92
    · exact hOut.1
    · have h2 : 225 * (radical n) ^ 2 < 98 * n ^ 1 := by
        rw [pow_one]
        have hK2 : 225 ≤ (P.m / radical P.m) ^ 2 := by nlinarith
        have h1 : 225 * (radical n) ^ 2 ≤ 97 * n :=
          le_trans (Nat.mul_le_mul_right _ hK2) h97
        have := hperf.2; omega
      exact upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 h2
        (by decide) (by decide) (by norm_num)
    · have h15_18 : 511 ≤ (P.m / radical P.m) ^ 18 := by
        calc 511 ≤ 15 ^ 18 := by norm_num
          _ ≤ (P.m / radical P.m) ^ 18 := Nat.pow_le_pow_left hK15 18
      have hmul : 511 * (radical n) ^ 18 < 511 * n ^ 11 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ h15_18) h511
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have hK10_ge : 1 ≤ 1675 * (P.m / radical P.m) ^ 10 := by
        have : 1 ≤ (P.m / radical P.m) ^ 10 := Nat.one_le_pow 10 _ (by omega)
        omega
      exact lt_of_le_of_lt (by simpa only [one_mul] using Nat.mul_le_mul_right ((radical n) ^ 18) hK10_ge) h1675
    · have h32' : 10 ^ 18 * (radical n) ^ 32 < 1 * n ^ 19 := by simpa only [one_mul] using h32
      exact upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 h32'
        (by decide) (by decide) (by norm_num)
    · have h92' : (2 * 10 ^ 37) * (radical n) ^ 92 < 1 * n ^ 55 := by simpa only [one_mul] using h92
      exact upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 h92'
        (by decide) (by decide) (by norm_num)
  · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hraw : 968876 * (radical n) ^ 2 < 1 * n ^ 1 := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      rw [one_mul, pow_one]; nlinarith
    exact upgrade_rad_pow_one_oc (Nat.succ_le_of_lt hperf.2) hperf.2 hraw
      (by decide) (by decide) (by norm_num)

/-- Internal unconditional tight dispatch (`10^11 / 2^37` at `11/18`, `2^30 / 10^9` at `8/13`,
`2^23 / 8,000,000` at `5/8`, using Lean-proved `10^17 ≤ n` and ZERO external hypotheses). -/
private theorem odd_perfect_radical_unconditional_blast_joint
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 37 * (radical n) ^ 18 < n ^ 11 ∧
    2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 9 * (radical n) ^ 13 < n ^ 8 ∧
    2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧
    8000000 * (radical n) ^ 8 < n ^ 5 := by
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_oc hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hK15 : 15 ≤ P.m / radical P.m := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).1
    rcases alpha_one_structural_dichotomy_om hodd hperf P hα1 with
      hOut | h97 | h511 | h1675 | h32 | h92
    · have h7 := hOut.2 hn17
      exact ⟨h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2⟩
    · have h2 : 225 * (radical n) ^ 2 < 98 * n ^ 1 := by
        rw [pow_one]
        have hK2 : 225 ≤ (P.m / radical P.m) ^ 2 := by nlinarith
        have h1 : 225 * (radical n) ^ 2 ≤ 97 * n :=
          le_trans (Nat.mul_le_mul_right _ hK2) h97
        have := hperf.2; omega
      exact ⟨upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 h2 (by decide) (by decide) (by norm_num)⟩
    · have hraw : 1 * (P.m / radical P.m) ^ 18 * (radical n) ^ 18 < 511 * n ^ 11 := by
        simpa only [one_mul] using h511
      exact ⟨upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num)⟩
    · have hraw : 1675 * (P.m / radical P.m) ^ 10 * (radical n) ^ 18 < 1 * n ^ 11 := by
        simpa only [one_mul] using h1675
      exact ⟨upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_with_K hn17 hperf.2 hK15 hraw (by decide) (by decide) (by norm_num)⟩
    · have hraw : 10 ^ 18 * (radical n) ^ 32 < 1 * n ^ 19 := by simpa only [one_mul] using h32
      exact ⟨upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num)⟩
    · have hraw : (2 * 10 ^ 37) * (radical n) ^ 92 < 1 * n ^ 55 := by simpa only [one_mul] using h92
      exact ⟨upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
        upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num)⟩
  · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hraw : 968876 * (radical n) ^ 2 < 1 * n ^ 1 := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      rw [one_mul, pow_one]; nlinarith
    exact ⟨upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num),
      upgrade_rad_pow_of_lower_oc hn17 hperf.2 hraw (by decide) (by decide) (by norm_num)⟩

/-- **[Main Theorem 2 — Tight Unconditional `11/18` Radical Bound (ZERO External Hypotheses)]**:
Every odd perfect number `n` unconditionally satisfies
`10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11`,
beating Taylor's Dec. 2026 `73/122` bound throughout `n < 10 ^ 19409.94`. -/
theorem odd_perfect_radical_pow_eighteen_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11 :=
  let h := odd_perfect_radical_unconditional_blast_joint n hodd hperf
  ⟨h.1, h.2.1⟩

/-- **[Main Theorem 3 — Unconditional `2^30` / `10^9` Upgrade at `8/13` (512× over `2^21`)]**:
Every odd perfect number `n` unconditionally satisfies
`2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8`. -/
theorem odd_perfect_radical_pow_thirteen_ochem_blast
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8 :=
  let h := odd_perfect_radical_unconditional_blast_joint n hodd hperf
  ⟨h.2.2.1, h.2.2.2.1⟩

/-- **[Main Theorem 4 — Unconditional `2^23` / `8,000,000` Upgrade at `5/8` (4× over `2^21`)]**:
Every odd perfect number `n` unconditionally satisfies
`2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_pow_eight_ochem_blast
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5 :=
  let h := odd_perfect_radical_unconditional_blast_joint n hodd hperf
  ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Block 3 — Ochem–Rao Parametric Amplifications (Explicit `...Stmt` Hypotheses, ZERO `axiom`) -/

private theorem two_pow_le_ten_pow_sharp {a b : ℕ} (h : 50 * a ≤ 166 * b)
    (hb : 50 ∣ b) : 2 ^ a ≤ 10 ^ b := by
  obtain ⟨k, rfl⟩ := hb
  have h166 : 2 ^ 166 ≤ 10 ^ 50 := by norm_num
  have h1 : 2 ^ a ≤ 2 ^ (166 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc 2 ^ a ≤ 2 ^ (166 * k) := h1
    _ = (2 ^ 166) ^ k := by rw [pow_mul]
    _ ≤ (10 ^ 50) ^ k := Nat.pow_le_pow_left h166 k
    _ = 10 ^ (50 * k) := by rw [← pow_mul]

/-- **[Main Theorem 5 — Ochem–Rao 2012 (`10^1500 ≤ n` alone) Amplification of `11/18`]**:
Using ONLY `10 ^ 1500 ≤ n` (no `Ω` bound needed), amplifies `10^11 * rad^18 < n^11` to:
`10 ^ 91 * rad^13 < n^8 ∧ 2 ^ 303 * rad^13 < n^8 ∧ 10 ^ 171 * rad^8 < n^5 ∧ 2 ^ 569 * rad^8 < n^5`. -/
theorem odd_perfect_radical_of_ochem_rao_1500_only
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn : 10 ^ 1500 ≤ n) :
    10 ^ 91 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 303 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 171 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 569 * (radical n) ^ 8 < n ^ 5 := by
  have h18 : 10 ^ 11 * (radical n) ^ 18 < 1 * n ^ 11 := by
    simpa only [one_mul] using (odd_perfect_radical_pow_eighteen_tight n hodd hperf).1
  have hc1 : (10 ^ 91) ^ 18 * 1 ^ 13 ≤ (10 ^ 11) ^ 13 * (10 ^ 1500) ^ (18 * 8 - 11 * 13) := by
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 91 * 18 ≤ 11 * 13 + 1500)
  have hc2 : (2 ^ 303) ^ 18 * 1 ^ 13 ≤ (10 ^ 11) ^ 13 * (10 ^ 1500) ^ (18 * 8 - 11 * 13) := by
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_add]
    have h1600 : 2 ^ 5312 ≤ 10 ^ 1600 := two_pow_le_ten_pow_sharp (by decide) (by decide)
    have h43 : 2 ^ 142 ≤ 10 ^ 43 := by norm_num
    calc 2 ^ (303 * 18) = 2 ^ 5312 * 2 ^ 142 := by rw [← pow_add]
      _ ≤ 10 ^ 1600 * 10 ^ 43 := Nat.mul_le_mul h1600 h43
      _ = 10 ^ (11 * 13 + 1500) := by rw [← pow_add]
  have hc3 : (10 ^ 171) ^ 18 * 1 ^ 8 ≤ (10 ^ 11) ^ 8 * (10 ^ 1500) ^ (18 * 5 - 11 * 8) := by
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 171 * 18 ≤ 11 * 8 + 1500 * 2)
  have hc4 : (2 ^ 569) ^ 18 * 1 ^ 8 ≤ (10 ^ 11) ^ 8 * (10 ^ 1500) ^ (18 * 5 - 11 * 8) := by
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    have h3050 : 2 ^ 10126 ≤ 10 ^ 3050 := two_pow_le_ten_pow_sharp (by decide) (by decide)
    have h38 : 2 ^ 116 ≤ 10 ^ 38 := by norm_num
    calc 2 ^ (569 * 18) = 2 ^ 10126 * 2 ^ 116 := by rw [← pow_add]
      _ ≤ 10 ^ 3050 * 10 ^ 38 := Nat.mul_le_mul h3050 h38
      _ = 10 ^ (11 * 8 + 1500 * 2) := by rw [← pow_add]
  exact ⟨upgrade_rad_pow_of_lower_oc hn hperf.2 h18 (by decide) (by decide) hc1,
    upgrade_rad_pow_of_lower_oc hn hperf.2 h18 (by decide) (by decide) hc2,
    upgrade_rad_pow_of_lower_oc hn hperf.2 h18 (by decide) (by decide) hc3,
    upgrade_rad_pow_of_lower_oc hn hperf.2 h18 (by decide) (by decide) hc4⟩

/-- Unified `K`-amplified `11/18` core lemma: given `N₀ ≤ n` (`10 ^ 1500 ≤ N₀`) and
`3 ^ k3 ≤ P.m / radical P.m` (`26 ≤ k3`), derives `1675 * (3 ^ k3) ^ 10 * rad^18 < n^11`
as soon as `N₀` covers the outer `55/92` and `19/32` branches! -/
private theorem rad18_amplified_of_N_and_K3
    {n N₀ k3 : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hn : N₀ ≤ n) (hN17 : 10 ^ 17 ≤ N₀)
    (hK_of_α1 : ∀ P : OddPerfectParams n, P.α = 1 → 3 ^ k3 ≤ P.m / radical P.m)
    (h511 : 511 * (1675 * (3 ^ k3) ^ 10) ≤ (3 ^ k3) ^ 18)
    (h92 : (1675 * (3 ^ k3) ^ 10) ^ 92 ≤ N₀ ^ 22)
    (h32 : (1675 * (3 ^ k3) ^ 10) ^ 32 ≤ N₀ ^ 10)
    (h97 : (1675 * (3 ^ k3) ^ 10) ^ 2 * 98 ^ 18 ≤ N₀ ^ 4)
    (hα5_bd : (1675 * (3 ^ k3) ^ 10) ^ 2 ≤ N₀ ^ 4) :
    (1675 * (3 ^ k3) ^ 10) * (radical n) ^ 18 < n ^ 11 := by
  set C18 : ℕ := 1675 * (3 ^ k3) ^ 10
  have hn17 : 10 ^ 17 ≤ n := le_trans hN17 hn
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hK : 3 ^ k3 ≤ P.m / radical P.m := hK_of_α1 P hα1
    rcases alpha_one_structural_dichotomy_om hodd hperf P hα1 with
      hOut | h97_p | h511_p | h1675_p | h32_p | h92_p
    · have h55 : 1 * (radical n) ^ 92 < 1 * n ^ 55 := by
        simpa only [one_mul] using (hOut.2 hn17).1
      exact upgrade_rad_pow_of_lower_oc hn hperf.2 h55 (by decide) (by decide) (by
        rw [show 92 * 11 - 55 * 18 = 22 by decide, one_pow, mul_one, one_mul]; exact h92)
    · have h2 : 1 * (radical n) ^ 2 < 98 * n ^ 1 := by
        have hK1 : 1 ≤ (P.m / radical P.m) ^ 2 := by
          have := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).1; nlinarith
        have h1 : (radical n) ^ 2 ≤ 97 * n :=
          le_trans (by simpa only [one_mul] using Nat.mul_le_mul_right ((radical n) ^ 2) hK1) h97_p
        rw [one_mul, pow_one]; omega
      exact upgrade_rad_pow_of_lower_oc hn hperf.2 h2 (by decide) (by decide) (by
        rw [show 2 * 11 - 1 * 18 = 4 by decide, one_pow, one_mul]; exact h97)
    · have hpow : 511 * C18 ≤ (P.m / radical P.m) ^ 18 :=
        le_trans h511 (Nat.pow_le_pow_left hK 18)
      have hmul : 511 * (C18 * (radical n) ^ 18) < 511 * n ^ 11 := by
        calc 511 * (C18 * (radical n) ^ 18) = (511 * C18) * (radical n) ^ 18 := by ring
          _ ≤ (P.m / radical P.m) ^ 18 * (radical n) ^ 18 := Nat.mul_le_mul_right _ hpow
          _ < 511 * n ^ 11 := h511_p
      exact Nat.lt_of_mul_lt_mul_left hmul
    · exact lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1675 (Nat.pow_le_pow_left hK 10))) h1675_p
    · have hraw : 1 * (radical n) ^ 32 < 1 * n ^ 19 := by
        rw [one_mul, one_mul]
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h32_p
      exact upgrade_rad_pow_of_lower_oc hn hperf.2 hraw (by decide) (by decide) (by
        rw [show 32 * 11 - 19 * 18 = 10 by decide, one_pow, mul_one, one_mul]; exact h32)
    · have hraw : 1 * (radical n) ^ 92 < 1 * n ^ 55 := by
        rw [one_mul, one_mul]
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h92_p
      exact upgrade_rad_pow_of_lower_oc hn hperf.2 hraw (by decide) (by decide) (by
        rw [show 92 * 11 - 55 * 18 = 22 by decide, one_pow, mul_one, one_mul]; exact h92)
  · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hraw : 1 * (radical n) ^ 2 < 1 * n ^ 1 := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      rw [one_mul, one_mul, pow_one]; nlinarith
    exact upgrade_rad_pow_of_lower_oc hn hperf.2 hraw (by decide) (by decide) (by
      rw [show 2 * 11 - 1 * 18 = 4 by decide, one_pow, mul_one, one_mul]; exact hα5_bd)

set_option exponentiation.threshold 2500 in
/-- **[Main Theorem 6 — Ochem–Rao Published (*Math. Comp.* 2012 + 2014a) Amplification]**:
Assuming Ochem–Rao's published theorems `OchemRaoLowerBoundStmt` (`n > 10^1500`) and
`OchemRao2014OmegaLinearStmt` (`Ω(n) ≥ 2 * ω(n) + 51`, giving `K ≥ 3^26`), passed as explicit
hypotheses with ZERO global axioms, every odd perfect number `n` satisfies:
- `10 ^ 127 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 422 * (radical n) ^ 18 < n ^ 11`
- `10 ^ 175 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 582 * (radical n) ^ 13 < n ^ 8`
- `10 ^ 223 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 741 * (radical n) ^ 8 < n ^ 5` -/
theorem odd_perfect_radical_of_ochem_rao_2012_2014
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hOR12 : OchemRaoLowerBoundStmt) (hOR14 : OchemRao2014OmegaLinearStmt) :
    (10 ^ 127 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 422 * (radical n) ^ 18 < n ^ 11) ∧
    (10 ^ 175 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 582 * (radical n) ^ 13 < n ^ 8) ∧
    (10 ^ 223 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 741 * (radical n) ^ 8 < n ^ 5) := by
  have hn1500 : 10 ^ 1500 ≤ n := le_of_lt (hOR12 n hodd hperf).1
  set C18 : ℕ := 1675 * (3 ^ 26) ^ 10
  have hC18_le_10 : C18 ≤ 10 ^ 128 := by dsimp only [C18]; norm_num
  have hC18_ge_10 : 10 ^ 127 ≤ C18 := by dsimp only [C18]; norm_num
  have hC18_ge_2 : 2 ^ 422 ≤ C18 := by dsimp only [C18]; norm_num
  have hmain : C18 * (radical n) ^ 18 < n ^ 11 := by
    refine rad18_amplified_of_N_and_K3 hodd hperf hn1500
      (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 17 ≤ 1500))
      (fun P hα1 ↦ ochem_rao_2014_imp_K_ge_three_pow_26 hodd hperf P hα1 hOR14)
      (by norm_num) ?_ ?_ ?_ ?_
    · calc C18 ^ 92 ≤ (10 ^ 128) ^ 92 := Nat.pow_le_pow_left hC18_le_10 92
        _ = 10 ^ (128 * 92) := by rw [← pow_mul]
        _ ≤ 10 ^ (1500 * 22) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 128 * 92 ≤ 1500 * 22)
        _ = (10 ^ 1500) ^ 22 := by rw [pow_mul]
    · calc C18 ^ 32 ≤ (10 ^ 128) ^ 32 := Nat.pow_le_pow_left hC18_le_10 32
        _ = 10 ^ (128 * 32) := by rw [← pow_mul]
        _ ≤ 10 ^ (1500 * 10) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 128 * 32 ≤ 1500 * 10)
        _ = (10 ^ 1500) ^ 10 := by rw [pow_mul]
    · calc C18 ^ 2 * 98 ^ 18 ≤ (10 ^ 128) ^ 2 * (10 ^ 2) ^ 18 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hC18_le_10 2) (Nat.pow_le_pow_left (by decide) 18)
        _ = 10 ^ (128 * 2 + 2 * 18) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ 10 ^ (1500 * 4) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 128 * 2 + 2 * 18 ≤ 1500 * 4)
        _ = (10 ^ 1500) ^ 4 := by rw [pow_mul]
    · calc C18 ^ 2 ≤ (10 ^ 128) ^ 2 := Nat.pow_le_pow_left hC18_le_10 2
        _ = 10 ^ (128 * 2) := by rw [← pow_mul]
        _ ≤ 10 ^ (1500 * 4) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 128 * 2 ≤ 1500 * 4)
        _ = (10 ^ 1500) ^ 4 := by rw [pow_mul]
  have hmain' : C18 * (radical n) ^ 18 < 1 * n ^ 11 := by simpa only [one_mul] using hmain
  have h18_10 : 10 ^ 127 * (radical n) ^ 18 < n ^ 11 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hC18_ge_10) hmain
  have h18_2 : 2 ^ 422 * (radical n) ^ 18 < n ^ 11 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hC18_ge_2) hmain
  have h13_10 : 10 ^ 175 * (radical n) ^ 13 < n ^ 8 := by
    refine upgrade_rad_pow_of_lower_oc hn1500 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one]
    calc (10 ^ 175) ^ 18 = 10 ^ (175 * 18) := by rw [← pow_mul]
      _ ≤ 10 ^ (127 * 13 + 1500) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 175 * 18 ≤ 127 * 13 + 1500)
      _ = (10 ^ 127) ^ 13 * 10 ^ 1500 := by rw [pow_add, pow_mul]
      _ ≤ C18 ^ 13 * 10 ^ 1500 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC18_ge_10 13)
  have h13_2 : 2 ^ 582 * (radical n) ^ 13 < n ^ 8 := by
    refine upgrade_rad_pow_of_lower_oc hn1500 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one]
    have hC5 : 2 ^ 2114 ≤ C18 ^ 5 := by dsimp only [C18]; norm_num
    have hC3 : 2 ^ 1268 ≤ C18 ^ 3 := by dsimp only [C18]; norm_num
    have hC13 : 2 ^ 5496 ≤ C18 ^ 13 := by
      calc 2 ^ 5496 = 2 ^ 2114 * 2 ^ 2114 * 2 ^ 1268 := by rw [← pow_add, ← pow_add]
        _ ≤ C18 ^ 5 * C18 ^ 5 * C18 ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul hC5 hC5) hC3
        _ = C18 ^ 13 := by ring
    have h1500 : 2 ^ 4980 ≤ 10 ^ 1500 := two_pow_le_ten_pow_sharp (by decide) (by decide)
    calc (2 ^ 582) ^ 18 = 2 ^ 5496 * 2 ^ 4980 := by rw [← pow_mul, ← pow_add]
      _ ≤ C18 ^ 13 * 10 ^ 1500 := Nat.mul_le_mul hC13 h1500
  have h8_10 : 10 ^ 223 * (radical n) ^ 8 < n ^ 5 := by
    refine upgrade_rad_pow_of_lower_oc hn1500 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one]
    calc (10 ^ 223) ^ 18 = 10 ^ (223 * 18) := by rw [← pow_mul]
      _ ≤ 10 ^ (127 * 8 + 1500 * 2) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 223 * 18 ≤ 127 * 8 + 1500 * 2)
      _ = (10 ^ 127) ^ 8 * (10 ^ 1500) ^ 2 := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ C18 ^ 8 * (10 ^ 1500) ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC18_ge_10 8)
  have h8_2 : 2 ^ 741 * (radical n) ^ 8 < n ^ 5 := by
    refine upgrade_rad_pow_of_lower_oc hn1500 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one]
    have h600 : 2 ^ 1993 ≤ 10 ^ 600 := by norm_num
    have h3000 : 2 ^ 9965 ≤ (10 ^ 1500) ^ 2 := by
      calc 2 ^ 9965 = (2 ^ 1993) ^ 5 := by rw [← pow_mul]
        _ ≤ (10 ^ 600) ^ 5 := Nat.pow_le_pow_left h600 5
        _ = (10 ^ 1500) ^ 2 := by rw [← pow_mul, ← pow_mul]
    calc (2 ^ 741) ^ 18 = 2 ^ (741 * 18) := by rw [← pow_mul]
      _ ≤ 2 ^ (422 * 8 + 9965) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide : 741 * 18 ≤ 422 * 8 + 9965)
      _ = (2 ^ 422) ^ 8 * 2 ^ 9965 := by rw [pow_add, pow_mul]
      _ ≤ C18 ^ 8 * (10 ^ 1500) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hC18_ge_2 8) h3000
  exact ⟨⟨h18_10, h18_2⟩, ⟨h13_10, h13_2⟩, ⟨h8_10, h8_2⟩⟩

set_option exponentiation.threshold 2500 in
/-- **[Main Theorem 7 — Ochem–Rao Updated (`10^2200`, `2ω + 55`) Amplification]**:
Assuming Ochem–Rao's extended computational bounds `OchemRaoUpdatedLowerBoundStmt`
(`n > 10^2200` and `Ω(n) ≥ 2 * ω(n) + 55`, giving `K ≥ 3^28`), passed as an explicit
hypothesis with ZERO global axioms, every odd perfect number `n` satisfies:
- `10 ^ 136 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 454 * (radical n) ^ 18 < n ^ 11`
- `10 ^ 221 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 734 * (radical n) ^ 13 < n ^ 8`
- `10 ^ 305 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1014 * (radical n) ^ 8 < n ^ 5` -/
theorem odd_perfect_radical_of_ochem_rao_updated
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hORUpd : OchemRaoUpdatedLowerBoundStmt) :
    (10 ^ 136 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 454 * (radical n) ^ 18 < n ^ 11) ∧
    (10 ^ 221 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 734 * (radical n) ^ 13 < n ^ 8) ∧
    (10 ^ 305 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1014 * (radical n) ^ 8 < n ^ 5) := by
  have hn2200 : 10 ^ 2200 ≤ n := le_of_lt (hORUpd n hodd hperf).1
  set C18 : ℕ := 1675 * (3 ^ 28) ^ 10
  have hC18_le_10 : C18 ≤ 10 ^ 137 := by dsimp only [C18]; norm_num
  have hC18_ge_10 : 10 ^ 136 ≤ C18 := by dsimp only [C18]; norm_num
  have hC18_ge_2 : 2 ^ 454 ≤ C18 := by dsimp only [C18]; norm_num
  have hmain : C18 * (radical n) ^ 18 < n ^ 11 := by
    refine rad18_amplified_of_N_and_K3 hodd hperf hn2200
      (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 17 ≤ 2200))
      (fun P hα1 ↦ ochem_rao_updated_imp_K_ge_three_pow_28 hodd hperf P hα1 hORUpd)
      (by norm_num) ?_ ?_ ?_ ?_
    · calc C18 ^ 92 ≤ (10 ^ 137) ^ 92 := Nat.pow_le_pow_left hC18_le_10 92
        _ = 10 ^ (137 * 92) := by rw [← pow_mul]
        _ ≤ 10 ^ (2200 * 22) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 137 * 92 ≤ 2200 * 22)
        _ = (10 ^ 2200) ^ 22 := by rw [pow_mul]
    · calc C18 ^ 32 ≤ (10 ^ 137) ^ 32 := Nat.pow_le_pow_left hC18_le_10 32
        _ = 10 ^ (137 * 32) := by rw [← pow_mul]
        _ ≤ 10 ^ (2200 * 10) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 137 * 32 ≤ 2200 * 10)
        _ = (10 ^ 2200) ^ 10 := by rw [pow_mul]
    · calc C18 ^ 2 * 98 ^ 18 ≤ (10 ^ 137) ^ 2 * (10 ^ 2) ^ 18 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hC18_le_10 2) (Nat.pow_le_pow_left (by decide) 18)
        _ = 10 ^ (137 * 2 + 2 * 18) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ 10 ^ (2200 * 4) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 137 * 2 + 2 * 18 ≤ 2200 * 4)
        _ = (10 ^ 2200) ^ 4 := by rw [pow_mul]
    · calc C18 ^ 2 ≤ (10 ^ 137) ^ 2 := Nat.pow_le_pow_left hC18_le_10 2
        _ = 10 ^ (137 * 2) := by rw [← pow_mul]
        _ ≤ 10 ^ (2200 * 4) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 137 * 2 ≤ 2200 * 4)
        _ = (10 ^ 2200) ^ 4 := by rw [pow_mul]
  have hmain' : C18 * (radical n) ^ 18 < 1 * n ^ 11 := by simpa only [one_mul] using hmain
  have h18_10 : 10 ^ 136 * (radical n) ^ 18 < n ^ 11 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hC18_ge_10) hmain
  have h18_2 : 2 ^ 454 * (radical n) ^ 18 < n ^ 11 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hC18_ge_2) hmain
  have hC5_10 : 10 ^ 684 ≤ C18 ^ 5 := by dsimp only [C18]; norm_num
  have hC3_10 : 10 ^ 410 ≤ C18 ^ 3 := by dsimp only [C18]; norm_num
  have h13_10 : 10 ^ 221 * (radical n) ^ 13 < n ^ 8 := by
    refine upgrade_rad_pow_of_lower_oc hn2200 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one]
    have hC13 : 10 ^ 1778 ≤ C18 ^ 13 := by
      calc 10 ^ 1778 = 10 ^ 684 * 10 ^ 684 * 10 ^ 410 := by rw [← pow_add, ← pow_add]
        _ ≤ C18 ^ 5 * C18 ^ 5 * C18 ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul hC5_10 hC5_10) hC3_10
        _ = C18 ^ 13 := by ring
    calc (10 ^ 221) ^ 18 = 10 ^ (221 * 18) := by rw [← pow_mul]
      _ ≤ 10 ^ (1778 + 2200) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 221 * 18 ≤ 1778 + 2200)
      _ = 10 ^ 1778 * 10 ^ 2200 := by rw [pow_add]
      _ ≤ C18 ^ 13 * 10 ^ 2200 := Nat.mul_le_mul_right _ hC13
  have h13_2 : 2 ^ 734 * (radical n) ^ 13 < n ^ 8 := by
    refine upgrade_rad_pow_of_lower_oc hn2200 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 8 - 11 * 13 = 1 by decide, pow_one, one_pow, mul_one]
    have hC5 : 2 ^ 2272 ≤ C18 ^ 5 := by dsimp only [C18]; norm_num
    have hC3 : 2 ^ 1363 ≤ C18 ^ 3 := by dsimp only [C18]; norm_num
    have hC13 : 2 ^ 5907 ≤ C18 ^ 13 := by
      calc 2 ^ 5907 = 2 ^ 2272 * 2 ^ 2272 * 2 ^ 1363 := by rw [← pow_add, ← pow_add]
        _ ≤ C18 ^ 5 * C18 ^ 5 * C18 ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul hC5 hC5) hC3
        _ = C18 ^ 13 := by ring
    have h2200 : 2 ^ 7305 ≤ 10 ^ 2200 := by
      have h440 : 2 ^ 1461 ≤ 10 ^ 440 := by norm_num
      calc 2 ^ 7305 = (2 ^ 1461) ^ 5 := by rw [← pow_mul]
        _ ≤ (10 ^ 440) ^ 5 := Nat.pow_le_pow_left h440 5
        _ = 10 ^ 2200 := by rw [← pow_mul]
    calc (2 ^ 734) ^ 18 = 2 ^ 5907 * 2 ^ 7305 := by rw [← pow_mul, ← pow_add]
      _ ≤ C18 ^ 13 * 10 ^ 2200 := Nat.mul_le_mul hC13 h2200
  have h8_10 : 10 ^ 305 * (radical n) ^ 8 < n ^ 5 := by
    refine upgrade_rad_pow_of_lower_oc hn2200 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one]
    have hC8 : 10 ^ 1094 ≤ C18 ^ 8 := by
      calc 10 ^ 1094 = 10 ^ 684 * 10 ^ 410 := by rw [← pow_add]
        _ ≤ C18 ^ 5 * C18 ^ 3 := Nat.mul_le_mul hC5_10 hC3_10
        _ = C18 ^ 8 := by ring
    calc (10 ^ 305) ^ 18 = 10 ^ (305 * 18) := by rw [← pow_mul]
      _ ≤ 10 ^ (1094 + 2200 * 2) := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) (by decide : 305 * 18 ≤ 1094 + 2200 * 2)
      _ = 10 ^ 1094 * (10 ^ 2200) ^ 2 := by rw [pow_add, pow_mul]
      _ ≤ C18 ^ 8 * (10 ^ 2200) ^ 2 := Nat.mul_le_mul_right _ hC8
  have h8_2 : 2 ^ 1014 * (radical n) ^ 8 < n ^ 5 := by
    refine upgrade_rad_pow_of_lower_oc hn2200 hperf.2 hmain' (by decide) (by decide) ?_
    rw [show 18 * 5 - 11 * 8 = 2 by decide, one_pow, mul_one]
    have hC4 : 31 * 2 ^ 1813 ≤ C18 ^ 4 := by dsimp only [C18]; norm_num
    have hC8 : 31 ^ 2 * 2 ^ 3626 ≤ C18 ^ 8 := by
      calc 31 ^ 2 * 2 ^ 3626 = (31 * 2 ^ 1813) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (C18 ^ 4) ^ 2 := Nat.pow_le_pow_left hC4 2
        _ = C18 ^ 8 := by rw [← pow_mul]
    have h1100 : 17 * (2 ^ 1825) ^ 2 ≤ 10 ^ 1100 := by norm_num
    have h4400 : 17 ^ 4 * 2 ^ 14600 ≤ (10 ^ 2200) ^ 2 := by
      calc 17 ^ 4 * 2 ^ 14600 = (17 * (2 ^ 1825) ^ 2) ^ 4 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (10 ^ 1100) ^ 4 := Nat.pow_le_pow_left h1100 4
        _ = (10 ^ 2200) ^ 2 := by rw [← pow_mul, ← pow_mul]
    have hcoeff : 2 ^ 26 ≤ 31 ^ 2 * 17 ^ 4 := by norm_num
    calc (2 ^ 1014) ^ 18 = 2 ^ 26 * (2 ^ 3626 * 2 ^ 14600) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ (31 ^ 2 * 17 ^ 4) * (2 ^ 3626 * 2 ^ 14600) := Nat.mul_le_mul_right _ hcoeff
      _ = (31 ^ 2 * 2 ^ 3626) * (17 ^ 4 * 2 ^ 14600) := by
        have hcomm : ∀ a b c d : ℕ, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d ↦ by ring
        exact hcomm (31 ^ 2) (17 ^ 4) (2 ^ 3626) (2 ^ 14600)
      _ ≤ C18 ^ 8 * (10 ^ 2200) ^ 2 := Nat.mul_le_mul hC8 h4400
  exact ⟨⟨h18_10, h18_2⟩, ⟨h13_10, h13_2⟩, ⟨h8_10, h8_2⟩⟩

/-! ### Block 4 — Descartes `11/18` Anti-Spoof Filter -/

/-- **[Descartes `11/18` Anti-Spoof Filter]**:
Evaluates the new `11/18`, `8/13`, and `5/8` bounds on Descartes' odd spoof
`N = 198585576189 = 22021 * 3003^2` (`F = 66129063`, `rad(N) = 3480477`):
- Formal spoof radical `F` violates `rad^18 < N^11` by more than `10^16`;
- True `rad(N)` satisfies `rad(N)^18 < N^11`, yet fails our unconditional `10^11` and `2^37`
  bounds at `11/18` by `> 29,653×` and `> 40,755×`, fails `2^30` at `8/13` by `> 4,882×`,
  and fails `2^23` at `5/8` by `> 584×`. -/
theorem descartesSpoof_eleven_eighteenths_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F : ℕ := 22021 * 3003
    (N = 198585576189 ∧ radical N = 3480477) ∧
    (10 ^ 16 * N ^ 11 < F ^ 18) ∧
    ((radical N) ^ 18 < N ^ 11 ∧
      29653 * N ^ 11 < 10 ^ 11 * (radical N) ^ 18 ∧
      40755 * N ^ 11 < 2 ^ 37 * (radical N) ^ 18 ∧
      4882 * N ^ 8 < 2 ^ 30 * (radical N) ^ 13 ∧
      584 * N ^ 5 < 2 ^ 23 * (radical N) ^ 8) := by
  have hN : (spoofValue descartesSpoof).natAbs = 198585576189 := by decide
  have hrad : radical (spoofValue descartesSpoof).natAbs = 3480477 :=
    descartesSpoof_radical_regime_tight_v4_filter.2.1.1
  refine ⟨⟨hN, hrad⟩, by rw [hN]; norm_num,
    by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num,
    by rw [hrad, hN]; norm_num, by rw [hrad, hN]; norm_num,
    by rw [hrad, hN]; norm_num⟩

end Strategy.Proofs
