module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Reductions
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.AlphaGeFiveStructure
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Régime de Dris (`p ^ α < m`) : structure inconditionnelle, indice, *abc* / Baker et finitude (Verrou C)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
- **Bloc 0** : auxiliaires privés (`_sep`) sur la parité, les identités canoniques de `σ 1`,
  les congruences de `σ 1 (q ^ e) % q` et le lemme de majoration combinatoire
  `le_pow_self_of_prime_pow_lt_sep` ;
- **Bloc 1** (T1–T9, 100 % inconditionnels sur `ℕ`, zéro `ℝ`) :
  1. `dris_ratio_equivalences_and_scaling` ;
  2. `small_euler_power_unconditional_structure` ;
  3. `small_euler_power_parametric_radical_bound` ;
  4. `m_div_radical_dvd_uv_and_lower_bounds` ;
  5. `alpha_one_small_euler_power_characterization` ;
  6. `alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma` ;
  7. `small_euler_power_unconditional_finiteness` ;
  8. `no_odd_perfect_small_euler_power_of_index_bound` ;
  9. `small_euler_power_ochem_rao_bounds` ;
- **Bloc 2** (T10–T15, sous `EffectiveABCConjectureStmt`, `ABCConjectureStmt`, `NTermABCConjectureStmt`) :
  10. `per_component_abc_radical_index_bounds` ;
  11. `bounded_radical_index_odd_perfect_effective_bound` ;
  12. `bounded_radical_index_and_primeFactors_finite_of_abc` ;
  13. `small_euler_power_alpha_ge_five_abc_coupling` ;
  14. `no_odd_perfect_of_bounded_radical_index_and_abc` ;
  15. `no_odd_perfect_small_euler_power_of_bounded_radical_index_and_abc` ;
- **Bloc 3** (T16–T18, sous `BakerExplicitABCStmt` & filtre anti-*spoof*) :
  16. `baker_per_component_elim_omega_bound` ;
  17. `bounded_radical_index_odd_perfect_finite_of_baker_abc` ;
  18. `descartesSpoof_small_euler_power_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_sep`) -/

private theorem m_pos_sep {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_sep {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_sep {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_sep {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_sep hodd hd_dvd_n

private theorem u_odd_sep {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u :=
  odd_of_dvd_odd_sep (index_odd_sep hodd P) ⟨P.s * P.u, by dsimp only [OddPerfectParams.index]; ring⟩

private theorem v_odd_sep {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  have hv_dvd_n : P.v ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v (P.s * P.u)) (by decide)) _
  exact odd_of_dvd_odd_sep hodd hv_dvd_n

private theorem s_odd_sep {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.s :=
  odd_of_dvd_odd_sep (index_odd_sep hodd P) ⟨P.u ^ 2, rfl⟩

private theorem sigma_m_sq_eq_pow_mul_index_sep {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  rw [P.hsigma_m]
  dsimp only [OddPerfectParams.index]
  ring

private theorem two_mul_m_sq_eq_index_mul_sigma_p_sep {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_sep {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_sep P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem prime_pow_lt_sigma_sep {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_mod_self_sep {q : ℕ} (hq : q.Prime) (e : ℕ) :
    σ 1 (q ^ e) % q = 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ']
  have hfactor : ∑ i ∈ Finset.range e, q ^ (i + 1) = q * ∑ i ∈ Finset.range e, q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [hfactor, pow_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.one_lt]

private theorem alpha_one_p_add_one_eq_sep {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  exact h

private theorem le_pow_self_of_prime_pow_lt_sep {M B : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
    (h : ∀ q ∈ M.primeFactors, q ^ (2 * M.factorization q) < B) :
    M ≤ B ^ B := by
  have hsub : M.primeFactors ⊆ Finset.range B := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hfq : 1 ≤ M.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hM.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq_le : q ≤ q ^ (2 * M.factorization q) := by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * M.factorization q) := Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact Finset.mem_range.mpr (lt_of_le_of_lt hq_le (h q hq))
  have hcard : M.primeFactors.card ≤ B := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    rw [← Nat.support_factorization M]
    exact Nat.prod_factorization_pow_eq_self hM.ne'
  have hprod_le : ∏ q ∈ M.primeFactors, q ^ M.factorization q ≤ ∏ _q ∈ M.primeFactors, B := by
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpow_le : q ^ M.factorization q ≤ q ^ (2 * M.factorization q) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact le_of_lt (lt_of_le_of_lt hpow_le (h q hq))
  calc
    M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := hprod_eq.symm
    _ ≤ ∏ _q ∈ M.primeFactors, B := hprod_le
    _ = B ^ M.primeFactors.card := Finset.prod_const B
    _ ≤ B ^ B := Nat.pow_le_pow_right hB hcard

/-! ### Bloc 1 — Théorèmes inconditionnels (`100 % ℕ`) -/

/-- **[Bloc 1 — T1]** Équivalences exactes entre les rapports `(P.m, P.index)` et `(P.v, P.u)` et
lois d'échelle avec `P.p ^ P.α`. -/
theorem dris_ratio_equivalences_and_scaling (n : ℕ) (P : OddPerfectParams n) (k : ℕ) :
    (P.m < P.index ↔ P.v < P.u) ∧
    (2 * P.m ≤ P.index ↔ 2 * P.v ≤ P.u) ∧
    (8 * P.m < 5 * P.index ↔ 8 * P.v < 5 * P.u) ∧
    (P.index ∣ P.m ↔ P.u ∣ P.v) ∧
    (P.m ∣ P.index ↔ P.v ∣ P.u) ∧
    (P.index = P.m ↔ P.u = P.v) ∧
    (2 * k * P.v ≤ P.u → k * P.p ^ P.α < P.m) ∧
    (k * P.p ^ P.α ≤ P.m → 8 * k * P.m < 5 * P.index ∧ 8 * k * P.v < 5 * P.u) ∧
    (2 * P.v ≤ P.u → P.p ^ P.α < P.m) := by
  set su : ℕ := P.s * P.u
  have hsu_pos : 0 < su := Nat.mul_pos P.hs_pos P.hu_pos
  have hm_eq : P.m = su * P.v := rfl
  have hd_eq : P.index = su * P.u := by dsimp only [su, OddPerfectParams.index]; ring
  have h1 : P.m < P.index ↔ P.v < P.u := by
    rw [hm_eq, hd_eq]
    exact Nat.mul_lt_mul_left hsu_pos
  have h2 : 2 * P.m ≤ P.index ↔ 2 * P.v ≤ P.u := by
    have h2m : 2 * P.m = su * (2 * P.v) := by rw [hm_eq]; ring
    rw [h2m, hd_eq]
    exact mul_le_mul_iff_right₀ hsu_pos
  have h3 : 8 * P.m < 5 * P.index ↔ 8 * P.v < 5 * P.u := by
    have h8m : 8 * P.m = su * (8 * P.v) := by rw [hm_eq]; ring
    have h5d : 5 * P.index = su * (5 * P.u) := by rw [hd_eq]; ring
    rw [h8m, h5d]
    exact Nat.mul_lt_mul_left hsu_pos
  have h4 : P.index ∣ P.m ↔ P.u ∣ P.v := by
    rw [hd_eq, hm_eq]
    exact Nat.mul_dvd_mul_iff_left hsu_pos
  have h5 : P.m ∣ P.index ↔ P.v ∣ P.u := by
    rw [hm_eq, hd_eq]
    exact Nat.mul_dvd_mul_iff_left hsu_pos
  have h6 : P.index = P.m ↔ P.u = P.v := by
    rw [hd_eq, hm_eq]
    exact Nat.mul_right_inj hsu_pos.ne'
  have h7_gen : ∀ j : ℕ, 2 * j * P.v ≤ P.u → j * P.p ^ P.α < P.m := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [zero_mul]
      exact m_pos_sep P
    · have hα1 : 1 ≤ P.α := by have := P.hα4; omega
      have hp_lt_σ : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
        rw [← P.hsigma_p]
        exact prime_pow_lt_sigma_sep P.hp_prime hα1
      calc
        j * P.p ^ P.α < j * (2 * P.s * P.v ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt_σ hj_pos
        _ = (P.s * P.v) * (2 * j * P.v) := by ring
        _ ≤ (P.s * P.v) * P.u := Nat.mul_le_mul_left _ hj
        _ = P.m := by dsimp only [OddPerfectParams.m]; ring
  have h8 : k * P.p ^ P.α ≤ P.m → 8 * k * P.m < 5 * P.index ∧ 8 * k * P.v < 5 * P.u := by
    intro hle
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [mul_zero, zero_mul]
      exact ⟨Nat.mul_pos (by decide) (index_pos_sep P), Nat.mul_pos (by decide) P.hu_pos⟩
    · have hIp : 4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α := (dris_abundancy_inequality n P).1
      have hmul : (8 * k * P.m) * P.m < (5 * P.index) * P.m := by
        calc
          (8 * k * P.m) * P.m = 4 * k * (2 * P.m ^ 2) := by ring
          _ = 4 * k * (P.index * σ 1 (P.p ^ P.α)) := by
              rw [two_mul_m_sq_eq_index_mul_sigma_p_sep P]
          _ = (k * P.index) * (4 * σ 1 (P.p ^ P.α)) := by ring
          _ < (k * P.index) * (5 * P.p ^ P.α) :=
              Nat.mul_lt_mul_of_pos_left hIp (Nat.mul_pos hk_pos (index_pos_sep P))
          _ = (5 * P.index) * (k * P.p ^ P.α) := by ring
          _ ≤ (5 * P.index) * P.m := Nat.mul_le_mul_left _ hle
      have h8km : 8 * k * P.m < 5 * P.index := Nat.lt_of_mul_lt_mul_right hmul
      have h8kv : 8 * k * P.v < 5 * P.u := by
        have hsu_lt : su * (8 * k * P.v) < su * (5 * P.u) := by
          have hL : su * (8 * k * P.v) = 8 * k * P.m := by rw [hm_eq]; ring
          have hR : su * (5 * P.u) = 5 * P.index := by rw [hd_eq]; ring
          rwa [hL, hR]
        exact Nat.lt_of_mul_lt_mul_left hsu_lt
      exact ⟨h8km, h8kv⟩
  have h9 : 2 * P.v ≤ P.u → P.p ^ P.α < P.m := fun h ↦ by
    simpa only [mul_one, one_mul] using h7_gen 1 (by simpa only [mul_one] using h)
  exact ⟨h1, h2, h3, h4, h5, h6, h7_gen k, h8, h9⟩

/-- **[Bloc 1 — T2]** Structure arithmétique inconditionnelle dans le régime de Dris
`P.p ^ P.α < P.m` : minorations `30889 ≤ P.index`, `30889 * P.p ^ P.α < 2 * P.m ^ 2`, majorations
de `n` par `P.m ^ 3` et `P.index ^ 3`, borne radicale `343 * (radical n) ^ 3 < n ^ 2` et
conséquences de `P.m ∣ P.index`. -/
theorem small_euler_power_unconditional_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hlt : P.p ^ P.α < P.m) :
    8 * P.v < 5 * P.u ∧ P.v < P.u ∧
    8 * P.m < 5 * P.index ∧ P.m < P.index ∧ ¬ (P.index ∣ P.m) ∧
    30889 ≤ P.index ∧ 30889 * P.p ^ P.α < 2 * P.m ^ 2 ∧
    n < P.m ^ 3 ∧ P.p ^ (3 * P.α) < n ∧ P.p ^ 3 < n ∧
    512 * n < 125 * P.index ^ 3 ∧ 4 * n < P.index ^ 3 ∧ n < P.index ^ 3 ∧
    343 * (radical n) ^ 3 < n ^ 2 ∧
    (P.m ∣ P.index → 3 * P.v ≤ P.u ∧ 3 * P.m ≤ P.index ∧ 3 * P.p ^ P.α < 2 * P.m) := by
  have hscale := dris_ratio_equivalences_and_scaling n P 1
  have h8 := hscale.2.2.2.2.2.2.2.1 (by simpa only [one_mul] using le_of_lt hlt)
  have h8m : 8 * P.m < 5 * P.index := by simpa only [mul_one] using h8.1
  have h8v : 8 * P.v < 5 * P.u := by simpa only [mul_one] using h8.2
  have hvu : P.v < P.u := by omega
  have hmd : P.m < P.index := by omega
  have hd_ndvd_m : ¬ (P.index ∣ P.m) := fun hdvd ↦
    not_le_of_gt hmd (Nat.le_of_dvd (m_pos_sep P) hdvd)
  have hm_ge : 19305 ≤ P.m := m_ge_19305 n hodd hperf P
  have hd_ge : 30889 ≤ P.index := by omega
  have hprod_lt : 30889 * P.p ^ P.α < 2 * P.m ^ 2 := by
    have hσ := (sigma_m_sq_lt_two_mul_m_sq n P).2
    calc
      30889 * P.p ^ P.α ≤ P.index * P.p ^ P.α := Nat.mul_le_mul_right _ hd_ge
      _ = P.p ^ P.α * P.index := mul_comm _ _
      _ < 2 * P.m ^ 2 := hσ
  have hm2_pos : 0 < P.m ^ 2 := pow_pos (m_pos_sep P) 2
  have hn_lt_m3 : n < P.m ^ 3 := by
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.m * P.m ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hm2_pos
      _ = P.m ^ 3 := by ring
  have hp3α_lt_n : P.p ^ (3 * P.α) < n := by
    have hsq : (P.p ^ P.α) ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    calc
      P.p ^ (3 * P.α) = P.p ^ P.α * (P.p ^ P.α) ^ 2 := by
          rw [← pow_mul, mul_comm P.α 2, ← pow_add]
          congr 1
          omega
      _ < P.p ^ P.α * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
      _ = n := P.hn_eq.symm
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp3_lt_n : P.p ^ 3 < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right P.hp_prime.pos (by omega : 3 ≤ 3 * P.α)) hp3α_lt_n
  have h512n : 512 * n < 125 * P.index ^ 3 := by
    have hcube : (8 * P.m) ^ 3 < (5 * P.index) ^ 3 := Nat.pow_lt_pow_left h8m (by decide : 3 ≠ 0)
    calc
      512 * n < 512 * P.m ^ 3 := Nat.mul_lt_mul_of_pos_left hn_lt_m3 (by decide)
      _ = (8 * P.m) ^ 3 := by ring
      _ < (5 * P.index) ^ 3 := hcube
      _ = 125 * P.index ^ 3 := by ring
  have h4n : 4 * n < P.index ^ 3 := by omega
  have hn_lt_d3 : n < P.index ^ 3 := by omega
  have hrad_lt : 343 * (radical n) ^ 3 < n ^ 2 := by
    have h49_full := (seven_mul_radical_m_le n hodd hperf P).2.2
    have h49 : 49 * (radical n) ^ 2 ≤ P.p * n := by
      have hpα1_ge : 1 ≤ P.p ^ (P.α - 1) := pow_pos P.hp_prime.pos (P.α - 1)
      calc
        49 * (radical n) ^ 2 = 49 * 1 * (radical n) ^ 2 := by ring
        _ ≤ 49 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 49 hpα1_ge)
        _ ≤ P.p * n := h49_full
    have hn_pos : 0 < n := by
      rw [P.hn_eq]
      exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) hm2_pos
    have hsq_lt : (343 * (radical n) ^ 3) ^ 2 < (n ^ 2) ^ 2 := by
      calc
        (343 * (radical n) ^ 3) ^ 2 = (49 * (radical n) ^ 2) ^ 3 := by ring
        _ ≤ (P.p * n) ^ 3 := Nat.pow_le_pow_left h49 3
        _ = P.p ^ 3 * n ^ 3 := by ring
        _ < n * n ^ 3 := Nat.mul_lt_mul_of_pos_right hp3_lt_n (pow_pos hn_pos 3)
        _ = (n ^ 2) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
  have hdvd_branch : P.m ∣ P.index → 3 * P.v ≤ P.u ∧ 3 * P.m ≤ P.index ∧ 3 * P.p ^ P.α < 2 * P.m := by
    intro hmd_dvd
    have hvu_dvd : P.v ∣ P.u := hscale.2.2.2.2.1.mp hmd_dvd
    obtain ⟨t, ht_eq⟩ := hvu_dvd
    have ht_odd : Odd t := odd_of_dvd_odd_sep (u_odd_sep hodd P) ⟨P.v, by rw [ht_eq, mul_comm]⟩
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt2
      have ht_le1 : t ≤ 1 := by omega
      have hu_le_v : P.u ≤ P.v := by
        calc
          P.u = P.v * t := ht_eq
          _ ≤ P.v * 1 := Nat.mul_le_mul_left P.v ht_le1
          _ = P.v := mul_one P.v
      omega
    have ht_ge3 : 3 ≤ t := by
      have := Nat.odd_iff.mp ht_odd
      omega
    have h3v : 3 * P.v ≤ P.u := by
      rw [ht_eq, mul_comm P.v t]
      exact Nat.mul_le_mul_right P.v ht_ge3
    have h3m : 3 * P.m ≤ P.index := by
      dsimp only [OddPerfectParams.m, OddPerfectParams.index]
      calc
        3 * (P.s * P.u * P.v) = (P.s * P.u) * (3 * P.v) := by ring
        _ ≤ (P.s * P.u) * P.u := Nat.mul_le_mul_left _ h3v
        _ = P.s * P.u ^ 2 := by ring
    have h3p : 3 * P.p ^ P.α < 2 * P.m := by
      have hp_lt_σ : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
        rw [← P.hsigma_p]
        exact prime_pow_lt_sigma_sep P.hp_prime hα1
      calc
        3 * P.p ^ P.α < 3 * (2 * P.s * P.v ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt_σ (by decide)
        _ = (2 * P.s * P.v) * (3 * P.v) := by ring
        _ ≤ (2 * P.s * P.v) * P.u := Nat.mul_le_mul_left _ h3v
        _ = 2 * P.m := by dsimp only [OddPerfectParams.m]; ring
    exact ⟨h3v, h3m, h3p⟩
  exact ⟨h8v, hvu, h8m, hmd, hd_ndvd_m, hd_ge, hprod_lt, hn_lt_m3, hp3α_lt_n, hp3_lt_n,
    h512n, h4n, hn_lt_d3, hrad_lt, hdvd_branch⟩

/-- **[Bloc 1 — T3]** Famille paramétrique de bornes radicales déduites de Brauer (`7 * rad(m) ≤ m`)
et d'une majoration `(P.p ^ P.α) ^ a < P.m ^ b`, plus la borne directe `6125 * (radical n) ^ 2 ≤ n`
pour `5 ≤ P.α`. -/
theorem small_euler_power_parametric_radical_bound
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (∀ a b : ℕ, (P.p ^ P.α) ^ a < P.m ^ b →
      7 ^ (2 * a + b) * (radical n) ^ (2 * a + b) < n ^ (a + b)) ∧
    ((P.p ^ P.α) ^ 2 < P.m → 16807 * (radical n) ^ 5 < n ^ 3) ∧
    ((P.p ^ P.α) ^ 3 < P.m → 823543 * (radical n) ^ 7 < n ^ 4) ∧
    (5 ≤ P.α → 6125 * (radical n) ^ 2 ≤ n) := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have h49_full := (seven_mul_radical_m_le n hodd hperf P).2.2
  have hn_pos : 0 < n := by
    rw [P.hn_eq]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (m_pos_sep P) 2)
  have hparam : ∀ a b : ℕ, (P.p ^ P.α) ^ a < P.m ^ b →
      7 ^ (2 * a + b) * (radical n) ^ (2 * a + b) < n ^ (a + b) := by
    intro a b hab
    have h49 : 49 * (radical n) ^ 2 ≤ P.p ^ P.α * n := by
      have hpα1_ge : 1 ≤ P.p ^ (P.α - 1) := pow_pos P.hp_prime.pos (P.α - 1)
      have hp_le : P.p ≤ P.p ^ P.α := by
        calc
          P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
      calc
        49 * (radical n) ^ 2 = 49 * 1 * (radical n) ^ 2 := by ring
        _ ≤ 49 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 49 hpα1_ge)
        _ ≤ P.p * n := h49_full
        _ ≤ P.p ^ P.α * n := Nat.mul_le_mul_right n hp_le
    have hsq_ab : ((P.p ^ P.α) ^ a) ^ 2 < (P.m ^ b) ^ 2 :=
      Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)
    have hpos_rhs : 0 < (P.p ^ P.α) ^ b * n ^ (2 * a + b) :=
      Nat.mul_pos (pow_pos (pow_pos P.hp_prime.pos P.α) b) (pow_pos hn_pos (2 * a + b))
    have hsq_lt : (7 ^ (2 * a + b) * (radical n) ^ (2 * a + b)) ^ 2 < (n ^ (a + b)) ^ 2 := by
      have hL : (7 ^ (2 * a + b) * (radical n) ^ (2 * a + b)) ^ 2 =
          (49 * (radical n) ^ 2) ^ (2 * a + b) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * a + b) 2, pow_mul, pow_mul,
          show (7 : ℕ) ^ 2 = 49 by decide, ← mul_pow]
      have hsplit : (P.p ^ P.α) ^ (2 * a + b) = ((P.p ^ P.α) ^ a) ^ 2 * (P.p ^ P.α) ^ b := by
        rw [pow_add, mul_comm 2 a, pow_mul]
      have hnb : (P.m ^ b) ^ 2 * (P.p ^ P.α) ^ b = n ^ b := by
        rw [← pow_mul, mul_comm b 2, pow_mul, ← mul_pow, mul_comm (P.m ^ 2) (P.p ^ P.α), ← P.hn_eq]
      have hR : n ^ b * n ^ (2 * a + b) = (n ^ (a + b)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      calc
        (7 ^ (2 * a + b) * (radical n) ^ (2 * a + b)) ^ 2
          = (49 * (radical n) ^ 2) ^ (2 * a + b) := hL
        _ ≤ (P.p ^ P.α * n) ^ (2 * a + b) := Nat.pow_le_pow_left h49 (2 * a + b)
        _ = (P.p ^ P.α) ^ (2 * a + b) * n ^ (2 * a + b) := mul_pow _ _ _
        _ = ((P.p ^ P.α) ^ a) ^ 2 * ((P.p ^ P.α) ^ b * n ^ (2 * a + b)) := by rw [hsplit, mul_assoc]
        _ < (P.m ^ b) ^ 2 * ((P.p ^ P.α) ^ b * n ^ (2 * a + b)) :=
            Nat.mul_lt_mul_of_pos_right hsq_ab hpos_rhs
        _ = ((P.m ^ b) ^ 2 * (P.p ^ P.α) ^ b) * n ^ (2 * a + b) := by ring
        _ = n ^ b * n ^ (2 * a + b) := by rw [hnb]
        _ = (n ^ (a + b)) ^ 2 := hR
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
  have h21 : (P.p ^ P.α) ^ 2 < P.m → 16807 * (radical n) ^ 5 < n ^ 3 := fun h ↦ by
    simpa only [show 2 * 2 + 1 = 5 by decide, show 2 + 1 = 3 by decide,
      show (7 : ℕ) ^ 5 = 16807 by decide] using hparam 2 1 (by simpa only [pow_one] using h)
  have h31 : (P.p ^ P.α) ^ 3 < P.m → 823543 * (radical n) ^ 7 < n ^ 4 := fun h ↦ by
    simpa only [show 2 * 3 + 1 = 7 by decide, show 3 + 1 = 4 by decide,
      show (7 : ℕ) ^ 7 = 823543 by decide] using hparam 3 1 (by simpa only [pow_one] using h)
  have hα5_bound : 5 ≤ P.α → 6125 * (radical n) ^ 2 ≤ n := by
    intro hα5
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have h125 : 125 ≤ P.p ^ (P.α - 2) := by
      calc
        125 = 5 ^ 3 := by decide
        _ ≤ P.p ^ 3 := Nat.pow_le_pow_left hp5 3
        _ ≤ P.p ^ (P.α - 2) := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    have hp_split : P.p * P.p ^ (P.α - 2) = P.p ^ (P.α - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hmul : P.p * (6125 * (radical n) ^ 2) ≤ P.p * n := by
      calc
        P.p * (6125 * (radical n) ^ 2) = 49 * (P.p * 125) * (radical n) ^ 2 := by ring
        _ ≤ 49 * (P.p * P.p ^ (P.α - 2)) * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 49 (Nat.mul_le_mul_left P.p h125))
        _ = 49 * P.p ^ (P.α - 1) * (radical n) ^ 2 := by rw [hp_split]
        _ ≤ P.p * n := h49_full
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
  exact ⟨hparam, h21, h31, hα5_bound⟩

/-- **[Bloc 1 — T4]** Divisibilités des radicaux (`P.s ∣ rad(d) ∣ rad(m)`, `m / rad(m) ∣ u * v`,
`d / rad(d) ∣ u ^ 2`) et minorations inconditionnelles sur `P.u * P.v` et `P.u`. -/
theorem m_div_radical_dvd_uv_and_lower_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    P.s ∣ radical P.index ∧
    radical P.index ∣ radical P.m ∧
    (P.m / radical P.m) ∣ P.u * P.v ∧
    (P.index / radical P.index) ∣ P.u ^ 2 ∧
    7 ≤ P.u * P.v ∧
    (¬ (7 ∣ n) → 9 ≤ P.u * P.v) ∧
    (¬ (3 ∣ n) → 25 ≤ P.u * P.v) ∧
    ((P.α = 1 ∨ P.p ^ P.α < P.m) → 5 ≤ P.u) ∧
    (P.α = 1 → P.p < P.m → 7 ≤ P.u ∧ (¬ (3 ∣ n) → 11 ≤ P.u)) ∧
    (P.v = 1 → 7 ≤ P.u ∧ (¬ (7 ∣ n) → 9 ≤ P.u) ∧ (¬ (3 ∣ n) → 25 ≤ P.u)) := by
  have hm_pos : 0 < P.m := m_pos_sep P
  have hd_pos : 0 < P.index := index_pos_sep P
  have hs_rad : radical P.s = P.s := by
    unfold radical
    exact Nat.prod_primeFactors_of_squarefree P.hs_squarefree
  have hs_dvd_rad_d : P.s ∣ radical P.index := by
    rw [← hs_rad]
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun q hq ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨P.u ^ 2, rfl⟩, hd_pos.ne'⟩
  have hrad_d_dvd_rad_m : radical P.index ∣ radical P.m := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_d : q ∣ P.s * P.u ^ 2 := Nat.dvd_of_mem_primeFactors hq
    have hq_dvd_m : q ∣ P.m := by
      dsimp only [OddPerfectParams.m]
      rcases hq_prime.dvd_mul.mp hq_dvd_d with hqs | hqu2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqs P.u) P.v
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hqu2) P.s) P.v
    exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm_pos.ne'⟩
  have hrad_m_spec := radical_dvd_self hm_pos.ne'
  have hrad_d_spec := radical_dvd_self hd_pos.ne'
  have hm_div_dvd_uv : (P.m / radical P.m) ∣ P.u * P.v := by
    obtain ⟨t, ht_eq⟩ := dvd_trans hs_dvd_rad_d hrad_d_dvd_rad_m
    have hmul : P.s * (t * (P.m / radical P.m)) = P.s * (P.u * P.v) := by
      calc
        P.s * (t * (P.m / radical P.m)) = (P.s * t) * (P.m / radical P.m) := by ring
        _ = radical P.m * (P.m / radical P.m) := by rw [← ht_eq]
        _ = P.m := Nat.mul_div_cancel' hrad_m_spec.1
        _ = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
    exact ⟨t, by rw [mul_comm (P.m / radical P.m) t]; exact (Nat.mul_left_cancel P.hs_pos hmul).symm⟩
  have hd_div_dvd_u2 : (P.index / radical P.index) ∣ P.u ^ 2 := by
    obtain ⟨t, ht_eq⟩ := hs_dvd_rad_d
    have hmul : P.s * (t * (P.index / radical P.index)) = P.s * P.u ^ 2 := by
      calc
        P.s * (t * (P.index / radical P.index)) = (P.s * t) * (P.index / radical P.index) := by ring
        _ = radical P.index * (P.index / radical P.index) := by rw [← ht_eq]
        _ = P.index := Nat.mul_div_cancel' hrad_d_spec.1
        _ = P.s * P.u ^ 2 := rfl
    exact ⟨t, by rw [mul_comm (P.index / radical P.index) t]; exact (Nat.mul_left_cancel P.hs_pos hmul).symm⟩
  have huv_pos : 0 < P.u * P.v := Nat.mul_pos P.hu_pos P.hv_pos
  have hdiv_le_uv : P.m / radical P.m ≤ P.u * P.v := Nat.le_of_dvd huv_pos hm_div_dvd_uv
  have hkm_ge : ∀ c : ℕ, c * radical P.m ≤ P.m → c ≤ P.u * P.v := fun c hc ↦ by
    have hc_div : c ≤ P.m / radical P.m := by
      have hmul : c * radical P.m ≤ (P.m / radical P.m) * radical P.m := by
        rwa [Nat.div_mul_cancel hrad_m_spec.1]
      exact Nat.le_of_mul_le_mul_right hmul hrad_m_spec.2
    exact le_trans hc_div hdiv_le_uv
  have h7uv : 7 ≤ P.u * P.v := hkm_ge 7 (seven_mul_radical_m_le n hodd hperf P).1
  have h9uv : ¬ (7 ∣ n) → 9 ≤ P.u * P.v := fun h7 ↦
    hkm_ge 9 (nine_mul_radical_m_le_of_not_seven_dvd n hodd hperf P h7)
  have h25uv : ¬ (3 ∣ n) → 25 ≤ P.u * P.v := fun h3 ↦
    hkm_ge 25 (twentyfive_mul_radical_m_le_of_not_three_dvd n hodd hperf P h3)
  have hu_odd : Odd P.u := u_odd_sep hodd P
  have hv_odd : Odd P.v := v_odd_sep hodd P
  have h5u : (P.α = 1 ∨ P.p ^ P.α < P.m) → 5 ≤ P.u := by
    intro hcase
    have hvu : P.v < P.u := by
      rcases hcase with hα1 | hlt
      · exact (alpha_one_dris_window_unconditional n hodd hperf P hα1).1
      · exact (small_euler_power_unconditional_structure n hodd hperf P hlt).2.1
    by_contra hlt5
    have hu_mod := Nat.odd_iff.mp hu_odd
    have hv_mod := Nat.odd_iff.mp hv_odd
    have hv_pos := P.hv_pos
    have hu3 : P.u = 3 := by omega
    have hv1 : P.v = 1 := by omega
    rw [hu3, hv1] at h7uv
    omega
  have hα1_u : P.α = 1 → P.p < P.m → 7 ≤ P.u ∧ (¬ (3 ∣ n) → 11 ≤ P.u) := by
    intro hα1 hp_lt
    have h2v_le_u : 2 * P.v ≤ P.u := by
      by_contra hlt2v
      have hm_lt : P.m < P.p :=
        (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr (by omega)
      omega
    have hu_mod := Nat.odd_iff.mp hu_odd
    have hv_mod := Nat.odd_iff.mp hv_odd
    have hv_pos := P.hv_pos
    have h7u : 7 ≤ P.u := by
      by_contra hlt7
      have hu_cases : P.u = 3 ∨ P.u = 5 := by omega
      rcases hu_cases with hu3 | hu5
      · have hv1 : P.v = 1 := by omega
        rw [hu3, hv1] at h7uv
        omega
      · have hv1 : P.v = 1 := by omega
        rw [hu5, hv1] at h7uv
        omega
    have h11u : ¬ (3 ∣ n) → 11 ≤ P.u := by
      intro h3
      have h25 := h25uv h3
      have hu_ne9 : P.u ≠ 9 := by
        intro hu9
        apply h3
        have hu_dvd_n : P.u ∣ n := by
          conv_rhs => rw [P.hn_eq]
          have hu_dvd_m : P.u ∣ P.m := ⟨P.s * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
          exact dvd_mul_of_dvd_right (dvd_pow hu_dvd_m (by decide)) _
        exact dvd_trans (by rw [hu9]; decide : 3 ∣ P.u) hu_dvd_n
      by_contra hlt11
      have hu7 : P.u = 7 := by omega
      have hv_le3 : P.v ≤ 3 := by omega
      have hprod : P.u * P.v ≤ 21 := by
        rw [hu7]
        omega
      omega
    exact ⟨h7u, h11u⟩
  have hv1_branch : P.v = 1 → 7 ≤ P.u ∧ (¬ (7 ∣ n) → 9 ≤ P.u) ∧ (¬ (3 ∣ n) → 25 ≤ P.u) := by
    intro hv1
    rw [hv1, mul_one] at h7uv h9uv h25uv
    exact ⟨h7uv, h9uv, h25uv⟩
  exact ⟨hs_dvd_rad_d, hrad_d_dvd_rad_m, hm_div_dvd_uv, hd_div_dvd_u2,
    h7uv, h9uv, h25uv, h5u, hα1_u, hv1_branch⟩

private theorem alpha_one_m_lt_p_of_omega_index_eq_one_sep
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω1 : omega P.index = 1) : P.m < P.p := by
  have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hω1
  have hq_mem_d : q ∈ P.index.primeFactors := by
    rw [hq_pf]
    exact Finset.mem_singleton_self q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem_d
  have hq_odd : Odd q :=
    odd_of_dvd_odd_sep (index_odd_sep hodd P) (Nat.dvd_of_mem_primeFactors hq_mem_d)
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  set k : ℕ := P.index.factorization q
  have hd_eq_qk : P.index = q ^ k := by
    have hprod := Nat.prod_factorization_pow_eq_self (index_pos_sep P).ne'
    rw [Finsupp.prod, Nat.support_factorization, hq_pf, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hk_even : k % 2 = 0 := by
    by_contra hk_odd
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    rw [hk_eq] at hd_eq_qk
    exact alpha_one_index_ne_prime_pow_odd n hodd hperf P hα1 q (k / 2) hq_prime hd_eq_qk
  set b : ℕ := k / 2
  have hk_eq : k = 2 * b := by omega
  have hd_eq : P.index = q ^ (2 * b) := by rwa [hk_eq] at hd_eq_qk
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hb_eq0 : b = 0 := by omega
    rw [hb_eq0, mul_zero, pow_zero] at hd_eq
    omega
  have hs_dvd : P.s ∣ q ^ (2 * b) := ⟨P.u ^ 2, hd_eq.symm⟩
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hs_dvd
  have hj_le1 : j ≤ 1 := by
    by_contra hgt
    have hq2_dvd : q * q ∣ P.s := by
      rw [hj_eq, ← sq]
      exact pow_dvd_pow q (by omega : 2 ≤ j)
    exact hq_prime.not_isUnit (P.hs_squarefree q hq2_dvd)
  have hs1 : P.s = 1 := by
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · rwa [pow_zero] at hj_eq
    · exfalso
      rw [pow_one] at hj_eq
      have hmul_eq : q * P.u ^ 2 = q ^ (2 * b) := by
        calc
          q * P.u ^ 2 = P.s * P.u ^ 2 := by rw [hj_eq]
          _ = P.index := rfl
          _ = q ^ (2 * b) := hd_eq
      have hfact := congrArg (fun x ↦ x.factorization q) hmul_eq
      rw [Nat.factorization_mul hq_prime.ne_zero (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        hq_prime.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
        hq_prime.factorization_pow, Finsupp.single_eq_same] at hfact
      omega
  have hu_eq : P.u = q ^ b := by
    have hu2_eq : P.u ^ 2 = (q ^ b) ^ 2 := by
      calc
        P.u ^ 2 = P.s * P.u ^ 2 := by rw [hs1, one_mul]
        _ = P.index := rfl
        _ = q ^ (2 * b) := hd_eq
        _ = (q ^ b) ^ 2 := by rw [← pow_mul, mul_comm]
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hu2_eq
  have hm_eq : P.m = q ^ b * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, hu_eq, one_mul]
  have hq_mem_m : q ∈ P.m.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq_prime, ?_, (m_pos_sep P).ne'⟩
    rw [hm_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) P.v
  set e : ℕ := P.m.factorization q
  have hb_le_e : b ≤ e := by
    refine (hq_prime.pow_dvd_iff_le_factorization (m_pos_sep P).ne').mp ?_
    rw [hm_eq]
    exact dvd_mul_right (q ^ b) P.v
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * q ^ (2 * b) := by
    rw [sigma_m_sq_eq_pow_mul_index_sep P, hα1, pow_one, hd_eq]
  have hσq_dvd : σ 1 (q ^ (2 * e)) ∣ P.p * q ^ (2 * b) := by
    rw [← hσm_eq, sigma_m_sq_eq_prod_components_sep P]
    exact Finset.dvd_prod_of_mem _ hq_mem_m
  have hcop_σq : Nat.Coprime (σ 1 (q ^ (2 * e))) (q ^ (2 * b)) :=
    ((coprime_prime_sigma_one_prime_pow hq_prime (2 * e)).pow_left (2 * b)).symm
  have hσq_dvd_p : σ 1 (q ^ (2 * e)) ∣ P.p := hcop_σq.dvd_of_dvd_mul_right hσq_dvd
  have hq2e_lt_σ : q ^ (2 * e) < σ 1 (q ^ (2 * e)) := prime_pow_lt_sigma_sep hq_prime (by omega)
  have hp_eq : P.p = σ 1 (q ^ (2 * e)) := by
    rcases P.hp_prime.eq_one_or_self_of_dvd _ hσq_dvd_p with h1_eq | hself
    · have hge1 := Nat.one_le_pow (2 * e) q hq_prime.pos
      omega
    · exact hself.symm
  have hp1_eq : P.p + 1 = 2 * P.v ^ 2 := by
    have h := alpha_one_p_add_one_eq_sep P hα1
    rwa [hs1, mul_one] at h
  have hq_ndvd_p1 : ¬ (q ∣ P.p + 1) := by
    intro hq_dvd
    have hmod : (P.p + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
    have hp_mod : P.p % q = 1 := by
      rw [hp_eq]
      exact sigma_prime_pow_mod_self_sep hq_prime (2 * e)
    rw [Nat.add_mod, hp_mod] at hmod
    have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt hq_prime.one_lt
    have h2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega : 2 < q)
    rw [h1mod, show (1 : ℕ) + 1 = 2 by decide, h2mod] at hmod
    omega
  have hq_ndvd_v : ¬ (q ∣ P.v) := fun hqv ↦
    hq_ndvd_p1 (by rw [hp1_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqv (by decide)) 2)
  have he_eq_b : e = b := by
    have hfact : P.m.factorization q = (q ^ b).factorization q + P.v.factorization q := by
      rw [hm_eq, Nat.factorization_mul (pow_ne_zero b hq_prime.ne_zero) P.hv_pos.ne', add_apply]
    rw [hq_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_v, add_zero] at hfact
    exact hfact
  have hu2_lt : P.u ^ 2 < (2 * P.v) ^ 2 := by
    have h2v2_gt : P.u ^ 2 < 2 * P.v ^ 2 := by
      calc
        P.u ^ 2 = q ^ (2 * b) := by rw [hu_eq, ← pow_mul, mul_comm]
        _ = q ^ (2 * e) := by rw [he_eq_b]
        _ < σ 1 (q ^ (2 * e)) := hq2e_lt_σ
        _ = P.p := hp_eq.symm
        _ < P.p + 1 := Nat.lt_succ_self P.p
        _ = 2 * P.v ^ 2 := hp1_eq
    have hv2_pos : 0 < P.v ^ 2 := pow_pos P.hv_pos 2
    calc
      P.u ^ 2 < 2 * P.v ^ 2 := h2v2_gt
      _ < 4 * P.v ^ 2 := by omega
      _ = (2 * P.v) ^ 2 := by ring
  have hu2v : P.u < 2 * P.v := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hu2_lt
  exact (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu2v

/-- **[Bloc 1 — T5]** Caractérisation complète du régime de Dris (`P.p < P.m`) lorsque `P.α = 1` :
équivalences avec `2 * P.v ≤ P.u`, `2 * P.m ≤ P.index`, `2 ≤ omega P.index`, borne renforcée
`38611 ≤ P.index`, `8 * n < P.index ^ 3`, spécialisation `P.s = 1` (`197 ≤ P.u`, `2 ≤ omega P.u`)
et corollaire `P.v = 1 → P.p < P.m`. -/
theorem alpha_one_small_euler_power_characterization
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (P.p < P.m ↔ 2 * P.v ≤ P.u) ∧
    (P.p < P.m ↔ 2 * P.m ≤ P.index) ∧
    (P.m < P.p ↔ omega P.index = 1) ∧
    (P.p < P.m ↔ 2 ≤ omega P.index) ∧
    (P.p < P.m → 38611 ≤ P.index ∧ 38611 * P.p < 2 * P.m ^ 2 ∧ 8 * n < P.index ^ 3) ∧
    (P.p < P.m → P.s = 1 →
      P.p % 16 = 1 ∧ 17 ≤ P.p ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧ 2 ≤ omega P.u) ∧
    (P.v = 1 → P.p < P.m) := by
  have hp_ne_m : P.p ≠ P.m := by
    have h := euler_power_ne_square_root n P
    rwa [hα1, pow_one] at h
  have hband := dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1
  have h1 : P.p < P.m ↔ 2 * P.v ≤ P.u := by
    constructor
    · intro hlt
      by_contra hgt
      have hm_lt : P.m < P.p := hband.mpr (by omega)
      omega
    · intro h2v
      by_contra hle
      have hm_lt : P.m < P.p := by omega
      have hu2v : P.u < 2 * P.v := hband.mp hm_lt
      omega
  have h2 : P.p < P.m ↔ 2 * P.m ≤ P.index :=
    h1.trans (dris_ratio_equivalences_and_scaling n P 1).2.1.symm
  have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
  have hωd_pos : 1 ≤ omega P.index := by
    unfold omega
    exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have h3 : P.m < P.p ↔ omega P.index = 1 := by
    constructor
    · intro hm_lt
      obtain ⟨_, _, _, _, _, _, _, _, q, hq_mem, _, he2, _, _, hd_eq, _, _, _, _, _⟩ :=
        dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      unfold omega
      rw [hd_eq, Nat.primeFactors_prime_pow (by omega : 2 * P.m.factorization q ≠ 0) hq_prime,
        Finset.card_singleton]
    · exact alpha_one_m_lt_p_of_omega_index_eq_one_sep hodd hperf P hα1
  have h4 : P.p < P.m ↔ 2 ≤ omega P.index := by
    constructor
    · intro hp_lt
      by_contra hlt2
      have hω1 : omega P.index = 1 := by omega
      have hm_lt : P.m < P.p := h3.mpr hω1
      omega
    · intro hω2
      by_contra hle
      have hm_lt : P.m < P.p := by omega
      have hω1 : omega P.index = 1 := h3.mp hm_lt
      omega
  have h5 : P.p < P.m → 38611 ≤ P.index ∧ 38611 * P.p < 2 * P.m ^ 2 ∧ 8 * n < P.index ^ 3 := by
    intro hp_lt
    have h2m_le : 2 * P.m ≤ P.index := h2.mp hp_lt
    have hm_ge : 19305 ≤ P.m := m_ge_19305 n hodd hperf P
    have hd_odd : Odd P.index := index_odd_sep hodd P
    have hd_ge : 38611 ≤ P.index := by
      have := Nat.odd_iff.mp hd_odd
      omega
    have hprod_lt : 38611 * P.p < 2 * P.m ^ 2 := by
      have hσ := (sigma_m_sq_lt_two_mul_m_sq n P).2
      rw [hα1, pow_one] at hσ
      calc
        38611 * P.p ≤ P.index * P.p := Nat.mul_le_mul_right P.p hd_ge
        _ = P.p * P.index := mul_comm _ _
        _ < 2 * P.m ^ 2 := hσ
    have h8n_lt : 8 * n < P.index ^ 3 := by
      have hn_lt_m3 : n < P.m ^ 3 := by
        have hlt' : P.p ^ P.α < P.m := by rwa [hα1, pow_one]
        exact (small_euler_power_unconditional_structure n hodd hperf P hlt').2.2.2.2.2.2.2.1
      calc
        8 * n < 8 * P.m ^ 3 := Nat.mul_lt_mul_of_pos_left hn_lt_m3 (by decide)
        _ = (2 * P.m) ^ 3 := by ring
        _ ≤ P.index ^ 3 := Nat.pow_le_pow_left h2m_le 3
    exact ⟨hd_ge, hprod_lt, h8n_lt⟩
  have h6 : P.p < P.m → P.s = 1 →
      P.p % 16 = 1 ∧ 17 ≤ P.p ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧ 2 ≤ omega P.u := by
    intro hp_lt hs1
    have hp1_eq : P.p + 1 = 2 * P.v ^ 2 := by
      have h := alpha_one_p_add_one_eq_sep P hα1
      rwa [hs1, mul_one] at h
    have hv_odd : Odd P.v := v_odd_sep hodd P
    have hv2_mod8 : P.v ^ 2 % 8 = 1 := by
      have hv8 : P.v % 8 = 1 ∨ P.v % 8 = 3 ∨ P.v % 8 = 5 ∨ P.v % 8 = 7 := by
        have := Nat.odd_iff.mp hv_odd
        omega
      rw [sq, Nat.mul_mod]
      rcases hv8 with h | h | h | h <;> rw [h]
    have hp16 : P.p % 16 = 1 := by omega
    have hp17 : 17 ≤ P.p := by have := P.hp_prime.two_le; omega
    have hv3 : 3 ≤ P.v := by
      by_contra hlt3
      have hv_le2 : P.v ≤ 2 := by omega
      have hv2_le4 : P.v ^ 2 ≤ 4 := by
        calc
          P.v ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hv_le2 2
          _ = 4 := by decide
      omega
    have hd_eq_u2 : P.index = P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      rw [hs1, one_mul]
    have hd_ge : 38611 ≤ P.index := (h5 hp_lt).1
    have hu197 : 197 ≤ P.u := by
      by_contra hlt197
      have hu_le : P.u ≤ 196 := by omega
      have hu2_le : P.u ^ 2 ≤ 196 ^ 2 := Nat.pow_le_pow_left hu_le 2
      have h196 : 196 ^ 2 = 38416 := by decide
      omega
    have hωu2 : 2 ≤ omega P.u := by
      have hωd2 : 2 ≤ omega P.index := h4.mp hp_lt
      unfold omega at hωd2 ⊢
      rwa [hd_eq_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hωd2
    exact ⟨hp16, hp17, hv3, hu197, hωu2⟩
  have h7 : P.v = 1 → P.p < P.m := by
    intro hv1
    have h7u : 7 ≤ P.u := ((m_div_radical_dvd_uv_and_lower_bounds n hodd hperf P).2.2.2.2.2.2.2.2.2 hv1).1
    exact h1.mpr (by omega)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **[Bloc 1 — T6]** Contrôle exact de l'indice `P.index` et de `n` par la partie hors générateur
`m₀ = nonGeneratorPart P q₀` lorsque `P.α = 1` et `P.p ∣ σ 1 (q₀ ^ (2 * v_{q₀}(m)))`. -/
theorem alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    P.index.factorization q₀ = (σ 1 (m₀ ^ 2)).factorization q₀ ∧
    (q₀ ∣ P.index ↔ q₀ ∣ σ 1 (m₀ ^ 2)) ∧
    q₀ ∣ P.index ∧ q₀ ∣ σ 1 (m₀ ^ 2) ∧
    P.index ∣ m₀ ^ 2 * σ 1 (m₀ ^ 2) ∧
    m₀ ^ 2 < P.index ∧
    P.index < 2 * m₀ ^ 4 ∧
    n < 10 * m₀ ^ 12 ∧
    P.p * q₀ ^ (2 * P.m.factorization q₀) < 10 * m₀ ^ 10 ∧
    (P.p < P.m → n < m₀ ^ 12 ∧ P.p * q₀ ^ (2 * P.m.factorization q₀) < m₀ ^ 10) := by
  intro m₀
  set e₀ : ℕ := P.m.factorization q₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _, _, _, _, hσm₀_dvd_d, hm₀_sq_lt_σm₀,
      hσm₀_lt_2m₀_sq, _⟩ := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hd_pos : 0 < P.index := index_pos_sep P
  have hm₀_sq_pos : 0 < m₀ ^ 2 := pow_pos hm₀_pos 2
  have hσm₀_pos : 0 < σ 1 (m₀ ^ 2) := lt_trans hm₀_sq_pos hm₀_sq_lt_σm₀
  have hσq₀_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_prime]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hm2_eq : P.m ^ 2 = m₀ ^ 2 * q₀ ^ (2 * e₀) := by
    rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
  have hcop_sq : Nat.Coprime (m₀ ^ 2) (q₀ ^ (2 * e₀)) :=
    (hcop_q₀_m₀.symm.pow_left 2).pow_right (2 * e₀)
  have hσ_split : P.p * P.index = σ 1 (m₀ ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := by
    calc
      P.p * P.index = σ 1 (P.m ^ 2) := by rw [sigma_m_sq_eq_pow_mul_index_sep P, hα1, pow_one]
      _ = σ 1 (m₀ ^ 2 * q₀ ^ (2 * e₀)) := by rw [hm2_eq]
      _ = σ 1 (m₀ ^ 2) * σ 1 (q₀ ^ (2 * e₀)) :=
          isMultiplicative_sigma.map_mul_of_coprime hcop_sq
  have hfact_q₀ : P.index.factorization q₀ = (σ 1 (m₀ ^ 2)).factorization q₀ := by
    have hboth := congrArg (fun x ↦ x.factorization q₀) hσ_split
    rw [Nat.factorization_mul P.hp_prime.ne_zero hd_pos.ne', add_apply,
      Nat.factorization_mul hσm₀_pos.ne' hσq₀_pos.ne', add_apply] at hboth
    have hq₀_ne_p : q₀ ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀)
    have hq₀_ndvd_p : ¬ (q₀ ∣ P.p) := fun hd ↦
      hq₀_ne_p ((Nat.prime_dvd_prime_iff_eq hq₀_prime P.hp_prime).mp hd)
    have hq₀_ndvd_σq₀ : ¬ (q₀ ∣ σ 1 (q₀ ^ (2 * e₀))) :=
      hq₀_prime.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hq₀_prime (2 * e₀))
    rw [Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_p, zero_add,
      Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_σq₀, add_zero] at hboth
    exact hboth
  have hdvd_iff : q₀ ∣ P.index ↔ q₀ ∣ σ 1 (m₀ ^ 2) := by
    rw [hq₀_prime.dvd_iff_one_le_factorization hd_pos.ne',
      hq₀_prime.dvd_iff_one_le_factorization hσm₀_pos.ne', hfact_q₀]
  have hd_dvd_m2 : P.index ∣ m₀ ^ 2 * q₀ ^ (2 * e₀) := by
    rw [← hm2_eq]
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hd_dvd_prod : P.index ∣ m₀ ^ 2 * σ 1 (m₀ ^ 2) := by
    refine (Nat.factorization_le_iff_dvd hd_pos.ne' (Nat.mul_pos hm₀_sq_pos hσm₀_pos).ne').mp ?_
    intro r
    rw [Nat.factorization_mul hm₀_sq_pos.ne' hσm₀_pos.ne', add_apply]
    by_cases hr : r = q₀
    · rw [hr, hfact_q₀]
      exact Nat.le_add_left _ _
    · have hle_m2 : P.index.factorization r ≤ (m₀ ^ 2 * q₀ ^ (2 * e₀)).factorization r :=
        ((Nat.factorization_le_iff_dvd hd_pos.ne'
          (Nat.mul_pos hm₀_sq_pos (pow_pos hq₀_prime.pos (2 * e₀))).ne').mpr hd_dvd_m2) r
      rw [Nat.factorization_mul hm₀_sq_pos.ne' (pow_ne_zero (2 * e₀) hq₀_prime.ne_zero),
        add_apply, hq₀_prime.factorization_pow, Finsupp.single_eq_of_ne hr, add_zero] at hle_m2
      exact le_trans hle_m2 (Nat.le_add_right _ _)
  have hm₀_sq_lt_d : m₀ ^ 2 < P.index :=
    lt_of_lt_of_le hm₀_sq_lt_σm₀ (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
  have hq₀_dvd_d : q₀ ∣ P.index := by
    by_contra hndvd
    have hcop_dq : Nat.Coprime P.index (q₀ ^ (2 * e₀)) :=
      ((hq₀_prime.coprime_iff_not_dvd.mpr hndvd).pow_left (2 * e₀)).symm
    have hd_le : P.index ≤ m₀ ^ 2 :=
      Nat.le_of_dvd hm₀_sq_pos (hcop_dq.dvd_of_dvd_mul_right hd_dvd_m2)
    omega
  have hq₀_dvd_σm₀ : q₀ ∣ σ 1 (m₀ ^ 2) := hdvd_iff.mp hq₀_dvd_d
  have hd_lt_2m₀4 : P.index < 2 * m₀ ^ 4 := by
    calc
      P.index ≤ m₀ ^ 2 * σ 1 (m₀ ^ 2) := Nat.le_of_dvd (Nat.mul_pos hm₀_sq_pos hσm₀_pos) hd_dvd_prod
      _ < m₀ ^ 2 * (2 * m₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hσm₀_lt_2m₀_sq hm₀_sq_pos
      _ = 2 * m₀ ^ 4 := by ring
  have hd3_lt : P.index ^ 3 < 8 * m₀ ^ 12 := by
    calc
      P.index ^ 3 < (2 * m₀ ^ 4) ^ 3 := Nat.pow_lt_pow_left hd_lt_2m₀4 (by decide : 3 ≠ 0)
      _ = 8 * m₀ ^ 12 := by ring
  have hn_lt_10 : n < 10 * m₀ ^ 12 := by
    have h4n := (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).1
    have h4 : 4 * n < 4 * (10 * m₀ ^ 12) := by
      calc
        4 * n < 5 * P.index ^ 3 := h4n
        _ < 5 * (8 * m₀ ^ 12) := Nat.mul_lt_mul_of_pos_left hd3_lt (by decide)
        _ = 4 * (10 * m₀ ^ 12) := by ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hn_split : n = m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀))
    rw [hα1, pow_one, hm2_eq]
    ring
  have hpq_lt_10 : P.p * q₀ ^ (2 * e₀) < 10 * m₀ ^ 10 := by
    have hmul : m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) < m₀ ^ 2 * (10 * m₀ ^ 10) := by
      calc
        m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) = n := hn_split.symm
        _ < 10 * m₀ ^ 12 := hn_lt_10
        _ = m₀ ^ 2 * (10 * m₀ ^ 10) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hsmall_branch : P.p < P.m → n < m₀ ^ 12 ∧ P.p * q₀ ^ (2 * e₀) < m₀ ^ 10 := by
    intro hp_lt
    have h8n : 8 * n < P.index ^ 3 :=
      ((alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.2.1 hp_lt).2.2
    have hn_lt : n < m₀ ^ 12 := Nat.lt_of_mul_lt_mul_left (lt_trans h8n hd3_lt)
    have hpq_lt : P.p * q₀ ^ (2 * e₀) < m₀ ^ 10 := by
      have hmul : m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) < m₀ ^ 2 * m₀ ^ 10 := by
        calc
          m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) = n := hn_split.symm
          _ < m₀ ^ 12 := hn_lt
          _ = m₀ ^ 2 * m₀ ^ 10 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨hn_lt, hpq_lt⟩
  exact ⟨hfact_q₀, hdvd_iff, hq₀_dvd_d, hq₀_dvd_σm₀, hd_dvd_prod, hm₀_sq_lt_d, hd_lt_2m₀4,
    hn_lt_10, hpq_lt_10, hsmall_branch⟩

/-- **[Bloc 1 — T7]** Finitude inconditionnelle des nombres parfaits impairs vérifiant
`P.p ^ P.α < P.m ∧ P.index ≤ D`, vacuité pour `D ≤ 30888`, et finitude inconditionnelle pour
`P.α = 1` à `nonGeneratorPart P q₀ ≤ M` bornée. -/
theorem small_euler_power_unconditional_finiteness (D M : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.p ^ P.α < P.m ∧ P.index ≤ D}.Finite ∧
    (D ≤ 30888 →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.p ^ P.α < P.m ∧ P.index ≤ D} = ∅) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ nonGeneratorPart P q₀ ≤ M}.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Set.finite_lt_nat (D ^ 3)).subset ?_
    rintro n ⟨hodd, hperf, P, hlt, hd_le⟩
    have hn_lt : n < P.index ^ 3 :=
      (small_euler_power_unconditional_structure n hodd hperf P hlt).2.2.2.2.2.2.2.2.2.2.2.2.1
    exact lt_of_lt_of_le hn_lt (Nat.pow_le_pow_left hd_le 3)
  · intro hD
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro n ⟨hodd, hperf, P, hlt, hd_le⟩
    have hd_ge : 30889 ≤ P.index :=
      (small_euler_power_unconditional_structure n hodd hperf P hlt).2.2.2.2.2.1
    omega
  · refine (Set.finite_lt_nat (10 * M ^ 12)).subset ?_
    rintro n ⟨hodd, hperf, P, hα1, q₀, hq₀, hp_dvd, hm₀_le⟩
    have hn_lt : n < 10 * (nonGeneratorPart P q₀) ^ 12 :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.2.2.2.2.2.2.1
    exact lt_of_lt_of_le hn_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hm₀_le 12))

/-- **[Bloc 1 — T8]** Réduction directe vers `GoalNoOddPerfectSmallEulerPowerStmt` (Verrou C) :
toute borne uniforme `P.index ≤ D` dans le régime `P.p ^ P.α < P.m` couplée à une élimination
finie sous `D ^ 3` ferme intégralement le Verrou C. -/
theorem no_odd_perfect_small_euler_power_of_index_bound (D : ℕ)
    (hBound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → P.index ≤ D)
    (hBelow : GoalNoOddPerfectBelowStmt (D ^ 3)) :
    GoalNoOddPerfectSmallEulerPowerStmt := by
  intro n hodd hperf P hlt
  have hd_le : P.index ≤ D := hBound n hodd hperf P hlt
  have hn_lt : n < P.index ^ 3 :=
    (small_euler_power_unconditional_structure n hodd hperf P hlt).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact hBelow n (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_left hd_le 3)) hodd hperf

/-- **[Bloc 1 — T9]** Couplage symbolique avec `OchemRaoLowerBoundStmt` (`10 ^ 1500 < n`) dans le
régime `P.p ^ P.α < P.m` : `10 ^ 500 < P.m`, `10 ^ 500 < P.index` et, pour `P.α = 1`,
`2 * 10 ^ 500 < P.index`. -/
theorem small_euler_power_ochem_rao_bounds (hOR : OchemRaoLowerBoundStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hlt : P.p ^ P.α < P.m) :
    10 ^ 500 < P.m ∧ 10 ^ 500 < P.index ∧ (P.α = 1 → 2 * 10 ^ 500 < P.index) := by
  have hstruct := small_euler_power_unconditional_structure n hodd hperf P hlt
  have hn_gt : 10 ^ 1500 < n := (hOR n hodd hperf).1
  have hm3_gt : (10 ^ 500) ^ 3 < P.m ^ 3 := by
    calc
      (10 ^ 500) ^ 3 = 10 ^ (500 * 3) := (pow_mul 10 500 3).symm
      _ = 10 ^ 1500 := by rw [show 500 * 3 = 1500 by decide]
      _ < n := hn_gt
      _ < P.m ^ 3 := hstruct.2.2.2.2.2.2.2.1
  have hm_gt : 10 ^ 500 < P.m := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hm3_gt
  have hd_gt : 10 ^ 500 < P.index := lt_trans hm_gt hstruct.2.2.2.1
  refine ⟨hm_gt, hd_gt, fun hα1 ↦ ?_⟩
  have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
  have h2m_le : 2 * P.m ≤ P.index :=
    (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.1.mp hp_lt
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hm_gt (by decide : 0 < 2)) h2m_le

/-! ### Auxiliaires privés pour Blocs 2–3 (`_sep`) -/

private theorem exists_effective_abc_of_abc_sep (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem radical_le_prod_filter_prime_sep {M : ℕ} {S : Finset ℕ}
    (hsub : M.primeFactors ⊆ S) :
    radical M ≤ ∏ q ∈ S.filter Nat.Prime, q := by
  unfold radical
  refine Finset.prod_le_prod_of_subset_of_one_le (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  · exact (Finset.mem_filter.mp hq).2.one_le

private theorem finite_of_bounded_radical_index_bound_sep
    (hAll : ∀ R : ℕ, ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B)
    (R : ℕ) (S : Finset ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite := by
  obtain ⟨B₁, hB₁⟩ := hAll R
  obtain ⟨B₂, hB₂⟩ := hAll (∏ q ∈ S.filter Nat.Prime, q)
  refine ⟨(Set.finite_lt_nat B₁).subset ?_, (Set.finite_lt_nat B₂).subset ?_⟩
  · rintro n ⟨hodd, hperf, P, hrad⟩
    exact hB₁ n hodd hperf P hrad
  · rintro n ⟨hodd, hperf, P, hsub⟩
    exact hB₂ n hodd hperf P (radical_le_prod_filter_prime_sep hsub)

private theorem per_component_abc_eps_sep (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {n q Rq : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (hRq_le : radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤ Rq)
    {ε : ℝ} (hε : 0 < ε) :
    (q : ℝ) ^ (2 * (P.m.factorization q : ℝ) - 1 - 2 * ε) < K ε * (Rq : ℝ) ^ (1 + ε) := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have habc := (per_component_abc_bound K hABC n hodd hperf P q hq ε hε).1
  have hrad_nat : q * (q - 1) * radical (σ 1 (q ^ (2 * e))) ≤ q ^ 2 * Rq := by
    calc
      q * (q - 1) * radical (σ 1 (q ^ (2 * e)))
        ≤ q * q * Rq :=
          Nat.mul_le_mul (Nat.mul_le_mul_left q (Nat.sub_le q 1)) hRq_le
      _ = q ^ 2 * Rq := by ring
  have hrad_r : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (Rq : ℝ) := by
    have hcast : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ ((q ^ 2 * Rq : ℕ) : ℝ) := by
      exact_mod_cast hrad_nat
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  have hrpow_le : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) ≤
      (q : ℝ) ^ (2 + 2 * ε) * (Rq : ℝ) ^ (1 + ε) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg Rq),
      ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_rpos.le] at h1
    have hexp : ((2 : ℕ) : ℝ) * (1 + ε) = 2 + 2 * ε := by push_cast; ring
    rwa [hexp] at h1
  have hcomb :
      (q : ℝ) ^ (2 * (e : ℝ) - 1 - 2 * ε) * (q : ℝ) ^ (2 + 2 * ε) <
        (K ε * (Rq : ℝ) ^ (1 + ε)) * (q : ℝ) ^ (2 + 2 * ε) := by
    have hL : (q : ℝ) ^ (2 * (e : ℝ) - 1 - 2 * ε) * (q : ℝ) ^ (2 + 2 * ε) =
        (q : ℝ) ^ (2 * e + 1) := by
      rw [← Real.rpow_add hq_rpos]
      have hexp : (2 * (e : ℝ) - 1 - 2 * ε) + (2 + 2 * ε) = ((2 * e + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    calc
      (q : ℝ) ^ (2 * (e : ℝ) - 1 - 2 * ε) * (q : ℝ) ^ (2 + 2 * ε)
        = (q : ℝ) ^ (2 * e + 1) := hL
      _ < K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) := habc
      _ ≤ K ε * ((q : ℝ) ^ (2 + 2 * ε) * (Rq : ℝ) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
      _ = (K ε * (Rq : ℝ) ^ (1 + ε)) * (q : ℝ) ^ (2 + 2 * ε) := by ring
  exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hq_rpos _).le

private theorem per_component_abc_one_sixth_sep (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {n q Rq : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (hRq_le : radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤ Rq) :
    (q : ℝ) ^ (12 * P.m.factorization q - 8) < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 ∧
    (q : ℝ) ^ (2 * P.m.factorization q) < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 ∧
    (q : ℝ) ^ 4 < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 ∧
    (2 ≤ P.m.factorization q →
      ((q ^ P.m.factorization q : ℕ) : ℝ) ^ 8 < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7) := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization (m_pos_sep P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have habc := (per_component_abc_bound K hABC n hodd hperf P q hq (1 / 6) (by norm_num)).1
  have hrad_nat : q * (q - 1) * radical (σ 1 (q ^ (2 * e))) ≤ q ^ 2 * Rq := by
    calc
      q * (q - 1) * radical (σ 1 (q ^ (2 * e)))
        ≤ q * q * Rq :=
          Nat.mul_le_mul (Nat.mul_le_mul_left q (Nat.sub_le q 1)) hRq_le
      _ = q ^ 2 * Rq := by ring
  have hrad_r : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (Rq : ℝ) := by
    have hcast : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ ((q ^ 2 * Rq : ℕ) : ℝ) := by
      exact_mod_cast hrad_nat
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  have hstep : (q : ℝ) ^ (2 * e + 1) < K (1 / 6) * ((q : ℝ) ^ 2 * (Rq : ℝ)) ^ ((7 : ℝ) / 6) := by
    have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
    rw [h76] at habc
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 7 / 6)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have hpow6 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 6 ≠ 0)
  have hL6 : ((q : ℝ) ^ (2 * e + 1)) ^ 6 = (q : ℝ) ^ (12 * e - 8) * (q : ℝ) ^ 14 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hR6 : (K (1 / 6) * ((q : ℝ) ^ 2 * (Rq : ℝ)) ^ ((7 : ℝ) / 6)) ^ 6 =
      (K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7) * (q : ℝ) ^ 14 := by
    rw [mul_pow, ← Real.rpow_natCast (((q : ℝ) ^ 2 * (Rq : ℝ)) ^ ((7 : ℝ) / 6)) 6,
      ← Real.rpow_mul (by positivity)]
    have h7 : (7 : ℝ) / 6 * (6 : ℕ) = (7 : ℕ) := by norm_num
    rw [h7, Real.rpow_natCast, mul_pow, ← pow_mul]
    ring
  rw [hL6, hR6] at hpow6
  have hmain : (q : ℝ) ^ (12 * e - 8) < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 :=
    lt_of_mul_lt_mul_right hpow6 (by positivity)
  have h2e : (q : ℝ) ^ (2 * e) < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 :=
    lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega)) hmain
  have h4 : (q : ℝ) ^ 4 < K (1 / 6) ^ 6 * (Rq : ℝ) ^ 7 :=
    lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega)) hmain
  refine ⟨hmain, h2e, h4, fun he2 ↦ ?_⟩
  rw [Nat.cast_pow, ← pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega)) hmain

private theorem bounded_radical_index_bound_core_sep (R B₁ B_p B₂ : ℕ)
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (hcomp_no_p : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → ∀ q ∈ P.m.primeFactors,
        ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) → q ^ (2 * P.m.factorization q) < B₁)
    (heuler : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → radical P.index ≤ R → P.p ^ P.α < B_p)
    (hcomp_all : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → radical P.index ≤ R → P.p ≤ B_p →
      ∀ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) < B₂) :
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n ≤ max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) := by
  intro n hodd hperf P hrad
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hcases with hα1 | hα5
  · obtain ⟨q₀, hq₀, hp_dvd, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hm₀_le : nonGeneratorPart P q₀ ≤ B₁ ^ B₁ := by
      refine le_pow_self_of_prime_pow_lt_sep hm₀_pos hB₁ fun q hq ↦ ?_
      have hq_erase : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hq
      rcases Finset.mem_erase.mp hq_erase with ⟨hq_ne, hq_m⟩
      rw [hm₀_fact q hq]
      exact hcomp_no_p n hodd hperf P hrad q hq_m (fun hdvd ↦ hq_ne (huniq q hq_m hdvd))
    have hn_lt : n < 10 * (nonGeneratorPart P q₀) ^ 12 :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.2.2.2.2.2.2.1
    have hn_le : n ≤ 10 * (B₁ ^ B₁) ^ 12 :=
      le_of_lt (lt_of_lt_of_le hn_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hm₀_le 12)))
    exact le_trans hn_le (le_max_left _ _)
  · have hpα_lt : P.p ^ P.α < B_p := heuler n hodd hperf P hα5 hrad
    have hp_le : P.p ≤ B_p := by
      have hp_le_pow : P.p ≤ P.p ^ P.α := by
        calc
          P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact le_trans hp_le_pow (le_of_lt hpα_lt)
    have hm_le : P.m ≤ B₂ ^ B₂ :=
      le_pow_self_of_prime_pow_lt_sep (m_pos_sep P) hB₂ (hcomp_all n hodd hperf P hα5 hrad hp_le)
    have hn_le : n ≤ B_p * (B₂ ^ B₂) ^ 2 := by
      rw [P.hn_eq]
      exact Nat.mul_le_mul (le_of_lt hpα_lt) (Nat.pow_le_pow_left hm_le 2)
    exact le_trans hn_le (le_max_right _ _)

/-! ### Bloc 2 — Bornes *abc* (`EffectiveABC`, `ABC`, `NTermABC`) et finitude -/

/-- **[Bloc 2 — T10]** Bornes *abc* par composante primaire `q ∈ P.m.primeFactors` contrôlées
uniquement par `radical P.index` (et `P.p * radical P.index` pour le générateur). -/
theorem per_component_abc_radical_index_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : ℕ) (hq : q ∈ P.m.primeFactors) :
    (∀ ε : ℝ, 0 < ε →
      (q : ℝ) ^ (2 * (P.m.factorization q : ℝ) - 1 - 2 * ε) <
        K ε * ((P.p * radical P.index : ℕ) : ℝ) ^ (1 + ε) ∧
      (¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
        (q : ℝ) ^ (2 * (P.m.factorization q : ℝ) - 1 - 2 * ε) <
          K ε * (radical P.index : ℝ) ^ (1 + ε))) ∧
    (q : ℝ) ^ (12 * P.m.factorization q - 8) <
      K (1 / 6) ^ 6 * ((P.p * radical P.index : ℕ) : ℝ) ^ 7 ∧
    (q : ℝ) ^ (2 * P.m.factorization q) <
      K (1 / 6) ^ 6 * ((P.p * radical P.index : ℕ) : ℝ) ^ 7 ∧
    (¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      (q : ℝ) ^ (12 * P.m.factorization q - 8) < K (1 / 6) ^ 6 * (radical P.index : ℝ) ^ 7 ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K (1 / 6) ^ 6 * (radical P.index : ℝ) ^ 7 ∧
      (q : ℝ) ^ 4 < K (1 / 6) ^ 6 * (radical P.index : ℝ) ^ 7 ∧
      (2 ≤ P.m.factorization q →
        ((q ^ P.m.factorization q : ℕ) : ℝ) ^ 8 < K (1 / 6) ^ 6 * (radical P.index : ℝ) ^ 7)) := by
  obtain ⟨hrad_dvd_pd, hno_p⟩ := radical_sigma_component_dvd_index n P q hq
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self (index_pos_sep P).ne').2
  have hrad_le_pd : radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤ P.p * radical P.index :=
    Nat.le_of_dvd (Nat.mul_pos P.hp_prime.pos hrad_d_pos) hrad_dvd_pd
  have hrad_le_d : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤ radical P.index := fun hndvd ↦
    Nat.le_of_dvd hrad_d_pos (hno_p hndvd).2
  have h16_pd := per_component_abc_one_sixth_sep K hABC hodd hperf P hq hrad_le_pd
  refine ⟨fun ε hε ↦ ⟨per_component_abc_eps_sep K hABC hodd hperf P hq hrad_le_pd hε,
      fun hndvd ↦ per_component_abc_eps_sep K hABC hodd hperf P hq (hrad_le_d hndvd) hε⟩,
    h16_pd.1, h16_pd.2.1, fun hndvd ↦
      per_component_abc_one_sixth_sep K hABC hodd hperf P hq (hrad_le_d hndvd)⟩

private theorem bounded_radical_index_abc_explicit_sep (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ)) :
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n ≤ max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hmax_eq : ((max R 1 : ℕ) : ℝ) = (max R 1 : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
  refine bounded_radical_index_bound_core_sep R B₁ B_p B₂ hB₁_pos hB₂_pos ?_ ?_ ?_
  · intro n hodd hperf P hrad q hq hndvd
    have hcomp := ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq).2.2.2 hndvd).2.1
    have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
      rw [← hmax_eq]
      exact_mod_cast le_trans hrad (le_max_left R 1)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
    have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
      rw [Nat.cast_pow]
      exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
        hB₁
    exact Nat.cast_lt.mp hlt
  · intro n hodd hperf P hα5 hrad
    have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
    have hs_dvd_rad : P.s ∣ radical P.index :=
      (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
    have hs_le_R' : (P.s : ℝ) ≤ (max R 1 : ℝ) := by
      have hrad_pos : 0 < radical P.index := (radical_dvd_self (index_pos_sep P).ne').2
      rw [← hmax_eq]
      exact_mod_cast le_trans (Nat.le_of_dvd hrad_pos hs_dvd_rad) (le_trans hrad (le_max_left R 1))
    have hpα_le_lhs : ((P.p ^ P.α : ℕ) : ℝ) ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by
      have hpow_nat : P.p ^ P.α ≤ (P.p ^ P.α) ^ 9 := by
        calc
          P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
          _ ≤ (P.p ^ P.α) ^ 9 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by exact_mod_cast hpow_nat
      calc
        ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
            mul_le_mul (by norm_num) h1 (Nat.cast_nonneg _) (by positivity)
    have hlt : ((P.p ^ P.α : ℕ) : ℝ) < (B_p : ℝ) :=
      lt_trans (lt_of_le_of_lt hpα_le_lhs (lt_of_lt_of_le hpα9
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_R' 35)
          (pow_nonneg hK_pos.le 60)))) hBp
    exact Nat.cast_lt.mp hlt
  · intro n hodd hperf P _ hrad hp_le q hq
    have hcomp := (per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq).2.2.1
    have hprod_le : ((P.p * radical P.index : ℕ) : ℝ) ≤ ((B_p * max R 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hp_le (le_trans hrad (le_max_left R 1))
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 7
    have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₂ : ℝ) := by
      rw [Nat.cast_pow]
      exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
        hB₂
    exact Nat.cast_lt.mp hlt

/-- **[Bloc 2 — T11]** Borne effective explicite `n < B` sous `EffectiveABCConjectureStmt K`
dès que seul le **radical** de l'indice `radical P.index ≤ R` est borné (tous `α`). -/
theorem bounded_radical_index_odd_perfect_effective_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  have hB₁_gt : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
    lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  have hB_p_gt : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
    lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  have hB₂_gt : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
    lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  exact Nat.lt_succ_of_le
    (bounded_radical_index_abc_explicit_sep K hABC R B₁ B_p B₂ (le_max_right _ _) hB₁_gt hB_p_gt
      (le_max_right _ _) hB₂_gt n hodd hperf P hrad)

/-- **[Bloc 2 — T12]** Finitude (sous `EffectiveABC`, `ABC` et `NTermABC`) des nombres parfaits
impairs dont le radical de l'indice `radical P.index ≤ R` est borné ou dont le support premier de
l'indice `P.index.primeFactors ⊆ S` est fixé (tous `α`). -/
theorem bounded_radical_index_and_primeFactors_finite_of_abc (R : ℕ) (S : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        radical P.index ≤ R → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite) := by
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite :=
    fun K hABC ↦ finite_of_bounded_radical_index_bound_sep
      (bounded_radical_index_odd_perfect_effective_bound K hABC) R S
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_sep hABC
    exact heff K hEff
  · have hEff := effective_abc_of_nterm_abc K hNT
    exact ⟨bounded_radical_index_odd_perfect_effective_bound (K 3) hEff R, heff (K 3) hEff⟩

/-- **[Bloc 2 — T13]** Couplage dans le régime `5 ≤ P.α` et `P.p ^ P.α < P.m` sous *abc* effectif,
incluant la borne absolue `128 ^ 20 * P.p ^ P.α < K (1 / 6) ^ 240` dès que `P.s ^ 4 ≤ P.p ^ P.α`. -/
theorem small_euler_power_alpha_ge_five_abc_coupling (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hlt : P.p ^ P.α < P.m) :
    512 * n < 125 * P.index ^ 3 ∧
    30889 ≤ P.index ∧
    128 * 7 ^ 7 * (P.p : ℝ) ^ (5 * P.α - 16) < K (1 / 6) ^ 12 * (P.m : ℝ) ^ 7 ∧
    (P.s ^ 4 ≤ P.p ^ P.α → 128 ^ 20 * ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 6) ^ 240) := by
  have hstruct := small_euler_power_unconditional_structure n hodd hperf P hlt
  have habc := alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5
  refine ⟨hstruct.2.2.2.2.2.2.2.2.2.2.1, hstruct.2.2.2.2.2.1,
    habc.2.2.2.2.2.2.2.1, fun hs4 ↦ ?_⟩
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hpα9 := habc.2.2.2.1
  have hpow4 := pow_lt_pow_left₀ hpα9 (by positivity) (by decide : 4 ≠ 0)
  have hs4_r : (P.s : ℝ) ^ 4 ≤ ((P.p ^ P.α : ℕ) : ℝ) := by
    have hcast : ((P.s ^ 4 : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hs4
    simpa only [Nat.cast_pow] using hcast
  have hs140 : ((P.s : ℝ) ^ 4) ^ 35 ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 35 :=
    pow_le_pow_left₀ (by positivity) hs4_r 35
  have hcomb :
      (128 ^ 20 * ((P.p ^ P.α : ℕ) : ℝ)) * ((P.p ^ P.α : ℕ) : ℝ) ^ 35 <
        K (1 / 6) ^ 240 * ((P.p ^ P.α : ℕ) : ℝ) ^ 35 := by
    calc
      (128 ^ 20 * ((P.p ^ P.α : ℕ) : ℝ)) * ((P.p ^ P.α : ℕ) : ℝ) ^ 35
        = (128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9) ^ 4 := by ring
      _ < (K (1 / 6) ^ 60 * (P.s : ℝ) ^ 35) ^ 4 := hpow4
      _ = K (1 / 6) ^ 240 * ((P.s : ℝ) ^ 4) ^ 35 := by ring
      _ ≤ K (1 / 6) ^ 240 * ((P.p ^ P.α : ℕ) : ℝ) ^ 35 :=
          mul_le_mul_of_nonneg_left hs140 (pow_nonneg hK_pos.le 240)
  have hpα_pos : (0 : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos P.hp_prime.pos P.α)
  exact lt_of_mul_lt_mul_right hcomb (pow_pos hpα_pos 35).le

/-- **[Bloc 2 — T14]** Réduction globale vers `OddPerfectTarget` sous *abc* effectif, une unique
borne d'élimination finie `GoalNoOddPerfectBelowStmt B` et une borne uniforme sur
`radical P.index`. -/
theorem no_odd_perfect_of_bounded_radical_index_and_abc (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hRad : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_le := bounded_radical_index_abc_explicit_sep K hABC R B₁ B_p B₂ hB₁_pos hB₁ hBp
    hB₂_pos hB₂ n hodd hperf P (hRad n hodd hperf P)
  exact hBelow n (lt_of_le_of_lt hn_le hB) hodd hperf

/-- **[Bloc 2 — T15]** Réduction ciblée vers `GoalNoOddPerfectSmallEulerPowerStmt` (Verrou C)
sous *abc* effectif, une unique borne d'élimination finie `GoalNoOddPerfectBelowStmt B` et une
borne uniforme sur `radical P.index` dans le régime `P.p ^ P.α < P.m`. -/
theorem no_odd_perfect_small_euler_power_of_bounded_radical_index_and_abc (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hRad : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → radical P.index ≤ R) :
    GoalNoOddPerfectSmallEulerPowerStmt := by
  intro n hodd hperf P hlt
  have hn_le := bounded_radical_index_abc_explicit_sep K hABC R B₁ B_p B₂ hB₁_pos hB₁ hBp
    hB₂_pos hB₂ n hodd hperf P (hRad n hodd hperf P hlt)
  exact hBelow n (lt_of_le_of_lt hn_le hB) hodd hperf

/-! ### Bloc 3 — `BakerExplicitABCStmt` et filtre anti-*spoof* -/

/-- **[Bloc 3 — T16]** Borne par composante primaire sous `BakerExplicitABCStmt` avec élimination
complète de `omega` via `pow_omega_le_pow_self_mul_radical` à `ε = 1 / 6` (`B = 46656 = 6 ^ 6`,
constante `C₁` 100 % symbolique). -/
theorem baker_per_component_elim_omega_bound (hBaker : BakerExplicitABCStmt) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ∀ q ∈ P.m.primeFactors,
          (q : ℝ) ^ (12 * P.m.factorization q - 10) <
            C₁ * ((P.p * radical P.index : ℕ) : ℝ) ^ 8 ∧
          (q : ℝ) ^ (2 * P.m.factorization q) <
            C₁ * ((P.p * radical P.index : ℕ) : ℝ) ^ 8 ∧
          (¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
            (q : ℝ) ^ (12 * P.m.factorization q - 10) < C₁ * (radical P.index : ℝ) ^ 8 ∧
            (q : ℝ) ^ (2 * P.m.factorization q) < C₁ * (radical P.index : ℝ) ^ 8 ∧
            (q : ℝ) ^ 2 < C₁ * (radical P.index : ℝ) ^ 8) := by
  obtain ⟨C, hC_pos, hBaker_ineq⟩ := hBaker
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 46656 := ⟨46656, rfl⟩
  have hB_ge1 : 1 ≤ B := by rw [hB_eq]; decide
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = C ^ 6 * (B : ℝ) ^ B := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by
    rw [hC₁_eq]
    have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    positivity
  have h66 : (6 : ℝ) ^ 6 = (B : ℝ) := by rw [hB_eq]; norm_num
  have hcore : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, ∀ Rq : ℕ,
        radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤ Rq →
        (q : ℝ) ^ (12 * P.m.factorization q - 10) < C₁ * (Rq : ℝ) ^ 8 ∧
        (q : ℝ) ^ (2 * P.m.factorization q) < C₁ * (Rq : ℝ) ^ 8 ∧
        (q : ℝ) ^ 2 < C₁ * (Rq : ℝ) ^ 8 := by
    intro n hodd _ P q hq Rq hRq_le
    set e : ℕ := P.m.factorization q
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have he1 : 1 ≤ e :=
      (hq_prime.dvd_iff_one_le_factorization (m_pos_sep P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq_odd : Odd q := odd_of_dvd_odd_sep hodd (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _)
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
    have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
      rw [sigma_one_prime_pow hq_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hb_pos : 0 < (q - 1) * σ 1 (q ^ (2 * e)) := Nat.mul_pos (by omega) hσ_pos
    have heq : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
    set M : ℕ := 1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)
    have hrad_M_le : radical M ≤ q ^ 2 * Rq := by
      dsimp only [M]
      rw [one_mul]
      have h1 := radical_mul_le hb_pos.ne' (pow_ne_zero (2 * e + 1) hq_prime.ne_zero)
      have h2 := radical_mul_le (by omega : q - 1 ≠ 0) hσ_pos.ne'
      have hq1_le : radical (q - 1) ≤ q - 1 :=
        Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1
      have hqp_le : radical (q ^ (2 * e + 1)) ≤ q :=
        le_trans (radical_pow_le (2 * e + 1))
          (Nat.le_of_dvd hq_prime.pos (radical_dvd_self hq_prime.ne_zero).1)
      calc
        radical ((q - 1) * σ 1 (q ^ (2 * e)) * q ^ (2 * e + 1))
          ≤ radical ((q - 1) * σ 1 (q ^ (2 * e))) * radical (q ^ (2 * e + 1)) := h1
        _ ≤ (radical (q - 1) * radical (σ 1 (q ^ (2 * e)))) * q := Nat.mul_le_mul h2 hqp_le
        _ ≤ ((q - 1) * Rq) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul hq1_le hRq_le)
        _ ≤ (q * Rq) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right Rq (Nat.sub_le q 1))
        _ = q ^ 2 * Rq := by ring
    have hb := hBaker_ineq (1 / 6) (by norm_num) 1 ((q - 1) * σ 1 (q ^ (2 * e)))
      (q ^ (2 * e + 1)) Nat.one_pos hb_pos heq (Nat.coprime_one_left _)
    have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
    have hinv : ((1 : ℝ) / 6) ^ (-(omega M : ℤ)) = (6 : ℝ) ^ omega M := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
    change ((q ^ (2 * e + 1) : ℕ) : ℝ) <
      C * ((1 : ℝ) / 6) ^ (-(omega M : ℤ)) * (radical M : ℝ) ^ (1 + (1 : ℝ) / 6) at hb
    rw [Nat.cast_pow, h76, hinv] at hb
    have hpow6 := pow_lt_pow_left₀ hb (by positivity) (by decide : 6 ≠ 0)
    have hL6 : ((q : ℝ) ^ (2 * e + 1)) ^ 6 = (q : ℝ) ^ (12 * e - 10) * (q : ℝ) ^ 16 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h6W : ((6 : ℝ) ^ omega M) ^ 6 = (B : ℝ) ^ omega M := by
      rw [← pow_mul, mul_comm (omega M) 6, pow_mul, h66]
    have hrad7 : ((radical M : ℝ) ^ ((7 : ℝ) / 6)) ^ (6 : ℕ) = (radical M : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast ((radical M : ℝ) ^ ((7 : ℝ) / 6)) 6,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h7 : (7 : ℝ) / 6 * (6 : ℕ) = (7 : ℕ) := by norm_num
      rw [h7, Real.rpow_natCast]
    have hBW_r : (B : ℝ) ^ omega M ≤ (B : ℝ) ^ B * (radical M : ℝ) := by
      have hcast : ((B ^ omega M : ℕ) : ℝ) ≤ ((B ^ B * radical M : ℕ) : ℝ) := by
        exact_mod_cast pow_omega_le_pow_self_mul_radical B M hB_ge1
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hrad_r : (radical M : ℝ) ≤ (q : ℝ) ^ 2 * (Rq : ℝ) := by
      have hcast : (radical M : ℝ) ≤ ((q ^ 2 * Rq : ℕ) : ℝ) := by exact_mod_cast hrad_M_le
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hrad8 : (radical M : ℝ) ^ 8 ≤ (q : ℝ) ^ 16 * (Rq : ℝ) ^ 8 := by
      have h8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 8
      rw [mul_pow, ← pow_mul] at h8
      exact h8
    have hcomb : (q : ℝ) ^ (12 * e - 10) * (q : ℝ) ^ 16 < (C₁ * (Rq : ℝ) ^ 8) * (q : ℝ) ^ 16 := by
      calc
        (q : ℝ) ^ (12 * e - 10) * (q : ℝ) ^ 16 = ((q : ℝ) ^ (2 * e + 1)) ^ 6 := hL6.symm
        _ < (C * (6 : ℝ) ^ omega M * (radical M : ℝ) ^ ((7 : ℝ) / 6)) ^ 6 := hpow6
        _ = C ^ 6 * ((6 : ℝ) ^ omega M) ^ 6 * ((radical M : ℝ) ^ ((7 : ℝ) / 6)) ^ 6 := by
            rw [mul_pow, mul_pow]
        _ = C ^ 6 * (B : ℝ) ^ omega M * (radical M : ℝ) ^ 7 := by rw [h6W, hrad7]
        _ ≤ C ^ 6 * ((B : ℝ) ^ B * (radical M : ℝ)) * (radical M : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBW_r (pow_nonneg hC_pos.le 6)) (by positivity)
        _ = C₁ * (radical M : ℝ) ^ 8 := by rw [hC₁_eq]; ring
        _ ≤ C₁ * ((q : ℝ) ^ 16 * (Rq : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left hrad8 hC₁_pos.le
        _ = (C₁ * (Rq : ℝ) ^ 8) * (q : ℝ) ^ 16 := by ring
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
    have hmain : (q : ℝ) ^ (12 * e - 10) < C₁ * (Rq : ℝ) ^ 8 :=
      lt_of_mul_lt_mul_right hcomb (by positivity)
    exact ⟨hmain,
      lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega)) hmain,
      lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega)) hmain⟩
  refine ⟨C₁, hC₁_pos, fun n hodd hperf P q hq ↦ ?_⟩
  obtain ⟨hrad_dvd_pd, hno_p⟩ := radical_sigma_component_dvd_index n P q hq
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self (index_pos_sep P).ne').2
  have hpd := hcore n hodd hperf P q hq (P.p * radical P.index)
    (Nat.le_of_dvd (Nat.mul_pos P.hp_prime.pos hrad_d_pos) hrad_dvd_pd)
  exact ⟨hpd.1, hpd.2.1, fun hndvd ↦
    hcore n hodd hperf P q hq (radical P.index) (Nat.le_of_dvd hrad_d_pos (hno_p hndvd).2)⟩

/-- **[Bloc 3 — T17]** Borne effective `n < B` et finitude sous `BakerExplicitABCStmt` seul
lorsque `radical P.index ≤ R` ou `P.index.primeFactors ⊆ S` (tous `α`). -/
theorem bounded_radical_index_odd_perfect_finite_of_baker_abc
    (hBaker : BakerExplicitABCStmt) (R : ℕ) (S : Finset ℕ) :
    (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, radical P.index ≤ R}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index.primeFactors ⊆ S}.Finite := by
  obtain ⟨C₁, hC₁_pos, hcomp⟩ := baker_per_component_elim_omega_bound hBaker
  obtain ⟨_, C₀, _, hC₀_pos, heuler_b⟩ := alpha_ge_five_baker_euler_abc_bounds hBaker
  have hAll : ∀ R₀ : ℕ, ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R₀ → n < B := by
    intro R₀
    set R' : ℕ := max R₀ 1
    obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (C₁ * (R' : ℝ) ^ 8)
    set B₁ : ℕ := max B₁₀ 1
    have hB₁_gt : C₁ * (R' : ℝ) ^ 8 < (B₁ : ℝ) :=
      lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
    obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (C₀ ^ 5 * (R' : ℝ) ^ 65)
    set B_p : ℕ := max B_p₀ 1
    have hB_p_gt : C₀ ^ 5 * (R' : ℝ) ^ 65 < (B_p : ℝ) :=
      lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
    obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (C₁ * ((B_p * R' : ℕ) : ℝ) ^ 8)
    set B₂ : ℕ := max B₂₀ 1
    have hB₂_gt : C₁ * ((B_p * R' : ℕ) : ℝ) ^ 8 < (B₂ : ℝ) :=
      lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
    refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦
      Nat.lt_succ_of_le (bounded_radical_index_bound_core_sep R₀ B₁ B_p B₂ (le_max_right _ _)
        (le_max_right _ _) ?_ ?_ ?_ n hodd hperf P hrad)⟩
    · intro n hodd hperf P hrad q hq hndvd
      have hq_lt := ((hcomp n hodd hperf P q hq).2.2 hndvd).2.1
      have hrad_r : (radical P.index : ℝ) ≤ (R' : ℝ) := by
        exact_mod_cast le_trans hrad (le_max_left R₀ 1)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 8
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)) hB₁_gt
      exact Nat.cast_lt.mp hlt
    · intro n hodd hperf P hα5 hrad
      have hpα3 := (heuler_b n hodd hperf P hα5).2.2.2.1
      have hs_dvd_rad : P.s ∣ radical P.index :=
        (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
      have hs_le_R' : (P.s : ℝ) ≤ (R' : ℝ) := by
        have hrad_pos : 0 < radical P.index := (radical_dvd_self (index_pos_sep P).ne').2
        exact_mod_cast le_trans (Nat.le_of_dvd hrad_pos hs_dvd_rad) (le_trans hrad (le_max_left R₀ 1))
      have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        have hpow_nat : P.p ^ P.α ≤ (P.p ^ P.α) ^ 3 := by
          calc
            P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
            _ ≤ (P.p ^ P.α) ^ 3 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
        exact_mod_cast hpow_nat
      have hlt : ((P.p ^ P.α : ℕ) : ℝ) < (B_p : ℝ) :=
        lt_trans (lt_of_le_of_lt hpα_le (lt_of_lt_of_le hpα3
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_R' 65)
            (pow_nonneg hC₀_pos.le 5)))) hB_p_gt
      exact Nat.cast_lt.mp hlt
    · intro n hodd hperf P _ hrad hp_le q hq
      have hq_lt := (hcomp n hodd hperf P q hq).2.1
      have hprod_le : ((P.p * radical P.index : ℕ) : ℝ) ≤ ((B_p * R' : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hp_le (le_trans hrad (le_max_left R₀ 1))
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 8
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₂ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)) hB₂_gt
      exact Nat.cast_lt.mp hlt
  exact ⟨hAll R, finite_of_bounded_radical_index_bound_sep hAll R S⟩

/-- **[Bloc 3 — T18 (Filtre anti-*spoof*)]** Le *spoof* de Descartes (`p = 22021`, `m = 3003`,
`s = 91`, `u = 3`, `v = 11`, `d = 819`) vérifie `m < p`, `u < v`, `d < 2 * m`, `d < 30889`,
`u < 5`, `ω(819) = 3` (contredisant T5 pour un vrai nombre parfait avec `m < p`), viole les
majorations de T2 (`512 * n < 125 * d ^ 3` et `343 * rad_formel(n) ^ 3 < n ^ 2` avec radical
formel `22021 * 3003`, puisque `22021 ^ 2 * 3003 ^ 4 < 343 * (22021 * 3003) ^ 3`) ainsi que
l'existence d'un générateur `p ∣ σ 1 (q ^ 2)` et la divisibilité de T6, et illustre la division
exacte `3003 / 3003 = 1 < 7` (échec de Brauer `7 * rad(m) ≤ m` alors que `7 ≤ u * v = 33`). -/
theorem descartesSpoof_small_euler_power_filter :
    ¬ Nat.Prime 22021 ∧
    (3003 < 22021 ∧ 3 < 11 ∧ 819 < 2 * 3003 ∧ 819 < 30889 ∧ 3 < 5) ∧
    omega 819 = 3 ∧
    125 * 819 ^ 3 < 512 * (22021 * 3003 ^ 2) ∧
    22021 ^ 2 * 3003 ^ 4 < 343 * (22021 * 3003) ^ 3 ∧
    (¬ (22021 ∣ σ 1 (3 ^ 2)) ∧ ¬ (22021 ∣ σ 1 (7 ^ 2)) ∧
      ¬ (22021 ∣ σ 1 (11 ^ 2)) ∧ ¬ (22021 ∣ σ 1 (13 ^ 2))) ∧
    ¬ (σ 1 (3 ^ 2) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) ∣ 819) ∧
    (3003 / 3003 < 7 ∧ 7 ≤ 3 * 11) := by
  have hnp : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨1159, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h | h <;> omega
  have hω819 : omega 819 = 3 := by
    have h819 : (819 : ℕ) = 3 ^ 2 * 7 * 13 := by decide
    have h3 : Nat.Prime 3 := Nat.prime_three
    have h7 : Nat.Prime 7 := by norm_num
    have h13 : Nat.Prime 13 := by norm_num
    unfold omega
    rw [h819, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) h3, h7.primeFactors, h13.primeFactors]
    decide
  have h512 : 125 * 819 ^ 3 < 512 * (22021 * 3003 ^ 2) := by norm_num
  have hrad_viol : 22021 ^ 2 * 3003 ^ 4 < 343 * (22021 * 3003) ^ 3 := by
    have hpos : 0 < 22021 ^ 2 * 3003 ^ 3 := by positivity
    calc
      22021 ^ 2 * 3003 ^ 4 = (22021 ^ 2 * 3003 ^ 3) * 3003 := by ring
      _ < (22021 ^ 2 * 3003 ^ 3) * (343 * 22021) := Nat.mul_lt_mul_of_pos_left (by decide) hpos
      _ = 343 * (22021 * 3003) ^ 3 := by ring
  have hσ2 : ∀ {q : ℕ}, q.Prime → σ 1 (q ^ 2) = 1 + q + q ^ 2 := fun hq ↦ by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hσ3 : σ 1 (3 ^ 2) = 13 := by rw [hσ2 Nat.prime_three]; decide
  have hσ7 : σ 1 (7 ^ 2) = 57 := by rw [hσ2 (by norm_num)]; decide
  have hσ11 : σ 1 (11 ^ 2) = 133 := by rw [hσ2 (by norm_num)]; decide
  have hσ13 : σ 1 (13 ^ 2) = 183 := by rw [hσ2 (by norm_num)]; decide
  refine ⟨hnp, by decide, hω819, h512, hrad_viol, ?_, ?_, by decide⟩
  · rw [hσ3, hσ7, hσ11, hσ13]
    decide
  · rw [hσ3, hσ7, hσ11]
    decide

/-- Borne ponctuelle explicite sous `EffectiveABCConjectureStmt K` lorsque
`radical P.index ≤ R` (tous `α`), exprimée directement en termes de `(B₁, B_p, B₂)`. -/
theorem bounded_radical_index_pointwise_explicit_abc_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hrad : radical P.index ≤ R) :
    n ≤ max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hmax_eq : ((max R 1 : ℕ) : ℝ) = (max R 1 : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hcases with hα1 | hα5
  · obtain ⟨q₀, hq₀, hp_dvd, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hm₀_le : nonGeneratorPart P q₀ ≤ B₁ ^ B₁ := by
      refine le_pow_self_of_prime_pow_lt_sep hm₀_pos hB₁_pos fun q hq ↦ ?_
      have hq_er : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hq
      rcases Finset.mem_erase.mp hq_er with ⟨hq_ne, hq_m⟩
      rw [hm₀_fact q hq]
      have hndvd : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := fun hd ↦ hq_ne (huniq q hq_m hd)
      have hcomp :=
        ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.2 hndvd).2.1
      have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
        rw [← hmax_eq]
        exact_mod_cast le_trans hrad (le_max_left R 1)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₁
      exact Nat.cast_lt.mp hlt
    have hn_lt : n < 10 * (nonGeneratorPart P q₀) ^ 12 :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.2.2.2.2.2.2.1
    have hn_le : n ≤ 10 * (B₁ ^ B₁) ^ 12 :=
      le_of_lt (lt_of_lt_of_le hn_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hm₀_le 12)))
    exact le_trans hn_le (le_max_left _ _)
  · have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
    have hs_dvd_rad : P.s ∣ radical P.index :=
      (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
    have hs_le_R : (P.s : ℝ) ≤ (max R 1 : ℝ) := by
      have hrad_pos : 0 < radical P.index := (radical_dvd_self (index_pos_sep P).ne').2
      rw [← hmax_eq]
      exact_mod_cast le_trans (Nat.le_of_dvd hrad_pos hs_dvd_rad) (le_trans hrad (le_max_left R 1))
    have hpα_le_lhs : ((P.p ^ P.α : ℕ) : ℝ) ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by
      have hpow_nat : P.p ^ P.α ≤ (P.p ^ P.α) ^ 9 := by
        calc
          P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
          _ ≤ (P.p ^ P.α) ^ 9 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by exact_mod_cast hpow_nat
      have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ 5 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 128)
      calc
        ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (128 : ℝ) ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
            mul_le_mul h128 h1 (Nat.cast_nonneg _) (by positivity)
    have hpα_lt : P.p ^ P.α < B_p := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hpα_le_lhs
      (lt_of_lt_of_le hpα9 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_R 35) (pow_nonneg hK_pos.le 60)))) hBp)
    have hp_le : P.p ≤ B_p := by
      have hp_le_pow : P.p ≤ P.p ^ P.α := by
        calc
          P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact le_trans hp_le_pow (le_of_lt hpα_lt)
    have hm_le : P.m ≤ B₂ ^ B₂ := by
      refine le_pow_self_of_prime_pow_lt_sep (m_pos_sep P) hB₂_pos fun q hq ↦ ?_
      have hcomp := (per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq).2.2.1
      have hprod_le : ((P.p * radical P.index : ℕ) : ℝ) ≤ ((B_p * max R 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hp_le (le_trans hrad (le_max_left R 1))
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₂ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₂
      exact Nat.cast_lt.mp hlt
    have hn_le : n ≤ B_p * (B₂ ^ B₂) ^ 2 := by
      rw [P.hn_eq]
      exact Nat.mul_le_mul (le_of_lt hpα_lt) (Nat.pow_le_pow_left hm_le 2)
    exact le_trans hn_le (le_max_right _ _)

end Strategy.Proofs
