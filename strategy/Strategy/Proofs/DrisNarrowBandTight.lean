module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.DrisNarrowBandABC
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Reductions
import Mathlib.Tactic.NormNum.Prime

/-!
# Resserrage inconditionnel et bornes *abc* / Baker / `NTermABC` dans la bande étroite de Dris (`α = 1`, `m < p`)

Démontre intégralement en Lean 4 (**100 % sur `ℕ` pour le Bloc 1**, zéro `sorry`, zéro `axiom`) :
- **Bloc 0** : auxiliaires privés (`_nbt`) sur `σ 1 (q ^ (2 * e))`, congruences modulo `4`, `8`, `3`,
  `7`, décomposition des facteurs premiers dans la bande étroite et triplet *abc* dédié ;
- **Bloc 1** :
  - `dris_narrow_band_euler_prime_mod_sixteen` (`P.p % 16 = 1 ∧ 16 ∣ P.p - 1 ∧ 17 ≤ P.p`) ;
  - `dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one` (`q % 4 = 1 → 8 ∣ e ∧ 8 ≤ e ∧ 13 ≤ q`) ;
  - `dris_narrow_band_mod_four_three_and_three_dvd_obstruction` (obstruction `r % 4 = 3` et `3 ∣ n`,
    congruences `q % 12 = 1`, `(2 * e + 1) % 48 = 17`, `P.p % 144 = 17`) ;
  - `dris_narrow_band_q_mod_four_eq_three_obstruction` (certificats d'abondance `gapFreeMod4One`,
    `22 ≤ omega P.v`, `24 ≤ omega n`, `11 ≤ e`, et `33 ≤ e` pour `q = 7`) ;
  - `dris_narrow_band_unconditional_tight` (bornes inconditionnelles `13 ^ 8 ≤ P.u`,
    `13 ^ 16 ≤ P.index`, `13 ^ 16 < P.p`, `5 * 10 ^ 8 < P.v`, `4 * 10 ^ 17 < P.m`, `10 ^ 53 < n`,
    `2 * (radical n) ^ 48 < 25 * n ^ 25`, `3 ^ (3 * omega P.v) < 9 ^ e * q`) ;
- **Bloc 2** : bornes conditionnelles serrées sous `EffectiveABCConjectureStmt`,
  `NTermABCConjectureStmt` et `BakerExplicitABCStmt` :
  - `dris_narrow_band_effective_abc_tight` (famille continue `0 < ε < 6 / 11`, spécialisations
    `K (2 / 11) ^ 12`, `K (4 / 11) ^ 24`, `K (1 / 2) ^ 96`, seuil `28561 < K (2 / 11)`) ;
  - `effective_abc_of_nterm_abc` et `dris_narrow_band_nterm_abc_bounds` (`k = 3` et `k = 4`) ;
  - `narrowBandBakerOmega`, `narrowBandBakerOmega_bounds`, `dris_narrow_band_baker_abc_bounds`
    (élimination complète de `W` donnant `q ^ (2 * e) < 10 ^ 84 * (max C 1) ^ 18` et
    `n < 10 ^ 252 * (max C 1) ^ 54`) et `small_m_odd_perfect_finite_of_baker_abc` ;
- **Bloc 3** : ponts vers `Strategy.Reductions` (`GoalNoOddPerfectAlphaOneStmt`,
  `GoalAlphaOneDrisNarrowBandImpossibleStmt`, couplages `48885890625`, seuil `28561`,
  `OchemRaoLowerBoundStmt`) et filtre anti-*spoof* symbolique `descartesSpoof_narrow_band_tight_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_nbt`) -/

private theorem odd_of_dvd_odd_nbt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_prime_pow_pos_nbt {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem prime_pow_lt_sigma_prime_pow_nbt {r : ℕ} (hr : r.Prime) {k : ℕ} (hk : 1 ≤ k) :
    r ^ k < σ 1 (r ^ k) := by
  rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range k, r ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem generator_unique_nbt {n q q' : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hq'_mem : q' ∈ P.m.primeFactors)
    (hq_u : P.u = q ^ P.m.factorization q) (hq'_u : P.u = q' ^ P.m.factorization q') :
    q = q' := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq'_prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'_mem
  have he1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq_dvd_pow : q ∣ q' ^ P.m.factorization q' := by
    rw [← hq'_u, hq_u]
    exact dvd_pow_self q (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hq_prime hq'_prime).mp (hq_prime.dvd_of_dvd_pow hq_dvd_pow)

private theorem sigma_one_prime_pow_even_eq_one_add_mul_sum_nbt {q : ℕ} (hq : q.Prime) (e : ℕ) :
    σ 1 (q ^ (2 * e)) = 1 + q * (q + 1) * ∑ j ∈ Finset.range e, (q ^ 2) ^ j := by
  rw [sigma_one_prime_pow hq]
  induction e with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, add_zero,
      Finset.range_one, Finset.sum_singleton, pow_zero]
  | succ e ih =>
    have hsplit : 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : q ^ (2 * e + 1) = q * (q ^ 2) ^ e := by
      rw [← pow_mul, pow_succ']
    have h2 : q ^ (2 * e + 1 + 1) = q ^ 2 * (q ^ 2) ^ e := by
      rw [← pow_mul, pow_succ', pow_succ', sq, mul_assoc]
    rw [h1, h2]
    ring

private theorem sum_sq_pow_mod_eight_nbt {q : ℕ} (hq : Odd q) (e : ℕ) :
    (∑ j ∈ Finset.range e, (q ^ 2) ^ j) % 8 = e % 8 := by
  have hq2_mod8 : q ^ 2 % 8 = 1 := by
    have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
      have := Nat.odd_iff.mp hq
      omega
    rw [sq, Nat.mul_mod]
    rcases hq8 with h | h | h | h <;> rw [h]
  have hpow_mod8 : ∀ j : ℕ, (q ^ 2) ^ j % 8 = 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq2_mod8]
  induction e with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow_mod8 e]
    omega

private theorem odd_pow_odd_mod_four_nbt {q c : ℕ} (hq : Odd q) (hc : Odd c) :
    q ^ c % 4 = q % 4 := by
  have hq2_mod4 : q ^ 2 % 4 = 1 := by
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
      have := Nat.odd_iff.mp hq
      omega
    rw [sq, Nat.mul_mod]
    rcases hq4 with h | h <;> rw [h]
  rcases hc with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_one]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hsplit, pow_add, Nat.mul_mod, ih, hq2_mod4, mul_one, Nat.mod_mod]

private theorem not_three_dvd_pow_odd_mod_three_nbt {q c : ℕ} (hq3 : q % 3 ≠ 0) (hc : Odd c) :
    q ^ c % 3 = q % 3 := by
  have hq2_mod3 : q ^ 2 % 3 = 1 := by
    have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rw [sq, Nat.mul_mod]
    rcases hq_cases with h | h <;> rw [h]
  rcases hc with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_one]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hsplit, pow_add, Nat.mul_mod, ih, hq2_mod3, mul_one, Nat.mod_mod]

private theorem sigma_one_prime_pow_mod_of_mod_eq_one_nbt {q m : ℕ} (hq : q.Prime) (hm : 1 < m)
    (hqm : q % m = 1) (k : ℕ) :
    σ 1 (q ^ k) % m = (k + 1) % m := by
  have hpow : ∀ i : ℕ, q ^ i % m = 1 := by
    intro i
    induction i with
    | zero => exact Nat.mod_eq_of_lt hm
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih, hqm, mul_one]
      exact Nat.mod_eq_of_lt hm
  have hsum : ∀ t : ℕ, (∑ i ∈ Finset.range t, q ^ i) % m = t % m := by
    intro t
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
    | succ t ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow t]
      conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hm]
  rw [sigma_one_prime_pow hq]
  exact hsum (k + 1)

private theorem five_pow_odd_mod_seven_ne_one_nbt (a : ℕ) : 5 ^ (2 * a + 1) % 7 ≠ 1 := by
  have hcases : 5 ^ (2 * a + 1) % 7 = 5 ∨ 5 ^ (2 * a + 1) % 7 = 6 ∨ 5 ^ (2 * a + 1) % 7 = 3 := by
    induction a with
    | zero => exact Or.inl (by decide)
    | succ a ih =>
      have hsplit : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
      rw [hsplit, pow_add, Nat.mul_mod]
      rcases ih with h5 | h6 | h3
      · rw [h5]; exact Or.inr (Or.inl (by decide))
      · rw [h6]; exact Or.inr (Or.inr (by decide))
      · rw [h3]; exact Or.inl (by decide)
  omega

private theorem narrow_band_primeFactors_and_n_eq_nbt {n q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hs1 : P.s = 1) (hq_u : P.u = q ^ P.m.factorization q)
    (hcop_qv : Nat.Coprime q P.v) (hq_mem : q ∈ P.m.primeFactors)
    (hσv2 : σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q))
    (hcomp : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) :
    n.primeFactors = insert P.p (insert q P.v.primeFactors) ∧
    q ∈ n.primeFactors ∧
    n.primeFactors.erase q = insert P.p P.v.primeFactors ∧
    omega n = omega P.v + 2 ∧
    omega P.v ≤ 2 * P.m.factorization q ∧
    n = P.p * q ^ (2 * P.m.factorization q) * P.v ^ 2 := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hm_eq : P.m = q ^ e * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, hq_u, one_mul]
  have hmpf : P.m.primeFactors = insert q P.v.primeFactors := by
    rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e hq_prime.ne_zero) P.hv_pos.ne',
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq_prime, Finset.singleton_union]
  have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦
    (hq_prime.coprime_iff_not_dvd.mp hcop_qv) (Nat.dvd_of_mem_primeFactors hqv)
  obtain ⟨hnpf_m, hp_not_m, hωn_m, _⟩ := omega_and_radical_eq_of_params n P
  have hnpf : n.primeFactors = insert P.p (insert q P.v.primeFactors) := by
    rw [hnpf_m, hmpf]
  have hq_mem_n : q ∈ n.primeFactors := by
    rw [hnpf]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hp_ne_q : P.p ≠ q := fun heq ↦ hp_not_m (heq ▸ hq_mem)
  have herase : n.primeFactors.erase q = insert P.p P.v.primeFactors := by
    rw [hnpf, Finset.erase_insert_of_ne hp_ne_q, Finset.erase_insert hq_not_v]
  have hωn_eq : omega n = omega P.v + 2 := by
    have hωm : omega P.m = omega P.v + 1 := by
      unfold omega
      rw [hmpf, Finset.card_insert_of_notMem hq_not_v]
    omega
  have hσv2_prod :
      ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) = q ^ (2 * e) := by
    have hv20 : P.v ^ 2 ≠ 0 := pow_ne_zero 2 P.hv_pos.ne'
    rw [← hσv2, sigma_one_eq_prod_primeFactors hv20, Nat.primeFactors_pow P.v (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hsum_eq :
      ∑ r ∈ P.v.primeFactors, (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = 2 * e := by
    have hprod_fact :
        (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))).factorization q =
          (q ^ (2 * e)).factorization q := congrArg (fun x ↦ x.factorization q) hσv2_prod
    rw [Nat.factorization_prod_apply
        (fun r hr ↦ (sigma_prime_pow_pos_nbt (Nat.prime_of_mem_primeFactors hr) _).ne'),
      hq_prime.factorization_pow, Finsupp.single_eq_same] at hprod_fact
    exact hprod_fact
  have hωv_le : omega P.v ≤ 2 * e := by
    unfold omega
    rw [Finset.card_eq_sum_ones, ← hsum_eq]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨c, hc1, _, hc_eq⟩ := hcomp r hr
    rw [hc_eq, hq_prime.factorization_pow, Finsupp.single_eq_same]
    exact hc1
  have hn_eq : n = P.p * q ^ (2 * e) * P.v ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * P.v ^ 2
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
  exact ⟨hnpf, hq_mem_n, herase, hωn_eq, hωv_le, hn_eq⟩

private theorem narrow_band_n_lt_q_pow_six_e_nbt {n q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_prime : q.Prime) (hq7 : 7 ≤ q) (he2 : 2 ≤ P.m.factorization q)
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q))) (h2v2 : 2 * P.v ^ 2 = P.p + 1) :
    n < (q ^ (2 * P.m.factorization q)) ^ 3 := by
  set e : ℕ := P.m.factorization q
  have h6p_lt : 6 * P.p < 7 * q ^ (2 * e) := by
    rw [hp_eq]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 6 * q ≤ 7 * (q - 1) := by omega
    have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * q ^ (2 * e)) := by
      calc
        (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 6 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (6 * q) * q ^ (2 * e) := by ring
        _ ≤ (7 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
        _ = (q - 1) * (7 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq2e_ge6 : 6 ≤ q ^ (2 * e) := by
    calc
      6 ≤ q := by omega
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq_prime.pos (by omega)
  have h6p1_lt : 6 * (P.p + 1) < 8 * q ^ (2 * e) := by omega
  have hpp1_lt : P.p * (P.p + 1) < 2 * (q ^ (2 * e)) ^ 2 := by
    have h36 : 36 * (P.p * (P.p + 1)) < 36 * (2 * (q ^ (2 * e)) ^ 2) := by
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h6p_lt h6p1_lt
      calc
        36 * (P.p * (P.p + 1)) = (6 * P.p) * (6 * (P.p + 1)) := by ring
        _ < (7 * q ^ (2 * e)) * (8 * q ^ (2 * e)) := hmul
        _ = 56 * (q ^ (2 * e)) ^ 2 := by ring
        _ ≤ 72 * (q ^ (2 * e)) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 36 * (2 * (q ^ (2 * e)) ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left h36
  have hn_eq : n = P.p * q ^ (2 * e) * P.v ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * P.v ^ 2
    have hm_eq : P.m = q ^ e * P.v := by
      dsimp only [OddPerfectParams.m]
      rw [hs1, hu_eq, one_mul]
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
  have h2n_lt : 2 * n < 2 * (q ^ (2 * e)) ^ 3 := by
    calc
      2 * n = (P.p * (2 * P.v ^ 2)) * q ^ (2 * e) := by
          conv_lhs => rw [hn_eq]
          ring
      _ = (P.p * (P.p + 1)) * q ^ (2 * e) := by rw [h2v2]
      _ < (2 * (q ^ (2 * e)) ^ 2) * q ^ (2 * e) :=
          Nat.mul_lt_mul_of_pos_right hpp1_lt (pow_pos hq_prime.pos (2 * e))
      _ = 2 * (q ^ (2 * e)) ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left h2n_lt

private theorem narrow_band_abc_triplet_nbt {n q : ℕ} (P : OddPerfectParams n)
    (hq_prime : q.Prime) (hq7 : 7 ≤ q) (hvu : P.v < P.u)
    (hu_eq : P.u = q ^ P.m.factorization q)
    (h2v2 : 2 * P.v ^ 2 = σ 1 (q ^ (2 * P.m.factorization q)) + 1) :
    let e := P.m.factorization q
    (q - 2) + q ^ (2 * e + 1) = 2 * (q - 1) * P.v ^ 2 ∧
    Nat.Coprime (q - 2) (q ^ (2 * e + 1)) ∧
    radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) < q ^ 3 * radical P.v ∧
    radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) < q ^ (e + 3) := by
  intro e
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hsum : (q - 2) + q ^ (2 * e + 1) = 2 * (q - 1) * P.v ^ 2 := by
    have hsub : (q - 2) + 1 = q - 1 := by omega
    calc
      (q - 2) + q ^ (2 * e + 1)
        = (q - 2) + (1 + (q - 1) * σ 1 (q ^ (2 * e))) := by rw [← hgeom]
      _ = ((q - 2) + 1) + (q - 1) * σ 1 (q ^ (2 * e)) := by ring
      _ = (q - 1) + (q - 1) * σ 1 (q ^ (2 * e)) := by rw [hsub]
      _ = (q - 1) * (σ 1 (q ^ (2 * e)) + 1) := by ring
      _ = (q - 1) * (2 * P.v ^ 2) := by rw [← h2v2]
      _ = 2 * (q - 1) * P.v ^ 2 := by ring
  have hcop : Nat.Coprime (q - 2) (q ^ (2 * e + 1)) := by
    refine (Nat.coprime_of_dvd fun r hr hr1 hr2 ↦ ?_).pow_right (2 * e + 1)
    have hq_eq : (q - 2) + 2 = q := by omega
    rw [← hq_eq] at hr2
    have hr_dvd2 : r ∣ 2 := (Nat.dvd_add_right hr1).mp hr2
    have hr2_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_dvd2
    rw [hr2_eq, hq_eq] at hr2
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp hr2).symm
    omega
  have hrad_lt :
      radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) < q ^ 3 * radical P.v := by
    have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
    have h2_dvd_q1 : 2 ∣ q - 1 := by
      have := Nat.odd_iff.mp hq_odd
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hrad_2q1 : radical (2 * (q - 1)) ≤ q - 1 := by
      refine radical_le_of_primeFactors_dvd (by omega : 0 < q - 1) fun r hr ↦ ?_
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ 2 * (q - 1) := Nat.dvd_of_mem_primeFactors hr
      rcases hr_prime.dvd_mul.mp hr_dvd with hr2 | hrq1
      · exact dvd_trans hr2 h2_dvd_q1
      · exact hrq1
    have hrad_q2 : radical (q - 2) ≤ q - 2 :=
      Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1
    have hrad_qpow : radical (q ^ (2 * e + 1)) ≤ q :=
      le_trans (radical_pow_le (2 * e + 1))
        (Nat.le_of_dvd hq_prime.pos (radical_dvd_self hq_prime.ne_zero).1)
    have hrad_v2 : radical (P.v ^ 2) ≤ radical P.v := radical_pow_le 2
    have hrad_v_pos : 0 < radical P.v := (radical_dvd_self P.hv_pos.ne').2
    have hmul1 := radical_mul_le
      (mul_ne_zero (by omega : q - 2 ≠ 0) (pow_ne_zero (2 * e + 1) hq_prime.ne_zero))
      (mul_ne_zero (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) (by omega : q - 1 ≠ 0))
        (pow_ne_zero 2 P.hv_pos.ne'))
    have hmul2 := radical_mul_le (by omega : q - 2 ≠ 0) (pow_ne_zero (2 * e + 1) hq_prime.ne_zero)
    have hmul3 := radical_mul_le (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) (by omega : q - 1 ≠ 0))
      (pow_ne_zero 2 P.hv_pos.ne')
    have hle_prod :
        radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) ≤
          ((q - 2) * q * (q - 1)) * radical P.v := by
      calc
        radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2))
          ≤ radical ((q - 2) * q ^ (2 * e + 1)) * radical (2 * (q - 1) * P.v ^ 2) := hmul1
        _ ≤ (radical (q - 2) * radical (q ^ (2 * e + 1))) *
              (radical (2 * (q - 1)) * radical (P.v ^ 2)) := Nat.mul_le_mul hmul2 hmul3
        _ ≤ ((q - 2) * q) * ((q - 1) * radical P.v) :=
            Nat.mul_le_mul (Nat.mul_le_mul hrad_q2 hrad_qpow) (Nat.mul_le_mul hrad_2q1 hrad_v2)
        _ = ((q - 2) * q * (q - 1)) * radical P.v := by ring
    have hstrict : (q - 2) * q * (q - 1) < q ^ 3 := by
      have h1 : (q - 2) * q < q * q := Nat.mul_lt_mul_of_pos_right (by omega) hq_prime.pos
      have h2 : (q - 2) * q * (q - 1) < (q * q) * q :=
        Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)
      calc
        (q - 2) * q * (q - 1) < (q * q) * q := h2
        _ = q ^ 3 := by ring
    exact lt_of_le_of_lt hle_prod (Nat.mul_lt_mul_of_pos_right hstrict hrad_v_pos)
  have hrad_qe3 :
      radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) < q ^ (e + 3) := by
    have hradv_le : radical P.v ≤ q ^ e :=
      le_trans (Nat.le_of_dvd P.hv_pos (radical_dvd_self P.hv_pos.ne').1) (le_of_lt (hu_eq ▸ hvu))
    calc
      radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2))
        < q ^ 3 * radical P.v := hrad_lt
      _ ≤ q ^ 3 * q ^ e := Nat.mul_le_mul_left (q ^ 3) hradv_le
      _ = q ^ (e + 3) := by rw [← pow_add, add_comm]
  exact ⟨hsum, hcop, hrad_lt, hrad_qe3⟩

/-! ### Bloc 1 — Obstructions arithmétiques et resserrage inconditionnel (`100 % ℕ`) -/

/-- **[Bloc 1 — T1]** Dans la bande étroite de Dris (`P.α = 1`, `P.m < P.p`), le premier d'Euler
satisfait `P.p % 16 = 1`, `16 ∣ P.p - 1` et `17 ≤ P.p`. -/
theorem dris_narrow_band_euler_prime_mod_sixteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    P.p % 16 = 1 ∧ 16 ∣ P.p - 1 ∧ 17 ≤ P.p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2v2, _, _, _⟩ :=
    dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hv_dvd_n : P.v ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hv_dvd_m : P.v ∣ P.m := dvd_mul_left P.v (P.s * P.u)
    exact dvd_mul_of_dvd_right (dvd_pow hv_dvd_m (by decide)) _
  have hv_odd : Odd P.v := odd_of_dvd_odd_nbt hodd hv_dvd_n
  have hv2_mod8 : P.v ^ 2 % 8 = 1 := by
    have hv8 : P.v % 8 = 1 ∨ P.v % 8 = 3 ∨ P.v % 8 = 5 ∨ P.v % 8 = 7 := by
      have := Nat.odd_iff.mp hv_odd
      omega
    rw [sq, Nat.mul_mod]
    rcases hv8 with h | h | h | h <;> rw [h]
  have h2v2_mod16 : (2 * P.v ^ 2) % 16 = 2 := by omega
  have hp16 : P.p % 16 = 1 := by omega
  have h16_dvd : 16 ∣ P.p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hp17 : 17 ≤ P.p := by
    have := P.hp_prime.two_le
    omega
  exact ⟨hp16, h16_dvd, hp17⟩

/-- **[Bloc 1 — T2]** Dans la bande étroite de Dris, si le premier générateur `q` vérifie
`q % 4 = 1`, alors `8 ∣ P.m.factorization q`, `8 ≤ P.m.factorization q`,
`17 ≤ 2 * P.m.factorization q + 1` et `13 ≤ q`. -/
theorem dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (hq7 : 7 ≤ q) (he2 : 2 ≤ P.m.factorization q) (hq4 : q % 4 = 1) :
    8 ∣ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
    17 ≤ 2 * P.m.factorization q + 1 ∧ 13 ≤ q := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have h16_dvd : 16 ∣ P.p - 1 :=
    (dris_narrow_band_euler_prime_mod_sixteen n hodd hperf P hα1 hm_lt).2.1
  set S : ℕ := ∑ j ∈ Finset.range e, (q ^ 2) ^ j
  have hp_sub : P.p - 1 = q * (q + 1) * S := by
    have hσ := sigma_one_prime_pow_even_eq_one_add_mul_sum_nbt hq_prime e
    change σ 1 (q ^ (2 * e)) = 1 + q * (q + 1) * S at hσ
    rw [← hp_eq] at hσ
    omega
  have h16_prod : 16 ∣ q * (q + 1) * S := hp_sub ▸ h16_dvd
  set t : ℕ := (q + 1) / 2
  have hq1_eq : q + 1 = 2 * t := by omega
  have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
  have h8_prod : 8 ∣ (q * t) * S := by
    have h2 : 2 * 8 ∣ 2 * ((q * t) * S) := by
      have hid : 2 * ((q * t) * S) = q * (q + 1) * S := by
        rw [hq1_eq]
        ring
      rw [hid]
      exact h16_prod
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2
  have hcop : Nat.Coprime 8 (q * t) := by
    have hqt_odd : Odd (q * t) := hq_odd.mul ht_odd
    have hcop2 : Nat.Coprime 2 (q * t) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hqt_odd ∘ even_iff_two_dvd.mpr)
    have hpow := hcop2.pow_left 3
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hpow
  have h8_dvd_S : 8 ∣ S := hcop.dvd_of_dvd_mul_left h8_prod
  have hS_mod8 : S % 8 = 0 := Nat.mod_eq_zero_of_dvd h8_dvd_S
  have he_mod8 : e % 8 = 0 := by
    rw [← sum_sq_pow_mod_eight_nbt hq_odd e]
    exact hS_mod8
  have h8_dvd_e : 8 ∣ e := Nat.dvd_of_mod_eq_zero he_mod8
  have he8 : 8 ≤ e := by omega
  have h2e17 : 17 ≤ 2 * e + 1 := by omega
  have hq13 : 13 ≤ q := by
    have hq_ne9 : q ≠ 9 := fun h9 ↦ absurd (h9 ▸ hq_prime) (by norm_num)
    omega
  exact ⟨h8_dvd_e, he8, h2e17, hq13⟩

/-- **[Bloc 1 — T3]** Obstruction `r % 4 = 3` et `3 ∣ n` dans la bande étroite de Dris :
- la présence d'un premier `r ∣ P.v` avec `r % 4 = 3` force `q % 4 = 1`, `8 ∣ e`, `13 ≤ q` ;
- `3 ∣ n ↔ 3 ∈ P.v.primeFactors` ;
- si `3 ∣ n`, alors `q % 12 = 1`, `13 ≤ q`, `8 ∣ e`, `(2 * e + 1) % 48 = 17` et `P.p % 144 = 17`. -/
theorem dris_narrow_band_mod_four_three_and_three_dvd_obstruction
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors)
    (hq_u : P.u = q ^ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (h2v2 : 2 * P.v ^ 2 = P.p + 1)
    (hq7 : 7 ≤ q) (he2 : 2 ≤ P.m.factorization q)
    (hcomp : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) :
    ((∃ r ∈ P.v.primeFactors, r % 4 = 3) →
      q % 4 = 1 ∧ 8 ∣ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
      17 ≤ 2 * P.m.factorization q + 1 ∧ 13 ≤ q) ∧
    (3 ∣ n ↔ 3 ∈ P.v.primeFactors) ∧
    (3 ∣ n →
      q % 12 = 1 ∧ 13 ≤ q ∧ 8 ∣ P.m.factorization q ∧
      (2 * P.m.factorization q + 1) % 48 = 17 ∧
      17 ≤ 2 * P.m.factorization q + 1 ∧ P.p % 144 = 17) := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hchar := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hs1 : P.s = 1 := hchar.1
  have hp17 : 17 ≤ P.p := (dris_narrow_band_euler_prime_mod_sixteen n hodd hperf P hα1 hm_lt).2.2
  have hpart1 : (∃ r ∈ P.v.primeFactors, r % 4 = 3) →
      q % 4 = 1 ∧ 8 ∣ e ∧ 8 ≤ e ∧ 17 ≤ 2 * e + 1 ∧ 13 ≤ q := by
    rintro ⟨r, hr_mem, hr4⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    obtain ⟨c, _, hc_odd, hc_eq⟩ := hcomp r hr_mem
    have hσ_mod4 : σ 1 (r ^ (2 * P.v.factorization r)) % 4 = 1 := by
      rw [sigma_one_prime_pow_even_eq_one_add_mul_sum_nbt hr_prime]
      obtain ⟨k, hk⟩ : 4 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hid : 1 + r * (r + 1) * ∑ j ∈ Finset.range (P.v.factorization r), (r ^ 2) ^ j =
          1 + 4 * (r * k * ∑ j ∈ Finset.range (P.v.factorization r), (r ^ 2) ^ j) := by
        rw [hk]
        ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hq4 : q % 4 = 1 := by
      rw [← odd_pow_odd_mod_four_nbt hq_odd hc_odd, ← hc_eq]
      exact hσ_mod4
    obtain ⟨h8d, h8le, h17, h13⟩ :=
      dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one n hodd hperf P hα1 hm_lt q hq_mem hp_eq
        hq7 he2 hq4
    exact ⟨hq4, h8d, h8le, h17, h13⟩
  have hpart2 : 3 ∣ n ↔ 3 ∈ P.v.primeFactors := by
    constructor
    · intro h3n
      have hm_eq : P.m = q ^ e * P.v := by
        dsimp only [OddPerfectParams.m]
        rw [hs1, hq_u, one_mul]
      have hn_eq : n = P.p * (q ^ (2 * e) * P.v ^ 2) := by
        conv_lhs => rw [P.hn_eq]
        change P.p ^ P.α * P.m ^ 2 = P.p * (q ^ (2 * e) * P.v ^ 2)
        rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2]
      rw [hn_eq] at h3n
      rcases Nat.prime_three.dvd_mul.mp h3n with h3p | h3rest
      · exfalso
        have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
        omega
      · rcases Nat.prime_three.dvd_mul.mp h3rest with h3q | h3v2
        · exfalso
          have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp
            (Nat.prime_three.dvd_of_dvd_pow h3q)
          omega
        · exact Nat.mem_primeFactors.mpr
            ⟨Nat.prime_three, Nat.prime_three.dvd_of_dvd_pow h3v2, P.hv_pos.ne'⟩
    · intro h3v
      conv_rhs => rw [P.hn_eq]
      have h3m : 3 ∣ P.m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h3v) _
      exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _
  have hpart3 : 3 ∣ n →
      q % 12 = 1 ∧ 13 ≤ q ∧ 8 ∣ e ∧ (2 * e + 1) % 48 = 17 ∧ 17 ≤ 2 * e + 1 ∧ P.p % 144 = 17 := by
    intro h3n
    have h3v : 3 ∈ P.v.primeFactors := hpart2.mp h3n
    obtain ⟨hq4, h8d, h8le, h17, h13⟩ := hpart1 ⟨3, h3v, by decide⟩
    obtain ⟨c, _, hc_odd, hc_eq⟩ := hcomp 3 h3v
    have hσ3_mod3 : σ 1 (3 ^ (2 * P.v.factorization 3)) % 3 = 1 := by
      rw [sigma_one_prime_pow_even_eq_one_add_mul_sum_nbt Nat.prime_three]
      have hid : 1 + 3 * (3 + 1) * ∑ j ∈ Finset.range (P.v.factorization 3), (3 ^ 2) ^ j =
          1 + 3 * ((3 + 1) * ∑ j ∈ Finset.range (P.v.factorization 3), (3 ^ 2) ^ j) := by ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hq3_ne0 : q % 3 ≠ 0 := by
      intro h0
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp
        (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hq3_mod1 : q % 3 = 1 := by
      rw [← not_three_dvd_pow_odd_mod_three_nbt hq3_ne0 hc_odd, ← hc_eq]
      exact hσ3_mod3
    have hq12 : q % 12 = 1 := by omega
    have hv_dvd_n : P.v ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v (P.s * P.u)) (by decide)) _
    have hv_odd : Odd P.v := odd_of_dvd_odd_nbt hodd hv_dvd_n
    obtain ⟨w, hw_eq⟩ := Nat.dvd_of_mem_primeFactors h3v
    have hw_odd : Odd w := odd_of_dvd_odd_nbt hv_odd ⟨3, by rw [hw_eq, mul_comm]⟩
    have hw2_mod8 : w ^ 2 % 8 = 1 := by
      have hw8 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by
        have := Nat.odd_iff.mp hw_odd
        omega
      rw [sq, Nat.mul_mod]
      rcases hw8 with h | h | h | h <;> rw [h]
    have h2v2_eq : 2 * P.v ^ 2 = 18 * w ^ 2 := by
      rw [hw_eq]
      ring
    have hp144 : P.p % 144 = 17 := by omega
    have hp_mod3 : P.p % 3 = 2 := by omega
    have h2e1_mod3 : (2 * e + 1) % 3 = 2 := by
      rw [← sigma_one_prime_pow_mod_of_mod_eq_one_nbt hq_prime (by decide : 1 < 3) hq3_mod1 (2 * e),
        ← hp_eq]
      exact hp_mod3
    have h2e1_mod48 : (2 * e + 1) % 48 = 17 := by
      rcases h8d with ⟨k, hk⟩
      omega
    exact ⟨hq12, h13, h8d, h2e1_mod48, h17, hp144⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-! #### Certificats d'abondance modulo `4` (`gapFreeMod4One`) pour T4 -/

private theorem finset_prod_eq_sort_prod_nbt (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ((S.sort (· ≤ ·)).map f).prod := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [(hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem pairwise_lt_sort_nbt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem mul_pred_le_of_le_nbt {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have h1 : b * (a - 1) + b = b * a := by
    calc
      b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [ha1]
  have h2 : (b - 1) * a + a = b * a := by
    calc
      (b - 1) * a + a = (b - 1 + 1) * a := by ring
      _ = b * a := by rw [hb1]
  omega

private theorem prod_sub_one_le_prod_nbt : ∀ (l : List ℕ), (l.map (· - 1)).prod ≤ l.prod
  | [] => by simp only [List.map_nil, List.prod_nil, le_refl]
  | b :: t => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le b 1) (prod_sub_one_le_prod_nbt t)

private theorem prod_abundancy_mono_list_nbt : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length ≤ l₂.length),
    (∀ i (h : i < l₁.length), l₂[i]'(lt_of_lt_of_le h hlen) ≤ l₁[i]) →
    (∀ x ∈ l₂, 2 ≤ x) →
    l₁.prod * (l₂.map (· - 1)).prod ≤ (l₁.map (· - 1)).prod * l₂.prod
  | [], l₂, _, _, _ => by
    simp only [List.prod_nil, List.map_nil, one_mul]
    exact prod_sub_one_le_prod_nbt l₂
  | _ :: _, [], hlen, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | a :: t₁, b :: t₂, hlen, hle, hb2 => by
    have hlen' : t₁.length ≤ t₂.length := by
      simp only [List.length_cons] at hlen
      omega
    have hb_ge2 : 2 ≤ b := hb2 b List.mem_cons_self
    have hba : b ≤ a := hle 0 (by simp only [List.length_cons]; omega)
    have hstep : a * (b - 1) ≤ (a - 1) * b := mul_pred_le_of_le_nbt hb_ge2 hba
    have hih := prod_abundancy_mono_list_nbt t₁ t₂ hlen'
      (fun i hi ↦ hle (i + 1) (by simp only [List.length_cons]; omega))
      (fun x hx ↦ hb2 x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.prod_cons]
    calc
      a * t₁.prod * ((b - 1) * (t₂.map (· - 1)).prod)
        = (a * (b - 1)) * (t₁.prod * (t₂.map (· - 1)).prod) := by ring
      _ ≤ ((a - 1) * b) * ((t₁.map (· - 1)).prod * t₂.prod) := Nat.mul_le_mul hstep hih
      _ = (a - 1) * (t₁.map (· - 1)).prod * (b * t₂.prod) := by ring

private theorem list_prod_pos_nbt : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp only [List.prod_nil]; decide
  | a :: t, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self)
      (list_prod_pos_nbt t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem list_abundancy_chunk_mul_nbt {A B : List ℕ} {N₁ D₁ N₂ D₂ : ℕ}
    (hA : A.prod * D₁ ≤ N₁ * (A.map (· - 1)).prod)
    (hB : B.prod * D₂ ≤ N₂ * (B.map (· - 1)).prod) :
    (A ++ B).prod * (D₁ * D₂) ≤ (N₁ * N₂) * ((A ++ B).map (· - 1)).prod := by
  rw [List.prod_append, List.map_append, List.prod_append]
  calc
    A.prod * B.prod * (D₁ * D₂)
      = (A.prod * D₁) * (B.prod * D₂) := by ring
    _ ≤ (N₁ * (A.map (· - 1)).prod) * (N₂ * (B.map (· - 1)).prod) := Nat.mul_le_mul hA hB
    _ = (N₁ * N₂) * ((A.map (· - 1)).prod * (B.map (· - 1)).prod) := by ring

private theorem list_abundancy_chunk_rescale_nbt {B : List ℕ} {N D N' D' : ℕ}
    (hD_pos : 0 < D) (hchunk : B.prod * D ≤ N * (B.map (· - 1)).prod)
    (hscale : N * D' ≤ N' * D) :
    B.prod * D' ≤ N' * (B.map (· - 1)).prod := by
  have hmul : (B.prod * D') * D ≤ (N' * (B.map (· - 1)).prod) * D := by
    calc
      (B.prod * D') * D = (B.prod * D) * D' := by ring
      _ ≤ (N * (B.map (· - 1)).prod) * D' := Nat.mul_le_mul_right D' hchunk
      _ = (N * D') * (B.map (· - 1)).prod := by ring
      _ ≤ (N' * D) * (B.map (· - 1)).prod := Nat.mul_le_mul_right _ hscale
      _ = (N' * (B.map (· - 1)).prod) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hD_pos

private theorem abundancy_erase_list_contradiction_nbt {n q q₀ N D : ℕ} (hperf : Nat.Perfect n)
    (hq_mem : q ∈ n.primeFactors) (hq₀2 : 2 ≤ q₀) (hq₀_le : q₀ ≤ q) (hD_pos : 0 < D)
    (B : List ℕ)
    (hlen : ((n.primeFactors.erase q).sort (· ≤ ·)).length ≤ B.length)
    (hdom : ∀ i (hi : i < ((n.primeFactors.erase q).sort (· ≤ ·)).length),
      B[i]'(lt_of_lt_of_le hi hlen) ≤ ((n.primeFactors.erase q).sort (· ≤ ·))[i])
    (hB2 : ∀ x ∈ B, 2 ≤ x)
    (hchunk : B.prod * D ≤ N * (B.map (· - 1)).prod)
    (hqND : q₀ * N ≤ 2 * (q₀ - 1) * D) : False := by
  set S : Finset ℕ := n.primeFactors.erase q
  set L : List ℕ := S.sort (· ≤ ·)
  have hab : 2 * (q - 1) * (L.map (· - 1)).prod < q * L.prod := by
    have h := (abundancy_radical_totient_bound n hperf).2
    have hP : ∏ r ∈ n.primeFactors, r = q * L.prod := by
      rw [← Finset.mul_prod_erase n.primeFactors (fun r ↦ r) hq_mem]
      have h' := finset_prod_eq_sort_prod_nbt S (fun r ↦ r)
      simpa only [List.map_id'] using congrArg (q * ·) h'
    have hR : ∏ r ∈ n.primeFactors, (r - 1) = (q - 1) * (L.map (· - 1)).prod := by
      rw [← Finset.mul_prod_erase n.primeFactors (· - 1) hq_mem]
      exact congrArg ((q - 1) * ·) (finset_prod_eq_sort_prod_nbt S (· - 1))
    rw [hP, hR, ← mul_assoc] at h
    exact h
  have hB_rat : q * B.prod ≤ 2 * (q - 1) * (B.map (· - 1)).prod := by
    have hq_mono : q * (q₀ - 1) ≤ (q - 1) * q₀ := mul_pred_le_of_le_nbt hq₀2 hq₀_le
    have hpos : 0 < (q₀ - 1) * D := Nat.mul_pos (by omega) hD_pos
    have hmul :
        (q * B.prod) * ((q₀ - 1) * D) ≤
          (2 * (q - 1) * (B.map (· - 1)).prod) * ((q₀ - 1) * D) := by
      calc
        (q * B.prod) * ((q₀ - 1) * D)
          = (q * (q₀ - 1)) * (B.prod * D) := by ring
        _ ≤ ((q - 1) * q₀) * (N * (B.map (· - 1)).prod) := Nat.mul_le_mul hq_mono hchunk
        _ = (q - 1) * (q₀ * N) * (B.map (· - 1)).prod := by ring
        _ ≤ (q - 1) * (2 * (q₀ - 1) * D) * (B.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqND)
        _ = (2 * (q - 1) * (B.map (· - 1)).prod) * ((q₀ - 1) * D) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have hmono : L.prod * (B.map (· - 1)).prod ≤ (L.map (· - 1)).prod * B.prod :=
    prod_abundancy_mono_list_nbt L B hlen hdom hB2
  have hB_pred_pos : 0 < (B.map (· - 1)).prod := by
    refine list_prod_pos_nbt _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hB2 x hx
    omega
  have hcontra : q * L.prod * (B.map (· - 1)).prod < q * L.prod * (B.map (· - 1)).prod := by
    calc
      q * L.prod * (B.map (· - 1)).prod
        = q * (L.prod * (B.map (· - 1)).prod) := by ring
      _ ≤ q * ((L.map (· - 1)).prod * B.prod) := Nat.mul_le_mul_left q hmono
      _ = (L.map (· - 1)).prod * (q * B.prod) := by ring
      _ ≤ (L.map (· - 1)).prod * (2 * (q - 1) * (B.map (· - 1)).prod) :=
          Nat.mul_le_mul_left _ hB_rat
      _ = (2 * (q - 1) * (L.map (· - 1)).prod) * (B.map (· - 1)).prod := by ring
      _ < (q * L.prod) * (B.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hB_pred_pos
  exact lt_irrefl _ hcontra

private def hasSmallDivisor (x : ℕ) : Bool :=
  ([3, 5, 7, 11, 13] : List ℕ).any fun d ↦ d < x && x % d == 0

private def gapFreeMod4One : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      (a % 4 == 1) && (b % 4 == 1) &&
      ((List.range ((b - a) / 4 - 1)).all fun k ↦ hasSmallDivisor (a + 4 * (k + 1))) &&
      gapFreeMod4One (b :: rest)

private theorem gapFreeMod4One_spec_nbt : ∀ (B : List ℕ), gapFreeMod4One B = true →
    ∀ i (hi : i + 1 < B.length) {x : ℕ}, x.Prime → x % 4 = 1 → B[i]'(by omega) < x →
      B[i + 1]'hi ≤ x
  | [], _, _, hi, _, _, _, _ => by simp only [List.length_nil] at hi; omega
  | [_], _, _, hi, _, _, _, _ => by simp only [List.length_singleton] at hi; omega
  | a :: b :: rest, hgap, i, hi, x, hx_prime, hx4, hlt => by
    simp only [gapFreeMod4One, Bool.and_eq_true, beq_iff_eq] at hgap
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
      by_contra hlt_b
      have ha4 : a % 4 = 1 := hgap.1.1.1
      have hb4 : b % 4 = 1 := hgap.1.1.2
      have hxb : x < b := by omega
      have ha_lt_x : a < x := hlt
      have hk_lt : (x - a) / 4 - 1 < (b - a) / 4 - 1 := by omega
      have hall := List.all_eq_true.mp hgap.1.2 ((x - a) / 4 - 1) (List.mem_range.mpr hk_lt)
      have heq : a + 4 * ((x - a) / 4 - 1 + 1) = x := by omega
      rw [heq] at hall
      obtain ⟨d, hd_mem, hd_check⟩ := List.any_eq_true.mp hall
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_check
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
        omega
      have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hd_check.2
      rcases hx_prime.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    | succ j =>
      exact gapFreeMod4One_spec_nbt (b :: rest) hgap.2 j
        (by simp only [List.length_cons] at hi ⊢; omega) hx_prime hx4 hlt

private theorem prime_list_dom_of_gapFreeMod4One_nbt {L B : List ℕ}
    (hL_lt : L.Pairwise (· < ·)) (hL_info : ∀ x ∈ L, x.Prime ∧ x % 4 = 1)
    (hlen : L.length ≤ B.length) (hgap : gapFreeMod4One B = true)
    (h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0) :
    ∀ i (hi : i < L.length), B[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact h0 hi
  | succ j ih =>
    intro hi
    have hj : j < L.length := by omega
    have hih := ih hj
    have hlt_j : L[j]'hj < L[j + 1]'hi :=
      (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj hi (by omega)
    have hBj_lt : B[j]'(by omega) < L[j + 1]'hi := lt_of_le_of_lt hih hlt_j
    have hinfo := hL_info L[j + 1] (List.getElem_mem hi)
    exact gapFreeMod4One_spec_nbt B hgap j (lt_of_lt_of_le hi hlen) hinfo.1 hinfo.2 hBj_lt

/-- **[Bloc 1 — T4]** Obstruction complète de la branche `q % 4 = 3` dans la bande étroite de
Dris : `¬ (3 ∣ n)`, tout facteur premier `r ∣ P.v` vérifie `r % 4 = 1` et `Odd (P.v.factorization r)`,
`22 ≤ omega P.v`, `24 ≤ omega n`, `11 ≤ e`, `23 ≤ 2 * e + 1`, et lorsque `q = 7`, `¬ (5 ∣ n)`,
`13 ≤ r` pour tout `r ∣ P.v`, `3 * omega P.v ≤ 2 * e`, `33 ≤ e` et `67 ≤ 2 * e + 1`. -/
theorem dris_narrow_band_q_mod_four_eq_three_obstruction
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ)
    (hq_mem : q ∈ P.m.primeFactors)
    (hq_u : P.u = q ^ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (h2v2 : 2 * P.v ^ 2 = P.p + 1)
    (hq7 : 7 ≤ q) (he2 : 2 ≤ P.m.factorization q) (hq4 : q % 4 = 3)
    (hcomp : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) :
    ¬ (3 ∣ n) ∧
    (∀ r ∈ P.v.primeFactors, r % 4 = 1 ∧ Odd (P.v.factorization r)) ∧
    (q = 7 → ¬ (5 ∣ n) ∧ ∀ r ∈ P.v.primeFactors, 13 ≤ r) ∧
    22 ≤ omega P.v ∧ 24 ≤ omega n ∧
    11 ≤ P.m.factorization q ∧ 23 ≤ 2 * P.m.factorization q + 1 ∧
    (q = 7 → 3 * omega P.v ≤ 2 * P.m.factorization q ∧
      33 ≤ P.m.factorization q ∧ 67 ≤ 2 * P.m.factorization q + 1) := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  obtain ⟨hs1, _, _, hωv_even, _, _, _, _, q', hq'_mem, _, _, _, hq'_u, _, _, _, hcop_q'v, hσv2', _⟩ :=
    dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := generator_unique_nbt P hq_mem hq'_mem hq_u hq'_u
  have hcop_qv : Nat.Coprime q P.v := hqq' ▸ hcop_q'v
  have hσv2 : σ 1 (P.v ^ 2) = q ^ (2 * e) := by
    have h := hσv2'
    rw [← hqq'] at h
    exact h
  obtain ⟨_, hq_mem_n, herase, hωn_eq, hωv_le_2e, hn_eq⟩ :=
    narrow_band_primeFactors_and_n_eq_nbt P hα1 hs1 hq_u hcop_qv hq_mem hσv2 hcomp
  obtain ⟨hmod3_obs, _, hthree_obs⟩ :=
    dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q hq_mem
      hq_u hp_eq h2v2 hq7 he2 hcomp
  have hnot3 : ¬ (3 ∣ n) := fun h3n ↦ by
    have hq12 := (hthree_obs h3n).1
    omega
  have hr_mod4_and_odd : ∀ r ∈ P.v.primeFactors, r % 4 = 1 ∧ Odd (P.v.factorization r) := by
    intro r hr_mem
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right
        (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr_mem) _) (by decide)) _
    have hr_odd : Odd r := odd_of_dvd_odd_nbt hodd hr_dvd_n
    have hr4 : r % 4 = 1 := by
      have hne3 : r % 4 ≠ 3 := fun hr3 ↦ by
        have hq1 := (hmod3_obs ⟨r, hr_mem, hr3⟩).1
        omega
      have := Nat.odd_iff.mp hr_odd
      omega
    obtain ⟨c, _, hc_odd, hc_eq⟩ := hcomp r hr_mem
    have hσ_mod4 := sigma_one_prime_pow_mod_of_mod_eq_one_nbt hr_prime (by decide : 1 < 4) hr4
      (2 * P.v.factorization r)
    rw [hc_eq, odd_pow_odd_mod_four_nbt hq_odd hc_odd, hq4] at hσ_mod4
    have hf_odd : Odd (P.v.factorization r) := Nat.odd_iff.mpr (by omega)
    exact ⟨hr4, hf_odd⟩
  have hp17 : 17 ≤ P.p := (dris_narrow_band_euler_prime_mod_sixteen n hodd hperf P hα1 hm_lt).2.2
  have hq7_props : q = 7 → ¬ (5 ∣ n) ∧ ∀ r ∈ P.v.primeFactors, 13 ≤ r := by
    intro hq7_eq
    have hnot5 : ¬ (5 ∣ n) := by
      intro h5n
      rw [hn_eq] at h5n
      have h5v : 5 ∈ P.v.primeFactors := by
        rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5n with h5pq | h5v2
        · exfalso
          rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5pq with h5p | h5q
          · have hp5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp h5p
            omega
          · have hq5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq_prime).mp
              ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5q)
            omega
        · exact Nat.mem_primeFactors.mpr
            ⟨by norm_num, (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5v2, P.hv_pos.ne'⟩
      obtain ⟨c, hc1, _, hc_eq⟩ := hcomp 5 h5v
      rw [hq7_eq] at hc_eq
      have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 5)
        (2 * P.v.factorization 5)
      rw [hc_eq] at hgeom
      have h7_dvd : 7 ∣ (5 - 1) * 7 ^ c := dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _
      rcases h7_dvd with ⟨t, ht⟩
      have hmod1 : 5 ^ (2 * P.v.factorization 5 + 1) % 7 = 1 := by
        rw [← hgeom, ht, Nat.add_mul_mod_self_left]
      exact five_pow_odd_mod_seven_ne_one_nbt (P.v.factorization 5) hmod1
    refine ⟨hnot5, fun r hr_mem ↦ ?_⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr4 : r % 4 = 1 := (hr_mod4_and_odd r hr_mem).1
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right
        (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr_mem) _) (by decide)) _
    have hr_ne5 : r ≠ 5 := fun h5 ↦ hnot5 (h5 ▸ hr_dvd_n)
    have hr_ne9 : r ≠ 9 := fun h9 ↦ absurd (h9 ▸ hr_prime) (by norm_num)
    have := hr_prime.two_le
    omega
  have hωv_ge22 : 22 ≤ omega P.v := by
    by_contra hlt
    have hωv_le20 : omega P.v ≤ 20 := by
      rcases hωv_even with ⟨k, hk⟩
      omega
    set S : Finset ℕ := n.primeFactors.erase q
    set L : List ℕ := S.sort (· ≤ ·)
    have hL_len : L.length = omega P.v + 1 := by
      have h1 : L.length = S.card := Finset.length_sort (· ≤ ·)
      have h2 : S.card = omega n - 1 := Finset.card_erase_of_mem hq_mem_n
      omega
    have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_nbt S
    have hL_info : ∀ x ∈ L, x.Prime ∧ x % 4 = 1 := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hx
      rw [herase, Finset.mem_insert] at hxS
      rcases hxS with rfl | hxv
      · exact ⟨P.hp_prime, P.hp4⟩
      · exact ⟨Nat.prime_of_mem_primeFactors hxv, (hr_mod4_and_odd x hxv).1⟩
    let C₂ : List ℕ := [61, 73, 89, 97, 101, 109, 113]
    have hC₂ : C₂.prod * 1000 ≤ 1084 * (C₂.map (· - 1)).prod := by
      dsimp only [C₂]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      norm_num
    let C₃a : List ℕ := [137, 149, 157, 173]
    have hC₃a : C₃a.prod * 10000 ≤ 10266 * (C₃a.map (· - 1)).prod := by
      dsimp only [C₃a]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      norm_num
    by_cases hq_eq7 : q = 7
    · obtain ⟨hnot5, _⟩ := hq7_props hq_eq7
      let C₁_7 : List ℕ := [13, 17, 29, 37, 41, 53]
      let C₃b_7 : List ℕ := [181, 193, 197, 229]
      let C₃_7 : List ℕ := C₃a ++ C₃b_7
      let B : List ℕ := C₁_7 ++ (C₂ ++ C₃_7)
      have hlen : L.length ≤ B.length := by
        have hBlen : B.length = 21 := by decide
        omega
      have hgap : gapFreeMod4One B = true := by decide
      have h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0 := by
        intro hL0
        have hinfo := hL_info L[0] (List.getElem_mem hL0)
        have hmem_n : L[0]'hL0 ∈ n.primeFactors :=
          Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hL0))
        have hne5 : L[0]'hL0 ≠ 5 := fun h5 ↦ hnot5 (h5 ▸ Nat.dvd_of_mem_primeFactors hmem_n)
        have hne9 : L[0]'hL0 ≠ 9 := fun h9 ↦ absurd (h9 ▸ hinfo.1) (by norm_num)
        have := hinfo.1.two_le
        change 13 ≤ L[0]'hL0
        omega
      have hdom := prime_list_dom_of_gapFreeMod4One_nbt hL_lt hL_info hlen hgap h0
      have hB2 : ∀ x ∈ B, 2 ≤ x := by decide
      have hC₁_7 : C₁_7.prod * 1000 ≤ 1281 * (C₁_7.map (· - 1)).prod := by
        dsimp only [C₁_7]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        norm_num
      have hC₃b_7 : C₃b_7.prod * 10000 ≤ 10205 * (C₃b_7.map (· - 1)).prod := by
        dsimp only [C₃b_7]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        norm_num
      have hC₃_7 : C₃_7.prod * 1000 ≤ 1048 * (C₃_7.map (· - 1)).prod :=
        list_abundancy_chunk_rescale_nbt (by norm_num : 0 < 10000 * 10000)
          (list_abundancy_chunk_mul_nbt hC₃a hC₃b_7) (by norm_num)
      have hchunk := list_abundancy_chunk_mul_nbt hC₁_7 (list_abundancy_chunk_mul_nbt hC₂ hC₃_7)
      exact abundancy_erase_list_contradiction_nbt hperf hq_mem_n (by decide : 2 ≤ 7) hq7
        (by norm_num : 0 < 1000 * (1000 * 1000)) B hlen hdom hB2 hchunk (by norm_num)
    · have hq11 : 11 ≤ q := by omega
      let C₁_11 : List ℕ := [5, 13, 17, 29, 37, 41, 53]
      let C₃b_11 : List ℕ := [181, 193, 197]
      let C₃_11 : List ℕ := C₃a ++ C₃b_11
      let B : List ℕ := C₁_11 ++ (C₂ ++ C₃_11)
      have hlen : L.length ≤ B.length := by
        have hBlen : B.length = 21 := by decide
        omega
      have hgap : gapFreeMod4One B = true := by decide
      have h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0 := by
        intro hL0
        have hinfo := hL_info L[0] (List.getElem_mem hL0)
        have := hinfo.1.two_le
        change 5 ≤ L[0]'hL0
        omega
      have hdom := prime_list_dom_of_gapFreeMod4One_nbt hL_lt hL_info hlen hgap h0
      have hB2 : ∀ x ∈ B, 2 ≤ x := by decide
      have hC₁_11 : C₁_11.prod * 1000 ≤ 1601 * (C₁_11.map (· - 1)).prod := by
        dsimp only [C₁_11]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        norm_num
      have hC₃b_11 : C₃b_11.prod * 1000 ≤ 1016 * (C₃b_11.map (· - 1)).prod := by
        dsimp only [C₃b_11]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        norm_num
      have hC₃_11 : C₃_11.prod * 1000 ≤ 1044 * (C₃_11.map (· - 1)).prod :=
        list_abundancy_chunk_rescale_nbt (by norm_num : 0 < 10000 * 1000)
          (list_abundancy_chunk_mul_nbt hC₃a hC₃b_11) (by norm_num)
      have hchunk := list_abundancy_chunk_mul_nbt hC₁_11 (list_abundancy_chunk_mul_nbt hC₂ hC₃_11)
      exact abundancy_erase_list_contradiction_nbt hperf hq_mem_n (by decide : 2 ≤ 11) hq11
        (by norm_num : 0 < 1000 * (1000 * 1000)) B hlen hdom hB2 hchunk (by norm_num)
  have hωn_ge24 : 24 ≤ omega n := by omega
  have he11 : 11 ≤ e := by omega
  have h2e23 : 23 ≤ 2 * e + 1 := by omega
  have hq7_e : q = 7 → 3 * omega P.v ≤ 2 * e ∧ 33 ≤ e ∧ 67 ≤ 2 * e + 1 := by
    intro hq7_eq
    obtain ⟨_, hr13⟩ := hq7_props hq7_eq
    have hσv2_prod :
        ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) = 7 ^ (2 * e) := by
      have hv20 : P.v ^ 2 ≠ 0 := pow_ne_zero 2 P.hv_pos.ne'
      rw [← hq7_eq, ← hσv2, sigma_one_eq_prod_primeFactors hv20, Nat.primeFactors_pow P.v (by decide)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hsum_eq :
        ∑ r ∈ P.v.primeFactors, (σ 1 (r ^ (2 * P.v.factorization r))).factorization 7 = 2 * e := by
      have hprod_fact :
          (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))).factorization 7 =
            (7 ^ (2 * e)).factorization 7 := congrArg (fun x ↦ x.factorization 7) hσv2_prod
      rw [Nat.factorization_prod_apply
          (fun r hr ↦ (sigma_prime_pow_pos_nbt (Nat.prime_of_mem_primeFactors hr) _).ne'),
        (by norm_num : Nat.Prime 7).factorization_pow, Finsupp.single_eq_same] at hprod_fact
      exact hprod_fact
    have h3_le : 3 * omega P.v ≤ 2 * e := by
      unfold omega
      have hconst : 3 * P.v.primeFactors.card = ∑ _ ∈ P.v.primeFactors, 3 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hconst, ← hsum_eq]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hf1 : 1 ≤ P.v.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      obtain ⟨c, _, _, hc_eq⟩ := hcomp r hr
      rw [hq7_eq] at hc_eq
      have h169_lt : 169 < 7 ^ c := by
        have h13 : 13 ≤ r := hr13 r hr
        have hsq : 169 ≤ r ^ 2 := by
          calc
            169 = 13 ^ 2 := by decide
            _ ≤ r ^ 2 := Nat.pow_le_pow_left h13 2
        have hpow : r ^ 2 ≤ r ^ (2 * P.v.factorization r) :=
          Nat.pow_le_pow_right hr_prime.pos (by omega)
        rw [← hc_eq]
        exact lt_of_le_of_lt (le_trans hsq hpow)
          (prime_pow_lt_sigma_prime_pow_nbt hr_prime (by omega))
      have hc3 : 3 ≤ c := by
        by_contra hlt3
        have hpow_le : 7 ^ c ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
        have h49 : 7 ^ 2 = 49 := by decide
        omega
      rw [hc_eq, (by norm_num : Nat.Prime 7).factorization_pow, Finsupp.single_eq_same]
      exact hc3
    exact ⟨h3_le, by omega, by omega⟩
  exact ⟨hnot3, hr_mod4_and_odd, hq7_props, hωv_ge22, hωn_ge24, he11, h2e23, hq7_e⟩

/-! #### Auxiliaires privés pour T5 (`3 ^ (3 * omega P.v)` et borne radicale `48/25`) -/

private theorem sigma_one_prime_pow_strictMono_nbt {r₁ r₂ k : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hk : 1 ≤ k) (hlt : r₁ < r₂) :
    σ 1 (r₁ ^ k) < σ 1 (r₂ ^ k) := by
  rw [sigma_one_prime_pow hr₁, sigma_one_prime_pow hr₂]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simpa only [pow_one] using hlt

private theorem narrow_band_three_pow_omega_v_bound_nbt {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq7 : 7 ≤ q)
    (hσv2 : σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q))
    (hcomp : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) :
    3 ^ (3 * omega P.v) < 9 ^ P.m.factorization q * q := by
  set e : ℕ := P.m.factorization q
  set cfun : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q
  have hσv2_prod :
      ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) = q ^ (2 * e) := by
    have hv20 : P.v ^ 2 ≠ 0 := pow_ne_zero 2 P.hv_pos.ne'
    rw [← hσv2, sigma_one_eq_prod_primeFactors hv20, Nat.primeFactors_pow P.v (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hsum_eq : ∑ r ∈ P.v.primeFactors, cfun r = 2 * e := by
    have hprod_fact :
        (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))).factorization q =
          (q ^ (2 * e)).factorization q := congrArg (fun x ↦ x.factorization q) hσv2_prod
    rw [Nat.factorization_prod_apply
        (fun r hr ↦ (sigma_prime_pow_pos_nbt (Nat.prime_of_mem_primeFactors hr) _).ne'),
      hq_prime.factorization_pow, Finsupp.single_eq_same] at hprod_fact
    exact hprod_fact
  have hc_spec : ∀ r ∈ P.v.primeFactors,
      1 ≤ cfun r ∧ Odd (cfun r) ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ cfun r := by
    intro r hr
    obtain ⟨c, hc1, hc_odd, hc_eq⟩ := hcomp r hr
    have hcf : cfun r = c := by
      dsimp only [cfun]
      rw [hc_eq, hq_prime.factorization_pow, Finsupp.single_eq_same]
    rw [hcf]
    exact ⟨hc1, hc_odd, hc_eq⟩
  set S₁ : Finset ℕ := P.v.primeFactors.filter (fun r ↦ cfun r = 1)
  set S₃ : Finset ℕ := P.v.primeFactors.filter (fun r ↦ ¬ cfun r = 1)
  have hcard_split : S₁.card + S₃.card = omega P.v :=
    Finset.card_filter_add_card_filter_not (fun r ↦ cfun r = 1)
  have hsum_split : ∑ r ∈ S₁, cfun r + ∑ r ∈ S₃, cfun r = 2 * e := by
    rw [Finset.sum_filter_add_sum_filter_not P.v.primeFactors (fun r ↦ cfun r = 1) cfun, hsum_eq]
  have hsum_S₁ : ∑ r ∈ S₁, cfun r = S₁.card := by
    calc
      ∑ r ∈ S₁, cfun r = ∑ _ ∈ S₁, 1 :=
        Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ = S₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_S₃ : 3 * S₃.card ≤ ∑ r ∈ S₃, cfun r := by
    have hconst : 3 * S₃.card = ∑ _ ∈ S₃, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hr_mem, hr_ne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hc1, hc_odd, _⟩ := hc_spec r hr_mem
    have := Nat.odd_iff.mp hc_odd
    omega
  have hexp_le : 3 * omega P.v ≤ 2 * e + 2 * S₁.card := by omega
  have hq_gt : 3 ^ (2 * S₁.card) < q := by
    by_cases hS₁_0 : S₁.card = 0
    · rw [hS₁_0, mul_zero, pow_zero]
      omega
    · have hS₁_pos : 1 ≤ S₁.card := by omega
      have hinj : Set.InjOn (fun r ↦ P.v.factorization r) (S₁ : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ hfeq
        dsimp only at hfeq
        have hr₁_mem : r₁ ∈ P.v.primeFactors := (Finset.mem_filter.mp hr₁).1
        have hr₂_mem : r₂ ∈ P.v.primeFactors := (Finset.mem_filter.mp hr₂).1
        have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
        have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
        have hc₁ : cfun r₁ = 1 := (Finset.mem_filter.mp hr₁).2
        have hc₂ : cfun r₂ = 1 := (Finset.mem_filter.mp hr₂).2
        have hσ₁ : σ 1 (r₁ ^ (2 * P.v.factorization r₁)) = q := by
          have h := (hc_spec r₁ hr₁_mem).2.2
          rwa [hc₁, pow_one] at h
        have hσ₂ : σ 1 (r₂ ^ (2 * P.v.factorization r₂)) = q := by
          have h := (hc_spec r₂ hr₂_mem).2.2
          rwa [hc₂, pow_one] at h
        have hf1 : 1 ≤ P.v.factorization r₁ :=
          (hr₁_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr₁_mem)
        rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
        · exfalso
          have hltσ := sigma_one_prime_pow_strictMono_nbt (k := 2 * P.v.factorization r₁)
            hr₁_prime hr₂_prime (by omega) hlt
          rw [hσ₁, hfeq, hσ₂] at hltσ
          exact lt_irrefl q hltσ
        · exact heq
        · exfalso
          have hltσ := sigma_one_prime_pow_strictMono_nbt (k := 2 * P.v.factorization r₁)
            hr₂_prime hr₁_prime (by omega) hgt
          rw [hσ₁, hfeq, hσ₂] at hltσ
          exact lt_irrefl q hltσ
      have hex_big : ∃ r₀ ∈ S₁, S₁.card ≤ P.v.factorization r₀ := by
        by_contra hno
        push Not at hno
        have hsub : S₁.image (fun r ↦ P.v.factorization r) ⊆ Finset.Ico 1 S₁.card := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          have hr_mem : r ∈ P.v.primeFactors := (Finset.mem_filter.mp hr).1
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
          have hf1 : 1 ≤ P.v.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors hr_mem)
          exact Finset.mem_Ico.mpr ⟨hf1, hno r hr⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hle
        omega
      obtain ⟨r₀, hr₀_S₁, hr₀_big⟩ := hex_big
      have hr₀_mem : r₀ ∈ P.v.primeFactors := (Finset.mem_filter.mp hr₀_S₁).1
      have hr₀_prime : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀_mem
      have hr₀_dvd_n : r₀ ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right
          (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr₀_mem) _) (by decide)) _
      have hr₀_odd : Odd r₀ := odd_of_dvd_odd_nbt hodd hr₀_dvd_n
      have hr₀_ge3 : 3 ≤ r₀ := by
        have := hr₀_prime.two_le
        have := Nat.odd_iff.mp hr₀_odd
        omega
      have hσ_eq_q : σ 1 (r₀ ^ (2 * P.v.factorization r₀)) = q := by
        have h := (hc_spec r₀ hr₀_mem).2.2
        rwa [(Finset.mem_filter.mp hr₀_S₁).2, pow_one] at h
      calc
        3 ^ (2 * S₁.card) ≤ r₀ ^ (2 * S₁.card) := Nat.pow_le_pow_left hr₀_ge3 (2 * S₁.card)
        _ ≤ r₀ ^ (2 * P.v.factorization r₀) := Nat.pow_le_pow_right hr₀_prime.pos (by omega)
        _ < σ 1 (r₀ ^ (2 * P.v.factorization r₀)) :=
            prime_pow_lt_sigma_prime_pow_nbt hr₀_prime (by omega)
        _ = q := hσ_eq_q
  calc
    3 ^ (3 * omega P.v) ≤ 3 ^ (2 * e + 2 * S₁.card) :=
        Nat.pow_le_pow_right (by decide : 0 < 3) hexp_le
    _ = 3 ^ (2 * e) * 3 ^ (2 * S₁.card) := pow_add 3 (2 * e) (2 * S₁.card)
    _ = 9 ^ e * 3 ^ (2 * S₁.card) := by
        rw [pow_mul]
        have h9 : (3 : ℕ) ^ 2 = 9 := by decide
        rw [h9]
    _ < 9 ^ e * q := Nat.mul_lt_mul_of_pos_left hq_gt (pow_pos (by decide : 0 < 9) e)

private theorem narrow_band_radical_tight_nbt {n q : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hq7 : 7 ≤ q) (he8 : 8 ≤ P.m.factorization q)
    (he8_q13 : P.m.factorization q = 8 → 13 ≤ q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (h2v2 : 2 * P.v ^ 2 = P.p + 1) (hcop_qv : Nat.Coprime q P.v) :
    2 * (radical n) ^ 48 < 25 * n ^ 25 ∧ (radical n) ^ 48 < 13 * n ^ 25 := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_eq : P.m = q ^ e * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, hu_eq, one_mul]
  have hn_eq : n = P.p * q ^ (2 * e) * P.v ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * P.v ^ 2
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
  have hrad_le : radical n ≤ P.p * q * P.v := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hmpf : P.m.primeFactors = insert q P.v.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e hq_prime.ne_zero) P.hv_pos.ne',
        Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq_prime, Finset.singleton_union]
    have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦
      (hq_prime.coprime_iff_not_dvd.mp hcop_qv) (Nat.dvd_of_mem_primeFactors hqv)
    have hrad_m : radical P.m = q * radical P.v := by
      unfold radical
      rw [hmpf, Finset.prod_insert hq_not_v]
    have hrad_v_le : radical P.v ≤ P.v :=
      Nat.le_of_dvd P.hv_pos (radical_dvd_self P.hv_pos.ne').1
    rw [hrad_n, hrad_m, ← mul_assoc]
    exact Nat.mul_le_mul_left (P.p * q) hrad_v_le
  have hhalf : 2 * P.p ^ 11 * q ^ 24 < 5 * q ^ (25 * e) := by
    by_cases he_eq8 : e = 8
    · have hq13 : 13 ≤ q := he8_q13 he_eq8
      have h12p_lt : 12 * P.p < 13 * q ^ (2 * e) := by
        rw [hp_eq]
        have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
        have hle : 12 * q ≤ 13 * (q - 1) := by omega
        have hmul : (q - 1) * (12 * σ 1 (q ^ (2 * e))) < (q - 1) * (13 * q ^ (2 * e)) := by
          calc
            (q - 1) * (12 * σ 1 (q ^ (2 * e))) = 12 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
            _ < 12 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
            _ = (12 * q) * q ^ (2 * e) := by ring
            _ ≤ (13 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
            _ = (q - 1) * (13 * q ^ (2 * e)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hpow11 := Nat.pow_lt_pow_left h12p_lt (by decide : 11 ≠ 0)
      have hcoef : 2 * 13 ^ 11 < 5 * 12 ^ 11 := by norm_num
      have hexp : 22 * e + 24 = 25 * e := by omega
      have hmul : 12 ^ 11 * (2 * P.p ^ 11 * q ^ 24) < 12 ^ 11 * (5 * q ^ (25 * e)) := by
        calc
          12 ^ 11 * (2 * P.p ^ 11 * q ^ 24)
            = (12 * P.p) ^ 11 * (2 * q ^ 24) := by rw [mul_pow]; ring
          _ < (13 * q ^ (2 * e)) ^ 11 * (2 * q ^ 24) :=
              Nat.mul_lt_mul_of_pos_right hpow11 (Nat.mul_pos (by decide) (pow_pos hq_prime.pos 24))
          _ = (2 * 13 ^ 11) * (q ^ (22 * e) * q ^ 24) := by
              rw [mul_pow, ← pow_mul]
              have h22 : 2 * e * 11 = 22 * e := by ring
              rw [h22]
              ring
          _ = (2 * 13 ^ 11) * q ^ (25 * e) := by rw [← pow_add, hexp]
          _ < (5 * 12 ^ 11) * q ^ (25 * e) :=
              Nat.mul_lt_mul_of_pos_right hcoef (pow_pos hq_prime.pos _)
          _ = 12 ^ 11 * (5 * q ^ (25 * e)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have he9 : 9 ≤ e := by omega
      have h6p_lt : 6 * P.p < 7 * q ^ (2 * e) := by
        rw [hp_eq]
        have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
        have hle : 6 * q ≤ 7 * (q - 1) := by omega
        have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * q ^ (2 * e)) := by
          calc
            (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
            _ < 6 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
            _ = (6 * q) * q ^ (2 * e) := by ring
            _ ≤ (7 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
            _ = (q - 1) * (7 * q ^ (2 * e)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hpow11 := Nat.pow_lt_pow_left h6p_lt (by decide : 11 ≠ 0)
      have hcoef : 7 ^ 11 < 6 ^ 12 := by norm_num
      have h6_lt_q : 6 < q := by omega
      have hmul : 6 ^ 12 * (P.p ^ 11 * q ^ 24) < 6 ^ 12 * q ^ (25 * e) := by
        calc
          6 ^ 12 * (P.p ^ 11 * q ^ 24)
            = (6 * P.p) ^ 11 * (6 * q ^ 24) := by rw [mul_pow]; ring
          _ < (7 * q ^ (2 * e)) ^ 11 * (q * q ^ 24) :=
              Nat.mul_lt_mul_of_lt_of_lt hpow11
                (Nat.mul_lt_mul_of_pos_right h6_lt_q (pow_pos hq_prime.pos 24))
          _ = 7 ^ 11 * (q ^ (22 * e) * q ^ 25) := by
              rw [mul_pow, ← pow_mul]
              have h22 : 2 * e * 11 = 22 * e := by ring
              have h25 : q * q ^ 24 = q ^ 25 := by rw [← pow_succ']
              rw [h22, h25]
              ring
          _ = 7 ^ 11 * q ^ (22 * e + 25) := by rw [← pow_add]
          _ ≤ 7 ^ 11 * q ^ (25 * e) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq_prime.pos (by omega))
          _ < 6 ^ 12 * q ^ (25 * e) :=
              Nat.mul_lt_mul_of_pos_right hcoef (pow_pos hq_prime.pos _)
      have h1 : P.p ^ 11 * q ^ 24 < q ^ (25 * e) := Nat.lt_of_mul_lt_mul_left hmul
      calc
        2 * P.p ^ 11 * q ^ 24 = 2 * (P.p ^ 11 * q ^ 24) := by ring
        _ < 2 * q ^ (25 * e) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ ≤ 5 * q ^ (25 * e) := Nat.mul_le_mul_right _ (by decide)
  have hsq : 4 * P.p ^ 22 * q ^ 48 < 25 * q ^ (50 * e) := by
    have h2 := Nat.pow_lt_pow_left hhalf (by decide : 2 ≠ 0)
    have hL : (2 * P.p ^ 11 * q ^ 24) ^ 2 = 4 * P.p ^ 22 * q ^ 48 := by ring
    have hR : (5 * q ^ (25 * e)) ^ 2 = 25 * q ^ (50 * e) := by
      rw [mul_pow, ← pow_mul]
      have h50 : 25 * e * 2 = 50 * e := by ring
      rw [h50]
      ring
    rwa [hL, hR] at h2
  have hstep : 2 * (P.p ^ 23 * q ^ 48) < 25 * q ^ (50 * e) * P.v ^ 2 := by
    have hp_lt_2v2 : P.p < 2 * P.v ^ 2 := by omega
    have hmul2 : 2 * (2 * (P.p ^ 23 * q ^ 48)) < 2 * (25 * q ^ (50 * e) * P.v ^ 2) := by
      calc
        2 * (2 * (P.p ^ 23 * q ^ 48))
          = (4 * P.p ^ 22 * q ^ 48) * P.p := by ring
        _ < (25 * q ^ (50 * e)) * (2 * P.v ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hsq hp_lt_2v2
        _ = 2 * (25 * q ^ (50 * e) * P.v ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hmain : 2 * (radical n) ^ 48 < 25 * n ^ 25 := by
    have hrad48 : 2 * (radical n) ^ 48 ≤ 2 * (P.p * q * P.v) ^ 48 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_le 48)
    have hpos : 0 < P.p ^ 25 * P.v ^ 48 :=
      Nat.mul_pos (pow_pos P.hp_prime.pos 25) (pow_pos P.hv_pos 48)
    have hstrict : 2 * (P.p * q * P.v) ^ 48 < 25 * n ^ 25 := by
      calc
        2 * (P.p * q * P.v) ^ 48
          = (2 * (P.p ^ 23 * q ^ 48)) * (P.p ^ 25 * P.v ^ 48) := by ring
        _ < (25 * q ^ (50 * e) * P.v ^ 2) * (P.p ^ 25 * P.v ^ 48) :=
            Nat.mul_lt_mul_of_pos_right hstep hpos
        _ = 25 * (P.p ^ 25 * (q ^ (2 * e)) ^ 25 * (P.v ^ 2) ^ 25) := by
            rw [← pow_mul q (2 * e) 25]
            have h50 : 2 * e * 25 = 50 * e := by ring
            rw [h50]
            ring
        _ = 25 * (P.p * q ^ (2 * e) * P.v ^ 2) ^ 25 := by ring
        _ = 25 * n ^ 25 := by rw [← hn_eq]
    exact lt_of_le_of_lt hrad48 hstrict
  have h13 : (radical n) ^ 48 < 13 * n ^ 25 := by omega
  exact ⟨hmain, h13⟩

private theorem ten_pow_chain_nbt {p m u v n B : ℕ}
    (hB : B = 10) (hu : 8 * B ^ 8 < u) (hp : u ^ 2 < p)
    (h2v2 : 2 * v ^ 2 = p + 1) (hm : m = u * v) (hn : n = p * m ^ 2) :
    5 * B ^ 8 < v ∧ 4 * B ^ 17 < m ∧ B ^ 53 < n := by
  have hB_pos : 0 < B := by omega
  have hv5 : 5 * B ^ 8 < v := by
    have h2sq : 2 * (5 * B ^ 8) ^ 2 < 2 * v ^ 2 := by
      have hu_sq : (8 * B ^ 8) ^ 2 < u ^ 2 := Nat.pow_lt_pow_left hu (by decide)
      have h50 : 50 * (B ^ 8) ^ 2 < 64 * (B ^ 8) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by decide : 50 < 64) (pow_pos (pow_pos hB_pos 8) 2)
      calc
        2 * (5 * B ^ 8) ^ 2 = 50 * (B ^ 8) ^ 2 := by ring
        _ < 64 * (B ^ 8) ^ 2 := h50
        _ = (8 * B ^ 8) ^ 2 := by ring
        _ < u ^ 2 := hu_sq
        _ < p := hp
        _ < p + 1 := Nat.lt_succ_self p
        _ = 2 * v ^ 2 := h2v2.symm
    have hsq : (5 * B ^ 8) ^ 2 < v ^ 2 := Nat.lt_of_mul_lt_mul_left h2sq
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le v) hsq
  have hm4 : 4 * B ^ 17 < m := by
    have hprod : (8 * B ^ 8) * (5 * B ^ 8) < u * v := Nat.mul_lt_mul_of_lt_of_lt hu hv5
    calc
      4 * B ^ 17 = 4 * B * B ^ 16 := by ring
      _ = 40 * B ^ 16 := by rw [hB]
      _ = (8 * B ^ 8) * (5 * B ^ 8) := by ring
      _ < u * v := hprod
      _ = m := hm.symm
  have hp64 : 64 * B ^ 16 < p := by
    have hu_sq : (8 * B ^ 8) ^ 2 < u ^ 2 := Nat.pow_lt_pow_left hu (by decide)
    calc
      64 * B ^ 16 = (8 * B ^ 8) ^ 2 := by ring
      _ < u ^ 2 := hu_sq
      _ < p := hp
  have hm2 : 16 * B ^ 34 < m ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hm4 (by decide : 2 ≠ 0)
    calc
      16 * B ^ 34 = (4 * B ^ 17) ^ 2 := by ring
      _ < m ^ 2 := hsq
  have hn53 : B ^ 53 < n := by
    have hprod := Nat.mul_lt_mul_of_lt_of_lt hp64 hm2
    have hB3 : B ^ 3 = 1000 := by rw [hB]; decide
    have h1000 : 1000 * B ^ 50 < 1024 * B ^ 50 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 1000 < 1024) (pow_pos hB_pos 50)
    calc
      B ^ 53 = B ^ 3 * B ^ 50 := by ring
      _ = 1000 * B ^ 50 := by rw [hB3]
      _ < 1024 * B ^ 50 := h1000
      _ = (64 * B ^ 16) * (16 * B ^ 34) := by ring
      _ < p * m ^ 2 := hprod
      _ = n := hn.symm
  exact ⟨hv5, hm4, hn53⟩

/-- **[Bloc 1 — T5 (Théorème inconditionnel serré dans la bande étroite de Dris)]** :
Synthèse inconditionnelle sur `ℕ` des obstructions modulo `16` et modulo `4` :
`P.p % 16 = 1`, `13 ^ 8 ≤ P.u`, `13 ^ 16 ≤ P.index`, `13 ^ 16 < P.p`, `5 * 10 ^ 8 < P.v`,
`4 * 10 ^ 17 < P.m`, `10 ^ 53 < n`, `2 * (radical n) ^ 48 < 25 * n ^ 25`,
`(radical n) ^ 48 < 13 * n ^ 25`, `¬ (3 ∣ n) → 6 ≤ omega P.v ∧ 8 ≤ omega n`, et existence du
premier générateur `q` avec `8 ≤ e`, `3 ^ (3 * omega P.v) < 9 ^ e * q` et dichotomie modulo `4`. -/
theorem dris_narrow_band_unconditional_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    P.p % 16 = 1 ∧ 13 ^ 8 ≤ P.u ∧ 13 ^ 16 ≤ P.index ∧ 13 ^ 16 < P.p ∧
    5 * 10 ^ 8 < P.v ∧ 4 * 10 ^ 17 < P.m ∧ 10 ^ 53 < n ∧
    2 * (radical n) ^ 48 < 25 * n ^ 25 ∧ (radical n) ^ 48 < 13 * n ^ 25 ∧
    (¬ (3 ∣ n) → 6 ≤ omega P.v ∧ 8 ≤ omega n) ∧
    ∃ q ∈ P.m.primeFactors,
      7 ≤ q ∧ 8 ≤ P.m.factorization q ∧ 17 ≤ 2 * P.m.factorization q + 1 ∧
      (2 * P.m.factorization q + 1).Prime ∧
      P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧
      P.p = σ 1 (q ^ (2 * P.m.factorization q)) ∧ 2 * P.v ^ 2 = P.p + 1 ∧
      Nat.Coprime q P.v ∧ σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q) ∧
      3 ^ (3 * omega P.v) < 9 ^ P.m.factorization q * q ∧
      (q % 4 = 1 → 8 ∣ P.m.factorization q ∧ 13 ≤ q) ∧
      (q % 4 = 3 → 22 ≤ omega P.v ∧ 11 ≤ P.m.factorization q ∧
        (q = 7 → 33 ≤ P.m.factorization q)) := by
  obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, hq7, he2, h2e1_prime, hu_eq, hd_eq, hp_eq, h2v2,
    hcop_qv, hσv2, hcomp⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hp16 : P.p % 16 = 1 :=
    (dris_narrow_band_euler_prime_mod_sixteen n hodd hperf P hα1 hm_lt).1
  have hq4_cases : q % 4 = 1 ∨ q % 4 = 3 := by
    have := Nat.odd_iff.mp hq_odd
    omega
  have hbranch1 : q % 4 = 1 → 8 ∣ e ∧ 13 ≤ q := fun hq1 ↦ by
    obtain ⟨h8d, _, _, h13⟩ :=
      dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one n hodd hperf P hα1 hm_lt q hq_mem hp_eq
        hq7 he2 hq1
    exact ⟨h8d, h13⟩
  have hbranch3 : q % 4 = 3 → 22 ≤ omega P.v ∧ 11 ≤ e ∧ (q = 7 → 33 ≤ e) := fun hq3 ↦ by
    obtain ⟨_, _, _, hωv22, _, he11, _, hq7_e⟩ :=
      dris_narrow_band_q_mod_four_eq_three_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq
        hp_eq h2v2 hq7 he2 hq3 hcomp
    exact ⟨hωv22, he11, fun h7 ↦ (hq7_e h7).2.1⟩
  have he8 : 8 ≤ e := by
    rcases hq4_cases with hq1 | hq3
    · exact (dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one n hodd hperf P hα1 hm_lt q hq_mem
        hp_eq hq7 he2 hq1).2.1
    · have := (hbranch3 hq3).2.1
      omega
  have h2e17 : 17 ≤ 2 * e + 1 := by omega
  have he8_q13 : e = 8 → 13 ≤ q := by
    intro he_eq8
    rcases hq4_cases with hq1 | hq3
    · exact (hbranch1 hq1).2
    · have := (hbranch3 hq3).2.1
      omega
  have hu13 : 13 ^ 8 ≤ P.u := by
    rw [hu_eq]
    rcases hq4_cases with hq1 | hq3
    · have hq13 : 13 ≤ q := (hbranch1 hq1).2
      exact le_trans (Nat.pow_le_pow_left hq13 8) (Nat.pow_le_pow_right hq_prime.pos he8)
    · obtain ⟨_, he11, hq7_33⟩ := hbranch3 hq3
      by_cases hq_eq7 : q = 7
      · have he33 : 33 ≤ e := hq7_33 hq_eq7
        rw [hq_eq7]
        calc
          13 ^ 8 ≤ (7 ^ 2) ^ 8 := Nat.pow_le_pow_left (by decide : 13 ≤ 7 ^ 2) 8
          _ = 7 ^ 16 := by rw [← pow_mul]
          _ ≤ 7 ^ e := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
      · have hq11 : 11 ≤ q := by omega
        calc
          13 ^ 8 = (13 ^ 4) ^ 2 := by rw [← pow_mul]
          _ ≤ (11 ^ 5) ^ 2 := Nat.pow_le_pow_left (by norm_num : 13 ^ 4 ≤ 11 ^ 5) 2
          _ = 11 ^ 10 := by rw [← pow_mul]
          _ ≤ 11 ^ e := Nat.pow_le_pow_right (by decide : 0 < 11) (by omega)
          _ ≤ q ^ e := Nat.pow_le_pow_left hq11 e
  have hd_eq_u2 : P.index = P.u ^ 2 := by
    dsimp only [OddPerfectParams.index]
    rw [hs1, one_mul]
  have hd13 : 13 ^ 16 ≤ P.index := by
    rw [hd_eq_u2]
    calc
      13 ^ 16 = (13 ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ P.u ^ 2 := Nat.pow_le_pow_left hu13 2
  have hp_gt_u2 : P.u ^ 2 < P.p := by
    rw [← hd_eq_u2, hd_eq, hp_eq]
    exact prime_pow_lt_sigma_prime_pow_nbt hq_prime (by omega)
  have hp13 : 13 ^ 16 < P.p := lt_of_le_of_lt hd13 (hd_eq_u2 ▸ hp_gt_u2)
  have hu_gt_8e8 : 8 * 10 ^ 8 < P.u :=
    lt_of_lt_of_le (by norm_num : 8 * 10 ^ 8 < 13 ^ 8) hu13
  have hm_uv : P.m = P.u * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, one_mul]
  have hn_pm2 : n = P.p * P.m ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one]
  obtain ⟨hv5, hm4, hn53⟩ := ten_pow_chain_nbt rfl hu_gt_8e8 hp_gt_u2 h2v2 hm_uv hn_pm2
  obtain ⟨hrad48_25, hrad48_13⟩ :=
    narrow_band_radical_tight_nbt P hα1 hq_mem hq7 he8 he8_q13 hp_eq hs1 hu_eq h2v2 hcop_qv
  obtain ⟨_, _, _, hωn_eq, _, _⟩ :=
    narrow_band_primeFactors_and_n_eq_nbt P hα1 hs1 hu_eq hcop_qv hq_mem hσv2 hcomp
  have hnot3_omega : ¬ (3 ∣ n) → 6 ≤ omega P.v ∧ 8 ≤ omega n := fun h3 ↦ by
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf h3
    exact ⟨by omega, hω8⟩
  have h3pow : 3 ^ (3 * omega P.v) < 9 ^ e * q :=
    narrow_band_three_pow_omega_v_bound_nbt hodd P hq_prime hq7 hσv2 hcomp
  exact ⟨hp16, hu13, hd13, hp13, hv5, hm4, hn53, hrad48_25, hrad48_13, hnot3_omega,
    q, hq_mem, hq7, he8, h2e17, h2e1_prime, hu_eq, hd_eq, hp_eq, h2v2, hcop_qv, hσv2,
    h3pow, hbranch1, hbranch3⟩

/-! ### Bloc 2 — Bornes conditionnelles serrées (`EffectiveABC`, `NTermABC`, `BakerExplicitABC`) -/

/-- **[Bloc 2 — T1 (Bornes *abc* effectives serrées dans la bande étroite de Dris)]** :
Grâce à `8 ≤ e` et `13 ^ 16 ≤ q ^ (2 * e)`, le triplet dédié
`(q - 2) + q ^ (2 * e + 1) = 2 * (q - 1) * P.v ^ 2` donne une famille continue de bornes pour tout
`0 < ε < 6 / 11`, les spécialisations `K (2 / 11) ^ 12`, `K (4 / 11) ^ 24`, `K (1 / 2) ^ 96`
ainsi que le seuil critique `(28561 : ℝ) < K (2 / 11)`. -/
theorem dris_narrow_band_effective_abc_tight (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    ∃ q ∈ P.m.primeFactors,
      P.u = q ^ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
      (∀ ε : ℝ, 0 < ε → ε < 6 / 11 →
        (q : ℝ) ^ (2 * P.m.factorization q) < K ε ^ (16 / (6 - 11 * ε)) ∧
        (n : ℝ) < K ε ^ (48 / (6 - 11 * ε))) ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K (2 / 11) ^ 4 ∧
      (n : ℝ) < K (2 / 11) ^ 12 ∧
      (28561 : ℝ) < K (2 / 11) ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K (4 / 11) ^ 8 ∧
      (n : ℝ) < K (4 / 11) ^ 24 ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K (1 / 2) ^ 32 ∧
      (n : ℝ) < K (1 / 2) ^ 96 := by
  obtain ⟨hs1, hvu, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, hd13, _, _, _, _, _, _, _, q, hq_mem, hq7, he8, _, _, hu_eq, hd_eq, hp_eq, h2v2,
    _, _, _, _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
  obtain ⟨hsum, hcop, _, hrad_qe3⟩ :=
    narrow_band_abc_triplet_nbt P hq_prime hq7 hvu hu_eq (hp_eq ▸ h2v2)
  have hn_lt_nat : n < (q ^ (2 * e)) ^ 3 :=
    narrow_band_n_lt_q_pow_six_e_nbt P hα1 hq_prime hq7 (by omega) hs1 hu_eq hp_eq h2v2
  have hn_lt_r : (n : ℝ) < ((q : ℝ) ^ (2 * e)) ^ 3 := by
    have hcast : (n : ℝ) < (((q ^ (2 * e)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_pow] using hcast
  have hfamily : ∀ ε : ℝ, 0 < ε → ε < 6 / 11 →
      (q : ℝ) ^ (2 * e) < K ε ^ (16 / (6 - 11 * ε)) ∧
      (n : ℝ) < K ε ^ (48 / (6 - 11 * ε)) := by
    intro ε hε hε_lt
    obtain ⟨hK_pos, hABCε⟩ := hABC ε hε
    have habc_raw := hABCε (q - 2) (q ^ (2 * e + 1)) (2 * (q - 1) * P.v ^ 2)
      (by omega) (pow_pos hq_prime.pos (2 * e + 1)) hsum hcop
    have hq_lt_c : ((q ^ (2 * e + 1) : ℕ) : ℝ) < ((2 * (q - 1) * P.v ^ 2 : ℕ) : ℝ) := by
      have hnat : q ^ (2 * e + 1) < 2 * (q - 1) * P.v ^ 2 := by
        rw [← hsum]
        exact Nat.lt_add_of_pos_left (by omega)
      exact_mod_cast hnat
    have hrad_le_r :
        (radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) : ℝ) ≤
          (q : ℝ) ^ (e + 3) := by
      have hcast : ((radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) : ℕ) : ℝ) ≤
          ((q ^ (e + 3) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hrad_qe3
      simpa only [Nat.cast_pow] using hcast
    have hrpow_le :
        (radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) : ℝ) ^ (1 + ε) ≤
          ((q : ℝ) ^ (e + 3)) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_r (by linarith)
    have habc_q : (q : ℝ) ^ (2 * e + 1) < K ε * ((q : ℝ) ^ (e + 3)) ^ (1 + ε) := by
      have hq_cast : (q : ℝ) ^ (2 * e + 1) = ((q ^ (2 * e + 1) : ℕ) : ℝ) := by push_cast; rfl
      rw [hq_cast]
      exact lt_trans hq_lt_c (lt_of_lt_of_le habc_raw (mul_le_mul_of_nonneg_left hrpow_le hK_pos.le))
    set t : ℝ := (6 - 11 * ε) / 16
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have he_r : (8 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he8
    have hexp_le :
        ((2 * e : ℕ) : ℝ) * t + ((e + 3 : ℕ) : ℝ) * (1 + ε) ≤ ((2 * e + 1 : ℕ) : ℝ) := by
      push_cast
      dsimp only [t]
      have hdiff : (2 * (e : ℝ) + 1) - (2 * (e : ℝ) * ((6 - 11 * ε) / 16) +
          ((e : ℝ) + 3) * (1 + ε)) = ((e : ℝ) - 8) * (4 + 6 * ε) / 16 := by ring
      have hnn : (0 : ℝ) ≤ ((e : ℝ) - 8) * (4 + 6 * ε) / 16 := by
        have h1 : (0 : ℝ) ≤ (e : ℝ) - 8 := by linarith
        have h2 : (0 : ℝ) ≤ 4 + 6 * ε := by linarith
        positivity
      linarith
    have hsplit_le :
        ((q : ℝ) ^ (2 * e)) ^ t * ((q : ℝ) ^ (e + 3)) ^ (1 + ε) ≤ (q : ℝ) ^ (2 * e + 1) := by
      rw [← Real.rpow_natCast (q : ℝ) (2 * e), ← Real.rpow_mul hq_pos_r.le,
        ← Real.rpow_natCast (q : ℝ) (e + 3), ← Real.rpow_mul hq_pos_r.le,
        ← Real.rpow_add hq_pos_r, ← Real.rpow_natCast (q : ℝ) (2 * e + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1_r hexp_le
    have hqt_lt : ((q : ℝ) ^ (2 * e)) ^ t < K ε :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit_le habc_q) (by positivity)
    have hinv_pos : 0 < 16 / (6 - 11 * ε) := by
      have hden : 0 < 6 - 11 * ε := by linarith
      positivity
    have hq2e_lt : (q : ℝ) ^ (2 * e) < K ε ^ (16 / (6 - 11 * ε)) := by
      have hraise := Real.rpow_lt_rpow (by positivity) hqt_lt hinv_pos
      have hprod1 : t * (16 / (6 - 11 * ε)) = 1 := by
        dsimp only [t]
        have hden : (6 - 11 * ε : ℝ) ≠ 0 := by linarith
        field_simp [hden]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (2 * e)), hprod1,
        Real.rpow_one] at hraise
      exact hraise
    have hn_lt : (n : ℝ) < K ε ^ (48 / (6 - 11 * ε)) := by
      have hcube : ((q : ℝ) ^ (2 * e)) ^ 3 < (K ε ^ (16 / (6 - 11 * ε))) ^ 3 :=
        pow_lt_pow_left₀ hq2e_lt (by positivity) (by decide : 3 ≠ 0)
      have hpow3 : (K ε ^ (16 / (6 - 11 * ε))) ^ (3 : ℕ) = K ε ^ (48 / (6 - 11 * ε)) := by
        rw [← Real.rpow_natCast (K ε ^ (16 / (6 - 11 * ε))) 3, ← Real.rpow_mul hK_pos.le]
        congr 1
        push_cast
        ring
      rw [hpow3] at hcube
      exact lt_trans hn_lt_r hcube
    exact ⟨hq2e_lt, hn_lt⟩
  have h2_11 : (q : ℝ) ^ (2 * e) < K (2 / 11) ^ 4 ∧ (n : ℝ) < K (2 / 11) ^ 12 := by
    obtain ⟨h1, h2⟩ := hfamily (2 / 11) (by norm_num) (by norm_num)
    have h4 : (16 / (6 - 11 * (2 / 11)) : ℝ) = (4 : ℕ) := by norm_num
    have h12 : (48 / (6 - 11 * (2 / 11)) : ℝ) = (12 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast] at h1
    rw [h12, Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  have hK28561 : (28561 : ℝ) < K (2 / 11) := by
    have hK_pos : 0 < K (2 / 11) := (hABC (2 / 11) (by norm_num)).1
    have h28561_pow4 : (28561 : ℕ) ^ 4 ≤ q ^ (2 * e) := by
      have h13_4 : (28561 : ℕ) = 13 ^ 4 := by norm_num
      have h16 : (13 ^ 4 : ℕ) ^ 4 = 13 ^ 16 := by rw [← pow_mul]
      rw [h13_4, h16, ← hd_eq]
      exact hd13
    have h28561_r : (28561 : ℝ) ^ 4 ≤ (q : ℝ) ^ (2 * e) := by
      have hcast : (((28561 : ℕ) ^ 4 : ℕ) : ℝ) ≤ ((q ^ (2 * e) : ℕ) : ℝ) := by
        exact_mod_cast h28561_pow4
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    exact lt_of_pow_lt_pow_left₀ 4 hK_pos.le (lt_of_le_of_lt h28561_r h2_11.1)
  have h4_11 : (q : ℝ) ^ (2 * e) < K (4 / 11) ^ 8 ∧ (n : ℝ) < K (4 / 11) ^ 24 := by
    obtain ⟨h1, h2⟩ := hfamily (4 / 11) (by norm_num) (by norm_num)
    have h8 : (16 / (6 - 11 * (4 / 11)) : ℝ) = (8 : ℕ) := by norm_num
    have h24 : (48 / (6 - 11 * (4 / 11)) : ℝ) = (24 : ℕ) := by norm_num
    rw [h8, Real.rpow_natCast] at h1
    rw [h24, Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  have h1_2 : (q : ℝ) ^ (2 * e) < K (1 / 2) ^ 32 ∧ (n : ℝ) < K (1 / 2) ^ 96 := by
    obtain ⟨h1, h2⟩ := hfamily (1 / 2) (by norm_num) (by norm_num)
    have h32 : (16 / (6 - 11 * (1 / 2)) : ℝ) = (32 : ℕ) := by norm_num
    have h96 : (48 / (6 - 11 * (1 / 2)) : ℝ) = (96 : ℕ) := by norm_num
    rw [h32, Real.rpow_natCast] at h1
    rw [h96, Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  exact ⟨q, hq_mem, hu_eq, he8, hfamily, h2_11.1, h2_11.2, hK28561, h4_11.1, h4_11.2, h1_2.1, h1_2.2⟩

private theorem sublist_append_singleton_nbt {α : Type*} {S A : List α} {z : α}
    (h : S.Sublist (A ++ [z])) :
    S.Sublist A ∨ ∃ S₁, S = S₁ ++ [z] ∧ S₁.Sublist A := by
  induction A generalizing S with
  | nil =>
    rw [List.nil_append] at h
    cases h with
    | cons _ h' =>
      cases h'
      exact Or.inl List.Sublist.slnil
    | cons_cons _ h' =>
      cases h'
      exact Or.inr ⟨[], rfl, List.Sublist.slnil⟩
  | cons a A ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ h' =>
      rcases ih h' with hsub | ⟨S₁, rfl, hsub⟩
      · exact Or.inl (List.Sublist.cons a hsub)
      · exact Or.inr ⟨S₁, rfl, List.Sublist.cons a hsub⟩
    | cons_cons _ h' =>
      rcases ih h' with hsub | ⟨S₁, rfl, hsub⟩
      · exact Or.inl (List.Sublist.cons_cons a hsub)
      · exact Or.inr ⟨a :: S₁, rfl, List.Sublist.cons_cons a hsub⟩

private theorem sublist_sum_le_of_nonneg_nbt {S A : List ℤ} (hsub : S.Sublist A)
    (hnn : ∀ x ∈ A, 0 ≤ x) : S.sum ≤ A.sum := by
  induction hsub with
  | slnil => exact le_refl 0
  | cons a _ ih =>
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have hle := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith
  | cons_cons a _ ih =>
    have hle := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith

private theorem sublist_sum_lt_of_pos_nbt {S A : List ℤ} (hsub : S.Sublist A)
    (hpos : ∀ x ∈ A, 0 < x) (hlt : S.length < A.length) : S.sum < A.sum := by
  induction hsub with
  | slnil => simp only [List.length_nil] at hlt; omega
  | cons a hsub' _ =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have hle := sublist_sum_le_of_nonneg_nbt hsub'
      fun x hx ↦ le_of_lt (hpos x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons]
    linarith
  | cons_cons a _ ih =>
    simp only [List.length_cons, List.sum_cons] at hlt ⊢
    have hlt' := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) (by omega)
    linarith

private theorem list_sum_pos_of_pos_nbt {S : List ℤ} (hne : S ≠ [])
    (hpos : ∀ x ∈ S, 0 < x) : 0 < S.sum := by
  cases S with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have ht : 0 ≤ t.sum := by
      have hle := sublist_sum_le_of_nonneg_nbt (List.nil_sublist t)
        fun x hx ↦ le_of_lt (hpos x (List.mem_cons_of_mem a hx))
      simpa only [List.sum_nil] using hle
    simp only [List.sum_cons]
    linarith

private theorem sublist_sum_ne_zero_of_pos_init_nbt (A : List ℤ)
    (hpos : ∀ x ∈ A, 0 < x) :
    ∀ S : List ℤ, S.Sublist (A ++ [-A.sum]) → S ≠ [] → S.length < (A ++ [-A.sum]).length →
      S.sum ≠ 0 := by
  intro S hsub hne hlen
  rcases sublist_append_singleton_nbt hsub with hSA | ⟨S₁, rfl, hS₁A⟩
  · have hSpos : 0 < S.sum := list_sum_pos_of_pos_nbt hne fun x hx ↦ hpos x (hSA.subset hx)
    omega
  · simp only [List.length_append, List.length_singleton] at hlen
    have hS₁lt : S₁.sum < A.sum := sublist_sum_lt_of_pos_nbt hS₁A hpos (by omega)
    rw [List.sum_append, List.sum_singleton]
    omega

/-- **[Bloc 2 — T2 (Spécialisation `k = 3` de `NTermABCConjectureStmt`)]** :
`NTermABCConjectureStmt K` entraîne immédiatement `EffectiveABCConjectureStmt (K 3)` via la liste
`L = [(a : ℤ), (b : ℤ), -(c : ℤ)]`. -/
theorem effective_abc_of_nterm_abc (K : ℕ → ℝ → ℝ)
    (hNT : NTermABCConjectureStmt K) :
    EffectiveABCConjectureStmt (K 3) := by
  intro ε hε
  obtain ⟨hK_pos, hNT3⟩ := hNT 3 (by decide) ε hε
  refine ⟨hK_pos, fun a b c ha hb hab hcop ↦ ?_⟩
  let A : List ℤ := [(a : ℤ), (b : ℤ)]
  let L : List ℤ := [(a : ℤ), (b : ℤ), -(c : ℤ)]
  have hc_pos : 0 < c := by omega
  have hL_eq : L = A ++ [-A.sum] := by
    dsimp only [L, A]
    simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero]
    have hsum_z : ((a : ℤ) + (b : ℤ)) = (c : ℤ) := by exact_mod_cast hab
    rw [hsum_z]
  have hlen : L.length = 3 := rfl
  have hne0 : ∀ x ∈ L, x ≠ 0 := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hgcd : L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 := by
    dsimp only [L]
    simp only [List.foldr_cons, List.foldr_nil, Int.natAbs_natCast, Int.natAbs_neg, Nat.gcd_zero_right]
    rw [← Nat.gcd_assoc, hcop.gcd_eq_one, Nat.gcd_one_left]
  have hsum0 : L.sum = 0 := by
    dsimp only [L]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  have hnosub : ∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0 := by
    rw [hL_eq]
    refine sublist_sum_ne_zero_of_pos_init_nbt A fun x hx ↦ ?_
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hbound := hNT3 L hlen hne0 hgcd hsum0 hnosub (-(c : ℤ))
    (by simp only [L, List.mem_cons, true_or, or_true])
  have hprod : (L.map Int.natAbs).prod = a * b * c := by
    dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Int.natAbs_natCast, Int.natAbs_neg, mul_one, mul_assoc]
  have hexp : 2 * ((3 : ℕ) : ℝ) - 5 + ε = 1 + ε := by push_cast; ring
  rw [Int.natAbs_neg, Int.natAbs_natCast, hprod, hexp] at hbound
  exact hbound

/-- **[Bloc 2 — T3a (Bornes `EffectiveABC` + `FourTermABC` à `k = 3` et `k = 4` dans la bande
étroite de Dris)]** :
Sous `EffectiveABCConjectureStmt K3` et `FourTermABCConjectureStmt K4` (tous deux intégralement
pontés depuis `openai/math` dans `external/bridges/CheckABC.lean` et
`external/bridges/CheckHigherABC.lean`), tout nombre parfait impair de la bande étroite satisfait
les bornes à `k = 3` (`K3 (2 / 11)`) et l'identité quadratique à `4` termes (`K4 (1 / 22)`). -/
theorem dris_narrow_band_four_term_abc_bounds (K3 K4 : ℝ → ℝ)
    (hABC3 : EffectiveABCConjectureStmt K3)
    (hABC4 : FourTermABCConjectureStmt K4)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    ∃ q ∈ P.m.primeFactors,
      P.u = q ^ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K3 (2 / 11) ^ 4 ∧
      (n : ℝ) < K3 (2 / 11) ^ 12 ∧
      (28561 : ℝ) < K3 (2 / 11) ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K4 (1 / 22) ^ 32 ∧
      (n : ℝ) < K4 (1 / 22) ^ 96 := by
  obtain ⟨q, hq_mem, hu_eq, he8, _, hq3, hn3, hK28561, _, _, _, _⟩ :=
    dris_narrow_band_effective_abc_tight K3 hABC3
      n hodd hperf P hα1 hm_lt
  obtain ⟨hs1, hvu, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q', hq'_mem, hq'7, _, _, _, hu'_eq, _, hp'_eq, h2v2',
    _, _, _, _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := generator_unique_nbt P hq_mem hq'_mem hu_eq hu'_eq
  subst hqq'
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
  obtain ⟨hsum, hcop, _, hrad_qe3⟩ :=
    narrow_band_abc_triplet_nbt P hq_prime hq'7 hvu hu_eq (hp'_eq ▸ h2v2')
  have hn_lt_nat : n < (q ^ (2 * e)) ^ 3 :=
    narrow_band_n_lt_q_pow_six_e_nbt P hα1 hq_prime hq'7 (by omega) hs1 hu_eq hp'_eq h2v2'
  have hn_lt_r : (n : ℝ) < ((q : ℝ) ^ (2 * e)) ^ 3 := by
    have hcast : (n : ℝ) < (((q ^ (2 * e)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_pow] using hcast
  obtain ⟨hK4_pos, hNT4⟩ := hABC4 (1 / 22) (by norm_num)
  set a : ℕ := q - 2
  set b : ℕ := q ^ (2 * e + 1)
  set c : ℕ := 2 * (q - 1) * P.v ^ 2
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := pow_pos hq_prime.pos (2 * e + 1)
  have hc_pos : 0 < c := by omega
  set t₁ : ℕ := a ^ 2
  set t₂ : ℕ := 2 * a * b
  set t₃ : ℕ := b ^ 2
  set t₄ : ℕ := c ^ 2
  have ht1_pos : 0 < t₁ := pow_pos ha_pos 2
  have ht2_pos : 0 < t₂ := Nat.mul_pos (Nat.mul_pos (by decide) ha_pos) hb_pos
  have ht3_pos : 0 < t₃ := pow_pos hb_pos 2
  have ht4_pos : 0 < t₄ := pow_pos hc_pos 2
  have ht_sum : t₁ + t₂ + t₃ = t₄ := by
    dsimp only [t₁, t₂, t₃, t₄]
    rw [← hsum]
    ring
  let A : List ℤ := [(t₁ : ℤ), (t₂ : ℤ), (t₃ : ℤ)]
  let L : List ℤ := [(t₁ : ℤ), (t₂ : ℤ), (t₃ : ℤ), -(t₄ : ℤ)]
  have hL_eq : L = A ++ [-A.sum] := by
    dsimp only [L, A]
    simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero]
    have hsum_z : (t₁ : ℤ) + ((t₂ : ℤ) + (t₃ : ℤ)) = (t₄ : ℤ) := by
      have h : t₁ + (t₂ + t₃) = t₄ := by omega
      exact_mod_cast h
    rw [hsum_z]
  have hlen : L.length = 4 := rfl
  have hne0 : ∀ x ∈ L, x ≠ 0 := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hgcd : L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 := by
    dsimp only [L]
    simp only [List.foldr_cons, List.foldr_nil, Int.natAbs_natCast, Int.natAbs_neg, Nat.gcd_zero_right]
    set g : ℕ := Nat.gcd t₁ (Nat.gcd t₂ (Nat.gcd t₃ t₄))
    have hg1 : g ∣ t₁ := Nat.gcd_dvd_left _ _
    have hg3 : g ∣ t₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hcop_sq : Nat.Coprime t₁ t₃ := (hcop.pow_left 2).pow_right 2
    have hgdvd1 : g ∣ 1 := by
      rw [← hcop_sq.gcd_eq_one]
      exact Nat.dvd_gcd hg1 hg3
    exact Nat.eq_one_of_dvd_one hgdvd1
  have hsum0 : L.sum = 0 := by
    dsimp only [L]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  have hnosub : ∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0 := by
    rw [hL_eq]
    refine sublist_sum_ne_zero_of_pos_init_nbt A fun x hx ↦ ?_
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hbound4 := hNT4 L hlen hne0 hgcd hsum0 hnosub (t₃ : ℤ)
    (by simp only [L, List.mem_cons, true_or, or_true])
  have hrad_L_le : radical (L.map Int.natAbs).prod ≤ radical (a * b * c) := by
    have hprod_eq : (L.map Int.natAbs).prod = 2 * a ^ 3 * b ^ 3 * c ^ 2 := by
      dsimp only [L, t₁, t₂, t₃, t₄]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Int.natAbs_natCast, Int.natAbs_neg, mul_one]
      ring
    have habc_ne0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha_pos.ne' hb_pos.ne') hc_pos.ne'
    have hsub_pf : (L.map Int.natAbs).prod.primeFactors ⊆ (a * b * c).primeFactors := by
      intro r hr
      rw [hprod_eq] at hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ 2 * a ^ 3 * b ^ 3 * c ^ 2 := Nat.dvd_of_mem_primeFactors hr
      have hr_dvd_abc : r ∣ a * b * c := by
        rcases hr_prime.dvd_mul.mp hr_dvd with hleft | hc2
        · rcases hr_prime.dvd_mul.mp hleft with hleft2 | hb3
          · rcases hr_prime.dvd_mul.mp hleft2 with hr2 | ha3
            · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 (q - 1)) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr_prime.dvd_of_dvd_pow ha3) b) c
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hb3) a) c
        · exact dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hc2) _
      exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_abc, habc_ne0⟩
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub_pf
      fun r hr _ ↦ (Nat.prime_of_mem_primeFactors hr).one_le
  have hrad_L_lt : radical (L.map Int.natAbs).prod < q ^ (e + 3) :=
    lt_of_le_of_lt hrad_L_le hrad_qe3
  have ht3_eq : t₃ = q ^ (4 * e + 2) := by
    dsimp only [t₃, b]
    rw [← pow_mul]
    congr 1
    ring
  have habc4_q : (q : ℝ) ^ (4 * e + 2) < K4 (1 / 22) * ((q : ℝ) ^ (e + 3)) ^ (67 / 22 : ℝ) := by
    have h67 : (3 : ℝ) + (1 / 22 : ℝ) = 67 / 22 := by norm_num
    rw [Int.natAbs_natCast, ht3_eq, h67] at hbound4
    have hrad_r : (radical (L.map Int.natAbs).prod : ℝ) ≤ (q : ℝ) ^ (e + 3) := by
      have hcast : ((radical (L.map Int.natAbs).prod : ℕ) : ℝ) ≤ ((q ^ (e + 3) : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hrad_L_lt
      simpa only [Nat.cast_pow] using hcast
    have hrpow_le :
        (radical (L.map Int.natAbs).prod : ℝ) ^ (67 / 22 : ℝ) ≤
          ((q : ℝ) ^ (e + 3)) ^ (67 / 22 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num)
    have hq_cast : (q : ℝ) ^ (4 * e + 2) = ((q ^ (4 * e + 2) : ℕ) : ℝ) := by push_cast; rfl
    rw [hq_cast]
    exact lt_of_lt_of_le hbound4 (mul_le_mul_of_nonneg_left hrpow_le hK4_pos.le)
  have hexp4_le :
      ((2 * e : ℕ) : ℝ) * (1 / 32 : ℝ) + ((e + 3 : ℕ) : ℝ) * (67 / 22 : ℝ) ≤
        ((4 * e + 2 : ℕ) : ℝ) := by
    have he_r : (8 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he8
    push_cast
    linarith
  have hsplit4 :
      ((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ) * ((q : ℝ) ^ (e + 3)) ^ (67 / 22 : ℝ) ≤
        (q : ℝ) ^ (4 * e + 2) := by
    rw [← Real.rpow_natCast (q : ℝ) (2 * e), ← Real.rpow_mul hq_pos_r.le,
      ← Real.rpow_natCast (q : ℝ) (e + 3), ← Real.rpow_mul hq_pos_r.le,
      ← Real.rpow_add hq_pos_r, ← Real.rpow_natCast (q : ℝ) (4 * e + 2)]
    exact Real.rpow_le_rpow_of_exponent_le hq_ge1_r hexp4_le
  have hq32_lt : ((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ) < K4 (1 / 22) :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit4 habc4_q) (by positivity)
  have hq4 : (q : ℝ) ^ (2 * e) < K4 (1 / 22) ^ 32 := by
    have hraise := pow_lt_pow_left₀ hq32_lt (by positivity) (by decide : 32 ≠ 0)
    have hLHS : (((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = (q : ℝ) ^ (2 * e) := by
      rw [← Real.rpow_natCast (((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ)) 32,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (2 * e))]
      have h1 : (1 / 32 : ℝ) * (32 : ℕ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    rwa [hLHS] at hraise
  have hn4 : (n : ℝ) < K4 (1 / 22) ^ 96 := by
    have hcube := pow_lt_pow_left₀ hq4 (by positivity) (by decide : 3 ≠ 0)
    have h96 : (K4 (1 / 22) ^ 32) ^ 3 = K4 (1 / 22) ^ 96 := by rw [← pow_mul]
    rw [h96] at hcube
    exact lt_trans hn_lt_r hcube
  exact ⟨q, hq_mem, hu_eq, he8, hq3, hn3, hK28561, hq4, hn4⟩

/-- **[Bloc 2 — T3 (Bornes `NTermABC` à `k = 3` et `k = 4` dans la bande étroite de Dris)]** :
Sous `NTermABCConjectureStmt K`, tout nombre parfait impair de la bande étroite satisfait les bornes
à `k = 3` (`K 3 (2 / 11)`) et l'identité quadratique à `4` termes (`K 4 (1 / 22)`). -/
theorem dris_narrow_band_nterm_abc_bounds (K : ℕ → ℝ → ℝ)
    (hNT : NTermABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    ∃ q ∈ P.m.primeFactors,
      P.u = q ^ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K 3 (2 / 11) ^ 4 ∧
      (n : ℝ) < K 3 (2 / 11) ^ 12 ∧
      (28561 : ℝ) < K 3 (2 / 11) ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < K 4 (1 / 22) ^ 32 ∧
      (n : ℝ) < K 4 (1 / 22) ^ 96 :=
  dris_narrow_band_four_term_abc_bounds (K 3) (K 4)
    (effective_abc_of_nterm_abc K hNT) (fourTermABC_of_nTermABC K hNT)
    n hodd hperf P hα1 hm_lt

/-- Nombre de facteurs premiers distincts intervenant dans l'exposant de `ε⁻¹` de la borne *abc*
explicite de Baker sur le triplet dédié `(q - 2) + q ^ (2 * e + 1) = 2 * (q - 1) * v ^ 2`. -/
@[expose] def narrowBandBakerOmega (q e v : ℕ) : ℕ :=
  omega ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * v ^ 2))

/-- **[Bloc 2 — T4a (Encadrement de `narrowBandBakerOmega`)]** :
Dans la bande étroite de Dris, l'exposant de Baker `W = narrowBandBakerOmega q e P.v` vérifie
`6 ≤ W`, `2 + omega P.v ≤ W` et `W ≤ 1 + omega (q - 2) + omega (q - 1) + omega P.v`. -/
theorem narrowBandBakerOmega_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p)
    (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    6 ≤ narrowBandBakerOmega q (P.m.factorization q) P.v ∧
    2 + omega P.v ≤ narrowBandBakerOmega q (P.m.factorization q) P.v ∧
    narrowBandBakerOmega q (P.m.factorization q) P.v ≤
      1 + omega (q - 2) + omega (q - 1) + omega P.v := by
  obtain ⟨_, _, _, _, hωv4, _, _, _, q', hq'_mem, hq'7, _, _, hu'_eq, _, _, _, hcop_q'v, _, _⟩ :=
    dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := generator_unique_nbt P hq_mem hq'_mem hu_eq hu'_eq
  subst hqq'
  set e : ℕ := P.m.factorization q
  set M : ℕ := (q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hM_ne0 : M ≠ 0 := by
    dsimp only [M]
    exact mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero (2 * e + 1) hq_prime.ne_zero))
      (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (pow_ne_zero 2 P.hv_pos.ne'))
  have hv_odd : Odd P.v := by
    have hv_dvd_n : P.v ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v (P.s * P.u)) (by decide)) _
    exact odd_of_dvd_odd_nbt hodd hv_dvd_n
  have h2_not_v : 2 ∉ P.v.primeFactors := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hv_odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2))
  have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦
    (hq_prime.coprime_iff_not_dvd.mp hcop_q'v) (Nat.dvd_of_mem_primeFactors hqv)
  have h2_ne_q : (2 : ℕ) ≠ q := by omega
  have hsub_lb : insert 2 (insert q P.v.primeFactors) ⊆ M.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert] at hr
    rcases hr with hr2 | hrq | hrv
    · rw [hr2]
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hM_ne0⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 2 (q - 1)) _) _
    · rw [hrq]
      refine Nat.mem_primeFactors.mpr ⟨hq_prime, ?_, hM_ne0⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    · refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrv, ?_, hM_ne0⟩
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hrv) (by decide)) _) _
  have h2_not_ins : 2 ∉ insert q P.v.primeFactors := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨h2_ne_q, h2_not_v⟩
  have hcard_lb : (insert 2 (insert q P.v.primeFactors)).card = 2 + omega P.v := by
    rw [Finset.card_insert_of_notMem h2_not_ins, Finset.card_insert_of_notMem hq_not_v]
    unfold omega
    omega
  have hlb_v : 2 + omega P.v ≤ narrowBandBakerOmega q e P.v := by
    change 2 + omega P.v ≤ M.primeFactors.card
    rw [← hcard_lb]
    exact Finset.card_le_card hsub_lb
  have hlb6 : 6 ≤ narrowBandBakerOmega q e P.v := by omega
  have h2_dvd_q1 : 2 ∣ q - 1 := by
    have := Nat.odd_iff.mp hq_odd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hsub_ub :
      M.primeFactors ⊆ {q} ∪ (q - 2).primeFactors ∪ (q - 1).primeFactors ∪ P.v.primeFactors := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hr_prime.dvd_mul.mp hr_dvd with hleft | hright
    · rcases hr_prime.dvd_mul.mp hleft with hq2 | hqpow
      · left; left; right
        exact Nat.mem_primeFactors.mpr ⟨hr_prime, hq2, by omega⟩
      · left; left; left
        exact (Nat.prime_dvd_prime_iff_eq hr_prime hq_prime).mp (hr_prime.dvd_of_dvd_pow hqpow)
    · rcases hr_prime.dvd_mul.mp hright with h2q1 | hv2
      · left; right
        rcases hr_prime.dvd_mul.mp h2q1 with hr2 | hq1
        · exact Nat.mem_primeFactors.mpr ⟨hr_prime, dvd_trans hr2 h2_dvd_q1, by omega⟩
        · exact Nat.mem_primeFactors.mpr ⟨hr_prime, hq1, by omega⟩
      · right
        exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_prime.dvd_of_dvd_pow hv2, P.hv_pos.ne'⟩
  have hub : narrowBandBakerOmega q e P.v ≤ 1 + omega (q - 2) + omega (q - 1) + omega P.v := by
    change M.primeFactors.card ≤ 1 + (q - 2).primeFactors.card + (q - 1).primeFactors.card +
      P.v.primeFactors.card
    have hle := Finset.card_le_card hsub_ub
    have h1 := Finset.card_union_le ({q} ∪ (q - 2).primeFactors ∪ (q - 1).primeFactors) P.v.primeFactors
    have h2 := Finset.card_union_le ({q} ∪ (q - 2).primeFactors) (q - 1).primeFactors
    have h3 := Finset.card_union_le {q} (q - 2).primeFactors
    have h4 : ({q} : Finset ℕ).card = 1 := Finset.card_singleton q
    omega
  exact ⟨hlb6, hlb_v, hub⟩

private theorem baker_optimize_eps_mul_nbt {C A L B : ℝ} {w : ℕ} (hw : 1 ≤ w) (hB : 1 < B)
    (hbound : ∀ ε : ℝ, 0 < ε → L < C * ε ^ (-(w : ℤ)) * A * B ^ ε) :
    L < C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  set ε : ℝ := (w : ℝ) / Real.log B
  have hε_pos : 0 < ε := div_pos hw_pos hlog_pos
  have hstep : L < C * ε ^ (-(w : ℤ)) * A * B ^ ε := hbound ε hε_pos
  have hB_pow : B ^ ε = (Real.exp 1) ^ w := by
    rw [Real.rpow_def_of_pos hB_pos]
    have hmul : Real.log B * ε = (w : ℝ) * 1 := by
      dsimp only [ε]
      rw [mul_div_cancel₀ _ hlog_pos.ne', mul_one]
    rw [hmul, ← Real.exp_natCast_mul]
  have hε_pow : ε ^ (-(w : ℤ)) = (Real.log B / (w : ℝ)) ^ w := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    dsimp only [ε]
    exact inv_div (w : ℝ) (Real.log B)
  have hrhs : C * (Real.log B / (w : ℝ)) ^ w * A * (Real.exp 1) ^ w =
      C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
    have hmp : (Real.exp 1 * Real.log B / (w : ℝ)) ^ w =
        (Real.exp 1) ^ w * (Real.log B / (w : ℝ)) ^ w := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hmp]
    ring
  rwa [hB_pow, hε_pow, hrhs] at hstep

private theorem pow27_omega_le_of_finset_nbt {M K : ℕ} (hM : 0 < M) (S : Finset ℕ)
    (hS_pos : ∀ r ∈ S, 0 < r) (hS_le : ∀ r ∈ S, r ≤ 27)
    (houtside : ∀ r ∈ M.primeFactors, r ∉ S → 27 ≤ r)
    (hcert : 27 ^ S.card ≤ K * ∏ r ∈ S, r) :
    27 ^ omega M ≤ K * M := by
  set A : Finset ℕ := M.primeFactors ∩ S
  set B : Finset ℕ := M.primeFactors \ S
  have hdisj_AB : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto)
  have hunion_AB : A ∪ B = M.primeFactors := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_sub_S : A ⊆ S := Finset.inter_subset_right
  have hcard_M : omega M = A.card + B.card := by
    unfold omega
    rw [← hunion_AB, Finset.card_union_of_disjoint hdisj_AB]
  have hrad_M : radical M = (∏ r ∈ A, r) * (∏ r ∈ B, r) := by
    unfold radical
    rw [← hunion_AB, Finset.prod_union hdisj_AB]
  have hS_split_prod : ∏ r ∈ S, r = (∏ r ∈ A, r) * (∏ r ∈ S \ A, r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub_S]
  have hS_split_card : S.card = A.card + (S \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub_S]
  have hprod_SA_le : ∏ r ∈ S \ A, r ≤ 27 ^ (S \ A).card := by
    calc
      ∏ r ∈ S \ A, r ≤ ∏ _r ∈ S \ A, 27 :=
        Finset.prod_le_prod fun r hr ↦ hS_le r (Finset.mem_sdiff.mp hr).1
      _ = 27 ^ (S \ A).card := Finset.prod_const 27
  have hS_prod_pos : 0 < ∏ r ∈ S, r := Finset.prod_pos hS_pos
  have hA_bound : 27 ^ A.card ≤ K * ∏ r ∈ A, r := by
    have hmul : 27 ^ A.card * (∏ r ∈ S, r) ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by
      calc
        27 ^ A.card * (∏ r ∈ S, r)
          = 27 ^ A.card * ((∏ r ∈ A, r) * (∏ r ∈ S \ A, r)) := by rw [hS_split_prod]
        _ ≤ 27 ^ A.card * ((∏ r ∈ A, r) * 27 ^ (S \ A).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_SA_le)
        _ = (∏ r ∈ A, r) * (27 ^ A.card * 27 ^ (S \ A).card) := by ring
        _ = (∏ r ∈ A, r) * 27 ^ S.card := by rw [← pow_add, ← hS_split_card]
        _ ≤ (∏ r ∈ A, r) * (K * ∏ r ∈ S, r) := Nat.mul_le_mul_left _ hcert
        _ = (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hS_prod_pos
  have hB_bound : 27 ^ B.card ≤ ∏ r ∈ B, r := by
    calc
      27 ^ B.card = ∏ _r ∈ B, 27 := (Finset.prod_const 27).symm
      _ ≤ ∏ r ∈ B, r := Finset.prod_le_prod
          fun r hr ↦ houtside r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
  have hrad_le_M : radical M ≤ M := Nat.le_of_dvd hM (radical_dvd_self hM.ne').1
  calc
    27 ^ omega M = 27 ^ A.card * 27 ^ B.card := by rw [hcard_M, pow_add]
    _ ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ B, r) := Nat.mul_le_mul hA_bound hB_bound
    _ = K * radical M := by rw [hrad_M]; ring
    _ ≤ K * M := Nat.mul_le_mul_left K hrad_le_M

private theorem prime_ge_27_of_not_mem_small_nbt {r : ℕ} (hr : r.Prime)
    (hnot : r ∉ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) : 27 ≤ r := by
  by_contra hlt
  have hne2 : r ≠ 2 := fun h ↦ hnot (by subst h; decide)
  have hne3 : r ≠ 3 := fun h ↦ hnot (by subst h; decide)
  have hne5 : r ≠ 5 := fun h ↦ hnot (by subst h; decide)
  have hnd2 : ¬ (2 ∣ r) := fun h ↦ hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  have hnd3 : ¬ (3 ∣ r) := fun h ↦ hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm
  have hnd5 : ¬ (5 ∣ r) := fun h ↦ hne5 ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h).symm
  have h2 := hr.two_le
  have hcases : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnot (by decide)

private theorem pow27_omega_le_34182_mul_nbt {M : ℕ} (hM : 0 < M) :
    27 ^ omega M ≤ 34182 * M := by
  refine pow27_omega_le_of_finset_nbt hM ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
    (by decide) (by decide) (fun r hr hnot ↦
      prime_ge_27_of_not_mem_small_nbt (Nat.prime_of_mem_primeFactors hr) hnot) ?_
  have hcard : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).card = 9 := by decide
  have hprod : ∏ r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), r = 223092870 := by decide
  rw [hcard, hprod]
  norm_num

private theorem pow27_omega_le_2532_mul_of_odd_nbt {M : ℕ} (hM : 0 < M) (hodd : Odd M) :
    27 ^ omega M ≤ 2532 * M := by
  refine pow27_omega_le_of_finset_nbt hM ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
    (by decide) (by decide) (fun r hr hnot ↦ ?_) ?_
  · have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ne2 : r ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hr))
    refine prime_ge_27_of_not_mem_small_nbt hr_prime fun hmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | hrest
    · exact hr_ne2 rfl
    · exact hnot (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hrest)
  · have hcard : ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).card = 8 := by decide
    have hprod : ∏ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), r = 111546435 := by decide
    rw [hcard, hprod]
    norm_num

private theorem nine_pow_six_e_le_thirteen_pow_nbt {e : ℕ} (he : 16 ≤ e) :
    9 ^ (6 * e) ≤ 13 ^ (10 * e - 72) := by
  induction e, he using Nat.le_induction with
  | base =>
    have h12 : 9 ^ 12 ≤ 13 ^ 11 := by norm_num
    calc
      9 ^ (6 * 16) = (9 ^ 12) ^ 8 := by rw [← pow_mul]
      _ ≤ (13 ^ 11) ^ 8 := Nat.pow_le_pow_left h12 8
      _ = 13 ^ (10 * 16 - 72) := by rw [← pow_mul]
  | succ k hk ih =>
    have hstep : 9 ^ 6 ≤ 13 ^ 10 := le_trans (Nat.pow_le_pow_left (by decide : 9 ≤ 13) 6)
      (Nat.pow_le_pow_right (by decide : 0 < 13) (by decide : 6 ≤ 10))
    have hexp : 10 * (k + 1) - 72 = (10 * k - 72) + 10 := by omega
    calc
      9 ^ (6 * (k + 1)) = 9 ^ (6 * k) * 9 ^ 6 := by rw [mul_add, mul_one, pow_add]
      _ ≤ 13 ^ (10 * k - 72) * 13 ^ 10 := Nat.mul_le_mul ih hstep
      _ = 13 ^ (10 * (k + 1) - 72) := by rw [← pow_add, ← hexp]

private theorem nine_pow_six_e_le_eleven_pow_nbt {e : ℕ} (he : 11 ≤ e) :
    9 ^ (6 * e) ≤ 10 ^ 24 * 11 ^ (10 * e - 72) := by
  induction e, he using Nat.le_induction with
  | base =>
    have h6 : 9 ^ 6 ≤ 4 * 10 ^ 2 * 11 ^ 3 := by norm_num
    have h4_11 : 4 ^ 11 ≤ 10 ^ 2 * 11 ^ 5 := by norm_num
    have h1 : (9 ^ 6) ^ 11 ≤ (4 * 10 ^ 2 * 11 ^ 3) ^ 11 := Nat.pow_le_pow_left h6 11
    have hL : 9 ^ (6 * 11) = (9 ^ 6) ^ 11 := by rw [← pow_mul]
    have hR : (4 * 10 ^ 2 * 11 ^ 3) ^ 11 = 4 ^ 11 * 10 ^ 22 * 11 ^ 33 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [← hL, hR] at h1
    calc
      9 ^ (6 * 11) ≤ 4 ^ 11 * 10 ^ 22 * 11 ^ 33 := h1
      _ ≤ (10 ^ 2 * 11 ^ 5) * 10 ^ 22 * 11 ^ 33 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_11)
      _ = (10 ^ 2 * 10 ^ 22) * (11 ^ 5 * 11 ^ 33) := by ring
      _ = 10 ^ 24 * 11 ^ (10 * 11 - 72) := by rw [← pow_add, ← pow_add]
  | succ k hk ih =>
    have hstep : 9 ^ 6 ≤ 11 ^ 10 := le_trans (Nat.pow_le_pow_left (by decide : 9 ≤ 11) 6)
      (Nat.pow_le_pow_right (by decide : 0 < 11) (by decide : 6 ≤ 10))
    have hexp : 10 * (k + 1) - 72 = (10 * k - 72) + 10 := by omega
    calc
      9 ^ (6 * (k + 1)) = 9 ^ (6 * k) * 9 ^ 6 := by rw [mul_add, mul_one, pow_add]
      _ ≤ (10 ^ 24 * 11 ^ (10 * k - 72)) * 11 ^ 10 := Nat.mul_le_mul ih hstep
      _ = 10 ^ 24 * (11 ^ (10 * k - 72) * 11 ^ 10) := by ring
      _ = 10 ^ 24 * 11 ^ (10 * (k + 1) - 72) := by rw [← pow_add, ← hexp]

private theorem nine_pow_six_e_le_seven_pow_nbt {e : ℕ} (he : 33 ≤ e) :
    9 ^ (6 * e) ≤ 7 ^ (10 * e - 72) := by
  have h531 : 531 * 9 ^ 6 ≤ 7 ^ 10 := by norm_num
  have h343 : 7 ^ 3 ≤ 531 := by norm_num
  have hmul : 7 ^ 72 * 9 ^ (6 * e) ≤ 7 ^ 72 * 7 ^ (10 * e - 72) := by
    have hsplit : 72 + (10 * e - 72) = 10 * e := by omega
    calc
      7 ^ 72 * 9 ^ (6 * e) = (7 ^ 3) ^ 24 * (9 ^ 6) ^ e := by rw [← pow_mul, ← pow_mul]
      _ ≤ 531 ^ 24 * (9 ^ 6) ^ e :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h343 24)
      _ ≤ 531 ^ e * (9 ^ 6) ^ e :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 531) (by omega))
      _ = (531 * 9 ^ 6) ^ e := (mul_pow 531 (9 ^ 6) e).symm
      _ ≤ (7 ^ 10) ^ e := Nat.pow_le_pow_left h531 e
      _ = 7 ^ (10 * e) := by rw [← pow_mul]
      _ = 7 ^ 72 * 7 ^ (10 * e - 72) := by rw [← pow_add, hsplit]
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 7) 72)

/-- **[Bloc 2 — T4b (Bornes *abc* explicites de Baker et élimination complète de `W`)]** :
Sous l'hypothèse explicite de Baker de constante `C > 0`, tout nombre parfait impair de la bande
étroite satisfait la borne libre en `ε`, son optimisation logarithmique, ainsi que les bornes
absolues sans `W` : `(q : ℝ) ^ (2 * e) < (10 : ℝ) ^ 84 * (max C 1) ^ 18` et
`(n : ℝ) < (10 : ℝ) ^ 252 * (max C 1) ^ 54`. -/
theorem dris_narrow_band_baker_abc_bounds (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    ∃ q ∈ P.m.primeFactors,
      P.u = q ^ P.m.factorization q ∧ 8 ≤ P.m.factorization q ∧
      (∀ ε : ℝ, 0 < ε →
        (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          C * ε ^ (-(narrowBandBakerOmega q (P.m.factorization q) P.v : ℤ)) *
            ((q ^ (P.m.factorization q + 3) : ℕ) : ℝ) ^ (1 + ε)) ∧
      (q : ℝ) ^ (2 * P.m.factorization q + 1) <
        C * (Real.exp 1 * Real.log ((q ^ (P.m.factorization q + 3) : ℕ) : ℝ) /
            (narrowBandBakerOmega q (P.m.factorization q) P.v : ℝ)) ^
            narrowBandBakerOmega q (P.m.factorization q) P.v *
          ((q ^ (P.m.factorization q + 3) : ℕ) : ℝ) ∧
      (q : ℝ) ^ (2 * P.m.factorization q) < (10 : ℝ) ^ 84 * (max C 1) ^ 18 ∧
      (n : ℝ) < (10 : ℝ) ^ 252 * (max C 1) ^ 54 := by
  obtain ⟨hs1, hvu, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, hq_mem, hq7, he8, _, _, hu_eq, _, hp_eq, h2v2,
    _, _, h3pow, hbranch1, hbranch3⟩ :=
    dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  set e : ℕ := P.m.factorization q
  set W : ℕ := narrowBandBakerOmega q e P.v
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  obtain ⟨hsum, hcop, _, hrad_qe3⟩ :=
    narrow_band_abc_triplet_nbt P hq_prime hq7 hvu hu_eq (hp_eq ▸ h2v2)
  obtain ⟨hW6, _, hW_ub⟩ := narrowBandBakerOmega_bounds n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hfree : ∀ ε : ℝ, 0 < ε →
      (q : ℝ) ^ (2 * e + 1) <
        C * ε ^ (-(W : ℤ)) * ((q ^ (e + 3) : ℕ) : ℝ) ^ (1 + ε) := by
    intro ε hε
    have habc_raw := hBaker ε hε (q - 2) (q ^ (2 * e + 1)) (2 * (q - 1) * P.v ^ 2)
      (by omega) (pow_pos hq_prime.pos (2 * e + 1)) hsum hcop
    have hq_lt_c : ((q ^ (2 * e + 1) : ℕ) : ℝ) < ((2 * (q - 1) * P.v ^ 2 : ℕ) : ℝ) := by
      have hnat : q ^ (2 * e + 1) < 2 * (q - 1) * P.v ^ 2 := by
        rw [← hsum]
        exact Nat.lt_add_of_pos_left (by omega)
      exact_mod_cast hnat
    have hcoef_pos : 0 < C * ε ^ (-(W : ℤ)) := mul_pos hC (zpow_pos hε _)
    have hrpow_le :
        (radical ((q - 2) * q ^ (2 * e + 1) * (2 * (q - 1) * P.v ^ 2)) : ℝ) ^ (1 + ε) ≤
          ((q ^ (e + 3) : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt hrad_qe3) (by linarith)
    have hq_cast : (q : ℝ) ^ (2 * e + 1) = ((q ^ (2 * e + 1) : ℕ) : ℝ) := by push_cast; rfl
    change ((2 * (q - 1) * P.v ^ 2 : ℕ) : ℝ) < C * ε ^ (-(W : ℤ)) * _ at habc_raw
    rw [hq_cast]
    exact lt_trans hq_lt_c (lt_of_lt_of_le habc_raw (mul_le_mul_of_nonneg_left hrpow_le hcoef_pos.le))
  have hopt : (q : ℝ) ^ (2 * e + 1) <
      C * (Real.exp 1 * Real.log ((q ^ (e + 3) : ℕ) : ℝ) / (W : ℝ)) ^ W *
        ((q ^ (e + 3) : ℕ) : ℝ) := by
    have hB_gt1_nat : 1 < q ^ (e + 3) := one_lt_pow₀ (by omega : 1 < q) (by omega)
    have hB_gt1 : (1 : ℝ) < ((q ^ (e + 3) : ℕ) : ℝ) := by exact_mod_cast hB_gt1_nat
    have hB_pos : (0 : ℝ) < ((q ^ (e + 3) : ℕ) : ℝ) := lt_trans zero_lt_one hB_gt1
    have hW1 : 1 ≤ W := le_trans (by decide : 1 ≤ 6) hW6
    refine baker_optimize_eps_mul_nbt hW1 hB_gt1 fun ε hε ↦ ?_
    have hstep := hfree ε hε
    rwa [Real.rpow_add hB_pos, Real.rpow_one, ← mul_assoc] at hstep
  have h27W_nat : 3 ^ (3 * W) < 3 * 10 ^ 9 * 9 ^ e * q ^ 3 := by
    have hq2_odd : Odd (q - 2) := by
      have := Nat.odd_iff.mp hq_odd
      exact Nat.odd_iff.mpr (by omega)
    have hq2_b : 27 ^ omega (q - 2) ≤ 2532 * q :=
      le_trans (pow27_omega_le_2532_mul_of_odd_nbt (by omega) hq2_odd)
        (Nat.mul_le_mul_left 2532 (by omega))
    have hq1_b : 27 ^ omega (q - 1) ≤ 34182 * q :=
      le_trans (pow27_omega_le_34182_mul_nbt (by omega))
        (Nat.mul_le_mul_left 34182 (by omega))
    have h27_v : 27 ^ omega P.v < 9 ^ e * q := by
      have h27eq : 27 ^ omega P.v = 3 ^ (3 * omega P.v) := by
        have h33 : (27 : ℕ) = 3 ^ 3 := by decide
        rw [h33, ← pow_mul]
      rwa [h27eq]
    have h3W : 3 ^ (3 * W) = 27 ^ W := by
      have h33 : (27 : ℕ) = 3 ^ 3 := by decide
      rw [h33, ← pow_mul]
    have hcoef_lt : 27 * 2532 * 34182 < 3 * 10 ^ 9 := by norm_num
    have hcoef_pos : 0 < 27 * (2532 * q) * (34182 * q) := by positivity
    calc
      3 ^ (3 * W) = 27 ^ W := h3W
      _ ≤ 27 ^ (1 + omega (q - 2) + omega (q - 1) + omega P.v) :=
          Nat.pow_le_pow_right (by decide : 0 < 27) hW_ub
      _ = 27 * 27 ^ omega (q - 2) * 27 ^ omega (q - 1) * 27 ^ omega P.v := by
          rw [pow_add, pow_add, pow_add, pow_one]
      _ ≤ 27 * (2532 * q) * (34182 * q) * 27 ^ omega P.v :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_left 27 hq2_b) hq1_b)
      _ < 27 * (2532 * q) * (34182 * q) * (9 ^ e * q) :=
          Nat.mul_lt_mul_of_pos_left h27_v hcoef_pos
      _ = (27 * 2532 * 34182) * (9 ^ e * q ^ 3) := by ring
      _ < (3 * 10 ^ 9) * (9 ^ e * q ^ 3) :=
          Nat.mul_lt_mul_of_pos_right hcoef_lt (Nat.mul_pos (pow_pos (by decide) e) (pow_pos hq_prime.pos 3))
      _ = 3 * 10 ^ 9 * 9 ^ e * q ^ 3 := by ring
  have hmain_step : (q : ℝ) ^ (2 * e - 12) < (3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e := by
    have h13 := hfree (1 / 3) (by norm_num)
    have hinv3 : (1 / 3 : ℝ) ^ (-(W : ℤ)) = (3 : ℝ) ^ W := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h43 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
    rw [hinv3, h43] at h13
    have hcube := pow_lt_pow_left₀ h13 (by positivity) (by decide : 3 ≠ 0)
    have hLHS : ((q : ℝ) ^ (2 * e + 1)) ^ 3 = (q : ℝ) ^ (6 * e + 3) := by
      rw [← pow_mul]; congr 1; ring
    have hbase_nn : (0 : ℝ) ≤ ((q ^ (e + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrpow3 : (((q ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (q : ℝ) ^ (4 * e + 12) := by
      rw [← Real.rpow_natCast (((q ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) 3,
        ← Real.rpow_mul hbase_nn]
      have h4 : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by norm_num
      rw [h4, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
      congr 1; ring
    have h3W_r : ((3 : ℝ) ^ W) ^ 3 = ((3 ^ (3 * W) : ℕ) : ℝ) := by
      rw [← pow_mul, mul_comm W 3]; push_cast; rfl
    rw [hLHS, mul_pow, mul_pow, hrpow3, h3W_r] at hcube
    have h27W_r : ((3 ^ (3 * W) : ℕ) : ℝ) < (3 * 10 ^ 9 : ℝ) * (9 : ℝ) ^ e * (q : ℝ) ^ 3 := by
      have hcast : ((3 ^ (3 * W) : ℕ) : ℝ) < ((3 * 10 ^ 9 * 9 ^ e * q ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast h27W_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hcomb :
        (q : ℝ) ^ (6 * e + 3) <
          (3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e * (q : ℝ) ^ (4 * e + 15) := by
      have h1 : C ^ 3 * ((3 ^ (3 * W) : ℕ) : ℝ) * (q : ℝ) ^ (4 * e + 12) <
          C ^ 3 * ((3 * 10 ^ 9 : ℝ) * (9 : ℝ) ^ e * (q : ℝ) ^ 3) * (q : ℝ) ^ (4 * e + 12) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h27W_r (pow_pos hC 3)) (by positivity)
      have h2 : C ^ 3 * ((3 * 10 ^ 9 : ℝ) * (9 : ℝ) ^ e * (q : ℝ) ^ 3) * (q : ℝ) ^ (4 * e + 12) =
          (3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e * (q : ℝ) ^ (4 * e + 15) := by
        have hqpow : (q : ℝ) ^ 3 * (q : ℝ) ^ (4 * e + 12) = (q : ℝ) ^ (4 * e + 15) := by
          rw [← pow_add]; congr 1; omega
        calc
          C ^ 3 * ((3 * 10 ^ 9 : ℝ) * (9 : ℝ) ^ e * (q : ℝ) ^ 3) * (q : ℝ) ^ (4 * e + 12)
            = (3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e * ((q : ℝ) ^ 3 * (q : ℝ) ^ (4 * e + 12)) := by
                ring
          _ = (3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e * (q : ℝ) ^ (4 * e + 15) := by rw [hqpow]
      rw [← h2]
      exact lt_trans hcube h1
    have hsplit : 6 * e + 3 = (2 * e - 12) + (4 * e + 15) := by omega
    rw [hsplit, pow_add] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hmax_ge1 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  have hC_le_max : C ≤ max C 1 := le_max_left C 1
  have hC18 : C ^ 18 ≤ (max C 1) ^ 18 := pow_le_pow_left₀ hC.le hC_le_max 18
  have h3e9_6 : (3 * 10 ^ 9 : ℝ) ^ 6 = 729 * (10 : ℝ) ^ 54 := by
    have h54 : 9 * 6 = 54 := by decide
    have h729 : (3 : ℝ) ^ 6 = 729 := by norm_num
    rw [mul_pow, ← pow_mul, h54, h729]
  have hq2e_lt : (q : ℝ) ^ (2 * e) < (10 : ℝ) ^ 84 * (max C 1) ^ 18 := by
    have hq4_cases : q % 4 = 1 ∨ q % 4 = 3 := by
      have := Nat.odd_iff.mp hq_odd
      omega
    rcases hq4_cases with hq1 | hq3
    · obtain ⟨h8d, hq13⟩ := hbranch1 hq1
      by_cases he_eq8 : e = 8
      · have h4 : 2 * e - 12 = 4 := by omega
        have h16 : 2 * e = 16 := by omega
        rw [h4, he_eq8] at hmain_step
        have hpow4 := pow_lt_pow_left₀ hmain_step (by positivity) (by decide : 4 ≠ 0)
        have hLHS4 : ((q : ℝ) ^ 4) ^ 4 = (q : ℝ) ^ 16 := by rw [← pow_mul]
        have hRHS4 :
            ((3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ 8) ^ 4 =
              ((3 * 10 ^ 9 : ℝ) ^ 4 * (9 : ℝ) ^ 32) * C ^ 12 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring
        rw [hLHS4, hRHS4] at hpow4
        have hconst : (3 * 10 ^ 9 : ℝ) ^ 4 * (9 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 84 := by
          have h34 : (3 * 10 ^ 9 : ℝ) ^ 4 = 81 * (10 : ℝ) ^ 36 := by
            have h36 : 9 * 4 = 36 := by decide
            have h81 : (3 : ℝ) ^ 4 = 81 := by norm_num
            rw [mul_pow, ← pow_mul, h36, h81]
          have h9_32 : (9 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 32 :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) 32
          have h81_100 : (81 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
          have h70 : (10 : ℝ) ^ 2 * (10 : ℝ) ^ 36 * (10 : ℝ) ^ 32 = (10 : ℝ) ^ 70 := by
            rw [← pow_add, ← pow_add]
          calc
            (3 * 10 ^ 9 : ℝ) ^ 4 * (9 : ℝ) ^ 32
              = 81 * (10 : ℝ) ^ 36 * (9 : ℝ) ^ 32 := by rw [h34]
            _ ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 36 * (10 : ℝ) ^ 32 := by
                exact mul_le_mul (mul_le_mul_of_nonneg_right h81_100 (by positivity)) h9_32
                  (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 70 := h70
            _ ≤ (10 : ℝ) ^ 84 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
        have hC12 : C ^ 12 ≤ (max C 1) ^ 18 :=
          le_trans (pow_le_pow_left₀ hC.le hC_le_max 12) (pow_le_pow_right₀ hmax_ge1 (by decide))
        rw [h16]
        exact lt_of_lt_of_le hpow4 (mul_le_mul hconst hC12 (by positivity) (by positivity))
      · have he16 : 16 ≤ e := by
          rcases h8d with ⟨k, hk⟩
          omega
        have hpow6 := pow_lt_pow_left₀ hmain_step (by positivity) (by decide : 6 ≠ 0)
        have h9_le_q : (9 : ℝ) ^ (6 * e) ≤ (q : ℝ) ^ (10 * e - 72) := by
          have hnat : 9 ^ (6 * e) ≤ q ^ (10 * e - 72) :=
            le_trans (nine_pow_six_e_le_thirteen_pow_nbt he16)
              (Nat.pow_le_pow_left hq13 (10 * e - 72))
          have hcast : ((9 ^ (6 * e) : ℕ) : ℝ) ≤ ((q ^ (10 * e - 72) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
        have hLHS6 : ((q : ℝ) ^ (2 * e - 12)) ^ 6 = (q : ℝ) ^ (2 * e) * (q : ℝ) ^ (10 * e - 72) := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        have hRHS6 :
            ((3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e) ^ 6 =
              ((3 * 10 ^ 9 : ℝ) ^ 6 * C ^ 18) * (9 : ℝ) ^ (6 * e) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm e 6]
        rw [hLHS6, hRHS6] at hpow6
        have hcomb := lt_of_lt_of_le hpow6 (mul_le_mul_of_nonneg_left h9_le_q (by positivity))
        have hq2e := lt_of_mul_lt_mul_right hcomb (by positivity)
        have hconst : (3 * 10 ^ 9 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 84 := by
          rw [h3e9_6]
          have h729 : (729 : ℝ) ≤ (10 : ℝ) ^ 30 :=
            le_trans (by norm_num : (729 : ℝ) ≤ (10 : ℝ) ^ 3)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 3 ≤ 30))
          calc
            729 * (10 : ℝ) ^ 54 ≤ (10 : ℝ) ^ 30 * (10 : ℝ) ^ 54 :=
              mul_le_mul_of_nonneg_right h729 (by positivity)
            _ = (10 : ℝ) ^ 84 := by rw [← pow_add]
        exact lt_of_lt_of_le hq2e (mul_le_mul hconst hC18 (by positivity) (by positivity))
    · obtain ⟨_, he11, hq7_33⟩ := hbranch3 hq3
      have hpow6 := pow_lt_pow_left₀ hmain_step (by positivity) (by decide : 6 ≠ 0)
      have hLHS6 : ((q : ℝ) ^ (2 * e - 12)) ^ 6 = (q : ℝ) ^ (2 * e) * (q : ℝ) ^ (10 * e - 72) := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      have hRHS6 :
          ((3 * 10 ^ 9 : ℝ) * C ^ 3 * (9 : ℝ) ^ e) ^ 6 =
            ((3 * 10 ^ 9 : ℝ) ^ 6 * C ^ 18) * (9 : ℝ) ^ (6 * e) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm e 6]
      rw [hLHS6, hRHS6] at hpow6
      by_cases hq_eq7 : q = 7
      · have he33 : 33 ≤ e := hq7_33 hq_eq7
        have h9_le_q : (9 : ℝ) ^ (6 * e) ≤ (q : ℝ) ^ (10 * e - 72) := by
          have hnat : 9 ^ (6 * e) ≤ q ^ (10 * e - 72) := by
            rw [hq_eq7]
            exact nine_pow_six_e_le_seven_pow_nbt he33
          have hcast : ((9 ^ (6 * e) : ℕ) : ℝ) ≤ ((q ^ (10 * e - 72) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
        have hcomb := lt_of_lt_of_le hpow6 (mul_le_mul_of_nonneg_left h9_le_q (by positivity))
        have hq2e := lt_of_mul_lt_mul_right hcomb (by positivity)
        have hconst : (3 * 10 ^ 9 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 84 := by
          rw [h3e9_6]
          have h729 : (729 : ℝ) ≤ (10 : ℝ) ^ 30 :=
            le_trans (by norm_num : (729 : ℝ) ≤ (10 : ℝ) ^ 3)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 3 ≤ 30))
          calc
            729 * (10 : ℝ) ^ 54 ≤ (10 : ℝ) ^ 30 * (10 : ℝ) ^ 54 :=
              mul_le_mul_of_nonneg_right h729 (by positivity)
            _ = (10 : ℝ) ^ 84 := by rw [← pow_add]
        exact lt_of_lt_of_le hq2e (mul_le_mul hconst hC18 (by positivity) (by positivity))
      · have hq11 : 11 ≤ q := by omega
        have h9_le_q : (9 : ℝ) ^ (6 * e) ≤ (10 : ℝ) ^ 24 * (q : ℝ) ^ (10 * e - 72) := by
          have hnat : 9 ^ (6 * e) ≤ 10 ^ 24 * q ^ (10 * e - 72) :=
            le_trans (nine_pow_six_e_le_eleven_pow_nbt he11)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq11 (10 * e - 72)))
          have hcast : ((9 ^ (6 * e) : ℕ) : ℝ) ≤ ((10 ^ 24 * q ^ (10 * e - 72) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
        have hcomb :
            (q : ℝ) ^ (2 * e) * (q : ℝ) ^ (10 * e - 72) <
              ((3 * 10 ^ 9 : ℝ) ^ 6 * (10 : ℝ) ^ 24 * C ^ 18) * (q : ℝ) ^ (10 * e - 72) := by
          have h1 := lt_of_lt_of_le hpow6 (mul_le_mul_of_nonneg_left h9_le_q (by positivity))
          convert h1 using 1
          ring
        have hq2e := lt_of_mul_lt_mul_right hcomb (by positivity)
        have hconst : (3 * 10 ^ 9 : ℝ) ^ 6 * (10 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 84 := by
          rw [h3e9_6]
          have h729 : (729 : ℝ) ≤ (10 : ℝ) ^ 6 := by norm_num
          calc
            729 * (10 : ℝ) ^ 54 * (10 : ℝ) ^ 24
              ≤ (10 : ℝ) ^ 6 * (10 : ℝ) ^ 54 * (10 : ℝ) ^ 24 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h729 (by positivity))
                  (by positivity)
            _ = (10 : ℝ) ^ 84 := by rw [← pow_add, ← pow_add]
        exact lt_of_lt_of_le hq2e (mul_le_mul hconst hC18 (by positivity) (by positivity))
  have hn_lt_nat : n < (q ^ (2 * e)) ^ 3 :=
    narrow_band_n_lt_q_pow_six_e_nbt P hα1 hq_prime hq7 (by omega) hs1 hu_eq hp_eq h2v2
  have hn_lt_r : (n : ℝ) < ((q : ℝ) ^ (2 * e)) ^ 3 := by
    have hcast : (n : ℝ) < (((q ^ (2 * e)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_pow] using hcast
  have hn_lt : (n : ℝ) < (10 : ℝ) ^ 252 * (max C 1) ^ 54 := by
    have hcube := pow_lt_pow_left₀ hq2e_lt (by positivity) (by decide : 3 ≠ 0)
    have hRHS3 : ((10 : ℝ) ^ 84 * (max C 1) ^ 18) ^ 3 = (10 : ℝ) ^ 252 * (max C 1) ^ 54 := by
      have h252 : 84 * 3 = 252 := by decide
      have h54 : 18 * 3 = 54 := by decide
      rw [mul_pow, ← pow_mul, ← pow_mul, h252, h54]
    rw [hRHS3] at hcube
    exact lt_trans hn_lt_r hcube
  exact ⟨q, hq_mem, hu_eq, he8, hfree, hopt, hq2e_lt, hn_lt⟩

/-- **[Bloc 2 — T4c (Finitude des nombres parfaits impairs avec `m < p` sous `BakerExplicitABCStmt`)]** :
Sous `BakerExplicitABCStmt`, l'ensemble des nombres parfaits impairs vérifiant `P.m < P.p` est fini. -/
theorem small_m_odd_perfect_finite_of_baker_abc
    (hBaker : BakerExplicitABCStmt) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.m < P.p}.Finite := by
  obtain ⟨C, hC, hBaker_all⟩ := hBaker
  obtain ⟨B, hB⟩ := exists_nat_gt ((10 : ℝ) ^ 252 * (max C 1) ^ 54)
  refine (Set.finite_lt_nat B).subset ?_
  rintro n ⟨hodd, hperf, P, hm_lt⟩
  have hα1 : P.α = 1 := (small_m_forces_alpha_one_and_s_eq_one n hodd hperf P hm_lt).1
  obtain ⟨_, _, _, _, _, _, _, hn_lt⟩ :=
    dris_narrow_band_baker_abc_bounds C hC hBaker_all n hodd hperf P hα1 hm_lt
  exact Nat.cast_lt.mp (lt_trans hn_lt hB)

/-! ### Bloc 3 — Ponts vers `Strategy.Reductions` & filtre anti-*spoof* -/

/-- **[Bloc 3 — T1 (Fermeture de `α = 1` via *abc* effectif serré et borne inférieure `B`)]** :
Dès que `K (2 / 11) ^ 12 ≤ B`, la combinaison de `EffectiveABCConjectureStmt K`,
`GoalNoOddPerfectBelowStmt B` et `GoalNoOddPerfectSmallEulerPowerStmt` ferme
`GoalNoOddPerfectAlphaOneStmt`. -/
theorem no_odd_perfect_alpha_one_of_effective_abc_and_below
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (B : ℕ) (hB : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  refine no_odd_perfect_alpha_one_of_narrow_band_bound B acquaah_konyagin_upper_bound
    alpha_one_dris_window ?_ hBelow hSmall
  intro n hodd hperf P hα1 _ hu_lt
  have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
  obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
    dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
  exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB)

/-- **[Bloc 3 — T2a (Fermeture de `α = 1` via `EffectiveABC` + `FourTermABC` et borne `B`)]** :
Dès que `K3 (2 / 11) ^ 12 ≤ B` ou `K4 (1 / 22) ^ 96 ≤ B`, la combinaison de
`EffectiveABCConjectureStmt K3`, `FourTermABCConjectureStmt K4`, `GoalNoOddPerfectBelowStmt B` et
`GoalNoOddPerfectSmallEulerPowerStmt` ferme `GoalNoOddPerfectAlphaOneStmt` (n'utilise que les cas
`k ∈ {3, 4}` intégralement pontés dans `external/bridges/{CheckABC,CheckHigherABC}.lean`). -/
theorem no_odd_perfect_alpha_one_of_four_term_abc_and_below
    (K3 K4 : ℝ → ℝ)
    (hABC3 : EffectiveABCConjectureStmt K3)
    (hABC4 : FourTermABCConjectureStmt K4)
    (B : ℕ) (hB : K3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K4 (1 / 22) ^ 96 ≤ (B : ℝ))
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  refine no_odd_perfect_alpha_one_of_narrow_band_bound B acquaah_konyagin_upper_bound
    alpha_one_dris_window ?_ hBelow hSmall
  intro n hodd hperf P hα1 _ hu_lt
  have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
  obtain ⟨_, _, _, _, _, hn3, _, _, hn4⟩ :=
    dris_narrow_band_four_term_abc_bounds K3 K4 hABC3 hABC4 n hodd hperf P hα1 hm_lt
  rcases hB with hB3 | hB4
  · exact Nat.cast_lt.mp (lt_of_lt_of_le hn3 hB3)
  · exact Nat.cast_lt.mp (lt_of_lt_of_le hn4 hB4)

/-- **[Bloc 3 — T2 (Fermeture de `α = 1` via `NTermABC` et borne inférieure `B`)]** :
Dès que `K 3 (2 / 11) ^ 12 ≤ B` ou `K 4 (1 / 22) ^ 96 ≤ B`, la combinaison de
`NTermABCConjectureStmt K`, `GoalNoOddPerfectBelowStmt B` et
`GoalNoOddPerfectSmallEulerPowerStmt` ferme `GoalNoOddPerfectAlphaOneStmt`. -/
theorem no_odd_perfect_alpha_one_of_nterm_abc_and_below
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (B : ℕ) (hB : K 3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K 4 (1 / 22) ^ 96 ≤ (B : ℝ))
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt :=
  no_odd_perfect_alpha_one_of_four_term_abc_and_below (K 3) (K 4)
    (effective_abc_of_nterm_abc K hNT) (fourTermABC_of_nTermABC K hNT) B hB hBelow hSmall

/-- **[Bloc 3 — T3 (Fermeture de `α = 1` via Baker explicite et borne inférieure `B`)]** :
Dès que `(10 : ℝ) ^ 252 * (max C 1) ^ 54 ≤ B`, la combinaison de l'hypothèse explicite de Baker,
`GoalNoOddPerfectBelowStmt B` et `GoalNoOddPerfectSmallEulerPowerStmt` ferme
`GoalNoOddPerfectAlphaOneStmt`. -/
theorem no_odd_perfect_alpha_one_of_baker_abc_and_below
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (B : ℕ) (hB : (10 : ℝ) ^ 252 * (max C 1) ^ 54 ≤ (B : ℝ))
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  refine no_odd_perfect_alpha_one_of_narrow_band_bound B acquaah_konyagin_upper_bound
    alpha_one_dris_window ?_ hBelow hSmall
  intro n hodd hperf P hα1 _ hu_lt
  have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
  obtain ⟨_, _, _, _, _, _, _, hn_lt⟩ :=
    dris_narrow_band_baker_abc_bounds C hC hBaker n hodd hperf P hα1 hm_lt
  exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB)

/-- **[Bloc 3 — T4 (Spécialisation inconditionnelle à `B = 48885890625`)]** :
Décharge `GoalNoOddPerfectBelowStmt 48885890625` via `no_odd_perfect_below_48885890625`
(`GrunAndMinFac.lean`). -/
theorem no_odd_perfect_alpha_one_of_effective_abc_below_48885890625
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hB : K (2 / 11) ^ 12 ≤ (48885890625 : ℝ))
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt :=
  no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC 48885890625
    (by simpa only [Nat.cast_ofNat] using hB) no_odd_perfect_below_48885890625 hSmall

/-- **[Bloc 3 — T5 (Élimination inconditionnelle de la bande étroite sous seuil `K (2 / 11) ≤ 28561`)]** :
Sous `EffectiveABCConjectureStmt K` avec `K (2 / 11) ≤ 28561`, la bande étroite de Dris est vide
(`GoalAlphaOneDrisNarrowBandImpossibleStmt`), sans aucune hypothèse de borne inférieure sur `n`. -/
theorem dris_narrow_band_impossible_of_abc_threshold
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hK : K (2 / 11) ≤ 28561) :
    GoalAlphaOneDrisNarrowBandImpossibleStmt := by
  intro n hodd hperf P hα1 _ hu_lt
  have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
  obtain ⟨_, _, _, _, _, _, _, hK_gt, _⟩ :=
    dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
  linarith

/-- **[Bloc 3 — T6 (Élimination de la bande étroite via Ochem–Rao + *abc* ou Baker)]** :
Sous `OchemRaoLowerBoundStmt` (`10 ^ 1500 < n`), dès que soit `K (2 / 11) ≤ 10 ^ 125` sous *abc*
effectif, soit `C ≤ 10 ^ 23` sous *abc* explicite de Baker, la bande étroite de Dris est vide
(`GoalAlphaOneDrisNarrowBandImpossibleStmt`). -/
theorem dris_narrow_band_impossible_of_ochem_rao_and_abc_or_baker
    (hOR : OchemRaoLowerBoundStmt)
    (hCond :
      (∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125) ∨
      (∃ C : ℝ, 0 < C ∧ C ≤ (10 : ℝ) ^ 23 ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
            (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))) :
    GoalAlphaOneDrisNarrowBandImpossibleStmt := by
  intro n hodd hperf P hα1 _ hu_lt
  have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
  have hn_gt_nat : 10 ^ 1500 < n := (hOR n hodd hperf).1
  have hn_gt : (10 : ℝ) ^ 1500 < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hn_gt_nat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  rcases hCond with ⟨K, hABC, hK_le⟩ | ⟨C, hC_pos, hC_le, hBaker⟩
  · have hK_pos : 0 < K (2 / 11) := (hABC (2 / 11) (by norm_num)).1
    obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
      dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
    have hle : K (2 / 11) ^ 12 ≤ (10 : ℝ) ^ 1500 := by
      have h1500 : 125 * 12 = 1500 := by decide
      calc
        K (2 / 11) ^ 12 ≤ ((10 : ℝ) ^ 125) ^ 12 := pow_le_pow_left₀ hK_pos.le hK_le 12
        _ = (10 : ℝ) ^ (125 * 12) := by rw [← pow_mul]
        _ = (10 : ℝ) ^ 1500 := by rw [h1500]
    exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)
  · obtain ⟨_, _, _, _, _, _, _, hn_lt⟩ :=
      dris_narrow_band_baker_abc_bounds C hC_pos hBaker n hodd hperf P hα1 hm_lt
    have hmax_le : max C 1 ≤ (10 : ℝ) ^ 23 :=
      max_le hC_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
    have hle : (10 : ℝ) ^ 252 * (max C 1) ^ 54 ≤ (10 : ℝ) ^ 1500 := by
      have hpow54 : (max C 1) ^ 54 ≤ (10 : ℝ) ^ 1242 := by
        have h1242 : 23 * 54 = 1242 := by decide
        calc
          (max C 1) ^ 54 ≤ ((10 : ℝ) ^ 23) ^ 54 :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_right C 1)) hmax_le 54
          _ = (10 : ℝ) ^ (23 * 54) := by rw [← pow_mul]
          _ = (10 : ℝ) ^ 1242 := by rw [h1242]
      have h1494 : 252 + 1242 = 1494 := by decide
      calc
        (10 : ℝ) ^ 252 * (max C 1) ^ 54
          ≤ (10 : ℝ) ^ 252 * (10 : ℝ) ^ 1242 :=
              mul_le_mul_of_nonneg_left hpow54 (pow_nonneg (by norm_num) 252)
        _ = (10 : ℝ) ^ (252 + 1242) := by rw [← pow_add]
        _ = (10 : ℝ) ^ 1494 := by rw [h1494]
        _ ≤ (10 : ℝ) ^ 1500 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
    exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)

/-- **[Bloc 3 — T7 (Filtre anti-*spoof* symbolique sur `descartesSpoof`)]** :
Le *spoof* de Descartes (`22021 * 3003 ^ 2 = 198585576189`) appartient à la bande étroite formelle
(`3003 < 22021`), mais viole simultanément :
- la congruence modulo `16` (`22021 % 16 = 5 ≠ 1`) ;
- l'identité `2 * v ^ 2 = p + 1` (`11011 = 7 * 11 ^ 2 * 13` n'est pas un carré) ;
- les minorations inconditionnelles `4 * 10 ^ 17 < P.m` et `10 ^ 53 < n` ;
- la primalité de sa base d'Euler (`22021 = 19 ^ 2 * 61`). -/
theorem descartesSpoof_narrow_band_tight_filter :
    3003 < 22021 ∧
    22021 % 16 = 5 ∧
    (¬ ∃ v : ℕ, 2 * v ^ 2 = 22021 + 1) ∧
    3003 < 4 * 10 ^ 17 ∧
    (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
    (spoofValue descartesSpoof).natAbs < 10 ^ 53 ∧
    22021 = 19 ^ 2 * 61 ∧
    ¬ Nat.Prime 22021 := by
  have hval : (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 := by
    unfold descartesSpoof spoofValue
    norm_num
  have hnot_sq : ¬ ∃ v : ℕ, 2 * v ^ 2 = 22021 + 1 := by
    rintro ⟨v, hv⟩
    have hv2 : v ^ 2 = 11011 := by omega
    by_cases hle : v ≤ 104
    · have hsq : v ^ 2 ≤ 104 ^ 2 := Nat.pow_le_pow_left hle 2
      have h104 : 104 ^ 2 = 10816 := by decide
      omega
    · have hge : 105 ≤ v := by omega
      have hsq : 105 ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hge 2
      have h105 : 105 ^ 2 = 11025 := by decide
      omega
  have hm_lt : 3003 < 4 * 10 ^ 17 :=
    lt_of_lt_of_le (by norm_num : 3003 < 4 * 10 ^ 3)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 3 ≤ 17)))
  have hn_lt : (spoofValue descartesSpoof).natAbs < 10 ^ 53 := by
    rw [hval]
    exact lt_of_lt_of_le (by norm_num : 22021 * 3003 ^ 2 < 10 ^ 12)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 12 ≤ 53))
  have hnot_prime : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨1159, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h | h <;> omega
  exact ⟨by decide, by decide, hnot_sq, hm_lt, hval, hn_lt, by norm_num, hnot_prime⟩

end Strategy.Proofs
