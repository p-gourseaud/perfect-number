module

public import Strategy.Proofs.LucaPomeranceUpper
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.LockBFactorization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Axe 4 — Régime radical serré inconditionnel (`rad(n) ^ 62 < n ^ 39`, `T6`)

Amélioration inconditionnelle en arithmétique pure sur `ℕ` (zéro `ℝ`, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro `instance`) de la borne de Klurman (2016) (`rad(n) ^ 14 < n ^ 9`) :
- **Bloc 0** : auxiliaires privés (`_rrt`), lemme Brauer `3 * q * rad(n) ≤ P.p * P.m`, extraction
  des diviseurs cyclotomiques de `P.index` et réductions d'exposants ;
- **Bloc 1 (`T1–T3`)** : constantes exactes `k = m / rad(m) ∈ {15, 21, 35, 77}`, régime `5 ≤ α`
  (`968877 * rad(n) ^ 2 ≤ n`, `9 ≤ α → 34453125 * rad(n) ^ 2 ≤ n`), couplage Zelinsky `P_k(n)`
  (`(15 * rad(n)) ^ (2 * k - 1) < n ^ k`), et effondrement complet de la Branche (H) vers `5 / 8` ;
- **Bloc 2 (`T4`)** : effondrement complet du Cas C2 de Klurman vers `5 / 8` (`rad(n) ^ 8 < n ^ 5`) ;
- **Bloc 3 (`T5–T9`)** : descente C1 profondeur 1 (`19 / 30`) et profondeur 2 (`39 / 62`),
  théorèmes globaux `rad(n) ^ 30 < n ^ 19`, `rad(n) ^ 62 < n ^ 39`, extension aux parfaits pairs
  (`rad(n) ^ 62 < 2 ^ 62 * n ^ 39`, `C = 1` pour `7 ≤ k`), et filtre anti-*spoof* `O(1)`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_rrt`, 100 % `ℕ`) -/

private theorem m_pos_rrt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_19538715893697_rrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    19538715893697 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_19538715893697 n (by omega) hodd hperf

private theorem odd_of_dvd_odd_rrt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt hodd hqdvd

private theorem alpha_one_basic_eqs_rrt {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_rrt {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem euler_prime_cube_lt_three_mul_rrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem radical_sq_le_225_rrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc
    225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem pow_pred_mul_radical_le_rrt {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem radical_factorization_apply_rrt (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
      ∑ p ∈ m.primeFactors, if q = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem m_div_radical_properties_rrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    let k := P.m / radical P.m
    0 < k ∧ Odd k ∧ k * radical P.m = P.m ∧ 15 ≤ k ∧
    (∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1) ∧
    (∀ q : ℕ, q.Prime → k ≠ q) ∧
    (∀ q : ℕ, q.Prime → k = q ^ 2 → 3 ∣ n ∧ q % 3 = 1 ∧ q ≠ 7 ∧ q ≠ 13) := by
  intro k
  have hm_pos : 0 < P.m := m_pos_rrt P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hm_eq
    omega
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hk_dvd_m (by decide)) _
  have hk_odd : Odd k := odd_of_dvd_odd_rrt hodd hk_dvd_n
  have hk_ge15 : 15 ≤ k := by
    have h15 : 15 * radical P.m ≤ k * radical P.m :=
      le_trans (fifteen_mul_radical_m_le n hodd hperf P).1 hm_eq.symm.le
    exact Nat.le_of_mul_le_mul_right h15 hrad_pos
  have hfact : ∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1 := by
    intro q hq
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply,
      radical_factorization_apply_rrt P.m q]
    simp only [hq, ↓reduceIte]
  have hk_not_prime : ∀ q : ℕ, q.Prime → k ≠ q := by
    intro q hq heq
    have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, heq ▸ hk_dvd_m, hm0⟩
    have hq_e : P.m.factorization q = 2 := by
      rw [hfact q hq_mem, heq, hq.factorization_self]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkq : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp hdvd)
      rw [hfact r hr, hkq, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hq_mem hq_e hrest
  have hk_sq : ∀ q : ℕ, q.Prime → k = q ^ 2 → 3 ∣ n ∧ q % 3 = 1 ∧ q ≠ 7 ∧ q ≠ 13 := by
    intro q hq heq
    have hq_dvd_m : q ∣ P.m := dvd_trans (dvd_pow_self q (by decide)) (heq ▸ hk_dvd_m)
    have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_m, hm0⟩
    have hq_e : P.m.factorization q = 3 := by
      rw [hfact q hq_mem, heq, hq.factorization_pow, Finsupp.single_eq_same]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkq : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow hdvd))
      rw [hfact r hr, hkq, zero_add]
    exact hagis_mcdaniel_cubic_three_dvd_and_cases n hodd hperf P hq_mem hq_e hrest
  exact ⟨hk_pos, hk_odd, hm_eq, hk_ge15, hfact, hk_not_prime, hk_sq⟩

private theorem brauer_three_mul_q_mul_rad_le_rrt {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) :
    3 * q * radical n ≤ P.p * P.m := by
  have hprops := m_div_radical_properties_rrt hodd hperf P
  dsimp only at hprops
  rcases hprops with ⟨hk_pos, hk_odd, hm_eq, _, hfact, hk_not_prime, _⟩
  set k := P.m / radical P.m
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hkq : k.factorization q = 1 := by
    have h := hfact q hq_mem
    omega
  have hq_dvd_k : q ∣ k := by
    have : q ^ 1 ∣ k := (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    simpa only [pow_one] using this
  obtain ⟨t, ht⟩ := hq_dvd_k
  have ht_odd : Odd t := odd_of_dvd_odd_rrt hk_odd ⟨q, by rw [ht, mul_comm]⟩
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    rw [h1, mul_one] at ht
    exact hk_not_prime q hq_prime ht
  have ht_ge3 : 3 ≤ t := by
    have := Nat.odd_iff.mp ht_odd
    omega
  have h3q_le_k : 3 * q ≤ k := by
    rw [ht, mul_comm q t]
    exact Nat.mul_le_mul_right q ht_ge3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc
    3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q_le_k)
    _ = P.p * P.m := by rw [hm_eq]

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem prime_dvd_finset_prod_rrt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem prime_sq_dvd_finset_prod_rrt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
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
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod_rrt s f hq hqs
        exact ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      rcases ih (hcop.dvd_of_dvd_mul_left hdvd) with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_rrt {r h A : ℕ} (hr : r.Prime)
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

private theorem exists_prime_dvd_sigma_of_dvd_index_rrt {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt P hα1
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
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_rrt _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hAB : B ≤ A * 225 ^ 4) (h : A * p ^ 4 < B * n) :
    (radical n) ^ 8 < n ^ 5 := by
  have h4 := Nat.pow_le_pow_left h225 4
  have hmul : (A * 225 ^ 4) * (radical n) ^ 8 < (A * 225 ^ 4) * n ^ 5 := by
    calc
      (A * 225 ^ 4) * (radical n) ^ 8 = A * (225 * (radical n) ^ 2) ^ 4 := by ring
      _ ≤ A * (p * n) ^ 4 := Nat.mul_le_mul_left A h4
      _ = (A * p ^ 4) * n ^ 4 := by ring
      _ < (B * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h (pow_pos hn 4)
      _ = B * n ^ 5 := by ring
      _ ≤ (A * 225 ^ 4) * n ^ 5 := Nat.mul_le_mul_right _ hAB
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hAB : B ≤ A * 225 ^ 8) (h : A * p ^ 8 < B * n ^ 2) :
    (radical n) ^ 8 < n ^ 5 := by
  have h8 := Nat.pow_le_pow_left h225 8
  have hmul : (A * 225 ^ 8) * ((radical n) ^ 8) ^ 2 < (A * 225 ^ 8) * (n ^ 5) ^ 2 := by
    calc
      (A * 225 ^ 8) * ((radical n) ^ 8) ^ 2 = A * (225 * (radical n) ^ 2) ^ 8 := by ring
      _ ≤ A * (p * n) ^ 8 := Nat.mul_le_mul_left A h8
      _ = (A * p ^ 8) * n ^ 8 := by ring
      _ < (B * n ^ 2) * n ^ 8 := Nat.mul_lt_mul_of_pos_right h (pow_pos hn 8)
      _ = B * (n ^ 5) ^ 2 := by ring
      _ ≤ (A * 225 ^ 8) * (n ^ 5) ^ 2 := Nat.mul_le_mul_right _ hAB
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

private theorem rad_pow30_and_62_of_rad8_rrt {n : ℕ} (hn1 : 1 < n)
    (h8 : (radical n) ^ 8 < n ^ 5) :
    (radical n) ^ 30 < n ^ 19 ∧ (radical n) ^ 62 < n ^ 39 := by
  constructor
  · have h15 := Nat.pow_lt_pow_left h8 (by decide : 15 ≠ 0)
    have hpow4 : ((radical n) ^ 30) ^ 4 < (n ^ 19) ^ 4 := by
      calc
        ((radical n) ^ 30) ^ 4 = ((radical n) ^ 8) ^ 15 := by ring
        _ < (n ^ 5) ^ 15 := h15
        _ = n ^ 75 := by ring
        _ ≤ n ^ 76 := Nat.pow_le_pow_right (by omega) (by decide)
        _ = (n ^ 19) ^ 4 := by ring
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow4
  · have h31 := Nat.pow_lt_pow_left h8 (by decide : 31 ≠ 0)
    have hpow4 : ((radical n) ^ 62) ^ 4 < (n ^ 39) ^ 4 := by
      calc
        ((radical n) ^ 62) ^ 4 = ((radical n) ^ 8) ^ 31 := by ring
        _ < (n ^ 5) ^ 31 := h31
        _ = n ^ 155 := by ring
        _ ≤ n ^ 156 := Nat.pow_le_pow_right (by omega) (by decide)
        _ = (n ^ 39) ^ 4 := by ring
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow4

private theorem rad_pow30_of_rad62_rrt {n : ℕ} (hn1 : 1 < n)
    (h62 : (radical n) ^ 62 < n ^ 39) : (radical n) ^ 30 < n ^ 19 := by
  have h15 := Nat.pow_lt_pow_left h62 (by decide : 15 ≠ 0)
  have h1_le_n4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  have hL : ((radical n) ^ 30) ^ 31 = ((radical n) ^ 62) ^ 15 := by
    have h30 : (radical n) ^ 30 = ((radical n) ^ 2) ^ 15 := by rw [← pow_mul]
    have h62' : (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
    rw [h30, h62', pow_right_comm]
  have hR : (n ^ 39) ^ 15 * n ^ 4 = (n ^ 19) ^ 31 := by
    have h39 : n ^ 39 = (n ^ 19) ^ 2 * n := by ring
    have h30 : ((n ^ 19) ^ 2) ^ 15 = (n ^ 19) ^ 30 := by rw [← pow_mul]
    have h19 : n ^ 15 * n ^ 4 = n ^ 19 := by ring
    calc
      (n ^ 39) ^ 15 * n ^ 4 = ((n ^ 19) ^ 2 * n) ^ 15 * n ^ 4 := by rw [h39]
      _ = ((n ^ 19) ^ 2) ^ 15 * (n ^ 15 * n ^ 4) := by rw [mul_pow, mul_assoc]
      _ = (n ^ 19) ^ 30 * n ^ 19 := by rw [h30, h19]
      _ = (n ^ 19) ^ 31 := (pow_succ (n ^ 19) 30).symm
  have hpow31 : ((radical n) ^ 30) ^ 31 < (n ^ 19) ^ 31 := by
    calc
      ((radical n) ^ 30) ^ 31 = ((radical n) ^ 62) ^ 15 := hL
      _ < (n ^ 39) ^ 15 := h15
      _ = (n ^ 39) ^ 15 * 1 := (mul_one _).symm
      _ ≤ (n ^ 39) ^ 15 * n ^ 4 := Nat.mul_le_mul_left _ h1_le_n4
      _ = (n ^ 19) ^ 31 := hR
  exact lt_of_pow_lt_pow_left₀ 31 (Nat.zero_le _) hpow31

/-! ### Bloc 1 — Constantes exactes `k = m / rad(m)`, régime `5 ≤ α`, Zelinsky `P_k(n)` et Branche (H) -/

/-- **[Bloc 1 — `T1` (100 % `ℕ`)]** Minima exacts de `k = P.m / rad(P.m)` (`15`, `21` si `5 ∤ m`,
`35` si `3 ∤ m`, `77` si `3 ∤ m ∧ 5 ∤ m`) et renforcement inconditionnel du régime `5 ≤ P.α` :
`968877 * (radical n) ^ 2 ≤ n` (tous `5 ≤ α`), `34453125 * (radical n) ^ 2 ≤ n` (`9 ≤ α`),
`¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n`, et `(radical n) ^ 8 < n ^ 5`. -/
theorem radical_m_quotient_and_alpha_ge_five_tight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (15 * radical P.m ≤ P.m) ∧
    (¬ (5 ∣ P.m) → 21 * radical P.m ≤ P.m) ∧
    (¬ (3 ∣ P.m) → 35 * radical P.m ≤ P.m) ∧
    (¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 * radical P.m ≤ P.m) ∧
    (5 ≤ P.α →
      968877 * (radical n) ^ 2 ≤ n ∧
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) ∧
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) ∧
      (radical n) ^ 8 < n ^ 5) := by
  have hprops := m_div_radical_properties_rrt hodd hperf P
  dsimp only at hprops
  rcases hprops with ⟨hk_pos, hk_odd, hm_eq, hk_ge15, _, hk_not_prime, hk_sq⟩
  set k := P.m / radical P.m
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_odd_m : k % 2 = 1 := Nat.odd_iff.mp hk_odd
  have hno5 : ¬ (5 ∣ P.m) → 21 ≤ k := by
    intro h5m
    by_contra hlt
    have hcases : k = 15 ∨ k = 17 ∨ k = 19 := by omega
    rcases hcases with h | h | h
    · exact h5m (dvd_trans (by decide : 5 ∣ 15) (h ▸ hk_dvd_m))
    · exact hk_not_prime 17 (by norm_num) h
    · exact hk_not_prime 19 (by norm_num) h
  have hno3 : ¬ (3 ∣ P.m) → 35 ≤ k := by
    intro h3m
    have h3nk : ¬ (3 ∣ k) := fun h ↦ h3m (dvd_trans h hk_dvd_m)
    have h3m' : k % 3 ≠ 0 := fun h ↦ h3nk (Nat.dvd_of_mod_eq_zero h)
    by_contra hlt
    have hcases : k = 17 ∨ k = 19 ∨ k = 23 ∨ k = 25 ∨ k = 29 ∨ k = 31 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact hk_not_prime 17 (by norm_num) h
    · exact hk_not_prime 19 (by norm_num) h
    · exact hk_not_prime 23 (by norm_num) h
    · have h5 := (hk_sq 5 (by norm_num) (by rw [h]; decide)).2.1
      omega
    · exact hk_not_prime 29 (by norm_num) h
    · exact hk_not_prime 31 (by norm_num) h
  have hno35 : ¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 ≤ k := by
    intro h3m h5m
    have h35 : 35 ≤ k := hno3 h3m
    have h3nk : ¬ (3 ∣ k) := fun h ↦ h3m (dvd_trans h hk_dvd_m)
    have h5nk : ¬ (5 ∣ k) := fun h ↦ h5m (dvd_trans h hk_dvd_m)
    have h3m' : k % 3 ≠ 0 := fun h ↦ h3nk (Nat.dvd_of_mod_eq_zero h)
    have h5m' : k % 5 ≠ 0 := fun h ↦ h5nk (Nat.dvd_of_mod_eq_zero h)
    by_contra hlt
    have hk_lt : k < 77 := by omega
    interval_cases k <;>
      first
      | omega
      | exact (hk_sq 7 (by norm_num) (by decide)).2.2.1 rfl
      | (refine hk_not_prime _ ?_ rfl; norm_num)
  refine ⟨(fifteen_mul_radical_m_le n hodd hperf P).1,
    fun h5 ↦ le_trans (Nat.mul_le_mul_right _ (hno5 h5)) hm_eq.le,
    fun h3 ↦ le_trans (Nat.mul_le_mul_right _ (hno3 h3)) hm_eq.le,
    fun h3 h5 ↦ le_trans (Nat.mul_le_mul_right _ (hno35 h3 h5)) hm_eq.le, ?_⟩
  intro hα5
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn_id : k ^ 2 * P.p ^ (P.α - 2) * (radical n) ^ 2 = n := by
    have hpow : P.p ^ (P.α - 2) * P.p ^ 2 = P.p ^ P.α := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ P.α)]
    calc
      k ^ 2 * P.p ^ (P.α - 2) * (radical n) ^ 2
        = (P.p ^ (P.α - 2) * P.p ^ 2) * (k * radical P.m) ^ 2 := by rw [hrad_eq]; ring
      _ = P.p ^ P.α * P.m ^ 2 := by rw [hpow, hm_eq]
      _ = n := P.hn_eq.symm
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h5_not_m_of_p5 : P.p = 5 → ¬ (5 ∣ P.m) := fun hp5eq h5m ↦ by
    have h5g : 5 ∣ Nat.gcd P.p P.m := Nat.dvd_gcd (by rw [hp5eq]) h5m
    rw [P.hcop.gcd_eq_one] at h5g
    exact absurd h5g (by decide)
  have hp13_of_ne5 : P.p ≠ 5 → 13 ≤ P.p := fun hne ↦ by
    have h4 := P.hp4
    by_contra hlt
    have h9 : P.p = 9 := by omega
    exact absurd (h9 ▸ P.hp_prime) (by norm_num)
  have hα9_bd : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := by
    intro hα9
    conv_rhs => rw [← hn_id]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hp5eq : P.p = 5
    · have hk21 : 21 ≤ k := hno5 (h5_not_m_of_p5 hp5eq)
      calc
        34453125 = 21 ^ 2 * 5 ^ 7 := by decide
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk21 2)
            (Nat.pow_le_pow_left hp5 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    · have hp13 : 13 ≤ P.p := hp13_of_ne5 hp5eq
      calc
        34453125 ≤ 15 ^ 2 * 13 ^ 7 := by norm_num
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk_ge15 2)
            (Nat.pow_le_pow_left hp13 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
  have h968877 : 968877 * (radical n) ^ 2 ≤ n := by
    by_cases hα9 : 9 ≤ P.α
    · exact le_trans (Nat.mul_le_mul_right _ (by decide : 968877 ≤ 34453125)) (hα9_bd hα9)
    · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
      have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hα_eq5]
      have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
      have hp13 : 13 ≤ P.p := hsr.2.2.2.2.1
      conv_rhs => rw [← hn_id, hα_eq5]
      refine Nat.mul_le_mul_right _ ?_
      by_cases h5n : 5 ∣ n
      · have hp7 : P.p % 7 = 1 := (hsr.2.2.2.2.2.2.1 h5n).1
        have hp29 : 29 ≤ P.p := by have := P.hp4; omega
        calc
          968877 ≤ 15 ^ 2 * 29 ^ 3 := by norm_num
          _ ≤ k ^ 2 * P.p ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hk_ge15 2)
              (Nat.pow_le_pow_left hp29 3)
      · have h5nm : ¬ (5 ∣ P.m) := fun h5m ↦ h5n (by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow h5m (by decide)) _)
        have hk21 : 21 ≤ k := hno5 h5nm
        calc
          968877 = 21 ^ 2 * 13 ^ 3 := by decide
          _ ≤ k ^ 2 * P.p ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hk21 2)
              (Nat.pow_le_pow_left hp13 3)
  have hno3_part : ¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n := by
    intro h3n
    have h3nm : ¬ (3 ∣ P.m) := fun h3m ↦ h3n (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
    have hα9 : 9 ≤ P.α := by
      by_contra hlt
      have hα_eq5 : P.α = 5 := by have := P.hα4; omega
      have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 (by rw [hα_eq5])
      exact h3n hsr.2.1
    refine ⟨hα9, ?_⟩
    conv_rhs => rw [← hn_id]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hp5eq : P.p = 5
    · have hk77 : 77 ≤ k := hno35 h3nm (h5_not_m_of_p5 hp5eq)
      calc
        463203125 = 77 ^ 2 * 5 ^ 7 := by decide
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk77 2)
            (Nat.pow_le_pow_left hp5 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    · have hp13 : 13 ≤ P.p := hp13_of_ne5 hp5eq
      have hk35 : 35 ≤ k := hno3 h3nm
      calc
        463203125 ≤ 35 ^ 2 * 13 ^ 7 := by norm_num
        _ ≤ k ^ 2 * P.p ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hk35 2)
            (Nat.pow_le_pow_left hp13 7)
        _ ≤ k ^ 2 * P.p ^ (P.α - 2) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
  have hrad8 : (radical n) ^ 8 < n ^ 5 := by
    have h1 : (radical n) ^ 2 < n := by
      have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
      have : 1 * (radical n) ^ 2 < 968877 * (radical n) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hrad_pos 2)
      omega
    have h4 : ((radical n) ^ 2) ^ 4 < n ^ 4 := Nat.pow_lt_pow_left h1 (by decide)
    have hn4_le : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hperf.2 (by decide)
    calc
      (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
      _ < n ^ 4 := h4
      _ ≤ n ^ 5 := hn4_le
  exact ⟨h968877, hα9_bd, hno3_part, hrad8⟩

/-- **[Bloc 1 — `T2` (100 % `ℕ`)]** Couplage entre `225 * rad(n) ^ 2 ≤ P.p * n` et la hiérarchie
de Zelinsky (`P₂(n)^5 < n`, `P₃(n)^6 < n`, `P_k(n)^(2k-1) < n`) :
- `P.p ≤ P₂(n) → 15 ^ 5 * (radical n) ^ 5 < n ^ 3` ;
- `P.p ≤ P₃(n) → 225 ^ 6 * (radical n) ^ 12 < n ^ 7` ;
- `∀ k ≥ 1, P.p ≤ P_k(n) → (15 * radical n) ^ (2 * k - 1) < n ^ k`. -/
theorem odd_perfect_radical_bounds_of_zelinsky_prime_hierarchy
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (P.p ≤ nthLargestPrimeFactor n 2 → 15 ^ 5 * (radical n) ^ 5 < n ^ 3) ∧
    (P.p ≤ nthLargestPrimeFactor n 3 → 225 ^ 6 * (radical n) ^ 12 < n ^ 7) ∧
    (∀ k : ℕ, 1 ≤ k → P.p ≤ nthLargestPrimeFactor n k →
      (15 * radical n) ^ (2 * k - 1) < n ^ k) := by
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
  have hgen : ∀ E : ℕ, 1 ≤ E → P.p ^ E < n →
      225 ^ E * (radical n) ^ (2 * E) < n ^ (E + 1) := by
    intro E hE hpE
    have hpow := Nat.pow_le_pow_left h225 E
    calc
      225 ^ E * (radical n) ^ (2 * E) = (225 * (radical n) ^ 2) ^ E := by
          rw [mul_pow, ← pow_mul, mul_comm 2 E]
      _ ≤ (P.p * n) ^ E := hpow
      _ = P.p ^ E * n ^ E := mul_pow P.p n E
      _ < n * n ^ E := Nat.mul_lt_mul_of_pos_right hpE (pow_pos hperf.2 E)
      _ = n ^ (E + 1) := (pow_succ' n E).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have hp5 : P.p ^ 5 < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hle 5) (zelinsky_second_prime_pow_five_lt n hodd hperf)
    have h10 := hgen 5 (by decide) hp5
    have hsq : (15 ^ 5 * (radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
      calc
        (15 ^ 5 * (radical n) ^ 5) ^ 2 = 225 ^ 5 * (radical n) ^ (2 * 5) := by ring
        _ < n ^ (5 + 1) := h10
        _ = (n ^ 3) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  · intro hle
    have hp6 : P.p ^ 6 < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hle 6) (zelinsky_third_prime_pow_six_lt n hodd hperf)
    exact hgen 6 (by decide) hp6
  · intro k hk hle
    have hpE : P.p ^ (2 * k - 1) < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hle (2 * k - 1))
        (zelinsky_kth_prime_pow_two_mul_sub_one_lt n hodd hperf k hk)
    have h2E := hgen (2 * k - 1) (by omega) hpE
    have hsq : ((15 * radical n) ^ (2 * k - 1)) ^ 2 < (n ^ k) ^ 2 := by
      have h225_eq : (15 ^ (2 * k - 1)) ^ 2 = 225 ^ (2 * k - 1) := by
        rw [← pow_mul, mul_comm (2 * k - 1) 2, pow_mul]
        norm_num
      have hpow_rad : ((radical n) ^ (2 * k - 1)) ^ 2 = (radical n) ^ (2 * (2 * k - 1)) := by
        rw [← pow_mul, mul_comm (2 * k - 1) 2]
      have hpow_n : (n ^ k) ^ 2 = n ^ (2 * k - 1 + 1) := by
        rw [← pow_mul]; congr 1; omega
      rw [mul_pow, mul_pow, h225_eq, hpow_rad, hpow_n]
      exact h2E
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-- **[Bloc 1 — `T3` (100 % `ℕ`)]** Effondrement complet de la Branche (H) de Klurman vers
`5 / 8` (`(radical n) ^ 8 < n ^ 5`) :
- `2 ≤ v_q(m)` (`v_q(m) = 2 → 52488 * rad(n)^12 < n^7` via Brauer ; `3 ≤ v_q(m) → 64 * rad(n)^18 < 2187 * n^10`) ;
- `v_q(m) = 1` et `∃ r ≠ q, 2 ≤ v_r(m) ∧ q ∣ σ 1 (r ^ (2 * v_r(m)))`
  (`v_r(m) = 2 → 648 * rad(n)^8 < n^5` sans `N_MIN` ; `3 ≤ v_r(m) → 512 * rad(n)^18 < 3^11 * n^11`,
  seuil `n₀ = 14 330 302 688 < 19 538 715 893 697`). -/
theorem odd_perfect_radical_five_eighths_of_branch_H
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hH : 2 ≤ P.m.factorization q ∨
      (P.m.factorization q = 1 ∧ ∃ r ∈ P.m.primeFactors, r ≠ q ∧ 2 ≤ P.m.factorization r ∧
        q ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_rrt P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_rrt hodd hperf P
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  rcases hH with he2 | ⟨he1, r, hr_mem, _, hf2, hq_dvd_r⟩
  · -- Subcase 2 ≤ v_q(m): 8 * rad(n)^12 < 81 * n^7 => rad(n)^8 < n^5 (for all n ≥ 103)
    set e : ℕ := P.m.factorization q
    have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_rrt hm_pos.ne' hq_mem
      calc
        q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have h2p_pow4 : 2 * P.p < 3 * (q ^ (e - 1)) ^ 4 := by
      have hle : q ^ (2 * e) ≤ q ^ (4 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      calc
        2 * P.p < 3 * q ^ (2 * e) := h2p_lt
        _ ≤ 3 * q ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (q ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
    have hrad4_lt : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
      have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
        calc
          P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
          _ < (3 * (q ^ (e - 1)) ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h2p_pow4 (pow_pos hrad_pos 4)
          _ = 3 * (q ^ (e - 1) * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq_rad 4)
          _ = P.p * (3 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (3 * P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h12 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left hrad4_lt (by decide : 3 ≠ 0)
      calc
        8 * (radical n) ^ 12 = (2 * (radical n) ^ 4) ^ 3 := by ring
        _ < (3 * P.p * n ^ 2) ^ 3 := hcube
        _ = 27 * P.p ^ 3 * n ^ 6 := by ring
        _ < 27 * (3 * n) * n ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide))
              (pow_pos hperf.2 6)
        _ = 81 * n ^ 7 := by ring
    have hsq := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
    have h6561 : 6561 ≤ 64 * n := by omega
    have hcube : 64 * ((radical n) ^ 8) ^ 3 < 64 * (n ^ 5) ^ 3 := by
      calc
        64 * ((radical n) ^ 8) ^ 3 = (8 * (radical n) ^ 12) ^ 2 := by ring
        _ < (81 * n ^ 7) ^ 2 := hsq
        _ = 6561 * n ^ 14 := by ring
        _ ≤ (64 * n) * n ^ 14 := Nat.mul_le_mul_right _ h6561
        _ = 64 * (n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hcube)
  · -- Subcase v_q(m) = 1 and 2 ≤ v_r(m)
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt hodd P hr_mem
    set f : ℕ := P.m.factorization r
    have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
    have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
      have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
        rw [sigma_one_prime_pow hr_prime]
        exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hq_le : q ≤ σ 1 (r ^ (2 * f)) := Nat.le_of_dvd hσ_pos hq_dvd_r
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le)
        (two_mul_sigma_prime_pow_lt_three_mul_rrt hr_prime hr_odd (2 * f))
    have h8p_lt : 8 * P.p < 27 * r ^ (4 * f) := by
      have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
      calc
        8 * P.p = 4 * (2 * P.p) := by ring
        _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (2 * q) ^ 2 := by ring
        _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
    by_cases hf_eq2 : f = 2
    · -- f = 2 + Brauer: 3 * r * rad(n) ≤ P.p * P.m => 648 * rad(n)^8 < n^5
      have h3r_rad : 3 * r * radical n ≤ P.p * P.m :=
        brauer_three_mul_q_mul_rad_le_rrt hodd hperf P hr_mem hf_eq2
      have h8p_r8 : 8 * P.p < 27 * r ^ 8 := by simpa only [hf_eq2] using h8p_lt
      have hmul : (81 * P.p) * (648 * (radical n) ^ 8) < (81 * P.p) * n ^ 5 := by
        calc
          (81 * P.p) * (648 * (radical n) ^ 8) = (8 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
          _ < (27 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
              Nat.mul_lt_mul_of_pos_right h8p_r8 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
          _ = 27 * (3 * r * radical n) ^ 8 := by ring
          _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r_rad 8)
          _ = 27 * P.p * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4 := by ring
          _ = 27 * P.p * P.p ^ 3 * n ^ 4 := by rw [← hn1]
          _ < 27 * P.p * (3 * n) * n ^ 4 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left hp3 (Nat.mul_pos (by decide) P.hp_prime.pos))
                (pow_pos hperf.2 4)
          _ = (81 * P.p) * n ^ 5 := by ring
      have h648 : 648 * (radical n) ^ 8 < n ^ 5 := Nat.lt_of_mul_lt_mul_left hmul
      have h1_lt : (radical n) ^ 8 ≤ 648 * (radical n) ^ 8 :=
        Nat.le_mul_of_pos_left _ (by decide)
      exact lt_of_le_of_lt h1_lt h648
    · -- 3 ≤ f: 4 * f ≤ 6 * (f - 1) => 512 * rad(n)^18 < 3^11 * n^11 => rad(n)^8 < n^5
      have hf3 : 3 ≤ f := by omega
      have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_rrt hm_pos.ne' hr_mem
        calc
          r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p_pow6 : 8 * P.p < 27 * (r ^ (f - 1)) ^ 6 := by
        have hle : r ^ (4 * f) ≤ r ^ (6 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
        calc
          8 * P.p < 27 * r ^ (4 * f) := h8p_lt
          _ ≤ 27 * r ^ (6 * (f - 1)) := Nat.mul_le_mul_left 27 hle
          _ = 27 * (r ^ (f - 1)) ^ 6 := by rw [mul_comm 6 (f - 1), pow_mul]
      have hrad6 : 8 * (radical n) ^ 6 < 27 * P.p ^ 2 * n ^ 3 := by
        have hmul : P.p * (8 * (radical n) ^ 6) < P.p * (27 * P.p ^ 2 * n ^ 3) := by
          calc
            P.p * (8 * (radical n) ^ 6) = (8 * P.p) * (radical n) ^ 6 := by ring
            _ < (27 * (r ^ (f - 1)) ^ 6) * (radical n) ^ 6 :=
                Nat.mul_lt_mul_of_pos_right h8p_pow6 (pow_pos hrad_pos 6)
            _ = 27 * (r ^ (f - 1) * radical n) ^ 6 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr_rad 6)
            _ = P.p * (27 * P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (27 * P.p ^ 2 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 512 * (radical n) ^ 18 < 3 ^ 11 * n ^ 11 := by
        have hcube := Nat.pow_lt_pow_left hrad6 (by decide : 3 ≠ 0)
        have hp6 : (P.p ^ 3) ^ 2 < (3 * n) ^ 2 := Nat.pow_lt_pow_left hp3 (by decide)
        calc
          512 * (radical n) ^ 18 = (8 * (radical n) ^ 6) ^ 3 := by ring
          _ < (27 * P.p ^ 2 * n ^ 3) ^ 3 := hcube
          _ = 27 ^ 3 * (P.p ^ 3) ^ 2 * n ^ 9 := by ring
          _ < 27 ^ 3 * (3 * n) ^ 2 * n ^ 9 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp6 (by decide))
                (pow_pos hperf.2 9)
          _ = 3 ^ 11 * n ^ 11 := by ring
      have h4 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
      have hconst : 3 ^ 44 ≤ 512 ^ 4 * n := by
        have h1 : 3 ^ 44 ≤ 512 ^ 4 * 19538715893697 := by norm_num
        exact le_trans h1 (Nat.mul_le_mul_left _ hn_ge)
      have hpow9 : 512 ^ 4 * ((radical n) ^ 8) ^ 9 < 512 ^ 4 * (n ^ 5) ^ 9 := by
        calc
          512 ^ 4 * ((radical n) ^ 8) ^ 9 = (512 * (radical n) ^ 18) ^ 4 := by ring
          _ < (3 ^ 11 * n ^ 11) ^ 4 := h4
          _ = 3 ^ 44 * n ^ 44 := by ring
          _ ≤ (512 ^ 4 * n) * n ^ 44 := Nat.mul_le_mul_right _ hconst
          _ = 512 ^ 4 * (n ^ 5) ^ 9 := by ring
      exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hpow9)

/-! ### Bloc 2 — Effondrement complet du Cas C2 de Klurman vers `5 / 8` (`T4`) -/

private theorem prime_dvd_quad_pair_bounds_rrt {q r₁ r₂ : ℕ} (hq : q.Prime)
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
    · have : q ≤ δ := Nat.le_of_dvd hδ_pos hqδ
      omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

private theorem c2_case_2d_fresh_t_rrt {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner₁ : t ≠ r₁) (ht_ner₂ : t ≠ r₂)
    (hq17 : 17 ≤ q) (h2p_q2 : 2 * P.p < 3 * q ^ 2) (hp_le_quad : P.p ≤ q ^ 2 + q + 1)
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_h : r₂ ∣ P.s * P.v ^ 2)
    (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hq_lt_2r₂ : q < 2 * r₂) (h2q_lt_3r1 : 2 * q < 3 * r₁ ^ 2)
    (hp7_lt : P.p ^ 7 < 54 * n ^ 2)
    (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt hodd P ht_mem
  have he_ge1 : 1 ≤ P.m.factorization t :=
    (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
  set e : ℕ := P.m.factorization t
  have h2r₂_lt : 2 * r₂ < 3 * t ^ (2 * e) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * e)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hr₂_dvd_σt))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt ht_prime ht_odd (2 * e))
  by_cases he2 : 2 ≤ e
  · -- e_t ≥ 2: 16 * rad(n)^56 < 3^30 * n^34 => rad(n)^8 < n^5
    have ht_rad : t ^ (e - 1) * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_rrt hm_pos.ne' ht_mem
      calc
        t ^ (e - 1) * radical n = P.p * (t ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have hq_lt_t4 : q < 3 * (t ^ (e - 1)) ^ 4 := by
      have hle : t ^ (2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
      calc
        q < 2 * r₂ := hq_lt_2r₂
        _ < 3 * t ^ (2 * e) := h2r₂_lt
        _ ≤ 3 * t ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
    have h2p_t8 : 2 * P.p < 27 * (t ^ (e - 1)) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hq_lt_t4 (by decide : 2 ≠ 0)
      calc
        2 * P.p < 3 * q ^ 2 := h2p_q2
        _ < 3 * (3 * (t ^ (e - 1)) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * (t ^ (e - 1)) ^ 8 := by ring
    have hrad8 : 2 * (radical n) ^ 8 < 27 * P.p ^ 3 * n ^ 4 := by
      have hmul : P.p * (2 * (radical n) ^ 8) < P.p * (27 * P.p ^ 3 * n ^ 4) := by
        calc
          P.p * (2 * (radical n) ^ 8) = (2 * P.p) * (radical n) ^ 8 := by ring
          _ < (27 * (t ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
              Nat.mul_lt_mul_of_pos_right h2p_t8 (pow_pos hrad_pos 8)
          _ = 27 * (t ^ (e - 1) * radical n) ^ 8 := by ring
          _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left ht_rad 8)
          _ = P.p * (27 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
          _ = P.p * (27 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hpow7 : (2 * (radical n) ^ 8) ^ 7 < (27 * P.p ^ 3 * n ^ 4) ^ 7 :=
      Nat.pow_lt_pow_left hrad8 (by decide)
    have hp21 : (P.p ^ 7) ^ 3 < (54 * n ^ 2) ^ 3 := Nat.pow_lt_pow_left hp7_lt (by decide)
    have h56 : 8 * (16 * ((radical n) ^ 8) ^ 7) < 8 * (3 ^ 30 * n ^ 34) := by
      calc
        8 * (16 * ((radical n) ^ 8) ^ 7) = (2 * (radical n) ^ 8) ^ 7 := by ring
        _ < (27 * P.p ^ 3 * n ^ 4) ^ 7 := hpow7
        _ = 27 ^ 7 * (P.p ^ 7) ^ 3 * n ^ 28 := by ring
        _ < 27 ^ 7 * (54 * n ^ 2) ^ 3 * n ^ 28 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp21 (by decide))
              (pow_pos hperf.2 28)
        _ = 8 * (3 ^ 30 * n ^ 34) := by ring
    have h16_56 : 16 * ((radical n) ^ 8) ^ 7 < 3 ^ 30 * n ^ 34 :=
      Nat.lt_of_mul_lt_mul_left h56
    have hconst : 3 ^ 30 ≤ 16 * n :=
      le_trans (by norm_num : 3 ^ 30 ≤ 16 * 19538715893697) (Nat.mul_le_mul_left 16 hn_ge)
    have h7 : 16 * ((radical n) ^ 8) ^ 7 < 16 * (n ^ 5) ^ 7 := by
      calc
        16 * ((radical n) ^ 8) ^ 7 < 3 ^ 30 * n ^ 34 := h16_56
        _ ≤ (16 * n) * n ^ 34 := Nat.mul_le_mul_right _ hconst
        _ = 16 * (n ^ 5) ^ 7 := by ring
    exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h7)
  · -- e_t = 1: 3x3 matrix on (r₁, t) mod h
    have he1 : e = 1 := by omega
    have h2r₂_t2 : 2 * r₂ < 3 * t ^ 2 := by simpa only [he1, mul_one] using h2r₂_lt
    have hq_3t2 : q < 3 * t ^ 2 := lt_trans hq_lt_2r₂ h2r₂_t2
    have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
      calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
        _ < (3 * q ^ 2) ^ 2 := hsq
        _ = 9 * q ^ 4 := by ring
    have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
    have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
    have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr ht_neq.symm
    have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
    have hcop_r₁t : Nat.Coprime r₁ t := (Nat.coprime_primes hr₁_prime ht_prime).mpr ht_ner₁.symm
    have hcop_r₂t : Nat.Coprime r₂ t := (Nat.coprime_primes hr₂_prime ht_prime).mpr ht_ner₂.symm
    have hqr12t_dvd : q * r₁ * r₂ * t ∣ P.m := by
      have h1 : q * r₁ ∣ P.m := hcop_qr₁.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem)
      have h2 : q * r₁ * r₂ ∣ P.m := (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd h1
        (Nat.dvd_of_mem_primeFactors hr₂_mem)
      exact ((hcop_qt.mul_left hcop_r₁t).mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd h2
        (Nat.dvd_of_mem_primeFactors ht_mem)
    set c₁ : ℕ := P.m / (q * r₁ * r₂ * t)
    have hm_fac : P.m = q * r₁ * r₂ * t * c₁ := (Nat.mul_div_cancel' hqr12t_dvd).symm
    have hc₁_pos : 0 < c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h0 | hp
      · rw [h0, mul_zero] at hm_fac; omega
      · exact hp
    have hh_dvd_base : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) := by
      have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have hh_noq : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) :=
        ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
      exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr₂_prime hh_noq hr₂_sq_nh
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · by_cases ht_h : t ∣ P.s * P.v ^ 2
      · by_cases ht2_h : t ^ 2 ∣ P.s * P.v ^ 2
        · -- Impossible: 2 * r₁ * r₂ * t^2 ≤ q^2 + q + 2 vs 2 * q^5 < 27 * (2 * r₁ * r₂ * t^2)^2
          exfalso
          have hdvd_prod : r₁ * r₂ * t ^ 2 ∣ P.s * P.v ^ 2 := by
            have h1 : r₁ * r₂ ∣ P.s * P.v ^ 2 := hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
            exact ((hcop_r₁t.pow_right 2).mul_left (hcop_r₂t.pow_right 2)).mul_dvd_of_dvd_of_dvd h1 ht2_h
          have hle : 2 * r₁ * r₂ * t ^ 2 ≤ q ^ 2 + q + 2 := by
            have := Nat.le_of_dvd hh_pos hdvd_prod; linarith
          have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
            have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
            calc q ^ 4 < (2 * r₂) ^ 4 := h
              _ = 16 * r₂ ^ 4 := by ring
          have h4r2sq : 4 * r₂ ^ 2 < 9 * t ^ 4 := by
            have h := Nat.pow_lt_pow_left h2r₂_t2 (by decide : 2 ≠ 0)
            calc 4 * r₂ ^ 2 = (2 * r₂) ^ 2 := by ring
              _ < (3 * t ^ 2) ^ 2 := h
              _ = 9 * t ^ 4 := by ring
          have hq5_lt : 2 * q ^ 5 < 27 * (q ^ 2 + q + 2) ^ 2 := by
            calc
              2 * q ^ 5 = (2 * q) * q ^ 4 := by ring
              _ < (3 * r₁ ^ 2) * (16 * r₂ ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq4
              _ = (12 * r₁ ^ 2 * r₂ ^ 2) * (4 * r₂ ^ 2) := by ring
              _ < (12 * r₁ ^ 2 * r₂ ^ 2) * (9 * t ^ 4) :=
                  Nat.mul_lt_mul_of_pos_left h4r2sq
                    (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr₁_prime.pos 2)) (pow_pos hr₂_prime.pos 2))
              _ = 27 * (2 * r₁ * r₂ * t ^ 2) ^ 2 := by ring
              _ ≤ 27 * (q ^ 2 + q + 2) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hle 2)
          have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
          have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
            calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 3 := by ring
          have hq4_ge : 17 * q ^ 3 ≤ q ^ 4 := by
            calc 17 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 4 := by ring
          have hq5_ge : 17 * q ^ 4 ≤ q ^ 5 := by
            calc 17 * q ^ 4 ≤ q * q ^ 4 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 5 := by ring
          have hexp : (q ^ 2 + q + 2) ^ 2 = q ^ 4 + 2 * q ^ 3 + 5 * q ^ 2 + 4 * q + 4 := by ring
          omega
        · by_cases hr₁2_h : r₁ ^ 2 ∣ P.s * P.v ^ 2
          · -- Impossible: 2 * r₁^2 * r₂ * t ≤ q^2 + q + 2 vs 4 * q^5 < 27 * (2 * r₁^2 * r₂ * t)^2
            exfalso
            have hdvd_prod : r₁ ^ 2 * r₂ * t ∣ P.s * P.v ^ 2 := by
              have h1 : r₁ ^ 2 * r₂ ∣ P.s * P.v ^ 2 :=
                (hcop_r₁r₂.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁2_h hr₂_h
              exact ((hcop_r₁t.pow_left 2).mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd h1 ht_h
            have hle : 2 * r₁ ^ 2 * r₂ * t ≤ q ^ 2 + q + 2 := by
              have := Nat.le_of_dvd hh_pos hdvd_prod; linarith
            have h4q2 : 4 * q ^ 2 < 9 * r₁ ^ 4 := by
              have h := Nat.pow_lt_pow_left h2q_lt_3r1 (by decide : 2 ≠ 0)
              calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                _ < (3 * r₁ ^ 2) ^ 2 := h
                _ = 9 * r₁ ^ 4 := by ring
            have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
              have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
              calc q ^ 3 < (2 * r₂) ^ 3 := h
                _ = 8 * r₂ ^ 3 := by ring
            have hq5_lt : 4 * q ^ 5 < 27 * (q ^ 2 + q + 2) ^ 2 := by
              calc
                4 * q ^ 5 = (4 * q ^ 2) * q ^ 3 := by ring
                _ < (9 * r₁ ^ 4) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_lt_of_lt h4q2 hq3
                _ = (36 * r₁ ^ 4 * r₂ ^ 2) * (2 * r₂) := by ring
                _ < (36 * r₁ ^ 4 * r₂ ^ 2) * (3 * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left h2r₂_t2
                      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr₁_prime.pos 4)) (pow_pos hr₂_prime.pos 2))
                _ = 27 * (2 * r₁ ^ 2 * r₂ * t) ^ 2 := by ring
                _ ≤ 27 * (q ^ 2 + q + 2) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hle 2)
            have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
            have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
              calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 3 := by ring
            have hq4_ge : 17 * q ^ 3 ≤ q ^ 4 := by
              calc 17 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 4 := by ring
            have hq5_ge : 17 * q ^ 4 ≤ q ^ 5 := by
              calc 17 * q ^ 4 ≤ q * q ^ 4 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 5 := by ring
            have hexp : (q ^ 2 + q + 2) ^ 2 = q ^ 4 + 2 * q ^ 3 + 5 * q ^ 2 + 4 * q + 4 := by ring
            omega
          · -- Cell (R1, T1): ¬(r₁^2 ∣ h) ∧ ¬(t^2 ∣ h) => 2 * P.p^8 < 729 * n^2
            have hh_r1 : P.s * P.v ^ 2 ∣ r₁ * (r₂ * t ^ 2 * c₁ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) := by
                rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) by ring]
                  at hh_dvd_base
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr₁_prime h1 hr₁2_h
            have hh_t : P.s * P.v ^ 2 ∣ t * (r₁ * r₂ * c₁ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r₁ * r₂ * c₁ ^ 2) := by
                rwa [show r₁ * (r₂ * t ^ 2 * c₁ ^ 2) = t ^ 2 * (r₁ * r₂ * c₁ ^ 2) by ring] at hh_r1
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt ht_prime h1 ht2_h
            have hh_le : P.s * P.v ^ 2 ≤ t * (r₁ * r₂ * c₁ ^ 2) := Nat.le_of_dvd
              (Nat.mul_pos ht_prime.pos (Nat.mul_pos (Nat.mul_pos hr₁_prime.pos hr₂_prime.pos)
                (pow_pos hc₁_pos 2))) hh_t
            have hlin : q ^ 2 * r₁ * r₂ * t * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * r₁ * r₂ * t :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₁_prime.pos)
                  hr₂_prime.pos) ht_prime.pos
              calc
                q ^ 2 * r₁ * r₂ * t * P.p < q ^ 2 * r₁ * r₂ * t * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * r₁ * r₂ * t * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * r₁ * r₂ * t * (t * (r₁ * r₂ * c₁ ^ 2)) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac]
            have hq4_lt : q ^ 4 < 18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2 := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              have hmul : 2 * q ^ 4 < 2 * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) := by
                calc
                  2 * q ^ 4 = ((2 * q) * q ^ 2) * q := by ring
                  _ < ((3 * r₁ ^ 2) * (4 * r₂ ^ 2)) * (3 * t ^ 2) :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq2_4r2) hq_3t2
                  _ = 2 * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hq8p2 : q ^ 8 * P.p ^ 2 < 72 * P.m ^ 4 := by
              have hsq := Nat.pow_lt_pow_left hlin (by decide : 2 ≠ 0)
              calc
                q ^ 8 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * q ^ 4 := by ring
                _ < (q ^ 4 * P.p ^ 2) * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq4_lt
                      (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2))
                _ = 18 * (q ^ 2 * r₁ * r₂ * t * P.p) ^ 2 := by ring
                _ < 18 * (2 * P.m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 72 * P.m ^ 4 := by ring
            have h16p4 : 16 * P.p ^ 4 < 81 * q ^ 8 := by
              have hsq := Nat.pow_lt_pow_left h4p2 (by decide : 2 ≠ 0)
              calc 16 * P.p ^ 4 = (4 * P.p ^ 2) ^ 2 := by ring
                _ < (9 * q ^ 4) ^ 2 := hsq
                _ = 81 * q ^ 8 := by ring
            have h2p6 : 2 * P.p ^ 6 < 729 * P.m ^ 4 := by
              have hmul : 8 * (2 * P.p ^ 6) < 8 * (729 * P.m ^ 4) := by
                calc
                  8 * (2 * P.p ^ 6) = (16 * P.p ^ 4) * P.p ^ 2 := by ring
                  _ < (81 * q ^ 8) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h16p4 (pow_pos P.hp_prime.pos 2)
                  _ = 81 * (q ^ 8 * P.p ^ 2) := by ring
                  _ < 81 * (72 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq8p2 (by decide)
                  _ = 8 * (729 * P.m ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have h2p8 : 2 * P.p ^ 8 < 729 * n ^ 2 := by
              calc
                2 * P.p ^ 8 = (2 * P.p ^ 6) * P.p ^ 2 := by ring
                _ < (729 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h2p6 (pow_pos P.hp_prime.pos 2)
                _ = 729 * (P.p * P.m ^ 2) ^ 2 := by ring
                _ = 729 * n ^ 2 := by rw [← hn1]
            exact rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt hperf.2 h225 (by norm_num) h2p8
      · -- Cell (*, T0): ¬(t ∣ h) => P.p^4 < 27 * n
        have hh_not : P.s * P.v ^ 2 ∣ r₂ * r₁ ^ 2 * c₁ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) := by
            rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) by ring]
              at hh_dvd_base
          exact ((ht_prime.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
        have hh_le : P.s * P.v ^ 2 ≤ r₂ * r₁ ^ 2 * c₁ ^ 2 := Nat.le_of_dvd
          (Nat.mul_pos (Nat.mul_pos hr₂_prime.pos (pow_pos hr₁_prime.pos 2)) (pow_pos hc₁_pos 2)) hh_not
        have hlin : q ^ 2 * r₂ * t ^ 2 * P.p < 2 * P.m ^ 2 := by
          have hpos : 0 < q ^ 2 * r₂ * t ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos) (pow_pos ht_prime.pos 2)
          calc
            q ^ 2 * r₂ * t ^ 2 * P.p < q ^ 2 * r₂ * t ^ 2 * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
            _ = 2 * q ^ 2 * r₂ * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * q ^ 2 * r₂ * t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
            _ = 2 * P.m ^ 2 := by rw [← hm_fac]
        have hq2_6 : q ^ 2 < 6 * r₂ * t ^ 2 := by
          have hsq := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
          calc
            q ^ 2 < (2 * r₂) ^ 2 := hsq
            _ = (2 * r₂) * (2 * r₂) := by ring
            _ < (2 * r₂) * (3 * t ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2r₂_t2 (Nat.mul_pos (by decide) hr₂_prime.pos)
            _ = 6 * r₂ * t ^ 2 := by ring
        have hq4p : q ^ 4 * P.p < 12 * P.m ^ 2 := by
          calc
            q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
            _ < (q ^ 2 * P.p) * (6 * r₂ * t ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hq2_6 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
            _ = 6 * (q ^ 2 * r₂ * t ^ 2 * P.p) := by ring
            _ < 6 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
            _ = 12 * P.m ^ 2 := by ring
        have hp3 : P.p ^ 3 < 27 * P.m ^ 2 := by
          have hmul : 4 * P.p ^ 3 < 4 * (27 * P.m ^ 2) := by
            calc
              4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 9 * (q ^ 4 * P.p) := by ring
              _ < 9 * (12 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
              _ = 4 * (27 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp4 : 1 * P.p ^ 4 < 27 * n := by
          calc
            1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
            _ < (27 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
            _ = 27 * (P.p * P.m ^ 2) := by ring
            _ = 27 * n := by rw [← hn1]
        exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4
    · -- Cell (R0, *): ¬(r₁ ∣ h) => 2 * P.p^4 < 27 * n
      have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ * t ^ 2 * c₁ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) := by
          rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) by ring]
            at hh_dvd_base
        exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₂ * t ^ 2 * c₁ ^ 2 := Nat.le_of_dvd
        (Nat.mul_pos (Nat.mul_pos hr₂_prime.pos (pow_pos ht_prime.pos 2)) (pow_pos hc₁_pos 2)) hh_nor1
      have hlin : q ^ 2 * r₁ ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₁ ^ 2 * r₂ :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₁_prime.pos 2)) hr₂_prime.pos
        calc
          q ^ 2 * r₁ ^ 2 * r₂ * P.p < q ^ 2 * r₁ ^ 2 * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₁ ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * r₂ * (r₂ * t ^ 2 * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_3 : q ^ 2 < 3 * r₁ ^ 2 * r₂ := by
        have hmul : 2 * q ^ 2 < 2 * (3 * r₁ ^ 2 * r₂) := by
          calc
            2 * q ^ 2 = (2 * q) * q := by ring
            _ < (3 * r₁ ^ 2) * (2 * r₂) := Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq_lt_2r₂
            _ = 2 * (3 * r₁ ^ 2 * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hq4p : q ^ 4 * P.p < 6 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (3 * r₁ ^ 2 * r₂) :=
              Nat.mul_lt_mul_of_pos_left hq2_3 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 3 * (q ^ 2 * r₁ ^ 2 * r₂ * P.p) := by ring
          _ < 3 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 6 * P.m ^ 2 := by ring
      have h2p3 : 2 * P.p ^ 3 < 27 * P.m ^ 2 := by
        have hmul : 2 * (2 * P.p ^ 3) < 2 * (27 * P.m ^ 2) := by
          calc
            2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (6 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 2 * (27 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h2p4 : 2 * P.p ^ 4 < 27 * n := by
        calc
          2 * P.p ^ 4 = (2 * P.p ^ 3) * P.p := by ring
          _ < (27 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p3 P.hp_prime.pos
          _ = 27 * (P.p * P.m ^ 2) := by ring
          _ = 27 * n := by rw [← hn1]
      exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) h2p4

/-- **[Bloc 2 — `T4` (100 % `ℕ`)]** Effondrement complet du Cas C2 de Klurman (`v_q(m) = 1`,
`q ∤ s * v^2`, deux facteurs distincts `r₁ < r₂` d'exposant `1` avec `q ∣ r₁²+r₁+1` et
`q ∣ r₂²+r₂+1`) vers l'exposant `5 / 8` : `(radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_five_eighths_of_case_C2
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r₁ r₂ : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_rrt hodd P hr₁_mem
  have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁_prime.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_rrt hodd P hr₂_mem
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  -- Small q < 17: q ∈ {3, 5, 7, 11, 13}
  by_cases hq17 : q < 17
  · have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
      by_contra hnot
      have h915 : q = 9 ∨ q = 15 := by omega
      rcases h915 with rfl | rfl <;> exact absurd hq_prime (by norm_num)
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have hp4 : 1 * P.p ^ 4 < 1 * n := by rw [hp13]; omega
      exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4
    · have hp31 : P.p = 31 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] using hp_dvd_quad) with h3 | h19
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] using hp_dvd_quad) with h7 | h19
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hp_dvd_quad) with h3 | h61
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
      · have hp61 : P.p = 61 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61
        have hp4 : 1 * P.p ^ 4 < 1 * n := by rw [hp61]; omega
        exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4
  -- General case: 17 ≤ q
  have hq_ge17 : 17 ≤ q := by omega
  obtain ⟨hq_le_sum, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds_rrt hq_prime hr₁_odd hr₂_odd hlt hd1 hd2
  have h2q_lt_3r1 : 2 * q < 3 * r₁ ^ 2 := by
    have h1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_rrt hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt hr₁_prime hr₁_odd 2)
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := hsq
      _ = 9 * q ^ 4 := by ring
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr₁r₂_dvd : q * r₁ * r₂ ∣ P.m := by
    have h1 : q * r₁ ∣ P.m := hcop_qr₁.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem)
    exact (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr₁r₂_dvd).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_r12c : P.s * P.v ^ 2 ∣ r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
  by_cases hr₂_sq_h : r₂ ^ 2 ∣ P.s * P.v ^ 2
  · -- Branch (2a) & (2b): r₂^2 ∣ h
    have hr₂_le_h : r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr₂_sq_h
    have h4r₂_lt : 4 * r₂ < 3 * q := by
      have h16 : (4 * r₂) ^ 2 < (3 * q) ^ 2 := by
        have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
        have h2r2 : 2 * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by omega
        calc
          (4 * r₂) ^ 2 = 8 * (2 * r₂ ^ 2) := by ring
          _ ≤ 8 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 8 h2r2
          _ < 9 * q ^ 2 := by omega
          _ = (3 * q) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h16
    have hq_lt_6r₁ : q < 6 * r₁ := by omega
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · -- Subcase (2a): r₁ ∣ h ∧ r₂^2 ∣ h => impossible for 17 ≤ q
      exfalso
      have hr1r2_h : r₁ * r₂ ^ 2 ∣ P.s * P.v ^ 2 :=
        (hcop_r₁r₂.pow_right 2).mul_dvd_of_dvd_of_dvd hr₁_h hr₂_sq_h
      have hle : 2 * r₁ * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by
        have := Nat.le_of_dvd hh_pos hr1r2_h; linarith
      have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq3_lt : q ^ 3 < 12 * (q ^ 2 + q + 2) := by
        calc
          q ^ 3 = q * q ^ 2 := by ring
          _ < (6 * r₁) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq_lt_6r₁ hq2_4r2
          _ = 12 * (2 * r₁ * r₂ ^ 2) := by ring
          _ ≤ 12 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 12 hle
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
      have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
        calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq_ge17
          _ = q ^ 3 := by ring
      omega
    · -- Subcase (2b): r₂^2 ∣ h ∧ ¬(r₁ ∣ h) => P.p^4 < 162 * n
      have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := by
          simpa only [mul_assoc] using hh_dvd_r12c
        exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₂ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₂_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor1
      have hlin : q ^ 2 * r₁ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₁ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₁_prime.pos 2)
        calc
          q ^ 2 * r₁ ^ 2 * P.p < q ^ 2 * r₁ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₁ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_36 : q ^ 2 < 36 * r₁ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide : 2 ≠ 0)
        calc q ^ 2 < (6 * r₁) ^ 2 := h
          _ = 36 * r₁ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 72 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (36 * r₁ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_36 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 36 * (q ^ 2 * r₁ ^ 2 * P.p) := by ring
          _ < 36 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 72 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 162 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (162 * P.m ^ 2) := by
          calc
            4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (72 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (162 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 162 * n := by
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (162 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 162 * (P.p * P.m ^ 2) := by ring
          _ = 162 * n := by rw [← hn1]
      exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4
  · -- ¬(r₂^2 ∣ h)
    by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
    · -- Subcase (2d): r₂ ∣ h ∧ ¬(r₂^2 ∣ h)
      have hh_dvd_r2 : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * c₀ ^ 2) := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr₂_prime h1 hr₂_sq_h
      have hh_le_r2 : P.s * P.v ^ 2 ≤ r₂ * (r₁ ^ 2 * c₀ ^ 2) :=
        Nat.le_of_dvd (Nat.mul_pos hr₂_prime.pos (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2))) hh_dvd_r2
      have hlin_r2 : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ := Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos
        calc
          q ^ 2 * r₂ * P.p < q ^ 2 * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ * (r₂ * (r₁ ^ 2 * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le_r2
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
        calc
          q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
          _ < (q ^ 2 * P.p) * (2 * r₂) :=
              Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin_r2 (by decide)
          _ = 4 * P.m ^ 2 := by ring
      have hp7_lt : P.p ^ 7 < 54 * n ^ 2 := by
        have h8p3 : 8 * P.p ^ 3 < 27 * q ^ 6 := by
          have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 3 ≠ 0)
          calc 8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
            _ < (3 * q ^ 2) ^ 3 := h
            _ = 27 * q ^ 6 := by ring
        have hq6p2 : q ^ 6 * P.p ^ 2 < 16 * P.m ^ 4 := by
          have h := Nat.pow_lt_pow_left hq3p (by decide : 2 ≠ 0)
          calc q ^ 6 * P.p ^ 2 = (q ^ 3 * P.p) ^ 2 := by ring
            _ < (4 * P.m ^ 2) ^ 2 := h
            _ = 16 * P.m ^ 4 := by ring
        have hp5 : P.p ^ 5 < 54 * P.m ^ 4 := by
          have hmul : 8 * P.p ^ 5 < 8 * (54 * P.m ^ 4) := by
            calc
              8 * P.p ^ 5 = (8 * P.p ^ 3) * P.p ^ 2 := by ring
              _ < (27 * q ^ 6) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos P.hp_prime.pos 2)
              _ = 27 * (q ^ 6 * P.p ^ 2) := by ring
              _ < 27 * (16 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq6p2 (by decide)
              _ = 8 * (54 * P.m ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        calc
          P.p ^ 7 = P.p ^ 5 * P.p ^ 2 := by ring
          _ < (54 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos P.hp_prime.pos 2)
          _ = 54 * (P.p * P.m ^ 2) ^ 2 := by ring
          _ = 54 * n ^ 2 := by rw [← hn1]
      obtain ⟨t, ht_mem, ht_ner₂, hr₂_dvd_σt⟩ :=
        exists_prime_dvd_sigma_of_dvd_index_rrt P hα1 hr₂_mem hr₂_h hr₂_sq_h
      by_cases ht_eq_q : t = q
      · -- (2d-i) t = q => 2 * P.p < 5 * q => 10 * P.p^4 < 125 * n
        rw [ht_eq_q] at hr₂_dvd_σt
        have hr₂_dvd_quad : r₂ ∣ q ^ 2 + q + 1 := by
          rwa [he1, mul_one, sigma_one_prime_sq_rrt hq_prime] at hr₂_dvd_σt
        have hr₂_nep : r₂ ≠ P.p := fun h ↦
          (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr₂_mem)
        have hpr₂_dvd : P.p * r₂ ∣ q ^ 2 + q + 1 :=
          ((Nat.coprime_primes P.hp_prime hr₂_prime).mpr hr₂_nep.symm).mul_dvd_of_dvd_of_dvd
            hp_dvd_quad hr₂_dvd_quad
        have hpr₂_le : P.p * r₂ ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hpr₂_dvd
        have h2p_5q : 2 * P.p < 5 * q := by
          have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
          have hmul : q * (2 * P.p) < q * (5 * q) := by
            calc
              q * (2 * P.p) = (2 * P.p) * q := by ring
              _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (by decide) P.hp_prime.pos)
              _ = 4 * (P.p * r₂) := by ring
              _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr₂_le
              _ < 5 * q ^ 2 := by omega
              _ = q * (5 * q) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h2p4 : 2 * P.p ^ 4 < 125 * P.m ^ 2 := by
          have hcube := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
          have hmul : 4 * (2 * P.p ^ 4) < 4 * (125 * P.m ^ 2) := by
            calc
              4 * (2 * P.p ^ 4) = (2 * P.p) ^ 3 * P.p := by ring
              _ < (5 * q) ^ 3 * P.p := Nat.mul_lt_mul_of_pos_right hcube P.hp_prime.pos
              _ = 125 * (q ^ 3 * P.p) := by ring
              _ < 125 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq3p (by decide)
              _ = 4 * (125 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
        have h10p4 : 10 * P.p ^ 4 < 125 * n := by
          calc
            10 * P.p ^ 4 = (2 * P.p ^ 4) * 5 := by ring
            _ ≤ (2 * P.p ^ 4) * P.p := Nat.mul_le_mul_left _ hp5
            _ < (125 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p4 P.hp_prime.pos
            _ = 125 * (P.p * P.m ^ 2) := by ring
            _ = 125 * n := by rw [← hn1]
        exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) h10p4
      · by_cases ht_eq_r₁ : t = r₁
        · -- (2d-ii) t = r₁ => q * r₂ ∣ r₁^2 + r₁ + 1 => q^2 < 3 * r₁^2
          rw [ht_eq_r₁] at hr₂_dvd_σt
          have hr₂_dvd_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1 := by
            rwa [hf₁1, mul_one, sigma_one_prime_sq_rrt hr₁_prime] at hr₂_dvd_σt
          have hqr₂_dvd : q * r₂ ∣ r₁ ^ 2 + r₁ + 1 :=
            hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_dvd_r1
          have h2qr₂_lt : 2 * q * r₂ < 3 * r₁ ^ 2 := by
            have h1 : q * r₂ ≤ σ 1 (r₁ ^ 2) := by
              rw [sigma_one_prime_sq_rrt hr₁_prime]; exact Nat.le_of_dvd (by omega) hqr₂_dvd
            have h2 := two_mul_sigma_prime_pow_lt_three_mul_rrt hr₁_prime hr₁_odd 2
            calc 2 * q * r₂ = 2 * (q * r₂) := by ring
              _ ≤ 2 * σ 1 (r₁ ^ 2) := Nat.mul_le_mul_left 2 h1
              _ < 3 * r₁ ^ 2 := h2
          have hq2_3r1 : q ^ 2 < 3 * r₁ ^ 2 := by
            calc
              q ^ 2 = q * q := sq q
              _ < q * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ hq_prime.pos
              _ = 2 * q * r₂ := by ring
              _ < 3 * r₁ ^ 2 := h2qr₂_lt
          by_cases hr₁2_h : r₁ ^ 2 ∣ P.s * P.v ^ 2
          · exfalso
            have hr12r2 : r₁ ^ 2 * r₂ ∣ P.s * P.v ^ 2 :=
              (hcop_r₁r₂.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁2_h hr₂_h
            have hle : 2 * r₁ ^ 2 * r₂ ≤ q ^ 2 + q + 2 := by
              have := Nat.le_of_dvd hh_pos hr12r2; linarith
            have hq3_lt : q ^ 3 < 3 * (q ^ 2 + q + 2) := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              calc
                q ^ 3 = q * q ^ 2 := by ring
                _ < q * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4r2 hq_prime.pos
                _ = (2 * q * r₂) * (2 * r₂) := by ring
                _ < (3 * r₁ ^ 2) * (2 * r₂) := Nat.mul_lt_mul_of_pos_right h2qr₂_lt (Nat.mul_pos (by decide) hr₂_prime.pos)
                _ = 3 * (2 * r₁ ^ 2 * r₂) := by ring
                _ ≤ 3 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 3 hle
            have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
            have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
              calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq_ge17
                _ = q ^ 3 := by ring
            omega
          · -- ¬(r₁^2 ∣ h) => P.p^8 < 243 * n^2
            have hh_r1r2 : P.s * P.v ^ 2 ∣ r₁ * (r₂ * c₀ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * c₀ ^ 2) := by
                rwa [show r₂ * (r₁ ^ 2 * c₀ ^ 2) = r₁ ^ 2 * (r₂ * c₀ ^ 2) by ring] at hh_dvd_r2
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr₁_prime h1 hr₁2_h
            have hh_le : P.s * P.v ^ 2 ≤ r₁ * (r₂ * c₀ ^ 2) := Nat.le_of_dvd
              (Nat.mul_pos hr₁_prime.pos (Nat.mul_pos hr₂_prime.pos (pow_pos hc₀_pos 2))) hh_r1r2
            have hlin : q ^ 2 * r₁ * r₂ * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * r₁ * r₂ :=
                Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₁_prime.pos) hr₂_prime.pos
              calc
                q ^ 2 * r₁ * r₂ * P.p < q ^ 2 * r₁ * r₂ * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * r₁ * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * r₁ * r₂ * (r₁ * (r₂ * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac]
            have hq4_12 : q ^ 4 < 12 * r₁ ^ 2 * r₂ ^ 2 := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              calc
                q ^ 4 = q ^ 2 * q ^ 2 := by ring
                _ < (3 * r₁ ^ 2) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq2_3r1 hq2_4r2
                _ = 12 * r₁ ^ 2 * r₂ ^ 2 := by ring
            have hq8p2 : q ^ 8 * P.p ^ 2 < 48 * P.m ^ 4 := by
              have hsq := Nat.pow_lt_pow_left hlin (by decide : 2 ≠ 0)
              calc
                q ^ 8 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * q ^ 4 := by ring
                _ < (q ^ 4 * P.p ^ 2) * (12 * r₁ ^ 2 * r₂ ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq4_12
                      (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2))
                _ = 12 * (q ^ 2 * r₁ * r₂ * P.p) ^ 2 := by ring
                _ < 12 * (2 * P.m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 48 * P.m ^ 4 := by ring
            have h16p4 : 16 * P.p ^ 4 < 81 * q ^ 8 := by
              have hsq := Nat.pow_lt_pow_left h4p2 (by decide : 2 ≠ 0)
              calc 16 * P.p ^ 4 = (4 * P.p ^ 2) ^ 2 := by ring
                _ < (9 * q ^ 4) ^ 2 := hsq
                _ = 81 * q ^ 8 := by ring
            have hp6 : P.p ^ 6 < 243 * P.m ^ 4 := by
              have hmul : 16 * P.p ^ 6 < 16 * (243 * P.m ^ 4) := by
                calc
                  16 * P.p ^ 6 = (16 * P.p ^ 4) * P.p ^ 2 := by ring
                  _ < (81 * q ^ 8) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h16p4 (pow_pos P.hp_prime.pos 2)
                  _ = 81 * (q ^ 8 * P.p ^ 2) := by ring
                  _ < 81 * (48 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq8p2 (by decide)
                  _ = 16 * (243 * P.m ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hp8 : 1 * P.p ^ 8 < 243 * n ^ 2 := by
              calc
                1 * P.p ^ 8 = P.p ^ 6 * P.p ^ 2 := by ring
                _ < (243 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos P.hp_prime.pos 2)
                _ = 243 * (P.p * P.m ^ 2) ^ 2 := by ring
                _ = 243 * n ^ 2 := by rw [← hn1]
            exact rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt hperf.2 h225 (by norm_num) hp8
        · -- (2d-iii) t ∉ {q, r₁, r₂}
          exact c2_case_2d_fresh_t_rrt hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem ht_mem
            hr₁_neq hr₂_neq hlt ht_eq_q ht_eq_r₁ ht_ner₂ hq_ge17 h2p_q2 hp_le_quad
            hq_ndvd_h hr₂_h hr₂_sq_h hq_lt_2r₂ h2q_lt_3r1 hp7_lt hr₂_dvd_σt
    · -- Subcase (2c): ¬(r₂ ∣ h) => P.p^4 < 18 * n
      have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₂_prime.pos 2)
        calc
          q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_4 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
          _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 8 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 18 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (18 * P.m ^ 2) := by
          calc
            4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (8 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (18 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 18 * n := by
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (18 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 18 * (P.p * P.m ^ 2) := by ring
          _ = 18 * n := by rw [← hn1]
      exact rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4

/-! ### Bloc 3 — Descente C1 (`19 / 30` & `39 / 62`), théorèmes globaux & filtre anti-*spoof* (`T5–T9`) -/

private theorem three_mul_sq_le_quad_of_sq_dvd_rrt {r q : ℕ} (hodd : Odd r) (hr3 : 3 ≤ r)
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

private theorem not_nine_dvd_quad_rrt (r : ℕ) : ¬ (9 ∣ r ^ 2 + r + 1) := by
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

private theorem c1_depth2_fresh_w_rrt {n q r t w : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr_mem : r ∈ P.m.primeFactors)
    (ht_mem : t ∈ P.m.primeFactors) (hw_mem : w ∈ P.m.primeFactors)
    (hr_neq : r ≠ q) (ht_neq : t ≠ q) (ht_ner : t ≠ r)
    (hw_neq : w ≠ q) (hw_ner : w ≠ r) (hw_net : w ≠ t)
    (hq5 : 5 ≤ q) (h2p_q2 : 2 * P.p < 3 * q ^ 2) (hp_le_quad : P.p ≤ q ^ 2 + q + 1)
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hr_h : r ∣ P.s * P.v ^ 2)
    (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) (ht_h : t ∣ P.s * P.v ^ 2)
    (ht2_nh : ¬ (t ^ 2 ∣ P.s * P.v ^ 2))
    (h3q2_lt : 3 * q ^ 2 < 2 * r ^ 2) (h2r_lt : 2 * r < 3 * t ^ 2)
    (hp15_lt : 4 * P.p ^ 15 < 729 * n ^ 4)
    (ht_dvd_σw : t ∣ σ 1 (w ^ (2 * P.m.factorization w))) :
    (radical n) ^ 62 < n ^ 39 := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hn1_gt : 1 < n := by omega
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have hw_prime : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_rrt hodd P hw_mem
  set d : ℕ := P.m.factorization w
  have hd_ge1 : 1 ≤ d :=
    (hw_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2t_lt : 2 * t < 3 * w ^ (2 * d) := by
    have hσ_pos : 0 < σ 1 (w ^ (2 * d)) := by
      rw [sigma_one_prime_pow hw_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hw_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos ht_dvd_σw))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt hw_prime hw_odd (2 * d))
  by_cases hd2 : 2 ≤ d
  · -- e_w ≥ 2: 2^26 * rad^60 < 3^33 * n^37 => rad^60 < 10^8 * n^37 => rad^62 < n^39
    have hw_rad : w ^ (d - 1) * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_rrt hm_pos.ne' hw_mem
      calc
        w ^ (d - 1) * radical n = P.p * (w ^ (d - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have h2t_w4 : 2 * t < 3 * (w ^ (d - 1)) ^ 4 := by
      have hle : w ^ (2 * d) ≤ w ^ (4 * (d - 1)) := Nat.pow_le_pow_right hw_prime.pos (by omega)
      calc
        2 * t < 3 * w ^ (2 * d) := h2t_lt
        _ ≤ 3 * w ^ (4 * (d - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (w ^ (d - 1)) ^ 4 := by rw [mul_comm 4 (d - 1), pow_mul]
    have h8r_w8 : 8 * r < 27 * (w ^ (d - 1)) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left h2t_w4 (by decide : 2 ≠ 0)
      calc
        8 * r = 4 * (2 * r) := by ring
        _ < 4 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r_lt (by decide)
        _ = 3 * (2 * t) ^ 2 := by ring
        _ < 3 * (3 * (w ^ (d - 1)) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * (w ^ (d - 1)) ^ 8 := by ring
    have h32q2 : 32 * q ^ 2 < 243 * (w ^ (d - 1)) ^ 16 := by
      have hsq := Nat.pow_lt_pow_left h8r_w8 (by decide : 2 ≠ 0)
      have hmul : 3 * (32 * q ^ 2) < 3 * (243 * (w ^ (d - 1)) ^ 16) := by
        calc
          3 * (32 * q ^ 2) = 32 * (3 * q ^ 2) := by ring
          _ < 32 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
          _ = (8 * r) ^ 2 := by ring
          _ < (27 * (w ^ (d - 1)) ^ 8) ^ 2 := hsq
          _ = 3 * (243 * (w ^ (d - 1)) ^ 16) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h64p : 64 * P.p < 729 * (w ^ (d - 1)) ^ 16 := by
      calc
        64 * P.p = 32 * (2 * P.p) := by ring
        _ < 32 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (32 * q ^ 2) := by ring
        _ < 3 * (243 * (w ^ (d - 1)) ^ 16) := Nat.mul_lt_mul_of_pos_left h32q2 (by decide)
        _ = 729 * (w ^ (d - 1)) ^ 16 := by ring
    have hrad16 : 64 * (radical n) ^ 16 < 729 * P.p ^ 7 * n ^ 8 := by
      have hmul : P.p * (64 * (radical n) ^ 16) < P.p * (729 * P.p ^ 7 * n ^ 8) := by
        calc
          P.p * (64 * (radical n) ^ 16) = (64 * P.p) * (radical n) ^ 16 := by ring
          _ < (729 * (w ^ (d - 1)) ^ 16) * (radical n) ^ 16 :=
              Nat.mul_lt_mul_of_pos_right h64p (pow_pos hrad_pos 16)
          _ = 729 * (w ^ (d - 1) * radical n) ^ 16 := by ring
          _ ≤ 729 * (P.p * P.m) ^ 16 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left hw_rad 16)
          _ = P.p * (729 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 8) := by ring
          _ = P.p * (729 * P.p ^ 7 * n ^ 8) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hrad60 : 2 ^ 26 * (radical n) ^ 60 < 3 ^ 33 * n ^ 37 := by
      have h15 := Nat.pow_lt_pow_left hrad16 (by decide : 15 ≠ 0)
      have hp7 := Nat.pow_lt_pow_left hp15_lt (by decide : 7 ≠ 0)
      have h4L : (2 ^ 26 * (radical n) ^ 60) ^ 4 = 4 ^ 7 * (64 * (radical n) ^ 16) ^ 15 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h2 : (2 : ℕ) ^ (26 * 4) = 4 ^ 7 * 64 ^ 15 := by norm_num
        rw [h2, ← mul_assoc]
      have h4R : 4 ^ 7 * (729 * P.p ^ 7 * n ^ 8) ^ 15 =
          729 ^ 15 * (4 * P.p ^ 15) ^ 7 * n ^ 120 := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h105 : 7 * 15 = 15 * 7 := by decide
        rw [h105]
        ring
      have h4R2 : 729 ^ 15 * (729 * n ^ 4) ^ 7 * n ^ 120 = (3 ^ 33 * n ^ 37) ^ 4 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h3 : (729 : ℕ) ^ 15 * 729 ^ 7 = 3 ^ (33 * 4) := by norm_num
        calc
          729 ^ 15 * (729 ^ 7 * n ^ (4 * 7)) * n ^ 120
            = (729 ^ 15 * 729 ^ 7) * (n ^ 28 * n ^ 120) := by ring
          _ = 3 ^ (33 * 4) * n ^ (37 * 4) := by rw [h3, ← pow_add]
      have hpow4 : (2 ^ 26 * (radical n) ^ 60) ^ 4 < (3 ^ 33 * n ^ 37) ^ 4 := by
        calc
          (2 ^ 26 * (radical n) ^ 60) ^ 4 = 4 ^ 7 * (64 * (radical n) ^ 16) ^ 15 := h4L
          _ < 4 ^ 7 * (729 * P.p ^ 7 * n ^ 8) ^ 15 := Nat.mul_lt_mul_of_pos_left h15 (by decide)
          _ = 729 ^ 15 * (4 * P.p ^ 15) ^ 7 * n ^ 120 := h4R
          _ < 729 ^ 15 * (729 * n ^ 4) ^ 7 * n ^ 120 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp7 (by positivity))
                (pow_pos hperf.2 120)
          _ = (3 ^ 33 * n ^ 37) ^ 4 := h4R2
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow4
    have hrad60_clean : (radical n) ^ 60 < 10 ^ 8 * n ^ 37 := by
      have h33 : 3 ^ 33 < 2 ^ 26 * 10 ^ 8 := by norm_num
      have hmul : 2 ^ 26 * (radical n) ^ 60 < 2 ^ 26 * (10 ^ 8 * n ^ 37) := by
        calc
          2 ^ 26 * (radical n) ^ 60 < 3 ^ 33 * n ^ 37 := hrad60
          _ < (2 ^ 26 * 10 ^ 8) * n ^ 37 := Nat.mul_lt_mul_of_pos_right h33 (pow_pos hperf.2 37)
          _ = 2 ^ 26 * (10 ^ 8 * n ^ 37) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h10_le_n23 : (10 ^ 8) ^ 31 ≤ n ^ 23 := by
      have h10_13 : 10 ^ 13 ≤ n := by omega
      have h64 : (10 ^ 8) ^ 8 ≤ (10 ^ 5) ^ 23 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      calc
        (10 ^ 8) ^ 31 = (10 ^ 8) ^ 23 * (10 ^ 8) ^ 8 := by rw [← pow_add]
        _ ≤ (10 ^ 8) ^ 23 * (10 ^ 5) ^ 23 := Nat.mul_le_mul_left _ h64
        _ = (10 ^ 8 * 10 ^ 5) ^ 23 := (mul_pow _ _ 23).symm
        _ = (10 ^ 13) ^ 23 := by rw [← pow_add]
        _ ≤ n ^ 23 := Nat.pow_le_pow_left h10_13 23
    have hL30 : ((radical n) ^ 62) ^ 30 = ((radical n) ^ 60) ^ 31 := by
      have h62 : (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by rw [← pow_mul]
      have h60 : (radical n) ^ 60 = ((radical n) ^ 2) ^ 30 := by rw [← pow_mul]
      rw [h62, h60, pow_right_comm]
    have hR30 : n ^ 23 * (n ^ 37) ^ 31 = (n ^ 39) ^ 30 := by
      have h39 : n ^ 39 = n ^ 37 * n ^ 2 := by rw [← pow_add]
      have h60 : (n ^ 2) ^ 30 = n ^ 37 * n ^ 23 := by rw [← pow_mul, ← pow_add]
      calc
        n ^ 23 * (n ^ 37) ^ 31 = n ^ 23 * ((n ^ 37) ^ 30 * n ^ 37) := by rw [pow_succ (n ^ 37) 30]
        _ = (n ^ 37) ^ 30 * (n ^ 37 * n ^ 23) := by ring
        _ = (n ^ 37) ^ 30 * (n ^ 2) ^ 30 := by rw [← h60]
        _ = (n ^ 37 * n ^ 2) ^ 30 := (mul_pow _ _ 30).symm
        _ = (n ^ 39) ^ 30 := by rw [← h39]
    have hpow30 : ((radical n) ^ 62) ^ 30 < (n ^ 39) ^ 30 := by
      have h31 := Nat.pow_lt_pow_left hrad60_clean (by decide : 31 ≠ 0)
      calc
        ((radical n) ^ 62) ^ 30 = ((radical n) ^ 60) ^ 31 := hL30
        _ < (10 ^ 8 * n ^ 37) ^ 31 := h31
        _ = (10 ^ 8) ^ 31 * (n ^ 37) ^ 31 := mul_pow _ _ 31
        _ ≤ n ^ 23 * (n ^ 37) ^ 31 := Nat.mul_le_mul_right _ h10_le_n23
        _ = (n ^ 39) ^ 30 := hR30
    exact lt_of_pow_lt_pow_left₀ 30 (Nat.zero_le _) hpow30
  · -- e_w = 1
    have hd1 : d = 1 := by omega
    have h2t_w2 : 2 * t < 3 * w ^ 2 := by simpa only [hd1, mul_one] using h2t_lt
    have hq2_rt2 : q ^ 2 < r * t ^ 2 := by
      have hmul : 6 * q ^ 2 < 6 * (r * t ^ 2) := by
        calc
          6 * q ^ 2 = 2 * (3 * q ^ 2) := by ring
          _ < 2 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
          _ = (2 * r) * (2 * r) := by ring
          _ < (2 * r) * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r_lt (Nat.mul_pos (by decide) hr_prime.pos)
          _ = 6 * (r * t ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2q2_3rtw2 : 2 * q ^ 2 < 3 * r * t * w ^ 2 := by
      calc
        2 * q ^ 2 < 2 * (r * t ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_rt2 (by decide)
        _ = (r * t) * (2 * t) := by ring
        _ < (r * t) * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2t_w2 (Nat.mul_pos hr_prime.pos ht_prime.pos)
        _ = 3 * r * t * w ^ 2 := by ring
    have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
    have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr ht_neq.symm
    have hcop_qw : Nat.Coprime q w := (Nat.coprime_primes hq_prime hw_prime).mpr hw_neq.symm
    have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_prime ht_prime).mpr ht_ner.symm
    have hcop_rw : Nat.Coprime r w := (Nat.coprime_primes hr_prime hw_prime).mpr hw_ner.symm
    have hcop_tw : Nat.Coprime t w := (Nat.coprime_primes ht_prime hw_prime).mpr hw_net.symm
    have hqrtw_dvd : q * r * t * w ∣ P.m := by
      have h1 : q * r ∣ P.m := hcop_qr.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
      have h2 : q * r * t ∣ P.m := (hcop_qt.mul_left hcop_rt).mul_dvd_of_dvd_of_dvd h1
        (Nat.dvd_of_mem_primeFactors ht_mem)
      exact ((hcop_qw.mul_left hcop_rw).mul_left hcop_tw).mul_dvd_of_dvd_of_dvd h2
        (Nat.dvd_of_mem_primeFactors hw_mem)
    set c₂ : ℕ := P.m / (q * r * t * w)
    have hm_fac : P.m = q * r * t * w * c₂ := (Nat.mul_div_cancel' hqrtw_dvd).symm
    have hc₂_pos : 0 < c₂ := by
      rcases Nat.eq_zero_or_pos c₂ with h0 | hp
      · rw [h0, mul_zero] at hm_fac; omega
      · exact hp
    have hh_dvd_rtw2 : P.s * P.v ^ 2 ∣ r * t * w ^ 2 * c₂ ^ 2 := by
      have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * (t ^ 2 * w ^ 2 * c₂ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r ^ 2 * (t ^ 2 * w ^ 2 * c₂ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have hnoq : P.s * P.v ^ 2 ∣ r ^ 2 * (t ^ 2 * w ^ 2 * c₂ ^ 2) :=
        ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
      have hr1 := dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr_prime hnoq hr2_nh
      have ht1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r * w ^ 2 * c₂ ^ 2) := by
        rwa [show r * (t ^ 2 * w ^ 2 * c₂ ^ 2) = t ^ 2 * (r * w ^ 2 * c₂ ^ 2) by ring] at hr1
      have ht2 := dvd_prime_mul_of_dvd_prime_sq_mul_rrt ht_prime ht1 ht2_nh
      rwa [show t * (r * w ^ 2 * c₂ ^ 2) = r * t * w ^ 2 * c₂ ^ 2 by ring] at ht2
    by_cases hw2_h : w ^ 2 ∣ P.s * P.v ^ 2
    · -- w^2 ∣ h => 4 * q^2 < 3 * (q^2 + q + 2), impossible for 5 ≤ q
      exfalso
      have hrtw2_h : r * t * w ^ 2 ∣ P.s * P.v ^ 2 := by
        have h1 : r * t ∣ P.s * P.v ^ 2 := hcop_rt.mul_dvd_of_dvd_of_dvd hr_h ht_h
        exact ((hcop_rw.pow_right 2).mul_left (hcop_tw.pow_right 2)).mul_dvd_of_dvd_of_dvd h1 hw2_h
      have hle : 2 * r * t * w ^ 2 ≤ q ^ 2 + q + 2 := by
        have := Nat.le_of_dvd hh_pos hrtw2_h; linarith
      have h4q2 : 4 * q ^ 2 < 3 * (q ^ 2 + q + 2) := by
        calc
          4 * q ^ 2 = 2 * (2 * q ^ 2) := by ring
          _ < 2 * (3 * r * t * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2q2_3rtw2 (by decide)
          _ = 3 * (2 * r * t * w ^ 2) := by ring
          _ ≤ 3 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 3 hle
      have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
      omega
    · by_cases hw_h : w ∣ P.s * P.v ^ 2
      · -- w ∣ h ∧ ¬(w^2 ∣ h) => 1024 * P.p^31 < 3^18 * n^8 => rad(n)^62 < n^39!
        have hh_w : P.s * P.v ^ 2 ∣ w * (r * t * c₂ ^ 2) := by
          have h1 : P.s * P.v ^ 2 ∣ w ^ 2 * (r * t * c₂ ^ 2) := by
            rwa [show r * t * w ^ 2 * c₂ ^ 2 = w ^ 2 * (r * t * c₂ ^ 2) by ring] at hh_dvd_rtw2
          exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hw_prime h1 hw2_h
        have hh_le : P.s * P.v ^ 2 ≤ w * (r * t * c₂ ^ 2) := Nat.le_of_dvd
          (Nat.mul_pos hw_prime.pos (Nat.mul_pos (Nat.mul_pos hr_prime.pos ht_prime.pos)
            (pow_pos hc₂_pos 2))) hh_w
        have hlin : q ^ 2 * r * t * w * P.p < 2 * P.m ^ 2 := by
          have hpos : 0 < q ^ 2 * r * t * w :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos)
              ht_prime.pos) hw_prime.pos
          calc
            q ^ 2 * r * t * w * P.p < q ^ 2 * r * t * w * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
            _ = 2 * q ^ 2 * r * t * w * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * q ^ 2 * r * t * w * (w * (r * t * c₂ ^ 2)) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (q * r * t * w * c₂) ^ 2 := by ring
            _ = 2 * P.m ^ 2 := by rw [← hm_fac]
        have h8q14 : 8 * q ^ 14 < 27 * (r * t * w) ^ 8 := by
          have h1 := Nat.pow_lt_pow_left h3q2_lt (by decide : 7 ≠ 0)
          have h2 := Nat.pow_lt_pow_left h2r_lt (by decide : 6 ≠ 0)
          have h3 := Nat.pow_lt_pow_left h2t_w2 (by decide : 4 ≠ 0)
          have hmul : (3 ^ 7 * 2 ^ 7 * r ^ 6 * t ^ 4) * (8 * q ^ 14) <
              (3 ^ 7 * 2 ^ 7 * r ^ 6 * t ^ 4) * (27 * (r * t * w) ^ 8) := by
            calc
              (3 ^ 7 * 2 ^ 7 * r ^ 6 * t ^ 4) * (8 * q ^ 14)
                = ((3 * q ^ 2) ^ 7 * (2 * r) ^ 6) * (2 * t) ^ 4 := by ring
              _ < ((2 * r ^ 2) ^ 7 * (3 * t ^ 2) ^ 6) * (3 * w ^ 2) ^ 4 :=
                  Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
              _ = (3 ^ 7 * 2 ^ 7 * r ^ 6 * t ^ 4) * (27 * (r * t * w) ^ 8) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hq30p8 : q ^ 30 * P.p ^ 8 < 864 * P.m ^ 16 := by
          have h8 := Nat.pow_lt_pow_left hlin (by decide : 8 ≠ 0)
          have hmul : 8 * (q ^ 30 * P.p ^ 8) < 8 * (864 * P.m ^ 16) := by
            calc
              8 * (q ^ 30 * P.p ^ 8) = (q ^ 16 * P.p ^ 8) * (8 * q ^ 14) := by ring
              _ < (q ^ 16 * P.p ^ 8) * (27 * (r * t * w) ^ 8) :=
                  Nat.mul_lt_mul_of_pos_left h8q14
                    (Nat.mul_pos (pow_pos hq_prime.pos 16) (pow_pos P.hp_prime.pos 8))
              _ = 27 * (q ^ 2 * r * t * w * P.p) ^ 8 := by ring
              _ < 27 * (2 * P.m ^ 2) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by decide)
              _ = 8 * (864 * P.m ^ 16) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h1024p23 : 1024 * P.p ^ 23 < 3 ^ 18 * P.m ^ 16 := by
          have h15 := Nat.pow_lt_pow_left h2p_q2 (by decide : 15 ≠ 0)
          have hmul : 32 * (1024 * P.p ^ 23) < 32 * (3 ^ 18 * P.m ^ 16) := by
            calc
              32 * (1024 * P.p ^ 23) = (2 * P.p) ^ 15 * P.p ^ 8 := by ring
              _ < (3 * q ^ 2) ^ 15 * P.p ^ 8 :=
                  Nat.mul_lt_mul_of_pos_right h15 (pow_pos P.hp_prime.pos 8)
              _ = 3 ^ 15 * (q ^ 30 * P.p ^ 8) := by ring
              _ < 3 ^ 15 * (864 * P.m ^ 16) := Nat.mul_lt_mul_of_pos_left hq30p8 (by positivity)
              _ = 32 * (3 ^ 18 * P.m ^ 16) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h1024p31 : 1024 * P.p ^ 31 < 3 ^ 18 * n ^ 8 := by
          calc
            1024 * P.p ^ 31 = (1024 * P.p ^ 23) * P.p ^ 8 := by ring
            _ < (3 ^ 18 * P.m ^ 16) * P.p ^ 8 :=
                Nat.mul_lt_mul_of_pos_right h1024p23 (pow_pos P.hp_prime.pos 8)
            _ = 3 ^ 18 * (P.p * P.m ^ 2) ^ 8 := by ring
            _ = 3 ^ 18 * n ^ 8 := by rw [← hn1]
        have h31 := Nat.pow_le_pow_left h225 31
        have hconst : 3 ^ 18 ≤ 1024 * 225 ^ 31 := by
          have h1 : 3 ^ 18 ≤ 225 ^ 4 := by norm_num
          have h2 : 225 ^ 4 ≤ 225 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)
          exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_left _ (by decide))
        have hmul : (1024 * 225 ^ 31) * (radical n) ^ 62 < (1024 * 225 ^ 31) * n ^ 39 := by
          calc
            (1024 * 225 ^ 31) * (radical n) ^ 62 = 1024 * (225 * (radical n) ^ 2) ^ 31 := by ring
            _ ≤ 1024 * (P.p * n) ^ 31 := Nat.mul_le_mul_left 1024 h31
            _ = (1024 * P.p ^ 31) * n ^ 31 := by ring
            _ < (3 ^ 18 * n ^ 8) * n ^ 31 := Nat.mul_lt_mul_of_pos_right h1024p31 (pow_pos hperf.2 31)
            _ = 3 ^ 18 * n ^ 39 := by ring
            _ ≤ (1024 * 225 ^ 31) * n ^ 39 := Nat.mul_le_mul_right _ hconst
        exact Nat.lt_of_mul_lt_mul_left hmul
      · -- ¬(w ∣ h) => 4 * P.p^4 < 27 * n => rad^8 < n^5 => rad^62 < n^39
        have hh_now : P.s * P.v ^ 2 ∣ r * t * c₂ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ w ^ 2 * (r * t * c₂ ^ 2) := by
            rwa [show r * t * w ^ 2 * c₂ ^ 2 = w ^ 2 * (r * t * c₂ ^ 2) by ring] at hh_dvd_rtw2
          exact ((hw_prime.coprime_iff_not_dvd.mpr hw_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
        have hh_le : P.s * P.v ^ 2 ≤ r * t * c₂ ^ 2 := Nat.le_of_dvd
          (Nat.mul_pos (Nat.mul_pos hr_prime.pos ht_prime.pos) (pow_pos hc₂_pos 2)) hh_now
        have hlin : q ^ 2 * r * t * w ^ 2 * P.p < 2 * P.m ^ 2 := by
          have hpos : 0 < q ^ 2 * r * t * w ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos)
              ht_prime.pos) (pow_pos hw_prime.pos 2)
          calc
            q ^ 2 * r * t * w ^ 2 * P.p < q ^ 2 * r * t * w ^ 2 * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
            _ = 2 * q ^ 2 * r * t * w ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * q ^ 2 * r * t * w ^ 2 * (r * t * c₂ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (q * r * t * w * c₂) ^ 2 := by ring
            _ = 2 * P.m ^ 2 := by rw [← hm_fac]
        have hq4p : q ^ 4 * P.p < 3 * P.m ^ 2 := by
          have hmul : 2 * (q ^ 4 * P.p) < 2 * (3 * P.m ^ 2) := by
            calc
              2 * (q ^ 4 * P.p) = (q ^ 2 * P.p) * (2 * q ^ 2) := by ring
              _ < (q ^ 2 * P.p) * (3 * r * t * w ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left h2q2_3rtw2
                    (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
              _ = 3 * (q ^ 2 * r * t * w ^ 2 * P.p) := by ring
              _ < 3 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
              _ = 2 * (3 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
          have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
          calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
            _ < (3 * q ^ 2) ^ 2 := h
            _ = 9 * q ^ 4 := by ring
        have h4p4 : 4 * P.p ^ 4 < 27 * n := by
          have h4p3 : 4 * P.p ^ 3 < 27 * P.m ^ 2 := by
            calc
              4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 9 * (q ^ 4 * P.p) := by ring
              _ < 9 * (3 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
              _ = 27 * P.m ^ 2 := by ring
          calc
            4 * P.p ^ 4 = (4 * P.p ^ 3) * P.p := by ring
            _ < (27 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h4p3 P.hp_prime.pos
            _ = 27 * (P.p * P.m ^ 2) := by ring
            _ = 27 * n := by rw [← hn1]
        exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
          (rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) h4p4)).2

/-- **[Bloc 3 — `T5` (100 % `ℕ`)]** Descente cyclotomique profondeur 1 (`19 / 30`) et profondeur 2
(`39 / 62`) sur le Cas C1 de Klurman (`v_q(m) = 1`, `q ∤ s * v^2`, `r ≠ q`, `v_r(m) = 1`,
`q ^ 2 ∣ r ^ 2 + r + 1`) : établit `(radical n) ^ 62 < n ^ 39`. -/
theorem odd_perfect_radical_sixty_two_of_case_C1
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf1 : P.m.factorization r = 1)
    (hq2_dvd : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    (radical n) ^ 62 < n ^ 39 := by
  have hm_pos : 0 < P.m := m_pos_rrt P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hn1_gt : 1 < n := by omega
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := h
      _ = 9 * q ^ 4 := by ring
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  have hq2_quad : q ^ 2 ∣ r ^ 2 + r + 1 := by
    rwa [hf1, mul_one, sigma_one_prime_sq_rrt hr_prime] at hq2_dvd
  have hq_ne3 : q ≠ 3 := fun hq3 ↦
    not_nine_dvd_quad_rrt r (by simpa only [hq3, show 3 ^ 2 = 9 by decide] using hq2_quad)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h3q2_lt : 3 * q ^ 2 < 2 * r ^ 2 :=
    (three_mul_sq_le_quad_of_sq_dvd_rrt hr_odd hr3 hq2_quad).2
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
  have hqr_dvd : q * r ∣ P.m := hcop_qr.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
  set c₀ : ℕ := P.m / (q * r)
  have hm_fac : P.m = q * r * c₀ := (Nat.mul_div_cancel' hqr_dvd).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_rc : P.s * P.v ^ 2 ∣ r ^ 2 * c₀ ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
  by_cases hr2_h : r ^ 2 ∣ P.s * P.v ^ 2
  · exfalso
    have hle : 2 * r ^ 2 ≤ q ^ 2 + q + 2 := by have := Nat.le_of_dvd hh_pos hr2_h; omega
    have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    omega
  · by_cases hr_h : r ∣ P.s * P.v ^ 2
    · -- Depth 1: r ∣ h ∧ ¬(r^2 ∣ h)
      have hh_dvd_r : P.s * P.v ^ 2 ∣ r * c₀ ^ 2 :=
        dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr_prime hh_dvd_rc hr2_h
      have hh_le_r : P.s * P.v ^ 2 ≤ r * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos hr_prime.pos (pow_pos hc₀_pos 2)) hh_dvd_r
      have hlin_r : q ^ 2 * r * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r := Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos
        calc
          q ^ 2 * r * P.p < q ^ 2 * r * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r * (r * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le_r
          _ = 2 * (q * r * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hp7_lt : P.p ^ 7 < 9 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hlin_r (by decide : 2 ≠ 0)
        have hq6p2 : 3 * q ^ 6 * P.p ^ 2 < 8 * P.m ^ 4 := by
          calc
            3 * q ^ 6 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * (3 * q ^ 2) := by ring
            _ < (q ^ 4 * P.p ^ 2) * (2 * r ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h3q2_lt (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2))
            _ = 2 * (q ^ 2 * r * P.p) ^ 2 := by ring
            _ < 2 * (2 * P.m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 8 * P.m ^ 4 := by ring
        have h8p3 : 8 * P.p ^ 3 < 27 * q ^ 6 := by
          have h := Nat.pow_lt_pow_left h2p_q2 (by decide : 3 ≠ 0)
          calc 8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
            _ < (3 * q ^ 2) ^ 3 := h
            _ = 27 * q ^ 6 := by ring
        have hp5 : P.p ^ 5 < 9 * P.m ^ 4 := by
          have hmul : 8 * P.p ^ 5 < 8 * (9 * P.m ^ 4) := by
            calc
              8 * P.p ^ 5 = (8 * P.p ^ 3) * P.p ^ 2 := by ring
              _ < (27 * q ^ 6) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos P.hp_prime.pos 2)
              _ = 9 * (3 * q ^ 6 * P.p ^ 2) := by ring
              _ < 9 * (8 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq6p2 (by decide)
              _ = 8 * (9 * P.m ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        calc
          P.p ^ 7 = P.p ^ 5 * P.p ^ 2 := by ring
          _ < (9 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos P.hp_prime.pos 2)
          _ = 9 * (P.p * P.m ^ 2) ^ 2 := by ring
          _ = 9 * n ^ 2 := by rw [← hn1]
      obtain ⟨t, ht_mem, ht_ner, hr_dvd_σt⟩ :=
        exists_prime_dvd_sigma_of_dvd_index_rrt P hα1 hr_mem hr_h hr2_h
      by_cases ht_eq_q : t = q
      · -- t = q impossible: 9 * q^2 < 6 * r^2 ≤ 4 * (2*r^2 - r) ≤ 4 * (q^2 + q + 1)
        exfalso
        rw [ht_eq_q] at hr_dvd_σt
        have hr_dvd_quad : r ∣ q ^ 2 + q + 1 := by
          rwa [he1, mul_one, sigma_one_prime_sq_rrt hq_prime] at hr_dvd_σt
        have hr_nep : r ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr_mem)
        have hpr_dvd : P.p * r ∣ q ^ 2 + q + 1 :=
          ((Nat.coprime_primes P.hp_prime hr_prime).mpr hr_nep.symm).mul_dvd_of_dvd_of_dvd
            hp_dvd_quad hr_dvd_quad
        have hpr_le : P.p * r ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hpr_dvd
        have h2r_le : 2 * r ≤ P.p + 1 := by have := Nat.le_of_dvd hh_pos hr_h; omega
        have h6r2_le : 6 * r ^ 2 ≤ 4 * (P.p * r) := by
          have h1 : 3 * r ≤ 2 * (2 * r - 1) := by omega
          have h2 : 2 * r - 1 ≤ P.p := by omega
          calc
            6 * r ^ 2 = (3 * r) * (2 * r) := by ring
            _ ≤ (2 * (2 * r - 1)) * (2 * r) := Nat.mul_le_mul_right _ h1
            _ = 4 * ((2 * r - 1) * r) := by ring
            _ ≤ 4 * (P.p * r) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right r h2)
        have h9q2 : 9 * q ^ 2 < 4 * (q ^ 2 + q + 1) := by
          calc
            9 * q ^ 2 = 3 * (3 * q ^ 2) := by ring
            _ < 3 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
            _ = 6 * r ^ 2 := by ring
            _ ≤ 4 * (P.p * r) := h6r2_le
            _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr_le
        have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
        omega
      · have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
        have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt hodd P ht_mem
        have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
        set e : ℕ := P.m.factorization t
        have he_ge1 : 1 ≤ e :=
          (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
        have h2r_lt : 2 * r < 3 * t ^ (2 * e) := by
          have hσ_pos : 0 < σ 1 (t ^ (2 * e)) := by
            rw [sigma_one_prime_pow ht_prime]
            exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hr_dvd_σt))
            (two_mul_sigma_prime_pow_lt_three_mul_rrt ht_prime ht_odd (2 * e))
        by_cases he2 : 2 ≤ e
        · -- Depth 1, e_t ≥ 2 => 16384 * rad^56 < 3^20 * n^34 => rad^8 < n^5 => rad^62 < n^39
          have ht_rad : t ^ (e - 1) * radical n ≤ P.p * P.m := by
            have h1 := pow_pred_mul_radical_le_rrt hm_pos.ne' ht_mem
            calc
              t ^ (e - 1) * radical n = P.p * (t ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
          have h2r_t4 : 2 * r < 3 * (t ^ (e - 1)) ^ 4 := by
            have hle : t ^ (2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
            calc
              2 * r < 3 * t ^ (2 * e) := h2r_lt
              _ ≤ 3 * t ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
              _ = 3 * (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          have h2q2_t8 : 2 * q ^ 2 < 3 * (t ^ (e - 1)) ^ 8 := by
            have hsq := Nat.pow_lt_pow_left h2r_t4 (by decide : 2 ≠ 0)
            have hmul : 3 * (2 * q ^ 2) < 3 * (3 * (t ^ (e - 1)) ^ 8) := by
              calc
                3 * (2 * q ^ 2) = 2 * (3 * q ^ 2) := by ring
                _ < 2 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
                _ = (2 * r) ^ 2 := by ring
                _ < (3 * (t ^ (e - 1)) ^ 4) ^ 2 := hsq
                _ = 3 * (3 * (t ^ (e - 1)) ^ 8) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h4p_t8 : 4 * P.p < 9 * (t ^ (e - 1)) ^ 8 := by
            calc
              4 * P.p = 2 * (2 * P.p) := by ring
              _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
              _ = 3 * (2 * q ^ 2) := by ring
              _ < 3 * (3 * (t ^ (e - 1)) ^ 8) := Nat.mul_lt_mul_of_pos_left h2q2_t8 (by decide)
              _ = 9 * (t ^ (e - 1)) ^ 8 := by ring
          have hrad8 : 4 * (radical n) ^ 8 < 9 * P.p ^ 3 * n ^ 4 := by
            have hmul : P.p * (4 * (radical n) ^ 8) < P.p * (9 * P.p ^ 3 * n ^ 4) := by
              calc
                P.p * (4 * (radical n) ^ 8) = (4 * P.p) * (radical n) ^ 8 := by ring
                _ < (9 * (t ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
                    Nat.mul_lt_mul_of_pos_right h4p_t8 (pow_pos hrad_pos 8)
                _ = 9 * (t ^ (e - 1) * radical n) ^ 8 := by ring
                _ ≤ 9 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left ht_rad 8)
                _ = P.p * (9 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
                _ = P.p * (9 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h7 := Nat.pow_lt_pow_left hrad8 (by decide : 7 ≠ 0)
          have hp21 := Nat.pow_lt_pow_left hp7_lt (by decide : 3 ≠ 0)
          have hconst : 3 ^ 20 ≤ 4 ^ 7 * n :=
            le_trans (by norm_num : 3 ^ 20 ≤ 4 ^ 7 * 19538715893697) (Nat.mul_le_mul_left _ hn_ge)
          have hpow7 : 4 ^ 7 * ((radical n) ^ 8) ^ 7 < 4 ^ 7 * (n ^ 5) ^ 7 := by
            calc
              4 ^ 7 * ((radical n) ^ 8) ^ 7 = (4 * (radical n) ^ 8) ^ 7 := by ring
              _ < (9 * P.p ^ 3 * n ^ 4) ^ 7 := h7
              _ = 9 ^ 7 * (P.p ^ 7) ^ 3 * n ^ 28 := by ring
              _ < 9 ^ 7 * (9 * n ^ 2) ^ 3 * n ^ 28 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp21 (by decide))
                    (pow_pos hperf.2 28)
              _ = 3 ^ 20 * n ^ 34 := by ring
              _ ≤ (4 ^ 7 * n) * n ^ 34 := Nat.mul_le_mul_right _ hconst
              _ = 4 ^ 7 * (n ^ 5) ^ 7 := by ring
          exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
            (lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hpow7))).2
        · -- Depth 1, e_t = 1
          have he1_t : e = 1 := by omega
          have h2r_t2 : 2 * r < 3 * t ^ 2 := by simpa only [he1_t, mul_one] using h2r_lt
          have hq2_rt2 : q ^ 2 < r * t ^ 2 := by
            have hmul : 6 * q ^ 2 < 6 * (r * t ^ 2) := by
              calc
                6 * q ^ 2 = 2 * (3 * q ^ 2) := by ring
                _ < 2 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
                _ = (2 * r) * (2 * r) := by ring
                _ < (2 * r) * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r_t2 (Nat.mul_pos (by decide) hr_prime.pos)
                _ = 6 * (r * t ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr (Ne.symm ht_eq_q)
          have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_prime ht_prime).mpr ht_ner.symm
          have hqrt_dvd : q * r * t ∣ P.m := (hcop_qt.mul_left hcop_rt).mul_dvd_of_dvd_of_dvd
            hqr_dvd (Nat.dvd_of_mem_primeFactors ht_mem)
          set c₁ : ℕ := P.m / (q * r * t)
          have hm_fac1 : P.m = q * r * t * c₁ := (Nat.mul_div_cancel' hqrt_dvd).symm
          have hc₁_pos : 0 < c₁ := by
            rcases Nat.eq_zero_or_pos c₁ with h0 | hp
            · rw [h0, mul_zero] at hm_fac1; omega
            · exact hp
          have hh_dvd_rt2 : P.s * P.v ^ 2 ∣ r * (t ^ 2 * c₁ ^ 2) := by
            have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r ^ 2 * (t ^ 2 * c₁ ^ 2)) := by
              have : P.m ^ 2 = q ^ 2 * (r ^ 2 * (t ^ 2 * c₁ ^ 2)) := by rw [hm_fac1]; ring
              rw [← this, hm2_eq]; exact dvd_mul_right _ _
            have hnoq := ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
            exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt hr_prime hnoq hr2_h
          by_cases ht2_h : t ^ 2 ∣ P.s * P.v ^ 2
          · exfalso
            have hrt2 : r * t ^ 2 ∣ P.s * P.v ^ 2 :=
              (hcop_rt.pow_right 2).mul_dvd_of_dvd_of_dvd hr_h ht2_h
            have hle : 2 * r * t ^ 2 ≤ q ^ 2 + q + 2 := by have := Nat.le_of_dvd hh_pos hrt2; linarith
            have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
            have h2q2 : 2 * q ^ 2 < 2 * (r * t ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_rt2 (by decide)
            linarith
          · by_cases ht_h : t ∣ P.s * P.v ^ 2
            · -- Depth 1 -> Depth 2: t ∣ h ∧ ¬(t^2 ∣ h)
              have hh_rt : P.s * P.v ^ 2 ∣ t * (r * c₁ ^ 2) := by
                have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r * c₁ ^ 2) := by
                  rwa [show r * (t ^ 2 * c₁ ^ 2) = t ^ 2 * (r * c₁ ^ 2) by ring] at hh_dvd_rt2
                exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt ht_prime h1 ht2_h
              have hh_le_rt : P.s * P.v ^ 2 ≤ t * (r * c₁ ^ 2) :=
                Nat.le_of_dvd (Nat.mul_pos ht_prime.pos (Nat.mul_pos hr_prime.pos (pow_pos hc₁_pos 2))) hh_rt
              have hlin_rt : q ^ 2 * r * t * P.p < 2 * P.m ^ 2 := by
                have hpos : 0 < q ^ 2 * r * t :=
                  Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos) ht_prime.pos
                calc
                  q ^ 2 * r * t * P.p < q ^ 2 * r * t * (P.p + 1) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                  _ = 2 * q ^ 2 * r * t * (P.s * P.v ^ 2) := by rw [hp1]; ring
                  _ ≤ 2 * q ^ 2 * r * t * (t * (r * c₁ ^ 2)) := Nat.mul_le_mul_left _ hh_le_rt
                  _ = 2 * (q * r * t * c₁) ^ 2 := by ring
                  _ = 2 * P.m ^ 2 := by rw [← hm_fac1]
              have hp15_lt : 4 * P.p ^ 15 < 729 * n ^ 4 := by
                have h3q6 : 3 * q ^ 6 < 2 * r ^ 4 * t ^ 4 := by
                  have h1 := Nat.pow_lt_pow_left h3q2_lt (by decide : 3 ≠ 0)
                  have h2 := Nat.pow_lt_pow_left h2r_t2 (by decide : 2 ≠ 0)
                  have hmul : (9 * r ^ 2) * (3 * q ^ 6) < (9 * r ^ 2) * (2 * r ^ 4 * t ^ 4) := by
                    calc
                      (9 * r ^ 2) * (3 * q ^ 6) = (3 * q ^ 2) ^ 3 * r ^ 2 := by ring
                      _ < (2 * r ^ 2) ^ 3 * r ^ 2 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hr_prime.pos 2)
                      _ = (2 * r ^ 6) * (2 * r) ^ 2 := by ring
                      _ < (2 * r ^ 6) * (3 * t ^ 2) ^ 2 :=
                          Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos (by decide) (pow_pos hr_prime.pos 6))
                      _ = (9 * r ^ 2) * (2 * r ^ 4 * t ^ 4) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                have h3q14p4 : 3 * q ^ 14 * P.p ^ 4 < 32 * P.m ^ 8 := by
                  have h4 := Nat.pow_lt_pow_left hlin_rt (by decide : 4 ≠ 0)
                  calc
                    3 * q ^ 14 * P.p ^ 4 = (q ^ 8 * P.p ^ 4) * (3 * q ^ 6) := by ring
                    _ < (q ^ 8 * P.p ^ 4) * (2 * r ^ 4 * t ^ 4) :=
                        Nat.mul_lt_mul_of_pos_left h3q6
                          (Nat.mul_pos (pow_pos hq_prime.pos 8) (pow_pos P.hp_prime.pos 4))
                    _ = 2 * (q ^ 2 * r * t * P.p) ^ 4 := by ring
                    _ < 2 * (2 * P.m ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
                    _ = 32 * P.m ^ 8 := by ring
                have h4p11 : 4 * P.p ^ 11 < 729 * P.m ^ 8 := by
                  have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
                  have hmul : 96 * (4 * P.p ^ 11) < 96 * (729 * P.m ^ 8) := by
                    calc
                      96 * (4 * P.p ^ 11) = 3 * ((2 * P.p) ^ 7 * P.p ^ 4) := by ring
                      _ < 3 * ((3 * q ^ 2) ^ 7 * P.p ^ 4) :=
                          Nat.mul_lt_mul_of_pos_left
                            (Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 4)) (by decide)
                      _ = 3 ^ 7 * (3 * q ^ 14 * P.p ^ 4) := by ring
                      _ < 3 ^ 7 * (32 * P.m ^ 8) := Nat.mul_lt_mul_of_pos_left h3q14p4 (by positivity)
                      _ = 96 * (729 * P.m ^ 8) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                calc
                  4 * P.p ^ 15 = (4 * P.p ^ 11) * P.p ^ 4 := by ring
                  _ < (729 * P.m ^ 8) * P.p ^ 4 := Nat.mul_lt_mul_of_pos_right h4p11 (pow_pos P.hp_prime.pos 4)
                  _ = 729 * (P.p * P.m ^ 2) ^ 4 := by ring
                  _ = 729 * n ^ 4 := by rw [← hn1]
              obtain ⟨w, hw_mem, hw_net, ht_dvd_σw⟩ :=
                exists_prime_dvd_sigma_of_dvd_index_rrt P hα1 ht_mem ht_h ht2_h
              by_cases hw_eq_q : w = q
              · -- Depth 2, w = q impossible
                exfalso
                rw [hw_eq_q] at ht_dvd_σw
                have ht_dvd_quad : t ∣ q ^ 2 + q + 1 := by
                  rwa [he1, mul_one, sigma_one_prime_sq_rrt hq_prime] at ht_dvd_σw
                have ht_nep : t ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ ht_mem)
                have hpt_dvd : P.p * t ∣ q ^ 2 + q + 1 :=
                  ((Nat.coprime_primes P.hp_prime ht_prime).mpr ht_nep.symm).mul_dvd_of_dvd_of_dvd
                    hp_dvd_quad ht_dvd_quad
                have hpt_le : P.p * t ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hpt_dvd
                have hrt_h : r * t ∣ P.s * P.v ^ 2 := hcop_rt.mul_dvd_of_dvd_of_dvd hr_h ht_h
                have h2rt_le : 2 * (r * t) ≤ P.p + 1 := by have := Nat.le_of_dvd hh_pos hrt_h; linarith
                have h6rt2 : 6 * r * t ^ 2 ≤ 4 * (P.p * t) := by
                  have hrt_ge3 : 3 ≤ r * t := le_trans hr3 (Nat.le_mul_of_pos_right r ht_prime.pos)
                  have h1 : 3 * (r * t) ≤ 2 * (2 * (r * t) - 1) := by omega
                  have h2 : 2 * (r * t) - 1 ≤ P.p := by omega
                  calc
                    6 * r * t ^ 2 = (3 * (r * t)) * (2 * t) := by ring
                    _ ≤ (2 * (2 * (r * t) - 1)) * (2 * t) := Nat.mul_le_mul_right _ h1
                    _ = 4 * ((2 * (r * t) - 1) * t) := by ring
                    _ ≤ 4 * (P.p * t) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right t h2)
                have h6q2 : 6 * q ^ 2 < 4 * (q ^ 2 + q + 1) := by
                  calc
                    6 * q ^ 2 = 2 * (3 * q ^ 2) := by ring
                    _ < 2 * (2 * r ^ 2) := Nat.mul_lt_mul_of_pos_left h3q2_lt (by decide)
                    _ = (2 * r) * (2 * r) := by ring
                    _ < (2 * r) * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r_t2 (Nat.mul_pos (by decide) hr_prime.pos)
                    _ = 6 * r * t ^ 2 := by ring
                    _ ≤ 4 * (P.p * t) := h6rt2
                    _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpt_le
                have hq2_ge : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
                omega
              · by_cases hw_eq_r : w = r
                · -- Depth 2, w = r => q^2 * t ∣ r^2 + r + 1 => 8 * P.p^4 < 81 * n
                  rw [hw_eq_r] at ht_dvd_σw
                  have ht_dvd_r : t ∣ r ^ 2 + r + 1 := by
                    rwa [hf1, mul_one, sigma_one_prime_sq_rrt hr_prime] at ht_dvd_σw
                  have hq2t_dvd : q ^ 2 * t ∣ r ^ 2 + r + 1 :=
                    (hcop_qt.pow_left 2).mul_dvd_of_dvd_of_dvd hq2_quad ht_dvd_r
                  have h2q2t : 2 * q ^ 2 * t < 3 * r ^ 2 := by
                    have h1 : q ^ 2 * t ≤ σ 1 (r ^ 2) := by
                      rw [sigma_one_prime_sq_rrt hr_prime]; exact Nat.le_of_dvd (by omega) hq2t_dvd
                    have h2 := two_mul_sigma_prime_pow_lt_three_mul_rrt hr_prime hr_odd 2
                    calc 2 * q ^ 2 * t = 2 * (q ^ 2 * t) := by ring
                      _ ≤ 2 * σ 1 (r ^ 2) := Nat.mul_le_mul_left 2 h1
                      _ < 3 * r ^ 2 := h2
                  have h4q2 : 4 * q ^ 2 < 9 * r * t := by
                    have hmul : (r * t) * (4 * q ^ 2) < (r * t) * (9 * r * t) := by
                      calc
                        (r * t) * (4 * q ^ 2) = (2 * q ^ 2 * t) * (2 * r) := by ring
                        _ < (3 * r ^ 2) * (3 * t ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2q2t h2r_t2
                        _ = (r * t) * (9 * r * t) := by ring
                    exact Nat.lt_of_mul_lt_mul_left hmul
                  have h2q4p : 2 * q ^ 4 * P.p < 9 * P.m ^ 2 := by
                    have hmul : 2 * (2 * q ^ 4 * P.p) < 2 * (9 * P.m ^ 2) := by
                      calc
                        2 * (2 * q ^ 4 * P.p) = (q ^ 2 * P.p) * (4 * q ^ 2) := by ring
                        _ < (q ^ 2 * P.p) * (9 * r * t) :=
                            Nat.mul_lt_mul_of_pos_left h4q2
                              (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
                        _ = 9 * (q ^ 2 * r * t * P.p) := by ring
                        _ < 9 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin_rt (by decide)
                        _ = 2 * (9 * P.m ^ 2) := by ring
                    exact Nat.lt_of_mul_lt_mul_left hmul
                  have h8p4 : 8 * P.p ^ 4 < 81 * n := by
                    have h8p3 : 8 * P.p ^ 3 < 81 * P.m ^ 2 := by
                      calc
                        8 * P.p ^ 3 = (4 * P.p ^ 2) * (2 * P.p) := by ring
                        _ < (9 * q ^ 4) * (2 * P.p) :=
                            Nat.mul_lt_mul_of_pos_right h4p2 (Nat.mul_pos (by decide) P.hp_prime.pos)
                        _ = 9 * (2 * q ^ 4 * P.p) := by ring
                        _ < 9 * (9 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h2q4p (by decide)
                        _ = 81 * P.m ^ 2 := by ring
                    calc
                      8 * P.p ^ 4 = (8 * P.p ^ 3) * P.p := by ring
                      _ < (81 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h8p3 P.hp_prime.pos
                      _ = 81 * (P.p * P.m ^ 2) := by ring
                      _ = 81 * n := by rw [← hn1]
                  exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
                    (rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) h8p4)).2
                · -- Depth 2, w ∉ {q, r, t}
                  exact c1_depth2_fresh_w_rrt hodd hperf P hα1 hq_mem hr_mem ht_mem hw_mem
                    hr_neq ht_eq_q ht_ner hw_eq_q hw_eq_r hw_net hq5 h2p_q2 hp_le_quad
                    hq_ndvd_h hr_h hr2_h ht_h ht2_h h3q2_lt h2r_t2 hp15_lt ht_dvd_σw
            · -- Depth 1, ¬(t ∣ h) => 2 * P.p^4 < 9 * n => rad^8 < n^5 => rad^62 < n^39
              have hh_not : P.s * P.v ^ 2 ∣ r * c₁ ^ 2 := by
                have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r * c₁ ^ 2) := by
                  rwa [show r * (t ^ 2 * c₁ ^ 2) = t ^ 2 * (r * c₁ ^ 2) by ring] at hh_dvd_rt2
                exact ((ht_prime.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
              have hh_le : P.s * P.v ^ 2 ≤ r * c₁ ^ 2 :=
                Nat.le_of_dvd (Nat.mul_pos hr_prime.pos (pow_pos hc₁_pos 2)) hh_not
              have hlin : q ^ 2 * r * t ^ 2 * P.p < 2 * P.m ^ 2 := by
                have hpos : 0 < q ^ 2 * r * t ^ 2 :=
                  Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr_prime.pos) (pow_pos ht_prime.pos 2)
                calc
                  q ^ 2 * r * t ^ 2 * P.p < q ^ 2 * r * t ^ 2 * (P.p + 1) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                  _ = 2 * q ^ 2 * r * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
                  _ ≤ 2 * q ^ 2 * r * t ^ 2 * (r * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
                  _ = 2 * (q * r * t * c₁) ^ 2 := by ring
                  _ = 2 * P.m ^ 2 := by rw [← hm_fac1]
              have hq4p : q ^ 4 * P.p < 2 * P.m ^ 2 := by
                calc
                  q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
                  _ < (q ^ 2 * P.p) * (r * t ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hq2_rt2
                        (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
                  _ = q ^ 2 * r * t ^ 2 * P.p := by ring
                  _ < 2 * P.m ^ 2 := hlin
              have h2p4 : 2 * P.p ^ 4 < 9 * n := by
                have h2p3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 := by
                  have hmul : 2 * (2 * P.p ^ 3) < 2 * (9 * P.m ^ 2) := by
                    calc
                      2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
                      _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
                      _ = 9 * (q ^ 4 * P.p) := by ring
                      _ < 9 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
                      _ = 2 * (9 * P.m ^ 2) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                calc
                  2 * P.p ^ 4 = (2 * P.p ^ 3) * P.p := by ring
                  _ < (9 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p3 P.hp_prime.pos
                  _ = 9 * (P.p * P.m ^ 2) := by ring
                  _ = 9 * n := by rw [← hn1]
              exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
                (rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) h2p4)).2
    · -- Depth 0, ¬(r ∣ h) => P.p^4 < 3 * n => rad^8 < n^5 => rad^62 < n^39
      have hh_nor : P.s * P.v ^ 2 ∣ c₀ ^ 2 :=
        ((hr_prime.coprime_iff_not_dvd.mpr hr_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_dvd_rc
      have hh_le : P.s * P.v ^ 2 ≤ c₀ ^ 2 := Nat.le_of_dvd (pow_pos hc₀_pos 2) hh_nor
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
      have hp4 : 1 * P.p ^ 4 < 3 * n := by
        have hp3 : P.p ^ 3 < 3 * P.m ^ 2 := by
          have hmul : 4 * P.p ^ 3 < 4 * (3 * P.m ^ 2) := by
            calc
              4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 3 * (3 * q ^ 4 * P.p) := by ring
              _ < 3 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3q4p (by decide)
              _ = 4 * (3 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (3 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 3 * (P.p * P.m ^ 2) := by ring
          _ = 3 * n := by rw [← hn1]
      exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
        (rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4)).2

private theorem q_dvd_h_imp_p_pow4_lt_n_rrt {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : P.p ^ 4 < n := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rrt hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_rrt hq_prime, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k := le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos)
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
  exfalso
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh
    omega
  omega

/-- **[Bloc 3 — `T7` (Théorème phare inconditionnel, 100 % `ℕ`)]** :
Tout nombre parfait impair vérifie **`(radical n) ^ 62 < n ^ 39`**
(soit `rad(n) < n ^ (39 / 62) ≈ n ^ 0.629032`, amélioration inconditionnelle de la borne
`rad(n) ^ 14 < n ^ 9` de Klurman 2016). -/
theorem odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 62 < n ^ 39 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_ge : 19538715893697 ≤ n := n_ge_19538715893697_rrt hodd hperf
  have hn1_gt : 1 < n := by omega
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hm_pos : 0 < P.m := m_pos_rrt P
    obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt P hα1
    have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt hodd hperf P
    obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
      alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have he_ge1 : 1 ≤ P.m.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases he2 : 2 ≤ P.m.factorization q
    · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
        (odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt (Or.inl he2))).2
    · have he1 : P.m.factorization q = 1 := by omega
      by_cases hqh : q ∣ P.s * P.v ^ 2
      · have hp4 : 1 * P.p ^ 4 < 1 * n := by
          simpa only [one_mul] using q_dvd_h_imp_p_pow4_lt_n_rrt hodd P hα1 hq_mem he1 hp_dvd_σq hqh
        exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
          (rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt hperf.2 h225 (by norm_num) hp4)).2
      · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
        have hq2_dvd_d : q ^ 2 ∣ P.index :=
          ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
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
        rcases prime_sq_dvd_finset_prod_rrt (P.m.primeFactors.erase q)
            (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_rest with
          ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
        · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
          have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
          have hf_ge1 : 1 ≤ P.m.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
          by_cases hf2 : 2 ≤ P.m.factorization r
          · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
              (odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
                (Or.inr ⟨he1, r, hr_mem, hr_neq, hf2, dvd_trans (dvd_pow_self q (by decide)) hq2_r⟩))).2
          · exact odd_perfect_radical_sixty_two_of_case_C1 n hodd hperf P hα1 hq_mem he1 hp_dvd_σq
              h2p_lt hqh hr_mem hr_neq (by omega) hq2_r
        · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
          have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
          have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
          have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
          have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
          have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
          have hf₁_ge1 : 1 ≤ P.m.factorization r₁ :=
            (hr₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₁_mem)
          have hf₂_ge1 : 1 ≤ P.m.factorization r₂ :=
            (hr₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₂_mem)
          by_cases hf₁2 : 2 ≤ P.m.factorization r₁
          · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
              (odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
                (Or.inr ⟨he1, r₁, hr₁_mem, hr₁_neq, hf₁2, hq_r₁⟩))).2
          · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
            · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
                (odd_perfect_radical_five_eighths_of_branch_H n hodd hperf P hα1 hq_mem h2p_lt
                  (Or.inr ⟨he1, r₂, hr₂_mem, hr₂_neq, hf₂2, hq_r₂⟩))).2
            · have hf₁1 : P.m.factorization r₁ = 1 := by omega
              have hf₂1 : P.m.factorization r₂ = 1 := by omega
              have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
                rwa [hf₁1, mul_one, sigma_one_prime_sq_rrt hr₁_prime] at hq_r₁
              have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
                rwa [hf₂1, mul_one, sigma_one_prime_sq_rrt hr₂_prime] at hq_r₂
              rcases lt_or_gt_of_ne hne12 with hlt | hgt
              · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
                  (odd_perfect_radical_five_eighths_of_case_C2 n hodd hperf P hα1 hq_mem he1
                    hp_dvd_σq h2p_lt hqh hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2)).2
              · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
                  (odd_perfect_radical_five_eighths_of_case_C2 n hodd hperf P hα1 hq_mem he1
                    hp_dvd_σq h2p_lt hqh hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1)).2
  · exact (rad_pow30_and_62_of_rad8_rrt hn1_gt
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).2.2.2).2

/-- **[Bloc 3 — `T6` (Corollaire profondeur 1, 100 % `ℕ`)]** :
Tout nombre parfait impair vérifie `(radical n) ^ 30 < n ^ 19` (`19 / 30 ≈ 0.633333`). -/
theorem odd_perfect_radical_pow_thirty_lt_pow_nineteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 30 < n ^ 19 :=
  rad_pow30_of_rad62_rrt (by have := n_ge_19538715893697_rrt hodd hperf; omega)
    (odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine n hodd hperf)

/-- **[Bloc 3 — `T8` (Extension à tous les nombres parfaits, pairs et impairs)]** :
1. Tout nombre parfait `n` vérifie `(radical n) ^ 62 < 2 ^ 62 * n ^ 39` ;
2. Tout nombre parfait pair d'Euclide–Euler `n = 2 ^ (k - 1) * (2 ^ k - 1)` avec `7 ≤ k` et
   `2 ^ k - 1` premier vérifie sans constante `(radical n) ^ 62 < n ^ 39`. -/
theorem perfect_radical_pow_sixty_two_lt_all_perfect :
    (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 62 < 2 ^ 62 * n ^ 39) ∧
    (∀ k : ℕ, 7 ≤ k → Nat.Prime (2 ^ k - 1) →
      (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 62 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 39) := by
  constructor
  · intro n hperf
    rcases Nat.even_or_odd n with hev | hod
    · by_cases h15 : 15 ≤ n
      · have hrad2 : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
        have h31 := Nat.pow_lt_pow_left hrad2 (by decide : 31 ≠ 0)
        have h2_31 : 2 ^ 31 ≤ n ^ 8 :=
          le_trans (by norm_num : 2 ^ 31 ≤ 15 ^ 8) (Nat.pow_le_pow_left h15 8)
        calc
          (radical n) ^ 62 = ((radical n) ^ 2) ^ 31 := by ring
          _ < (8 * n) ^ 31 := h31
          _ = 2 ^ 62 * (2 ^ 31 * n ^ 31) := by ring
          _ ≤ 2 ^ 62 * (n ^ 8 * n ^ 31) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2_31)
          _ = 2 ^ 62 * n ^ 39 := by ring
      · have hpos : 0 < n := hperf.2
        have hlt15 : n < 15 := by omega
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
        have h623 : 6 ^ 23 < 2 ^ 62 := by norm_num
        calc
          6 ^ 62 = 6 ^ 23 * 6 ^ 39 := by ring
          _ < 2 ^ 62 * 6 ^ 39 := Nat.mul_lt_mul_of_pos_right h623 (by positivity)
    · have h62 := odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine n hod hperf
      exact lt_of_lt_of_le h62 (Nat.le_mul_of_pos_left _ (by positivity))
  · intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_gt2 : 2 < M := by
      have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      dsimp only [M]; omega
    have hM_ne2 : M ≠ 2 := by omega
    have hcop : Nat.Coprime (2 ^ (k - 1)) M :=
      ((Nat.coprime_primes Nat.prime_two hM_prime).mpr hM_ne2.symm).pow_left (k - 1)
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
    have hM23 : M ^ 23 < 2 ^ (23 * k) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 23 ≠ 0)
      rwa [← pow_mul, mul_comm k 23] at h
    have hexp_le : 62 + 23 * k ≤ 39 * (k - 1) := by omega
    calc
      (2 * M) ^ 62 = (2 ^ 62 * M ^ 23) * M ^ 39 := by ring
      _ < (2 ^ 62 * 2 ^ (23 * k)) * M ^ 39 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM23 (by positivity))
            (pow_pos hM_prime.pos 39)
      _ = 2 ^ (62 + 23 * k) * M ^ 39 := by rw [← pow_add]
      _ ≤ 2 ^ (39 * (k - 1)) * M ^ 39 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ (k - 1) * M) ^ 39 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 39]

/-- **[Bloc 3 — `T9` (Filtre anti-*spoof* symbolique `O(1)` sur `descartesSpoof`)]** :
Certifie par preuves factorisées (`a = 3003`, `b = 22021`, `7 * a < b`, zéro expansion géante)
que le produit des bases formelles `spoofFormalBaseProduct descartesSpoof` **viole** strictement
les bornes `19 / 30`, `39 / 62`, `2 ^ 62 * n ^ 39`, `5 / 8`, `81 * n ^ 5`, `15 ^ 5 * rad ^ 5`,
`225 ^ 6 * rad ^ 12` et `968877 * rad ^ 2 ≤ n`, alors que le vrai `radical (spoofValue descartesSpoof).natAbs`
les satisfait. -/
theorem descartesSpoof_radical_regime_tight_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (N ^ 19 < F ^ 30 ∧ 2 ^ 30 * N ^ 19 < F ^ 30) ∧
    (N ^ 39 < F ^ 62 ∧ 2 ^ 62 * N ^ 39 < F ^ 62) ∧
    (N ^ 5 < F ^ 8 ∧ 81 * N ^ 5 < 8 * F ^ 8) ∧
    (N ^ 3 < 15 ^ 5 * F ^ 5 ∧ N ^ 7 < 225 ^ 6 * F ^ 12 ∧ N < 968877 * F ^ 2) ∧
    (radical N = 3480477 ∧ (radical N) ^ 8 < N ^ 5 ∧ (radical N) ^ 62 < N ^ 39) := by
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
  -- Helper: if cR ≤ cL * 7 ^ (A - B) and B ≤ A ≤ 2 * B ≤ 3 * B ... actually 2 * B - A ≤ A - B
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
  have h19_30 : N ^ 19 < F ^ 30 := by
    simpa only [one_mul] using hviol_core 30 19 1 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h19_30_2 : 2 ^ 30 * N ^ 19 < F ^ 30 := by
    simpa only [one_mul] using hviol_core 30 19 1 (2 ^ 30) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h39_62 : N ^ 39 < F ^ 62 := by
    simpa only [one_mul] using hviol_core 62 39 1 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h39_62_2 : 2 ^ 62 * N ^ 39 < F ^ 62 := by
    simpa only [one_mul] using hviol_core 62 39 1 (2 ^ 62) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h5_8 : N ^ 5 < F ^ 8 := by
    simpa only [one_mul] using hviol_core 8 5 1 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h5_8_81 : 81 * N ^ 5 < 8 * F ^ 8 :=
    hviol_core 8 5 8 81 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h3_5 : N ^ 3 < 15 ^ 5 * F ^ 5 := by
    simpa only [one_mul] using hviol_core 5 3 (15 ^ 5) 1 (by positivity) (by decide) (by decide) (by decide) (by norm_num)
  have h7_12 : N ^ 7 < 225 ^ 6 * F ^ 12 := by
    simpa only [one_mul] using hviol_core 12 7 (225 ^ 6) 1 (by positivity) (by decide) (by decide) (by decide) (by norm_num)
  have h968877 : N < 968877 * F ^ 2 := by
    rw [hN, hF]; dsimp only [a, b]; norm_num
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
        35 ^ 8 * 10 ^ (5 * 8) < (19 ^ 5 * 10 ^ 10) * 10 ^ 40 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 19 ^ 5 * 10 ^ (10 * 5) := by ring
    have hR : (19 * 10 ^ 10) ^ 5 < 198585576189 ^ 5 := Nat.pow_lt_pow_left (by decide) (by decide)
    exact lt_trans (lt_trans hL hM) hR
  have htrue62 : (radical N) ^ 62 < N ^ 39 :=
    (rad_pow30_and_62_of_rad8_rrt (by rw [hN]; dsimp only [a, b]; norm_num) htrue8).2
  exact ⟨⟨h19_30, h19_30_2⟩, ⟨h39_62, h39_62_2⟩, ⟨h5_8, h5_8_81⟩, ⟨h3_5, h7_12, h968877⟩,
    ⟨hradN, htrue8, htrue62⟩⟩

end Strategy.Proofs
