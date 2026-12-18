module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.OmegaSixComplete
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C profond (`α = 1`, strate `ω(d) = 2`) — Collapse, kills S3/S4, survivants S1/S2 & *abc* (`T8`)

Formalisation intégrale en Lean 4 (`0` trou, `0` primitive non standard, `0` instance) :

## Auxiliaires privés (`_lc2`)
- Positivité/parité (`m_pos_lc2`, `index_pos_lc2`, `index_odd_lc2`, `v_odd_lc2`, `s_pos_lc2`,
  `u_pos_lc2`, `v_pos_lc2`) ;
- `not_dvd_pow_add_one_of_eq_sigma_even_lc2` (`Int.ModEq`, zéro import `ZMod`) ;
- `prime_of_sigma_prime_pow_prime_lc2` ;
- `a2_eq_two_mul_e0_lc2` ;
- `omega_n_eq_three_add_omega_v_lc2`, `card_v_primes_sigma_eq_q1_pow_lc2`,
  `sigma_even_strictMono_base_lc2`, `odd_primes_le_88_card_lc2` ;
- `three_lt_K_one_twentyfourth_lc2`, `two_mul_add_one_le_seven_mul_pow_two_lc2`,
  `exists_effective_abc_of_abc_lc2`.

## Bloc 1 — LTE exact & effondrement structurel de `α = 1 ∧ ω(d) = 2`
- `factorization_sigma_prime_pow_eq_of_mod_one` ;
- `alpha_one_omega_two_generator_collapse`.

## Bloc 2 — Élimination inconditionnelle S3/S4 & survivants hyper-rigides S1/S2
- `alpha_one_omega_two_kill_s3_s4` ;
- `alpha_one_omega_two_survivor_s1_structure` ;
- `alpha_one_omega_two_survivor_s2_structure`.

## Bloc 3 — *abc* à `ε = 1 / 24`, `IsLockCOmegaTwoSurvivorS1S2` & dichotomie `rad(d) < M₀ ^ 9`
- `IsLockCOmegaTwoSurvivorS1S2` (`@[expose]`) ;
- `nagell_ljunggren_sigma_abc_bound` ;
- `omega_two_branch2b_ge_three_abc_bound` ;
- `alpha_one_omega_two_radical_bound_or_s1_s2`.

## Bloc 4 — Finitude 4-variantes, réduction anti-`IMP-12` & filtre anti-*spoof*
- `alpha_one_omega_two_non_s1_s2_finite_of_abc` ;
- `no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep` ;
- `descartesSpoof_lock_c_omega_two_deep_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Auxiliaires privés (`_lc2`) -/

private theorem m_pos_lc2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem s_pos_lc2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.s :=
  P.hs_pos

private theorem u_pos_lc2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.u :=
  P.hu_pos

private theorem v_pos_lc2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.v :=
  P.hv_pos

private theorem odd_of_dvd_odd_lc2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_lc2 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lc2 hodd hd_dvd_n

private theorem m_odd_lc2 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  exact odd_of_dvd_odd_lc2 hodd hm_dvd_n

private theorem v_odd_lc2 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  apply odd_of_dvd_odd_lc2 (m_odd_lc2 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.u, by ring⟩

private theorem sigma_prime_pow_pos_lc2 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc2 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_one_sq_eq_prod_primeFactors_lc2 {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ q ∈ M.primeFactors, σ 1 (q ^ (2 * M.factorization q)) := by
  have hM_prod : M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := by
    rw [← Nat.support_factorization M]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  have hM2_prod : M ^ 2 = ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) := by
    conv_lhs => rw [hM_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hpair : (M.primeFactors : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime fun q ↦ q ^ (2 * M.factorization q)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
      (Nat.prime_of_mem_primeFactors hq₂)).mpr hne).pow _ _
  rw [hM2_prod, isMultiplicative_sigma.map_prod _ _ hpair]

private theorem not_dvd_pow_add_one_of_eq_sigma_even_lc2
    {q₁ q₀ e₁ : ℕ} (hq₁ : q₁.Prime) (hq₀ : q₀.Prime) (hq₀_odd : Odd q₀)
    (hσ : q₀ = σ 1 (q₁ ^ (2 * e₁))) (b : ℕ) : ¬ (q₀ ∣ q₁ ^ b + 1) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  have hq₁_pow_mod : ((q₁ : ℤ) ^ (2 * e₁ + 1)) ≡ 1 [ZMOD (q₀ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((q₁ : ℤ) - 1), ?_⟩
    have hcast : ((1 + (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) : ℕ) : ℤ) =
        ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℤ) := congrArg Nat.cast hgeom
    rw [← hσ] at hcast
    push_cast [hq₁.one_le] at hcast
    linarith
  have hq₁_b_mod : ((q₁ : ℤ) ^ b) ≡ (-1 : ℤ) [ZMOD (q₀ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨-(t : ℤ), ?_⟩
    have hcast : ((q₁ ^ b + 1 : ℕ) : ℤ) = ((q₀ * t : ℕ) : ℤ) := congrArg Nat.cast ht
    push_cast at hcast
    linarith
  have h1_mod : (((q₁ : ℤ) ^ (2 * e₁ + 1)) ^ b) ≡ 1 [ZMOD (q₀ : ℤ)] := by
    simpa only [one_pow] using hq₁_pow_mod.pow b
  have hneg1_mod : (((q₁ : ℤ) ^ b) ^ (2 * e₁ + 1)) ≡ (-1 : ℤ) [ZMOD (q₀ : ℤ)] := by
    have hpow := hq₁_b_mod.pow (2 * e₁ + 1)
    have hodd_neg : (-1 : ℤ) ^ (2 * e₁ + 1) = -1 := Odd.neg_one_pow ⟨e₁, rfl⟩
    rwa [hodd_neg] at hpow
  have hpow_comm : ((q₁ : ℤ) ^ (2 * e₁ + 1)) ^ b = ((q₁ : ℤ) ^ b) ^ (2 * e₁ + 1) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hcongr : (1 : ℤ) ≡ (-1 : ℤ) [ZMOD (q₀ : ℤ)] :=
    h1_mod.symm.trans (hpow_comm ▸ hneg1_mod)
  have hdvd2 : (q₀ : ℤ) ∣ 2 := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
    exact ⟨-k, by linarith⟩
  have hq₀_dvd2 : q₀ ∣ 2 := Int.natCast_dvd.mp hdvd2
  have hle2 : q₀ ≤ 2 := Nat.le_of_dvd (by decide) hq₀_dvd2
  have h3 : 3 ≤ q₀ := by have := hq₀.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  omega

private theorem prime_of_sigma_prime_pow_prime_lc2
    {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) (hσp : (σ 1 (r ^ (2 * e))).Prime) :
    (2 * e + 1).Prime := by
  by_contra hnp
  set d : ℕ := (2 * e + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ 2 * e + 1 := Nat.minFac_dvd (2 * e + 1)
  have hd_ne : d ≠ 2 * e + 1 := fun heq ↦ hnp (heq ▸ hd_prime)
  have hd_le : d ≤ 2 * e + 1 := Nat.le_of_dvd (by omega) hd_dvd
  have hd_lt : d < 2 * e + 1 := lt_of_le_of_ne hd_le hd_ne
  have hd_ge2 : 2 ≤ d := hd_prime.two_le
  have hdvd_σ : σ 1 (r ^ (d - 1)) ∣ σ 1 (r ^ (2 * e)) := by
    apply Int.natCast_dvd_natCast.mp
    rw [cyclotomic_sigma_factorization r (d - 1) hr, cyclotomic_sigma_factorization r (2 * e) hr]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    have hsucc : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    rw [hsucc]
    exact Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (by omega) hd_dvd)
  have h1_lt_σd : 1 < σ 1 (r ^ (d - 1)) := by
    have hlt := prime_pow_lt_sigma_lc2 hr (by omega : 1 ≤ d - 1)
    have h1 : 1 ≤ r ^ (d - 1) := Nat.one_le_pow (d - 1) r hr.pos
    omega
  have hσd_lt : σ 1 (r ^ (d - 1)) < σ 1 (r ^ (2 * e)) := by
    rw [sigma_one_prime_pow hr, sigma_one_prime_pow hr]
    refine Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.not.mpr (by omega))
      (pow_pos hr.pos (2 * e)) (fun i _ _ ↦ Nat.zero_le _)
  rcases hσp.eq_one_or_self_of_dvd _ hdvd_σ with h1 | heq
  · omega
  · omega

private theorem a2_eq_two_mul_e0_lc2 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀.Prime) (hns : ¬ (q₀ ∣ P.s)) (hnv : ¬ (q₀ ∣ P.v)) :
    P.index.factorization q₀ = 2 * P.m.factorization q₀ := by
  have hs_z : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hns
  have hv_z : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hnv
  have hm_eq : P.m.factorization q₀ = P.u.factorization q₀ := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne',
      add_apply, Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply,
      hs_z, hv_z, zero_add, add_zero]
  have hd_eq : P.index.factorization q₀ = 2 * P.u.factorization q₀ := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, hs_z, zero_add]
  have _ := hq₀.pos
  rw [hd_eq, hm_eq]

private theorem omega_n_eq_three_add_omega_v_lc2
    {n q₁ q₀ : ℕ} (P : OddPerfectParams n) (hs1 : P.s = 1)
    (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hnv1 : ¬ (q₁ ∣ P.v)) (hnv0 : ¬ (q₀ ∣ P.v)) :
    omega n = 3 + omega P.v ∧
    ∀ r ∈ P.v.primeFactors, r ≠ q₁ ∧ r ≠ q₀ ∧ r ≠ P.p := by
  have hm_pos := m_pos_lc2 P
  have hu_pf : P.u.primeFactors = {q₁, q₀} := by
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    rwa [hd_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hpf
  have hcop_uv : Nat.Coprime P.u P.v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set g := P.u.gcd P.v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P.v P.hu_pos
    have hmin_prime : g.minFac.Prime := Nat.minFac_prime hne1
    have hmin_dvd : g.minFac ∣ g := Nat.minFac_dvd g
    have hmin_u : g.minFac ∈ P.u.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin_prime, dvd_trans hmin_dvd (Nat.gcd_dvd_left P.u P.v), P.hu_pos.ne'⟩
    have hmin_v : g.minFac ∣ P.v := dvd_trans hmin_dvd (Nat.gcd_dvd_right P.u P.v)
    rw [hu_pf, Finset.mem_insert, Finset.mem_singleton] at hmin_u
    rcases hmin_u with heq | heq
    · exact hnv1 (heq ▸ hmin_v)
    · exact hnv0 (heq ▸ hmin_v)
  have hm_eq : P.m = P.u * P.v := by
    dsimp only [OddPerfectParams.m]; rw [hs1, one_mul]
  have hm_pf : P.m.primeFactors = insert q₁ (insert q₀ P.v.primeFactors) := by
    rw [hm_eq, Nat.primeFactors_mul P.hu_pos.ne' P.hv_pos.ne', hu_pf,
      Finset.insert_union, Finset.singleton_union]
  have hq₁_notin_v : q₁ ∉ P.v.primeFactors := fun h ↦ hnv1 (Nat.dvd_of_mem_primeFactors h)
  have hq₀_notin_v : q₀ ∉ P.v.primeFactors := fun h ↦ hnv0 (Nat.dvd_of_mem_primeFactors h)
  have hq₀_notin : q₀ ∉ P.v.primeFactors := hq₀_notin_v
  have hq₁_notin : q₁ ∉ insert q₀ P.v.primeFactors := by
    simp only [Finset.mem_insert]
    rintro (rfl | hv)
    · omega
    · exact hq₁_notin_v hv
  have hω_m : omega P.m = 2 + omega P.v := by
    unfold omega
    rw [hm_pf, Finset.card_insert_of_notMem hq₁_notin, Finset.card_insert_of_notMem hq₀_notin]
    omega
  have hω_n : omega n = 3 + omega P.v := by
    rw [(omega_and_radical_eq_of_params n P).2.2.1, hω_m]
    omega
  refine ⟨hω_n, fun r hr ↦ ?_⟩
  have hr_dvd_v : r ∣ P.v := Nat.dvd_of_mem_primeFactors hr
  have hr_m : r ∈ P.m.primeFactors := by
    rw [hm_pf]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
  refine ⟨fun heq ↦ hnv1 (heq ▸ hr_dvd_v), fun heq ↦ hnv0 (heq ▸ hr_dvd_v), fun heq ↦ ?_⟩
  exact (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr_m)

private theorem card_v_primes_sigma_eq_q1_pow_lc2
    {n q₁ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hs1 : P.s = 1)
    (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1)
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (hnv1 : ¬ (q₁ ∣ P.v)) (hnv0 : ¬ (q₀ ∣ P.v))
    (hno3_or : ¬ (3 ∣ P.v) ∨ q₁ ≠ 11) :
    let e₁ := P.m.factorization q₁
    let a₂ := P.index.factorization q₀
    let S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
    (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r))) = q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1) ∧
    omega P.v ≤ S_v.card + (a₂ - 1) ∧
    S_v.card ≤ 2 * e₁ ∧
    ∀ r ∈ S_v, ∃ c : ℕ, Odd c ∧ 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c := by
  intro e₁ a₂ S_v
  have hm_pos := m_pos_lc2 P
  have hd_pos := index_pos_lc2 P
  have hm_odd := m_odd_lc2 hodd P
  have hcls := alpha_one_omega_index_eq_two_classification n hodd hperf P hα1
    (by unfold omega; rw [hpf, Finset.card_pair hlt.ne])
  have hp_lt : P.p < P.m := hcls.1.1
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  set m₀ := nonGeneratorPart P q₀
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_fact : ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q :=
    hm₀_spec.2.2.2.2.2.2.1
  have hd_eq_σm₀ : P.index = σ 1 (m₀ ^ 2) := hlg.1.2.1
  have hq₁_mem_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; exact Finset.mem_insert_self q₁ {q₀}
  have hq₀_mem_d : q₀ ∈ P.index.primeFactors := by
    rw [hpf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀)
  have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_mem_d
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem_d
  have hns1 : ¬ (q₁ ∣ P.s) := by rw [hs1]; exact hq₁_prime.not_dvd_one
  have hns0 : ¬ (q₀ ∣ P.s) := by rw [hs1]; exact hq₀_prime.not_dvd_one
  have ha₁_eq : P.index.factorization q₁ = 2 * e₁ := a2_eq_two_mul_e0_lc2 P hq₁_prime hns1 hnv1
  have ha₂_ge1 : 1 ≤ a₂ :=
    (hq₀_prime.dvd_iff_one_le_factorization hd_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem_d)
  have hd_fac : P.index = q₁ ^ (2 * e₁) * q₀ ^ a₂ := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hlt.ne, ha₁_eq]
  have hu_pf : P.u.primeFactors = {q₁, q₀} := by
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    rwa [hd_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hpf
  have hm_eq : P.m = P.u * P.v := by dsimp only [OddPerfectParams.m]; rw [hs1, one_mul]
  have hm_pf : P.m.primeFactors = insert q₁ (insert q₀ P.v.primeFactors) := by
    rw [hm_eq, Nat.primeFactors_mul P.hu_pos.ne' P.hv_pos.ne', hu_pf,
      Finset.insert_union, Finset.singleton_union]
  have hq₁_notin_v : q₁ ∉ P.v.primeFactors := fun h ↦ hnv1 (Nat.dvd_of_mem_primeFactors h)
  have hq₀_notin_v : q₀ ∉ P.v.primeFactors := fun h ↦ hnv0 (Nat.dvd_of_mem_primeFactors h)
  have hm₀_pf_v : m₀.primeFactors = insert q₁ P.v.primeFactors := by
    rw [hm₀_pf, hm_pf, Finset.erase_insert_of_ne hlt.ne, Finset.erase_insert hq₀_notin_v]
  have hσm₀_prod : σ 1 (m₀ ^ 2) =
      σ 1 (q₁ ^ (2 * e₁)) * ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_sq_eq_prod_primeFactors_lc2 hm₀_pos]
    have hcongr : ∏ r ∈ m₀.primeFactors, σ 1 (r ^ (2 * m₀.factorization r)) =
        ∏ r ∈ m₀.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hm₀_fact r hr]
    rw [hcongr, hm₀_pf_v, Finset.prod_insert hq₁_notin_v]
  have hprod_v :
      (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r))) = q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1) := by
    have hmul : q₀ * (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r))) =
        q₀ * (q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1)) := by
      calc
        q₀ * (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)))
          = σ 1 (q₁ ^ (2 * e₁)) * ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by rw [hc₁]
        _ = σ 1 (m₀ ^ 2) := hσm₀_prod.symm
        _ = P.index := hd_eq_σm₀.symm
        _ = q₁ ^ (2 * e₁) * q₀ ^ a₂ := hd_fac
        _ = q₁ ^ (2 * e₁) * (q₀ ^ (a₂ - 1) * q₀) := by
            rw [← pow_succ, Nat.sub_add_cancel ha₂_ge1]
        _ = q₀ * (q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1)) := by ring
    exact Nat.mul_left_cancel hq₀_prime.pos hmul
  set T_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  have hpart : T_v.card + S_v.card = P.v.primeFactors.card :=
    Finset.card_filter_add_card_filter_not
      (s := P.v.primeFactors) (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  have hT_dvd : q₀ ^ T_v.card ∣ ∏ r ∈ T_v, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have h1 : ∏ _r ∈ T_v, q₀ ∣ ∏ r ∈ T_v, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
    simpa only [Finset.prod_const] using h1
  have hT_sub_dvd : (∏ r ∈ T_v, σ 1 (r ^ (2 * P.m.factorization r))) ∣
      ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hs := Finset.filter_subset (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) P.v.primeFactors
    have := Finset.prod_sdiff (f := fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hs
    exact ⟨∏ r ∈ P.v.primeFactors \ T_v, σ 1 (r ^ (2 * P.m.factorization r)), by rw [← this, mul_comm]⟩
  have hT_dvd_pow : q₀ ^ T_v.card ∣ q₀ ^ (a₂ - 1) := by
    have hmul : q₀ ^ T_v.card ∣ q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1) :=
      hprod_v ▸ dvd_trans hT_dvd hT_sub_dvd
    have hcop : Nat.Coprime (q₀ ^ T_v.card) (q₁ ^ (2 * e₁)) :=
      ((Nat.coprime_primes hq₀_prime hq₁_prime).mpr hlt.ne.symm).pow _ _
    exact hcop.dvd_of_dvd_mul_left hmul
  have hT_le : T_v.card ≤ a₂ - 1 :=
    (Nat.pow_dvd_pow_iff_le_right hq₀_prime.one_lt).mp hT_dvd_pow
  have hω_v_le : omega P.v ≤ S_v.card + (a₂ - 1) := by
    change P.v.primeFactors.card ≤ S_v.card + (a₂ - 1)
    omega
  have hS_spec : ∀ r ∈ S_v, ∃ c : ℕ, Odd c ∧ 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c := by
    intro r hr_S
    rcases Finset.mem_filter.mp hr_S with ⟨hr_v, hndvd_q₀⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_v
    have hr_odd : Odd r := odd_of_dvd_odd_lc2 (v_odd_lc2 hodd P) (Nat.dvd_of_mem_primeFactors hr_v)
    have hr_m : r ∈ P.m.primeFactors := by
      rw [hm_pf]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr_v)
    have he_r : 1 ≤ P.m.factorization r :=
      (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    have hr_dvd_prod : σ 1 (r ^ (2 * P.m.factorization r)) ∣
        ∏ x ∈ P.v.primeFactors, σ 1 (x ^ (2 * P.m.factorization x)) :=
      Finset.dvd_prod_of_mem _ hr_v
    rw [hprod_v] at hr_dvd_prod
    have hcop_q₀ : Nat.Coprime (σ 1 (r ^ (2 * P.m.factorization r))) (q₀ ^ (a₂ - 1)) :=
      (hq₀_prime.coprime_iff_not_dvd.mpr hndvd_q₀).symm.pow_right (a₂ - 1)
    have hr_dvd_q₁ : σ 1 (r ^ (2 * P.m.factorization r)) ∣ q₁ ^ (2 * e₁) :=
      hcop_q₀.dvd_of_dvd_mul_right hr_dvd_prod
    obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hr_dvd_q₁
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at hc_eq
      have hlt_σ := prime_pow_lt_sigma_lc2 hr_prime (by omega : 1 ≤ 2 * P.m.factorization r)
      have h1 := Nat.one_le_pow (2 * P.m.factorization r) r hr_prime.pos
      omega
    have hc_odd : Odd c := by
      by_contra hc_even_not
      rcases Nat.not_odd_iff_even.mp hc_even_not with ⟨t, ht⟩
      have hsq : σ 1 (r ^ (2 * P.m.factorization r)) = (q₁ ^ t) ^ 2 := by
        rw [hc_eq, ht, show t + t = 2 * t by ring, mul_comm 2 t, pow_mul]
      by_cases hr5 : 5 ≤ r
      · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_prime hr5
          ⟨P.m.factorization r, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsq)
      · have hr3 : r = 3 := by
          have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        rw [hr3] at hsq hr_v he_r
        have h3_dvd : 3 ∣ P.v := Nat.dvd_of_mem_primeFactors hr_v
        rcases sq_sigma_three_pow_even_iff.mp hsq with ⟨he0, _⟩ | ⟨_, ht11⟩
        · omega
        · have ht_ge1 : 1 ≤ t := by
            by_contra ht0
            have htz : t = 0 := by omega
            rw [htz, pow_zero] at ht11
            omega
          have hq₁_dvd11 : q₁ ∣ 11 := ht11 ▸ dvd_pow_self q₁ (by omega)
          have hq₁_11 : q₁ = 11 :=
            (Nat.prime_dvd_prime_iff_eq hq₁_prime (by norm_num : Nat.Prime 11)).mp hq₁_dvd11
          rcases hno3_or with hno3 | hne11
          · exact hno3 h3_dvd
          · exact hne11 hq₁_11
    exact ⟨c, hc_odd, hc1, hc_eq⟩
  have hS_le : S_v.card ≤ 2 * e₁ := by
    have hS_dvd : q₁ ^ S_v.card ∣ ∏ r ∈ S_v, σ 1 (r ^ (2 * P.m.factorization r)) := by
      have h1 : ∏ _r ∈ S_v, q₁ ∣ ∏ r ∈ S_v, σ 1 (r ^ (2 * P.m.factorization r)) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ by
          obtain ⟨c, _, hc1, hc_eq⟩ := hS_spec r hr
          exact hc_eq ▸ dvd_pow_self q₁ (by omega)
      simpa only [Finset.prod_const] using h1
    have hS_sub_dvd : (∏ r ∈ S_v, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      have hs := Finset.filter_subset (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) P.v.primeFactors
      have := Finset.prod_sdiff (f := fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hs
      exact ⟨∏ r ∈ P.v.primeFactors \ S_v, σ 1 (r ^ (2 * P.m.factorization r)), by rw [← this, mul_comm]⟩
    have hS_dvd_pow : q₁ ^ S_v.card ∣ q₁ ^ (2 * e₁) := by
      have hmul : q₁ ^ S_v.card ∣ q₁ ^ (2 * e₁) * q₀ ^ (a₂ - 1) :=
        hprod_v ▸ dvd_trans hS_dvd hS_sub_dvd
      have hcop : Nat.Coprime (q₁ ^ S_v.card) (q₀ ^ (a₂ - 1)) :=
        ((Nat.coprime_primes hq₁_prime hq₀_prime).mpr hlt.ne).pow _ _
      exact hcop.dvd_of_dvd_mul_right hmul
    exact (Nat.pow_dvd_pow_iff_le_right hq₁_prime.one_lt).mp hS_dvd_pow
  exact ⟨hprod_v, hω_v_le, hS_le, hS_spec⟩

private theorem sigma_even_strictMono_base_lc2 {r₁ r₂ e : ℕ} (he : 1 ≤ e)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hlt : r₁ < r₂) :
    σ 1 (r₁ ^ (2 * e)) < σ 1 (r₂ ^ (2 * e)) := by
  rw [sigma_one_prime_pow hr₁, sigma_one_prime_pow hr₂]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  refine ⟨2 * e, Finset.mem_range.mpr (by omega), ?_⟩
  exact Nat.pow_lt_pow_left hlt (by omega)

private theorem odd_primes_le_88_card_lc2 :
    ((Finset.range 89).filter (fun p ↦ Odd p ∧ Nat.Prime p)).card = 22 := by
  decide

private theorem pair_eq_of_lt_lc2 {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset ℕ) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self c {d}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

/-! ### Bloc 1 — LTE exact & effondrement structurel de `α = 1 ∧ ω(d) = 2` -/

/-- **[Bloc 1 — Thm 1]** Lifting The Exponent (LTE) exact sur `σ 1 (q ^ (m - 1))` :
si `p` est premier impair, `q` est premier avec `p ∣ q - 1` et `1 ≤ m`, alors
`v_p(σ 1 (q ^ (m - 1))) = v_p(m)`. -/
theorem factorization_sigma_prime_pow_eq_of_mod_one
    {p q m : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime)
    (hmod : p ∣ q - 1) (hm : 1 ≤ m) :
    (σ 1 (q ^ (m - 1))).factorization p = m.factorization p := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (m - 1)
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hm_eq] at hgeom
  have hq2 : 2 ≤ q := hq.two_le
  have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq.pos
  have hmul_eq : (q - 1) * σ 1 (q ^ (m - 1)) = q ^ m - 1 := by omega
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hpq
    have h1 : p ∣ q - (q - 1) := Nat.dvd_sub hpq hmod
    have hsub1 : q - (q - 1) = 1 := by omega
    rw [hsub1] at h1
    exact hp.not_dvd_one h1
  have : Fact p.Prime := ⟨hp⟩
  have hmult := Nat.multiplicity_pow_sub_pow hp_odd hq.one_lt hmod hp_ndvd_q (by omega : m ≠ 0)
  rw [one_pow, Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp] at hmult
  have hfact_lhs : (q ^ m - 1).factorization p =
      (q - 1).factorization p + (σ 1 (q ^ (m - 1))).factorization p := by
    rw [← hmul_eq, Nat.factorization_mul (by omega : q - 1 ≠ 0)
      (sigma_prime_pow_pos_lc2 hq (m - 1)).ne', add_apply]
  omega

/-- **[Bloc 1 — Thm 2]** Effondrement structurel complet de la strate `P.α = 1 ∧ omega P.index = 2` :
- caractérisation des deux cas `q₀ = q₁` et `q₀ = q₂` ;
- sous `q₀ = q₂` : `g = q₁ ^ b`, `σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ c₁` avec `Odd c₁` (fermant le piège `c₁ = 2`) ;
- lemme universel `c₁ = 1` : `(2 * e₁ + 1).Prime`, `13 ≤ q₀`, `q₁ ∣ q₀ - 1`, `g ∣ 2 * e₀ + 1`,
  `¬ (q₀ ∣ g + 1)`, `¬ (q₀ ∣ P.s)`, `¬ (q₀ ∣ P.v)`, `P.s ∈ {1, q₁}`, `a₂ = 2 * e₀` et
  `Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ (2 * e₀ + 1))`. -/
theorem alpha_one_omega_two_generator_collapse
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    ∃ q₁ q₂ q₀ : ℕ,
      let e₁ := P.m.factorization q₁
      let e₂ := P.m.factorization q₂
      let e₀ := P.m.factorization q₀
      let g := eulerGeneratorCofactor P q₀
      q₁.Prime ∧ q₂.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ q₁ < q₂ ∧
      P.index.primeFactors = {q₁, q₂} ∧ radical P.index = q₁ * q₂ ∧
      q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * e₀)) ∧ (q₀ = q₁ ∨ q₀ = q₂) ∧
      (q₀ = q₁ →
        ∃ b : ℕ, σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b ∧ Odd b ∧ 3 ≤ b ∧
          b ≤ P.index.factorization q₁) ∧
      (q₀ = q₂ →
        (∃ b : ℕ, g = q₁ ^ b ∧ b ≤ P.index.factorization q₁) ∧
        ∃ c₁ : ℕ, σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ c₁ ∧ Odd c₁ ∧ 1 ≤ c₁ ∧
          c₁ ≤ P.index.factorization q₂ ∧
          (c₁ = 1 →
            q₀ = σ 1 (q₁ ^ (2 * e₁)) ∧ (2 * e₁ + 1).Prime ∧
            13 ≤ q₀ ∧ q₁ ∣ q₀ - 1 ∧ g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 ∧
            ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
            (P.s = 1 ∨ P.s = q₁) ∧ P.index.factorization q₀ = 2 * e₀ ∧
            Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ (2 * e₀ + 1)))) := by
  have hm_pos := m_pos_lc2 P
  have hd_pos := index_pos_lc2 P
  have hcls := alpha_one_omega_index_eq_two_classification n hodd hperf P hα1 hω2
  have htight := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
  obtain ⟨q₁, q₂, hq_info, q₀, hq₀_mem, hp_dvd, hq₀_cases, _, _, _, _, _, _, hs_disj,
    _, _, _, _, _⟩ := hcls.2
  obtain ⟨hq₁_prime, hq₂_prime, hq₁_odd, hq₂_odd, hq₁_lt_q₂, hq₁_ge3, hq₂_ge7, _, _, hpf_d,
    hrad_d, hd_fac, _, _⟩ := hq_info
  obtain ⟨q₁', q₂', hpf_t, hq₁'_lt_q₂', _, q₀', hq₀'_mem, hp_dvd', hq₀'_eq1, _, hq1_3_t, hq1_5_t, _⟩ :=
    htight.2
  obtain ⟨hq₁'_eq, hq₂'_eq⟩ := pair_eq_of_lt_lc2 hq₁'_lt_q₂' hq₁_lt_q₂ (hpf_t.symm.trans hpf_d)
  rw [hq₁'_eq, hq₂'_eq] at hq₀'_eq1 hq1_3_t hq1_5_t
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀'_eq : q₀' = q₀ := (huniq q₀' hq₀'_mem hp_dvd').trans (huniq q₀ hq₀_mem hp_dvd).symm
  have hq₀_eq1_t : q₀ = q₁ →
      ∃ b : ℕ, σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b ∧ Odd b ∧ 3 ≤ b ∧
        b ≤ P.index.factorization q₁ := by
    intro hq01
    rw [← hq₀'_eq] at hq01
    exact (hq₀'_eq1 hq01).2.2.2.1
  have hq₁_mem_m : q₁ ∈ P.m.primeFactors := by
    have hq₁_mem_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂}
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hq₁_prime, hq₁_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_mem_d) hd_dvd_m2),
        hm_pos.ne'⟩
  have he₁_ge1 : 1 ≤ P.m.factorization q₁ :=
    (hq₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₁_mem_m)
  have hq₀_eq2_imp : q₀ = q₂ →
      (∃ b : ℕ, eulerGeneratorCofactor P q₀ = q₁ ^ b ∧ b ≤ P.index.factorization q₁) ∧
      ∃ c₁ : ℕ, σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₂ ^ c₁ ∧ Odd c₁ ∧ 1 ≤ c₁ ∧
        c₁ ≤ P.index.factorization q₂ ∧
        (c₁ = 1 →
          q₀ = σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧ (2 * P.m.factorization q₁ + 1).Prime ∧
          13 ≤ q₀ ∧ q₁ ∣ q₀ - 1 ∧ eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 ∧
          eulerGeneratorCofactor P q₀ ≤ 2 * P.m.factorization q₀ + 1 ∧
          ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
          (P.s = 1 ∨ P.s = q₁) ∧ P.index.factorization q₀ = 2 * P.m.factorization q₀ ∧
          Nat.Coprime (eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1)
            (q₀ ^ (2 * P.m.factorization q₀ + 1))) := by
    intro hq02
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
    have hg_cop : Nat.Coprime (eulerGeneratorCofactor P q₀) q₀ := hstruct.2.2.2.1
    have hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index := hstruct.2.2.2.2.2.1
    have hg_dvd_q1 : eulerGeneratorCofactor P q₀ ∣ q₁ ^ P.index.factorization q₁ := by
      have hg_cop_q2 : Nat.Coprime (eulerGeneratorCofactor P q₀) q₂ := by
        rw [← hq02]
        exact hg_cop
      have hg_cop2 : Nat.Coprime (eulerGeneratorCofactor P q₀) (q₂ ^ P.index.factorization q₂) :=
        hg_cop_q2.pow_right _
      rw [hd_fac] at hg_dvd_d
      exact hg_cop2.dvd_of_dvd_mul_right hg_dvd_d
    obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hg_dvd_q1
    have hq₁_ndvd : ¬ (P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))) := fun h ↦
      hq₁_lt_q₂.ne (((huniq q₁ hq₁_mem_m h).trans (huniq q₀ hq₀_mem hp_dvd).symm).trans hq02)
    have hσ_dvd_d : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∣ P.index :=
      ((radical_sigma_component_dvd_index n P q₁ hq₁_mem_m).2 hq₁_ndvd).1
    have hcop1 : Nat.Coprime (σ 1 (q₁ ^ (2 * P.m.factorization q₁))) (q₁ ^ P.index.factorization q₁) :=
      ((coprime_prime_sigma_one_prime_pow hq₁_prime (2 * P.m.factorization q₁)).symm).pow_right _
    have hσ_dvd_q2 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∣ q₂ ^ P.index.factorization q₂ := by
      rw [hd_fac] at hσ_dvd_d
      exact hcop1.dvd_of_dvd_mul_left hσ_dvd_d
    obtain ⟨c₁, hc₁_le, hc₁_eq⟩ := (Nat.dvd_prime_pow hq₂_prime).mp hσ_dvd_q2
    have hc₁_ge1 : 1 ≤ c₁ := by
      by_contra hlt1
      have hc0 : c₁ = 0 := by omega
      rw [hc0, pow_zero] at hc₁_eq
      have hlt_σ := prime_pow_lt_sigma_lc2 hq₁_prime (by omega : 1 ≤ 2 * P.m.factorization q₁)
      have h1 := Nat.one_le_pow (2 * P.m.factorization q₁) q₁ hq₁_prime.pos
      omega
    have hc₁_odd : Odd c₁ := by
      by_contra hc_not
      rcases Nat.not_odd_iff_even.mp hc_not with ⟨t, ht⟩
      have hsq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = (q₂ ^ t) ^ 2 := by
        rw [hc₁_eq, ht, show t + t = 2 * t by ring, mul_comm 2 t, pow_mul]
      by_cases hq1_5 : 5 ≤ q₁
      · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq₁_prime hq1_5
          ⟨P.m.factorization q₁, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsq)
      · have hq1_3 : q₁ = 3 := by
          have := hq₁_prime.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
        rw [hq1_3] at hsq
        rcases sq_sigma_three_pow_even_iff.mp hsq with ⟨he0, _⟩ | ⟨_, ht11⟩
        · rw [hq1_3] at he₁_ge1; omega
        · have ht_ge1 : 1 ≤ t := by
            by_contra ht0
            have htz : t = 0 := by omega
            rw [htz, pow_zero] at ht11
            omega
          have hq₂_dvd11 : q₂ ∣ 11 := ht11 ▸ dvd_pow_self q₂ (by omega)
          have hq₂_11 : q₂ = 11 :=
            (Nat.prime_dvd_prime_iff_eq hq₂_prime (by norm_num : Nat.Prime 11)).mp hq₂_dvd11
          exact (hq1_3_t hq1_3).2.1 hq₂_11
    refine ⟨⟨b, hb_eq, hb_le⟩, c₁, hc₁_eq, hc₁_odd, hc₁_ge1, hc₁_le, fun hc1 ↦ ?_⟩
    have hq₀_eq_σ : q₀ = σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := by
      rw [hq02, hc₁_eq, hc1, pow_one]
    have hq₀_prime : q₀.Prime := hq02 ▸ hq₂_prime
    have hq₀_odd : Odd q₀ := hq02 ▸ hq₂_odd
    have h2e1_prime : (2 * P.m.factorization q₁ + 1).Prime :=
      prime_of_sigma_prime_pow_prime_lc2 hq₁_prime he₁_ge1 (hq₀_eq_σ ▸ hq₀_prime)
    have hq₀_ge13 : 13 ≤ q₀ := by
      rw [hq02]
      by_cases hq1_3 : q₁ = 3
      · exact (hq1_3_t hq1_3).2.2.2.2.2.2.1
      · by_cases hq1_5 : q₁ = 5
        · exact le_trans (by decide : 13 ≤ 31) (hq1_5_t hq1_5).1
        · have h7 : 7 ≤ q₁ := by
            have := hq₁_prime.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
          have hpow7 : 49 ≤ q₁ ^ (2 * P.m.factorization q₁) := by
            calc 49 = 7 ^ 2 := by decide
              _ ≤ q₁ ^ 2 := Nat.pow_le_pow_left h7 2
              _ ≤ q₁ ^ (2 * P.m.factorization q₁) := Nat.pow_le_pow_right hq₁_prime.pos (by omega)
          have hσ_lt := prime_pow_lt_sigma_lc2 hq₁_prime (by omega : 1 ≤ 2 * P.m.factorization q₁)
          rw [← hq₀_eq_σ] at hσ_lt
          omega
    have hq₁_dvd_q₀_sub : q₁ ∣ q₀ - 1 := by
      rw [hq₀_eq_σ, sigma_one_prime_pow hq₁_prime, Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [pow_succ]
      exact dvd_mul_left q₁ _
    have hfac_eq := factorization_sigma_prime_pow_eq_of_mod_one hq₁_prime hq₁_odd hq₀_prime
      hq₁_dvd_q₀_sub (by omega : 1 ≤ 2 * P.m.factorization q₀ + 1)
    rw [Nat.add_sub_cancel] at hfac_eq
    have hb_le_e₀ : b ≤ (2 * P.m.factorization q₀ + 1).factorization q₁ := by
      have hpg : P.p * eulerGeneratorCofactor P q₀ = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        hstruct.2.1
      have hg_dvd_σ : eulerGeneratorCofactor P q₀ ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        ⟨P.p, by rw [← hpg, mul_comm]⟩
      have hpow_dvd : q₁ ^ b ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hb_eq ▸ hg_dvd_σ
      have hle := (hq₁_prime.pow_dvd_iff_le_factorization
        (sigma_prime_pow_pos_lc2 hq₀_prime _).ne').mp hpow_dvd
      rwa [hfac_eq] at hle
    have hg_dvd_2e01 : eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 := by
      rw [hb_eq]
      exact (hq₁_prime.pow_dvd_iff_le_factorization (by omega)).mpr hb_le_e₀
    have hg_le_2e01 : eulerGeneratorCofactor P q₀ ≤ 2 * P.m.factorization q₀ + 1 :=
      Nat.le_of_dvd (by omega) hg_dvd_2e01
    have hndvd_g1 : ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ + 1) := by
      rw [hb_eq]
      exact not_dvd_pow_add_one_of_eq_sigma_even_lc2 hq₁_prime hq₀_prime hq₀_odd hq₀_eq_σ b
    obtain ⟨hns, hnv⟩ := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hndvd_g1
    have hs_1_or_q1 : P.s = 1 ∨ P.s = q₁ := by
      rcases hs_disj with hs1 | hsq1 | hsq2 | hsq12
      · exact Or.inl hs1
      · exact Or.inr hsq1
      · exact absurd (hq02 ▸ hsq2 ▸ dvd_rfl) hns
      · exact absurd (hq02 ▸ hsq12 ▸ dvd_mul_left q₂ q₁) hns
    have ha₂_eq : P.index.factorization q₀ = 2 * P.m.factorization q₀ :=
      a2_eq_two_mul_e0_lc2 P hq₀_prime hns hnv
    have hcop_abc : Nat.Coprime (eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1)
        (q₀ ^ (2 * P.m.factorization q₀ + 1)) := by
      have ha_pos : 1 ≤ eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
      have hndvd_a : ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1) := by
        intro hdvd
        have hid : (eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1) +
            (eulerGeneratorCofactor P q₀ + 1) = eulerGeneratorCofactor P q₀ * q₀ := by
          have hg_pos := hstruct.1
          have hmul : eulerGeneratorCofactor P q₀ * (q₀ - 1) + eulerGeneratorCofactor P q₀ =
              eulerGeneratorCofactor P q₀ * q₀ := by
            calc
              eulerGeneratorCofactor P q₀ * (q₀ - 1) + eulerGeneratorCofactor P q₀
                = eulerGeneratorCofactor P q₀ * ((q₀ - 1) + 1) := by ring
              _ = eulerGeneratorCofactor P q₀ * q₀ := by rw [Nat.sub_add_cancel hq₀_prime.one_le]
          omega
        have hdvd_sum : q₀ ∣ eulerGeneratorCofactor P q₀ * q₀ := dvd_mul_left q₀ _
        have hdvd_g1 : q₀ ∣ eulerGeneratorCofactor P q₀ + 1 :=
          (Nat.dvd_add_right hdvd).mp (hid ▸ hdvd_sum)
        exact hndvd_g1 hdvd_g1
      exact (hq₀_prime.coprime_iff_not_dvd.mpr hndvd_a).symm.pow_right _
    exact ⟨hq₀_eq_σ, h2e1_prime, hq₀_ge13, hq₁_dvd_q₀_sub, hg_dvd_2e01, hg_le_2e01,
      hndvd_g1, hns, hnv, hs_1_or_q1, ha₂_eq, hcop_abc⟩
  exact ⟨q₁, q₂, q₀, hq₁_prime, hq₂_prime, hq₁_odd, hq₂_odd, hq₁_lt_q₂, hpf_d, hrad_d,
    hq₀_mem, hp_dvd, hq₀_cases, hq₀_eq1_t, hq₀_eq2_imp⟩

/-! ### Bloc 2 — Élimination inconditionnelle S3/S4 & survivants hyper-rigides S1/S2 -/

/-- **[Bloc 2 — Thm 3]** Élimination inconditionnelle des cas `S3` (`g = 3, e₀ = 1`) et `S4`
(`g = 5, e₀ = 2`), et réduction à `g = 1 ∧ P.s = 1` dès que `c₁ = 1` et `e₀ ≤ 2`. -/
theorem alpha_one_omega_two_kill_s3_s4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₂ : ℕ} (hpf : P.index.primeFactors = {q₁, q₂}) (hlt : q₁ < q₂)
    (hq₂_m : q₂ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₂)
    (he₀_le2 : P.m.factorization q₂ ≤ 2) :
    eulerGeneratorCofactor P q₂ = 1 ∧ P.s = 1 ∧
    (P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2) := by
  have hm_pos := m_pos_lc2 P
  obtain ⟨q₁', q₂', q₀', hq₁'_prime, hq₂'_prime, hq₁'_odd, _, hq₁'_lt_q₂', hpf', _,
    hq₀'_m, hp_dvd', _, _, hq₀'_eq2⟩ :=
    alpha_one_omega_two_generator_collapse n hodd hperf P hα1 hω2
  obtain ⟨hq₁'_eq, hq₂'_eq⟩ := pair_eq_of_lt_lc2 hq₁'_lt_q₂' hlt (hpf'.symm.trans hpf)
  rw [hq₁'_eq] at hq₁'_prime hq₁'_odd hq₀'_eq2
  rw [hq₂'_eq] at hq₂'_prime hq₀'_eq2
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀'_eq : q₀' = q₂ := (huniq q₀' hq₀'_m hp_dvd').trans (huniq q₂ hq₂_m hp_dvd).symm
  obtain ⟨⟨b, hb_eq, _⟩, c₁', hc₁'_eq, _, hc₁'_ge1, _, hc₁'_imp⟩ := hq₀'_eq2 hq₀'_eq
  rw [hq₀'_eq] at hb_eq hc₁'_imp
  have hc₁_1 : c₁' = 1 := by
    have hpow : q₂ ^ c₁' = q₂ ^ 1 := by rw [← hc₁'_eq, hc₁, pow_one]
    exact Nat.pow_right_injective hq₂'_prime.one_lt hpow
  obtain ⟨hq₂_eq_σ, _, hq₂_ge13, hq₁_dvd_q₂_sub, hg_dvd_2e01, _, _, hns, hnv,
    hs_1_or_q1, ha₂_eq, _⟩ := hc₁'_imp hc₁_1
  set e₁ := P.m.factorization q₁
  set e₀ := P.m.factorization q₂
  set g := eulerGeneratorCofactor P q₂
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₂'_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  have he₀_cases : e₀ = 1 ∨ e₀ = 2 := by omega
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₂ hq₂_m hp_dvd).1
  have hpg : P.p * g = σ 1 (q₂ ^ (2 * e₀)) :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₂ hq₂_m hp_dvd).2.1
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hg1 : g = 1 := by
    by_contra hg_ne1
    have hb_ge1 : 1 ≤ b := by
      by_contra hb0
      have hbz : b = 0 := by omega
      rw [hbz, pow_zero] at hb_eq
      exact hg_ne1 hb_eq
    rcases he₀_cases with he1 | he2
    · have hg_dvd3 : g ∣ 3 := by simpa only [he1] using hg_dvd_2e01
      have hq₁_dvd3 : q₁ ∣ 3 := dvd_trans (hb_eq ▸ dvd_pow_self q₁ (by omega)) hg_dvd3
      have hq₁_3 : q₁ = 3 :=
        (Nat.prime_dvd_prime_iff_eq hq₁'_prime Nat.prime_three).mp hq₁_dvd3
      have htight := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
      obtain ⟨q₁'', q₂'', hpf_t, hq₁''_lt_q₂'', _, _, _, _, _, hq1_lt7_t, _⟩ := htight.2
      obtain ⟨hq₁''_eq, hq₂''_eq⟩ := pair_eq_of_lt_lc2 hq₁''_lt_q₂'' hlt (hpf_t.symm.trans hpf)
      rw [hq₁''_eq, hq₂''_eq] at hq1_lt7_t
      have ha₂_ge3 : 3 ≤ P.index.factorization q₂ := (hq1_lt7_t (by omega)).2.2.2.1
      rw [ha₂_eq, he1, mul_one] at ha₂_ge3
      omega
    · have hg_dvd5 : g ∣ 5 := by simpa only [he2] using hg_dvd_2e01
      have hq₁_dvd5 : q₁ ∣ 5 := dvd_trans (hb_eq ▸ dvd_pow_self q₁ (by omega)) hg_dvd5
      have hq₁_5 : q₁ = 5 :=
        (Nat.prime_dvd_prime_iff_eq hq₁'_prime (by norm_num : Nat.Prime 5)).mp hq₁_dvd5
      have hg_5 : g = 5 := by
        have hle5 : g ≤ 5 := Nat.le_of_dvd (by decide) hg_dvd5
        rcases Nat.dvd_prime (by norm_num : Nat.Prime 5) |>.mp hg_dvd5 with h1 | h5
        · exact absurd h1 hg_ne1
        · exact h5
      have hq₂_mod3 : q₂ % 3 = 1 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁'_prime (2 * e₁)
        rw [← hq₂_eq_σ, hq₁_5] at hgeom
        have hpow_mod3 : 5 ^ (2 * e₁ + 1) % 3 = 2 := by
          rw [pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod,
            show 5 ^ 2 % 3 = 1 by decide, one_pow, show (1 : ℕ) % 3 = 1 by decide]
        omega
      have hp_mod3 : P.p % 3 = 1 := by
        have hσ_eq : σ 1 (q₂ ^ 4) = 1 + q₂ + q₂ ^ 2 + q₂ ^ 3 + q₂ ^ 4 := by
          rw [sigma_one_prime_pow hq₂'_prime 4]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        have hmul5 : P.p * 5 = 1 + q₂ + q₂ ^ 2 + q₂ ^ 3 + q₂ ^ 4 := by
          have hpg' : P.p * g = σ 1 (q₂ ^ (2 * e₀)) := hpg
          rw [he2, show 2 * 2 = 4 by decide] at hpg'
          rw [← hσ_eq, ← hg_5, ← hpg']
        obtain ⟨t, ht⟩ : ∃ t : ℕ, q₂ = 3 * t + 1 := ⟨q₂ / 3, by omega⟩
        have hid : 1 + q₂ + q₂ ^ 2 + q₂ ^ 3 + q₂ ^ 4 =
            3 * (27 * t ^ 4 + 45 * t ^ 3 + 30 * t ^ 2 + 10 * t + 1) + 2 := by
          rw [ht]; ring
        rw [hid] at hmul5
        omega
      have h3_ndvd_p : ¬ (3 ∣ P.p) := fun h ↦ by omega
      have h3_ndvd_s : ¬ (3 ∣ P.s) := by
        rcases hs_1_or_q1 with hs1 | hsq1
        · rw [hs1]; decide
        · rw [hsq1, hq₁_5]; decide
      have h3_ndvd_u : ¬ (3 ∣ P.u) := by
        intro h3u
        have h3d : 3 ∣ P.index := by
          dsimp only [OddPerfectParams.index]
          exact dvd_mul_of_dvd_right (dvd_pow h3u (by decide : 2 ≠ 0)) P.s
        have h3mem : 3 ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, (index_pos_lc2 P).ne'⟩
        rw [hpf, Finset.mem_insert, Finset.mem_singleton] at h3mem
        rcases h3mem with h | h <;> omega
      have h3_ndvd_v : ¬ (3 ∣ P.v) := by
        intro h3v
        have h3_dvd_p1 : 3 ∣ P.p + 1 := by
          rw [hp1_eq]
          exact dvd_mul_of_dvd_right (dvd_pow h3v (by decide : 2 ≠ 0)) _
        omega
      have h3_ndvd_n : ¬ (3 ∣ n) := by
        intro h3n
        rw [P.hn_eq] at h3n
        rcases Nat.prime_three.dvd_mul.mp h3n with h3p | h3m2
        · exact h3_ndvd_p (Nat.prime_three.dvd_of_dvd_pow h3p)
        · have h3m : 3 ∣ P.m := Nat.prime_three.dvd_of_dvd_pow h3m2
          dsimp only [OddPerfectParams.m] at h3m
          rcases Nat.prime_three.dvd_mul.mp h3m with h3su | h3v
          · rcases Nat.prime_three.dvd_mul.mp h3su with h3s | h3u
            · exact h3_ndvd_s h3s
            · exact h3_ndvd_u h3u
          · exact h3_ndvd_v h3v
      have hωn8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf h3_ndvd_n
      have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₂ hq₂_m hp_dvd
      have hωm₀6 : 6 ≤ omega (nonGeneratorPart P q₂) := by
        have h1 := (omega_and_radical_eq_of_params n P).2.2.1
        have h2 := hm₀_spec.2.2.2.2.1
        omega
      have htight := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
      obtain ⟨q₁'', q₂'', hpf_t, hq₁''_lt_q₂'', _, q₀'', hq₀''_m, hp_dvd'', _, hq1_lt7_t, _⟩ :=
        htight.2
      obtain ⟨hq₁''_eq, hq₂''_eq⟩ := pair_eq_of_lt_lc2 hq₁''_lt_q₂'' hlt (hpf_t.symm.trans hpf)
      obtain ⟨_, _, _, huniq', _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hq₀''_eq : q₀'' = q₂ := (huniq' q₀'' hq₀''_m hp_dvd'').trans (huniq' q₂ hq₂_m hp_dvd).symm
      rw [hq₁''_eq, hq₂''_eq, hq₀''_eq] at hq1_lt7_t
      have hlt7 : q₁ < 7 := by omega
      have hle_a₂ := le_trans (hq1_lt7_t hlt7).2.1 (hq1_lt7_t hlt7).2.2.1
      rw [ha₂_eq, he2] at hle_a₂
      omega
  have hp_eq : P.p = σ 1 (q₂ ^ (2 * e₀)) := by simpa only [hg1, mul_one] using hpg
  have hs1 : P.s = 1 := by
    rcases hs_1_or_q1 with hs1 | hsq1
    · exact hs1
    · exfalso
      have hp1_q1 : P.p + 1 = 2 * q₁ * P.v ^ 2 := by rw [hp1_eq, hsq1]
      rcases he₀_cases with he1 | he2
      · have hp_poly : P.p = q₂ ^ 2 + q₂ + 1 := by
          rw [hp_eq, he1, mul_one, sigma_one_prime_pow hq₂'_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          ring
        have hq₁_dvd_v2 : q₁ ∣ q₂ ^ 2 + q₂ + 2 := by
          rw [show q₂ ^ 2 + q₂ + 2 = P.p + 1 by omega, hp1_q1]
          exact dvd_mul_of_dvd_left (dvd_mul_left q₁ 2) _
        obtain ⟨t, ht⟩ := hq₁_dvd_q₂_sub
        have hq₂_eq : q₂ = q₁ * t + 1 := by have := hq₂'_prime.one_le; omega
        have hid : q₂ ^ 2 + q₂ + 2 = q₁ * (q₁ * t ^ 2 + 3 * t) + 4 := by rw [hq₂_eq]; ring
        rw [hid] at hq₁_dvd_v2
        have hq₁_dvd4 : q₁ ∣ 4 := (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq₁_dvd_v2
        have hle4 : q₁ ≤ 4 := Nat.le_of_dvd (by decide) hq₁_dvd4
        have h3 : 3 ≤ q₁ := by have := hq₁'_prime.two_le; have := Nat.odd_iff.mp hq₁'_odd; omega
        have hodd_q1 := Nat.odd_iff.mp hq₁'_odd
        have hq₁_3 : q₁ = 3 := by omega
        rw [hq₁_3] at hq₁_dvd4
        exact absurd hq₁_dvd4 (by decide)
      · have hp_poly : P.p = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
          rw [hp_eq, he2, sigma_one_prime_pow hq₂'_prime 4]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          ring
        have hq₁_dvd_v2 : q₁ ∣ q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 := by
          rw [show q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 = P.p + 1 by omega, hp1_q1]
          exact dvd_mul_of_dvd_left (dvd_mul_left q₁ 2) _
        obtain ⟨t, ht⟩ := hq₁_dvd_q₂_sub
        have hq₂_eq : q₂ = q₁ * t + 1 := by have := hq₂'_prime.one_le; omega
        have hid : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 =
            q₁ * (q₁ ^ 3 * t ^ 4 + 5 * q₁ ^ 2 * t ^ 3 + 10 * q₁ * t ^ 2 + 10 * t) + 6 := by
          rw [hq₂_eq]; ring
        rw [hid] at hq₁_dvd_v2
        have hq₁_dvd6 : q₁ ∣ 6 := (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq₁_dvd_v2
        have hle6 : q₁ ≤ 6 := Nat.le_of_dvd (by decide) hq₁_dvd6
        have hq₁_ne5 : q₁ ≠ 5 := fun h ↦ absurd (h ▸ hq₁_dvd6) (by decide)
        have hq₁_3 : q₁ = 3 := by
          have := hq₁'_prime.two_le; have := Nat.odd_iff.mp hq₁'_odd; omega
        have he₁_ge1 : 1 ≤ e₁ := by
          have hq₁_m : q₁ ∈ P.m.primeFactors := by
            have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; exact Finset.mem_insert_self q₁ {q₂}
            have hd_m2 : P.index ∣ P.m ^ 2 := by
              dsimp only [OddPerfectParams.index, OddPerfectParams.m]
              exact ⟨P.s * P.v ^ 2, by ring⟩
            exact Nat.mem_primeFactors.mpr
              ⟨hq₁'_prime, hq₁'_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2),
                hm_pos.ne'⟩
          exact (hq₁'_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
        by_cases he₁_1 : e₁ = 1
        · have hq₂_13 : q₂ = 13 := by
            rw [hq₂_eq_σ, hq₁_3, he₁_1, mul_one, sigma_one_prime_pow Nat.prime_three 2]
            decide
          have hv2_eq : 6 * P.v ^ 2 = 6 * 5157 := by
            have hnum : 13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 2 = 6 * 5157 := by decide
            rw [← hnum, ← hq₂_13]
            have h1 : P.p + 1 = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 := by omega
            rw [← h1, hp1_q1, hq₁_3]
          have hv2 : P.v ^ 2 = 5157 := Nat.mul_left_cancel (by decide : 0 < 6) hv2_eq
          have hlo : P.v ≤ 71 ∨ 72 ≤ P.v := by omega
          rcases hlo with h | h
          · have hsq : P.v ^ 2 ≤ 71 ^ 2 := Nat.pow_le_pow_left h 2
            omega
          · have hsq : 72 ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left h 2
            omega
        · have he₁_ge2 : 2 ≤ e₁ := by omega
          have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₁)
          have hq₂_eq3 : q₂ = σ 1 (3 ^ (2 * e₁)) := by rw [← hq₁_3]; exact hq₂_eq_σ
          rw [← hq₂_eq3] at hgeom
          have h81_dvd : 81 ∣ 3 ^ (2 * e₁ + 1) := by
            rw [show 81 = 3 ^ 4 by decide]
            exact pow_dvd_pow 3 (by omega)
          have hpow_odd : Odd (3 ^ (2 * e₁ + 1)) := Odd.pow ⟨1, rfl⟩
          have hmod162 : 3 ^ (2 * e₁ + 1) % 162 = 81 := by
            obtain ⟨k, hk⟩ := h81_dvd
            have hk_odd : Odd k := odd_of_dvd_odd_lc2 hpow_odd ⟨81, by rw [hk, mul_comm]⟩
            rcases hk_odd with ⟨j, rfl⟩
            rw [hk]
            omega
          have hq₂_mod81 : q₂ % 81 = 40 := by
            have h162 : (1 + 2 * q₂) % 162 = 81 := by
              rw [← hmod162, ← hgeom]
            omega
          have hpoly_mod81 : (q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2) % 81 = 27 := by
            have hq : q₂ ≡ 40 [MOD 81] := by rw [Nat.ModEq, hq₂_mod81]
            have hsum : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 ≡
                40 ^ 4 + 40 ^ 3 + 40 ^ 2 + 40 + 2 [MOD 81] :=
              ((((hq.pow 4).add (hq.pow 3)).add (hq.pow 2)).add hq).add Nat.ModEq.rfl
            change (q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2) % 81 =
              (40 ^ 4 + 40 ^ 3 + 40 ^ 2 + 40 + 2) % 81 at hsum
            rw [hsum]
            decide
          have hv_mod81 : (6 * (P.v % 81) ^ 2) % 81 = 27 := by
            have hv_mod : P.v ≡ P.v % 81 [MOD 81] := (Nat.mod_modEq P.v 81).symm
            have h6v : 6 * P.v ^ 2 ≡ 6 * (P.v % 81) ^ 2 [MOD 81] :=
              Nat.ModEq.mul_left 6 (hv_mod.pow 2)
            change (6 * P.v ^ 2) % 81 = (6 * (P.v % 81) ^ 2) % 81 at h6v
            rw [← h6v, show 6 * P.v ^ 2 = 2 * q₁ * P.v ^ 2 by rw [hq₁_3], ← hp1_q1,
              show P.p + 1 = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 2 by omega, hpoly_mod81]
          have hno : ∀ r < 81, (6 * r ^ 2) % 81 ≠ 27 := by decide
          exact hno (P.v % 81) (Nat.mod_lt P.v (by decide)) hv_mod81
  exact ⟨hg1, hs1, he₀_cases⟩

/-- **[Bloc 2 — Thm 4]** Structure hyper-rigide du survivant `S1` (`g = 1, e₀ = 1`) :
`P.s = 1`, `3, 5, 7 ∤ n`, `27 ≤ omega n`, `24 ≤ omega P.v`, `q₀ % 16 = 15`, `q₀ % 3 = 2`,
`q₁ % 12 = 1`, `13 ≤ q₁`, `(2 * e₁ + 1).Prime`, `(2 * e₁ + 1) % 12 = 11`, `47 ≤ 2 * e₁ + 1`,
`13 ^ 46 < q₀`, `13 ^ 92 < P.p`, et dichotomie `c_r ≥ 3` vs `11 ^ 88 < q₁ ∧ 11 ^ 4048 < q₀`. -/
theorem alpha_one_omega_two_survivor_s1_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1) :
    let e₁ := P.m.factorization q₁
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    P.p = q₀ ^ 2 + q₀ + 1 ∧ 2 * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 ∧
    P.index.factorization q₁ = 2 * e₁ ∧ P.index.factorization q₀ = 2 ∧
    ¬ (3 ∣ n) ∧ ¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ 27 ≤ omega n ∧ 24 ≤ omega P.v ∧
    q₀ % 16 = 15 ∧ q₀ % 3 = 2 ∧ q₁ % 12 = 1 ∧ 13 ≤ q₁ ∧
    (2 * e₁ + 1).Prime ∧ (2 * e₁ + 1) % 12 = 11 ∧ 47 ≤ 2 * e₁ + 1 ∧ 23 ≤ e₁ ∧
    13 ^ 46 < q₀ ∧ 13 ^ 92 < P.p ∧
    ((∃ r ∈ P.v.primeFactors, ∃ c : ℕ,
        Odd c ∧ 3 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) ∨
      (11 ^ 88 < q₁ ∧ 11 ^ 4048 < q₀)) := by
  intro e₁
  have hm_pos := m_pos_lc2 P
  have hd_pos := index_pos_lc2 P
  have ⟨hg1, hs1, _⟩ :=
    alpha_one_omega_two_kill_s3_s4 n hodd hperf P hα1 hω2 hpf hlt hq₀_m hp_dvd hc₁ (by omega)
  obtain ⟨q₁', q₂', q₀', hq₁'_prime, hq₂'_prime, hq₁'_odd, hq₂'_odd, hq₁'_lt_q₂', hpf', _,
    hq₀'_m, hp_dvd', _, _, hq₀'_eq2⟩ :=
    alpha_one_omega_two_generator_collapse n hodd hperf P hα1 hω2
  obtain ⟨hq₁'_eq, hq₂'_eq⟩ := pair_eq_of_lt_lc2 hq₁'_lt_q₂' hlt (hpf'.symm.trans hpf)
  rw [hq₁'_eq] at hq₁'_prime hq₁'_odd hq₀'_eq2
  rw [hq₂'_eq] at hq₂'_prime hq₀'_eq2
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀'_eq : q₀' = q₀ := (huniq q₀' hq₀'_m hp_dvd').trans (huniq q₀ hq₀_m hp_dvd).symm
  obtain ⟨_, c₁', hc₁'_eq, _, _, _, hc₁'_imp⟩ := hq₀'_eq2 hq₀'_eq
  rw [hq₀'_eq] at hc₁'_imp
  have hc₁_1 : c₁' = 1 :=
    Nat.pow_right_injective hq₂'_prime.one_lt (by dsimp only; rw [← hc₁'_eq, hc₁, pow_one])
  obtain ⟨hq₀_eq_σ, h2e1_prime, hq₀_ge13, hq₁_dvd_q₀_sub, _, _, _, _, hnv0, _, ha₂_eq, _⟩ :=
    hc₁'_imp hc₁_1
  have ha₂_2 : P.index.factorization q₀ = 2 := by rw [ha₂_eq, he₀, mul_one]
  have hp_lt : P.p < P.m := (alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2).1.1
  have htight1 :=
    alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1
  have hq₀_mod16 : q₀ % 16 = 15 := (htight1.2.2.2.2.1 he₀).2.2.2.2 hs1
  have hq₀_mod3_ne1 : q₀ % 3 ≠ 1 := (htight1.2.2.2.2.1 he₀).2.1
  have hq₀_mod3 : q₀ % 3 = 2 := by
    have h3_ndvd : ¬ (3 ∣ q₀) := fun h ↦ by
      have h3 : 3 = q₀ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₂'_prime).mp h
      omega
    omega
  have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := (alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1).1.1
    rw [he₀, mul_one, sigma_one_prime_pow hq₂'_prime 2] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have h2v2_eq : 2 * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, hs1, mul_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    omega
  have hnv1 : ¬ (q₁ ∣ P.v) := by
    intro hq1v
    have hq₁_dvd_v2 : q₁ ∣ q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq1v (by decide : 2 ≠ 0)) 2
    obtain ⟨t, ht⟩ := hq₁_dvd_q₀_sub
    have hq₀_eq : q₀ = q₁ * t + 1 := by have := hq₂'_prime.one_le; omega
    have hid : q₀ ^ 2 + q₀ + 2 = q₁ * (q₁ * t ^ 2 + 3 * t) + 4 := by rw [hq₀_eq]; ring
    rw [hid] at hq₁_dvd_v2
    have hq₁_dvd4 : q₁ ∣ 4 := (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq₁_dvd_v2
    have hle4 : q₁ ≤ 4 := Nat.le_of_dvd (by decide) hq₁_dvd4
    have h3 : 3 ≤ q₁ := by have := hq₁'_prime.two_le; have := Nat.odd_iff.mp hq₁'_odd; omega
    have hodd_q1 := Nat.odd_iff.mp hq₁'_odd
    have hq₁_3 : q₁ = 3 := by omega
    rw [hq₁_3] at hq₁_dvd4
    exact absurd hq₁_dvd4 (by decide)
  have hns1 : ¬ (q₁ ∣ P.s) := by rw [hs1]; exact hq₁'_prime.not_dvd_one
  have ha₁_eq : P.index.factorization q₁ = 2 * e₁ := a2_eq_two_mul_e0_lc2 P hq₁'_prime hns1 hnv1
  have hq₁_mod4 : q₁ % 4 = 1 := by
    by_contra hne1
    have hq₁_3 : q₁ % 4 = 3 := by have := Nat.odd_iff.mp hq₁'_odd; omega
    have hq₁_mod4_sq : q₁ ^ 2 % 4 = 1 := by
      obtain ⟨t, ht⟩ : ∃ t : ℕ, q₁ = 4 * t + 3 := ⟨q₁ / 4, by omega⟩
      rw [ht, show (4 * t + 3) ^ 2 = 4 * (4 * t ^ 2 + 6 * t + 2) + 1 by ring,
        Nat.mul_add_mod_self_left]
    have hσ_mod4 : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k + 1), q₁ ^ i) % 4 = 1 := by
      intro k
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
        decide
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, add_assoc]
        have hpair : (q₁ ^ (2 * k + 1) + q₁ ^ (2 * k + 1 + 1)) % 4 = 0 := by
          have h2k1 : q₁ ^ (2 * k + 1) % 4 = 3 := by
            have h2k : q₁ ^ (2 * k) % 4 = 1 := by
              rw [pow_mul, Nat.pow_mod, hq₁_mod4_sq, one_pow]; decide
            rw [pow_succ, Nat.mul_mod, h2k, hq₁_3]
          have h2k2 : q₁ ^ (2 * k + 1 + 1) % 4 = 1 := by
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod,
              hq₁_mod4_sq, one_pow]; decide
          omega
        rw [Nat.add_mod, ih, hpair, add_zero]
    have hq₀_mod4 : q₀ % 4 = 1 := by
      rw [hq₀_eq_σ, sigma_one_prime_pow hq₁'_prime]
      exact hσ_mod4 e₁
    omega
  have hq₁_mod3 : q₁ % 3 = 1 := by
    by_contra hne1
    have hq₁_mod3_cases : q₁ % 3 = 0 ∨ q₁ % 3 = 2 := by omega
    rcases hq₁_mod3_cases with h0 | h2
    · have h3 : q₁ = 3 :=
        (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₁'_prime).mp (Nat.dvd_of_mod_eq_zero h0) |>.symm
      have hdvd3 : 3 ∣ q₀ - 1 := h3 ▸ hq₁_dvd_q₀_sub
      omega
    · have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁'_prime (2 * e₁)
      rw [← hq₀_eq_σ] at hgeom
      have hpow_mod3 : q₁ ^ (2 * e₁ + 1) % 3 = 2 := by
        have hq₁_sq : q₁ ^ 2 % 3 = 1 := by
          obtain ⟨t, ht⟩ : ∃ t : ℕ, q₁ = 3 * t + 2 := ⟨q₁ / 3, by omega⟩
          rw [ht, show (3 * t + 2) ^ 2 = 3 * (3 * t ^ 2 + 4 * t + 1) + 1 by ring,
            Nat.mul_add_mod_self_left]
        have h2e : q₁ ^ (2 * e₁) % 3 = 1 := by
          rw [pow_mul, Nat.pow_mod, hq₁_sq, one_pow]; decide
        rw [pow_succ, Nat.mul_mod, h2e, h2]
      have hsub_mod3 : ((q₁ - 1) * q₀) % 3 = q₀ % 3 := by
        have h1 : (q₁ - 1) % 3 = 1 := by have := hq₁'_prime.one_le; omega
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
      have hgeom_mod : (1 + (q₁ - 1) * q₀) % 3 = q₁ ^ (2 * e₁ + 1) % 3 := congrArg (· % 3) hgeom
      rw [Nat.add_mod, hsub_mod3, hpow_mod3] at hgeom_mod
      omega
  have hq₁_mod12 : q₁ % 12 = 1 := by omega
  have hq₁_ge13 : 13 ≤ q₁ := by
    have := hq₁'_prime.two_le; omega
  have h2e1_mod12 : (2 * e₁ + 1) % 12 = 11 := by
    have hsum_mod : ∀ k : ℕ, (∑ i ∈ Finset.range k, q₁ ^ i) % 12 = k % 12 := by
      intro k
      induction k with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ k ih =>
        have hpow : q₁ ^ k % 12 = 1 := by
          rw [Nat.pow_mod, hq₁_mod12, one_pow]; decide
        rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
        omega
    have hq₀_12 : q₀ % 12 = (2 * e₁ + 1) % 12 := by
      rw [hq₀_eq_σ, sigma_one_prime_pow hq₁'_prime]
      exact hsum_mod (2 * e₁ + 1)
    omega
  have hp_ge13 : 13 < P.p := by
    have : 13 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge13 2
    omega
  have h3_ndvd_v : ¬ (3 ∣ P.v) := by
    intro h3v
    have h3_dvd : 3 ∣ q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h3v (by decide : 2 ≠ 0)) 2
    obtain ⟨t, ht⟩ : ∃ t : ℕ, q₀ = 3 * t + 2 := ⟨q₀ / 3, by omega⟩
    have hid : q₀ ^ 2 + q₀ + 2 = 3 * (3 * t ^ 2 + 5 * t + 2) + 2 := by rw [ht]; ring
    rw [hid] at h3_dvd
    omega
  have h5_ndvd_v : ¬ (5 ∣ P.v) := by
    intro h5v
    have h5_dvd : 5 ∣ q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h5v (by decide : 2 ≠ 0)) 2
    have hmod5 : (q₀ ^ 2 + q₀ + 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_dvd
    have hq₀_mod : q₀ ≡ q₀ % 5 [MOD 5] := (Nat.mod_modEq q₀ 5).symm
    have hsum : q₀ ^ 2 + q₀ + 2 ≡ (q₀ % 5) ^ 2 + (q₀ % 5) + 2 [MOD 5] :=
      ((hq₀_mod.pow 2).add hq₀_mod).add Nat.ModEq.rfl
    change (q₀ ^ 2 + q₀ + 2) % 5 = ((q₀ % 5) ^ 2 + (q₀ % 5) + 2) % 5 at hsum
    rw [hmod5] at hsum
    have hno : ∀ r < 5, (r ^ 2 + r + 2) % 5 ≠ 0 := by decide
    exact hno (q₀ % 5) (Nat.mod_lt q₀ (by decide)) hsum.symm
  have h7_ndvd_v : ¬ (7 ∣ P.v) := by
    intro h7v
    have h49_dvd : 49 ∣ q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq, show (49 : ℕ) = 7 ^ 2 by decide]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h7v 2) 2
    have hmod49 : (q₀ ^ 2 + q₀ + 2) % 49 = 0 := Nat.mod_eq_zero_of_dvd h49_dvd
    have hq₀_mod : q₀ ≡ q₀ % 49 [MOD 49] := (Nat.mod_modEq q₀ 49).symm
    have hsum : q₀ ^ 2 + q₀ + 2 ≡ (q₀ % 49) ^ 2 + (q₀ % 49) + 2 [MOD 49] :=
      ((hq₀_mod.pow 2).add hq₀_mod).add Nat.ModEq.rfl
    change (q₀ ^ 2 + q₀ + 2) % 49 = ((q₀ % 49) ^ 2 + (q₀ % 49) + 2) % 49 at hsum
    rw [hmod49] at hsum
    have hno : ∀ r < 49, (r ^ 2 + r + 2) % 49 ≠ 0 := by decide
    exact hno (q₀ % 49) (Nat.mod_lt q₀ (by decide)) hsum.symm
  have hu_pf : P.u.primeFactors = {q₁, q₀} := by
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    rwa [hd_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hpf
  have hndvd_n_of : ∀ r : ℕ, r.Prime → r ≠ q₁ → r ≠ q₀ → r ≠ P.p → ¬ (r ∣ P.v) → ¬ (r ∣ n) := by
    intro r hr hr1 hr0 hrp hrv hrn
    rw [P.hn_eq] at hrn
    rcases hr.dvd_mul.mp hrn with hrpa | hrm2
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrpa))
    · have hrm : r ∣ P.m := hr.dvd_of_dvd_pow hrm2
      dsimp only [OddPerfectParams.m] at hrm
      rw [hs1, one_mul] at hrm
      rcases hr.dvd_mul.mp hrm with hru | hrv'
      · have hmem : r ∈ P.u.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hru, P.hu_pos.ne'⟩
        rw [hu_pf, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      · exact hrv hrv'
  have h3_ndvd_n : ¬ (3 ∣ n) :=
    hndvd_n_of 3 Nat.prime_three (by omega) (by omega) (by omega) h3_ndvd_v
  have h5_ndvd_n : ¬ (5 ∣ n) :=
    hndvd_n_of 5 (by norm_num) (by omega) (by omega) (by omega) h5_ndvd_v
  have h7_ndvd_n : ¬ (7 ∣ n) :=
    hndvd_n_of 7 (by norm_num) (by omega) (by omega) (by omega) h7_ndvd_v
  have hωn27 : 27 ≤ omega n := twentyseven_le_omega_of_not_three_five_seven_dvd n hodd hperf
    h3_ndvd_n h5_ndvd_n h7_ndvd_n
  have hωv24 : 24 ≤ omega P.v := by
    have h := (omega_n_eq_three_add_omega_v_lc2 P hs1 hpf hlt hnv1 hnv0).1
    omega
  have hS_v := card_v_primes_sigma_eq_q1_pow_lc2 hodd hperf P hα1 hs1 hpf hlt hq₀_m hp_dvd hg1 hc₁
    hnv1 hnv0 (Or.inl h3_ndvd_v)
  set S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  have hS_v_ge23 : 23 ≤ S_v.card := by
    have h1 := hS_v.2.1
    rw [ha₂_2] at h1
    omega
  have he₁_ge23_2 : 24 ≤ 2 * e₁ := by
    have h1 := hS_v.2.2.1
    omega
  have h47 : 47 ≤ 2 * e₁ + 1 := by
    by_contra hlt47
    have hcases : 2 * e₁ + 1 = 23 ∨ 2 * e₁ + 1 = 35 := by omega
    rcases hcases with h23 | h35
    · omega
    · rw [h35] at h2e1_prime
      exact absurd h2e1_prime (by decide)
  have he₁_ge23 : 23 ≤ e₁ := by omega
  have hq₀_gt : 13 ^ 46 < q₀ := by
    have hpow1 : 13 ^ 46 ≤ q₁ ^ (2 * e₁) := by
      calc 13 ^ 46 ≤ q₁ ^ 46 := Nat.pow_le_pow_left hq₁_ge13 46
        _ ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁'_prime.pos (by omega)
    have hσ := prime_pow_lt_sigma_lc2 hq₁'_prime (by omega : 1 ≤ 2 * e₁)
    rw [← hq₀_eq_σ] at hσ
    omega
  have hp_gt : 13 ^ 92 < P.p := by
    have hsq : (13 ^ 46) ^ 2 < q₀ ^ 2 := Nat.pow_lt_pow_left hq₀_gt (by decide : 2 ≠ 0)
    rw [← pow_mul] at hsq
    omega
  have hdich : (∃ r ∈ P.v.primeFactors, ∃ c : ℕ,
        Odd c ∧ 3 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) ∨
      (11 ^ 88 < q₁ ∧ 11 ^ 4048 < q₀) := by
    by_cases hex : ∃ r ∈ S_v, ∃ c : ℕ, Odd c ∧ 3 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c
    · obtain ⟨r, hrS, c, hc_odd, hc3, hc_eq⟩ := hex
      exact Or.inl ⟨r, (Finset.mem_filter.mp hrS).1, c, hc_odd, hc3, hc_eq⟩
    · right
      have hall1 : ∀ r ∈ S_v, σ 1 (r ^ (2 * P.m.factorization r)) = q₁ := by
        intro r hrS
        obtain ⟨c, hc_odd, hc1, hc_eq⟩ := hS_v.2.2.2 r hrS
        have hc_eq1 : c = 1 := by
          by_contra hc_ne1
          exact hex ⟨r, hrS, c, hc_odd, by rcases hc_odd with ⟨k, rfl⟩; omega, hc_eq⟩
        rwa [hc_eq1, pow_one] at hc_eq
      set f : ℕ → ℕ := fun r ↦ 2 * P.m.factorization r + 1
      have hf_inj : ∀ r₁ ∈ S_v, ∀ r₂ ∈ S_v, f r₁ = f r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heqf
        have hr₁_v : r₁ ∈ P.v.primeFactors := (Finset.mem_filter.mp hr₁).1
        have hr₂_v : r₂ ∈ P.v.primeFactors := (Finset.mem_filter.mp hr₂).1
        have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_v
        have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_v
        have he_eq : P.m.factorization r₁ = P.m.factorization r₂ := by dsimp only [f] at heqf; omega
        have he₁_r : 1 ≤ P.m.factorization r₁ := by
          have hr₁_m : r₁ ∈ P.m.primeFactors := by
            dsimp only [OddPerfectParams.m]
            rw [hs1, one_mul, Nat.primeFactors_mul P.hu_pos.ne' P.hv_pos.ne']
            exact Finset.mem_union_right _ hr₁_v
          exact (hr₁_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₁_m)
        have hσ_eq : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) = σ 1 (r₂ ^ (2 * P.m.factorization r₁)) := by
          rw [hall1 r₁ hr₁, ← hall1 r₂ hr₂, he_eq]
        rcases lt_trichotomy r₁ r₂ with hlt' | heq | hgt'
        · exact absurd hσ_eq (Nat.ne_of_lt (sigma_even_strictMono_base_lc2 he₁_r hr₁_p hr₂_p hlt'))
        · exact heq
        · exact absurd hσ_eq.symm (Nat.ne_of_lt (sigma_even_strictMono_base_lc2 he₁_r hr₂_p hr₁_p hgt'))
      have himg_card : 23 ≤ (S_v.image f).card := by
        rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦ hf_inj x hx y hy hxy)]
        exact hS_v_ge23
      have hex_ge89 : ∃ r ∈ S_v, 89 ≤ f r := by
        by_contra hlt89
        have hsub : S_v.image f ⊆ (Finset.range 89).filter (fun p ↦ Odd p ∧ Nat.Prime p) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨r, hrS, rfl⟩
          have hr_v : r ∈ P.v.primeFactors := (Finset.mem_filter.mp hrS).1
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_v
          have hr_m : r ∈ P.m.primeFactors := by
            dsimp only [OddPerfectParams.m]
            rw [hs1, one_mul, Nat.primeFactors_mul P.hu_pos.ne' P.hv_pos.ne']
            exact Finset.mem_union_right _ hr_v
          have he_r : 1 ≤ P.m.factorization r :=
            (hr_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
          have hfp : (f r).Prime :=
            prime_of_sigma_prime_pow_prime_lc2 hr_p he_r (hall1 r hrS ▸ hq₁'_prime)
          have hf_lt : f r < 89 := by
            by_contra hge
            exact hlt89 ⟨r, hrS, by omega⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf_lt, ⟨P.m.factorization r, rfl⟩, hfp⟩
        have hle22 := le_trans (Finset.card_le_card hsub) (le_of_eq odd_primes_le_88_card_lc2)
        omega
      obtain ⟨r, hrS, hr89⟩ := hex_ge89
      have hr_v : r ∈ P.v.primeFactors := (Finset.mem_filter.mp hrS).1
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_v
      have hr_odd : Odd r := odd_of_dvd_odd_lc2 (v_odd_lc2 hodd P) (Nat.dvd_of_mem_primeFactors hr_v)
      have hr_dvd_v : r ∣ P.v := Nat.dvd_of_mem_primeFactors hr_v
      have hr_ge11 : 11 ≤ r := by
        have := hr_p.two_le
        have := Nat.odd_iff.mp hr_odd
        have hne3 : r ≠ 3 := fun h ↦ h3_ndvd_v (h ▸ hr_dvd_v)
        have hne5 : r ≠ 5 := fun h ↦ h5_ndvd_v (h ▸ hr_dvd_v)
        have hne7 : r ≠ 7 := fun h ↦ h7_ndvd_v (h ▸ hr_dvd_v)
        have hne9 : r ≠ 9 := fun h ↦ by rw [h] at hr_p; exact absurd hr_p (by decide)
        omega
      have hq₁_gt : 11 ^ 88 < q₁ := by
        have hpow : 11 ^ 88 ≤ r ^ (2 * P.m.factorization r) := by
          calc 11 ^ 88 ≤ r ^ 88 := Nat.pow_le_pow_left hr_ge11 88
            _ ≤ r ^ (2 * P.m.factorization r) := Nat.pow_le_pow_right hr_p.pos (by dsimp only [f] at hr89; omega)
        have hσ := prime_pow_lt_sigma_lc2 hr_p (by dsimp only [f] at hr89; omega : 1 ≤ 2 * P.m.factorization r)
        rw [hall1 r hrS] at hσ
        omega
      have hq₀_gt' : 11 ^ 4048 < q₀ := by
        have hpow : (11 ^ 88) ^ 46 < q₁ ^ (2 * e₁) := by
          calc (11 ^ 88) ^ 46 < q₁ ^ 46 := Nat.pow_lt_pow_left hq₁_gt (by decide : 46 ≠ 0)
            _ ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁'_prime.pos (by omega)
        have hσ := prime_pow_lt_sigma_lc2 hq₁'_prime (by omega : 1 ≤ 2 * e₁)
        rw [← hq₀_eq_σ] at hσ
        rw [← pow_mul] at hpow
        omega
      exact ⟨hq₁_gt, hq₀_gt'⟩
  exact ⟨hg1, hs1, hp_eq, h2v2_eq, ha₁_eq, ha₂_2, h3_ndvd_n, h5_ndvd_n, h7_ndvd_n,
    hωn27, hωv24, hq₀_mod16, hq₀_mod3, hq₁_mod12, hq₁_ge13, h2e1_prime, h2e1_mod12,
    h47, he₁_ge23, hq₀_gt, hp_gt, hdich⟩

/-- **[Bloc 2 — Thm 5]** Structure hyper-rigide du survivant `S2` (`g = 1, e₀ = 2`) :
`P.s = 1`, `q₀ % 8 = 7`, `q₀ % 5 ≠ 1`, `q₁ % 4 = 1`, `13 ≤ q₁`, `(2 * e₁ + 1).Prime`, `Odd e₁`,
`5, 7, 11 ∤ n`, `13 ∤ P.v`, `6 ≤ omega n`, `3 ≤ omega P.v`, et disjonction `¬ (3 ∣ n)` vs `3 ∣ P.v`. -/
theorem alpha_one_omega_two_survivor_s2_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 2) :
    let e₁ := P.m.factorization q₁
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
    2 * P.v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 ∧
    P.index.factorization q₁ = 2 * e₁ ∧ P.index.factorization q₀ = 4 ∧
    q₀ % 8 = 7 ∧ q₀ % 5 ≠ 1 ∧ q₁ % 4 = 1 ∧ 13 ≤ q₁ ∧
    (2 * e₁ + 1).Prime ∧ Odd e₁ ∧
    ¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ ¬ (11 ∣ n) ∧ ¬ (13 ∣ P.v) ∧
    6 ≤ omega n ∧ 3 ≤ omega P.v ∧
    ((¬ (3 ∣ n) ∧ 27 ≤ omega n ∧ 24 ≤ omega P.v ∧
        23 ≤ 2 * e₁ + 1 ∧ 11 ≤ e₁ ∧ 13 ^ 22 < q₀ ∧ 13 ^ 88 < P.p) ∨
      (3 ∣ P.v ∧ q₀ % 9 = 4 ∧ q₀ % 72 = 31 ∧
        σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ q₁ ^ (2 * e₁) * q₀ ^ 3)) := by
  intro e₁
  have ⟨hg1, hs1, _⟩ :=
    alpha_one_omega_two_kill_s3_s4 n hodd hperf P hα1 hω2 hpf hlt hq₀_m hp_dvd hc₁ (by omega)
  obtain ⟨q₁', q₂', q₀', hq₁'_prime, hq₂'_prime, hq₁'_odd, _, hq₁'_lt_q₂', hpf', _,
    hq₀'_m, hp_dvd', _, _, hq₀'_eq2⟩ :=
    alpha_one_omega_two_generator_collapse n hodd hperf P hα1 hω2
  obtain ⟨hq₁'_eq, hq₂'_eq⟩ := pair_eq_of_lt_lc2 hq₁'_lt_q₂' hlt (hpf'.symm.trans hpf)
  rw [hq₁'_eq] at hq₁'_prime hq₁'_odd hq₀'_eq2
  rw [hq₂'_eq] at hq₂'_prime hq₀'_eq2
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀'_eq : q₀' = q₀ := (huniq q₀' hq₀'_m hp_dvd').trans (huniq q₀ hq₀_m hp_dvd).symm
  obtain ⟨_, c₁', hc₁'_eq, _, _, _, hc₁'_imp⟩ := hq₀'_eq2 hq₀'_eq
  rw [hq₀'_eq] at hc₁'_imp
  have hc₁_1 : c₁' = 1 :=
    Nat.pow_right_injective hq₂'_prime.one_lt (by dsimp only; rw [← hc₁'_eq, hc₁, pow_one])
  obtain ⟨hq₀_eq_σ, h2e1_prime, hq₀_ge13, hq₁_dvd_q₀_sub, _, _, _, _, hnv0, _, ha₂_eq, _⟩ :=
    hc₁'_imp hc₁_1
  have ha₂_4 : P.index.factorization q₀ = 4 := by rw [ha₂_eq, he₀]
  have hp_lt : P.p < P.m := (alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2).1.1
  have htight1 :=
    alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1
  have hq₀_mod5_ne1 : q₀ % 5 ≠ 1 := (htight1.2.2.2.2.2.1 he₀).1
  have hq₀_mod8 : q₀ % 8 = 7 := (htight1.2.2.2.2.2.1 he₀).2.2 hs1
  have hp_eq : P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h := (alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1).1.1
    rw [he₀, sigma_one_prime_pow hq₂'_prime 4] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have h2v2_eq : 2 * P.v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, hs1, mul_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    omega
  have hq₁_mod4 : q₁ % 4 = 1 := by
    by_contra hne1
    have hq₁_3 : q₁ % 4 = 3 := by have := Nat.odd_iff.mp hq₁'_odd; omega
    have hq₁_mod4_sq : q₁ ^ 2 % 4 = 1 := by
      obtain ⟨t, ht⟩ : ∃ t : ℕ, q₁ = 4 * t + 3 := ⟨q₁ / 4, by omega⟩
      rw [ht, show (4 * t + 3) ^ 2 = 4 * (4 * t ^ 2 + 6 * t + 2) + 1 by ring,
        Nat.mul_add_mod_self_left]
    have hσ_mod4 : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k + 1), q₁ ^ i) % 4 = 1 := by
      intro k
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
        decide
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, add_assoc]
        have hpair : (q₁ ^ (2 * k + 1) + q₁ ^ (2 * k + 1 + 1)) % 4 = 0 := by
          have h2k1 : q₁ ^ (2 * k + 1) % 4 = 3 := by
            have h2k : q₁ ^ (2 * k) % 4 = 1 := by
              rw [pow_mul, Nat.pow_mod, hq₁_mod4_sq, one_pow]; decide
            rw [pow_succ, Nat.mul_mod, h2k, hq₁_3]
          have h2k2 : q₁ ^ (2 * k + 1 + 1) % 4 = 1 := by
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod,
              hq₁_mod4_sq, one_pow]; decide
          omega
        rw [Nat.add_mod, ih, hpair, add_zero]
    have hq₀_mod4 : q₀ % 4 = 1 := by
      rw [hq₀_eq_σ, sigma_one_prime_pow hq₁'_prime]
      exact hσ_mod4 e₁
    omega
  have hq₁_ne5 : q₁ ≠ 5 := by
    intro h5
    have h5_dvd : 5 ∣ q₀ - 1 := h5 ▸ hq₁_dvd_q₀_sub
    omega
  have hq₁_ge13 : 13 ≤ q₁ := by
    have := hq₁'_prime.two_le
    have hne9 : q₁ ≠ 9 := fun h ↦ by rw [h] at hq₁'_prime; exact absurd hq₁'_prime (by decide)
    omega
  have he₁_odd : Odd e₁ := by
    have hsum_mod : ∀ k : ℕ, (∑ i ∈ Finset.range k, q₁ ^ i) % 4 = k % 4 := by
      intro k
      induction k with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ k ih =>
        have hpow : q₁ ^ k % 4 = 1 := by
          rw [Nat.pow_mod, hq₁_mod4, one_pow]; decide
        rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
        omega
    have hq₀_4 : q₀ % 4 = (2 * e₁ + 1) % 4 := by
      rw [hq₀_eq_σ, sigma_one_prime_pow hq₁'_prime]
      exact hsum_mod (2 * e₁ + 1)
    have hodd_iff : (2 * e₁ + 1) % 4 = 3 := by omega
    exact ⟨e₁ / 2, by omega⟩
  have hnv1 : ¬ (q₁ ∣ P.v) := by
    intro hq1v
    have hq₁_dvd_v2 : q₁ ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq1v (by decide : 2 ≠ 0)) 2
    obtain ⟨t, ht⟩ := hq₁_dvd_q₀_sub
    have hq₀_eq : q₀ = q₁ * t + 1 := by have := hq₂'_prime.one_le; omega
    have hid : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 =
        q₁ * (q₁ ^ 3 * t ^ 4 + 5 * q₁ ^ 2 * t ^ 3 + 10 * q₁ * t ^ 2 + 10 * t) + 6 := by
      rw [hq₀_eq]; ring
    rw [hid] at hq₁_dvd_v2
    have hq₁_dvd6 : q₁ ∣ 6 := (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq₁_dvd_v2
    have hle6 : q₁ ≤ 6 := Nat.le_of_dvd (by decide) hq₁_dvd6
    omega
  have hns1 : ¬ (q₁ ∣ P.s) := by rw [hs1]; exact hq₁'_prime.not_dvd_one
  have ha₁_eq : P.index.factorization q₁ = 2 * e₁ := a2_eq_two_mul_e0_lc2 P hq₁'_prime hns1 hnv1
  have hndvd_v_of_check : ∀ m : ℕ, 2 < m → (∀ r < m, (r ^ 4 + r ^ 3 + r ^ 2 + r + 2) % m ≠ 0) →
      ¬ (m ∣ P.v) := by
    intro m hm hcheck hmv
    have hm_dvd : m ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
      rw [← h2v2_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hmv (by decide : 2 ≠ 0)) 2
    have hmod : (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    have hq₀_mod : q₀ ≡ q₀ % m [MOD m] := (Nat.mod_modEq q₀ m).symm
    have hsum : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 ≡
        (q₀ % m) ^ 4 + (q₀ % m) ^ 3 + (q₀ % m) ^ 2 + (q₀ % m) + 2 [MOD m] :=
      ((((hq₀_mod.pow 4).add (hq₀_mod.pow 3)).add (hq₀_mod.pow 2)).add hq₀_mod).add Nat.ModEq.rfl
    change (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) % m =
      ((q₀ % m) ^ 4 + (q₀ % m) ^ 3 + (q₀ % m) ^ 2 + (q₀ % m) + 2) % m at hsum
    rw [hmod] at hsum
    exact hcheck (q₀ % m) (Nat.mod_lt q₀ (by omega)) hsum.symm
  have h5_ndvd_v : ¬ (5 ∣ P.v) := hndvd_v_of_check 5 (by decide) (by decide)
  have h7_ndvd_v : ¬ (7 ∣ P.v) := hndvd_v_of_check 7 (by decide) (by decide)
  have h11_ndvd_v : ¬ (11 ∣ P.v) := hndvd_v_of_check 11 (by decide) (by decide)
  have h13_ndvd_v : ¬ (13 ∣ P.v) := hndvd_v_of_check 13 (by decide) (by decide)
  have hu_pf : P.u.primeFactors = {q₁, q₀} := by
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    rwa [hd_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hpf
  have hp_ge13 : 13 < P.p := by
    have : 13 ^ 4 ≤ q₀ ^ 4 := Nat.pow_le_pow_left hq₀_ge13 4
    omega
  have hndvd_n_of : ∀ r : ℕ, r.Prime → r ≠ q₁ → r ≠ q₀ → r ≠ P.p → ¬ (r ∣ P.v) → ¬ (r ∣ n) := by
    intro r hr hr1 hr0 hrp hrv hrn
    rw [P.hn_eq] at hrn
    rcases hr.dvd_mul.mp hrn with hrpa | hrm2
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrpa))
    · have hrm : r ∣ P.m := hr.dvd_of_dvd_pow hrm2
      dsimp only [OddPerfectParams.m] at hrm
      rw [hs1, one_mul] at hrm
      rcases hr.dvd_mul.mp hrm with hru | hrv'
      · have hmem : r ∈ P.u.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hru, P.hu_pos.ne'⟩
        rw [hu_pf, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      · exact hrv hrv'
  have h5_ndvd_n : ¬ (5 ∣ n) :=
    hndvd_n_of 5 (by norm_num) (by omega) (by omega) (by omega) h5_ndvd_v
  have h7_ndvd_n : ¬ (7 ∣ n) :=
    hndvd_n_of 7 (by norm_num) (by omega) (by omega) (by omega) h7_ndvd_v
  have h11_ndvd_n : ¬ (11 ∣ n) :=
    hndvd_n_of 11 (by norm_num) (by omega) (by omega) (by omega) h11_ndvd_v
  have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hω_eq := (omega_n_eq_three_add_omega_v_lc2 P hs1 hpf hlt hnv1 hnv0).1
  have hωv3 : 3 ≤ omega P.v := by omega
  have h3_branch :
      (¬ (3 ∣ n) ∧ 27 ≤ omega n ∧ 24 ≤ omega P.v ∧
        23 ≤ 2 * e₁ + 1 ∧ 11 ≤ e₁ ∧ 13 ^ 22 < q₀ ∧ 13 ^ 88 < P.p) ∨
      (3 ∣ P.v ∧ q₀ % 9 = 4 ∧ q₀ % 72 = 31 ∧
        σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ q₁ ^ (2 * e₁) * q₀ ^ 3) := by
    by_cases h3n : 3 ∣ n
    · right
      have h3_dvd_v : 3 ∣ P.v := by
        by_contra h3nv
        exact hndvd_n_of 3 Nat.prime_three (by omega) (by omega) (by omega) h3nv h3n
      have h9_dvd : 9 ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
        rw [← h2v2_eq, show (9 : ℕ) = 3 ^ 2 by decide]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h3_dvd_v 2) 2
      have hmod9 : (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9_dvd
      have hq₀_mod9 : q₀ % 9 = 4 := by
        have hq₀_mod : q₀ ≡ q₀ % 9 [MOD 9] := (Nat.mod_modEq q₀ 9).symm
        have hsum : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 ≡
            (q₀ % 9) ^ 4 + (q₀ % 9) ^ 3 + (q₀ % 9) ^ 2 + (q₀ % 9) + 2 [MOD 9] :=
          ((((hq₀_mod.pow 4).add (hq₀_mod.pow 3)).add (hq₀_mod.pow 2)).add hq₀_mod).add Nat.ModEq.rfl
        change (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) % 9 =
          ((q₀ % 9) ^ 4 + (q₀ % 9) ^ 3 + (q₀ % 9) ^ 2 + (q₀ % 9) + 2) % 9 at hsum
        rw [hmod9] at hsum
        have hcheck : ∀ r < 9, (r ^ 4 + r ^ 3 + r ^ 2 + r + 2) % 9 = 0 → r = 4 := by decide
        exact hcheck (q₀ % 9) (Nat.mod_lt q₀ (by decide)) hsum.symm
      have hq₀_mod72 : q₀ % 72 = 31 := by omega
      have hS_v := card_v_primes_sigma_eq_q1_pow_lc2 hodd hperf P hα1 hs1 hpf hlt hq₀_m hp_dvd hg1
        hc₁ hnv1 hnv0 (Or.inr (by omega))
      have h3_mem_v : 3 ∈ P.v.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_v, P.hv_pos.ne'⟩
      have hσ3_dvd : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ q₁ ^ (2 * e₁) * q₀ ^ 3 := by
        have hdvd := Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) h3_mem_v
        rw [hS_v.1, ha₂_4] at hdvd
        exact hdvd
      exact ⟨h3_dvd_v, hq₀_mod9, hq₀_mod72, hσ3_dvd⟩
    · left
      have hωn27 : 27 ≤ omega n :=
        twentyseven_le_omega_of_not_three_five_seven_dvd n hodd hperf h3n h5_ndvd_n h7_ndvd_n
      have hωv24 : 24 ≤ omega P.v := by omega
      have h3_ndvd_v : ¬ (3 ∣ P.v) := by
        intro h3v
        apply h3n
        rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (by
          change 3 ∣ P.s * P.u * P.v
          exact dvd_mul_of_dvd_right h3v _) (by decide : 2 ≠ 0)) _
      have hS_v := card_v_primes_sigma_eq_q1_pow_lc2 hodd hperf P hα1 hs1 hpf hlt hq₀_m hp_dvd hg1
        hc₁ hnv1 hnv0 (Or.inl h3_ndvd_v)
      have h21_le_2e1 : 21 ≤ 2 * e₁ := by
        have h1 := hS_v.2.1
        have h2 := hS_v.2.2.1
        rw [ha₂_4] at h1
        omega
      have he₁_ge11 : 11 ≤ e₁ := by
        rcases he₁_odd with ⟨k, hk⟩
        omega
      have h23 : 23 ≤ 2 * e₁ + 1 := by omega
      have hq₀_gt : 13 ^ 22 < q₀ := by
        have hpow : 13 ^ 22 ≤ q₁ ^ (2 * e₁) := by
          calc 13 ^ 22 ≤ q₁ ^ 22 := Nat.pow_le_pow_left hq₁_ge13 22
            _ ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁'_prime.pos (by omega)
        have hσ := prime_pow_lt_sigma_lc2 hq₁'_prime (by omega : 1 ≤ 2 * e₁)
        rw [← hq₀_eq_σ] at hσ
        omega
      have hp_gt : 13 ^ 88 < P.p := by
        have hpow : (13 ^ 22) ^ 4 < q₀ ^ 4 := Nat.pow_lt_pow_left hq₀_gt (by decide : 4 ≠ 0)
        rw [← pow_mul] at hpow
        omega
      exact ⟨h3n, hωn27, hωv24, h23, he₁_ge11, hq₀_gt, hp_gt⟩
  exact ⟨hg1, hs1, hp_eq, h2v2_eq, ha₁_eq, ha₂_4, hq₀_mod8, hq₀_mod5_ne1, hq₁_mod4,
    hq₁_ge13, h2e1_prime, he₁_odd, h5_ndvd_n, h7_ndvd_n, h11_ndvd_n, h13_ndvd_v,
    hωn6, hωv3, h3_branch⟩

/-! ### Bloc 3 — *abc* à `ε = 1 / 24`, `IsLockCOmegaTwoSurvivorS1S2` & dichotomie `rad(d) < M₀ ^ 9` -/

private theorem three_lt_K_one_twentyfourth_lc2 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) : (3 : ℝ) < K (1 / 24) := by
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have hcop : Nat.Coprime 3 125 := by decide
  have habc := hABC_bound 3 125 128 (by decide) (by decide) (by decide) hcop
  have hrad_le : radical (3 * 125 * 128) ≤ 30 := by
    refine radical_le_of_primeFactors_dvd (by decide : 0 < 30) fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 3 * 125 * 128 := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hp_dvd with h3125 | h128
    · rcases hp_prime.dvd_mul.mp h3125 with h3 | h125
      · exact dvd_trans h3 (by decide : 3 ∣ 30)
      · have h5 : p ∣ 5 := hp_prime.dvd_of_dvd_pow (by simpa only [show (125 : ℕ) = 5 ^ 3 by decide] using h125)
        exact dvd_trans h5 (by decide : 5 ∣ 30)
    · have h2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow (by simpa only [show (128 : ℕ) = 2 ^ 7 by decide] using h128)
      exact dvd_trans h2 (by decide : 2 ∣ 30)
  have hrad_r : (radical (3 * 125 * 128) : ℝ) ≤ (30 : ℝ) := by exact_mod_cast hrad_le
  have hstep : ((128 : ℕ) : ℝ) < K (1 / 24) * (30 : ℝ) ^ ((25 : ℝ) / 24) := by
    have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
    rw [h25] at habc
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 25 / 24)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have hpow24 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (30 : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 = K (1 / 24) ^ 24 * (30 : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((30 : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (by norm_num)]
    have h25 : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25, Real.rpow_natCast]
  rw [hR24] at hpow24
  have hnat : 3 ^ 24 * 30 ^ 25 < 128 ^ 24 := by
    have h35 : 3 ^ 5 < 2 ^ 8 := by decide
    have h345 : 3 ^ 4 * 5 < 2 ^ 9 := by decide
    have h53 : 5 ^ 3 < 2 ^ 7 := by decide
    have h3_45 : 3 ^ 45 < 2 ^ 72 := by
      calc 3 ^ 45 = (3 ^ 5) ^ 9 := by rw [← pow_mul]
        _ < (2 ^ 8) ^ 9 := Nat.pow_lt_pow_left h35 (by decide : 9 ≠ 0)
        _ = 2 ^ 72 := by rw [← pow_mul]
    have h5_24 : 5 ^ 24 < 2 ^ 56 := by
      calc 5 ^ 24 = (5 ^ 3) ^ 8 := by rw [← pow_mul]
        _ < (2 ^ 7) ^ 8 := Nat.pow_lt_pow_left h53 (by decide : 8 ≠ 0)
        _ = 2 ^ 56 := by rw [← pow_mul]
    have hcore : 3 ^ 49 * 5 ^ 25 < 2 ^ 137 := by
      calc 3 ^ 49 * 5 ^ 25 = 3 ^ 45 * (3 ^ 4 * 5) * 5 ^ 24 := by ring
        _ < 2 ^ 72 * 2 ^ 9 * 2 ^ 56 :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3_45 h345) h5_24
        _ = 2 ^ 137 := by rw [← pow_add, ← pow_add]
    calc 3 ^ 24 * 30 ^ 25 = 2 ^ 25 * (3 ^ 49 * 5 ^ 25) := by
          rw [show (30 : ℕ) = 2 * 3 * 5 by decide]; ring
      _ < 2 ^ 25 * 2 ^ 137 := Nat.mul_lt_mul_of_pos_left hcore (pow_pos (by decide) 25)
      _ = 2 ^ 162 := (pow_add 2 25 137).symm
      _ ≤ 2 ^ 168 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 128 ^ 24 := by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
  have hreal : (3 : ℝ) ^ 24 * (30 : ℝ) ^ 25 < ((128 : ℕ) : ℝ) ^ 24 := by exact_mod_cast hnat
  have hpow_lt : (3 : ℝ) ^ 24 * (30 : ℝ) ^ 25 < K (1 / 24) ^ 24 * (30 : ℝ) ^ 25 :=
    lt_trans hreal hpow24
  have h24_lt : (3 : ℝ) ^ 24 < K (1 / 24) ^ 24 :=
    lt_of_mul_lt_mul_right hpow_lt (by positivity)
  exact lt_of_pow_lt_pow_left₀ 24 hK_pos.le h24_lt

private theorem two_mul_add_one_le_seven_mul_pow_two_lc2 (e : ℕ) (he : 3 ≤ e) :
    2 * e + 1 ≤ 7 * 2 ^ (e - 3) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow_ge1 : 1 ≤ 2 ^ (k - 3) := Nat.one_le_pow (k - 3) 2 (by decide)
    have hpow_eq : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
      rw [show k + 1 - 3 = k - 3 + 1 by omega, pow_succ']
    omega

/-- Survivants hyper-rigides `S1` (`e₀ = 1`) et `S2` (`e₀ = 2`) du Verrou C profond `ω(d) = 2` :
`P.index.primeFactors = {q₁, q₀}`, `q₁ < q₀`, `q₀` est le générateur d'Euler, `σ(q₁^(2e₁)) = q₀`,
`g = 1`, `P.s = 1`, et `e₀ ∈ {1, 2}`. -/
@[expose] def IsLockCOmegaTwoSurvivorS1S2 {n : ℕ} (P : OddPerfectParams n) : Prop :=
  ∃ q₁ q₀ : ℕ,
    P.index.primeFactors = {q₁, q₀} ∧ q₁ < q₀ ∧
    q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
    σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ ∧
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    (P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2)

/-- **[Bloc 3 — Thm 6]** Borne *abc* 3-termes de Nagell–Ljunggren (`ε = 1 / 24`, Branches 1 & 2a) :
si `q, r ≥ 3` sont premiers, `1 ≤ e`, `3 ≤ c` et `σ 1 (q ^ (2 * e)) = r ^ c`, alors
`(q ^ (2 * e + 1)) ^ 2 < K (1 / 24) ^ 27` et `q * r < K (1 / 24) ^ 9`. -/
theorem nagell_ljunggren_sigma_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r e c : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (hr3 : 3 ≤ r)
    (he : 1 ≤ e) (hc : 3 ≤ c) (hσ : σ 1 (q ^ (2 * e)) = r ^ c) :
    ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 27 ∧
    ((q * r : ℕ) : ℝ) < K (1 / 24) ^ 9 := by
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have _ := hr3
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  rw [hσ] at hgeom
  set b_abc : ℕ := (q - 1) * r ^ c
  set c_abc : ℕ := q ^ (2 * e + 1)
  have hb_pos : 0 < b_abc := Nat.mul_pos (by omega) (pow_pos hr.pos c)
  have hc_pos : 0 < c_abc := pow_pos hq.pos (2 * e + 1)
  have hcop : Nat.Coprime 1 b_abc := Nat.coprime_one_left b_abc
  have habc := hABC_bound 1 b_abc c_abc one_pos hb_pos hgeom hcop
  have hrad_le : radical (1 * b_abc * c_abc) ≤ (q - 1) * q * r := by
    rw [one_mul]
    have hrad_mul := radical_mul_le hb_pos.ne' hc_pos.ne'
    have hrad_b := radical_mul_le (by omega : q - 1 ≠ 0) (pow_ne_zero c hr.ne_zero)
    have hrad_qm1 : radical (q - 1) ≤ q - 1 :=
      Nat.le_of_dvd (by omega) (radical_dvd_self (by omega : q - 1 ≠ 0)).1
    have hrad_rc : radical (r ^ c) ≤ r :=
      le_trans (radical_pow_le c) (Nat.le_of_dvd hr.pos (radical_dvd_self hr.ne_zero).1)
    have hrad_c : radical (q ^ (2 * e + 1)) ≤ q :=
      le_trans (radical_pow_le (2 * e + 1)) (Nat.le_of_dvd hq.pos (radical_dvd_self hq.ne_zero).1)
    calc radical (b_abc * c_abc)
        ≤ radical b_abc * radical c_abc := hrad_mul
      _ ≤ (radical (q - 1) * radical (r ^ c)) * radical c_abc :=
          Nat.mul_le_mul_right _ hrad_b
      _ ≤ ((q - 1) * r) * q :=
          Nat.mul_le_mul (Nat.mul_le_mul hrad_qm1 hrad_rc) hrad_c
      _ = (q - 1) * q * r := by ring
  have hr3_le_rc : r ^ 3 ≤ r ^ c := Nat.pow_le_pow_right hr.pos hc
  have hqm1_r3_lt : (q - 1) * r ^ 3 < c_abc := by
    calc (q - 1) * r ^ 3 ≤ (q - 1) * r ^ c := Nat.mul_le_mul_left (q - 1) hr3_le_rc
      _ < 1 + (q - 1) * r ^ c := by omega
      _ = c_abc := hgeom
  have hrad_cube_lt : radical (1 * b_abc * c_abc) ^ 3 < q ^ (2 * e + 6) := by
    have hqm1_sq : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
    calc radical (1 * b_abc * c_abc) ^ 3
        ≤ ((q - 1) * q * r) ^ 3 := Nat.pow_le_pow_left hrad_le 3
      _ = (q - 1) ^ 2 * q ^ 3 * ((q - 1) * r ^ 3) := by ring
      _ < (q - 1) ^ 2 * q ^ 3 * c_abc :=
          Nat.mul_lt_mul_of_pos_left hqm1_r3_lt
            (Nat.mul_pos (pow_pos (by omega) 2) (pow_pos hq.pos 3))
      _ ≤ q ^ 2 * q ^ 3 * q ^ (2 * e + 1) :=
          Nat.mul_le_mul_right c_abc (Nat.mul_le_mul_right (q ^ 3) hqm1_sq)
      _ = q ^ (2 * e + 6) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hrad9_lt : radical (1 * b_abc * c_abc) ^ 9 < c_abc ^ 8 := by
    calc radical (1 * b_abc * c_abc) ^ 9
        = (radical (1 * b_abc * c_abc) ^ 3) ^ 3 := by rw [← pow_mul]
      _ < (q ^ (2 * e + 6)) ^ 3 := Nat.pow_lt_pow_left hrad_cube_lt (by decide : 3 ≠ 0)
      _ = q ^ (6 * e + 18) := by rw [← pow_mul]; congr 1; omega
      _ ≤ q ^ (16 * e + 8) := Nat.pow_le_pow_right hq.pos (by omega)
      _ = (q ^ (2 * e + 1)) ^ 8 := by rw [← pow_mul]; congr 1; omega
  have hrad9_r : ((radical (1 * b_abc * c_abc) : ℝ) ^ 9) < (c_abc : ℝ) ^ 8 := by
    exact_mod_cast hrad9_lt
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hpow24 := pow_lt_pow_left₀ habc (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (1 * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (1 * b_abc * c_abc) : ℝ) ^ 25 := by
    have hrad_pos : 0 ≤ (radical (1 * b_abc * c_abc) : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, ← Real.rpow_natCast ((radical (1 * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul hrad_pos]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow216 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 9 ≠ 0)
  have hL216 : ((c_abc : ℝ) ^ 24) ^ 9 = (c_abc : ℝ) ^ 16 * (c_abc : ℝ) ^ 200 := by
    rw [← pow_mul, ← pow_add]
  have hR216 : (K (1 / 24) ^ 24 * (radical (1 * b_abc * c_abc) : ℝ) ^ 25) ^ 9 <
      K (1 / 24) ^ 216 * (c_abc : ℝ) ^ 200 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show (radical (1 * b_abc * c_abc) : ℝ) ^ (25 * 9) =
      ((radical (1 * b_abc * c_abc) : ℝ) ^ 9) ^ 25 by rw [← pow_mul, mul_comm]]
    have hlt25 : ((radical (1 * b_abc * c_abc) : ℝ) ^ 9) ^ 25 < ((c_abc : ℝ) ^ 8) ^ 25 :=
      pow_lt_pow_left₀ hrad9_r (by positivity) (by decide : 25 ≠ 0)
    have hc200 : ((c_abc : ℝ) ^ 8) ^ 25 = (c_abc : ℝ) ^ 200 := by rw [← pow_mul]
    rw [hc200] at hlt25
    exact mul_lt_mul_of_pos_left hlt25 (pow_pos hK_pos 216)
  rw [hL216] at hpow216
  have hc16_lt : (c_abc : ℝ) ^ 16 < K (1 / 24) ^ 216 :=
    lt_of_mul_lt_mul_right (lt_trans hpow216 hR216) (pow_nonneg (Nat.cast_nonneg _) 200)
  have hpow8_lt : ((c_abc : ℝ) ^ 2) ^ 8 < (K (1 / 24) ^ 27) ^ 8 := by
    rw [← pow_mul, ← pow_mul]
    exact hc16_lt
  have hpart1 : ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 27 :=
    lt_of_pow_lt_pow_left₀ 8 (pow_nonneg hK_pos.le 27) hpow8_lt
  have hq3_le : q ^ 3 ≤ c_abc := Nat.pow_le_pow_right hq.pos (by omega)
  have hr3_lt : r ^ 3 < c_abc := by
    have h2qm1 : 2 ≤ q - 1 := by omega
    calc r ^ 3 = 1 * r ^ 3 := (one_mul _).symm
      _ < (q - 1) * r ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hr.pos 3)
      _ < c_abc := hqm1_r3_lt
  have hqr3_lt : (q * r) ^ 3 < c_abc ^ 2 := by
    calc (q * r) ^ 3 = q ^ 3 * r ^ 3 := by ring
      _ < q ^ 3 * c_abc := Nat.mul_lt_mul_of_pos_left hr3_lt (pow_pos hq.pos 3)
      _ ≤ c_abc * c_abc := Nat.mul_le_mul_right c_abc hq3_le
      _ = c_abc ^ 2 := by ring
  have hqr3_r : ((q * r : ℕ) : ℝ) ^ 3 < (c_abc : ℝ) ^ 2 := by exact_mod_cast hqr3_lt
  have hqr_cube : ((q * r : ℕ) : ℝ) ^ 3 < (K (1 / 24) ^ 9) ^ 3 := by
    rw [← pow_mul]
    exact lt_trans hqr3_r hpart1
  have hpart2 : ((q * r : ℕ) : ℝ) < K (1 / 24) ^ 9 :=
    lt_of_pow_lt_pow_left₀ 3 (pow_nonneg hK_pos.le 9) hqr_cube
  exact ⟨hpart1, hpart2⟩

/-- **[Bloc 3 — Thm 7]** Borne *abc* 3-termes unifiée de Branche 2b (`q₀ = q₂`, `c₁ = 1`, `3 ≤ e₀`,
couvrant simultanément `g = 1` et `1 < g` via le Modèle 1) :
`q₀ ^ 18 < K (1 / 24) ^ 24 * 7 ^ 25` et, dès `K (1 / 24) < M₀`, `radical P.index < M₀ ^ 9`. -/
theorem omega_two_branch2b_ge_three_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : 3 ≤ P.m.factorization q₀) :
    (q₀ : ℝ) ^ 18 < K (1 / 24) ^ 24 * (7 : ℝ) ^ 25 ∧
    (∀ M₀ : ℕ, K (1 / 24) < (M₀ : ℝ) → radical P.index < M₀ ^ 9) := by
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  obtain ⟨q₁', q₂', q₀', _, hq₂'_prime, _, hq₀'_odd, hq₁'_lt_q₂', hpf', hrad',
    hq₀'_m, hp_dvd', _, _, hq₀'_eq2⟩ :=
    alpha_one_omega_two_generator_collapse n hodd hperf P hα1 hω2
  obtain ⟨hq₁'_eq, hq₂'_eq⟩ := pair_eq_of_lt_lc2 hq₁'_lt_q₂' hlt (hpf'.symm.trans hpf)
  rw [hq₁'_eq] at hq₀'_eq2
  rw [hq₂'_eq] at hq₂'_prime hq₀'_odd hq₀'_eq2
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀'_eq : q₀' = q₀ := (huniq q₀' hq₀'_m hp_dvd').trans (huniq q₀ hq₀_m hp_dvd).symm
  obtain ⟨_, c₁', hc₁'_eq, _, _, _, hc₁'_imp⟩ := hq₀'_eq2 hq₀'_eq
  rw [hq₀'_eq] at hc₁'_imp
  have hc₁_1 : c₁' = 1 :=
    Nat.pow_right_injective hq₂'_prime.one_lt (by dsimp only; rw [← hc₁'_eq, hc₁, pow_one])
  obtain ⟨_, _, hq₀_ge13, hq₁_dvd_q₀_sub, _, hg_le_2e01, _, _, _, hs_1_or_q1, _, hcop⟩ :=
    hc₁'_imp hc₁_1
  set e₀ : ℕ := P.m.factorization q₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  set a_abc : ℕ := g * (q₀ - 1) - 1
  set b_abc : ℕ := q₀ ^ (2 * e₀ + 1)
  set c_abc : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hb_pos : 0 < b_abc := pow_pos hq₂'_prime.pos (2 * e₀ + 1)
  have hc_pos : 0 < c_abc :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg_pos) (by omega)) P.hs_pos)
      (pow_pos P.hv_pos 2)
  have habc := hABC_bound a_abc b_abc c_abc ha_ge1 hb_pos habc_eq hcop
  have hgpsv2_lt : g * P.s * P.v ^ 2 < q₀ ^ (2 * e₀) := by
    have hmul : 6 * (q₀ - 1) * (g * P.s * P.v ^ 2) < 6 * (q₀ - 1) * q₀ ^ (2 * e₀) := by
      have h3g_mul : 3 * g * (q₀ - 1) < (q₀ - 1) * q₀ ^ (2 * e₀) := by
        rw [mul_comm (q₀ - 1)]
        exact Nat.mul_lt_mul_of_pos_right h3g_lt (by omega : 0 < q₀ - 1)
      calc 6 * (q₀ - 1) * (g * P.s * P.v ^ 2)
          = 3 * (2 * g * (q₀ - 1) * P.s * P.v ^ 2) := by ring
        _ = 3 * ((g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1)) := by rw [habc_eq]
        _ ≤ 3 * g * (q₀ - 1) + 3 * q₀ ^ (2 * e₀ + 1) := by
            calc 3 * ((g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1))
                ≤ 3 * (g * (q₀ - 1) + q₀ ^ (2 * e₀ + 1)) :=
                  Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.sub_le _ 1) _)
              _ = 3 * g * (q₀ - 1) + 3 * q₀ ^ (2 * e₀ + 1) := by ring
        _ < (q₀ - 1) * q₀ ^ (2 * e₀) + 3 * (q₀ * q₀ ^ (2 * e₀)) := by
            rw [pow_succ']; exact Nat.add_lt_add_right h3g_mul _
        _ = (4 * q₀ - 1) * q₀ ^ (2 * e₀) := by
            have : (q₀ - 1) * q₀ ^ (2 * e₀) + 3 * (q₀ * q₀ ^ (2 * e₀)) =
                (q₀ - 1 + 3 * q₀) * q₀ ^ (2 * e₀) := by ring
            rw [this]
            congr 1
            omega
        _ < (6 * (q₀ - 1)) * q₀ ^ (2 * e₀) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq₂'_prime.pos (2 * e₀))
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hv_lt : P.v < q₀ ^ e₀ := by
    have hv2_lt : P.v ^ 2 < (q₀ ^ e₀) ^ 2 := by
      calc P.v ^ 2 = 1 * 1 * P.v ^ 2 := by ring
        _ ≤ g * P.s * P.v ^ 2 :=
            Nat.mul_le_mul_right (P.v ^ 2) (Nat.mul_le_mul hg_pos P.hs_pos)
        _ < q₀ ^ (2 * e₀) := hgpsv2_lt
        _ = (q₀ ^ e₀) ^ 2 := by rw [← pow_mul, mul_comm]
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hv2_lt
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
    obtain ⟨t, ht⟩ := hq₀'_odd
    exact ⟨t, by omega⟩
  have hrad_coeff : radical (2 * g * (q₀ - 1) * P.s) ≤ q₀ - 1 := by
    refine radical_le_of_primeFactors_dvd (by omega : 0 < q₀ - 1) fun r hr ↦ ?_
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ 2 * g * (q₀ - 1) * P.s := Nat.dvd_of_mem_primeFactors hr
    rcases hr_prime.dvd_mul.mp hr_dvd with h2gq | hs_dvd
    · rcases hr_prime.dvd_mul.mp h2gq with h2g | hqm1
      · rcases hr_prime.dvd_mul.mp h2g with h2 | hg_dvd
        · exact dvd_trans h2 h2_dvd_qm1
        · obtain ⟨b, hb_eq, _⟩ := (hq₀'_eq2 hq₀'_eq).1
          rw [hq₀'_eq] at hb_eq
          change r ∣ eulerGeneratorCofactor P q₀ at hg_dvd
          rw [hb_eq] at hg_dvd
          exact dvd_trans (hr_prime.dvd_of_dvd_pow hg_dvd) hq₁_dvd_q₀_sub
      · exact hqm1
    · rcases hs_1_or_q1 with hs1 | hsq1
      · rw [hs1] at hs_dvd
        exact absurd hs_dvd hr_prime.not_dvd_one
      · rw [hsq1] at hs_dvd
        exact dvd_trans hs_dvd hq₁_dvd_q₀_sub
  have hrad_le : radical (a_abc * b_abc * c_abc) ≤ a_abc * q₀ * (q₀ - 1) * P.v := by
    have hcoeff_pos : 2 * g * (q₀ - 1) * P.s ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hg_pos.ne') (by omega)) P.hs_pos.ne'
    have hrad_ab : radical (a_abc * b_abc) ≤ a_abc * q₀ := by
      calc radical (a_abc * b_abc)
          ≤ radical a_abc * radical b_abc := radical_mul_le (by omega) hb_pos.ne'
        _ ≤ a_abc * q₀ := Nat.mul_le_mul
            (Nat.le_of_dvd ha_ge1 (radical_dvd_self (by omega)).1)
            (le_trans (radical_pow_le (2 * e₀ + 1))
              (Nat.le_of_dvd hq₂'_prime.pos (radical_dvd_self hq₂'_prime.ne_zero).1))
    have hrad_c : radical c_abc ≤ (q₀ - 1) * P.v := by
      have hc_eq : c_abc = (2 * g * (q₀ - 1) * P.s) * P.v ^ 2 := rfl
      rw [hc_eq]
      calc radical ((2 * g * (q₀ - 1) * P.s) * P.v ^ 2)
          ≤ radical (2 * g * (q₀ - 1) * P.s) * radical (P.v ^ 2) :=
            radical_mul_le hcoeff_pos (pow_ne_zero 2 P.hv_pos.ne')
        _ ≤ (q₀ - 1) * P.v := Nat.mul_le_mul hrad_coeff
            (le_trans (radical_pow_le 2) (Nat.le_of_dvd P.hv_pos (radical_dvd_self P.hv_pos.ne').1))
    calc radical (a_abc * b_abc * c_abc)
        ≤ radical (a_abc * b_abc) * radical c_abc :=
          radical_mul_le (mul_ne_zero (by omega) hb_pos.ne') hc_pos.ne'
      _ ≤ (a_abc * q₀) * ((q₀ - 1) * P.v) := Nat.mul_le_mul hrad_ab hrad_c
      _ = a_abc * q₀ * (q₀ - 1) * P.v := by ring
  have hrad_lt_g : radical (a_abc * b_abc * c_abc) < g * q₀ ^ (e₀ + 3) := by
    have ha_lt : a_abc < g * q₀ := by
      calc a_abc = g * (q₀ - 1) - 1 := rfl
        _ < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos (by omega)) one_pos
        _ < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
    have hqm1_lt : q₀ - 1 < q₀ := by omega
    calc radical (a_abc * b_abc * c_abc)
        ≤ a_abc * q₀ * (q₀ - 1) * P.v := hrad_le
      _ < (g * q₀) * q₀ * q₀ * q₀ ^ e₀ := by
          have h1 : a_abc * q₀ < g * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right ha_lt hq₂'_prime.pos
          have h2 : a_abc * q₀ * (q₀ - 1) < g * q₀ * q₀ * q₀ :=
            Nat.mul_lt_mul'' h1 hqm1_lt
          exact Nat.mul_lt_mul'' h2 hv_lt
      _ = g * q₀ ^ (e₀ + 3) := by ring
  have hrad_lt_7 : radical (a_abc * b_abc * c_abc) < 7 * 2 ^ (e₀ - 3) * q₀ ^ (e₀ + 3) := by
    refine lt_of_lt_of_le hrad_lt_g ?_
    exact Nat.mul_le_mul_right _
      (le_trans hg_le_2e01 (two_mul_add_one_le_seven_mul_pow_two_lc2 e₀ he₀))
  have hrad3_lt : radical (a_abc * b_abc * c_abc) ^ 3 < 7 ^ 3 * q₀ ^ (4 * e₀ + 6) := by
    have h8_le : 8 ^ (e₀ - 3) ≤ q₀ ^ (e₀ - 3) := Nat.pow_le_pow_left (by omega) (e₀ - 3)
    calc radical (a_abc * b_abc * c_abc) ^ 3
        < (7 * 2 ^ (e₀ - 3) * q₀ ^ (e₀ + 3)) ^ 3 :=
          Nat.pow_lt_pow_left hrad_lt_7 (by decide : 3 ≠ 0)
      _ = 7 ^ 3 * (2 ^ 3) ^ (e₀ - 3) * q₀ ^ (3 * e₀ + 9) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (e₀ - 3) 3]
          congr 2; ring
      _ ≤ 7 ^ 3 * q₀ ^ (e₀ - 3) * q₀ ^ (3 * e₀ + 9) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (7 ^ 3) h8_le)
      _ = 7 ^ 3 * q₀ ^ (4 * e₀ + 6) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hc_ge_b : (b_abc : ℝ) < (c_abc : ℝ) := by
    have : b_abc < c_abc := by rw [← habc_eq]; omega
    exact_mod_cast this
  have hstep : (b_abc : ℝ) < K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24) :=
    lt_trans hc_ge_b habc
  have hpow72 := pow_lt_pow_left₀ hstep (Nat.cast_nonneg _) (by decide : 72 ≠ 0)
  have hR72 : (K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 72 =
      K (1 / 24) ^ 72 * ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 3) ^ 25 := by
    have hrad_nn : 0 ≤ (radical (a_abc * b_abc * c_abc) : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 72,
      ← Real.rpow_mul hrad_nn]
    have h75 : (25 : ℝ) / 24 * (72 : ℕ) = (75 : ℕ) := by norm_num
    rw [h75, Real.rpow_natCast, ← pow_mul]
  rw [hR72] at hpow72
  have hrad3_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 3 < (7 : ℝ) ^ 3 * (q₀ : ℝ) ^ (4 * e₀ + 6) := by
    exact_mod_cast hrad3_lt
  have hpow25 := pow_lt_pow_left₀ hrad3_r (by positivity) (by decide : 25 ≠ 0)
  have hR_bound : K (1 / 24) ^ 72 * ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 3) ^ 25 <
      (K (1 / 24) ^ 72 * (7 : ℝ) ^ 75) * (q₀ : ℝ) ^ (100 * e₀ + 150) := by
    have h1 : ((7 : ℝ) ^ 3 * (q₀ : ℝ) ^ (4 * e₀ + 6)) ^ 25 =
        (7 : ℝ) ^ 75 * (q₀ : ℝ) ^ (100 * e₀ + 150) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 2; omega
    rw [h1] at hpow25
    have h2 := mul_lt_mul_of_pos_left hpow25 (pow_pos hK_pos 72)
    simpa only [mul_assoc] using h2
  have hL72 : (b_abc : ℝ) ^ 72 = (q₀ : ℝ) ^ (44 * e₀ - 78) * (q₀ : ℝ) ^ (100 * e₀ + 150) := by
    dsimp only [b_abc]
    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hL72] at hpow72
  have hq₀_pow : (q₀ : ℝ) ^ (44 * e₀ - 78) < K (1 / 24) ^ 72 * (7 : ℝ) ^ 75 :=
    lt_of_mul_lt_mul_right (lt_trans hpow72 hR_bound) (pow_nonneg (Nat.cast_nonneg _) _)
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₂'_prime.one_le
  have hq₀_54 : (q₀ : ℝ) ^ 54 < K (1 / 24) ^ 72 * (7 : ℝ) ^ 75 :=
    lt_of_le_of_lt (pow_le_pow_right₀ hq₀_ge1 (by omega)) hq₀_pow
  have hcube : ((q₀ : ℝ) ^ 18) ^ 3 < (K (1 / 24) ^ 24 * (7 : ℝ) ^ 25) ^ 3 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact hq₀_54
  have hpart1 : (q₀ : ℝ) ^ 18 < K (1 / 24) ^ 24 * (7 : ℝ) ^ 25 :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
  refine ⟨hpart1, fun M₀ hM₀ ↦ ?_⟩
  have h3_lt_M₀ : (3 : ℝ) < (M₀ : ℝ) := lt_trans (three_lt_K_one_twentyfourth_lc2 K hABC) hM₀
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h3n : 3 < M₀ := Nat.cast_lt.mp h3_lt_M₀
    omega
  have h7_5 : 7 ^ 5 < 3 ^ 9 := by decide
  have h7_25 : 7 ^ 25 < M₀ ^ 57 := by
    calc 7 ^ 25 = (7 ^ 5) ^ 5 := by rw [← pow_mul]
      _ < (3 ^ 9) ^ 5 := Nat.pow_lt_pow_left h7_5 (by decide : 5 ≠ 0)
      _ = 3 ^ 45 := by rw [← pow_mul]
      _ ≤ 3 ^ 57 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ M₀ ^ 57 := Nat.pow_le_pow_left (by omega) 57
  have h7_25_r : (7 : ℝ) ^ 25 < (M₀ : ℝ) ^ 57 := by exact_mod_cast h7_25
  have hK24_lt : K (1 / 24) ^ 24 < (M₀ : ℝ) ^ 24 :=
    pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 24 ≠ 0)
  have hq₀18_lt : (q₀ : ℝ) ^ 18 < ((M₀ ^ 9 : ℕ) : ℝ) ^ 9 := by
    calc (q₀ : ℝ) ^ 18 < K (1 / 24) ^ 24 * (7 : ℝ) ^ 25 := hpart1
      _ < (M₀ : ℝ) ^ 24 * (M₀ : ℝ) ^ 57 :=
          mul_lt_mul'' hK24_lt h7_25_r (pow_nonneg hK_pos.le 24) (by positivity)
      _ = (M₀ : ℝ) ^ 81 := (pow_add (M₀ : ℝ) 24 57).symm
      _ = ((M₀ ^ 9 : ℕ) : ℝ) ^ 9 := by rw [Nat.cast_pow, ← pow_mul]
  have hrad_lt_q₀2 : radical P.index < q₀ ^ 2 := by
    rw [hq₁'_eq, hq₂'_eq] at hrad'
    rw [hrad']
    calc q₁ * q₀ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hlt hq₂'_prime.pos
      _ = q₀ ^ 2 := (sq q₀).symm
  have hrad9_lt : ((radical P.index : ℕ) : ℝ) ^ 9 < ((M₀ ^ 9 : ℕ) : ℝ) ^ 9 := by
    have h1 : ((radical P.index : ℕ) : ℝ) ^ 9 < (q₀ : ℝ) ^ 18 := by
      have hnat9 : radical P.index ^ 9 < (q₀ ^ 2) ^ 9 :=
        Nat.pow_lt_pow_left hrad_lt_q₀2 (by decide : 9 ≠ 0)
      rw [← pow_mul] at hnat9
      exact_mod_cast hnat9
    exact lt_trans h1 hq₀18_lt
  exact Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 9 (Nat.cast_nonneg _) hrad9_lt)

/-- **[Bloc 3 — Thm 8]** Dichotomie globale sur toute la strate `α = 1 ∧ ω(d) = 2` :
sous `EffectiveABCConjectureStmt K` et `K (1 / 24) < M₀`, soit `radical P.index < M₀ ^ 9`,
soit `P` appartient à l'un des deux survivants hyper-rigides `IsLockCOmegaTwoSurvivorS1S2 P`. -/
theorem alpha_one_omega_two_radical_bound_or_s1_s2 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    radical P.index < M₀ ^ 9 ∨ IsLockCOmegaTwoSurvivorS1S2 P := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hm_pos := m_pos_lc2 P
  have hd_pos := index_pos_lc2 P
  obtain ⟨q₁, q₂, q₀, hq₁_prime, hq₂_prime, hq₁_odd, hq₂_odd, hlt, hpf, hrad,
    hq₀_m, hp_dvd, hq₀_cases, hq₀_eq1, hq₀_eq2⟩ :=
    alpha_one_omega_two_generator_collapse n hodd hperf P hα1 hω2
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_prime.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂_prime.two_le; have := Nat.odd_iff.mp hq₂_odd; omega
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq₁_m : q₁ ∈ P.m.primeFactors := by
    have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; exact Finset.mem_insert_self q₁ {q₂}
    exact Nat.mem_primeFactors.mpr
      ⟨hq₁_prime, hq₁_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_dvd_m2),
        hm_pos.ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := by
    have hq₂_d : q₂ ∈ P.index.primeFactors := by
      rw [hpf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    exact Nat.mem_primeFactors.mpr
      ⟨hq₂_prime, hq₂_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_dvd_m2),
        hm_pos.ne'⟩
  have he₁_pos : 1 ≤ P.m.factorization q₁ :=
    (hq₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have he₂_pos : 1 ≤ P.m.factorization q₂ :=
    (hq₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  have hM₀_pow9 : K (1 / 24) ^ 9 < ((M₀ ^ 9 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 9 ≠ 0)
  rcases hq₀_cases with hq01 | hq02
  · obtain ⟨b, hb_eq, _, hb_ge3, _⟩ := hq₀_eq1 hq01
    have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hq₂_prime hq₂_ge3 hq₁_prime hq₁_ge3
      he₂_pos hb_ge3 hb_eq).2
    rw [mul_comm q₂ q₁, ← hrad] at hnl
    exact Or.inl (Nat.cast_lt.mp (lt_trans hnl hM₀_pow9))
  · obtain ⟨_, c₁, hc₁_eq, hc₁_odd, hc₁_ge1, _, hc₁_imp⟩ := hq₀_eq2 hq02
    have hp_dvd2 : P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := hq02 ▸ hp_dvd
    by_cases hc₁_1 : c₁ = 1
    · have hc₁' : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₂ := by rw [hc₁_eq, hc₁_1, pow_one]
      by_cases he₀3 : 3 ≤ P.m.factorization q₂
      · exact Or.inl ((omega_two_branch2b_ge_three_abc_bound K hABC n hodd hperf P hα1 hω2
          hpf hlt (hq02 ▸ hq₀_m) hp_dvd2 hc₁' he₀3).2 M₀ hM₀)
      · have ⟨hg1, hs1, he12⟩ := alpha_one_omega_two_kill_s3_s4 n hodd hperf P hα1 hω2
          hpf hlt (hq02 ▸ hq₀_m) hp_dvd2 hc₁' (by omega)
        exact Or.inr ⟨q₁, q₂, hpf, hlt, hq02 ▸ hq₀_m, hp_dvd2, hc₁', hg1, hs1, he12⟩
    · have hc₁_ge3 : 3 ≤ c₁ := by
        rcases hc₁_odd with ⟨t, ht⟩
        omega
      have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hq₁_prime hq₁_ge3 hq₂_prime hq₂_ge3
        he₁_pos hc₁_ge3 hc₁_eq).2
      rw [← hrad] at hnl
      exact Or.inl (Nat.cast_lt.mp (lt_trans hnl hM₀_pow9))

/-! ### Bloc 4 — Finitude 4-variantes, réduction anti-`IMP-12` & filtre anti-*spoof* -/

private theorem exists_effective_abc_of_abc_lc2 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-- **[Bloc 4 — Thm 9]** Borne effective et finitude sous les 4 variantes *abc* (`EffectiveABC`,
`ABC`, `NTermABC` et `BakerExplicitABC`) de toute la strate `α = 1 ∧ ω(d) = 2` hors des deux
survivants `{S1, S2}` (et donc en particulier de tout `1 < g` et tout `P.s ≠ 1`). -/
theorem alpha_one_omega_two_non_s1_s2_finite_of_abc :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite) ∧
    (BakerExplicitABCStmt →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite) := by
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite := by
    intro K hABC
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
    obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (M₀ ^ 9)
    have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B := by
      intro n hodd hperf P hα1 hω2 hnot_surv
      rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
        hrad_lt | hsurv
      · exact hB n hodd hperf P (le_of_lt hrad_lt)
      · exact absurd hsurv hnot_surv
    have hfin1 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite := by
      refine (Set.finite_lt_nat B).subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω2, hnot_surv⟩
      exact hbound n hodd hperf P hα1 hω2 hnot_surv
    have hfin2 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite := by
      refine hfin1.subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω2, q₀, hq₀, hp_dvd, hg_gt1⟩
      refine ⟨hodd, hperf, P, hα1, hω2, ?_⟩
      intro hsurv
      obtain ⟨_, q₀', _, _, hq₀'_m, hp_dvd', _, hg1', _, _⟩ := hsurv
      obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hq₀_eq : q₀' = q₀ := (huniq q₀' hq₀'_m hp_dvd').trans (huniq q₀ hq₀ hp_dvd).symm
      rw [hq₀_eq] at hg1'
      omega
    exact ⟨⟨B, hbound⟩, hfin1, hfin2⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ ?_, fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_lc2 hABC
    exact ⟨(heff K hEff).2.1, (heff K hEff).2.2⟩
  · have hEff := effective_abc_of_nterm_abc K hNT
    exact ⟨(heff (K 3) hEff).1, (heff (K 3) hEff).2.1⟩
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact ⟨(heff K hEff).1, (heff K hEff).2.1⟩

/-- **[Bloc 4 — Thm 10 (Réduction globale anti-`IMP-12` pour `T8`)]** :
sous `EffectiveABCConjectureStmt K` et une **unique** borne finie `GoalNoOddPerfectBelowStmt B`,
réduit intégralement la strate `α = 1 ∧ ω(d) = 2` (sans aucune hypothèse `B₀, Q₁, Q, R, S, M`)
aux seuls deux survivants hyper-rigides `S1` et `S2`. -/
theorem no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega2_s1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      ∀ q₁ q₀ : ℕ, P.index.primeFactors = {q₁, q₀} → q₁ < q₀ →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        eulerGeneratorCofactor P q₀ = 1 → P.s = 1 → P.m.factorization q₀ = 1 →
        ¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n → 24 ≤ omega P.v →
        47 ≤ 2 * P.m.factorization q₁ + 1 → 13 ^ 46 < q₀ → 13 ^ 92 < P.p → False)
    (hResC_omega2_s2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      ∀ q₁ q₀ : ℕ, P.index.primeFactors = {q₁, q₀} → q₁ < q₀ →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        eulerGeneratorCofactor P q₀ = 1 → P.s = 1 → P.m.factorization q₀ = 2 →
        q₀ % 8 = 7 → q₁ % 4 = 1 → 13 ≤ q₁ → Odd (P.m.factorization q₁) →
        ¬ (5 ∣ n) → ¬ (7 ∣ n) → ¬ (11 ∣ n) → ¬ (13 ∣ P.v) →
        6 ≤ omega n → 3 ≤ omega P.v → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_alpha_one_strata K hABC a b hb_pos hab R S
    B₁ B_p B₂ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_A hB_s hB_sB hB_sA hB_C hBelow hResB ?_
    hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  intro n hodd hperf P hα1 hp_lt hrad hω2
  rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
    hrad_lt | hsurv
  · omega
  · obtain ⟨q₁, q₀, hpf, hlt, hq₀_m, hp_dvd, hc₁, _, _, he12⟩ := hsurv
    rcases he12 with he1 | he2
    · obtain ⟨hg1, hs1, _, _, _, _, h3, h5, h7, hωn27, hωv24, _, _, _, _, _, _, h47, _,
        hq₀_gt, hp_gt, _⟩ :=
        alpha_one_omega_two_survivor_s1_structure n hodd hperf P hα1 hω2 hpf hlt
          hq₀_m hp_dvd hc₁ he1
      exact hResC_omega2_s1 n hodd hperf P hα1 hp_lt hrad hω2 q₁ q₀ hpf hlt hq₀_m hp_dvd
        hc₁ hg1 hs1 he1 h3 h5 h7 hωn27 hωv24 h47 hq₀_gt hp_gt
    · obtain ⟨hg1, hs1, _, _, _, _, hq₀_mod8, _, hq₁_mod4, hq₁_ge13, _, he₁_odd,
        h5, h7, h11, h13, hωn6, hωv3, _⟩ :=
        alpha_one_omega_two_survivor_s2_structure n hodd hperf P hα1 hω2 hpf hlt
          hq₀_m hp_dvd hc₁ he2
      exact hResC_omega2_s2 n hodd hperf P hα1 hp_lt hrad hω2 q₁ q₀ hpf hlt hq₀_m hp_dvd
        hc₁ hg1 hs1 he2 hq₀_mod8 hq₁_mod4 hq₁_ge13 he₁_odd h5 h7 h11 h13 hωn6 hωv3

/-- **[Bloc 4 — Thm 11 (Filtre anti-*spoof*, 100 % symbolique `IMP-04`)]** :
vérifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`)
et les témoins numériques des théorèmes 1–5 (`σ 1 (3 ^ 2) = 13`, `v₃(σ 1 (13 ^ 2)) = 1 = v₃(3)`,
`σ 1 (5 ^ 2) = 31`, `σ 1 (31 ^ 4) = 5 * 190861`, et encadrement `71 ^ 2 < 5157 < 72 ^ 2`). -/
theorem descartesSpoof_lock_c_omega_two_deep_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    σ 1 (3 ^ 2) = 13 ∧
    σ 1 (13 ^ 2) = 3 * 61 ∧
    (σ 1 (13 ^ 2)).factorization 3 = 1 ∧
    (2 * 1 + 1).factorization 3 = 1 ∧
    (13 ^ 2 + 13 + 4) % 9 = 6 ∧
    σ 1 (5 ^ 2) = 31 ∧
    σ 1 (31 ^ 4) = 5 * 190861 ∧
    (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 6) % 25 = 10 ∧
    13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 2 = 6 * 5157 ∧
    71 ^ 2 < 5157 ∧ 5157 < 72 ^ 2 := by
  have htight := descartesSpoof_lock_c_strata_tight_filter
  have hσ3 : σ 1 (3 ^ 2) = 13 := by
    rw [sigma_one_prime_pow Nat.prime_three, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    decide
  have hσ13 : σ 1 (13 ^ 2) = 3 * 61 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    decide
  have hfact13 : (σ 1 (13 ^ 2)).factorization 3 = 1 := by
    rw [hσ13, Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 61))]
  have hfact3 : (2 * 1 + 1).factorization 3 = 1 := by
    rw [show (2 * 1 + 1 : ℕ) = 3 by decide, Nat.prime_three.factorization_self]
  have hσ5 : σ 1 (5 ^ 2) = 31 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    decide
  have hσ31 : σ 1 (31 ^ 4) = 5 * 190861 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 31), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    decide
  exact ⟨htight.1, htight.2.2.2.2.1, htight.2.2.2.2.2.1, htight.2.2.2.2.2.2.1,
    hσ3, hσ13, hfact13, hfact3, by decide, hσ5, hσ31, by decide, by decide,
    by decide, by decide⟩

end Strategy.Proofs
