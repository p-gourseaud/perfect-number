module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
import Strategy.Proofs.LockCOmegaThreeEoFourComplete
import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2

/-!
# Verrou C (`P.α = 1`, `ω(d) = 3`, `e₀ = 4`, TOUT `q₀`) — Clôture complète `100 %` (`T29a`)

Complète `T28a` (`q₀ = q_max`) et `T12.1` (`2 ≤ e_max`) par la clôture totale du **Secteur 2**
(`q₀ < q_max ∧ e_max = 1`) à `e₀ = 4`, sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`,
**coût strictement NUL** sur `hR_v10 := max (max (9^21 * M₀^33) (M₉₆^169)) (M₄₈₀^745)` et sur `B`
dans `AssemblyStatusV10` / `V11`) :
1. Socle pur `ℕ` Secteur 2 (`sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat`,
   `sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat`,
   `sector2_v1_eb1_ab1_e0_four_impossible_pure_nat`) ;
2. Les `5` moteurs *abc* (`sector2_phi3_prime_pow_n24_abc`, `sector2_e3_threshold_n96_abc`,
   `sector2_e0_four_caseA_branchA1_n96_abc`, `sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc`,
   `sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc`) ;
3. **`alpha_one_omega_three_e0_four_all_q0_complete_abc`** : clôture `100 %` de `e₀ = 4` sur TOUT
   `ω(P.index) = 3` (tous `q₀`, tous `g ≥ 1`), à coût nul sur `hR_v10` ;
4. **`assembly_v10_e0_four_all_q0_bridge`** : pont exact à coût nul éliminant `e₀ = 4` de
   `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10` **sans** `q₀ = q_max` ;
5. Finitude 4-variantes *abc* (`alpha_one_omega_three_e0_four_all_q0_finite_of_abc`) et
   filtre anti-*spoof* (`descartesSpoof_and_t29a_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Auxiliaires privés (`_t29a`) -/

private theorem m_pos_t29a {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t29a {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_t29a {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_t29a {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_t29a hodd hd_dvd_n

private theorem sigma_prime_pow_pos_t29a {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem pow_lt_sigma_t29a {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_two_eq_t29a {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem sigma_prime_pow_mod_self_t29a {q e : ℕ} (hq : q.Prime) :
    σ 1 (q ^ (2 * e)) % q = 1 := by
  have h1 : σ 1 (q ^ (2 * e)) = 1 + q * ∑ i ∈ Finset.range (2 * e), q ^ i := by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

private theorem not_nine_dvd_phi3_t29a (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro h
  have hz : ((x ^ 2 + x + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h
  push_cast at hz
  exact (by decide : ∀ y : ZMod 9, y ^ 2 + y + 1 ≠ 0) (x : ZMod 9) hz

private theorem prime_mod_three_eq_one_of_dvd_phi3_t29a {p x : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (hdvd : p ∣ x ^ 2 + x + 1) : p % 3 = 1 := by
  have h2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd : Odd (x ^ 2 + x + 1) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
      · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h0 ↦ hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm)
    omega
  rcases hp_mod with h1 | h2m
  · exact h1
  · exfalso
    have hq0 : x ≠ 0 := by
      rintro rfl
      have h1 : p ∣ 1 := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hdvd
      exact hp.not_dvd_one h1
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hq0
    have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx1
    have h3 : p ∣ x ^ 3 - 1 := by
      have hid : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by zify [hx3, hx1]; ring
      rw [hid]; exact dvd_mul_of_dvd_right hdvd _
    have hnd : ¬ p ∣ x := by
      intro hpx
      have h1 : p ∣ x * (x + 1) := dvd_mul_of_dvd_left hpx _
      have h2' : p ∣ 1 := (Nat.dvd_add_right h1).mp
        (by simpa only [sq, mul_add, mul_one] using hdvd)
      exact hp.not_dvd_one h2'
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hflt : x ^ (p - 1) ≡ 1 [MOD p] := by
      simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
    have hx3m : x ^ 3 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hx3).mpr h3).symm
    have hsp : p - 1 = 3 * ((p - 1) / 3) + 1 := by have := hp.two_le; omega
    have hxm1 : x ≡ 1 [MOD p] := by
      have hpow : x ^ (p - 1) ≡ x [MOD p] := by
        rw [hsp, pow_add, pow_mul, pow_one]
        have h1 : (x ^ 3) ^ ((p - 1) / 3) ≡ 1 [MOD p] := by
          simpa only [one_pow] using hx3m.pow ((p - 1) / 3)
        simpa only [one_mul] using h1.mul_right x
      exact hpow.symm.trans hflt
    have hphi : x ^ 2 + x + 1 ≡ 3 [MOD p] := by
      have hsq : x ^ 2 ≡ 1 [MOD p] := by simpa only [one_pow] using hxm1.pow 2
      exact (hsq.add hxm1).add_right 1
    have h0 : (x ^ 2 + x + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq] at hphi
    have h30 : 3 % p = 0 := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h30))

private theorem prime_pow_factorization_eq_t29a {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsupp : ∀ r ∈ m.primeFactors, r ∣ p * q) :
    m = p ^ m.factorization p * q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne' fun r ↦ ?_
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne', add_apply,
    hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hrp : p = r
  · subst hrp; simp only [↓reduceIte, hne, add_zero]
  · by_cases hrq : q = r
    · subst hrq; simp only [Ne.symm hne, ↓reduceIte, zero_add]
    · simp only [Ne.symm hrp, Ne.symm hrq, ↓reduceIte, add_zero]
      by_contra hne0
      have hr_mem : r ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
      have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
      rcases hr_prime.dvd_mul.mp (hsupp r hr_mem) with h1 | h2
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp h1).symm
      · exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp h2).symm

private theorem prime_dvd_m_of_dvd_index_t29a {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans hq_d hd_m2)
  have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_t29a P).ne'⟩
  have h1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_t29a P).ne').mp hq_m
  exact ⟨hmem, h1⟩

private theorem q0_mem_index_pf_t29a {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀, hd, (index_pos_t29a P).ne'⟩

/-! ### Tranche 1 — Socle pur `ℕ` Secteur 2 `e₀ = 4` (`3` théorèmes `100 % ℕ`) -/

/-- **[T29a — Thm 1 (`100 % ℕ`)]** : En Secteur 2 (`q₀ < q₃`, `q_b < q₃`), Cas B (`Φ₃(q₀) ∣ q_b^gb * q₃^g₃`
avec `g₃ ≤ 2`), le diviseur maximal `q₃` ne peut jamais diviser `q₀^2 + q₀ + 1`. -/
theorem sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat
    {q₀ q_b q₃ a₀ ab gb g₃ : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (ha₀ : 1 ≤ a₀)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hphi3_dvd : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃)
    (hg₃_le : g₃ ≤ 2)
    (hq₃_dvd : q₃ ∣ q₀ ^ 2 + q₀ + 1) : False := by
  have hq₃_ne3 : q₃ ≠ 3 := by omega
  have hq₃_mod3 : q₃ % 3 = 1 := prime_mod_three_eq_one_of_dvd_phi3_t29a hq₃ hq₃_ne3 hq₃_dvd
  have h3_dvd_σ3 : 3 ∣ q₃ ^ 2 + q₃ + 1 := by
    set k := q₃ / 3
    have hq3_eq : q₃ = 3 * k + 1 := by omega
    refine ⟨3 * k ^ 2 + 3 * k + 1, ?_⟩
    rw [hq3_eq]; ring
  rw [hσ₃] at h3_dvd_σ3
  rcases Nat.prime_three.dvd_mul.mp h3_dvd_σ3 with h30 | h3b
  · have hq₀_eq3 : q₀ = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀).mp (Nat.prime_three.dvd_of_dvd_pow h30)).symm
    subst hq₀_eq3
    norm_num at hq₃_dvd
    have hq₃_eq13 : q₃ = 13 := (Nat.prime_dvd_prime_iff_eq hq₃ (by norm_num)).mp hq₃_dvd
    subst hq₃_eq13
    norm_num at hσ₃
    have h61 : 61 ∣ 3 ^ a₀ * q_b ^ ab := by rw [← hσ₃]; decide
    rcases (by norm_num : Nat.Prime 61).dvd_mul.mp h61 with h61_3 | h61_b
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
        ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_3)
      omega
    · have hqb_eq61 : q_b = 61 :=
        ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqb).mp
          ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_b)).symm
      omega
  · have hqb_eq3 : q_b = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqb).mp (Nat.prime_three.dvd_of_dvd_pow h3b)).symm
    subst hqb_eq3
    have hq₀_ne3 : q₀ ≠ 3 := by
      intro h3; subst h3
      norm_num at hq₃_dvd
      have hq₃_eq13 : q₃ = 13 := (Nat.prime_dvd_prime_iff_eq hq₃ (by norm_num)).mp hq₃_dvd
      subst hq₃_eq13
      have h61 : 61 ∣ 3 ^ a₀ * 3 ^ ab := by rw [← hσ₃]; decide
      rw [← pow_add] at h61
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
        ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61)
      omega
    have hnz : q₀ ^ 2 + q₀ + 1 ≠ 0 := by positivity
    have h3_le1 : (q₀ ^ 2 + q₀ + 1).factorization 3 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (q₀ ^ 2 + q₀ + 1).factorization 3 := by omega
      exact not_nine_dvd_phi3_t29a q₀
        ((Nat.prime_three.pow_dvd_iff_le_factorization hnz).mpr h2)
    have hq₃_ge1 : 1 ≤ (q₀ ^ 2 + q₀ + 1).factorization q₃ :=
      (hq₃.pow_dvd_iff_le_factorization hnz).mp (by simpa only [pow_one] using hq₃_dvd)
    have hq₃_le2 : (q₀ ^ 2 + q₀ + 1).factorization q₃ ≤ 2 := by
      have hle := (Nat.factorization_le_iff_dvd hnz (by positivity)).mpr hphi3_dvd q₃
      rw [Nat.factorization_mul (by positivity) (by positivity), add_apply,
        Nat.prime_three.factorization_pow, hq₃.factorization_pow,
        Finsupp.single_apply, Finsupp.single_apply] at hle
      split_ifs at hle <;> omega
    set s := (q₀ ^ 2 + q₀ + 1).factorization 3
    set r := (q₀ ^ 2 + q₀ + 1).factorization q₃
    have hphi3_eq : q₀ ^ 2 + q₀ + 1 = 3 ^ s * q₃ ^ r := by
      refine prime_pow_factorization_eq_t29a (by positivity) Nat.prime_three hq₃ (by omega) fun p hp ↦ ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ 3 ^ gb * q₃ ^ g₃ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hphi3_dvd
      rcases hp_pr.dvd_mul.mp hp_dvd with hp1 | hp2
      · exact dvd_mul_of_dvd_left (hp_pr.dvd_of_dvd_pow hp1) _
      · exact dvd_mul_of_dvd_right (hp_pr.dvd_of_dvd_pow hp2) _
    have hr_ne2 : r ≠ 2 := by
      intro hr2; rw [hr2] at hphi3_eq
      have h3s : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
      nlinarith
    have hr_eq1 : r = 1 := by omega
    rw [hr_eq1, pow_one] at hphi3_eq
    have hs_cases : s = 0 ∨ s = 1 := by omega
    rcases hs_cases with hs0 | hs1
    · rw [hs0, pow_zero, one_mul] at hphi3_eq
      have hq₀_dvd_σ3 : q₀ ∣ q₃ ^ 2 + q₃ + 1 := by
        rw [hσ₃]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have hid : q₃ ^ 2 + q₃ + 1 = q₀ * (q₀ ^ 3 + 2 * q₀ ^ 2 + 4 * q₀ + 3) + 3 := by
        rw [← hphi3_eq]; ring
      rw [hid] at hq₀_dvd_σ3
      have hq₀_dvd3 : q₀ ∣ 3 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq₀_dvd_σ3
      exact hq₀_ne3 ((Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_three).mp hq₀_dvd3)
    · rw [hs1, pow_one] at hphi3_eq
      have hq₀_dvd_9σ3 : q₀ ∣ 9 * (q₃ ^ 2 + q₃ + 1) := by
        rw [hσ₃]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _) 9
      have hid : 9 * (q₃ ^ 2 + q₃ + 1) = q₀ * (q₀ ^ 3 + 2 * q₀ ^ 2 + 6 * q₀ + 5) + 13 := by
        have h1 : 9 * (q₃ ^ 2 + q₃ + 1) = (3 * q₃) ^ 2 + 3 * (3 * q₃) + 9 := by ring
        rw [h1, ← hphi3_eq]; ring
      rw [hid] at hq₀_dvd_9σ3
      have hq₀_dvd13 : q₀ ∣ 13 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq₀_dvd_9σ3
      have hq₀_eq13 : q₀ = 13 := (Nat.prime_dvd_prime_iff_eq hq₀ (by norm_num)).mp hq₀_dvd13
      subst hq₀_eq13
      have hq₃_eq61 : q₃ = 61 := by omega
      subst hq₃_eq61
      have h97 : 97 ∣ 13 ^ a₀ * 3 ^ ab := by rw [← hσ₃]; decide
      rcases (by norm_num : Nat.Prime 97).dvd_mul.mp h97 with h13 | h3
      · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num)).mp
          ((by norm_num : Nat.Prime 97).dvd_of_dvd_pow h13)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
          ((by norm_num : Nat.Prime 97).dvd_of_dvd_pow h3)
        omega

/-- **[T29a — Thm 2 (`100 % ℕ`)]** : Cube-squeeze pur `ℕ` en Secteur 2 (`v = 1, u ≥ 1, eb = 1, ab = 1`) :
`a₀ = u + 3` est impossible. -/
theorem sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat
    {q₀ q_b q₃ u : ℕ}
    (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀) (hqb_lt : q_b < q₃) (hu : 1 ≤ u)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ (u + 3) * q_b) : False := by
  set A : ℕ := q₀ ^ u
  have hA3 : 3 ≤ A := le_trans hq₀3 (le_self_pow₀ hq₀.one_le (by omega))
  have hA_lt_qb : A < q_b := by
    by_contra hle
    have hqb_le : q_b ≤ A := by omega
    by_cases heq : q_b = A
    · rw [heq] at hσb
      have hA_dvd : A ∣ 1 := by
        have h1 : A ∣ A * q₃ := dvd_mul_right A q₃
        rw [← hσb] at h1
        have h2 : A ∣ A * (A + 1) := dvd_mul_right A _
        exact (Nat.dvd_add_right h2).mp (by simpa only [sq, mul_add, mul_one] using h1)
      have := Nat.le_of_dvd (by decide) hA_dvd; omega
    · have hqb1 : q_b + 1 ≤ A := by omega
      have h1 : A * (q_b + 1) ≤ A * q₃ := Nat.mul_le_mul_left A (by omega)
      have h2 : q_b ^ 2 + q_b + 1 < A * (q_b + 1) := by nlinarith
      omega
  have hid : A ^ 2 * q₀ ^ (u + 3) * q_b =
      q_b * (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A) + (A ^ 2 + A + 1) := by
    have h1 : A ^ 2 * (q₃ ^ 2 + q₃ + 1) = (A * q₃) ^ 2 + A * (A * q₃) + A ^ 2 := by ring
    have h2 : A ^ 2 * (q₃ ^ 2 + q₃ + 1) = A ^ 2 * q₀ ^ (u + 3) * q_b := by rw [hσ3]; ring
    rw [← h2, h1, ← hσb]; ring
  have hqb_dvd : q_b ∣ A ^ 2 + A + 1 := by
    have h1 : q_b ∣ A ^ 2 * q₀ ^ (u + 3) * q_b := dvd_mul_left q_b _
    rw [hid] at h1
    exact (Nat.dvd_add_right (dvd_mul_right q_b _)).mp h1
  obtain ⟨s, hs⟩ := hqb_dvd
  have hqb_pos : 0 < q_b := by omega
  have hcube : (q₀ * A) ^ 3 =
      q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A + s := by
    have hmul : (q₀ * A) ^ 3 * q_b =
        (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A + s) * q_b := by
      have hlhs : (q₀ * A) ^ 3 = A ^ 2 * q₀ ^ (u + 3) := by
        dsimp only [A]; rw [pow_add]; ring
      rw [hlhs, hid, hs]; ring
    exact Nat.eq_of_mul_eq_mul_right hqb_pos hmul
  set C : ℕ := q₀ * A
  have hqb_lt_C : q_b < C := by
    by_contra hge
    have hle : C ≤ q_b := by omega
    have h3 : C ^ 3 ≤ q_b ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hqb_le : q_b ≤ C - 1 := by omega
  have hs_le : s ≤ A := by
    by_contra hgt
    have h1 : A + 1 ≤ s := by omega
    have h2 : (A + 1) * (A + 1) ≤ q_b * s := Nat.mul_le_mul (by omega) h1
    nlinarith
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith
  have hpow3 : q_b ^ 3 ≤ (C - 1) ^ 3 := Nat.pow_le_pow_left hqb_le 3
  have hpow2 : q_b ^ 2 ≤ (C - 1) ^ 2 := Nat.pow_le_pow_left hqb_le 2
  have hstep : C ^ 3 ≤ (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 + A * (C - 1) + A + A := by
    nlinarith
  have hgap : (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 + A * (C - 1) + A + A < C ^ 3 := by
    zify [hC1]
    have hC_eq : (C : ℤ) = (q₀ : ℤ) * (A : ℤ) := by dsimp only [C]; push_cast; ring
    have hfact : (C : ℤ) ^ 3 - ((C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 +
        (A : ℤ) * (C - 1) + (A : ℤ) + (A : ℤ)) =
        (A : ℤ) * ((q₀ : ℤ) * ((A : ℤ) * ((q₀ : ℤ) - 1) - 2) - 1) := by
      rw [hC_eq]; ring
    have hA_z : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA3
    have hq_z : (3 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀3
    have hpos1 : (4 : ℤ) ≤ (A : ℤ) * ((q₀ : ℤ) - 1) - 2 := by nlinarith
    have hpos2 : (11 : ℤ) ≤ (q₀ : ℤ) * ((A : ℤ) * ((q₀ : ℤ) - 1) - 2) - 1 := by nlinarith
    nlinarith
  omega

/-- **[T29a — Thm 3 (`100 % ℕ`)]** : En Secteur 2 (`v = 1, u ≥ 1, eb = 1, ab = 1`),
`e₀ = 4` (Cas A : `Φ₉(q₀) ∣ q_b * q₃`, ou Cas B : `Φ₃(q₀) ∣ q_b * q₃`) est `100 %` impossible en pur `ℕ`. -/
theorem sector2_v1_eb1_ab1_e0_four_impossible_pure_nat
    {q₀ q_b q₃ u a₀ : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hqb_lt : q_b < q₃) (hu : 1 ≤ u)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hdiv : (q₀ ^ 2 + q₀ + 1 ∣ q_b * q₃) ∨ (q₀ ^ 6 + q₀ ^ 3 + 1 ∣ q_b * q₃)) : False := by
  have hqb_gt_q0 : q₀ < q_b := by
    have hA_ge : q₀ ≤ q₀ ^ u := le_self_pow₀ hq₀.one_le (by omega)
    by_contra hle
    have hqb_le : q_b ≤ q₀ := by omega
    by_cases heq : q_b = q₀
    · rw [heq] at hσb
      have h1 : q₀ ∣ q₀ ^ u * q₃ := dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      rw [← hσb] at h1
      have h2 : q₀ ∣ q₀ * (q₀ + 1) := dvd_mul_right q₀ _
      have h3 : q₀ ∣ 1 := (Nat.dvd_add_right h2).mp (by simpa only [sq, mul_add, mul_one] using h1)
      exact hq₀.not_dvd_one h3
    · have hqb1 : q_b + 1 ≤ q₀ := by omega
      have h1 : q₀ * (q_b + 1) ≤ q₀ ^ u * q₃ := Nat.mul_le_mul hA_ge (by omega)
      have h2 : q_b ^ 2 + q_b + 1 < q₀ * (q_b + 1) := by nlinarith
      omega
  have ha0_gt_u : u < a₀ := by
    by_contra hle
    have hpow : q₀ ^ a₀ ≤ q₀ ^ u := Nat.pow_le_pow_right hq₀.one_le (by omega)
    have h1 : q₀ ^ a₀ * q_b < q₀ ^ u * q₃ :=
      lt_of_le_of_lt (Nat.mul_le_mul_right q_b hpow) (Nat.mul_lt_mul_of_pos_left hqb_lt (by positivity))
    nlinarith
  have ha0_ge2 : 2 ≤ a₀ := by omega
  have hq₀_ne3 : q₀ ≠ 3 := by
    intro h3; subst h3
    have h9 : 9 ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [hσ3]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 ha0_ge2) _
    exact not_nine_dvd_phi3_t29a q₃ h9
  have hq₀_ge5 : 5 ≤ q₀ := by
    have h1 := hq₀.two_le
    have h2 : q₀ ≠ 4 := by intro h4; subst h4; exact absurd hq₀ (by decide)
    omega
  have hqb_ge7 : 7 ≤ q_b := by
    have h6 : q_b ≠ 6 := by intro h6; subst h6; exact absurd hqb (by decide)
    omega
  have hq3_ge11 : 11 ≤ q₃ := by
    have h8 : q₃ ≠ 8 := by intro h; subst h; exact absurd hq₃ (by decide)
    have h9 : q₃ ≠ 9 := by intro h; subst h; exact absurd hq₃ (by decide)
    have h10 : q₃ ≠ 10 := by intro h; subst h; exact absurd hq₃ (by decide)
    omega
  have hprod_eq : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ (u + a₀) * (q_b * q₃) := by
    rw [hσb, hσ3, pow_add]; ring
  have hprod_lt : q_b * q₃ < q₀ ^ (u + a₀) := by
    have h1 : (q_b * q₃) * (q_b * q₃) < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) := by nlinarith
    rw [hprod_eq] at h1
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have hprod_ub : q₀ ^ (u + a₀) < 2 * (q_b * q₃) := by
    have h1 : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) < 2 * (q_b * q₃) * (q_b * q₃) := by
      have hb : 5 * (q_b ^ 2 + q_b + 1) < 6 * q_b ^ 2 := by nlinarith
      have h3 : 5 * (q₃ ^ 2 + q₃ + 1) < 6 * q₃ ^ 2 := by nlinarith
      nlinarith
    rw [hprod_eq] at h1
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have h_not_eq_mod : ∀ M : ℕ, M % q₀ = 1 → M ≠ q_b ∧ M ≠ q₃ := by
    intro M hM
    have hM_phi : (M ^ 2 + M + 1) % q₀ = 3 % q₀ := by
      have h1 : M = q₀ * (M / q₀) + 1 := by have := Nat.div_add_mod M q₀; omega
      rw [h1]
      have hid : (q₀ * (M / q₀) + 1) ^ 2 + (q₀ * (M / q₀) + 1) + 1 =
          3 + q₀ * (q₀ * (M / q₀) ^ 2 + 3 * (M / q₀)) := by ring
      rw [hid, Nat.add_mul_mod_self_left]
    have h3_ne0 : 3 % q₀ ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    constructor
    · intro hEq; subst hEq
      have hdvd : q₀ ∣ M ^ 2 + M + 1 := by
        rw [hσb]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
    · intro hEq; subst hEq
      have hdvd : q₀ ∣ M ^ 2 + M + 1 := by
        rw [hσ3]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
  have h_eq_prod : ∀ M : ℕ, 1 < M → M ∣ q_b * q₃ → M % q₀ = 1 → M = q_b * q₃ := by
    intro M hM1 hMdvd hMmod
    obtain ⟨hne_b, hne_3⟩ := h_not_eq_mod M hMmod
    obtain ⟨k, hk⟩ := hMdvd
    by_cases hkb : q_b ∣ M
    · obtain ⟨m, hm⟩ := hkb
      have hm_dvd : m ∣ q₃ := by
        have h1 : q_b * (m * k) = q_b * q₃ := by
          calc q_b * (m * k) = (q_b * m) * k := by ring
            _ = M * k := by rw [← hm]
            _ = q_b * q₃ := hk.symm
        exact ⟨k, (Nat.eq_of_mul_eq_mul_left hqb.pos h1).symm⟩
      rcases (Nat.dvd_prime hq₃).mp hm_dvd with rfl | rfl
      · exfalso; exact hne_b (by omega)
      · rw [hm]
    · have hcop : Nat.Coprime M q_b := (hqb.coprime_iff_not_dvd.mpr hkb).symm
      have hM_dvd3 : M ∣ q₃ := hcop.dvd_of_dvd_mul_left ⟨k, by linarith⟩
      rcases (Nat.dvd_prime hq₃).mp hM_dvd3 with h1 | h3
      · omega
      · exact absurd h3 hne_3
  rcases hdiv with hB | hA
  · have hmod : (q₀ ^ 2 + q₀ + 1) % q₀ = 1 := by
      have hid : q₀ ^ 2 + q₀ + 1 = 1 + q₀ * (q₀ + 1) := by ring
      rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have heq := h_eq_prod (q₀ ^ 2 + q₀ + 1) (by nlinarith) hB hmod
    have hpow3 : q₀ ^ 3 ≤ q₀ ^ (u + a₀) := Nat.pow_le_pow_right hq₀.one_le (by omega)
    rw [← heq] at hprod_ub
    nlinarith
  · have hmod : (q₀ ^ 6 + q₀ ^ 3 + 1) % q₀ = 1 := by
      have hid : q₀ ^ 6 + q₀ ^ 3 + 1 = 1 + q₀ * (q₀ ^ 5 + q₀ ^ 2) := by ring
      rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hgt1 : 1 < q₀ ^ 6 + q₀ ^ 3 + 1 := by
      have : 0 < q₀ ^ 6 := pow_pos hq₀.pos 6; omega
    have heq := h_eq_prod (q₀ ^ 6 + q₀ ^ 3 + 1) hgt1 hA hmod
    rw [← heq] at hprod_lt hprod_ub
    have hgt6 : 6 < u + a₀ := by
      by_contra hle
      have h1 : q₀ ^ (u + a₀) ≤ q₀ ^ 6 := Nat.pow_le_pow_right hq₀.one_le (by omega)
      omega
    have hge7 : q₀ ^ 7 ≤ q₀ ^ (u + a₀) := Nat.pow_le_pow_right hq₀.one_le (by omega)
    have hlt7 : 2 * (q₀ ^ 6 + q₀ ^ 3 + 1) < q₀ ^ 7 := by
      have hq3 : q₀ ^ 3 < q₀ ^ 6 := Nat.pow_lt_pow_right (by omega) (by decide)
      have hq6 : 3 * q₀ ^ 6 < q₀ ^ 7 := by
        have h1 : 3 * q₀ ^ 6 < q₀ * q₀ ^ 6 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        simpa only [← pow_succ'] using h1
      nlinarith
    omega

/-! ### Tranche 2 — Les `5` moteurs *abc* de `T29a` (`N = 24, 96`) -/

/-- **[T29a — Thm 4]** : `q₃^2 + q₃ + 1 = r^c` (`r < q₃` premiers) ⇒ `q₃ < max (K (1/24)) 1 ^ 5`. -/
theorem sector2_phi3_prime_pow_n24_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₃ r c : ℕ} (hq₃ : q₃.Prime) (hr : r.Prime) (hr_lt : r < q₃)
    (heq : q₃ ^ 2 + q₃ + 1 = r ^ c) :
    (q₃ : ℝ) < (max (K (1 / 24)) 1) ^ 5 := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hK10 : (10 : ℝ) < K (1 / 24) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 24 (by decide)
  have hM10 : (10 : ℝ) < M₀ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hM1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hc3 : 3 ≤ c := by
    by_contra hlt
    have hc2 : c ≤ 2 := by omega
    have hpow : r ^ c ≤ r ^ 2 := Nat.pow_le_pow_right hr.one_le hc2
    have hlt2 : r ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left hr_lt (by decide)
    omega
  have hr3_lt : r ^ 3 < 2 * q₃ ^ 2 := by
    have h1 : r ^ 3 ≤ r ^ c := Nat.pow_le_pow_right hr.one_le hc3
    have hq3_2 := hq₃.two_le
    nlinarith
  have habc_eq : 1 + (q₃ - 1) * r ^ c = q₃ ^ 3 := by
    have hq1 : 1 ≤ q₃ := hq₃.one_le
    rw [← heq]; zify [hq1]; ring
  have hsub_pos : 0 < q₃ - 1 := by have := hq₃.two_le; omega
  have hrad : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ q₃ ^ 2 * r := by
    have hM_pos : 0 < (q₃ - 1) * r * q₃ := Nat.mul_pos (Nat.mul_pos hsub_pos hr.pos) hq₃.pos
    have hle : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ (q₃ - 1) * r * q₃ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun p hp hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * r * q₃ ≤ q₃ ^ 2 * r := by
      have h1 : (q₃ - 1) * q₃ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ (Nat.sub_le q₃ 1)
      calc (q₃ - 1) * r * q₃ = ((q₃ - 1) * q₃) * r := by ring
        _ ≤ (q₃ * q₃) * r := Nat.mul_le_mul_right r h1
        _ = q₃ ^ 2 * r := by ring
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 24 (by decide)
    (Nat.mul_pos hsub_pos (pow_pos hr.pos c)) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hr3_r : (r : ℝ) ^ 3 < 2 * (q₃ : ℝ) ^ 2 := by exact_mod_cast hr3_lt
  have hcube : (q₃ : ℝ) ^ 216 < M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 := by
    have h1 := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
    have hK_le : K (1 / 24) ≤ M₀ := le_max_left _ _
    have h2 : (K (1 / 24) ^ 24 * ((q₃ ^ 2 * r : ℕ) : ℝ) ^ 25) ^ 3 ≤
        M₀ ^ 72 * (q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25 := by
      push_cast
      have hK72 : K (1 / 24) ^ 72 ≤ M₀ ^ 72 :=
        pow_le_pow_left₀ (by linarith) hK_le 72
      have hre : (K (1 / 24) ^ 24 * ((q₃ : ℝ) ^ 2 * (r : ℝ)) ^ 25) ^ 3 =
          K (1 / 24) ^ 72 * ((q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25) := by ring
      rw [hre, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK72 (by positivity)
    have h3 : M₀ ^ 72 * (q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25 <
        M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr3_r (by positivity) (by decide)) (by positivity)
    have hlhs : (((q₃ ^ 3 : ℕ) : ℝ) ^ 24) ^ 3 = (q₃ : ℝ) ^ 216 := by push_cast; ring
    rw [hlhs] at h1
    exact lt_trans (lt_of_lt_of_le h1 h2) h3
  have hq16 : (q₃ : ℝ) ^ 16 < M₀ ^ 80 := by
    have hsplit : (q₃ : ℝ) ^ 216 = (q₃ : ℝ) ^ 16 * (q₃ : ℝ) ^ 200 := by ring
    have hrhs : M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 =
        (2 : ℝ) ^ 25 * M₀ ^ 72 * (q₃ : ℝ) ^ 200 := by ring
    rw [hsplit, hrhs] at hcube
    have hlt := lt_of_mul_lt_mul_right hcube (by positivity)
    have h2_25 : (2 : ℝ) ^ 25 < M₀ ^ 8 := by
      calc (2 : ℝ) ^ 25 < (10 : ℝ) ^ 8 := by norm_num
        _ < M₀ ^ 8 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₃ : ℝ) ^ 16 < (2 : ℝ) ^ 25 * M₀ ^ 72 := hlt
      _ < M₀ ^ 8 * M₀ ^ 72 := mul_lt_mul_of_pos_right h2_25 (by positivity)
      _ = M₀ ^ 80 := by ring
  exact lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq16 (by decide)

/-- **[T29a — Thm 5]** : Seuil `ABC(E_3)` à `N = 96` (`(q₀ * q_b)^13 < q₃^12` ⇒ `q₃ < M₉₆^22`). -/
theorem sector2_e3_threshold_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ a₀ ab : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hthresh : (q₀ * q_b) ^ 13 < q₃ ^ 12) :
    (q₃ : ℝ) < (max (K (1 / 96)) 1) ^ 22 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hsub_pos : 0 < q₃ - 1 := by have := hq₃.two_le; omega
  have habc_eq : 1 + (q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab) = q₃ ^ 3 := by
    have hq1 : 1 ≤ q₃ := hq₃.one_le
    rw [← hσ₃]; zify [hq1]; ring
  have hrad : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤ q₃ ^ 2 * (q₀ * q_b) := by
    have hM_pos : 0 < (q₃ - 1) * q₀ * q_b * q₃ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hqb.pos) hq₃.pos
    have hle : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤
        (q₃ - 1) * q₀ * q_b * q₃ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun p hp hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hprod
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hp.dvd_mul.mp hprod with h0 | hb
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h0) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hb) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * q₀ * q_b * q₃ ≤ q₃ ^ 2 * (q₀ * q_b) := by
      have h1 : (q₃ - 1) * q₃ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ (Nat.sub_le q₃ 1)
      calc (q₃ - 1) * q₀ * q_b * q₃ = ((q₃ - 1) * q₃) * (q₀ * q_b) := by ring
        _ ≤ (q₃ * q₃) * (q₀ * q_b) := Nat.mul_le_mul_right _ h1
        _ = q₃ ^ 2 * (q₀ * q_b) := by ring
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos a₀) (pow_pos hqb.pos ab))) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have h13 := pow_lt_pow_left₀ habc (by positivity) (by decide : 13 ≠ 0)
  have hth_r : ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 < (q₃ : ℝ) ^ 12 := by exact_mod_cast hthresh
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hstep : (q₃ : ℝ) ^ 3744 < M₉₆ ^ 1248 * (q₃ : ℝ) ^ 3686 := by
    have hlhs : (((q₃ ^ 3 : ℕ) : ℝ) ^ 96) ^ 13 = (q₃ : ℝ) ^ 3744 := by push_cast; ring
    rw [hlhs] at h13
    have h2 : (K (1 / 96) ^ 96 * ((q₃ ^ 2 * (q₀ * q_b) : ℕ) : ℝ) ^ 97) ^ 13 ≤
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97 := by
      push_cast
      have hK1248 : K (1 / 96) ^ 1248 ≤ M₉₆ ^ 1248 := pow_le_pow_left₀ hK_pos.le hK_le 1248
      have heq1 : (K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 2 * ((q₀ : ℝ) * (q_b : ℝ))) ^ 97) ^ 13 =
          K (1 / 96) ^ 1248 * ((q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97) := by ring
      rw [heq1, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK1248 (by positivity)
    have h3 : M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97 <
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * ((q₃ : ℝ) ^ 12) ^ 97 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hth_r (by positivity) (by decide)) (by positivity)
    have hrhs : M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * ((q₃ : ℝ) ^ 12) ^ 97 =
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 3686 := by ring
    rw [hrhs] at h3
    exact lt_trans (lt_of_lt_of_le h13 h2) h3
  have h58 : (q₃ : ℝ) ^ 58 < M₉₆ ^ 1248 := by
    have hsp : (q₃ : ℝ) ^ 3744 = (q₃ : ℝ) ^ 58 * (q₃ : ℝ) ^ 3686 := by ring
    rw [hsp] at hstep
    exact lt_of_mul_lt_mul_right hstep (by positivity)
  exact lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h58 (by decide)

/-- **[T29a — Thm 6]** : Secteur 2 `e₀ = 4` Cas A Branche A1 (`(q_b * q₃)^2 < q₀^9`) ⇒
`q₀ < M₉₆^4 ∧ q₀ * q_b * q₃ < M₉₆^22`. -/
theorem sector2_e0_four_caseA_branchA1_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ p g : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hp_pos : 0 < p) (hg_pos : 0 < g)
    (hpg : p * g = σ 1 (q₀ ^ 8))
    (hp_le : p ≤ q₀ ^ 2 + q₀ + 1)
    (hg_supp : ∀ r ∈ g.primeFactors, r ∣ q_b * q₃)
    (hA1 : (q_b * q₃) ^ 2 < q₀ ^ 9) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 4 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 22 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hsub_pos : 0 < q₀ - 1 := by have := hq₀.two_le; omega
  have habc_eq : 1 + (q₀ - 1) * (p * g) = q₀ ^ 9 := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀ 8
  have hp_lt : p < 2 * q₀ ^ 2 := by have := hq₀.two_le; nlinarith
  have hrad : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ 2 * q₀ ^ 4 * (q_b * q₃) := by
    have hM_pos : 0 < (q₀ - 1) * p * (q_b * q₃) * q₀ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hp_pos) (Nat.mul_pos hqb.pos hq₃.pos)) hq₀.pos
    have h1 : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ (q₀ - 1) * p * (q_b * q₃) * q₀ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | hq0p
      · rcases hr.dvd_mul.mp h1 with hsub | hpg'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hr.dvd_mul.mp hpg' with hrp | hrg
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp _) _) _
          · have hmem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrg, hg_pos.ne'⟩
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hg_supp r hmem) _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
    have h2 : (q₀ - 1) * p * (q_b * q₃) * q₀ ≤ 2 * q₀ ^ 4 * (q_b * q₃) := by
      have hq0p : (q₀ - 1) * p * q₀ ≤ 2 * q₀ ^ 4 := by
        have h1' : (q₀ - 1) * p ≤ q₀ * (2 * q₀ ^ 2) := Nat.mul_le_mul (Nat.sub_le q₀ 1) hp_lt.le
        calc (q₀ - 1) * p * q₀ ≤ (q₀ * (2 * q₀ ^ 2)) * q₀ := Nat.mul_le_mul_right q₀ h1'
          _ = 2 * q₀ ^ 4 := by ring
      calc (q₀ - 1) * p * (q_b * q₃) * q₀ = ((q₀ - 1) * p * q₀) * (q_b * q₃) := by ring
        _ ≤ (2 * q₀ ^ 4) * (q_b * q₃) := Nat.mul_le_mul_right _ hq0p
    exact le_trans h1 h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos hp_pos hg_pos)) habc_eq (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
  have hA1_r : ((q_b : ℝ) * (q₃ : ℝ)) ^ 2 < (q₀ : ℝ) ^ 9 := by exact_mod_cast hA1
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hstep : (q₀ : ℝ) ^ 1728 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 1649 := by
    have hlhs : (((q₀ ^ 9 : ℕ) : ℝ) ^ 96) ^ 2 = (q₀ : ℝ) ^ 1728 := by push_cast; ring
    rw [hlhs] at hsq
    have h2 : (K (1 / 96) ^ 96 * ((2 * q₀ ^ 4 * (q_b * q₃) : ℕ) : ℝ) ^ 97) ^ 2 ≤
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97 := by
      push_cast
      have hK192 : K (1 / 96) ^ 192 ≤ M₉₆ ^ 192 := pow_le_pow_left₀ (by linarith) hK_le 192
      have heq1 : (K (1 / 96) ^ 96 * (2 * (q₀ : ℝ) ^ 4 * ((q_b : ℝ) * (q₃ : ℝ))) ^ 97) ^ 2 =
          K (1 / 96) ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by
        have h4 : (2 : ℝ) ^ 194 = (4 : ℝ) ^ 97 := by norm_num
        calc (K (1 / 96) ^ 96 * (2 * (q₀ : ℝ) ^ 4 * ((q_b : ℝ) * (q₃ : ℝ))) ^ 97) ^ 2
            = K (1 / 96) ^ 192 * ((2 : ℝ) ^ 194 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by ring
          _ = K (1 / 96) ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by rw [h4]
      rw [heq1]
      have hle := mul_le_mul_of_nonneg_right hK192 (by positivity :
        (0 : ℝ) ≤ (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97)
      linarith
    have h3 : (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97 <
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * ((q₀ : ℝ) ^ 9) ^ 97 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hA1_r (by positivity) (by decide)) (by positivity)
    have hrhs : (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * ((q₀ : ℝ) ^ 9) ^ 97 =
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 1649 := by ring
    rw [hrhs] at h3
    exact lt_trans (lt_of_lt_of_le hsq h2) h3
  have h79 : (q₀ : ℝ) ^ 79 < M₉₆ ^ 251 := by
    have hsp : (q₀ : ℝ) ^ 1728 = (q₀ : ℝ) ^ 79 * (q₀ : ℝ) ^ 1649 := by ring
    rw [hsp] at hstep
    have hlt := lt_of_mul_lt_mul_right hstep (by positivity)
    have h4_97 : (4 : ℝ) ^ 97 < M₉₆ ^ 59 := by
      calc (4 : ℝ) ^ 97 < (10 : ℝ) ^ 59 := by norm_num
        _ < M₉₆ ^ 59 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₀ : ℝ) ^ 79 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 := hlt
      _ < M₉₆ ^ 59 * M₉₆ ^ 192 := mul_lt_mul_of_pos_right h4_97 (by positivity)
      _ = M₉₆ ^ 251 := by ring
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 4 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h79 (by decide)
  refine ⟨hq0_lt, ?_⟩
  have hrad_sq : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 2 < (M₉₆ ^ 22) ^ 2 := by
    push_cast
    calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 2
        = (q₀ : ℝ) ^ 2 * ((q_b : ℝ) * (q₃ : ℝ)) ^ 2 := by ring
      _ < (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 9 := mul_lt_mul_of_pos_left hA1_r (by positivity)
      _ = (q₀ : ℝ) ^ 11 := by ring
      _ < (M₉₆ ^ 4) ^ 11 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = (M₉₆ ^ 22) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hrad_sq

private theorem abc_eb_n96_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hqb3 : 3 ≤ q_b) (hu : 1 ≤ u)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃) :
    ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 <
      (3 : ℝ) ^ 96 * (max (K (1 / 96)) 1) ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hsub_pos : 0 < q_b - 1 := by omega
  have habc_eq : 1 + (q_b - 1) * (q₀ ^ u * q₃) = q_b ^ (2 * eb + 1) := by
    rw [← hσb]; exact one_add_pred_mul_sigma_one_prime_pow hqb (2 * eb)
  have hrad : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ q_b ^ 2 * q₀ * q₃ := by
    have hM_pos : 0 < (q_b - 1) * q₀ * q₃ * q_b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hq₃.pos) hqb.pos
    have hle : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ (q_b - 1) * q₀ * q₃ * q_b := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | hqb_p
      · rcases hr.dvd_mul.mp h1 with hsub | hprod
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hr.dvd_mul.mp hprod with h0 | h3
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h0) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hqb_p) _
    have h2 : (q_b - 1) * q₀ * q₃ * q_b ≤ q_b ^ 2 * q₀ * q₃ := by
      have h1 : (q_b - 1) * q_b ≤ q_b * q_b := Nat.mul_le_mul_right q_b (Nat.sub_le q_b 1)
      calc (q_b - 1) * q₀ * q₃ * q_b = ((q_b - 1) * q_b) * (q₀ * q₃) := by ring
        _ ≤ (q_b * q_b) * (q₀ * q₃) := Nat.mul_le_mul_right _ h1
        _ = q_b ^ 2 * q₀ * q₃ := by ring
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos u) hq₃.pos)) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have h23 : 2 * (q_b * q₀ ^ u * q₃) ≤ 3 * q_b ^ (2 * eb + 1) := by
    have h1 : 2 * q_b ≤ 3 * (q_b - 1) := by omega
    have h2 : 2 * q_b * (q₀ ^ u * q₃) ≤ 3 * (q_b - 1) * (q₀ ^ u * q₃) :=
      Nat.mul_le_mul_right _ h1
    linarith [habc_eq]
  have h23_r : (2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ)) ≤ 3 * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) := by
    exact_mod_cast h23
  have hpow : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 <
      (3 : ℝ) ^ 96 * (M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97) := by
    have hle1 : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 ≤
        (3 : ℝ) ^ 96 * (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96) := by
      have := pow_le_pow_left₀ (by positivity) h23_r 96
      simpa only [mul_pow] using this
    have hK96 : K (1 / 96) ^ 96 ≤ M₉₆ ^ 96 := pow_le_pow_left₀ hK_pos.le hK_le 96
    have habc' : (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96) <
        M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by
      have hcast : ((q_b ^ 2 * q₀ * q₃ : ℕ) : ℝ) = (q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ) := by push_cast; ring
      rw [hcast] at habc
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hK96 (by positivity))
    exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left habc' (by positivity))
  have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hsplit_u : (q₀ : ℝ) ^ u = (q₀ : ℝ) ^ (u - 1) * (q₀ : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hL : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 =
      ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 * ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 96 := by
    rw [hsplit_u]; ring
  have hR : (3 : ℝ) ^ 96 * (M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97) =
      ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) *
        ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 96 := by ring
  rw [hL, hR] at hpow
  exact lt_of_mul_lt_mul_right hpow (by positivity)

/-- **[T29a — Thm 7]** : Secteur 2 `e₀ = 4` Cas B `k = 1` (`q_b = q₀^2 + q₀ + 1, 2 ≤ eb,
q₃^12 ≤ (q₀ q_b)^13`) ⇒ `q₀ < M₉₆ ∧ q₀ * q_b * q₃ < M₉₆^8`. -/
theorem sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (heb : 2 ≤ eb)
    (hqb_eq : q_b = q₀ ^ 2 + q₀ + 1)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13) :
    (q₀ : ℝ) < max (K (1 / 96)) 1 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 8 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hqb_gt : q₀ ^ 2 < q_b := by omega
  have hqb_lt : q_b < 2 * q₀ ^ 2 := by nlinarith
  have hq3_lt : q₃ < q_b ^ 2 := by
    have h24 : q₃ ^ 24 < (q_b ^ 2) ^ 24 := by
      have hsq : q₃ ^ 24 ≤ (q₀ * q_b) ^ 26 := by
        have := Nat.pow_le_pow_left hle 2
        simpa only [← pow_mul] using this
      have hq0_26 : q₀ ^ 26 < q_b ^ 13 := by
        have := Nat.pow_lt_pow_left hqb_gt (by decide : 13 ≠ 0)
        simpa only [← pow_mul] using this
      have h1 : (q₀ * q_b) ^ 26 < q_b ^ 39 := by
        rw [mul_pow]
        calc q₀ ^ 26 * q_b ^ 26 < q_b ^ 13 * q_b ^ 26 := Nat.mul_lt_mul_of_pos_right hq0_26 (pow_pos hqb.pos 26)
          _ = q_b ^ 39 := by ring
      have h2 : q_b ^ 39 < (q_b ^ 2) ^ 24 := by
        rw [← pow_mul]; exact Nat.pow_lt_pow_right hqb.one_lt (by decide)
      omega
    exact lt_of_pow_lt_pow_left₀ 24 (Nat.zero_le _) h24
  have hu5 : 5 ≤ u := by
    have hqb4 : q_b ^ 4 < q₀ ^ u * q₃ := by
      have h1 : q_b ^ 4 ≤ q_b ^ (2 * eb) := Nat.pow_le_pow_right hqb.one_le (by omega)
      have h2 : q_b ^ (2 * eb) < σ 1 (q_b ^ (2 * eb)) := pow_lt_sigma_t29a hqb (by omega)
      omega
    have hqb2_lt : q_b ^ 2 < q₀ ^ u := by
      have h1 : q_b ^ 2 * q_b ^ 2 < q₀ ^ u * q_b ^ 2 := by
        calc q_b ^ 2 * q_b ^ 2 = q_b ^ 4 := by ring
          _ < q₀ ^ u * q₃ := hqb4
          _ < q₀ ^ u * q_b ^ 2 := Nat.mul_lt_mul_of_pos_left hq3_lt (pow_pos hq₀.pos u)
      exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
    have hq04_lt : q₀ ^ 4 < q₀ ^ u := by
      have h1 : (q₀ ^ 2) ^ 2 < q_b ^ 2 := Nat.pow_lt_pow_left hqb_gt (by decide)
      have h2 : (q₀ ^ 2) ^ 2 = q₀ ^ 4 := by ring
      omega
    by_contra hle4
    have := Nat.pow_le_pow_right hq₀.one_le (by omega : u ≤ 4)
    omega
  have habc := abc_eb_n96_t29a K hABC hq₀ hqb hq₃ (by omega) (by omega) hσb
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hqb_lt_r : (q_b : ℝ) < 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hqb_lt
  have hq3_lt_r : (q₃ : ℝ) < 4 * (q₀ : ℝ) ^ 4 := by
    have : q₃ < 4 * q₀ ^ 4 := by nlinarith
    exact_mod_cast this
  have hstep : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 <
      (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by
    have hL : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 ≤ ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 := by
      rw [mul_pow, ← pow_mul]
      have h1 : (q₀ : ℝ) ^ 384 ≤ (q₀ : ℝ) ^ ((u - 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hq₀.one_le) (by omega)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hR1 : (q_b : ℝ) ^ 98 < (2 * (q₀ : ℝ) ^ 2) ^ 98 :=
      pow_lt_pow_left₀ hqb_lt_r (by positivity) (by decide)
    have hR : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) <
        (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by
      have hmul : (q_b : ℝ) ^ 98 * (q₃ : ℝ) < (2 * (q₀ : ℝ) ^ 2) ^ 98 * (4 * (q₀ : ℝ) ^ 4) :=
        mul_lt_mul'' hR1 hq3_lt_r (by positivity) (by positivity)
      have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ))
      have heq1 : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ) * ((q_b : ℝ) ^ 98 * (q₃ : ℝ)) =
          (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) := by ring
      have heq2 : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ) * ((2 * (q₀ : ℝ) ^ 2) ^ 98 * (4 * (q₀ : ℝ) ^ 4)) =
          (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by ring
      linarith
    exact lt_trans (lt_of_le_of_lt hL habc) hR
  have hq183 : (q₀ : ℝ) ^ 183 < M₉₆ ^ 144 := by
    have hspL : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 = (q₀ : ℝ) ^ 183 * ((2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 201) := by ring
    have hspR : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 =
        ((3 : ℝ) ^ 96 * 16 * M₉₆ ^ 96) * ((2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 201) := by ring
    rw [hspL, hspR] at hstep
    have hlt := lt_of_mul_lt_mul_right hstep (by positivity)
    have hc : (3 : ℝ) ^ 96 * 16 < M₉₆ ^ 48 := by
      calc (3 : ℝ) ^ 96 * 16 < (10 : ℝ) ^ 48 := by norm_num
        _ < M₉₆ ^ 48 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₀ : ℝ) ^ 183 < (3 : ℝ) ^ 96 * 16 * M₉₆ ^ 96 := hlt
      _ < M₉₆ ^ 48 * M₉₆ ^ 96 := mul_lt_mul_of_pos_right hc (by positivity)
      _ = M₉₆ ^ 144 := by ring
  have hq0_lt : (q₀ : ℝ) < M₉₆ := by
    have h := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq183 (by decide : 144 ≤ 1 * 183)
    simpa only [pow_one] using h
  refine ⟨hq0_lt, ?_⟩
  push_cast
  have h8 : (8 : ℝ) < M₉₆ := by linarith
  calc (q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)
      < (q₀ : ℝ) * (2 * (q₀ : ℝ) ^ 2) * (4 * (q₀ : ℝ) ^ 4) := by
        have h1 : (q₀ : ℝ) * (q_b : ℝ) < (q₀ : ℝ) * (2 * (q₀ : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hqb_lt_r hq0_pos
        exact mul_lt_mul'' h1 hq3_lt_r (by positivity) (by positivity)
    _ = 8 * (q₀ : ℝ) ^ 7 := by ring
    _ < M₉₆ * M₉₆ ^ 7 := mul_lt_mul'' h8 (pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)) (by positivity) (by positivity)
    _ = M₉₆ ^ 8 := by ring

/-- **[T29a — Thm 8]** : Secteur 2 `e₀ = 4` Cas A Branche A3 (`q₀^9 ≤ (q_b q₃)^2`,
`q₃^12 ≤ (q₀ q_b)^13`, `u + a₀ ≤ 8`, `2 ≤ eb`) ⇒ `4 ≤ u ∧ q₀ < M₉₆^9 ∧ q₀ * q_b * q₃ < M₉₆^72`. -/
theorem sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u a₀ ab : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hqb3 : 3 ≤ q_b) (heb : 2 ≤ eb) (hu : 1 ≤ u) (ha₀ : 1 ≤ a₀)
    (hab_le : ab ≤ 2 * eb) (hua : u + a₀ ≤ 8)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hge : q₀ ^ 9 ≤ (q_b * q₃) ^ 2)
    (hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13) :
    4 ≤ u ∧ (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 9 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 72 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hq0_41 : q₀ ^ 41 ≤ q_b ^ 25 := by
    have h108 : q₀ ^ 108 ≤ q₀ ^ 26 * q_b ^ 50 := by
      have h1 : q₀ ^ 108 ≤ (q_b * q₃) ^ 24 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hge 12
      have h2 : q₃ ^ 24 ≤ (q₀ * q_b) ^ 26 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hle 2
      calc q₀ ^ 108 ≤ (q_b * q₃) ^ 24 := h1
        _ = q_b ^ 24 * q₃ ^ 24 := by rw [mul_pow]
        _ ≤ q_b ^ 24 * (q₀ * q_b) ^ 26 := Nat.mul_le_mul_left _ h2
        _ = q₀ ^ 26 * q_b ^ 50 := by rw [mul_pow]; ring
    have h82 : q₀ ^ 82 ≤ q_b ^ 50 := by
      have : q₀ ^ 26 * q₀ ^ 82 ≤ q₀ ^ 26 * q_b ^ 50 := by
        calc q₀ ^ 26 * q₀ ^ 82 = q₀ ^ 108 := by rw [← pow_add]
          _ ≤ q₀ ^ 26 * q_b ^ 50 := h108
      exact le_of_mul_le_mul_left this (pow_pos hq₀.pos 26)
    have hsq : (q₀ ^ 41) ^ 2 ≤ (q_b ^ 25) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; exact h82
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hqb_pow_lt : q_b ^ (2 * eb) < q₀ ^ u * q₃ := hσb ▸ pow_lt_sigma_t29a hqb (by omega)
  have hqb_35 : q_b ^ 35 < q₀ ^ (12 * u + 13) := by
    have h48 : q_b ^ 48 < q₀ ^ (12 * u + 13) * q_b ^ 13 := by
      have h1 : q_b ^ 4 ≤ q_b ^ (2 * eb) := Nat.pow_le_pow_right hqb.one_le (by omega)
      have h2 : q_b ^ 4 < q₀ ^ u * q₃ := lt_of_le_of_lt h1 hqb_pow_lt
      have h3 : q_b ^ 48 < q₀ ^ (u * 12) * q₃ ^ 12 := by
        simpa only [← pow_mul, mul_pow] using Nat.pow_lt_pow_left h2 (by decide : 12 ≠ 0)
      calc q_b ^ 48 < q₀ ^ (u * 12) * q₃ ^ 12 := h3
        _ ≤ q₀ ^ (u * 12) * (q₀ * q_b) ^ 13 := Nat.mul_le_mul_left _ hle
        _ = q₀ ^ (12 * u + 13) * q_b ^ 13 := by rw [mul_pow, ← mul_assoc, ← pow_add, mul_comm u 12]
    have hsplit : q_b ^ 35 * q_b ^ 13 = q_b ^ 48 := by rw [← pow_add]
    rw [← hsplit] at h48
    exact lt_of_mul_lt_mul_right h48 (Nat.zero_le _)
  have hu4 : 4 ≤ u := by
    by_contra hlt4
    have hu3 : 12 * u + 13 ≤ 49 := by omega
    have hqb35_49 : q_b ^ 35 < q₀ ^ 49 :=
      lt_of_lt_of_le hqb_35 (Nat.pow_le_pow_right hq₀.one_le hu3)
    have hqb5 : q_b ^ 5 < q₀ ^ 7 := by
      have h7 : (q_b ^ 5) ^ 7 < (q₀ ^ 7) ^ 7 := by
        simpa only [← pow_mul] using hqb35_49
      exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) h7
    have hqb25 : q_b ^ 25 < q₀ ^ 35 := by
      simpa only [← pow_mul] using Nat.pow_lt_pow_left hqb5 (by decide : 5 ≠ 0)
    have hq0_35 : q₀ ^ 35 < q₀ ^ 41 := Nat.pow_lt_pow_right hq₀.one_lt (by decide)
    omega
  have hqb_elim : q_b ^ (4 * eb - ab) < q₀ ^ (2 * u + a₀) := by
    have hsq : q_b ^ (4 * eb) < q₀ ^ (2 * u + a₀) * q_b ^ ab := by
      have h1 : q_b ^ (2 * eb * 2) < q₀ ^ (u * 2) * q₃ ^ 2 := by
        simpa only [← pow_mul, mul_pow] using Nat.pow_lt_pow_left hqb_pow_lt (by decide : 2 ≠ 0)
      have h2 : q₃ ^ 2 < q₀ ^ a₀ * q_b ^ ab := by omega
      calc q_b ^ (4 * eb) = q_b ^ (2 * eb * 2) := by congr 1; omega
        _ < q₀ ^ (u * 2) * q₃ ^ 2 := h1
        _ < q₀ ^ (u * 2) * (q₀ ^ a₀ * q_b ^ ab) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos hq₀.pos _)
        _ = q₀ ^ (2 * u + a₀) * q_b ^ ab := by rw [← mul_assoc, ← pow_add, mul_comm u 2]
    have hsp : q_b ^ (4 * eb - ab) * q_b ^ ab = q_b ^ (4 * eb) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hsp] at hsq
    exact lt_of_mul_lt_mul_right hsq (Nat.zero_le _)
  have hqb4_bound : (u = 4 → q_b ^ 4 < q₀ ^ 11) ∧ (5 ≤ u → q_b ^ 4 < q₀ ^ (u + 8)) := by
    constructor
    · intro hu_eq
      by_cases ha4 : a₀ = 4
      · have hab_odd : ab % 2 = 1 := by
          by_contra hev
          have hab_eq : ab / 2 * 2 = ab := by omega
          have hsq_eq : q₃ ^ 2 + q₃ + 1 = (q₀ ^ 2 * q_b ^ (ab / 2)) ^ 2 := by
            rw [hσ3, ha4, mul_pow, ← pow_mul, ← pow_mul, hab_eq]
          set y := q₀ ^ 2 * q_b ^ (ab / 2)
          have hq3_pos : 0 < q₃ := hq₃.pos
          have hlt1 : q₃ < y := by nlinarith
          have hlt2 : y < q₃ + 1 := by nlinarith
          omega
        have hdet5 : 5 ≤ 4 * eb - ab := by omega
        have hqb5 : q_b ^ 5 < q₀ ^ 12 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet5) (by simpa only [hu_eq, ha4] using hqb_elim)
        have h20 : (q_b ^ 4) ^ 5 < (q₀ ^ 11) ^ 5 := by
          have h1 := Nat.pow_lt_pow_left hqb5 (by decide : 4 ≠ 0)
          rw [← pow_mul, ← pow_mul] at h1
          have h2 : q₀ ^ 48 < q₀ ^ 55 := Nat.pow_lt_pow_right hq₀.one_lt (by decide)
          calc (q_b ^ 4) ^ 5 = q_b ^ (5 * 4) := by rw [← pow_mul]
            _ < q₀ ^ (12 * 4) := h1
            _ = q₀ ^ 48 := by ring
            _ < q₀ ^ 55 := h2
            _ = (q₀ ^ 11) ^ 5 := by rw [← pow_mul]
        exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h20
      · have hdet4 : 4 ≤ 4 * eb - ab := by omega
        have hle11 : 2 * u + a₀ ≤ 11 := by omega
        exact lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet4)
          (lt_of_lt_of_le hqb_elim (Nat.pow_le_pow_right hq₀.one_le hle11))
    · intro hu5
      have hdet4 : 4 ≤ 4 * eb - ab := by omega
      have hle_u8 : 2 * u + a₀ ≤ u + 8 := by omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet4)
        (lt_of_lt_of_le hqb_elim (Nat.pow_le_pow_right hq₀.one_le hle_u8))
  have habc := abc_eb_n96_t29a K hABC hq₀ hqb hq₃ hqb3 hu hσb
  have h48 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) <
      (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
    have h1 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
    have hle_r : (q₃ : ℝ) ^ 12 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 := by exact_mod_cast hle
    have hle4 : (q₃ : ℝ) ^ 48 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 52 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hle_r 4
    have hL : (((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96) ^ 48 =
        (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
      congr 1; congr 1; omega
    rw [hL] at h1
    have hR : ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 48 ≤
        (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
      have heq1 : ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 48 =
          ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * (q₃ : ℝ) ^ 48 := by
        simp only [mul_pow, ← pow_mul]
      have heq2 : ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * ((q₀ : ℝ) * (q_b : ℝ)) ^ 52 =
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
        rw [mul_pow, ← pow_mul]
        have hq0_add : (q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52 = (q₀ : ℝ) ^ 100 := by rw [← pow_add]
        have hqb_add : (q_b : ℝ) ^ 4704 * (q_b : ℝ) ^ 52 = (q_b : ℝ) ^ 4756 := by rw [← pow_add]
        calc ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52)
            = (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 4704 * (q_b : ℝ) ^ 52) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ (4 * 1189) := by rw [hq0_add, hqb_add]
      rw [heq1, ← heq2]
      exact mul_le_mul_of_nonneg_left hle4 (by positivity)
    exact lt_of_lt_of_le h1 hR
  have hconst_bound : (3 : ℝ) ^ 4608 < (2 : ℝ) ^ 4608 * M₉₆ ^ 814 := by
    have h34 : (3 : ℝ) ^ 34 < (2 : ℝ) ^ 34 * (10 : ℝ) ^ 6 := by norm_num
    have h18 : (3 : ℝ) ^ 18 < (2 : ℝ) ^ 18 * (10 : ℝ) ^ 4 := by norm_num
    have h135 := pow_lt_pow_left₀ h34 (by positivity) (by decide : 135 ≠ 0)
    have hmul := mul_lt_mul'' h135 h18 (by positivity) (by positivity)
    have hL : ((3 : ℝ) ^ 34) ^ 135 * (3 : ℝ) ^ 18 = (3 : ℝ) ^ 4608 := by rw [← pow_mul, ← pow_add]
    have hR : ((2 : ℝ) ^ 34 * (10 : ℝ) ^ 6) ^ 135 * ((2 : ℝ) ^ 18 * (10 : ℝ) ^ 4) =
        (2 : ℝ) ^ 4608 * (10 : ℝ) ^ 814 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ (34 * 135) * (10 : ℝ) ^ (6 * 135) * ((2 : ℝ) ^ 18 * (10 : ℝ) ^ 4)
          = ((2 : ℝ) ^ (34 * 135) * (2 : ℝ) ^ 18) * ((10 : ℝ) ^ (6 * 135) * (10 : ℝ) ^ 4) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (2 : ℝ) ^ 4608 * (10 : ℝ) ^ 814 := by rw [← pow_add, ← pow_add]
    rw [hL, hR] at hmul
    have hM814 : (10 : ℝ) ^ 814 < M₉₆ ^ 814 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    exact lt_trans hmul (mul_lt_mul_of_pos_left hM814 (by positivity))
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀.one_le
  have hle_r : (q₃ : ℝ) ^ 12 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 := by exact_mod_cast hle
  by_cases hu_eq4 : u = 4
  · have hqb4_r : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ 11 := by exact_mod_cast hqb4_bound.1 hu_eq4
    have hq0_645 : (q₀ : ℝ) ^ 645 < M₉₆ ^ 5422 := by
      have h1 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 <
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
        have hstep1 : (q₀ : ℝ) ^ (4608 * (u - 1)) = (q₀ : ℝ) ^ 13824 := by rw [hu_eq4]
        rw [hstep1] at h48
        have hstep2 : ((q_b : ℝ) ^ 4) ^ 1189 < ((q₀ : ℝ) ^ 11) ^ 1189 :=
          pow_lt_pow_left₀ hqb4_r (by positivity) (by decide)
        have hstep3 := lt_trans h48 (mul_lt_mul_of_pos_left hstep2 (by positivity))
        have hR : (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q₀ : ℝ) ^ 11) ^ 1189 =
            (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
          rw [← pow_mul, mul_assoc, ← pow_add]
        rwa [hR] at hstep3
      have h2 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 <
          (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 := by
        calc (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824
            < (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := h1
          _ < ((2 : ℝ) ^ 4608 * M₉₆ ^ 814) * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
              have := mul_lt_mul_of_pos_right hconst_bound (by positivity : (0 : ℝ) < M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179)
              simpa only [mul_assoc] using this
          _ = (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 := by
              rw [mul_assoc ((2 : ℝ) ^ 4608), ← pow_add]
      have hspL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 = (q₀ : ℝ) ^ 645 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by
        have hadd : (q₀ : ℝ) ^ 13824 = (q₀ : ℝ) ^ 645 * (q₀ : ℝ) ^ 13179 := by rw [← pow_add]
        rw [hadd]; simp only [mul_assoc, mul_comm]
      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 = M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by
        simp only [mul_assoc, mul_comm]
      rw [hspL, hspR] at h2
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 9 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_645 (by decide)
    refine ⟨hu4, hq0_lt, ?_⟩
    have hrad48 : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 48 < (M₉₆ ^ 72) ^ 48 := by
      push_cast
      have hqb_100 : (q_b : ℝ) ^ 100 < (q₀ : ℝ) ^ 275 := by
        simpa only [← pow_mul] using pow_lt_pow_left₀ hqb4_r (by positivity) (by decide : 25 ≠ 0)
      have hq3_48 : (q₃ : ℝ) ^ 48 ≤ (q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52 := by
        simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (by positivity) hle_r 4
      calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 48
          = (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * (q₃ : ℝ) ^ 48 := by rw [mul_pow, mul_pow]
        _ ≤ (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52) :=
            mul_le_mul_of_nonneg_left hq3_48 (by positivity)
        _ = ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 48 * (q_b : ℝ) ^ 52) := by ring
        _ = (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ 100 := by rw [← pow_add, ← pow_add]
        _ < (q₀ : ℝ) ^ 100 * (q₀ : ℝ) ^ 275 := mul_lt_mul_of_pos_left hqb_100 (by positivity)
        _ = (q₀ : ℝ) ^ 375 := by rw [← pow_add]
        _ ≤ (q₀ : ℝ) ^ 384 := pow_le_pow_right₀ hq0_ge1 (by decide)
        _ < (M₉₆ ^ 9) ^ 384 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
        _ = (M₉₆ ^ 72) ^ 48 := by rw [← pow_mul, ← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 48 (by positivity) hrad48
  · have hu5 : 5 ≤ u := by omega
    have hu7 : u ≤ 7 := by omega
    have hqb4_r : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ (u + 8) := by exact_mod_cast hqb4_bound.2 hu5
    have hq0_2875 : (q₀ : ℝ) ^ 2875 < M₉₆ ^ 5422 := by
      have hexp_ge : 2875 + (100 + 1189 * (u + 8)) ≤ 4608 * (u - 1) := by omega
      have h1 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) <
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
        have hL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) ≤
            (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq0_ge1 hexp_ge) (by positivity)
        have hstep2 : ((q_b : ℝ) ^ 4) ^ 1189 < ((q₀ : ℝ) ^ (u + 8)) ^ 1189 :=
          pow_lt_pow_left₀ hqb4_r (by positivity) (by decide)
        have hstep3 := lt_trans (lt_of_le_of_lt hL h48) (mul_lt_mul_of_pos_left hstep2 (by positivity))
        have hR : (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q₀ : ℝ) ^ (u + 8)) ^ 1189 =
            (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
          rw [← pow_mul, mul_assoc, ← pow_add, mul_comm (u + 8) 1189]
        rwa [hR] at hstep3
      have h2 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) <
          (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
        calc (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8)))
            < (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := h1
          _ < ((2 : ℝ) ^ 4608 * M₉₆ ^ 814) * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
              have := mul_lt_mul_of_pos_right hconst_bound
                (by positivity : (0 : ℝ) < M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)))
              simpa only [mul_assoc] using this
          _ = (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
              rw [mul_assoc ((2 : ℝ) ^ 4608), ← pow_add]
      have hspL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) =
          (q₀ : ℝ) ^ 2875 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by
        rw [pow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) =
          M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by
        simp only [mul_assoc, mul_comm]
      rw [hspL, hspR] at h2
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    have hq0_lt2 : (q₀ : ℝ) < M₉₆ ^ 2 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_2875 (by decide)
    have hq0_lt9 : (q₀ : ℝ) < M₉₆ ^ 9 := lt_of_lt_of_le hq0_lt2 (pow_le_pow_right₀ hM1 (by decide))
    refine ⟨hu4, hq0_lt9, ?_⟩
    have hrad48 : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 48 < (M₉₆ ^ 72) ^ 48 := by
      push_cast
      have hqb4_15 : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ 15 :=
        lt_of_lt_of_le hqb4_r (pow_le_pow_right₀ hq0_ge1 (by omega))
      have hqb_100 : (q_b : ℝ) ^ 100 < (q₀ : ℝ) ^ 375 := by
        simpa only [← pow_mul] using pow_lt_pow_left₀ hqb4_15 (by positivity) (by decide : 25 ≠ 0)
      have hq3_48 : (q₃ : ℝ) ^ 48 ≤ (q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52 := by
        simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (by positivity) hle_r 4
      calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 48
          = (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * (q₃ : ℝ) ^ 48 := by rw [mul_pow, mul_pow]
        _ ≤ (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52) :=
            mul_le_mul_of_nonneg_left hq3_48 (by positivity)
        _ = ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 48 * (q_b : ℝ) ^ 52) := by ring
        _ = (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ 100 := by rw [← pow_add, ← pow_add]
        _ < (q₀ : ℝ) ^ 100 * (q₀ : ℝ) ^ 375 := mul_lt_mul_of_pos_left hqb_100 (by positivity)
        _ = (q₀ : ℝ) ^ 475 := by rw [← pow_add]
        _ ≤ (q₀ : ℝ) ^ 1728 := pow_le_pow_right₀ hq0_ge1 (by decide)
        _ < (M₉₆ ^ 2) ^ 1728 := pow_lt_pow_left₀ hq0_lt2 (by positivity) (by decide)
        _ = (M₉₆ ^ 72) ^ 48 := by rw [← pow_mul, ← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 48 (by positivity) hrad48

/-! ### Tranche 3 — Helpers Secteur 2 (`v = 0, 2 ≤ u` & `v = 1, u = 0`) & Assemblage `T29a` -/

private theorem rad_bound_from_q0_qb_lt_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ a₀ ab : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    {B : ℝ} (hB1 : (1 : ℝ) ≤ B)
    (hq0qb : ((q₀ * q_b : ℕ) : ℝ) < B ^ 10) :
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < max (B ^ 21) ((max (K (1 / 96)) 1) ^ 169) := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  by_cases hth : (q₀ * q_b) ^ 13 < q₃ ^ 12
  · have hq3 := sector2_e3_threshold_n96_abc K hABC hq₀ hqb hq₃ hσ₃ hth
    have hrad : ((q₀ * q_b * q₃ : ℕ) : ℝ) < M₉₆ ^ 66 := by
      have hnat : q₀ * q_b * q₃ < q₃ ^ 3 := by
        have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt hqb_lt
        have h2 : q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃.pos
        simpa only [pow_succ, pow_zero, one_mul] using h2
      calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
        _ < (M₉₆ ^ 22) ^ 3 := pow_lt_pow_left₀ hq3 (by positivity) (by decide)
        _ = M₉₆ ^ 66 := by rw [← pow_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_le hrad (pow_le_pow_right₀ hM1 (by decide))) (le_max_right _ _)
  · have hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13 := by omega
    have hq3_12 : (q₃ : ℝ) ^ 12 < (B ^ 11) ^ 12 := by
      have hle_r : (q₃ : ℝ) ^ 12 ≤ ((q₀ * q_b : ℕ) : ℝ) ^ 13 := by exact_mod_cast hle
      calc (q₃ : ℝ) ^ 12 ≤ ((q₀ * q_b : ℕ) : ℝ) ^ 13 := hle_r
        _ < (B ^ 10) ^ 13 := pow_lt_pow_left₀ hq0qb (by positivity) (by decide)
        _ = B ^ 130 := by rw [← pow_mul]
        _ ≤ B ^ 132 := pow_le_pow_right₀ hB1 (by decide)
        _ = (B ^ 11) ^ 12 := by rw [← pow_mul]
    have hq3_lt : (q₃ : ℝ) < B ^ 11 := lt_of_pow_lt_pow_left₀ 12 (by positivity) hq3_12
    have hrad : ((q₀ * q_b * q₃ : ℕ) : ℝ) < B ^ 21 := by
      have hcast : ((q₀ * q_b * q₃ : ℕ) : ℝ) = ((q₀ * q_b : ℕ) : ℝ) * (q₃ : ℝ) := by push_cast; rfl
      rw [hcast]
      calc ((q₀ * q_b : ℕ) : ℝ) * (q₃ : ℝ) < B ^ 10 * B ^ 11 :=
            mul_lt_mul'' hq0qb hq3_lt (by positivity) (by positivity)
        _ = B ^ 21 := by rw [← pow_add]
    exact lt_of_lt_of_le hrad (le_max_left _ _)

private theorem sector2_v0_u_ge_two_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u a₀ ab : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hqb3 : 3 ≤ q_b) (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (heb : 1 ≤ eb) (hu : 2 ≤ u)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab) :
    ((q₀ * q_b * q₃ : ℕ) : ℝ) <
      max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM0_1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK96_10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM96_10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK96_10 (le_max_left _ _)
  rcases (by omega : eb = 1 ∨ 2 ≤ eb) with rfl | heb2
  · rw [show 2 * 1 = 2 by decide, sigma_two_eq_t29a hqb] at hσb
    have hu3 : 3 ≤ u := by
      by_contra hlt
      have hu2 : u = 2 := by omega
      rw [hu2] at hσb
      have hlt1 : q_b < q₀ := by nlinarith
      have hlt2 : q₀ < q_b + 1 := by nlinarith
      omega
    have hq0_lt_qb : q₀ < q_b := by
      have h1 : q₀ ^ 3 ≤ q₀ ^ u := Nat.pow_le_pow_right hq₀.one_le hu3
      have h2 : q_b ^ 2 + q_b + 1 < q_b ^ 3 := by nlinarith
      have h3 : q₀ ^ 3 < q_b ^ 3 := by omega
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
    have hqb_lt_M0 := sector2_phi3_prime_pow_n24_abc K hABC hqb hq₀ hq0_lt_qb hσb
    have hq0qb : ((q₀ * q_b : ℕ) : ℝ) < M₀ ^ 10 := by
      have hnat : q₀ * q_b < q_b ^ 2 := by nlinarith
      calc ((q₀ * q_b : ℕ) : ℝ) < ((q_b ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (q_b : ℝ) ^ 2 := by push_cast; rfl
        _ < (M₀ ^ 5) ^ 2 := pow_lt_pow_left₀ hqb_lt_M0 (by positivity) (by decide)
        _ = M₀ ^ 10 := by rw [← pow_mul]
    have hbd := rad_bound_from_q0_qb_lt_t29a K hABC hq₀ hqb hq₃ hq₀_lt hqb_lt hσ₃ hM0_1 hq0qb
    have hM21 : M₀ ^ 21 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := by
      calc M₀ ^ 21 ≤ M₀ ^ 33 := pow_le_pow_right₀ hM0_1 (by decide)
        _ ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := le_mul_of_one_le_left (by positivity) (by norm_num)
    exact lt_of_lt_of_le hbd (max_le_max hM21 le_rfl)
  · have hsub_pos : 0 < q_b - 1 := by omega
    have habc_eq : 1 + (q_b - 1) * q₀ ^ u = q_b ^ (2 * eb + 1) := by
      rw [← hσb]; exact one_add_pred_mul_sigma_one_prime_pow hqb (2 * eb)
    have hrad : radical (1 * ((q_b - 1) * q₀ ^ u) * q_b ^ (2 * eb + 1)) ≤ q_b ^ 2 * q₀ := by
      have hM_pos : 0 < (q_b - 1) * q₀ * q_b := Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hqb.pos
      have hle : radical (1 * ((q_b - 1) * q₀ ^ u) * q_b ^ (2 * eb + 1)) ≤ (q_b - 1) * q₀ * q_b := by
        refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
        rw [one_mul] at hdvd
        rcases hr.dvd_mul.mp hdvd with h1 | hqbp
        · rcases hr.dvd_mul.mp h1 with hsub | hq0p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hqbp) _
      have h2 : (q_b - 1) * q₀ * q_b ≤ q_b ^ 2 * q₀ := by
        have h1 : (q_b - 1) * q_b ≤ q_b * q_b := Nat.mul_le_mul_right q_b (Nat.sub_le q_b 1)
        calc (q_b - 1) * q₀ * q_b = ((q_b - 1) * q_b) * q₀ := by ring
          _ ≤ (q_b * q_b) * q₀ := Nat.mul_le_mul_right _ h1
          _ = q_b ^ 2 * q₀ := by ring
      exact le_trans hle h2
    have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
      (Nat.mul_pos hsub_pos (pow_pos hq₀.pos u)) habc_eq (Nat.coprime_one_left _) hrad (by decide)
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
    have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
    have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
    have habc' : ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96 < M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by
      have hK96 : K (1 / 96) ^ 96 ≤ M₉₆ ^ 96 := pow_le_pow_left₀ hK_pos.le hK_le 96
      have hcast : ((q_b ^ 2 * q₀ : ℕ) : ℝ) ^ 97 = (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by push_cast; ring
      rw [hcast] at habc
      calc ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96 < K (1 / 96) ^ 96 * ((q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97) := habc
        _ ≤ M₉₆ ^ 96 * ((q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97) := mul_le_mul_of_nonneg_right hK96 (by positivity)
        _ = M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by ring
    have hlow1 : (q_b : ℝ) ^ 5 ≤ ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hqb.one_le (by omega : 5 ≤ 2 * eb + 1)
    have hlow2 : (2 : ℝ) * (q_b : ℝ) * (q₀ : ℝ) ^ 2 ≤ (3 : ℝ) * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) := by
      have h1 : 2 * q_b ≤ 3 * (q_b - 1) := by omega
      have h2 : q₀ ^ 2 ≤ q₀ ^ u := Nat.pow_le_pow_right hq₀.one_le hu
      have h3 : 2 * q_b * q₀ ^ 2 ≤ 3 * (q_b - 1) * q₀ ^ u := by
        calc 2 * q_b * q₀ ^ 2 ≤ (3 * (q_b - 1)) * q₀ ^ u := Nat.mul_le_mul h1 h2
          _ = 3 * (q_b - 1) * q₀ ^ u := by ring
      have h4 : 2 * q_b * q₀ ^ 2 ≤ 3 * q_b ^ (2 * eb + 1) := by linarith [habc_eq]
      exact_mod_cast h4
    have hmul : (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112 <
        (3 : ℝ) ^ 56 * M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by
      have hp1 : ((q_b : ℝ) ^ 5) ^ 40 ≤ ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 40 :=
        pow_le_pow_left₀ (by positivity) hlow1 40
      have hp2 : ((2 : ℝ) * (q_b : ℝ) * (q₀ : ℝ) ^ 2) ^ 56 ≤
          ((3 : ℝ) * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ)) ^ 56 :=
        pow_le_pow_left₀ (by positivity) hlow2 56
      have hprod : ((q_b : ℝ) ^ 5) ^ 40 * ((2 : ℝ) * (q_b : ℝ) * (q₀ : ℝ) ^ 2) ^ 56 ≤
          ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 40 * ((3 : ℝ) * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ)) ^ 56 :=
        mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have hL : ((q_b : ℝ) ^ 5) ^ 40 * ((2 : ℝ) * (q_b : ℝ) * (q₀ : ℝ) ^ 2) ^ 56 =
          (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112 := by ring
      have hR : ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 40 * ((3 : ℝ) * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ)) ^ 56 =
          (3 : ℝ) ^ 56 * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96 := by ring
      rw [hL, hR] at hprod
      have hlt := mul_lt_mul_of_pos_left habc' (by positivity : (0 : ℝ) < (3 : ℝ) ^ 56)
      calc (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112
          ≤ (3 : ℝ) ^ 56 * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96 := hprod
        _ < (3 : ℝ) ^ 56 * (M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97) := hlt
        _ = (3 : ℝ) ^ 56 * M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by ring
    have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
    have hqb_ge1 : (1 : ℝ) ≤ (q_b : ℝ) := by exact_mod_cast hqb.one_le
    have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀.one_le
    have h3_56 : (3 : ℝ) ^ 56 < (2 : ℝ) ^ 56 * M₉₆ ^ 10 := by
      have h28 : (3 : ℝ) ^ 28 < (2 : ℝ) ^ 28 * (10 : ℝ) ^ 5 := by norm_num
      have hsq := pow_lt_pow_left₀ h28 (by positivity) (by decide : 2 ≠ 0)
      have hL : ((3 : ℝ) ^ 28) ^ 2 = (3 : ℝ) ^ 56 := by rw [← pow_mul]
      have hR : ((2 : ℝ) ^ 28 * (10 : ℝ) ^ 5) ^ 2 = (2 : ℝ) ^ 56 * (10 : ℝ) ^ 10 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [hL, hR] at hsq
      exact lt_trans hsq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hM96_10 (by norm_num) (by decide)) (by positivity))
    have hnet : (q_b : ℝ) ^ 62 * (q₀ : ℝ) ^ 15 < M₉₆ ^ 106 := by
      have h1 : (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112 <
          (2 : ℝ) ^ 56 * M₉₆ ^ 106 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by
        calc (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112
            < (3 : ℝ) ^ 56 * M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := hmul
          _ < ((2 : ℝ) ^ 56 * M₉₆ ^ 10) * M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by
              have := mul_lt_mul_of_pos_right h3_56
                (by positivity : (0 : ℝ) < M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97)
              simpa only [mul_assoc] using this
          _ = (2 : ℝ) ^ 56 * M₉₆ ^ 106 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by
              have : M₉₆ ^ 10 * M₉₆ ^ 96 = M₉₆ ^ 106 := by rw [← pow_add]
              calc (2 : ℝ) ^ 56 * M₉₆ ^ 10 * M₉₆ ^ 96 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97
                  = (2 : ℝ) ^ 56 * (M₉₆ ^ 10 * M₉₆ ^ 96) * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by ring
                _ = (2 : ℝ) ^ 56 * M₉₆ ^ 106 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 := by rw [this]
      have hspL : (2 : ℝ) ^ 56 * (q_b : ℝ) ^ 256 * (q₀ : ℝ) ^ 112 =
          ((q_b : ℝ) ^ 62 * (q₀ : ℝ) ^ 15) * ((2 : ℝ) ^ 56 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97) := by ring
      have hspR : (2 : ℝ) ^ 56 * M₉₆ ^ 106 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97 =
          M₉₆ ^ 106 * ((2 : ℝ) ^ 56 * (q_b : ℝ) ^ 194 * (q₀ : ℝ) ^ 97) := by ring
      rw [hspL, hspR] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hqb_lt2 : (q_b : ℝ) < M₉₆ ^ 2 := by
      have h62 : (q_b : ℝ) ^ 62 < M₉₆ ^ 106 :=
        lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq0_ge1)) hnet
      exact lt_pow_of_pow_lt_pow_e1o3 hM96_1 (by decide) h62 (by decide)
    have hq0_lt8 : (q₀ : ℝ) < M₉₆ ^ 8 := by
      have h15 : (q₀ : ℝ) ^ 15 < M₉₆ ^ 106 :=
        lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hqb_ge1)) hnet
      exact lt_pow_of_pow_lt_pow_e1o3 hM96_1 (by decide) h15 (by decide)
    have hq0qb : ((q₀ * q_b : ℕ) : ℝ) < M₉₆ ^ 10 := by
      push_cast
      calc (q₀ : ℝ) * (q_b : ℝ) < M₉₆ ^ 8 * M₉₆ ^ 2 :=
            mul_lt_mul'' hq0_lt8 hqb_lt2 (by positivity) (by positivity)
        _ = M₉₆ ^ 10 := by rw [← pow_add]
    have hbd := rad_bound_from_q0_qb_lt_t29a K hABC hq₀ hqb hq₃ hq₀_lt hqb_lt hσ₃ hM96_1 hq0qb
    have hM21 : M₉₆ ^ 21 ≤ M₉₆ ^ 169 := pow_le_pow_right₀ hM96_1 (by decide)
    exact lt_of_lt_of_le (lt_of_lt_of_le hbd (max_le hM21 le_rfl)) (le_max_right _ _)

private theorem sector2_v1_u0_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb a₀ ab : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (heb : 1 ≤ eb) (ha₀ : 1 ≤ a₀) (hab : 1 ≤ ab)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₃)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab) :
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 169 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hqb_eq3 : q_b = 3 := by
    have hmod : q₃ % q_b = 1 := hσb ▸ sigma_prime_pow_mod_self_t29a hqb
    have hq3_eq : q₃ = q_b * (q₃ / q_b) + 1 := by have := Nat.div_add_mod q₃ q_b; omega
    have hphi_mod : (q₃ ^ 2 + q₃ + 1) % q_b = 3 % q_b := by
      conv_lhs => rw [hq3_eq]
      have hid : (q_b * (q₃ / q_b) + 1) ^ 2 + (q_b * (q₃ / q_b) + 1) + 1 =
          3 + q_b * (q_b * (q₃ / q_b) ^ 2 + 3 * (q₃ / q_b)) := by ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hqb_dvd : q_b ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [hσ₃]; exact dvd_mul_of_dvd_right (dvd_pow_self q_b (by omega)) _
    have h0 : (q₃ ^ 2 + q₃ + 1) % q_b = 0 := Nat.mod_eq_zero_of_dvd hqb_dvd
    have h3_dvd : q_b ∣ 3 := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hqb Nat.prime_three).mp h3_dvd
  subst hqb_eq3
  have hab_eq1 : ab = 1 := by
    by_contra hne
    have h2 : 2 ≤ ab := by omega
    have h9 : 9 ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [hσ₃]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 h2) _
    exact not_nine_dvd_phi3_t29a q₃ h9
  subst hab_eq1
  rw [pow_one] at hσ₃
  rcases (by omega : a₀ = 1 ∨ a₀ = 2 ∨ 3 ≤ a₀) with rfl | rfl | ha3
  · exfalso; rw [pow_one] at hσ₃; nlinarith
  · exfalso
    exact sector2_v1_u0_a0_eq_two_impossible_pure_nat hq₀ heb hσb (by linarith)
  · by_cases hth : (q₀ * 3) ^ 13 < q₃ ^ 12
    · have hq3 := sector2_e3_threshold_n96_abc K hABC hq₀ Nat.prime_three hq₃
        (by rw [pow_one]; exact hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * 3 ^ 1) hth
      have hnat : q₀ * 3 * q₃ < q₃ ^ 3 := by
        have h1 : q₀ * 3 < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt hqb_lt
        have h2 : q₀ * 3 * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃.pos
        simpa only [pow_succ, pow_zero, one_mul] using h2
      calc ((q₀ * 3 * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
        _ < (M₉₆ ^ 22) ^ 3 := pow_lt_pow_left₀ hq3 (by positivity) (by decide)
        _ = M₉₆ ^ 66 := by rw [← pow_mul]
        _ ≤ M₉₆ ^ 169 := pow_le_pow_right₀ hM1 (by decide)
    · have hle : q₃ ^ 12 ≤ (q₀ * 3) ^ 13 := by omega
      have h3q03 : 3 * q₀ ^ 3 < 2 * q₃ ^ 2 := by
        have h1 : q₀ ^ 3 ≤ q₀ ^ a₀ := Nat.pow_le_pow_right hq₀.one_le ha3
        nlinarith
      have hq0_le10 : q₀ ≤ 10 := by
        have hpow6 := Nat.pow_lt_pow_left h3q03 (by decide : 6 ≠ 0)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow6
        have h1 : 3 ^ 6 * q₀ ^ 18 < 2 ^ 6 * (q₀ * 3) ^ 13 :=
          lt_of_lt_of_le hpow6 (Nat.mul_le_mul_left _ hle)
        rw [mul_pow] at h1
        have h2 : (3 ^ 6 * q₀ ^ 13) * q₀ ^ 5 < (3 ^ 6 * q₀ ^ 13) * (2 ^ 6 * 3 ^ 7) := by
          have hl : (3 ^ 6 * q₀ ^ 13) * q₀ ^ 5 = 3 ^ 6 * q₀ ^ 18 := by ring
          have hr : (3 ^ 6 * q₀ ^ 13) * (2 ^ 6 * 3 ^ 7) = 2 ^ 6 * (q₀ ^ 13 * 3 ^ 13) := by ring
          omega
        have hq05 : q₀ ^ 5 < 2 ^ 6 * 3 ^ 7 := Nat.lt_of_mul_lt_mul_left h2
        by_contra hgt
        have : 11 ^ 5 ≤ q₀ ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      have hq3_lt40 : q₃ < 40 := by
        have h1 : q₃ ^ 12 ≤ (10 * 3) ^ 13 := le_trans hle (Nat.pow_le_pow_left (by omega) 13)
        have h2 : (10 * 3) ^ 13 < 40 ^ 12 := by decide
        exact lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _) (lt_of_le_of_lt h1 h2)
      have hrad_lt : q₀ * 3 * q₃ < 10 ^ 4 := by nlinarith
      calc ((q₀ * 3 * q₃ : ℕ) : ℝ) < ((10 ^ 4 : ℕ) : ℝ) := by exact_mod_cast hrad_lt
        _ = (10 : ℝ) ^ 4 := by norm_num
        _ < M₉₆ ^ 4 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
        _ ≤ M₉₆ ^ 169 := pow_le_pow_right₀ hM1 (by decide)

private theorem sector2_e0_four_v0_u1_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ p g eb gb g₃ a₀ ab : ℕ}
    (hq₀_p : q₀.Prime) (hqb_p : q_b.Prime) (hq₃_p : q₃.Prime) (hp_p : p.Prime)
    (hq₀_ge3 : 3 ≤ q₀) (hq₀_lt3 : q₀ < q₃) (hqb_lt3 : q_b < q₃)
    (heb_pos : 1 ≤ eb) (ha₀_pos : 1 ≤ a₀) (hab_pos : 1 ≤ ab)
    (hg_pos : 0 < g) (hg3_le2 : g₃ ≤ 2) (hab_le : ab ≤ 2 * eb)
    (hσb_eq : σ 1 (q_b ^ (2 * eb)) = q₀)
    (hσ3_eq : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hpg : p * g = σ 1 (q₀ ^ 8))
    (hσ8_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1))
    (hg_supp : ∀ r ∈ g.primeFactors, r ∣ q_b * q₃)
    (hg_eq : g = q_b ^ gb * q₃ ^ g₃) :
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 169 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK96_10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM96_10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK96_10 (le_max_left _ _)
  have hqb_pow_lt_q0 : q_b ^ (2 * eb) < q₀ := hσb_eq ▸ pow_lt_sigma_t29a hqb_p (by omega)
  have hqb2_lt_q0 : q_b ^ 2 < q₀ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.one_le (by omega)) hqb_pow_lt_q0
  rcases (by omega : a₀ = 1 ∨ a₀ = 2 ∨ 3 ≤ a₀) with ha1 | ha2 | ha3
  · exfalso
    rw [ha1, pow_one] at hσ3_eq
    have hab_lt : q_b ^ ab < q₀ :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.one_le hab_le) hqb_pow_lt_q0
    have h1 : q₀ * q_b ^ ab < q₀ * q₀ := Nat.mul_lt_mul_of_pos_left hab_lt hq₀_p.pos
    nlinarith
  · by_cases hp_phi3 : p ∣ q₀ ^ 2 + q₀ + 1
    · have hp_le : p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_phi3
      have hA1 : (q_b * q₃) ^ 2 < q₀ ^ 9 := by
        have hab_lt : q_b ^ ab < q₀ :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.one_le hab_le) hqb_pow_lt_q0
        have hq3_2 : q₃ ^ 2 < q₀ ^ 3 := by
          rw [ha2] at hσ3_eq
          have h1 : q₀ ^ 2 * q_b ^ ab < q₀ ^ 2 * q₀ :=
            Nat.mul_lt_mul_of_pos_left hab_lt (pow_pos hq₀_p.pos 2)
          have h2 : q₀ ^ 2 * q₀ = q₀ ^ 3 := by ring
          omega
        have hmul := Nat.mul_lt_mul'' hqb2_lt_q0 hq3_2
        have hq04 : q₀ ^ 4 < q₀ ^ 9 := Nat.pow_lt_pow_right hq₀_p.one_lt (by decide)
        calc (q_b * q₃) ^ 2 = q_b ^ 2 * q₃ ^ 2 := by rw [mul_pow]
          _ < q₀ * q₀ ^ 3 := hmul
          _ = q₀ ^ 4 := by ring
          _ < q₀ ^ 9 := hq04
      have hA1_bd := (sector2_e0_four_caseA_branchA1_n96_abc K hABC hq₀_p hqb_p hq₃_p
        hp_p.pos hg_pos hpg hp_le hg_supp hA1).2
      exact lt_of_lt_of_le hA1_bd (pow_le_pow_right₀ hM96_1 (by decide))
    · exfalso
      have hpg_fac : p * g = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by rw [hpg, hσ8_fac]
      have hcop : Nat.Coprime p (q₀ ^ 2 + q₀ + 1) := hp_p.coprime_iff_not_dvd.mpr hp_phi3
      have hphi3_dvd : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃ := by
        rw [← hg_eq]
        exact hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg_fac⟩
      by_cases hq3_dvd : q₃ ∣ q₀ ^ 2 + q₀ + 1
      · exact sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat hq₀_p hqb_p hq₃_p
          hq₀_ge3 hq₀_lt3 hqb_lt3 ha₀_pos hσ3_eq hphi3_dvd hg3_le2 hq3_dvd
      · have hcop3 : Nat.Coprime (q₀ ^ 2 + q₀ + 1) (q₃ ^ g₃) :=
          (hq₃_p.coprime_iff_not_dvd.mpr hq3_dvd).symm.pow_right g₃
        have hphi3_qb : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb :=
          hcop3.dvd_of_dvd_mul_right hphi3_dvd
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hqb_p).mp hphi3_qb
        have hk_pos : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          rw [this, pow_zero] at hk; nlinarith
        have hqb_dvd_phi3 : q_b ∣ q₀ ^ 2 + q₀ + 1 := hk ▸ dvd_pow_self q_b (by omega)
        have hq0_mod : q₀ % q_b = 1 := hσb_eq ▸ sigma_prime_pow_mod_self_t29a hqb_p
        have hq0_eq : q₀ = q_b * (q₀ / q_b) + 1 := by have := Nat.div_add_mod q₀ q_b; omega
        have hphi_mod : (q₀ ^ 2 + q₀ + 1) % q_b = 3 % q_b := by
          conv_lhs => rw [hq0_eq]
          have hid : (q_b * (q₀ / q_b) + 1) ^ 2 + (q_b * (q₀ / q_b) + 1) + 1 =
              3 + q_b * (q_b * (q₀ / q_b) ^ 2 + 3 * (q₀ / q_b)) := by ring
          rw [hid, Nat.add_mul_mod_self_left]
        have hqb_eq3 : q_b = 3 :=
          (Nat.prime_dvd_prime_iff_eq hqb_p Nat.prime_three).mp
            (Nat.dvd_of_mod_eq_zero (by have := Nat.mod_eq_zero_of_dvd hqb_dvd_phi3; omega))
        rw [hqb_eq3] at hk
        have hk_le1 : k ≤ 1 := by
          by_contra h2; exact not_nine_dvd_phi3_t29a q₀ (hk ▸ Nat.pow_dvd_pow 3 (by omega : 2 ≤ k))
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hk; nlinarith
  · have h7 := sector2_v0_u1_a0_ge_three_pure_nat hqb_p heb_pos ha3 hab_pos hσb_eq hσ3_eq
    by_cases hth : (q₀ * q_b) ^ 13 < q₃ ^ 12
    · have hq3 := sector2_e3_threshold_n96_abc K hABC hq₀_p hqb_p hq₃_p hσ3_eq hth
      have hnat : q₀ * q_b * q₃ < q₃ ^ 3 := by
        have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt3 hqb_lt3
        have h2 : q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_p.pos
        simpa only [pow_succ, pow_zero, one_mul] using h2
      calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
        _ < (M₉₆ ^ 22) ^ 3 := pow_lt_pow_left₀ hq3 (by positivity) (by decide)
        _ = M₉₆ ^ 66 := by rw [← pow_mul]
        _ ≤ M₉₆ ^ 169 := pow_le_pow_right₀ hM96_1 (by decide)
    · have hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13 := by omega
      have h14 : (q₀ * q_b) ^ 14 < 64 * (q₀ * q_b) ^ 13 := by
        have hsq := Nat.pow_lt_pow_left h7 (by decide : 2 ≠ 0)
        have hL : ((q₀ * q_b) ^ 7) ^ 2 = (q₀ * q_b) ^ 14 := by rw [← pow_mul]
        have hR : (8 * q₃ ^ 6) ^ 2 = 64 * q₃ ^ 12 := by ring
        rw [hL, hR] at hsq
        exact lt_of_lt_of_le hsq (Nat.mul_le_mul_left 64 hle)
      have hlt64 : q₀ * q_b < 64 := by
        have hsp : (q₀ * q_b) ^ 14 = (q₀ * q_b) * (q₀ * q_b) ^ 13 := pow_succ' _ 13
        rw [hsp] at h14
        exact lt_of_mul_lt_mul_right h14 (Nat.zero_le _)
      have hq3_lt128 : q₃ < 128 := by
        have h1 : q₃ ^ 12 ≤ 64 ^ 13 := le_trans hle (Nat.pow_le_pow_left hlt64.le 13)
        have h2 : 64 ^ 13 < 128 ^ 12 := by decide
        exact lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _) (lt_of_le_of_lt h1 h2)
      have hrad_lt : q₀ * q_b * q₃ < 10 ^ 4 := by nlinarith
      calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((10 ^ 4 : ℕ) : ℝ) := by exact_mod_cast hrad_lt
        _ = (10 : ℝ) ^ 4 := by norm_num
        _ < M₉₆ ^ 4 := pow_lt_pow_left₀ hM96_10 (by norm_num) (by decide)
        _ ≤ M₉₆ ^ 169 := pow_le_pow_right₀ hM96_1 (by decide)

private theorem sector2_e0_four_v1_u_ge1_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ p g eb gb g₃ u a₀ ab : ℕ}
    (hq₀_p : q₀.Prime) (hqb_p : q_b.Prime) (hq₃_p : q₃.Prime) (hp_p : p.Prime)
    (hq₀_odd : Odd q₀) (hqb_odd : Odd q_b) (hq₃_odd : Odd q₃)
    (hq₀_ge3 : 3 ≤ q₀) (hqb_ge3 : 3 ≤ q_b) (hq₀_lt3 : q₀ < q₃) (hqb_lt3 : q_b < q₃)
    (heb_pos : 1 ≤ eb) (hu_pos : 1 ≤ u) (ha₀_pos : 1 ≤ a₀) (hab_pos : 1 ≤ ab)
    (hg_pos : 0 < g) (hg3_le1 : g₃ ≤ 1) (hgbab : gb + ab ≤ 2 * eb) (hua : u + a₀ ≤ 8)
    (hσb_eq : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hσ3_eq : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hpg : p * g = σ 1 (q₀ ^ 8))
    (hσ8_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1))
    (hdich : (p ∣ q₀ ^ 2 + q₀ + 1 ∧ ¬ p ∣ q₀ ^ 6 + q₀ ^ 3 + 1) ∨
             (¬ p ∣ q₀ ^ 2 + q₀ + 1 ∧ p ∣ q₀ ^ 6 + q₀ ^ 3 + 1))
    (hg_supp : ∀ r ∈ g.primeFactors, r ∣ q_b * q₃)
    (hg_eq : g = q_b ^ gb * q₃ ^ g₃) :
    ((q₀ * q_b * q₃ : ℕ) : ℝ) <
      max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM0_1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hpg_fac : p * g = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by rw [hpg, hσ8_fac]
  rcases (by omega : eb = 1 ∨ 2 ≤ eb) with heb1 | heb2
  · exfalso
    rw [heb1, show 2 * 1 = 2 by decide, sigma_two_eq_t29a hqb_p] at hσb_eq
    rcases (by omega : ab = 1 ∨ ab = 2) with hab1 | hab2
    · rw [hab1, pow_one] at hσ3_eq
      have hgb_le1 : gb ≤ 1 := by omega
      have hg_dvd_prod : g ∣ q_b * q₃ := by
        rw [hg_eq]
        exact mul_dvd_mul
          (by simpa only [pow_one] using Nat.pow_dvd_pow q_b hgb_le1)
          (by simpa only [pow_one] using Nat.pow_dvd_pow q₃ hg3_le1)
      have hdiv : (q₀ ^ 2 + q₀ + 1 ∣ q_b * q₃) ∨ (q₀ ^ 6 + q₀ ^ 3 + 1 ∣ q_b * q₃) := by
        rcases hdich with ⟨_, hnp9⟩ | ⟨hnp3, _⟩
        · right
          have hcop := hp_p.coprime_iff_not_dvd.mpr hnp9
          exact dvd_trans (hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 2 + q₀ + 1, by linarith⟩) hg_dvd_prod
        · left
          have hcop := hp_p.coprime_iff_not_dvd.mpr hnp3
          exact dvd_trans (hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg_fac⟩) hg_dvd_prod
      exact sector2_v1_eb1_ab1_e0_four_impossible_pure_nat hq₀_p hqb_p hq₃_p
        hq₀_ge3 hqb_lt3 hu_pos hσb_eq hσ3_eq hdiv
    · rw [hab2] at hσ3_eq
      exact sector2_v1_eb1_ab2_impossible_pure_nat (hq₀_odd.pow) hqb_odd hq₃_odd
        hqb_lt3 hqb_ge3 hσb_eq hσ3_eq
  · rcases hdich with ⟨hp_phi3, _⟩ | ⟨hnp_phi3, _⟩
    · have hp_le : p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_phi3
      by_cases hA1 : (q_b * q₃) ^ 2 < q₀ ^ 9
      · have hbd := (sector2_e0_four_caseA_branchA1_n96_abc K hABC hq₀_p hqb_p hq₃_p
          hp_p.pos hg_pos hpg hp_le hg_supp hA1).2
        exact lt_of_lt_of_le (lt_of_lt_of_le hbd (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_right _ _)
      · by_cases hth : (q₀ * q_b) ^ 13 < q₃ ^ 12
        · have hq3 := sector2_e3_threshold_n96_abc K hABC hq₀_p hqb_p hq₃_p hσ3_eq hth
          have hnat : q₀ * q_b * q₃ < q₃ ^ 3 := by
            have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt3 hqb_lt3
            have h2 : q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_p.pos
            simpa only [pow_succ, pow_zero, one_mul] using h2
          have hrad66 : ((q₀ * q_b * q₃ : ℕ) : ℝ) < M₉₆ ^ 66 := by
            calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
              _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
              _ < (M₉₆ ^ 22) ^ 3 := pow_lt_pow_left₀ hq3 (by positivity) (by decide)
              _ = M₉₆ ^ 66 := by rw [← pow_mul]
          exact lt_of_lt_of_le (lt_of_lt_of_le hrad66 (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_right _ _)
        · have hbd := (sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc K hABC hq₀_p hqb_p hq₃_p
            hqb_ge3 heb2 hu_pos ha₀_pos (by omega) hua hσb_eq hσ3_eq (by omega) (by omega)).2.2
          exact lt_of_lt_of_le (lt_of_lt_of_le hbd (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_right _ _)
    · have hcop : Nat.Coprime p (q₀ ^ 2 + q₀ + 1) := hp_p.coprime_iff_not_dvd.mpr hnp_phi3
      have hphi3_dvd : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃ := by
        rw [← hg_eq]
        exact hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg_fac⟩
      by_cases hq3_dvd : q₃ ∣ q₀ ^ 2 + q₀ + 1
      · exfalso
        exact sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat hq₀_p hqb_p hq₃_p
          hq₀_ge3 hq₀_lt3 hqb_lt3 ha₀_pos hσ3_eq hphi3_dvd (by omega) hq3_dvd
      · have hcop3 : Nat.Coprime (q₀ ^ 2 + q₀ + 1) (q₃ ^ g₃) :=
          (hq₃_p.coprime_iff_not_dvd.mpr hq3_dvd).symm.pow_right g₃
        have hphi3_qb : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb :=
          hcop3.dvd_of_dvd_mul_right hphi3_dvd
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hqb_p).mp hphi3_qb
        have hk_pos : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          rw [this, pow_zero] at hk; nlinarith
        rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with hk1 | hk2 | hk3
        · rw [hk1, pow_one] at hk
          by_cases hth : (q₀ * q_b) ^ 13 < q₃ ^ 12
          · have hq3 := sector2_e3_threshold_n96_abc K hABC hq₀_p hqb_p hq₃_p hσ3_eq hth
            have hnat : q₀ * q_b * q₃ < q₃ ^ 3 := by
              have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt3 hqb_lt3
              have h2 : q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_p.pos
              simpa only [pow_succ, pow_zero, one_mul] using h2
            have hrad66 : ((q₀ * q_b * q₃ : ℕ) : ℝ) < M₉₆ ^ 66 := by
              calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
                _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
                _ < (M₉₆ ^ 22) ^ 3 := pow_lt_pow_left₀ hq3 (by positivity) (by decide)
                _ = M₉₆ ^ 66 := by rw [← pow_mul]
            exact lt_of_lt_of_le (lt_of_lt_of_le hrad66 (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_right _ _)
          · have hbd := (sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc K hABC hq₀_p hqb_p hq₃_p
              hq₀_ge3 heb2 hk.symm hσb_eq (by omega)).2
            exact lt_of_lt_of_le (lt_of_lt_of_le hbd (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_right _ _)
        · exfalso
          rw [hk2] at hk
          have hlt1 : q₀ < q_b := by nlinarith
          have hlt2 : q_b < q₀ + 1 := by nlinarith
          omega
        · have hqb_lt_q0 : q_b < q₀ := by
            have h1 : q_b ^ 3 ≤ q_b ^ k := Nat.pow_le_pow_right hqb_p.one_le hk3
            have h2 : q₀ ^ 2 + q₀ + 1 < q₀ ^ 3 := by nlinarith
            exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
          have hq0_lt5 := sector2_phi3_prime_pow_n24_abc K hABC hq₀_p hqb_p hqb_lt_q0 hk
          have hq0qb : ((q₀ * q_b : ℕ) : ℝ) < M₀ ^ 10 := by
            have hnat : q₀ * q_b < q₀ ^ 2 := by nlinarith
            calc ((q₀ * q_b : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
              _ = (q₀ : ℝ) ^ 2 := by push_cast; rfl
              _ < (M₀ ^ 5) ^ 2 := pow_lt_pow_left₀ hq0_lt5 (by positivity) (by decide)
              _ = M₀ ^ 10 := by rw [← pow_mul]
          have hbd := rad_bound_from_q0_qb_lt_t29a K hABC hq₀_p hqb_p hq₃_p hq₀_lt3 hqb_lt3 hσ3_eq hM0_1 hq0qb
          have hM21 : M₀ ^ 21 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := by
            calc M₀ ^ 21 ≤ M₀ ^ 33 := pow_le_pow_right₀ hM0_1 (by decide)
              _ ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := le_mul_of_one_le_left (by positivity) (by norm_num)
          exact lt_of_lt_of_le hbd (max_le_max hM21 le_rfl)

/-- **[T29a — Thm 9 : Clôture `100 %` de `e₀ = 4` sur TOUT `ω(P.index) = 3` (tous `q₀`, tous `g ≥ 1`)]** :
Sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`, coût NUL sur `hR_v10`), si `P.α = 1`,
`omega P.index = 3` et `P.m.factorization q₀ = 4`, alors
`(radical P.index : ℝ) < max (9 ^ 21 * max (K (1/24)) 1 ^ 33) (max (K (1/96)) 1 ^ 169)`. -/
theorem alpha_one_omega_three_e0_four_all_q0_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) :
    (radical P.index : ℝ) <
      max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hM0_1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hd_pos : 0 < P.index := index_pos_t29a P
  have hd_odd : Odd P.index := index_odd_t29a hodd P
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_t29a hodd hperf P hα1 hq₀ hp_dvd
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := odd_of_dvd_odd_t29a hd_odd (Nat.dvd_of_mem_primeFactors hq₀_d)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp ‹Odd q₀›; omega
  have hpf_ne : P.index.primeFactors.Nonempty := ⟨q₀, hq₀_d⟩
  set q₃ : ℕ := P.index.primeFactors.max' hpf_ne
  have hq₃_d : q₃ ∈ P.index.primeFactors := Finset.max'_mem _ hpf_ne
  have hq₃_max : ∀ q ∈ P.index.primeFactors, q ≤ q₃ := fun q hq ↦ Finset.le_max' _ q hq
  by_cases hq0_eq3 : q₀ = q₃
  · -- Branche 1 (`q₀ = q_max`) : `T28a` (`< 9 ^ 21 * M₀ ^ 29`)
    have hcard_er : (P.index.primeFactors.erase q₀).card = 2 := by
      rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
    obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hcard_er
    have hpf_ab : P.index.primeFactors = {a, b, q₀} := by
      rw [← Finset.insert_erase hq₀_d, hpair]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have ha_lt : a < q₀ := by
      have ha_er : a ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
      exact lt_of_le_of_ne (hq0_eq3 ▸ hq₃_max a (Finset.mem_erase.mp ha_er).2) (Finset.mem_erase.mp ha_er).1
    have hb_lt : b < q₀ := by
      have hb_er : b ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
      exact lt_of_le_of_ne (hq0_eq3 ▸ hq₃_max b (Finset.mem_erase.mp hb_er).2) (Finset.mem_erase.mp hb_er).1
    have hrad29 : (radical P.index : ℝ) < (9 ^ 21 : ℝ) * M₀ ^ 29 := by
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact alpha_one_omega_three_q0_max_e0_four_complete_abc K hABC hodd hperf P hα1
          hab hb_lt hpf_ab hq₀ hp_dvd he4
      · have hpf_ba : P.index.primeFactors = {b, a, q₀} := by
          rw [hpf_ab]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact alpha_one_omega_three_q0_max_e0_four_complete_abc K hABC hodd hperf P hα1
          hba ha_lt hpf_ba hq₀ hp_dvd he4
    have hle33 : (9 ^ 21 : ℝ) * M₀ ^ 29 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM0_1 (by decide)) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hrad29 hle33) (le_max_left _ _)
  · -- `q₀ < q₃`
    have hq₀_lt3 : q₀ < q₃ := lt_of_le_of_ne (hq₃_max q₀ hq₀_d) hq0_eq3
    obtain ⟨hq₃_m, he₃_pos⟩ := prime_dvd_m_of_dvd_index_t29a P hq₃_d
    by_cases he3_ge2 : 2 ≤ P.m.factorization q₃
    · -- Branche 2 (`q₀ < q_max ∧ 2 ≤ e_max`) : `T12.1` (`rad < M₀^4`)
      have h12 := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
        (by decide) hω3 q₀ hq₀ hp_dvd q₃ hq₃_d hq₃_max (Ne.symm hq0_eq3) (by omega)).2 rfl
      have hq3_lt : (q₃ : ℝ) < M₀ ^ 2 := by
        have hK_le : K (1 / 24) ≤ M₀ := le_max_left _ _
        have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
        have h5 : (q₃ : ℝ) ^ 5 < M₀ ^ 6 :=
          lt_of_lt_of_le h12.1 (pow_le_pow_left₀ hK_pos.le hK_le 6)
        exact lt_pow_of_pow_lt_pow_e1o3 hM0_1 (by decide) h5 (by decide)
      have hrad_lt_q3 : radical P.index < q₃ ^ 3 := by
        have hcard_er : (P.index.primeFactors.erase q₃).card = 2 := by
          rw [Finset.card_erase_of_mem hq₃_d]; unfold omega at hω3; omega
        obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard_er
        have hpf_xy : P.index.primeFactors = {x, y, q₃} := by
          rw [← Finset.insert_erase hq₃_d, hpair]
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hx_lt : x < q₃ := by
          have hx : x ∈ P.index.primeFactors.erase q₃ := by rw [hpair]; simp
          exact lt_of_le_of_ne (hq₃_max x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
        have hy_lt : y < q₃ := by
          have hy : y ∈ P.index.primeFactors.erase q₃ := by rw [hpair]; simp
          exact lt_of_le_of_ne (hq₃_max y (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1
        have hrad_eq : radical P.index = x * y * q₃ := by
          unfold radical
          rw [hpf_xy,
            Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
            Finset.prod_singleton, mul_assoc]
        rw [hrad_eq]
        have h1 : x * y < q₃ * q₃ := Nat.mul_lt_mul'' hx_lt hy_lt
        have h2 : x * y * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 (Nat.prime_of_mem_primeFactors hq₃_d).pos
        simpa only [pow_succ, pow_zero, one_mul] using h2
      have hrad6 : (radical P.index : ℝ) < M₀ ^ 6 := by
        calc (radical P.index : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hrad_lt_q3
          _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
          _ < (M₀ ^ 2) ^ 3 := pow_lt_pow_left₀ hq3_lt (by positivity) (by decide)
          _ = M₀ ^ 6 := by rw [← pow_mul]
      have hle33 : M₀ ^ 6 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := by
        calc M₀ ^ 6 ≤ M₀ ^ 33 := pow_le_pow_right₀ hM0_1 (by decide)
          _ ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := le_mul_of_one_le_left (by positivity) (by norm_num)
      exact lt_of_lt_of_le (lt_of_lt_of_le hrad6 hle33) (le_max_left _ _)
    · -- Branche 3 (Secteur 2 : `q₀ < q₃ ∧ e₃ = 1`)
      have he₃_eq1 : P.m.factorization q₃ = 1 := by omega
      have hcard_er : ((P.index.primeFactors.erase q₃).erase q₀).card = 1 := by
        have hq0_er : q₀ ∈ P.index.primeFactors.erase q₃ := Finset.mem_erase.mpr ⟨hq0_eq3, hq₀_d⟩
        rw [Finset.card_erase_of_mem hq0_er, Finset.card_erase_of_mem hq₃_d]
        unfold omega at hω3; omega
      obtain ⟨q_b, hqb_sing⟩ := Finset.card_eq_one.mp hcard_er
      have hqb_mem_er : q_b ∈ (P.index.primeFactors.erase q₃).erase q₀ := by rw [hqb_sing]; simp
      have hqb_ne0 : q_b ≠ q₀ := (Finset.mem_erase.mp hqb_mem_er).1
      have hqb_er3 : q_b ∈ P.index.primeFactors.erase q₃ := (Finset.mem_erase.mp hqb_mem_er).2
      have hqb_ne3 : q_b ≠ q₃ := (Finset.mem_erase.mp hqb_er3).1
      have hqb_d : q_b ∈ P.index.primeFactors := (Finset.mem_erase.mp hqb_er3).2
      have hqb_lt3 : q_b < q₃ := lt_of_le_of_ne (hq₃_max q_b hqb_d) hqb_ne3
      have hpf_d : P.index.primeFactors = {q₀, q_b, q₃} := by
        have hq0_er : q₀ ∈ P.index.primeFactors.erase q₃ := Finset.mem_erase.mpr ⟨hq0_eq3, hq₀_d⟩
        have h1 : P.index.primeFactors.erase q₃ = insert q₀ {q_b} := by
          rw [← hqb_sing, Finset.insert_erase hq0_er]
        rw [← Finset.insert_erase hq₃_d, h1]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hrad_eq : radical P.index = q₀ * q_b * q₃ := by
        unfold radical
        rw [hpf_d,
          Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
          Finset.prod_singleton, mul_assoc]
      have hqb_p : q_b.Prime := Nat.prime_of_mem_primeFactors hqb_d
      have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
      have hqb_odd : Odd q_b := odd_of_dvd_odd_t29a hd_odd (Nat.dvd_of_mem_primeFactors hqb_d)
      have hq₃_odd : Odd q₃ := odd_of_dvd_odd_t29a hd_odd (Nat.dvd_of_mem_primeFactors hq₃_d)
      have hq₀_odd : Odd q₀ := odd_of_dvd_odd_t29a hd_odd (Nat.dvd_of_mem_primeFactors hq₀_d)
      have hqb_ge3 : 3 ≤ q_b := by have := hqb_p.two_le; have := Nat.odd_iff.mp hqb_odd; omega
      obtain ⟨hqb_m, heb_pos⟩ := prime_dvd_m_of_dvd_index_t29a P hqb_d
      set eb : ℕ := P.m.factorization q_b
      set g : ℕ := eulerGeneratorCofactor P q₀
      have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
      have hg_pos : 0 < g := hstruct.1
      have hpg : P.p * g = σ 1 (q₀ ^ 8) := by
        have h := hstruct.2.1; rw [he4] at h; exact h
      have hjoint_dvd : g * σ 1 (q_b ^ (2 * eb)) * σ 1 (q₃ ^ 2) ∣ P.index := by
        set m₀ := nonGeneratorPart P q₀
        have hd_eq : P.index = g * σ 1 (m₀ ^ 2) := hstruct.2.2.2.2.1
        obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _, _, _, _⟩ :=
          alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
        have hqb_m₀ : q_b ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨hqb_ne0, hqb_m⟩
        have hq₃_m₀ : q₃ ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨Ne.symm hq0_eq3, hq₃_m⟩
        have hm₀_fb : m₀.factorization q_b = eb := hm₀_fact q_b hqb_m₀
        have hm₀_f3 : m₀.factorization q₃ = 1 := by
          rw [hm₀_fact q₃ hq₃_m₀]; exact he₃_eq1
        set A₁ : ℕ := q_b ^ (2 * eb)
        set A₂ : ℕ := q₃ ^ 2
        have hA₁_dvd : A₁ ∣ m₀ ^ 2 := by
          dsimp only [A₁]
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd (hm₀_fb ▸ Nat.ordProj_dvd m₀ q_b) 2
        have hA₂_dvd : A₂ ∣ m₀ ^ 2 := by
          dsimp only [A₂]
          have h1 : q₃ ^ 1 ∣ m₀ := hm₀_f3 ▸ Nat.ordProj_dvd m₀ q₃
          rw [pow_one] at h1
          exact pow_dvd_pow_of_dvd h1 2
        have hcop12 : Nat.Coprime A₁ A₂ :=
          ((Nat.coprime_primes hqb_p hq₃_p).mpr hqb_ne3).pow _ _
        have hA12_dvd : A₁ * A₂ ∣ m₀ ^ 2 := hcop12.mul_dvd_of_dvd_of_dvd hA₁_dvd hA₂_dvd
        set B : ℕ := m₀ ^ 2 / (A₁ * A₂)
        have hm₀2 : m₀ ^ 2 = A₁ * A₂ * B := (Nat.mul_div_cancel' hA12_dvd).symm
        have hcop_AB : Nat.Coprime (A₁ * A₂) B := by
          refine Nat.Coprime.mul_left ?_ ?_
          · refine Nat.Coprime.pow_left _ (hqb_p.coprime_iff_not_dvd.mpr fun hqB ↦ ?_)
            have h1 : A₁ * q_b ∣ m₀ ^ 2 := by
              rw [hm₀2]; exact ⟨A₂ * (B / q_b), by
                have := Nat.mul_div_cancel' hqB
                calc A₁ * A₂ * B = A₁ * A₂ * (q_b * (B / q_b)) := by rw [this]
                  _ = A₁ * q_b * (A₂ * (B / q_b)) := by ring⟩
            have hv := (hqb_p.pow_dvd_iff_le_factorization (pow_pos hm₀_pos 2).ne').mp
              (by rwa [← pow_succ] at h1)
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm₀_fb] at hv; omega
          · refine Nat.Coprime.pow_left _ (hq₃_p.coprime_iff_not_dvd.mpr fun hqB ↦ ?_)
            have h1 : A₂ * q₃ ∣ m₀ ^ 2 := by
              rw [hm₀2]; exact ⟨A₁ * (B / q₃), by
                have := Nat.mul_div_cancel' hqB
                calc A₁ * A₂ * B = A₁ * A₂ * (q₃ * (B / q₃)) := by rw [this]
                  _ = A₂ * q₃ * (A₁ * (B / q₃)) := by ring⟩
            have hv := (hq₃_p.pow_dvd_iff_le_factorization (pow_pos hm₀_pos 2).ne').mp
              (by rwa [← pow_succ] at h1)
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm₀_f3] at hv; omega
        have hσ_eq : σ 1 (m₀ ^ 2) = σ 1 A₁ * σ 1 A₂ * σ 1 B := by
          rw [hm₀2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_AB,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop12]
        rw [hd_eq, hσ_eq]
        exact ⟨σ 1 B, by ring⟩
      have hσb_pos : 0 < σ 1 (q_b ^ (2 * eb)) := sigma_prime_pow_pos_t29a hqb_p _
      have hσ3_pos : 0 < σ 1 (q₃ ^ 2) := sigma_prime_pow_pos_t29a hq₃_p _
      set gb : ℕ := g.factorization q_b
      set g₃ : ℕ := g.factorization q₃
      set u : ℕ := (σ 1 (q_b ^ (2 * eb))).factorization q₀
      set v : ℕ := (σ 1 (q_b ^ (2 * eb))).factorization q₃
      set a₀ : ℕ := (σ 1 (q₃ ^ 2)).factorization q₀
      set ab : ℕ := (σ 1 (q₃ ^ 2)).factorization q_b
      have hd_le_2m : ∀ q : ℕ, P.index.factorization q ≤ 2 * P.m.factorization q := by
        intro q
        have hd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
        have hle := (Nat.factorization_le_iff_dvd hd_pos.ne' (pow_pos (m_pos_t29a P) 2).ne').mpr hd_m2 q
        rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
      have hprod_le : ∀ q : ℕ,
          g.factorization q + (σ 1 (q_b ^ (2 * eb))).factorization q + (σ 1 (q₃ ^ 2)).factorization q ≤
          P.index.factorization q := by
        intro q
        have hle := (Nat.factorization_le_iff_dvd
          (Nat.mul_pos (Nat.mul_pos hg_pos hσb_pos) hσ3_pos).ne' hd_pos.ne').mpr hjoint_dvd q
        rwa [Nat.factorization_mul (Nat.mul_pos hg_pos hσb_pos).ne' hσ3_pos.ne',
          Nat.factorization_mul hg_pos.ne' hσb_pos.ne', add_apply, add_apply] at hle
      have hg3v : g₃ + v ≤ 2 := by
        have h1 := hprod_le q₃; have h2 := hd_le_2m q₃; dsimp only [g₃, v] at *; omega
      have hgbab : gb + ab ≤ 2 * eb := by
        have h1 := hprod_le q_b; have h2 := hd_le_2m q_b; dsimp only [gb, ab, eb] at *; omega
      have hua : u + a₀ ≤ 8 := by
        have h1 := hprod_le q₀; have h2 := hd_le_2m q₀; dsimp only [u, a₀] at *; omega
      have hg_supp : ∀ r ∈ g.primeFactors, r ∣ q_b * q₃ := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_g := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hstruct.2.2.2.2.2.1, hd_pos.ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exfalso
          have hr_σ : r ∣ σ 1 (r ^ 8) := hpg ▸ dvd_mul_of_dvd_right hr_g P.p
          exact hq₀_p.not_dvd_one (by
            rw [← (coprime_prime_sigma_one_prime_pow hq₀_p 8).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
      have hg_eq : g = q_b ^ gb * q₃ ^ g₃ :=
        prime_pow_factorization_eq_t29a hg_pos hqb_p hq₃_p hqb_ne3 hg_supp
      have hσb_eq : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃ ^ v := by
        refine prime_pow_factorization_eq_t29a hσb_pos hq₀_p hq₃_p hq0_eq3 fun r hr ↦ ?_
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_σ := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hr_p, dvd_trans hr_σ (dvd_trans ⟨g * σ 1 (q₃ ^ 2), by ring⟩ hjoint_dvd), hd_pos.ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exact dvd_mul_right _ _
        · exfalso
          exact hqb_p.not_dvd_one (by
            rw [← (coprime_prime_sigma_one_prime_pow hqb_p (2 * eb)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
        · exact dvd_mul_left _ _
      have hσ3_eq : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab := by
        rw [← sigma_two_eq_t29a hq₃_p]
        refine prime_pow_factorization_eq_t29a hσ3_pos hq₀_p hqb_p hqb_ne0.symm fun r hr ↦ ?_
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_σ := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hr_p, dvd_trans hr_σ (dvd_trans ⟨g * σ 1 (q_b ^ (2 * eb)), by ring⟩ hjoint_dvd), hd_pos.ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
        · exfalso
          exact hq₃_p.not_dvd_one (by
            rw [← (coprime_prime_sigma_one_prime_pow hq₃_p 2).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
      rw [hrad_eq]
      -- Sous-cas 3.0 : `a₀ = 0 ∨ ab = 0`
      by_cases ha0_zero : a₀ = 0 ∨ ab = 0
      · have hq3_lt5 : (q₃ : ℝ) < M₀ ^ 5 := by
          rcases ha0_zero with ha0z | habz
          · rw [ha0z, pow_zero, one_mul] at hσ3_eq
            exact sector2_phi3_prime_pow_n24_abc K hABC hq₃_p hqb_p hqb_lt3 hσ3_eq
          · rw [habz, pow_zero, mul_one] at hσ3_eq
            exact sector2_phi3_prime_pow_n24_abc K hABC hq₃_p hq₀_p hq₀_lt3 hσ3_eq
        have hnat : q₀ * q_b * q₃ < q₃ ^ 3 := by
          have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt3 hqb_lt3
          have h2 : q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_p.pos
          simpa only [pow_succ, pow_zero, one_mul] using h2
        have hrad15 : ((q₀ * q_b * q₃ : ℕ) : ℝ) < M₀ ^ 15 := by
          calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = (q₃ : ℝ) ^ 3 := by push_cast; rfl
            _ < (M₀ ^ 5) ^ 3 := pow_lt_pow_left₀ hq3_lt5 (by positivity) (by decide)
            _ = M₀ ^ 15 := by rw [← pow_mul]
        have hle33 : M₀ ^ 15 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := by
          calc M₀ ^ 15 ≤ M₀ ^ 33 := pow_le_pow_right₀ hM0_1 (by decide)
            _ ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 := le_mul_of_one_le_left (by positivity) (by norm_num)
        exact lt_of_lt_of_le (lt_of_lt_of_le hrad15 hle33) (le_max_left _ _)
      have ha₀_pos : 1 ≤ a₀ := by omega
      have hab_pos : 1 ≤ ab := by omega
      -- Sous-cas 3.1 : `2 ≤ v` (`T28a` Master)
      by_cases hv2 : 2 ≤ v
      · have hm := master_sigma_max_val_ge_two_abc K hABC hqb_p hq₀_p hq₃_p hqb_ge3 hqb_lt3 hq₀_lt3
          heb_pos hv2 hσb_eq
        have hcomm : ((q₀ * q_b * q₃ : ℕ) : ℝ) = ((q_b * q₀ * q₃ : ℕ) : ℝ) := by push_cast; ring
        rw [hcomm]
        have hle33 : (9 ^ 21 : ℝ) * M₀ ^ 29 ≤ (9 ^ 21 : ℝ) * M₀ ^ 33 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM0_1 (by decide)) (by positivity)
        exact lt_of_lt_of_le (lt_of_lt_of_le hm.1 hle33) (le_max_left _ _)
      have hdich := alpha_one_e0_four_cyclotomic_dichotomy n hodd hperf P hα1 q₀ hq₀ hp_dvd he4
      have hdich_pair :
          (P.p ∣ q₀ ^ 2 + q₀ + 1 ∧ ¬ P.p ∣ q₀ ^ 6 + q₀ ^ 3 + 1) ∨
          (¬ P.p ∣ q₀ ^ 2 + q₀ + 1 ∧ P.p ∣ q₀ ^ 6 + q₀ ^ 3 + 1) := by
        rcases hdich.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      -- `v = 0 ∨ v = 1`
      rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv1
      · -- Sous-cas 3.3 : `v = 0` (`σ(q_b^(2eb)) = q₀^u`)
        rw [hv0, pow_zero, mul_one] at hσb_eq
        have hu_pos : 1 ≤ u := by
          by_contra hu0
          have hu_z : u = 0 := by omega
          rw [hu_z, pow_zero] at hσb_eq
          have := pow_lt_sigma_t29a hqb_p (by omega : 1 ≤ 2 * eb)
          have := Nat.one_le_pow (2 * eb) q_b hqb_p.one_le
          omega
        rcases (by omega : u = 1 ∨ 2 ≤ u) with hu1 | hu2
        · -- `v = 0 ∧ u = 1` (`σ(q_b^(2eb)) = q₀`)
          rw [hu1, pow_one] at hσb_eq
          exact lt_of_lt_of_le
            (sector2_e0_four_v0_u1_t29a K hABC hq₀_p hqb_p hq₃_p P.hp_prime
              hq₀_ge3 hq₀_lt3 hqb_lt3 heb_pos ha₀_pos hab_pos hg_pos (by omega) (by omega)
              hσb_eq hσ3_eq hpg hdich.1 hg_supp hg_eq)
            (le_max_right _ _)
        · -- `v = 0 ∧ 2 ≤ u`
          exact sector2_v0_u_ge_two_t29a K hABC hq₀_p hqb_p hq₃_p hq₀_ge3 hqb_ge3 hq₀_lt3 hqb_lt3
            heb_pos hu2 hσb_eq hσ3_eq
      · -- Sous-cas 3.2 / 3.4 / 3.5 : `v = 1` (`σ(q_b^(2eb)) = q₀^u * q₃`)
        rw [hv1, pow_one] at hσb_eq
        rcases (by omega : u = 0 ∨ 1 ≤ u) with hu0 | hu_pos
        · -- `v = 1 ∧ u = 0` (`σ(q_b^(2eb)) = q₃`)
          rw [hu0, pow_zero, one_mul] at hσb_eq
          exact lt_of_lt_of_le
            (sector2_v1_u0_t29a K hABC hq₀_p hqb_p hq₃_p hq₀_ge3 hq₀_lt3 hqb_lt3
              heb_pos ha₀_pos hab_pos hσb_eq hσ3_eq)
            (le_max_right _ _)
        · -- `v = 1 ∧ 1 ≤ u`
          exact sector2_e0_four_v1_u_ge1_t29a K hABC hq₀_p hqb_p hq₃_p P.hp_prime
            hq₀_odd hqb_odd hq₃_odd hq₀_ge3 hqb_ge3 hq₀_lt3 hqb_lt3
            heb_pos hu_pos ha₀_pos hab_pos hg_pos (by omega) hgbab hua
            hσb_eq hσ3_eq hpg hdich.1 hdich_pair hg_supp hg_eq

/-! ### Tranche 4 — Pont ZERO-coût `AssemblyStatusV10`, Finitude 4-variantes & Anti-*spoof* -/

/-- **[T29a — Thm 10 : Pont ZERO-coût `AssemblyStatusV10` (`e₀ ≠ 4` sur TOUT `ω(d) = 3`)]** :
Sur `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10`, dès que
`max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169) ≤ R` (déjà garanti par `hR_v10`),
`omega P.index = 3 → P.m.factorization q₀ ≠ 4` (**sans** l'hypothèse `q₀ = q_max` !). -/
theorem assembly_v10_e0_four_all_q0_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (R K_d M M₀ M₉₆ : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hR : max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169) ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ ≠ 4) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ ≠ 4) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hM0_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK_pos hM₀)
  have hM0_r1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM0_ge1
  have hM0_max : max (K (1 / 24)) 1 ≤ (M₀ : ℝ) := max_le hM₀.le hM0_r1
  have hbd_le_R : max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) ≤ (R : ℝ) := by
    refine max_le ?_ ?_
    · calc (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33
          ≤ (9 ^ 21 : ℝ) * (M₀ : ℝ) ^ 33 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM0_max 33) (by positivity)
        _ = ((9 ^ 21 * M₀ ^ 33 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; norm_num
        _ ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hR
    · calc (max (K (1 / 96)) 1) ^ 169
          ≤ (M₉₆ : ℝ) ^ 169 := pow_le_pow_left₀ (by positivity) hM₉₆ 169
        _ = ((M₉₆ ^ 169 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hR
  have hcore : P.α = 1 → R < radical P.index → omega P.index = 3 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ ≠ 4 := fun hα1 hRlt hω3 hq₀ hp_dvd he4 ↦ by
    have hrad := alpha_one_omega_three_e0_four_all_q0_complete_abc
      K hABC hodd hperf P hα1 hω3 hq₀ hp_dvd he4
    have hRlt_r : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
    linarith
  exact ⟨fun hG1 hω3 ↦
    let hv5 := hG1.1.1.1.1.1
    hcore hv5.1 hv5.2.2.1 hω3 hv5.2.2.2.2.2.2.2.2.1 hv5.2.2.2.2.2.2.2.2.2.1,
    fun hGt1 hω3 ↦
    let hv5 := hGt1.1.1.1.1.1
    hcore hv5.1 hv5.2.2.1 hω3 hv5.2.2.2.2.2.2.2.2.1 hv5.2.2.2.2.2.2.2.2.2.1⟩

private theorem exists_effective_abc_of_abc_t29a (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem bound_n_of_rad_bound_t29a
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

/-- **[T29a — Thm 11 : Finitude 4-variantes *abc* (`e₀ = 4` sur TOUT `ω(d) = 3`, tous `q₀`, tous `g ≥ 1`)]** :
Sous chacune des 4 variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`, `0 Poly = 0`),
l'ensemble des nombres parfaits impairs vérifiant `P.α = 1`, `omega P.index = 3` et
`P.m.factorization q₀ = 4` est fini (et explicitement borné). -/
theorem alpha_one_omega_three_e0_four_all_q0_finite_of_abc :
    let S_e04 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 4}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_e04, ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
        (∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 4) →
        (radical P.index : ℝ) <
          max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169)) ∧
      (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) ∧
    (ABCConjectureStmt → S_e04.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) := by
  intro S_e04
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt
      (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169))
    obtain ⟨B, hB⟩ := bound_n_of_rad_bound_t29a K hABC R
    have hlt : ∀ n ∈ S_e04, n < B := by
      rintro n ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀, hp_dvd, he4⟩
      have hrad := alpha_one_omega_three_e0_four_all_q0_complete_abc
        K hABC hodd hperf P hα1 hω3 hq₀ hp_dvd he4
      have hrad_le : radical P.index ≤ R := Nat.le_of_lt (by exact_mod_cast (lt_trans hrad hR))
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P hα1 hω3 ⟨q₀, hq₀, hp_dvd, he4⟩ ↦
      alpha_one_omega_three_e0_four_all_q0_complete_abc
        K hABC hn.1 hn.2.1 P hα1 hω3 hq₀ hp_dvd he4,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_t29a hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

/-- **[T29a — Thm 12 : Filtre anti-*spoof* & témoins `T29a` (`100 % ℕ`)]** :
Certifie `descartesSpoof`, les témoins `Φ₃(13) = 3 * 61` (`97 ∣ Φ₃(61)`), `Φ₃(3) = 13`
(`61 ∣ Φ₃(13)`), et la factorisation exacte `σ(q₀⁸) = Φ₃(q₀) * Φ₉(q₀)` en `q₀ = 3, 5`. -/
theorem descartesSpoof_and_t29a_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (13 ^ 2 + 13 + 1 = 3 * 61 ∧ 97 ∣ 61 ^ 2 + 61 + 1 ∧ Nat.Prime 97) ∧
    (3 ^ 2 + 3 + 1 = 13 ∧ 61 ∣ 13 ^ 2 + 13 + 1 ∧ Nat.Prime 61) ∧
    (σ 1 (3 ^ 8) = (3 ^ 2 + 3 + 1) * (3 ^ 6 + 3 ^ 3 + 1) ∧
      σ 1 (5 ^ 8) = (5 ^ 2 + 5 + 1) * (5 ^ 6 + 5 ^ 3 + 1)) := by
  refine ⟨descartesSpoof_t26_v10_filter.1,
    ⟨by decide, by decide, by norm_num⟩,
    ⟨by decide, by decide, by norm_num⟩,
    ⟨by rw [sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide,
     by rw [sigma_one_prime_pow (by decide : Nat.Prime 5)]; decide⟩⟩

end Strategy.Proofs

end
