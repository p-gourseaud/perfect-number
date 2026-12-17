module

public import Assumptions.DensityAndMersenne
import all Assumptions.DensityAndMersenne
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preuve du théorème de Silverman (1988) : *abc* → infinité de premiers non-Wieferich

Démontre `Assumptions.SilvermanNonWieferichOfABCStmt` sans `sorry` ni `axiom` custom, et décharge
automatiquement la typeclass `Assumptions.AssumeSilvermanNonWieferichOfABC`.

Pour toute base `a ≥ 2`, sous la conjecture *abc* :
1. Tout facteur premier `p` d'exposant `1` dans `a ^ n - 1` est non-Wieferich en base `a`
   (`nonWieferich_of_factorization_eq_one`) ;
2. Par *abc* appliqué au triplet `(1, a ^ n - 1, a ^ n)` avec `ε = 1 / 3`, la partie sans facteur
   carré stricte `sqfreePart (a ^ n - 1)` satisfait `a ^ n ≤ a ^ C₀ * sqfreePart (a ^ n - 1) ^ 2`
   (`abc_sqfreePart_lower`) ;
3. En multipliant sur `n = 1, ..., N` et en intervertissant le produit selon l'ordre multiplicatif
   `ordMod a p` (coupé en un seuil `D = N / 8`), on obtient `N ≤ 240 * (goodPrimes a N).card`
   pour tout `N` assez grand (`goodPrimes_card_linear_lower`) ;
4. En posant `N = Nat.log a x`, on en déduit `(1 / (480 * log a)) * log x ≤ nonWieferichCount a x`
   pour tout `x ≥ a ^ N₀` (`silverman_nonWieferich_of_abc`).

Cf. `litterature/1988_Silverman_Wieferich-et-conjecture-abc.md`.
-/

public section

namespace Assumptions.Proofs

open Finset

/-! ### Étape 1 : Développement binomial modulo `p ^ 2` -/

private lemma pow_one_add_mul_modEq (k p m : ℕ) :
    (1 + k * p) ^ m ≡ 1 + m * k * p [MOD p ^ 2] := by
  induction m with
  | zero =>
    simp only [pow_zero, zero_mul, add_zero, Nat.ModEq.refl]
  | succ m ih =>
    rw [pow_succ]
    refine (ih.mul_right (1 + k * p)).trans ?_
    have hEq : (1 + m * k * p) * (1 + k * p) =
        (1 + (m + 1) * k * p) + m * k ^ 2 * p ^ 2 := by
      ring
    rw [hEq, Nat.ModEq, Nat.add_mul_mod_self_right]

/-! ### Étape 2 : Ordre multiplicatif de `a` modulo `p` -/

private noncomputable def ordMod (a p : ℕ) : ℕ :=
  orderOf (a : ZMod p)

private lemma zmod_eq_one_iff_dvd_sub_one {p m : ℕ} (hm : 1 ≤ m) :
    (m : ZMod p) = 1 ↔ p ∣ m - 1 := by
  rw [← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_sub hm, ZMod.natCast_eq_zero_iff]

private lemma ordMod_dvd_sub_one {a p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    ordMod a p ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.orderOf_dvd_card_sub_one (mt (ZMod.natCast_eq_zero_iff a p).mp hpa)

private lemma ordMod_pos {a p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    0 < ordMod a p :=
  Nat.pos_of_dvd_of_pos (ordMod_dvd_sub_one hp hpa) (Nat.sub_pos_of_lt hp.one_lt)

private lemma ordMod_dvd_of_dvd_pow_sub_one {a n p : ℕ} (ha : 1 ≤ a) (hdvd : p ∣ a ^ n - 1) :
    ordMod a p ∣ n := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_pow]
  exact (zmod_eq_one_iff_dvd_sub_one (Nat.one_le_pow n a (by omega))).mpr hdvd

private lemma dvd_pow_ordMod_sub_one {a p : ℕ} (ha : 1 ≤ a) :
    p ∣ a ^ ordMod a p - 1 := by
  rw [← zmod_eq_one_iff_dvd_sub_one (Nat.one_le_pow (ordMod a p) a (by omega)), Nat.cast_pow]
  exact pow_orderOf_eq_one (a : ZMod p)

/-! ### Étape 3 : Critère non-Wieferich pour les facteurs premiers simples de `a ^ n - 1` -/

private lemma nonWieferich_of_factorization_eq_one {a n p : ℕ}
    (ha : 2 ≤ a) (hn : 1 ≤ n) (hp : p.Prime)
    (hdvd : p ∣ a ^ n - 1) (hfact : (a ^ n - 1).factorization p = 1) :
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1 := by
  have ha1 : 1 ≤ a := by omega
  have han1 : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have hpa : ¬ p ∣ a := by
    intro hdvd_a
    have hpow : p ∣ a ^ n := dvd_pow hdvd_a (by omega)
    have hsum : (a ^ n - 1) + 1 = a ^ n := Nat.sub_add_cancel han1
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp (hsum.symm ▸ hpow)
    exact hp.not_dvd_one hp1
  refine ⟨hpa, ?_⟩
  intro hmod
  have hp2_gt : 1 < p ^ 2 := by
    have hp2 := hp.two_le
    calc 1 < 2 := by omega
      _ ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
  have hmodEq : a ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hp2_gt]
  set d := ordMod a p with hd_def
  have hd_pos : 0 < d := ordMod_pos hp hpa
  have hd_dvd_p : d ∣ p - 1 := ordMod_dvd_sub_one hp hpa
  have hd_dvd_n : d ∣ n := ordMod_dvd_of_dvd_pow_sub_one ha1 hdvd
  have hd_pow : p ∣ a ^ d - 1 := dvd_pow_ordMod_sub_one ha1
  obtain ⟨m, hm_eq⟩ := hd_dvd_p
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, mul_zero] at hm_eq
    have := hp.two_le
    omega
  have hm_lt : m < p := by
    have h1 : m ≤ d * m := Nat.le_mul_of_pos_left m hd_pos
    rw [← hm_eq] at h1
    have := hp.two_le
    omega
  have hpm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm_pos hm_lt
  obtain ⟨k, hk_eq⟩ := hd_pow
  have had_eq : a ^ d = 1 + k * p := by
    have had1 : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
    rw [Nat.sub_eq_iff_eq_add had1] at hk_eq
    rw [hk_eq]
    ring
  have hpow_mod : 1 + m * k * p ≡ 1 [MOD p ^ 2] := by
    have h1 : (1 + k * p) ^ m ≡ 1 [MOD p ^ 2] := by
      rw [← had_eq, ← pow_mul, ← hm_eq]
      exact hmodEq
    exact (pow_one_add_mul_modEq k p m).symm.trans h1
  have hp2_dvd : p ^ 2 ∣ m * k * p := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact Nat.ModEq.add_left_cancel' 1 (by simpa only [add_zero] using hpow_mod)
  have hp_dvd_mk : p ∣ m * k := by
    have hsq : p * p ∣ (m * k) * p := by simpa only [sq] using hp2_dvd
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos hsq
  have hp_dvd_k : p ∣ k := (hp.dvd_mul.mp hp_dvd_mk).resolve_left hpm
  obtain ⟨t, rfl⟩ := hp_dvd_k
  have had_mod : a ^ d ≡ 1 [MOD p ^ 2] := by
    have hEq : a ^ d = 1 + t * p ^ 2 := by
      rw [had_eq]
      ring
    rw [hEq, Nat.ModEq, Nat.add_mul_mod_self_right]
  obtain ⟨q, hq_eq⟩ := hd_dvd_n
  have han_mod : a ^ n ≡ 1 [MOD p ^ 2] := by
    rw [hq_eq, pow_mul]
    simpa only [one_pow] using had_mod.pow q
  have hp2_dvd_an : p ^ 2 ∣ a ^ n - 1 := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine Nat.ModEq.add_right_cancel' 1 ?_
    rw [Nat.sub_add_cancel han1, zero_add]
    exact han_mod
  have han_sub_ne : a ^ n - 1 ≠ 0 := by
    have h2 : 2 ≤ a ^ n :=
      calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have h2_le : 2 ≤ (a ^ n - 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization han_sub_ne).mp hp2_dvd_an
  omega

/-! ### Étape 4 : Partie sans facteur carré stricte et bornes sur le radical -/

private def sqfreePart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1), p

private lemma radical_dvd (m : ℕ) : radical m ∣ m :=
  Nat.prod_primeFactors_dvd m

private lemma radical_le {m : ℕ} (hm : 0 < m) : radical m ≤ m :=
  Nat.le_of_dvd hm (radical_dvd m)

private lemma radical_mul_le {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    radical (m * k) ≤ radical m * radical k := by
  unfold radical
  rw [Nat.primeFactors_mul hm hk]
  have hprod := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := k.primeFactors) (f := id)
  have hinter_pos : 0 < ∏ p ∈ m.primeFactors ∩ k.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc ∏ p ∈ m.primeFactors ∪ k.primeFactors, p
      ≤ (∏ p ∈ m.primeFactors ∪ k.primeFactors, p) *
          ∏ p ∈ m.primeFactors ∩ k.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ m.primeFactors, p) * ∏ p ∈ k.primeFactors, p := hprod

private lemma radical_pow {a n : ℕ} (hn : n ≠ 0) :
    radical (a ^ n) = radical a := by
  unfold radical
  rw [Nat.primeFactors_pow a hn]

private lemma radical_sq_le_sqfreePart_mul {m : ℕ} (hm : m ≠ 0) :
    radical m ^ 2 ≤ sqfreePart m * m := by
  set S₁ := m.primeFactors.filter (fun p ↦ m.factorization p = 1)
  set S₂ := m.primeFactors.filter (fun p ↦ ¬ m.factorization p = 1)
  have hrad : radical m = sqfreePart m * ∏ p ∈ S₂, p := by
    unfold radical sqfreePart
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p ↦ m.factorization p = 1) (fun p ↦ p)).symm
  have hm_eq : m = (∏ p ∈ S₁, p ^ m.factorization p) * ∏ p ∈ S₂, p ^ m.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p ↦ m.factorization p = 1) (fun p ↦ p ^ m.factorization p)).symm
  have hS₁ : ∏ p ∈ S₁, p ^ m.factorization p = sqfreePart m := by
    unfold sqfreePart
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h1 : m.factorization p = 1 := (Finset.mem_filter.mp hp).2
    rw [h1, pow_one]
  have hS₂ : (∏ p ∈ S₂, p) ^ 2 ≤ ∏ p ∈ S₂, p ^ m.factorization p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_ne1 : m.factorization p ≠ 1 := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_pos : 0 < m.factorization p :=
      hp_prime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp_mem)
    exact Nat.pow_le_pow_right hp_prime.pos (by omega)
  calc radical m ^ 2
      = (sqfreePart m * ∏ p ∈ S₂, p) ^ 2 := by rw [hrad]
    _ = sqfreePart m * (sqfreePart m * (∏ p ∈ S₂, p) ^ 2) := by ring
    _ ≤ sqfreePart m * ((∏ p ∈ S₁, p ^ m.factorization p) * ∏ p ∈ S₂, p ^ m.factorization p) := by
        rw [hS₁]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS₂)
    _ = sqfreePart m * m := by rw [← hm_eq]

private lemma radical_abc_sq_le {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    radical (1 * (a ^ n - 1) * a ^ n) ^ 2 ≤ a ^ 2 * sqfreePart (a ^ n - 1) * a ^ n := by
  have han2 : 2 ≤ a ^ n :=
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
  have hsub_ne : a ^ n - 1 ≠ 0 := by omega
  have hpow_ne : a ^ n ≠ 0 := by omega
  have hrad1 : radical (1 * (a ^ n - 1) * a ^ n) ≤ radical (a ^ n - 1) * a := by
    rw [one_mul]
    calc radical ((a ^ n - 1) * a ^ n)
        ≤ radical (a ^ n - 1) * radical (a ^ n) := radical_mul_le hsub_ne hpow_ne
      _ = radical (a ^ n - 1) * radical a := by rw [radical_pow (by omega)]
      _ ≤ radical (a ^ n - 1) * a := Nat.mul_le_mul_left _ (radical_le (by omega))
  have hrad2 : radical (a ^ n - 1) ^ 2 ≤ sqfreePart (a ^ n - 1) * a ^ n :=
    (radical_sq_le_sqfreePart_mul hsub_ne).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  calc radical (1 * (a ^ n - 1) * a ^ n) ^ 2
      ≤ (radical (a ^ n - 1) * a) ^ 2 := Nat.pow_le_pow_left hrad1 2
    _ = a ^ 2 * radical (a ^ n - 1) ^ 2 := by ring
    _ ≤ a ^ 2 * (sqfreePart (a ^ n - 1) * a ^ n) := Nat.mul_le_mul_left _ hrad2
    _ = a ^ 2 * sqfreePart (a ^ n - 1) * a ^ n := by ring

/-! ### Étape 5 : Minoration de `sqfreePart (a ^ n - 1)` par la conjecture *abc* -/

private lemma abc_sqfreePart_lower (habc : ABCConjectureStmt) {a : ℕ} (ha : 2 ≤ a) :
    ∃ C₀ : ℕ, ∀ n : ℕ, 1 ≤ n →
      (a : ℝ) ^ n ≤ (a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2 := by
  obtain ⟨K, hK_pos, hK⟩ := habc (1 / 3) (by norm_num)
  obtain ⟨C₀, hC₀_ge⟩ := exists_nat_ge (K ^ 3 * (a : ℝ) ^ 4)
  have hC₀_pow : K ^ 3 * (a : ℝ) ^ 4 ≤ (a : ℝ) ^ C₀ := by
    have hnat : C₀ ≤ a ^ C₀ :=
      le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left ha C₀)
    have hreal : (C₀ : ℝ) ≤ (a : ℝ) ^ C₀ := by exact_mod_cast hnat
    exact hC₀_ge.trans hreal
  refine ⟨C₀, fun n hn ↦ ?_⟩
  have han2 : 2 ≤ a ^ n :=
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
  have habc_n := hK 1 (a ^ n - 1) (a ^ n) (by omega) (by omega) (by omega) (Nat.coprime_one_left _)
  set R : ℝ := (radical (1 * (a ^ n - 1) * a ^ n) : ℝ)
  have hR_nonneg : 0 ≤ R := Nat.cast_nonneg _
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have habc_le : (a : ℝ) ^ n ≤ K * R ^ (4 / 3 : ℝ) := by
    have hcast : ((a ^ n : ℕ) : ℝ) = (a : ℝ) ^ n := Nat.cast_pow a n
    have hexp : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [hcast, hexp] at habc_n
    exact habc_n.le
  have hcube : ((a : ℝ) ^ n) ^ 3 ≤ K ^ 3 * (R ^ 2) ^ 2 := by
    have h3 : ((a : ℝ) ^ n) ^ 3 ≤ (K * R ^ (4 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) habc_le 3
    have hR4 : (R ^ (4 / 3 : ℝ)) ^ 3 = (R ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast (R ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hR_nonneg]
      have h4 : (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast]
      ring
    calc ((a : ℝ) ^ n) ^ 3
        ≤ (K * R ^ (4 / 3 : ℝ)) ^ 3 := h3
      _ = K ^ 3 * (R ^ (4 / 3 : ℝ)) ^ 3 := mul_pow K _ 3
      _ = K ^ 3 * (R ^ 2) ^ 2 := by rw [hR4]
  have hR2_le : R ^ 2 ≤ (a : ℝ) ^ 2 * (sqfreePart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n := by
    have hnat := radical_abc_sq_le ha hn
    dsimp only [R]
    exact_mod_cast hnat
  have hR4_le : (R ^ 2) ^ 2 ≤
      (a : ℝ) ^ 4 * (sqfreePart (a ^ n - 1) : ℝ) ^ 2 * ((a : ℝ) ^ n) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hR2_le 2
    calc (R ^ 2) ^ 2
        ≤ ((a : ℝ) ^ 2 * (sqfreePart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n) ^ 2 := hsq
      _ = (a : ℝ) ^ 4 * (sqfreePart (a ^ n - 1) : ℝ) ^ 2 * ((a : ℝ) ^ n) ^ 2 := by ring
  have hmul : (a : ℝ) ^ n * ((a : ℝ) ^ n) ^ 2 ≤
      ((a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2) * ((a : ℝ) ^ n) ^ 2 := by
    calc (a : ℝ) ^ n * ((a : ℝ) ^ n) ^ 2
        = ((a : ℝ) ^ n) ^ 3 := by ring
      _ ≤ K ^ 3 * (R ^ 2) ^ 2 := hcube
      _ ≤ K ^ 3 * ((a : ℝ) ^ 4 * (sqfreePart (a ^ n - 1) : ℝ) ^ 2 * ((a : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left hR4_le (by positivity)
      _ = (K ^ 3 * (a : ℝ) ^ 4) * ((sqfreePart (a ^ n - 1) : ℝ) ^ 2 * ((a : ℝ) ^ n) ^ 2) := by
          ring
      _ ≤ (a : ℝ) ^ C₀ * ((sqfreePart (a ^ n - 1) : ℝ) ^ 2 * ((a : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_right hC₀_pow (by positivity)
      _ = ((a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2) * ((a : ℝ) ^ n) ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

/-! ### Étape 6 : Comptage des multiples dans `{1, ..., N}` -/

private lemma card_Icc_filter_dvd_le {N d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d := by
  have hcard : (Finset.Icc 1 (N / d)).card = N / d := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n ↦ n / d) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnN⟩, hdvd⟩ := hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd, Nat.div_le_div_right hnN⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    dsimp only at heq
    calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
      _ = d * (n₂ / d) := by rw [heq]
      _ = n₂ := Nat.mul_div_cancel' hn₂.2

/-! ### Étape 7 : Majoration du produit des parties sans facteur carré -/

private def goodPrimes (a N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (a ^ N)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)

private lemma prod_sqfreePart_le_prod_goodPrimes {a N : ℕ} (ha : 2 ≤ a) :
    ∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) ≤
      ∏ p ∈ goodPrimes a N, p ^ (N / ordMod a p) := by
  classical
  set P := goodPrimes a N
  set I := Finset.Icc 1 N
  let S : ℕ → Finset ℕ := fun n ↦
    (a ^ n - 1).primeFactors.filter (fun p ↦ (a ^ n - 1).factorization p = 1)
  have hSub : ∀ n ∈ I, S n ⊆ P := by
    intro n hn p hp
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hp_pf : p ∈ (a ^ n - 1).primeFactors := (Finset.mem_filter.mp hp).1
    have hp_fact : (a ^ n - 1).factorization p = 1 := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd : p ∣ a ^ n - 1 := Nat.dvd_of_mem_primeFactors hp_pf
    have han2 : 2 ≤ a ^ n :=
      calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn1
    have hp_le : p ≤ a ^ N :=
      calc p ≤ a ^ n - 1 := Nat.le_of_dvd (by omega) hp_dvd
        _ ≤ a ^ n := Nat.sub_le _ _
        _ ≤ a ^ N := Nat.pow_le_pow_right (by omega) hnN
    have hnw := nonWieferich_of_factorization_eq_one ha hn1 hp_prime hp_dvd hp_fact
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩,
      hp_prime, hnw.1, hnw.2⟩
  have hswap : ∏ n ∈ I, sqfreePart (a ^ n - 1) =
      ∏ p ∈ P, p ^ (I.filter (fun n ↦ p ∈ S n)).card := by
    have h1 : ∀ n ∈ I, sqfreePart (a ^ n - 1) = ∏ p ∈ P, if p ∈ S n then p else 1 := by
      intro n hn
      have hfilt : P.filter (fun p ↦ p ∈ S n) = S n := by
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp ↦ hSub n hn hp
      rw [← Finset.prod_filter, hfilt]
      rfl
    calc ∏ n ∈ I, sqfreePart (a ^ n - 1)
        = ∏ n ∈ I, ∏ p ∈ P, (if p ∈ S n then p else 1) := Finset.prod_congr rfl h1
      _ = ∏ p ∈ P, ∏ n ∈ I, (if p ∈ S n then p else 1) := Finset.prod_comm
      _ = ∏ p ∈ P, ∏ _n ∈ I.filter (fun n ↦ p ∈ S n), p := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← Finset.prod_filter]
      _ = ∏ p ∈ P, p ^ (I.filter (fun n ↦ p ∈ S n)).card := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [Finset.prod_const]
  rw [hswap]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_not_dvd : ¬ p ∣ a := hp_mem.2.2.1
  have hcard_le : (I.filter (fun n ↦ p ∈ S n)).card ≤ N / ordMod a p := by
    have hsub_I : I.filter (fun n ↦ p ∈ S n) ⊆ I.filter (fun n ↦ ordMod a p ∣ n) := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hp_dvd : p ∣ a ^ n - 1 :=
        Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hn_mem.2).1
      exact Finset.mem_filter.mpr ⟨hn_mem.1, ordMod_dvd_of_dvd_pow_sub_one (by omega) hp_dvd⟩
    exact (Finset.card_le_card hsub_I).trans
      (card_Icc_filter_dvd_le (ordMod_pos hp_prime hp_not_dvd))
  exact Nat.pow_le_pow_right hp_prime.pos hcard_le

private lemma prod_goodPrimes_small_ord_le {a N D : ℕ} (ha : 2 ≤ a) :
    ∏ p ∈ (goodPrimes a N).filter (fun p ↦ ordMod a p ≤ D), p ^ (N / ordMod a p) ≤
      a ^ (D * N) := by
  classical
  set Psmall := (goodPrimes a N).filter (fun p ↦ ordMod a p ≤ D)
  have hmaps : ∀ p ∈ Psmall, ordMod a p ∈ Finset.Icc 1 D := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    exact Finset.mem_Icc.mpr ⟨ordMod_pos hp2.2.1 hp2.2.2.1, hp1.2⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ d ∈ Finset.Icc 1 D,
      (∏ p ∈ Psmall.filter (fun p ↦ ordMod a p = d), p ^ (N / ordMod a p)) ≤ a ^ N := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    set Fd := Psmall.filter (fun p ↦ ordMod a p = d)
    have hFd_eq : ∏ p ∈ Fd, p ^ (N / ordMod a p) = (∏ p ∈ Fd, p) ^ (N / d) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hFd_sub : Fd ⊆ (a ^ d - 1).primeFactors := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      have hp3 := Finset.mem_filter.mp hp2.1
      have hp_prime : p.Prime := hp3.2.1
      have hp_dvd : p ∣ a ^ d - 1 := by
        rw [← hp1.2]
        exact dvd_pow_ordMod_sub_one (by omega)
      have had2 : 2 ≤ a ^ d :=
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd1
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    have hFd_le : ∏ p ∈ Fd, p ≤ a ^ d := by
      have had2 : 2 ≤ a ^ d :=
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd1
      calc ∏ p ∈ Fd, p
          ≤ ∏ p ∈ (a ^ d - 1).primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le hFd_sub fun p hp _ ↦
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ = radical (a ^ d - 1) := rfl
        _ ≤ a ^ d - 1 := radical_le (by omega)
        _ ≤ a ^ d := Nat.sub_le _ _
    calc ∏ p ∈ Fd, p ^ (N / ordMod a p)
        = (∏ p ∈ Fd, p) ^ (N / d) := hFd_eq
      _ ≤ (a ^ d) ^ (N / d) := Nat.pow_le_pow_left hFd_le _
      _ = a ^ (d * (N / d)) := (pow_mul a d (N / d)).symm
      _ ≤ a ^ N := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le N d)
  calc ∏ d ∈ Finset.Icc 1 D, ∏ p ∈ Psmall.filter (fun p ↦ ordMod a p = d), p ^ (N / ordMod a p)
      ≤ ∏ _d ∈ Finset.Icc 1 D, a ^ N := Finset.prod_le_prod hfiber
    _ = (a ^ N) ^ (Finset.Icc 1 D).card := Finset.prod_const _
    _ = (a ^ N) ^ D := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ = a ^ (D * N) := by rw [← pow_mul, mul_comm]

private lemma prod_goodPrimes_large_ord_le {a N D : ℕ} (ha : 2 ≤ a) (hD : 1 ≤ D) :
    ∏ p ∈ (goodPrimes a N).filter (fun p ↦ ¬ ordMod a p ≤ D), p ^ (N / ordMod a p) ≤
      a ^ ((goodPrimes a N).card * N * (N / D)) := by
  classical
  set Plarge := (goodPrimes a N).filter (fun p ↦ ¬ ordMod a p ≤ D)
  have hterm : ∀ p ∈ Plarge, p ^ (N / ordMod a p) ≤ a ^ (N * (N / D)) := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp_le : p ≤ a ^ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.1).1).2
    have hdiv : N / ordMod a p ≤ N / D := Nat.div_le_div_left (by omega) hD
    calc p ^ (N / ordMod a p)
        ≤ (a ^ N) ^ (N / ordMod a p) := Nat.pow_le_pow_left hp_le _
      _ ≤ (a ^ N) ^ (N / D) := Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hdiv
      _ = a ^ (N * (N / D)) := (pow_mul a N (N / D)).symm
  have hcard : Plarge.card ≤ (goodPrimes a N).card := Finset.card_filter_le _ _
  calc ∏ p ∈ Plarge, p ^ (N / ordMod a p)
      ≤ ∏ _p ∈ Plarge, a ^ (N * (N / D)) := Finset.prod_le_prod hterm
    _ = (a ^ (N * (N / D))) ^ Plarge.card := Finset.prod_const _
    _ = a ^ (Plarge.card * (N * (N / D))) := by rw [← pow_mul, mul_comm]
    _ ≤ a ^ ((goodPrimes a N).card * (N * (N / D))) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hcard)
    _ = a ^ ((goodPrimes a N).card * N * (N / D)) := by rw [mul_assoc]

private lemma prod_sqfreePart_le {a N D : ℕ} (ha : 2 ≤ a) (hD : 1 ≤ D) :
    ∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) ≤
      a ^ (D * N + (goodPrimes a N).card * N * (N / D)) := by
  classical
  calc ∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1)
      ≤ ∏ p ∈ goodPrimes a N, p ^ (N / ordMod a p) := prod_sqfreePart_le_prod_goodPrimes ha
    _ = (∏ p ∈ (goodPrimes a N).filter (fun p ↦ ordMod a p ≤ D), p ^ (N / ordMod a p)) *
          ∏ p ∈ (goodPrimes a N).filter (fun p ↦ ¬ ordMod a p ≤ D), p ^ (N / ordMod a p) :=
        (Finset.prod_filter_mul_prod_filter_not (goodPrimes a N) (fun p ↦ ordMod a p ≤ D) _).symm
    _ ≤ a ^ (D * N) * a ^ ((goodPrimes a N).card * N * (N / D)) :=
        Nat.mul_le_mul (prod_goodPrimes_small_ord_le ha) (prod_goodPrimes_large_ord_le ha hD)
    _ = a ^ (D * N + (goodPrimes a N).card * N * (N / D)) := (pow_add a _ _).symm

/-! ### Étape 8 : Minoration linéaire du nombre de bons premiers non-Wieferich -/

private lemma two_mul_sum_Icc (N : ℕ) :
    2 * ∑ n ∈ Finset.Icc 1 N, n = N * (N + 1) := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero, zero_mul]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma goodPrimes_card_linear_lower (habc : ABCConjectureStmt) {a : ℕ} (ha : 2 ≤ a) :
    ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → N ≤ 240 * (goodPrimes a N).card := by
  obtain ⟨C₀, hC₀⟩ := abc_sqfreePart_lower habc ha
  refine ⟨max 8 (8 * C₀), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN8 : 8 ≤ N := (le_max_left 8 (8 * C₀)).trans hN
  have hNC₀ : 8 * C₀ ≤ N := (le_max_right 8 (8 * C₀)).trans hN
  set D := N / 8 with hD_def
  have hD1 : 1 ≤ D := by omega
  have hdiv_le : N / D ≤ 15 := by
    have hmul : N ≤ D * 15 := by omega
    exact Nat.div_le_of_le_mul hmul
  have hprod_real :
      ∏ n ∈ Finset.Icc 1 N, (a : ℝ) ^ n ≤
        ∏ n ∈ Finset.Icc 1 N, ((a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun n _ ↦ by positivity) fun n hn ↦ ?_
    exact hC₀ n (Finset.mem_Icc.mp hn).1
  have hlhs : ∏ n ∈ Finset.Icc 1 N, (a : ℝ) ^ n = (a : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, n) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have hcard_Icc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hrhs_eq :
      ∏ n ∈ Finset.Icc 1 N, ((a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2) =
        (a : ℝ) ^ (C₀ * N) * ((∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) : ℕ) : ℝ) ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_Icc, ← pow_mul, Finset.prod_pow,
      Nat.cast_prod]
  have hsq_bound :
      ((∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) : ℕ) : ℝ) ^ 2 ≤
        (a : ℝ) ^ (2 * (D * N + (goodPrimes a N).card * N * (N / D))) := by
    have hnat := prod_sqfreePart_le (N := N) ha hD1
    have hreal : ((∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) : ℕ) : ℝ) ≤
        (a : ℝ) ^ (D * N + (goodPrimes a N).card * N * (N / D)) := by
      exact_mod_cast hnat
    calc ((∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) : ℕ) : ℝ) ^ 2
        ≤ ((a : ℝ) ^ (D * N + (goodPrimes a N).card * N * (N / D))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hreal 2
      _ = (a : ℝ) ^ (2 * (D * N + (goodPrimes a N).card * N * (N / D))) := by
          rw [← pow_mul, mul_comm]
  have hpow_le : (a : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, n) ≤
      (a : ℝ) ^ (C₀ * N + 2 * (D * N + (goodPrimes a N).card * N * (N / D))) := by
    calc (a : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, n)
        = ∏ n ∈ Finset.Icc 1 N, (a : ℝ) ^ n := hlhs.symm
      _ ≤ ∏ n ∈ Finset.Icc 1 N, ((a : ℝ) ^ C₀ * (sqfreePart (a ^ n - 1) : ℝ) ^ 2) := hprod_real
      _ = (a : ℝ) ^ (C₀ * N) * ((∏ n ∈ Finset.Icc 1 N, sqfreePart (a ^ n - 1) : ℕ) : ℝ) ^ 2 :=
          hrhs_eq
      _ ≤ (a : ℝ) ^ (C₀ * N) * (a : ℝ) ^ (2 * (D * N + (goodPrimes a N).card * N * (N / D))) :=
          mul_le_mul_of_nonneg_left hsq_bound (by positivity)
      _ = (a : ℝ) ^ (C₀ * N + 2 * (D * N + (goodPrimes a N).card * N * (N / D))) :=
          (pow_add (a : ℝ) _ _).symm
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, n ≤
      C₀ * N + 2 * (D * N + (goodPrimes a N).card * N * (N / D)) :=
    (pow_le_pow_iff_right₀ ha1).mp hpow_le
  have hmulN : (N + 1) * N ≤ (2 * C₀ + 4 * D + 4 * (goodPrimes a N).card * (N / D)) * N := by
    calc (N + 1) * N
        = N * (N + 1) := mul_comm _ _
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, n := (two_mul_sum_Icc N).symm
      _ ≤ 2 * (C₀ * N + 2 * (D * N + (goodPrimes a N).card * N * (N / D))) :=
          Nat.mul_le_mul_left 2 hsum_le
      _ = (2 * C₀ + 4 * D + 4 * (goodPrimes a N).card * (N / D)) * N := by ring
  have hlin : N + 1 ≤ 2 * C₀ + 4 * D + 4 * (goodPrimes a N).card * (N / D) :=
    Nat.le_of_mul_le_mul_right hmulN (by omega)
  have hterm60 : 4 * (goodPrimes a N).card * (N / D) ≤ 60 * (goodPrimes a N).card := by
    calc 4 * (goodPrimes a N).card * (N / D)
        ≤ 4 * (goodPrimes a N).card * 15 := Nat.mul_le_mul_left _ hdiv_le
      _ = 60 * (goodPrimes a N).card := by ring
  omega

/-! ### Étape 9 : Théorème de Silverman (1988) et décharge de la typeclass -/

/-- **Théorème de Silverman (1988)** — Sous la conjecture *abc*, pour toute base `a ≥ 2`,
il existe une constante `c > 0` telle que le nombre de premiers non-Wieferich `p ≤ x` en base `a`
soit au moins `c * log x` pour tout `x` assez grand. -/
theorem silverman_nonWieferich_of_abc : SilvermanNonWieferichOfABCStmt := by
  intro habc a ha
  obtain ⟨N₀, hN₀_ge, hN₀_bound⟩ := goodPrimes_card_linear_lower habc ha
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  refine ⟨1 / (480 * Real.log (a : ℝ)), by positivity, a ^ N₀, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.pow_pos (by omega)) hx
  set N := Nat.log a x
  have hN_ge : N₀ ≤ N := Nat.le_log_of_pow_le (by omega) hx
  have hN_pos : 1 ≤ N := by omega
  have hpow_le : a ^ N ≤ x := Nat.pow_log_le_self a (by omega)
  have hlt_pow : x < a ^ (N + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have hcard_le : (goodPrimes a N).card ≤ nonWieferichCount a x := by
    unfold nonWieferichCount goodPrimes
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hpow_le⟩, hp.2.1, hp.2.2.2⟩
  have hN_card : N + 1 ≤ 480 * nonWieferichCount a x := by
    have h1 := hN₀_bound N hN_ge
    omega
  have hx_real_le : (x : ℝ) ≤ (a : ℝ) ^ (N + 1) := by
    exact_mod_cast hlt_pow.le
  have hlog_x : Real.log (x : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log (a : ℝ) := by
    calc Real.log (x : ℝ)
        ≤ Real.log ((a : ℝ) ^ (N + 1)) := Real.log_le_log (by positivity) hx_real_le
      _ = ((N + 1 : ℕ) : ℝ) * Real.log (a : ℝ) := Real.log_pow (a : ℝ) (N + 1)
  have hN_real : ((N + 1 : ℕ) : ℝ) ≤ 480 * (nonWieferichCount a x : ℝ) := by
    exact_mod_cast hN_card
  have hlog_bound : Real.log (x : ℝ) ≤
      (480 * Real.log (a : ℝ)) * (nonWieferichCount a x : ℝ) := by
    calc Real.log (x : ℝ)
        ≤ ((N + 1 : ℕ) : ℝ) * Real.log (a : ℝ) := hlog_x
      _ ≤ (480 * (nonWieferichCount a x : ℝ)) * Real.log (a : ℝ) :=
          mul_le_mul_of_nonneg_right hN_real hlog_pos.le
      _ = (480 * Real.log (a : ℝ)) * (nonWieferichCount a x : ℝ) := by ring
  have hden_ne : (480 * Real.log (a : ℝ)) ≠ 0 := by positivity
  calc (1 / (480 * Real.log (a : ℝ))) * Real.log (x : ℝ)
      ≤ (1 / (480 * Real.log (a : ℝ))) *
          ((480 * Real.log (a : ℝ)) * (nonWieferichCount a x : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ = (nonWieferichCount a x : ℝ) := by field_simp

/-- Décharge automatique de `AssumeSilvermanNonWieferichOfABC`. -/
instance : AssumeSilvermanNonWieferichOfABC := ⟨silverman_nonWieferich_of_abc⟩

end Assumptions.Proofs
