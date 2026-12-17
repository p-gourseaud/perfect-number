module

public import Assumptions.DensityAndMersenne
import all Assumptions.DensityAndMersenne
import Assumptions.Proofs.Euler
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preuve du théorème de densité de Hornfeck–Wirsing (1957 / 1959)

Démontre `Assumptions.HornfeckWirsingDensityStmt` sans `sorry` ni `axiom` custom, et décharge
automatiquement la typeclass `Assumptions.AssumeHornfeckWirsingDensity`.

Pour tout `x ≥ max 3 ⌈exp (exp 4)⌉₊`, en posant `L = log x`, `L₂ = log L` et `y = ⌈4 * L / L₂⌉₊` :
1. Tout nombre parfait `N ≤ x` a une partie `y`-friable `B = smoothPart N y` strictement
   supérieure à `1` (`one_lt_smoothPart_of_perfect`) ;
2. Par l'algorithme de reconstruction déterministe de Wirsing (`exists_wirsing_encoding`),
   `N` est reconstruit à partir de `B` et d'une composition d'exposants positifs de somme
   `≤ ⌊2 * L / L₂⌋₊` ;
3. Le nombre de telles compositions est majoré par `2 ^ ⌊2 * L / L₂⌋₊ ≤ exp (2 * L / L₂)` ;
4. Le nombre d'entiers `y`-friables `≤ x` est majoré par `exp (97 * L / L₂)` via un produit
   d'Euler fini (astuce de Rankin, `smoothCount_bound`) ;
5. On obtient `perfectCount x ≤ exp (99 * log x / log (log x))`.

Cf. `litterature/1957_Hornfeck-Wirsing_Densite-nombres-parfaits.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-! ### Bloc A : Inégalités réelles élémentaires et paramètres -/

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2) := Real.add_one_lt_exp (by norm_num)
  have h2 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by linarith
  have h3 : Real.exp (1 / 2) < 2 := by
    have hmul : Real.exp (1 / 2) * (1 / 2) < Real.exp (1 / 2) * Real.exp (-1 / 2) :=
      mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
    have hexp : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    linarith
  calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h3

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
    _ = 1 := Real.log_exp 1

private lemma half_le_one_sub_exp_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have hdiff : (t + 1) * (1 - t / 2) - 1 = t * (1 - t) / 2 := by ring
  have hnonneg : 0 ≤ t * (1 - t) / 2 :=
    div_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1)) (by norm_num)
  have h1 : (1 : ℝ) ≤ (t + 1) * (1 - t / 2) := by linarith
  have h2 : (t + 1) * (1 - t / 2) ≤ Real.exp t * (1 - t / 2) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (by linarith)
  have h3 : 1 ≤ Real.exp t * (1 - t / 2) := h1.trans h2
  have h4 : Real.exp (-t) * 1 ≤ Real.exp (-t) * (Real.exp t * (1 - t / 2)) :=
    mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : Real.exp (-t) ≤ 1 - t / 2 := by
    calc Real.exp (-t) = Real.exp (-t) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t) * (Real.exp t * (1 - t / 2)) := h4
      _ = (Real.exp (-t) * Real.exp t) * (1 - t / 2) := by ring
      _ = 1 - t / 2 := by rw [hexp, one_mul]
  linarith

private lemma log_le_half_self {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have ht2 : 0 < t / 2 := by linarith
  have hsplit : Real.log t = Real.log (t / 2) + Real.log 2 := by
    rw [← Real.log_mul ht2.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have h1 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos ht2
  have h2 : Real.log 2 < 1 := log_two_lt_one
  linarith

private noncomputable def thresholdX₀ : ℕ :=
  max 3 ⌈Real.exp (Real.exp 4)⌉₊

private lemma params_bounds {x : ℕ} (hx : thresholdX₀ ≤ x) :
    let L := Real.log (x : ℝ)
    let L₂ := Real.log L
    let y := ⌈4 * L / L₂⌉₊
    4 ≤ L₂ ∧ L₂ ≤ L ∧ 0 < L ∧ 0 < L₂ ∧ 4 ≤ y ∧ (y : ℝ) ≤ 5 * L / L₂ ∧
      L₂ / 2 < Real.log (y : ℝ) ∧ L₂ / 2 < Real.log ((y + 1 : ℕ) : ℝ) := by
  dsimp only
  set L := Real.log (x : ℝ)
  set L₂ := Real.log L
  set y := ⌈4 * L / L₂⌉₊
  have hceil : ⌈Real.exp (Real.exp 4)⌉₊ ≤ x := (le_max_right 3 _).trans hx
  have hee : Real.exp (Real.exp 4) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have heL : Real.exp 4 ≤ L := by
    calc Real.exp 4 = Real.log (Real.exp (Real.exp 4)) := (Real.log_exp _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) hee
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 4) heL
  have h4_L₂ : 4 ≤ L₂ := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 4) heL
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₂_le_L : L₂ ≤ L := by
    have hsub := Real.log_le_sub_one_of_pos hL_pos
    linarith
  have h1_le_div : 1 ≤ L / L₂ := (one_le_div hL₂_pos).mpr hL₂_le_L
  have h4_le_div : 4 ≤ 4 * L / L₂ := by
    have h1 : 4 * (1 : ℝ) ≤ 4 * (L / L₂) := mul_le_mul_of_nonneg_left h1_le_div (by norm_num)
    have h2 : 4 * (L / L₂) = 4 * L / L₂ := by ring
    linarith
  have h4_le_y_real : (4 : ℝ) ≤ (y : ℝ) := h4_le_div.trans (Nat.le_ceil _)
  have h4_le_y : 4 ≤ y := by exact_mod_cast h4_le_y_real
  have hy_le : (y : ℝ) ≤ 5 * L / L₂ := by
    have hlt : (y : ℝ) < 4 * L / L₂ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : 4 * L / L₂ + L / L₂ = 5 * L / L₂ := by ring
    linarith
  have hlog_y : L₂ / 2 < Real.log (y : ℝ) := by
    have hratio_pos : 0 < 4 * L / L₂ := by positivity
    have hlog_ge : Real.log (4 * L / L₂) ≤ Real.log (y : ℝ) :=
      Real.log_le_log hratio_pos (Nat.le_ceil _)
    have hlog_eq : Real.log (4 * L / L₂) = Real.log 4 + L₂ - Real.log L₂ := by
      rw [Real.log_div (by positivity) hL₂_pos.ne', Real.log_mul (by norm_num) hL_pos.ne']
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogL₂ : Real.log L₂ ≤ L₂ / 2 := log_le_half_self hL₂_pos
    linarith
  have hlog_y1 : L₂ / 2 < Real.log ((y + 1 : ℕ) : ℝ) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have hle : (y : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ y
    exact hlog_y.trans_le (Real.log_le_log hy_pos hle)
  exact ⟨h4_L₂, hL₂_le_L, hL_pos, hL₂_pos, h4_le_y, hy_le, hlog_y, hlog_y1⟩

/-! ### Bloc B : Arithmétique de `σ`, partie friable / rugueuse et `1 < smoothPart N y` -/

private lemma lt_sigma_one_of_one_lt {m : ℕ} (hm : 1 < m) : m < σ 1 m := by
  rw [sigma_one_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ m)] at hsum
  dsimp only [id] at hsum
  omega

private lemma pred_mul_sigma_one_prime_pow_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_one_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  induction e with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    omega
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i + (p - 1) * p ^ (e + 1) + 1 =
        ((p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i + 1) + (p - 1) * p ^ (e + 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + (p - 1) * p ^ (e + 1) = (1 + (p - 1)) * p ^ (e + 1) := by ring
    rw [h2, Nat.add_sub_of_le hp1, ← pow_succ']

private lemma sigma_one_prime_pow_div_le_exp {p y : ℕ} (hp : p.Prime) (hy : 1 ≤ y) (hpy : y < p)
    (e : ℕ) : (σ 1 (p ^ e) : ℝ) / (p ^ e : ℝ) ≤ Real.exp (1 / (y : ℝ)) := by
  have hnat : (p - 1) * σ 1 (p ^ e) ≤ p * p ^ e := by
    have heq := pred_mul_sigma_one_prime_pow_add_one hp e
    rw [pow_succ'] at heq
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hreal : ((p : ℝ) - 1) * (σ 1 (p ^ e) : ℝ) ≤ (p : ℝ) * (p : ℝ) ^ e := by
    rw [← hcast]
    exact_mod_cast hnat
  have hdiv1 : (σ 1 (p ^ e) : ℝ) / (p ^ e : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [div_le_div_iff₀ hpe_pos hp1_pos]
    linarith
  have hsplit : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    have hne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
    field_simp
    ring
  have hy_le : (y : ℝ) ≤ (p : ℝ) - 1 := by
    have : y ≤ p - 1 := by omega
    rw [← hcast]
    exact_mod_cast this
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / (y : ℝ) := one_div_le_one_div_of_le hy_pos hy_le
  have hexp : 1 + 1 / (y : ℝ) ≤ Real.exp (1 / (y : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (y : ℝ))]
  calc (σ 1 (p ^ e) : ℝ) / (p ^ e : ℝ)
      ≤ (p : ℝ) / ((p : ℝ) - 1) := hdiv1
    _ = 1 + 1 / ((p : ℝ) - 1) := hsplit
    _ ≤ 1 + 1 / (y : ℝ) := by linarith
    _ ≤ Real.exp (1 / (y : ℝ)) := hexp

private def smoothPart (n y : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ n.factorization p

private def roughPart (n y : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), p ^ n.factorization p

private lemma roughPart_mul_smoothPart {n y : ℕ} (hn : n ≠ 0) :
    roughPart n y * smoothPart n y = n := by
  unfold roughPart smoothPart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma coprime_roughPart_smoothPart (n y : ℕ) :
    Nat.Coprime (roughPart n y) (smoothPart n y) := by
  unfold roughPart smoothPart
  refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp
  have hq_mem := Finset.mem_filter.mp hq
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpq : p ≠ q := by omega
  exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _

private lemma smoothPart_pos (n y : ℕ) : 0 < smoothPart n y := by
  unfold smoothPart
  refine Finset.prod_pos fun p hp ↦ ?_
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma roughPart_pos (n y : ℕ) : 0 < roughPart n y := by
  unfold roughPart
  refine Finset.prod_pos fun p hp ↦ ?_
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma smoothPart_le {n y : ℕ} (hn : n ≠ 0) : smoothPart n y ≤ n := by
  calc smoothPart n y
      ≤ roughPart n y * smoothPart n y := Nat.le_mul_of_pos_left _ (roughPart_pos n y)
    _ = n := roughPart_mul_smoothPart hn

private lemma roughPart_le {n y : ℕ} (hn : n ≠ 0) : roughPart n y ≤ n := by
  calc roughPart n y
      ≤ roughPart n y * smoothPart n y := Nat.le_mul_of_pos_right _ (smoothPart_pos n y)
    _ = n := roughPart_mul_smoothPart hn

private lemma exists_mem_dvd_of_prime_dvd_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma le_of_mem_primeFactors_smoothPart {n y p : ℕ}
    (hp : p ∈ (smoothPart n y).primeFactors) : p ≤ y := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ smoothPart n y := Nat.dvd_of_mem_primeFactors hp
  unfold smoothPart at hp_dvd
  obtain ⟨q, hq, hpq_pow⟩ := exists_mem_dvd_of_prime_dvd_prod hp_prime hp_dvd
  have hpq_dvd : p ∣ q := hp_prime.dvd_of_dvd_pow hpq_pow
  have hq_mem := Finset.mem_filter.mp hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq_dvd
  rw [hpeq]
  exact hq_mem.2

private lemma lt_of_mem_primeFactors_roughPart {n y p : ℕ}
    (hp : p ∈ (roughPart n y).primeFactors) : y < p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ roughPart n y := Nat.dvd_of_mem_primeFactors hp
  unfold roughPart at hp_dvd
  obtain ⟨q, hq, hpq_pow⟩ := exists_mem_dvd_of_prime_dvd_prod hp_prime hp_dvd
  have hpq_dvd : p ∣ q := hp_prime.dvd_of_dvd_pow hpq_pow
  have hq_mem := Finset.mem_filter.mp hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq_dvd
  rw [hpeq]
  exact Nat.lt_of_not_ge hq_mem.2

private lemma one_lt_smoothPart_of_perfect {x N : ℕ} (hx : thresholdX₀ ≤ x)
    (hN_mem : N ∈ Finset.Icc 1 x) (hperf : Nat.Perfect N) :
    1 < smoothPart N ⌈4 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))⌉₊ := by
  set L := Real.log (x : ℝ)
  set L₂ := Real.log L
  set y := ⌈4 * L / L₂⌉₊
  obtain ⟨_, _, hL_pos, hL₂_pos, h4_y, _, _, hlog_y1⟩ := params_bounds hx
  have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN_mem).1
  have hNx : N ≤ x := (Finset.mem_Icc.mp hN_mem).2
  have hN0 : N ≠ 0 := by omega
  by_contra hnot
  have hsm_pos : 0 < smoothPart N y := smoothPart_pos N y
  have hsm_eq1 : smoothPart N y = 1 := by omega
  have hrough_eq : roughPart N y = N := by
    have hmul := roughPart_mul_smoothPart (y := y) hN0
    rw [hsm_eq1, mul_one] at hmul
    exact hmul
  have hall_gt : ∀ p ∈ N.primeFactors, y < p := by
    intro p hp
    rw [← hrough_eq] at hp
    exact lt_of_mem_primeFactors_roughPart hp
  have hpow_le_N : (y + 1) ^ N.primeFactors.card ≤ N := by
    calc (y + 1) ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, (y + 1) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hp_gt : y + 1 ≤ p := hall_gt p hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hfact_pos : 1 ≤ N.factorization p :=
            hp_prime.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp)
          calc y + 1 ≤ p := hp_gt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right hp_prime.pos hfact_pos
      _ = N := (Nat.prod_primeFactors_pow_factorization hN0).symm
  have hpow_real : ((y + 1 : ℕ) : ℝ) ^ N.primeFactors.card ≤ (x : ℝ) := by
    exact_mod_cast hpow_le_N.trans hNx
  have homega_log : (N.primeFactors.card : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) ≤ L := by
    have hpos : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) ^ N.primeFactors.card := by positivity
    calc (N.primeFactors.card : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)
        = Real.log (((y + 1 : ℕ) : ℝ) ^ N.primeFactors.card) := (Real.log_pow _ _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log hpos hpow_real
  have homega_le : (N.primeFactors.card : ℝ) ≤ 2 * L / L₂ := by
    have h1 : (N.primeFactors.card : ℝ) * (L₂ / 2) ≤
        (N.primeFactors.card : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_y1.le (Nat.cast_nonneg _)
    have h2 : (N.primeFactors.card : ℝ) * (L₂ / 2) ≤ L := h1.trans homega_log
    rw [le_div_iff₀ hL₂_pos]
    linarith
  have hy_ge : 4 * L / L₂ ≤ (y : ℝ) := Nat.le_ceil _
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hratio_le : (N.primeFactors.card : ℝ) / (y : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hy_pos]
    have h1 : (1 / 2 : ℝ) * (4 * L / L₂) = 2 * L / L₂ := by ring
    have h2 : (1 / 2 : ℝ) * (4 * L / L₂) ≤ (1 / 2 : ℝ) * (y : ℝ) :=
      mul_le_mul_of_nonneg_left hy_ge (by norm_num)
    linarith
  have hsigma : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have htwo_eq : (2 : ℝ) =
      ∏ p ∈ N.primeFactors, ((σ 1 (p ^ N.factorization p) : ℝ) / (p ^ N.factorization p : ℝ)) := by
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by positivity
    have hσ_prod : (σ 1 N : ℝ) =
        ∏ p ∈ N.primeFactors, (σ 1 (p ^ N.factorization p) : ℝ) := by
      rw [sigma_one_eq_prod_primeFactors hN0, Nat.cast_prod]
    have hN_prod : (N : ℝ) =
        ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℝ) := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN0]
      rw [Nat.cast_prod]
    have hdiv : (σ 1 N : ℝ) / (N : ℝ) = 2 := by
      rw [hsigma, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [← hdiv, hσ_prod, hN_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow]
  have htwo_le : (2 : ℝ) ≤ Real.exp ((N.primeFactors.card : ℝ) / (y : ℝ)) := by
    calc (2 : ℝ)
        = ∏ p ∈ N.primeFactors,
            ((σ 1 (p ^ N.factorization p) : ℝ) / (p ^ N.factorization p : ℝ)) := htwo_eq
      _ ≤ ∏ _p ∈ N.primeFactors, Real.exp (1 / (y : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
          exact sigma_one_prime_pow_div_le_exp (Nat.prime_of_mem_primeFactors hp)
            (le_trans (by omega) h4_y) (hall_gt p hp) (N.factorization p)
      _ = (Real.exp (1 / (y : ℝ))) ^ N.primeFactors.card := Finset.prod_const _
      _ = Real.exp ((N.primeFactors.card : ℝ) * (1 / (y : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp ((N.primeFactors.card : ℝ) / (y : ℝ)) := by ring_nf
  have hlog2_le : Real.log 2 ≤ (N.primeFactors.card : ℝ) / (y : ℝ) := by
    calc Real.log 2
        ≤ Real.log (Real.exp ((N.primeFactors.card : ℝ) / (y : ℝ))) :=
          Real.log_le_log (by norm_num) htwo_le
      _ = (N.primeFactors.card : ℝ) / (y : ℝ) := Real.log_exp _
  linarith [half_lt_log_two]

/-! ### Bloc C : Algorithme de Wirsing et reconstruction déterministe -/

private def excessPrimes (B : ℕ) : Finset ℕ :=
  (σ 1 B).primeFactors.filter fun p ↦ (2 * B).factorization p < (σ 1 B).factorization p

private def nextPrime (B : ℕ) : ℕ :=
  if h : (excessPrimes B).Nonempty then (excessPrimes B).min' h else 0

private def reconstruct : ℕ → List ℕ → ℕ
  | B, [] => B
  | B, e :: es => reconstruct (B * (nextPrime B) ^ e) es

private lemma excessPrimes_nonempty {N A B : ℕ} (hperf : Nat.Perfect N) (hN : N = A * B)
    (hcop : A.Coprime B) (hA : 1 < A) (hB : 1 < B) : (excessPrimes B).Nonempty := by
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_mul : σ 1 A * σ 1 B = A * (2 * B) := by
    calc σ 1 A * σ 1 B
        = σ 1 (A * B) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = σ 1 N := by rw [← hN]
      _ = 2 * N := hσN
      _ = 2 * (A * B) := by rw [hN]
      _ = A * (2 * B) := by ring
  have hA_lt : A < σ 1 A := lt_sigma_one_of_one_lt hA
  have hB_lt : B < σ 1 B := lt_sigma_one_of_one_lt hB
  have hσB_pos : 0 < σ 1 B := by omega
  have hσB_lt : σ 1 B < 2 * B := by
    have hmul : A * σ 1 B < A * (2 * B) := by
      rw [← hσ_mul]
      exact Nat.mul_lt_mul_of_pos_right hA_lt hσB_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hnot_dvd : ¬ (σ 1 B ∣ 2 * B) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · simp only [zero_add, mul_one] at hk
      omega
    · have h2le : 2 * σ 1 B ≤ σ 1 B * (k + 2) := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left (σ 1 B) (Nat.le_add_left 2 k)
      rw [← hk] at h2le
      omega
  have hnot_le : ¬ ((σ 1 B).factorization ≤ (2 * B).factorization) :=
    mt (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp hnot_dvd
  have hnot_all : ¬ ∀ p, (σ 1 B).factorization p ≤ (2 * B).factorization p := hnot_le
  obtain ⟨p, hp⟩ := Classical.not_forall.mp hnot_all
  have hlt : (2 * B).factorization p < (σ 1 B).factorization p := Nat.lt_of_not_ge hp
  have hp_supp : p ∈ (σ 1 B).factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [Nat.support_factorization] at hp_supp
  exact ⟨p, Finset.mem_filter.mpr ⟨hp_supp, hlt⟩⟩

private lemma nextPrime_prime_and_dvd {N A B : ℕ} (hperf : Nat.Perfect N) (hN : N = A * B)
    (hcop : A.Coprime B) (hA : 1 < A) (hB : 1 < B) :
    (nextPrime B).Prime ∧ nextPrime B ∣ A := by
  have hne : (excessPrimes B).Nonempty := excessPrimes_nonempty hperf hN hcop hA hB
  have hmem : nextPrime B ∈ excessPrimes B := by
    unfold nextPrime
    split_ifs
    exact Finset.min'_mem _ hne
  set p₀ := nextPrime B
  have hp_pf : p₀ ∈ (σ 1 B).primeFactors := (Finset.mem_filter.mp hmem).1
  have hp_lt : (2 * B).factorization p₀ < (σ 1 B).factorization p₀ := (Finset.mem_filter.mp hmem).2
  have hp_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp_pf
  refine ⟨hp_prime, ?_⟩
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_mul : σ 1 A * σ 1 B = A * (2 * B) := by
    calc σ 1 A * σ 1 B
        = σ 1 (A * B) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = σ 1 N := by rw [← hN]
      _ = 2 * N := hσN
      _ = 2 * (A * B) := by rw [hN]
      _ = A * (2 * B) := by ring
  have hσA0 : σ 1 A ≠ 0 := by
    have := lt_sigma_one_of_one_lt hA
    omega
  have hσB0 : σ 1 B ≠ 0 := by
    have := lt_sigma_one_of_one_lt hB
    omega
  have hfact_eq :
      (σ 1 A).factorization p₀ + (σ 1 B).factorization p₀ =
        A.factorization p₀ + (2 * B).factorization p₀ := by
    have h := congr_arg (fun m ↦ m.factorization p₀) hσ_mul
    rw [Nat.factorization_mul hσA0 hσB0, Nat.factorization_mul (by omega) (by omega),
      add_apply, add_apply] at h
    exact h
  have hp_memA : p₀ ∈ A.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact Nat.dvd_of_mem_primeFactors hp_memA

private lemma exists_wirsing_encoding {N y : ℕ} (hperf : Nat.Perfect N) :
    ∀ A B : ℕ, N = A * B → A.Coprime B → 1 < B → (∀ p ∈ A.primeFactors, y < p) →
      ∃ ls : List ℕ, reconstruct B ls = N ∧ (∀ e ∈ ls, 1 ≤ e) ∧ (y + 1) ^ ls.sum ≤ A := by
  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>
    intro B hN hcop hB hrough
    have hN_pos : 0 < N := hperf.2
    have hA_pos : 0 < A := by
      by_contra h0
      have : A = 0 := by omega
      rw [this, zero_mul] at hN
      omega
    by_cases hA1 : A = 1
    · refine ⟨[], ?_, ?_, ?_⟩
      · simp only [reconstruct]
        rw [hA1, one_mul] at hN
        exact hN.symm
      · intro e he
        simp only [List.not_mem_nil] at he
      · simp only [List.sum_nil, pow_zero, hA1, le_refl]
    · have hA_gt : 1 < A := by omega
      obtain ⟨hp_prime, hp_dvd⟩ := nextPrime_prime_and_dvd hperf hN hcop hA_gt hB
      set p₀ := nextPrime B
      set e := A.factorization p₀
      have he_pos : 1 ≤ e := hp_prime.factorization_pos_of_dvd (by omega) hp_dvd
      have hp_memA : p₀ ∈ A.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
      have hy_lt : y < p₀ := hrough p₀ hp_memA
      have hdvd_pow : p₀ ^ e ∣ A := Nat.ordProj_dvd A p₀
      set A' := A / p₀ ^ e
      set B' := B * p₀ ^ e
      have hA_eq : p₀ ^ e * A' = A := Nat.mul_div_cancel' hdvd_pow
      have hp_pow_ge2 : 2 ≤ p₀ ^ e := by
        calc 2 ≤ p₀ := hp_prime.two_le
          _ = p₀ ^ 1 := (pow_one _).symm
          _ ≤ p₀ ^ e := Nat.pow_le_pow_right hp_prime.pos he_pos
      have hA'_pos : 0 < A' := by
        by_contra h0
        have hA'0 : A' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hA'0, mul_zero] at hA_eq
        omega
      have hA'_lt : A' < A := by
        calc A' < 2 * A' := by omega
          _ ≤ p₀ ^ e * A' := Nat.mul_le_mul_right A' hp_pow_ge2
          _ = A := hA_eq
      have hN' : N = A' * B' := by
        calc N = A * B := hN
          _ = (p₀ ^ e * A') * B := by rw [hA_eq]
          _ = A' * (B * p₀ ^ e) := by ring
      have hA'_dvd_A : A' ∣ A := ⟨p₀ ^ e, by rw [mul_comm]; exact hA_eq.symm⟩
      have hcop_A'B : A'.Coprime B := hcop.coprime_dvd_left hA'_dvd_A
      have hnot_dvd_A' : ¬ p₀ ∣ A' := by
        intro hdiv
        have hpow_succ : p₀ ^ (e + 1) ∣ A := by
          rw [pow_succ, ← hA_eq]
          exact mul_dvd_mul_left (p₀ ^ e) hdiv
        have hle : e + 1 ≤ A.factorization p₀ :=
          (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hpow_succ
        omega
      have hcop_A'p : A'.Coprime (p₀ ^ e) :=
        (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd_A').symm.pow_right e
      have hcop' : A'.Coprime B' := hcop_A'B.mul_right hcop_A'p
      have hB' : 1 < B' := by
        calc 1 < B := hB
          _ ≤ B * p₀ ^ e := Nat.le_mul_of_pos_right B (by omega)
      have hrough' : ∀ p ∈ A'.primeFactors, y < p := by
        intro p hp
        have hp_prime' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd' : p ∣ A' := Nat.dvd_of_mem_primeFactors hp
        exact hrough p (Nat.mem_primeFactors.mpr ⟨hp_prime', hp_dvd'.trans hA'_dvd_A, by omega⟩)
      obtain ⟨ls', hrec', hpos', hpow'⟩ := ih A' hA'_lt B' hN' hcop' hB' hrough'
      refine ⟨e :: ls', ?_, ?_, ?_⟩
      · simpa only [reconstruct] using hrec'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact he_pos
        · exact hpos' x hx'
      · calc (y + 1) ^ (e :: ls').sum
            = (y + 1) ^ (e + ls'.sum) := by rw [List.sum_cons]
          _ = (y + 1) ^ e * (y + 1) ^ ls'.sum := pow_add _ _ _
          _ ≤ p₀ ^ e * A' := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) hpow'
          _ = A := hA_eq

/-! ### Bloc D : Comptage des compositions d'exposants positifs -/

private def incHead : List ℕ → List ℕ
  | [] => []
  | h :: t => (h + 1) :: t

private def compositionsPos : ℕ → Finset (List ℕ)
  | 0 => {[1]}
  | k + 1 => (compositionsPos k).image (1 :: ·) ∪ (compositionsPos k).image incHead

private def compositionsLe (M : ℕ) : Finset (List ℕ) :=
  insert [] ((Finset.range M).biUnion compositionsPos)

private lemma card_compositionsPos_le (k : ℕ) : (compositionsPos k).card ≤ 2 ^ k := by
  induction k with
  | zero =>
    simp only [compositionsPos, Finset.card_singleton, pow_zero, le_refl]
  | succ k ih =>
    simp only [compositionsPos]
    calc ((compositionsPos k).image (1 :: ·) ∪ (compositionsPos k).image incHead).card
        ≤ ((compositionsPos k).image (1 :: ·)).card + ((compositionsPos k).image incHead).card :=
          Finset.card_union_le _ _
      _ ≤ (compositionsPos k).card + (compositionsPos k).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma sum_two_pow_add_one (M : ℕ) : (∑ k ∈ Finset.range M, 2 ^ k) + 1 = 2 ^ M := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    calc (∑ k ∈ Finset.range M, 2 ^ k) + 2 ^ M + 1
        = ((∑ k ∈ Finset.range M, 2 ^ k) + 1) + 2 ^ M := by ring
      _ = 2 ^ M + 2 ^ M := by rw [ih]
      _ = 2 ^ (M + 1) := by rw [pow_succ]; ring

private lemma card_compositionsLe_le (M : ℕ) : (compositionsLe M).card ≤ 2 ^ M := by
  unfold compositionsLe
  calc (insert [] ((Finset.range M).biUnion compositionsPos)).card
      ≤ ((Finset.range M).biUnion compositionsPos).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ k ∈ Finset.range M, (compositionsPos k).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ k ∈ Finset.range M, 2 ^ k) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun k _ ↦ card_compositionsPos_le k) 1
    _ = 2 ^ M := sum_two_pow_add_one M

private lemma mem_compositionsPos {k : ℕ} :
    ∀ {ls : List ℕ}, ls ≠ [] → (∀ e ∈ ls, 1 ≤ e) → ls.sum = k + 1 → ls ∈ compositionsPos k := by
  induction k with
  | zero =>
    intro ls hne hpos hsum
    rcases ls with _ | ⟨h, t⟩
    · exact absurd rfl hne
    · rw [List.sum_cons] at hsum
      have hh : 1 ≤ h := hpos h List.mem_cons_self
      have ht_nil : t = [] := by
        rcases t with _ | ⟨h', t'⟩
        · rfl
        · rw [List.sum_cons] at hsum
          have hh' : 1 ≤ h' := hpos h' (List.mem_cons_of_mem h List.mem_cons_self)
          omega
      have hh1 : h = 1 := by
        rw [ht_nil, List.sum_nil] at hsum
        omega
      rw [hh1, ht_nil]
      exact Finset.mem_singleton_self [1]
  | succ k ih =>
    intro ls hne hpos hsum
    rcases ls with _ | ⟨h, t⟩
    · exact absurd rfl hne
    · rw [List.sum_cons] at hsum
      have hh : 1 ≤ h := hpos h List.mem_cons_self
      by_cases hh1 : h = 1
      · have ht_sum : t.sum = k + 1 := by omega
        have ht_ne : t ≠ [] := by
          intro ht0
          rw [ht0, List.sum_nil] at ht_sum
          omega
        have ht_pos : ∀ e ∈ t, 1 ≤ e := fun e he ↦ hpos e (List.mem_cons_of_mem h he)
        have ht_mem : t ∈ compositionsPos k := ih ht_ne ht_pos ht_sum
        rw [hh1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩)
      · have h2 : 2 ≤ h := by omega
        let ls' := (h - 1) :: t
        have hls'_ne : ls' ≠ [] := List.cons_ne_nil _ _
        have hls'_pos : ∀ e ∈ ls', 1 ≤ e := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · omega
          · exact hpos e (List.mem_cons_of_mem h he')
        have hls'_sum : ls'.sum = k + 1 := by
          dsimp only [ls']
          rw [List.sum_cons]
          omega
        have hls'_mem : ls' ∈ compositionsPos k := ih hls'_ne hls'_pos hls'_sum
        have hinc : incHead ls' = h :: t := by
          dsimp only [ls', incHead]
          congr 1
          omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ls', hls'_mem, hinc⟩)

private lemma mem_compositionsLe {M : ℕ} {ls : List ℕ}
    (hpos : ∀ e ∈ ls, 1 ≤ e) (hsum : ls.sum ≤ M) : ls ∈ compositionsLe M := by
  unfold compositionsLe
  rcases ls with _ | ⟨h, t⟩
  · exact Finset.mem_insert_self [] _
  · refine Finset.mem_insert_of_mem ?_
    have hh : 1 ≤ h := hpos h List.mem_cons_self
    have hsum_pos : 1 ≤ (h :: t).sum := by
      rw [List.sum_cons]
      omega
    refine Finset.mem_biUnion.mpr ⟨(h :: t).sum - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact mem_compositionsPos (List.cons_ne_nil h t) hpos (by omega)

/-! ### Bloc E : Borne de Rankin finie sur les entiers `y`-friables -/

private def smoothSet (x y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter fun n ↦ ∀ p ∈ n.primeFactors, p ≤ y

private def primesUpTo (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter Nat.Prime

private lemma smooth_eq_prod_primes {x y n : ℕ} (hn : n ∈ smoothSet x y) :
    n = ∏ p ∈ primesUpTo y, p ^ n.factorization p ∧
      ∀ p ∈ primesUpTo y, n.factorization p < x + 1 := by
  have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hn_sm := (Finset.mem_filter.mp hn).2
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ primesUpTo y := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hn_sm p hp⟩, hp_prime⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    refine Finset.prod_subset hsub fun p _ hp_not ↦ ?_
    have h0 : n.factorization p = 0 := by
      by_contra hne
      apply hp_not
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    rw [h0, pow_zero]
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ n.factorization p :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp_prime.two_le _)
    omega

private lemma geom_sum_mul_one_sub (r : ℝ) (K : ℕ) :
    (1 - r) * ∑ e ∈ Finset.range (K + 1), r ^ e = 1 - r ^ (K + 1) := by
  induction K with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma geom_sum_le_one_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ e ∈ Finset.range (K + 1), r ^ e ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, mul_comm, geom_sum_mul_one_sub]
  have hpow : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
  linarith

private lemma rankin_finite_euler_product {x y : ℕ} {s : ℝ} (hs : 0 < s) :
    ((smoothSet x y).card : ℝ) ≤
      Real.exp (s * Real.log (x : ℝ)) *
        ∏ p ∈ primesUpTo y, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) := by
  classical
  set S := smoothSet x y
  set P := primesUpTo y
  let r : ℕ → ℝ := fun p ↦ Real.exp (-s * Real.log (p : ℝ))
  have hstep1 : (S.card : ℝ) ≤
      Real.exp (s * Real.log (x : ℝ)) * ∑ n ∈ S, Real.exp (-s * Real.log (n : ℝ)) := by
    rw [Finset.mul_sum]
    have hcard : (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle_x : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hn_Icc.2
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log hn_pos hle_x
    have hdiff : 0 ≤ s * Real.log (x : ℝ) + -s * Real.log (n : ℝ) := by
      have heq : s * Real.log (x : ℝ) + -s * Real.log (n : ℝ) =
          s * (Real.log (x : ℝ) - Real.log (n : ℝ)) := by ring
      rw [heq]
      exact mul_nonneg hs.le (sub_nonneg.mpr hlog_le)
    rw [← Real.exp_add]
    exact Real.one_le_exp hdiff
  have hterm : ∀ n ∈ S,
      Real.exp (-s * Real.log (n : ℝ)) = ∏ p : P, (r p.1) ^ n.factorization p.1 := by
    intro n hn
    obtain ⟨hn_prod, _⟩ := smooth_eq_prod_primes hn
    have hcast_n : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [hn_prod]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_pow]
    have hlog_n : Real.log (n : ℝ) =
        ∑ p ∈ P, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [hcast_n, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Real.log_pow]
      · intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        positivity
    have hexp_n : Real.exp (-s * Real.log (n : ℝ)) =
        ∏ p ∈ P, (r p) ^ n.factorization p := by
      rw [hlog_n, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hexp_n, ← Finset.prod_coe_sort P (fun p ↦ (r p) ^ n.factorization p)]
  let φ : ℕ → (P → ℕ) := fun n p ↦ n.factorization p.1
  let T : Finset (P → ℕ) := Fintype.piFinset fun _ : P ↦ Finset.range (x + 1)
  have hsub_T : S.image φ ⊆ T := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
    refine Fintype.mem_piFinset.mpr fun p ↦ ?_
    exact Finset.mem_range.mpr ((smooth_eq_prod_primes hn).2 p.1 p.2)
  have hinj : Set.InjOn φ S := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (smooth_eq_prod_primes hn₁).1
    have h2 := (smooth_eq_prod_primes hn₂).1
    rw [h1, h2]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpeq := congr_fun heq ⟨p, hp⟩
    dsimp only [φ] at hpeq
    rw [hpeq]
  have hsum_le : ∑ n ∈ S, Real.exp (-s * Real.log (n : ℝ)) ≤
      ∏ p ∈ P, (1 / (1 - r p)) := by
    calc ∑ n ∈ S, Real.exp (-s * Real.log (n : ℝ))
        = ∑ n ∈ S, ∏ p : P, (r p.1) ^ (φ n p) := Finset.sum_congr rfl hterm
      _ = ∑ f ∈ S.image φ, ∏ p : P, (r p.1) ^ (f p) :=
          (Finset.sum_image (f := fun f : P → ℕ ↦ ∏ p : P, (r p.1) ^ (f p))
            (fun a ha b hb hab ↦ hinj ha hb hab)).symm
      _ ≤ ∑ f ∈ T, ∏ p : P, (r p.1) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_T fun f _ _ ↦
            Finset.prod_nonneg fun p _ ↦ pow_nonneg (Real.exp_pos _).le _
      _ = ∏ p : P, ∑ e ∈ Finset.range (x + 1), (r p.1) ^ e :=
          (Finset.prod_univ_sum (fun _ : P ↦ Finset.range (x + 1))
            (fun (p : P) (e : ℕ) ↦ (r p.1) ^ e)).symm
      _ = ∏ p ∈ P, ∑ e ∈ Finset.range (x + 1), (r p) ^ e :=
          Finset.prod_coe_sort P (fun p ↦ ∑ e ∈ Finset.range (x + 1), (r p) ^ e)
      _ ≤ ∏ p ∈ P, (1 / (1 - r p)) := by
          refine Finset.prod_le_prod₀
            (fun p _ ↦ Finset.sum_nonneg fun e _ ↦ pow_nonneg (Real.exp_pos _).le e)
            fun p hp ↦ ?_
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
          have hlogp : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast hp_prime.one_lt)
          have hneg : -s * Real.log (p : ℝ) < 0 := by
            have hmul : 0 < s * Real.log (p : ℝ) := mul_pos hs hlogp
            linarith
          have hr1 : r p < 1 := Real.exp_lt_one_iff.mpr hneg
          exact geom_sum_le_one_div_one_sub (Real.exp_pos _).le hr1 x
  exact hstep1.trans (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)

private lemma prod_rankin_factors_le_exp {y : ℕ} (hy : 4 ≤ y) :
    let s := Real.log 2 / Real.log (y : ℝ)
    ∏ p ∈ primesUpTo y, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) ≤
      Real.exp (19 * (y : ℝ)) := by
  dsimp only
  set s := Real.log 2 / Real.log (y : ℝ)
  set P := primesUpTo y
  set Psmall := P.filter fun p ↦ p * p ≤ y
  set Plarge := P.filter fun p ↦ ¬ p * p ≤ y
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hlogy_pos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : 0 < s := div_pos hlog2_pos hlogy_pos
  have hdenom_lower : ∀ p ∈ P,
      s * Real.log (p : ℝ) / 2 ≤ 1 - Real.exp (-s * Real.log (p : ℝ)) ∧
        0 < s * Real.log (p : ℝ) / 2 := by
    intro p hp
    have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_Icc.2)
    have ht_pos : 0 < s * Real.log (p : ℝ) := mul_pos hs_pos hlogp_pos
    have ht_le_log2 : s * Real.log (p : ℝ) ≤ Real.log 2 := by
      calc s * Real.log (p : ℝ)
          ≤ s * Real.log (y : ℝ) := mul_le_mul_of_nonneg_left hlogp_le hs_pos.le
        _ = Real.log 2 := div_mul_cancel₀ _ hlogy_pos.ne'
    have ht_le1 : s * Real.log (p : ℝ) ≤ 1 := ht_le_log2.trans log_two_lt_one.le
    have hneg_eq : -s * Real.log (p : ℝ) = -(s * Real.log (p : ℝ)) := by ring
    rw [hneg_eq]
    exact ⟨half_le_one_sub_exp_neg ht_pos ht_le1, by linarith⟩
  have hsmall : ∏ p ∈ Psmall, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) ≤
      Real.exp (8 * (y : ℝ)) := by
    set m := Nat.sqrt y
    have hm2 : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hm_sq : m * m ≤ y := Nat.sqrt_le y
    have hy_lt_succ : y < (m + 1) * (m + 1) := Nat.lt_succ_sqrt y
    have hlogy_le : Real.log (y : ℝ) ≤ 2 * (m : ℝ) := by
      have hy_le_sq : (y : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : y ≤ (m + 1) ^ 2 := by
          rw [sq]
          exact hy_lt_succ.le
        exact_mod_cast hnat
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (y : ℝ) ≤ 2 * Real.log ((m + 1 : ℕ) : ℝ) := by
        calc Real.log (y : ℝ)
            ≤ Real.log (((m + 1 : ℕ) : ℝ) ^ 2) := Real.log_le_log hy_pos hy_le_sq
          _ = 2 * Real.log ((m + 1 : ℕ) : ℝ) := by
              rw [Real.log_pow]
              norm_num
      have h2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := log_le_half_self hm1_pos
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith
    have h16m_le_exp : 16 * (m : ℝ) ≤ Real.exp (8 * (m : ℝ)) := by
      have hpos : (0 : ℝ) < 16 * (m : ℝ) := by positivity
      have hlog : Real.log (16 * (m : ℝ)) ≤ 8 * (m : ℝ) := by
        have := log_le_half_self hpos
        linarith
      calc 16 * (m : ℝ) = Real.exp (Real.log (16 * (m : ℝ))) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (8 * (m : ℝ)) := Real.exp_le_exp.mpr hlog
    have hterm_small : ∀ p ∈ Psmall,
        1 / (1 - Real.exp (-s * Real.log (p : ℝ))) ≤ Real.exp (8 * (m : ℝ)) := by
      intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
      have hlog2_le_p : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp_prime.two_le)
      have hprod_ge : (1 : ℝ) / 4 ≤ Real.log 2 * Real.log (p : ℝ) := by
        have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := half_lt_log_two.le
        have h2 : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := h1.trans hlog2_le_p
        have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        linarith
      have hden_ge : 1 / (8 * Real.log (y : ℝ)) ≤ s * Real.log (p : ℝ) / 2 := by
        have heq : s * Real.log (p : ℝ) / 2 =
            (Real.log 2 * Real.log (p : ℝ)) / (2 * Real.log (y : ℝ)) := by
          dsimp only [s]
          ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hprod_ge
          (by positivity : (0 : ℝ) ≤ 8 * Real.log (y : ℝ))
        linarith
      have hden_exp : 1 / (8 * Real.log (y : ℝ)) ≤ 1 - Real.exp (-s * Real.log (p : ℝ)) :=
        hden_ge.trans (hdenom_lower p hpP).1
      have hrec : 1 / (1 - Real.exp (-s * Real.log (p : ℝ))) ≤ 8 * Real.log (y : ℝ) := by
        have h1 := one_div_le_one_div_of_le (by positivity) hden_exp
        have h2 : 1 / (1 / (8 * Real.log (y : ℝ))) = 8 * Real.log (y : ℝ) := by
          rw [one_div_one_div]
        linarith
      calc 1 / (1 - Real.exp (-s * Real.log (p : ℝ)))
          ≤ 8 * Real.log (y : ℝ) := hrec
        _ ≤ 16 * (m : ℝ) := by linarith
        _ ≤ Real.exp (8 * (m : ℝ)) := h16m_le_exp
    have hcard_small : Psmall.card ≤ m := by
      have hsub : Psmall ⊆ Finset.Icc 1 m := by
        intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.1).1
        exact Finset.mem_Icc.mpr ⟨hp_Icc.1, Nat.le_sqrt.mpr hp1.2⟩
      calc Psmall.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by rw [Nat.card_Icc]; omega
    calc ∏ p ∈ Psmall, (1 / (1 - Real.exp (-s * Real.log (p : ℝ))))
        ≤ ∏ _p ∈ Psmall, Real.exp (8 * (m : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hterm_small
            have h := hdenom_lower p (Finset.mem_filter.mp hp).1
            have hpos : 0 < 1 - Real.exp (-s * Real.log (p : ℝ)) := lt_of_lt_of_le h.2 h.1
            positivity
      _ = (Real.exp (8 * (m : ℝ))) ^ Psmall.card := Finset.prod_const _
      _ = Real.exp ((Psmall.card : ℝ) * (8 * (m : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (8 * (y : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hcard_r : (Psmall.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_small
          have hmsq_r : (m : ℝ) * (m : ℝ) ≤ (y : ℝ) := by exact_mod_cast hm_sq
          have h1 : (Psmall.card : ℝ) * (8 * (m : ℝ)) ≤ (m : ℝ) * (8 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
          linarith
  have hlarge : ∏ p ∈ Plarge, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) ≤
      Real.exp (3 * (y : ℝ)) := by
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le 3
        _ = Real.exp (((3 : ℕ) : ℝ) * 1) := (Real.exp_natCast_mul 3 1).symm
        _ = Real.exp 3 := by norm_num
    have hterm_large : ∀ p ∈ Plarge,
        1 / (1 - Real.exp (-s * Real.log (p : ℝ))) ≤ Real.exp 3 := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpP : p ∈ P := hp1.1
      have hy_lt_p2 : y < p * p := Nat.lt_of_not_ge hp1.2
      have hy_lt_sq : (y : ℝ) < (p : ℝ) ^ 2 := by
        have hnat : y < p ^ 2 := by
          rw [sq]
          exact hy_lt_p2
        exact_mod_cast hnat
      have hlogy_lt : Real.log (y : ℝ) < 2 * Real.log (p : ℝ) := by
        calc Real.log (y : ℝ)
            < Real.log ((p : ℝ) ^ 2) := Real.log_lt_log hy_pos hy_lt_sq
          _ = 2 * Real.log (p : ℝ) := by
              rw [Real.log_pow]
              norm_num
      have hden_ge : (1 : ℝ) / 8 ≤ s * Real.log (p : ℝ) / 2 := by
        have heq : s * Real.log (p : ℝ) / 2 =
            (Real.log 2 * Real.log (p : ℝ)) / (2 * Real.log (y : ℝ)) := by
          dsimp only [s]
          ring
        rw [heq, le_div_iff₀ (by positivity)]
        have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
        have hmul1 : (1 : ℝ) / 2 * Real.log (p : ℝ) ≤ Real.log 2 * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right half_lt_log_two.le hlogp_pos.le
        linarith
      have hden_exp : (1 : ℝ) / 8 ≤ 1 - Real.exp (-s * Real.log (p : ℝ)) :=
        hden_ge.trans (hdenom_lower p hpP).1
      have hrec : 1 / (1 - Real.exp (-s * Real.log (p : ℝ))) ≤ 8 := by
        have h1 := one_div_le_one_div_of_le (by norm_num) hden_exp
        have h2 : (1 : ℝ) / ((1 : ℝ) / 8) = 8 := by norm_num
        linarith
      exact hrec.trans h8_le_exp3
    have hcard_large : Plarge.card ≤ y := by
      have hsub : Plarge ⊆ Finset.Icc 1 y := fun p hp ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      calc Plarge.card ≤ (Finset.Icc 1 y).card := Finset.card_le_card hsub
        _ = y := by rw [Nat.card_Icc]; omega
    calc ∏ p ∈ Plarge, (1 / (1 - Real.exp (-s * Real.log (p : ℝ))))
        ≤ ∏ _p ∈ Plarge, Real.exp 3 := by
            refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hterm_large
            have h := hdenom_lower p (Finset.mem_filter.mp hp).1
            have hpos : 0 < 1 - Real.exp (-s * Real.log (p : ℝ)) := lt_of_lt_of_le h.2 h.1
            positivity
      _ = (Real.exp 3) ^ Plarge.card := Finset.prod_const _
      _ = Real.exp ((Plarge.card : ℝ) * 3) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (3 * (y : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hcard_r : (Plarge.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hcard_large
          linarith
  have hsplit : ∏ p ∈ P, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) =
      (∏ p ∈ Psmall, (1 / (1 - Real.exp (-s * Real.log (p : ℝ))))) *
        ∏ p ∈ Plarge, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p ↦ p * p ≤ y) _).symm
  calc ∏ p ∈ P, (1 / (1 - Real.exp (-s * Real.log (p : ℝ))))
      = (∏ p ∈ Psmall, (1 / (1 - Real.exp (-s * Real.log (p : ℝ))))) *
          ∏ p ∈ Plarge, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) := hsplit
    _ ≤ Real.exp (8 * (y : ℝ)) * Real.exp (3 * (y : ℝ)) :=
        mul_le_mul hsmall hlarge
          (Finset.prod_nonneg fun p hp ↦ by
            have h := hdenom_lower p (Finset.mem_filter.mp hp).1
            have hpos : 0 < 1 - Real.exp (-s * Real.log (p : ℝ)) := lt_of_lt_of_le h.2 h.1
            positivity)
          (Real.exp_pos _).le
    _ = Real.exp (11 * (y : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (19 * (y : ℝ)) := Real.exp_le_exp.mpr (by linarith)

private lemma smoothCount_bound {x : ℕ} (hx : thresholdX₀ ≤ x) :
    let L := Real.log (x : ℝ)
    let L₂ := Real.log L
    let y := ⌈4 * L / L₂⌉₊
    ((smoothSet x y).card : ℝ) ≤ Real.exp (97 * L / L₂) := by
  dsimp only
  set L := Real.log (x : ℝ)
  set L₂ := Real.log L
  set y := ⌈4 * L / L₂⌉₊
  obtain ⟨_, _, hL_pos, hL₂_pos, h4_y, hy_le, hlog_y, _⟩ := params_bounds hx
  set s := Real.log 2 / Real.log (y : ℝ)
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : 0 < s := div_pos hlog2_pos hlogy_pos
  have hsL_le : s * L ≤ 2 * L / L₂ := by
    have hdiv : Real.log 2 / Real.log (y : ℝ) ≤ 2 / L₂ := by
      rw [div_le_div_iff₀ hlogy_pos hL₂_pos]
      have h1 : Real.log 2 * L₂ ≤ 1 * L₂ := mul_le_mul_of_nonneg_right log_two_lt_one.le hL₂_pos.le
      linarith
    calc s * L ≤ (2 / L₂) * L := mul_le_mul_of_nonneg_right hdiv hL_pos.le
      _ = 2 * L / L₂ := by ring
  have h19y_le : 19 * (y : ℝ) ≤ 95 * L / L₂ := by
    have h1 : 19 * (y : ℝ) ≤ 19 * (5 * L / L₂) := mul_le_mul_of_nonneg_left hy_le (by norm_num)
    have h2 : 19 * (5 * L / L₂) = 95 * L / L₂ := by ring
    linarith
  have hsum_exp : s * L + 19 * (y : ℝ) ≤ 97 * L / L₂ := by
    have h97 : 2 * L / L₂ + 95 * L / L₂ = 97 * L / L₂ := by ring
    linarith
  calc ((smoothSet x y).card : ℝ)
      ≤ Real.exp (s * L) * ∏ p ∈ primesUpTo y, (1 / (1 - Real.exp (-s * Real.log (p : ℝ)))) :=
        rankin_finite_euler_product hs_pos
    _ ≤ Real.exp (s * L) * Real.exp (19 * (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (prod_rankin_factors_le_exp h4_y) (Real.exp_pos _).le
    _ = Real.exp (s * L + 19 * (y : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (97 * L / L₂) := Real.exp_le_exp.mpr hsum_exp

/-! ### Bloc F : Assemblage final — Théorème de Hornfeck–Wirsing (1957 / 1959) -/

/-- **Théorème de Hornfeck–Wirsing (1957 / 1959)** — Il existe une constante `c > 0`
(ici `c = 99`) telle que pour tout `x` assez grand, le nombre de nombres parfaits `≤ x`
satisfait `V(x) ≤ exp (c * log x / log (log x))`. -/
theorem hornfeck_wirsing_density : HornfeckWirsingDensityStmt := by
  refine ⟨99, by norm_num, thresholdX₀, le_max_left 3 _, fun x hx ↦ ?_⟩
  set L := Real.log (x : ℝ)
  set L₂ := Real.log L
  set y := ⌈4 * L / L₂⌉₊
  set M := ⌊2 * L / L₂⌋₊
  obtain ⟨_, _, hL_pos, hL₂_pos, _, _, _, hlog_y1⟩ := params_bounds hx
  set Px := (Finset.Icc 1 x).filter fun n ↦ Nat.Perfect n
  have hsub : Px ⊆ (smoothSet x y ×ˢ compositionsLe M).image fun p ↦ reconstruct p.1 p.2 := by
    intro N hN
    have hN_Icc : N ∈ Finset.Icc 1 x := (Finset.mem_filter.mp hN).1
    have hperf : Nat.Perfect N := (Finset.mem_filter.mp hN).2
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN_Icc).1
    have hNx : N ≤ x := (Finset.mem_Icc.mp hN_Icc).2
    have hN0 : N ≠ 0 := by omega
    set B := smoothPart N y
    set A := roughPart N y
    have hB_gt1 : 1 < B := one_lt_smoothPart_of_perfect hx hN_Icc hperf
    have hB_mem : B ∈ smoothSet x y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (smoothPart_le hN0).trans hNx⟩, ?_⟩
      intro p hp
      exact le_of_mem_primeFactors_smoothPart hp
    have hAB : N = A * B := (roughPart_mul_smoothPart hN0).symm
    have hcop : A.Coprime B := coprime_roughPart_smoothPart N y
    have hrough : ∀ p ∈ A.primeFactors, y < p := fun p hp ↦ lt_of_mem_primeFactors_roughPart hp
    obtain ⟨ls, hrec, hpos, hpow⟩ := exists_wirsing_encoding hperf A B hAB hcop hB_gt1 hrough
    have hpow_le_x : (y + 1) ^ ls.sum ≤ x := hpow.trans ((roughPart_le hN0).trans hNx)
    have hpow_real : ((y + 1 : ℕ) : ℝ) ^ ls.sum ≤ (x : ℝ) := by exact_mod_cast hpow_le_x
    have hlog_sum : (ls.sum : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) ≤ L := by
      have hpos_pow : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) ^ ls.sum := by positivity
      calc (ls.sum : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)
          = Real.log (((y + 1 : ℕ) : ℝ) ^ ls.sum) := (Real.log_pow _ _).symm
        _ ≤ Real.log (x : ℝ) := Real.log_le_log hpos_pow hpow_real
    have hsum_real : (ls.sum : ℝ) ≤ 2 * L / L₂ := by
      have h1 : (ls.sum : ℝ) * (L₂ / 2) ≤ (ls.sum : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_y1.le (Nat.cast_nonneg _)
      have h2 : (ls.sum : ℝ) * (L₂ / 2) ≤ L := h1.trans hlog_sum
      rw [le_div_iff₀ hL₂_pos]
      linarith
    have hsum_le_M : ls.sum ≤ M := Nat.le_floor hsum_real
    have hls_mem : ls ∈ compositionsLe M := mem_compositionsLe hpos hsum_le_M
    exact Finset.mem_image.mpr ⟨(B, ls), Finset.mem_product.mpr ⟨hB_mem, hls_mem⟩, hrec⟩
  have hcard_nat : perfectCount x ≤ (smoothSet x y).card * 2 ^ M := by
    unfold perfectCount
    calc Px.card
        ≤ ((smoothSet x y ×ˢ compositionsLe M).image fun p ↦ reconstruct p.1 p.2).card :=
          Finset.card_le_card hsub
      _ ≤ (smoothSet x y ×ˢ compositionsLe M).card := Finset.card_image_le
      _ = (smoothSet x y).card * (compositionsLe M).card := Finset.card_product _ _
      _ ≤ (smoothSet x y).card * 2 ^ M := Nat.mul_le_mul_left _ (card_compositionsLe_le M)
  have hcard_real : (perfectCount x : ℝ) ≤ ((smoothSet x y).card : ℝ) * (2 : ℝ) ^ M := by
    exact_mod_cast hcard_nat
  have htwo_pow_le : (2 : ℝ) ^ M ≤ Real.exp (2 * L / L₂) := by
    have hM_le : (M : ℝ) ≤ 2 * L / L₂ := Nat.floor_le (by positivity)
    have hmul_le : (M : ℝ) * Real.log 2 ≤ 2 * L / L₂ := by
      have h1 : (M : ℝ) * Real.log 2 ≤ (M : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left log_two_lt_one.le (Nat.cast_nonneg _)
      linarith
    calc (2 : ℝ) ^ M
        = (Real.exp (Real.log 2)) ^ M := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((M : ℝ) * Real.log 2) := (Real.exp_natCast_mul M _).symm
      _ ≤ Real.exp (2 * L / L₂) := Real.exp_le_exp.mpr hmul_le
  have h99 : 97 * L / L₂ + 2 * L / L₂ = 99 * L / L₂ := by ring
  calc (perfectCount x : ℝ)
      ≤ ((smoothSet x y).card : ℝ) * (2 : ℝ) ^ M := hcard_real
    _ ≤ Real.exp (97 * L / L₂) * Real.exp (2 * L / L₂) :=
        mul_le_mul (smoothCount_bound hx) htwo_pow_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (97 * L / L₂ + 2 * L / L₂) := (Real.exp_add _ _).symm
    _ = Real.exp (99 * L / L₂) := by rw [h99]

/-- Décharge automatique de `AssumeHornfeckWirsingDensity`. -/
instance : AssumeHornfeckWirsingDensity := ⟨hornfeck_wirsing_density⟩

end Assumptions.Proofs
