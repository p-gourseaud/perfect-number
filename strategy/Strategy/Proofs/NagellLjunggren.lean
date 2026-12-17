module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
public import Strategy.Proofs.DrisAndIndex

/-!
# Fermeture Nagell–Ljunggren (`s = 1`, `α ≥ 5`) et borne de Dris (`3 * p ^ α < 2 * m ^ 2`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) le théorème de Ljunggren (1943)
pour la branche impaire `p ≥ 5` :

1. `no_sq_sigma_prime_pow_even_of_prime_ge_five` : pour tout premier `p ≥ 5` et tout entier
   impair `k ≥ 3`, l'équation `σ 1 (p ^ (k - 1)) = x ^ 2` n'a aucune solution entière ;
2. `no_odd_perfect_alpha_ge_five_squarefree_one` (`GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt`)
   et décharge par `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` ;
3. `dris_two_thirds_bound` (`GoalDrisTwoThirdsBoundStmt`) via le pont exact
   `dris_two_thirds_of_no_sf_one`, et décharge par `instance : GoalDrisTwoThirdsBound`.

## Méthode de preuve

L'équation `σ 1 (p ^ (k - 1)) = x ^ 2` (`k = 2 * r + 1`, `1 ≤ r`) s'écrit comme l'équation de
Pell généralisée `1 + (p - 1) * x ^ 2 = p * (p ^ r) ^ 2`.
- **Bloc A** : par descente de Vieta sur `ℤ`, toute solution entière positive de
  `1 + (p - 1) * X ^ 2 = p * Z ^ 2` appartient à l'orbite `pellPair p n` engendrée à partir
  de `(1, 1)` par l'unité fondamentale `(2 * p - 1) + 2 * √(p * (p - 1))`.
- **Bloc B** : la représentation binomiale dans `ℝ`
  `pellZ p n * √p ± pellX p n * √(p - 1) = (√p ± √(p - 1)) ^ (2 * n + 1)` donne une formule
  close sur `ℕ` et la propriété de divisibilité forte
  `2 * a + 1 ∣ 2 * n + 1 → pellZ p a ∣ pellZ p n`.
- **Bloc C** : comme `p ∣ p ^ r = pellZ p n`, on obtient `p ∣ 2 * n + 1`, donc
  `pellZ p ((p - 1) / 2) ∣ p ^ r`. Or `p < pellZ p ((p - 1) / 2)` tandis que, grâce à
  `p ∣ p.choose 3` (valide pour `5 ≤ p`), `p ^ 2 ∤ pellZ p ((p - 1) / 2)` : contradiction.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc A — Suite de Pell et descente de Vieta (`ℕ` / `ℤ`) -/

private def pellPair (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let (z, x) := pellPair p n
    ((2 * p - 1) * z + 2 * (p - 1) * x, 2 * p * z + (2 * p - 1) * x)

private abbrev pellZ (p n : ℕ) : ℕ := (pellPair p n).1

private abbrev pellX (p n : ℕ) : ℕ := (pellPair p n).2

private theorem vieta_descent_int {q z x : ℤ} (hq2 : 2 ≤ q) (hz2 : 2 ≤ z) (hx0 : 0 ≤ x)
    (hEq : 1 + (q - 1) * x ^ 2 = q * z ^ 2) :
    let z' := (2 * q - 1) * z - 2 * (q - 1) * x
    let x' := (2 * q - 1) * x - 2 * q * z
    1 ≤ z' ∧ z' < z ∧ 1 ≤ x' ∧
      1 + (q - 1) * x' ^ 2 = q * z' ^ 2 ∧
      z = (2 * q - 1) * z' + 2 * (q - 1) * x' ∧
      x = 2 * q * z' + (2 * q - 1) * x' := by
  have hPell : q * z ^ 2 - (q - 1) * x ^ 2 = 1 := by linarith
  have hzx : z < x := by
    have hdiff : (q - 1) * (x ^ 2 - z ^ 2) = z ^ 2 - 1 := by
      have htmp :
          (q - 1) * (x ^ 2 - z ^ 2) = (1 + (q - 1) * x ^ 2 - q * z ^ 2) + (z ^ 2 - 1) := by
        ring
      rw [hEq, sub_self, zero_add] at htmp
      exact htmp
    have hz2_ge4 : 4 ≤ z ^ 2 := by
      have hmul : (2 : ℤ) * 2 ≤ z * z := mul_le_mul hz2 hz2 (by decide) (by omega)
      rw [sq]
      omega
    have hpos : 0 < (q - 1) * (x ^ 2 - z ^ 2) := by omega
    by_contra hle
    have hxz : x ≤ z := by omega
    have hsq_le : x ^ 2 ≤ z ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hxz hxz hx0 (by omega)
    have hnonpos : (q - 1) * (x ^ 2 - z ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  intro z' x'
  have hPell' : 1 + (q - 1) * x' ^ 2 = q * z' ^ 2 := by
    have hid : q * z' ^ 2 - (q - 1) * x' ^ 2 = q * z ^ 2 - (q - 1) * x ^ 2 := by
      dsimp only [z', x']
      ring
    linarith
  have hz_inv : z = (2 * q - 1) * z' + 2 * (q - 1) * x' := by
    dsimp only [z', x']
    ring
  have hx_inv : x = 2 * q * z' + (2 * q - 1) * x' := by
    dsimp only [z', x']
    ring
  have hz'_lt : z' < z := by
    have hsub : z - z' = 2 * (q - 1) * (x - z) := by
      dsimp only [z']
      ring
    have hpos : 0 < 2 * (q - 1) * (x - z) :=
      mul_pos (mul_pos (by decide) (by omega)) (by omega)
    omega
  have hz'_ge1 : 1 ≤ z' := by
    have hsq_diff :
        ((2 * q - 1) * z) ^ 2 - (2 * (q - 1) * x) ^ 2 =
          z ^ 2 + 4 * (q - 1) * (q * z ^ 2 - (q - 1) * x ^ 2) := by
      ring
    rw [hPell, mul_one] at hsq_diff
    have hpos : 0 < z ^ 2 + 4 * (q - 1) := by
      have : 0 ≤ z ^ 2 := sq_nonneg z
      omega
    have hlt_sq : (2 * (q - 1) * x) ^ 2 < ((2 * q - 1) * z) ^ 2 := by linarith
    by_contra hle
    have hle' : (2 * q - 1) * z ≤ 2 * (q - 1) * x := by
      dsimp only [z'] at hle
      omega
    have hnonneg : 0 ≤ (2 * q - 1) * z := mul_nonneg (by omega) (by omega)
    have hsq_le : ((2 * q - 1) * z) ^ 2 ≤ (2 * (q - 1) * x) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hle' hle' hnonneg (le_trans hnonneg hle')
    omega
  have hx'_ge1 : 1 ≤ x' := by
    by_contra hle
    let y' : ℤ := -x'
    have hy'0 : 0 ≤ y' := by
      dsimp only [y']
      omega
    have hEqY : 1 + (q - 1) * y' ^ 2 = q * z' ^ 2 := by
      have hsq : y' ^ 2 = x' ^ 2 := by
        dsimp only [y']
        ring
      rw [hsq]
      exact hPell'
    have hdiff' : (q - 1) * (y' ^ 2 - z' ^ 2) = z' ^ 2 - 1 := by
      have htmp :
          (q - 1) * (y' ^ 2 - z' ^ 2) = (1 + (q - 1) * y' ^ 2 - q * z' ^ 2) + (z' ^ 2 - 1) := by
        ring
      rw [hEqY, sub_self, zero_add] at htmp
      exact htmp
    have hz'2_ge1 : 1 ≤ z' ^ 2 := by
      have hmul : (1 : ℤ) * 1 ≤ z' * z' := mul_le_mul hz'_ge1 hz'_ge1 (by decide) (by omega)
      rw [sq]
      omega
    have hnonneg : 0 ≤ (q - 1) * (y' ^ 2 - z' ^ 2) := by omega
    have hz'_le_y' : z' ≤ y' := by
      by_contra hlt
      have hyz : y' < z' := by omega
      have hsq_lt : y' ^ 2 < z' ^ 2 := by
        rw [sq, sq]
        exact mul_lt_mul' hyz.le hyz hy'0 (by omega)
      have hneg : (q - 1) * (y' ^ 2 - z' ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    have hz_eq : z = z' - 2 * (q - 1) * (y' - z') := by
      rw [hz_inv]
      dsimp only [y']
      ring
    have hsub_nonneg : 0 ≤ 2 * (q - 1) * (y' - z') :=
      mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega)
    omega
  exact ⟨hz'_ge1, hz'_lt, hx'_ge1, hPell', hz_inv, hx_inv⟩

private theorem exists_pellPair_of_eq {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ Z X : ℕ, 1 + (p - 1) * X ^ 2 = p * Z ^ 2 → ∃ n : ℕ, Z = pellZ p n ∧ X = pellX p n := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro X hEq
    by_cases hZ0 : Z = 0
    · rw [hZ0] at hEq
      omega
    · by_cases hZ1 : Z = 1
      · subst hZ1
        have hX2 : (p - 1) * X ^ 2 = (p - 1) * 1 := by omega
        have hXsq : X ^ 2 = 1 := Nat.mul_left_cancel (by omega : 0 < p - 1) hX2
        have hX1 : X = 1 := by
          rw [sq] at hXsq
          exact Nat.eq_one_of_mul_eq_one_right hXsq
        exact ⟨0, rfl, hX1⟩
      · have hZ2 : 2 ≤ Z := by omega
        have hp1_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have h2p1_cast : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hEqZ : 1 + ((p : ℤ) - 1) * (X : ℤ) ^ 2 = (p : ℤ) * (Z : ℤ) ^ 2 := by
          have hcast : ((1 + (p - 1) * X ^ 2 : ℕ) : ℤ) = ((p * Z ^ 2 : ℕ) : ℤ) :=
            congrArg Nat.cast hEq
          push_cast [hp1_cast] at hcast
          exact hcast
        obtain ⟨hz'_ge1, hz'_lt, hx'_ge1, hPell', hz_inv, hx_inv⟩ :=
          vieta_descent_int (by omega : (2 : ℤ) ≤ (p : ℤ)) (by omega : (2 : ℤ) ≤ (Z : ℤ))
            (Int.natCast_nonneg X) hEqZ
        set z' : ℤ := (2 * (p : ℤ) - 1) * (Z : ℤ) - 2 * ((p : ℤ) - 1) * (X : ℤ)
        set x' : ℤ := (2 * (p : ℤ) - 1) * (X : ℤ) - 2 * (p : ℤ) * (Z : ℤ)
        set Z' : ℕ := z'.toNat
        set X' : ℕ := x'.toNat
        have hZ'_cast : (Z' : ℤ) = z' := Int.toNat_of_nonneg (by omega)
        have hX'_cast : (X' : ℤ) = x' := Int.toNat_of_nonneg (by omega)
        have hZ'_lt : Z' < Z := by omega
        have hEq' : 1 + (p - 1) * X' ^ 2 = p * Z' ^ 2 := by
          have hcast : ((1 + (p - 1) * X' ^ 2 : ℕ) : ℤ) = ((p * Z' ^ 2 : ℕ) : ℤ) := by
            push_cast [hp1_cast]
            rw [hZ'_cast, hX'_cast]
            exact hPell'
          exact Int.ofNat.inj hcast
        obtain ⟨n, hZ'_eq, hX'_eq⟩ := ih Z' hZ'_lt X' hEq'
        refine ⟨n + 1, ?_, ?_⟩
        · have hcast : (Z : ℤ) = (pellZ p (n + 1) : ℤ) := by
            change (Z : ℤ) = (((2 * p - 1) * pellZ p n + 2 * (p - 1) * pellX p n : ℕ) : ℤ)
            rw [← hZ'_eq, ← hX'_eq]
            push_cast [hp1_cast, h2p1_cast]
            rw [hZ'_cast, hX'_cast]
            exact hz_inv
          exact Int.ofNat.inj hcast
        · have hcast : (X : ℤ) = (pellX p (n + 1) : ℤ) := by
            change (X : ℤ) = ((2 * p * pellZ p n + (2 * p - 1) * pellX p n : ℕ) : ℤ)
            rw [← hZ'_eq, ← hX'_eq]
            push_cast [h2p1_cast]
            rw [hZ'_cast, hX'_cast]
            exact hx_inv
          exact Int.ofNat.inj hcast

/-! ### Bloc B — Identité binomiale impaire et représentation dans `ℝ` -/

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private theorem add_pow_add_sub_pow_odd {R : Type*} [CommRing R] (A B : R) (b : ℕ) :
    (A + B) ^ (2 * b + 1) + (A - B) ^ (2 * b + 1) =
      2 * ∑ i ∈ Finset.range (b + 1),
        ((2 * b + 1).choose (2 * i + 1) : R) * A ^ (2 * i + 1) * B ^ (2 * (b - i)) := by
  rw [sub_eq_add_neg, add_pow, add_pow, ← Finset.sum_add_distrib]
  have hrange : 2 * b + 1 + 1 = 2 * (b + 1) := by omega
  rw [hrange, sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have heven : 2 * b + 1 - 2 * i = 2 * (b - i) + 1 := by omega
  have hodd : 2 * b + 1 - (2 * i + 1) = 2 * (b - i) := by omega
  have hneg_even : (-B) ^ (2 * (b - i)) = B ^ (2 * (b - i)) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hneg_odd : (-B) ^ (2 * (b - i) + 1) = -(B ^ (2 * (b - i) + 1)) := by
    rw [pow_succ, pow_succ, hneg_even]
    ring
  rw [heven, hodd, hneg_odd, hneg_even]
  ring

private theorem pellPair_real_pow {p : ℕ} (hp2 : 2 ≤ p) (n : ℕ) :
    (pellZ p n : ℝ) * Real.sqrt p + (pellX p n : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) =
        (Real.sqrt p + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * n + 1) ∧
      (pellZ p n : ℝ) * Real.sqrt p - (pellX p n : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) =
        (Real.sqrt p - Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * n + 1) := by
  set α : ℝ := Real.sqrt p
  set β : ℝ := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hα2 : α ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hβ2 : β ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (p - 1))
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h2p1 : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hsq_add : (α + β) ^ 2 = (2 * (p : ℝ) - 1) + 2 * α * β := by
    calc
      (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β := by ring
      _ = (p : ℝ) + ((p : ℝ) - 1) + 2 * α * β := by rw [hα2, hβ2, hp1]
      _ = (2 * (p : ℝ) - 1) + 2 * α * β := by ring
  have hsq_sub : (α - β) ^ 2 = (2 * (p : ℝ) - 1) - 2 * α * β := by
    calc
      (α - β) ^ 2 = α ^ 2 + β ^ 2 - 2 * α * β := by ring
      _ = (p : ℝ) + ((p : ℝ) - 1) - 2 * α * β := by rw [hα2, hβ2, hp1]
      _ = (2 * (p : ℝ) - 1) - 2 * α * β := by ring
  induction n with
  | zero =>
    constructor <;>
      simp only [pellZ, pellX, pellPair, Nat.cast_one, one_mul, mul_zero, zero_add, pow_one]
  | succ n ih =>
    have hexp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have hz_step :
        (pellZ p (n + 1) : ℝ) =
          (2 * (p : ℝ) - 1) * (pellZ p n : ℝ) + 2 * ((p : ℝ) - 1) * (pellX p n : ℝ) := by
      change (((2 * p - 1) * pellZ p n + 2 * (p - 1) * pellX p n : ℕ) : ℝ) = _
      push_cast [hp1, h2p1]
      rfl
    have hx_step :
        (pellX p (n + 1) : ℝ) =
          2 * (p : ℝ) * (pellZ p n : ℝ) + (2 * (p : ℝ) - 1) * (pellX p n : ℝ) := by
      change ((2 * p * pellZ p n + (2 * p - 1) * pellX p n : ℕ) : ℝ) = _
      push_cast [h2p1]
      rfl
    rw [hexp, pow_add (α + β), pow_add (α - β), ← ih.1, ← ih.2, hsq_add, hsq_sub]
    constructor
    · calc
        (pellZ p (n + 1) : ℝ) * α + (pellX p (n + 1) : ℝ) * β
          = ((2 * (p : ℝ) - 1) * (pellZ p n : ℝ) + 2 * ((p : ℝ) - 1) * (pellX p n : ℝ)) * α +
              (2 * (p : ℝ) * (pellZ p n : ℝ) + (2 * (p : ℝ) - 1) * (pellX p n : ℝ)) * β := by
            rw [hz_step, hx_step]
        _ = ((2 * (p : ℝ) - 1) * (pellZ p n : ℝ) + 2 * β ^ 2 * (pellX p n : ℝ)) * α +
              (2 * α ^ 2 * (pellZ p n : ℝ) + (2 * (p : ℝ) - 1) * (pellX p n : ℝ)) * β := by
            rw [hα2, hβ2, hp1]
        _ = ((pellZ p n : ℝ) * α + (pellX p n : ℝ) * β) * ((2 * (p : ℝ) - 1) + 2 * α * β) := by
            ring
    · calc
        (pellZ p (n + 1) : ℝ) * α - (pellX p (n + 1) : ℝ) * β
          = ((2 * (p : ℝ) - 1) * (pellZ p n : ℝ) + 2 * ((p : ℝ) - 1) * (pellX p n : ℝ)) * α -
              (2 * (p : ℝ) * (pellZ p n : ℝ) + (2 * (p : ℝ) - 1) * (pellX p n : ℝ)) * β := by
            rw [hz_step, hx_step]
        _ = ((2 * (p : ℝ) - 1) * (pellZ p n : ℝ) + 2 * β ^ 2 * (pellX p n : ℝ)) * α -
              (2 * α ^ 2 * (pellZ p n : ℝ) + (2 * (p : ℝ) - 1) * (pellX p n : ℝ)) * β := by
            rw [hα2, hβ2, hp1]
        _ = ((pellZ p n : ℝ) * α - (pellX p n : ℝ) * β) * ((2 * (p : ℝ) - 1) - 2 * α * β) := by
            ring

private theorem pellZ_mul_odd_eq_sum {p a b n : ℕ} (hp2 : 2 ≤ p)
    (hn : 2 * n + 1 = (2 * a + 1) * (2 * b + 1)) :
    pellZ p n =
      ∑ i ∈ Finset.range (b + 1),
        (2 * b + 1).choose (2 * i + 1) * (pellZ p a) ^ (2 * i + 1) * p ^ i *
          (pellX p a) ^ (2 * (b - i)) * (p - 1) ^ (b - i) := by
  set α : ℝ := Real.sqrt p
  set β : ℝ := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hα2 : α ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hβ2 : β ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (p - 1))
  set A : ℝ := (pellZ p a : ℝ) * α
  set B : ℝ := (pellX p a : ℝ) * β
  have hadd_pow : (A + B) ^ (2 * b + 1) = (pellZ p n : ℝ) * α + (pellX p n : ℝ) * β := by
    rw [(pellPair_real_pow hp2 a).1, ← pow_mul, ← hn, (pellPair_real_pow hp2 n).1]
  have hsub_pow : (A - B) ^ (2 * b + 1) = (pellZ p n : ℝ) * α - (pellX p n : ℝ) * β := by
    rw [(pellPair_real_pow hp2 a).2, ← pow_mul, ← hn, (pellPair_real_pow hp2 n).2]
  have hLHS : (A + B) ^ (2 * b + 1) + (A - B) ^ (2 * b + 1) = 2 * (pellZ p n : ℝ) * α := by
    rw [hadd_pow, hsub_pow]
    ring
  have hRHS := add_pow_add_sub_pow_odd A B b
  set S : ℕ :=
    ∑ i ∈ Finset.range (b + 1),
      (2 * b + 1).choose (2 * i + 1) * (pellZ p a) ^ (2 * i + 1) * p ^ i *
        (pellX p a) ^ (2 * (b - i)) * (p - 1) ^ (b - i)
  have hsum_eq :
      ∑ i ∈ Finset.range (b + 1),
        ((2 * b + 1).choose (2 * i + 1) : ℝ) * A ^ (2 * i + 1) * B ^ (2 * (b - i)) =
      (S : ℝ) * α := by
    dsimp only [S]
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [A, B]
    rw [mul_pow, mul_pow]
    have hα_pow : α ^ (2 * i + 1) = (p : ℝ) ^ i * α := by
      rw [pow_succ, pow_mul, hα2]
    have hβ_pow : β ^ (2 * (b - i)) = ((p - 1 : ℕ) : ℝ) ^ (b - i) := by
      rw [pow_mul, hβ2]
    rw [hα_pow, hβ_pow]
    push_cast
    ring
  have h2α : (2 : ℝ) * α ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hreal : (pellZ p n : ℝ) * (2 * α) = (S : ℝ) * (2 * α) := by
    calc
      (pellZ p n : ℝ) * (2 * α) = 2 * (pellZ p n : ℝ) * α := by ring
      _ = (A + B) ^ (2 * b + 1) + (A - B) ^ (2 * b + 1) := hLHS.symm
      _ = 2 * ((S : ℝ) * α) := by rw [hRHS, hsum_eq]
      _ = (S : ℝ) * (2 * α) := by ring
  exact Nat.cast_injective (mul_right_cancel₀ h2α hreal)

private theorem pellZ_eq_sum {p : ℕ} (hp2 : 2 ≤ p) (n : ℕ) :
    pellZ p n =
      ∑ i ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * i + 1) * p ^ i * (p - 1) ^ (n - i) := by
  have hn : 2 * n + 1 = (2 * 0 + 1) * (2 * n + 1) := by ring
  rw [pellZ_mul_odd_eq_sum hp2 hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (2 * n + 1).choose (2 * i + 1) * 1 ^ (2 * i + 1) * p ^ i * 1 ^ (2 * (n - i)) *
    (p - 1) ^ (n - i) = _
  rw [one_pow, one_pow, mul_one, mul_one]

private theorem pellZ_dvd_of_odd_dvd {p a n : ℕ} (hp2 : 2 ≤ p)
    (hdvd : 2 * a + 1 ∣ 2 * n + 1) : pellZ p a ∣ pellZ p n := by
  rcases hdvd with ⟨m, hm⟩
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have h0 : m % 2 = 0 := by omega
    have hmul0 : ((2 * a + 1) * m) % 2 = 0 := by
      rw [Nat.mul_mod, h0, mul_zero]
      rfl
    omega
  set b : ℕ := m / 2
  have hn : 2 * n + 1 = (2 * a + 1) * (2 * b + 1) := by
    have : 2 * b + 1 = m := by omega
    rw [this, hm]
  rw [pellZ_mul_odd_eq_sum hp2 hn]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hpow : pellZ p a ∣ (pellZ p a) ^ (2 * i + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _) _

/-! ### Bloc C — Obstruction `p`-adique sur `p.choose 3` et fermeture -/

private theorem coprime_prime_pred {p : ℕ} (hp : p.Prime) : Nat.Coprime p (p - 1) := by
  refine Nat.coprime_of_dvd fun q hq hqp hqp1 ↦ ?_
  have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [← h1] at hqp
  exact hq.not_dvd_one ((Nat.dvd_add_right hqp1).mp hqp)

private theorem prime_dvd_pellZ_imp_dvd_two_mul_add_one {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ pellZ p n) : p ∣ 2 * n + 1 := by
  rw [pellZ_eq_sum hp.two_le n, Finset.sum_range_succ'] at hdvd
  have htail :
      p ∣ ∑ i ∈ Finset.range n,
        (2 * n + 1).choose (2 * (i + 1) + 1) * p ^ (i + 1) * (p - 1) ^ (n - (i + 1)) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  have h0 : p ∣ (2 * n + 1).choose (2 * 0 + 1) * p ^ 0 * (p - 1) ^ (n - 0) :=
    (Nat.dvd_add_right htail).mp hdvd
  rw [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at h0
  exact ((coprime_prime_pred hp).pow_right n).dvd_of_dvd_mul_right h0

private theorem not_prime_sq_dvd_pellZ_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (p ^ 2 ∣ pellZ p ((p - 1) / 2)) := by
  intro hdvd
  set a : ℕ := (p - 1) / 2
  have hp_odd : p % 2 = 1 := by
    have h2 := hp.eq_two_or_odd
    omega
  have h2a : 2 * a + 1 = p := by omega
  rw [pellZ_eq_sum hp.two_le a] at hdvd
  simp_rw [h2a] at hdvd
  rw [Finset.sum_range_succ'] at hdvd
  have htail :
      p ^ 2 ∣ ∑ i ∈ Finset.range a,
        p.choose (2 * (i + 1) + 1) * p ^ (i + 1) * (p - 1) ^ (a - (i + 1)) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    cases i with
    | zero =>
      rw [pow_one]
      have hch : p ∣ p.choose 3 := hp.dvd_choose_self (by decide) (by omega)
      have hmul : p * p ∣ p.choose 3 * p := mul_dvd_mul_right hch p
      rw [← sq] at hmul
      exact dvd_mul_of_dvd_left hmul _
    | succ j =>
      have hpow : p ^ 2 ∣ p ^ (j + 1 + 1) := pow_dvd_pow p (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  have h0 : p ^ 2 ∣ p.choose (2 * 0 + 1) * p ^ 0 * (p - 1) ^ (a - 0) :=
    (Nat.dvd_add_right htail).mp hdvd
  rw [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero, sq] at h0
  have hdvd_pow : p ∣ (p - 1) ^ a := (mul_dvd_mul_iff_left hp.ne_zero).mp h0
  have hdvd_pred : p ∣ p - 1 := hp.dvd_of_dvd_pow hdvd_pow
  have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd_pred
  omega

private theorem prime_lt_pellZ_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p < pellZ p ((p - 1) / 2) := by
  set a : ℕ := (p - 1) / 2
  have hp_odd : p % 2 = 1 := by
    have h2 := hp.eq_two_or_odd
    omega
  have h2a : 2 * a + 1 = p := by omega
  have ha1 : 1 ≤ a := by omega
  rw [pellZ_eq_sum hp.two_le a]
  simp_rw [h2a]
  rw [Finset.sum_range_succ', mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one,
    Nat.sub_zero]
  have hpow_gt : 1 < (p - 1) ^ a := one_lt_pow₀ (by omega : 1 < p - 1) (by omega : a ≠ 0)
  have hmul : p < p * (p - 1) ^ a := lt_mul_of_one_lt_right hp.pos hpow_gt
  omega

/-- **[Théorème de Ljunggren (1943), branche impaire `p ≥ 5`]** :
Pour tout nombre premier `p ≥ 5` et tout entier impair `k ≥ 3`, l'équation de Nagell–Ljunggren
`σ 1 (p ^ (k - 1)) = x ^ 2` (soit `(p ^ k - 1) / (p - 1) = x ^ 2`) n'a aucune solution entière. -/
theorem no_sq_sigma_prime_pow_even_of_prime_ge_five {p k x : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hx : σ 1 (p ^ (k - 1)) = x ^ 2) : False := by
  rcases hk_odd with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by omega
  have hPell : 1 + (p - 1) * x ^ 2 = p * (p ^ r) ^ 2 := by
    have h1 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ (k - 1 + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
    have hsub : k - 1 + 1 = 2 * r + 1 := by omega
    rw [hx, hsub, pow_succ' p (2 * r), mul_comm 2 r, pow_mul] at h1
    exact h1
  obtain ⟨n, hZ, _⟩ := exists_pellPair_of_eq hp.two_le (p ^ r) x hPell
  have hp_dvd_Z : p ∣ pellZ p n := by
    rw [← hZ]
    exact dvd_pow_self p (by omega)
  have hp_dvd_odd : p ∣ 2 * n + 1 := prime_dvd_pellZ_imp_dvd_two_mul_add_one hp hp_dvd_Z
  have hp_odd : p % 2 = 1 := by
    have h2 := hp.eq_two_or_odd
    omega
  have h2a : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hZ_half_dvd : pellZ p ((p - 1) / 2) ∣ p ^ r := by
    rw [hZ]
    refine pellZ_dvd_of_odd_dvd hp.two_le ?_
    rwa [h2a]
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp hZ_half_dvd
  have hgt : p < p ^ t := by
    rw [← ht]
    exact prime_lt_pellZ_half hp hp5
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [pow_zero] at hgt
      omega
    · rw [pow_one] at hgt
      omega
  have hp2_dvd : p ^ 2 ∣ pellZ p ((p - 1) / 2) := by
    rw [ht]
    exact pow_dvd_pow p ht2
  exact not_prime_sq_dvd_pellZ_half hp hp5 hp2_dvd

/-- **[Théorème de Ljunggren (1943), branche `q = 3`]** :
Les seules solutions entières de `σ 1 (3 ^ (2 * e)) = y ^ 2` sont `(e, y) = (0, 1)` (`1 = 1 ^ 2`)
et `(e, y) = (2, 11)` (`σ 1 (3 ^ 4) = 121 = 11 ^ 2`). -/
theorem sq_sigma_three_pow_even_iff {e y : ℕ} :
    σ 1 (3 ^ (2 * e)) = y ^ 2 ↔ (e = 0 ∧ y = 1) ∨ (e = 2 ∧ y = 11) := by
  constructor
  · intro hy
    by_cases he0 : e = 0
    · subst he0
      rw [mul_zero, sigma_one_prime_pow Nat.prime_three] at hy
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hy
      have hy1 : y = 1 := by
        rw [sq] at hy
        exact Nat.eq_one_of_mul_eq_one_right hy.symm
      exact Or.inl ⟨rfl, hy1⟩
    · right
      have he1 : 1 ≤ e := by omega
      have hPell : 1 + (3 - 1) * y ^ 2 = 3 * (3 ^ e) ^ 2 := by
        have h1 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
        rw [hy, pow_succ' 3 (2 * e), mul_comm 2 e, pow_mul] at h1
        exact h1
      obtain ⟨n, hZ, hX⟩ := exists_pellPair_of_eq (by decide : 2 ≤ 3) (3 ^ e) y hPell
      have h3_dvd_Z : 3 ∣ pellZ 3 n := by
        rw [← hZ]
        exact dvd_pow_self 3 (by omega)
      have h3_dvd_odd : 3 ∣ 2 * n + 1 :=
        prime_dvd_pellZ_imp_dvd_two_mul_add_one Nat.prime_three h3_dvd_Z
      rcases h3_dvd_odd with ⟨m, hm⟩
      have hm_odd : m % 2 = 1 := by omega
      by_cases hm1 : m = 1
      · have hn1 : n = 1 := by omega
        subst hn1
        have hZ1 : pellZ 3 1 = 3 ^ 2 := by decide
        rw [hZ1] at hZ
        have he2 : e = 2 := Nat.pow_right_injective (by decide : 1 < 3) hZ
        have hy11 : y = 11 := by
          rw [hX]
          decide
        exact ⟨he2, hy11⟩
      · exfalso
        obtain ⟨r, hr_prime, hr_dvd_m⟩ := Nat.exists_prime_and_dvd hm1
        have hr_odd : r % 2 = 1 := by
          rcases hr_prime.eq_two_or_odd with rfl | hodd
          · rcases hr_dvd_m with ⟨k, rfl⟩
            omega
          · exact hodd
        have hr3 : 3 ≤ r := by
          have := hr_prime.two_le
          omega
        by_cases hr_eq3 : r = 3
        · subst hr_eq3
          have h9_dvd : 2 * 4 + 1 ∣ 2 * n + 1 := by
            rcases hr_dvd_m with ⟨k, rfl⟩
            exact ⟨k, by omega⟩
          have hZ4_dvd : pellZ 3 4 ∣ 3 ^ e := by
            rw [hZ]
            exact pellZ_dvd_of_odd_dvd (by decide) h9_dvd
          obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hZ4_dvd
          have hZ4_val : pellZ 3 4 = 8721 := by decide
          rw [hZ4_val] at ht
          by_cases ht8 : t ≤ 8
          · have hle : 3 ^ t ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) ht8
            have h38 : 3 ^ 8 = 6561 := by decide
            omega
          · have ht9 : 9 ≤ t := by omega
            have hge : 3 ^ 9 ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht9
            have h39 : 3 ^ 9 = 19683 := by decide
            omega
        · have hr5 : 5 ≤ r := by omega
          set a : ℕ := (r - 1) / 2
          have h2a : 2 * a + 1 = r := by omega
          have hZa_dvd : pellZ 3 a ∣ 3 ^ e := by
            rw [hZ]
            refine pellZ_dvd_of_odd_dvd (by decide) ?_
            rw [h2a]
            exact dvd_trans hr_dvd_m ⟨3, by rw [hm, mul_comm]⟩
          have hZa_gt1 : 1 < pellZ 3 a := by
            rw [pellZ_eq_sum (by decide : 2 ≤ 3) a, Finset.sum_range_succ', mul_zero, zero_add,
              Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero]
            have hpow : 1 ≤ (3 - 1) ^ a := Nat.one_le_pow a (3 - 1) (by decide)
            have hmul : 2 * a + 1 ≤ (2 * a + 1) * (3 - 1) ^ a := Nat.le_mul_of_pos_right _ hpow
            omega
          obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hZa_dvd
          have ht1 : 1 ≤ t := by
            by_contra h
            have h0 : t = 0 := by omega
            rw [h0, pow_zero] at ht
            omega
          have h3_dvd_Za : 3 ∣ pellZ 3 a := by
            rw [ht]
            exact dvd_pow_self 3 (by omega)
          have h3_dvd_r : 3 ∣ r := by
            rw [← h2a]
            exact prime_dvd_pellZ_imp_dvd_two_mul_add_one Nat.prime_three h3_dvd_Za
          have hr3_eq : r = 3 :=
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_prime).mp h3_dvd_r).symm
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [mul_zero, sigma_one_prime_pow Nat.prime_three]
      decide
    · rw [sigma_one_prime_pow Nat.prime_three]
      decide

/-- **[Axe 1 — Fermeture inconditionnelle du régime `s = 1`, `α ≥ 5`]** :
Aucun nombre parfait impair ne vérifie simultanément `5 ≤ P.α` et `P.s = 1`. -/
theorem no_odd_perfect_alpha_ge_five_squarefree_one :
    GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt := by
  intro n P hα5 hs1
  obtain ⟨hk_odd, x, _, hx, _, _⟩ := squarefree_one_two_squares n P hs1
  have hp5 : 5 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h4 := P.hp4
    omega
  have hk3 : 3 ≤ (P.α + 1) / 2 := by omega
  exact no_sq_sigma_prime_pow_even_of_prime_ge_five P.hp_prime hp5 hk_odd hk3 hx

instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne :=
  ⟨no_odd_perfect_alpha_ge_five_squarefree_one⟩

/-- **[Axe 2 — Borne complète de Dris (`3 * p ^ α < 2 * m ^ 2`), inconditionnelle]** :
Décharge `GoalDrisTwoThirdsBoundStmt` par le pont exact `dris_two_thirds_of_no_sf_one`. -/
theorem dris_two_thirds_bound : GoalDrisTwoThirdsBoundStmt :=
  dris_two_thirds_of_no_sf_one no_odd_perfect_alpha_ge_five_squarefree_one

instance : GoalDrisTwoThirdsBound := ⟨dris_two_thirds_bound⟩

end Strategy.Proofs
