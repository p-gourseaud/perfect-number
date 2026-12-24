module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.LinearForms2Log.ComplexTwoLog
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockBProductMiracleAndVoletA

/-!
# Complete $3$-adic Skolem Solution of Pell-7 (`t ∈ {1, 3, 7, 9}`) and New Dris / Lock B Closures

## Contents

1. **Part 1 — Complete Elementary $3$-adic Skolem Solution of Pell Tower `q = 7`** (100% pure `ℤ`/`ℕ`,
   zero global `CommRing` instance [`IMP-06`]):
   - `structure EisInt` with explicit arithmetic (`add`, `mul`, `conj`, `norm`, `pow`,
     `pi = ⟨3, 1⟩`, `omega = ⟨0, 1⟩`, `pi = omega * (1 + 3 * omega ^ 2)`).
   - `eisenstein_norm_pow_seven_classification`: elementary induction classifying all `z : EisInt`
     with `z.norm = 7 ^ m` and `¬ (7 ∣ z.a ∧ 7 ∣ z.b)`.
   - **`ramanujan_nagell_pell7_t1_complete`**:
     `∀ x b : ℕ, x ^ 2 + 3 = 4 * 7 ^ b ↔ (x = 1 ∧ b = 0) ∨ (x = 5 ∧ b = 1) ∨ (x = 37 ∧ b = 3)`.
   - **`ramanujan_nagell_pell7_t3_complete`**:
     `∀ x b : ℕ, x ^ 2 + 3 = 12 * 7 ^ b ↔ (x = 3 ∧ b = 0) ∨ (x = 9 ∧ b = 1)`.
   - **`pell_tower_q7_no_odd_prime_t_in_1_3_7_9`**:
     `∀ r b t : ℕ, r.Prime → Odd r → t ∈ ({1, 3, 7, 9} : Finset ℕ) → (2 * r + 1) ^ 2 + 3 ≠ 4 * t * 7 ^ b`.
2. **Part 2 — New Dris & Lock B Closures (`EffectiveABC` at `ε = 1 / 96` + pure `ℕ`)**:
   - `euler_eq_v_upper_of_effective_abc_96`: `(4 * P.v) ^ 97 < K (1 / 96) ^ 96 * P.p ^ (P.α + 98)`.
   - **`alpha_ge_nine_mod3_eq2_bounded_of_effective_abc`**: unified closure of `9 ≤ α ∧ p % 3 = 2 ∧ m < p ^ α`
     via `p ^ α < 32 * v ^ 8` (`P.p ^ (89 * P.α - 784) < K (1 / 96) ^ 768` and `n < K (1 / 96) ^ 2304`).
   - `resLockBAlpha5_v2_preimage_abc_96` and
     **`resLockBAlpha5_mod3_eq2_card3_bounded_of_effective_abc`**: eliminates `|S_p| = 3`
     (partition `(2, 2, 1)`) in `ResLockBAlpha5 ∧ P.p % 3 = 2` under `EffectiveABC` alone
     (`P.p ^ 559 < K (1 / 96) ^ 76416`, `n < K (1 / 96) ^ 2051`, upgrading `|S_p|` to `4 ≤ |S_p| ≤ 5`).
   - **`resLockBAlpha5_gcd15_eq1_card5_unconditional`**: pure `ℕ` (zero *abc*),
     `P.p % 3 = 2 → ¬ (5 ∣ P.p - 1) → (∀ q ∈ S_p, 3 ≤ e_q ∧ v_p(σ(q^(2e_q))) = 1) ∧ |S_p| = 5`.
3. **Part 3 — Anti-Spoof Filter & Pure-`ℕ` Witnesses** (`descartesSpoof_pell7_and_lockB_filter`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Part 1 — Elementary Eisenstein Integers (`ℤ[ω]`) & $3$-adic Skolem Solution of Pell-7 -/

/-- Eisenstein integer `a + b * ω` (`ω^2 + ω + 1 = 0`). Arithmetic is defined via explicit
functions (no global `CommRing` instance, respecting `IMP-06`). -/
structure EisInt where
  a : ℤ
  b : ℤ

namespace EisInt

@[expose] def zero : EisInt := ⟨0, 0⟩
@[expose] def one : EisInt := ⟨1, 0⟩
@[expose] def omega : EisInt := ⟨0, 1⟩
@[expose] def pi : EisInt := ⟨3, 1⟩
@[expose] def add (x y : EisInt) : EisInt := ⟨x.a + y.a, x.b + y.b⟩
@[expose] def scale (c : ℤ) (x : EisInt) : EisInt := ⟨c * x.a, c * x.b⟩
@[expose] def mul (x y : EisInt) : EisInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
@[expose] def conj (x : EisInt) : EisInt := ⟨x.a - x.b, -x.b⟩
@[expose] def norm (x : EisInt) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

@[expose] def pow (x : EisInt) : ℕ → EisInt
  | 0 => one
  | n + 1 => mul (pow x n) x

@[expose] def sum (s : Finset ℕ) (f : ℕ → EisInt) : EisInt :=
  ⟨∑ i ∈ s, (f i).a, ∑ i ∈ s, (f i).b⟩

theorem ext_eq {x y : EisInt} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨ha, hb⟩

theorem mul_comm_eis (x y : EisInt) : mul x y = mul y x := by
  apply ext_eq <;> dsimp only [mul] <;> ring

theorem mul_assoc_eis (x y z : EisInt) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_eq <;> dsimp only [mul] <;> ring

theorem one_mul_eis (x : EisInt) : mul one x = x := by
  apply ext_eq <;> dsimp only [mul, one] <;> ring

theorem mul_one_eis (x : EisInt) : mul x one = x := by
  apply ext_eq <;> dsimp only [mul, one] <;> ring

theorem pow_one_eis (x : EisInt) : pow x 1 = x := one_mul_eis x

theorem add_zero_eis (x : EisInt) : add x zero = x := by
  apply ext_eq <;> dsimp only [add, zero] <;> ring

theorem add_mul_eis (x y z : EisInt) : mul (add x y) z = add (mul x z) (mul y z) := by
  apply ext_eq <;> dsimp only [mul, add] <;> ring

theorem mul_add_eis (x y z : EisInt) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply ext_eq <;> dsimp only [mul, add] <;> ring

theorem scale_mul_left_eis (c : ℤ) (x y : EisInt) :
    mul (scale c x) y = scale c (mul x y) := by
  apply ext_eq <;> dsimp only [mul, scale] <;> ring

theorem scale_mul_right_eis (c : ℤ) (x y : EisInt) :
    mul x (scale c y) = scale c (mul x y) := by
  apply ext_eq <;> dsimp only [mul, scale] <;> ring

theorem scale_scale_eis (c d : ℤ) (x : EisInt) :
    scale c (scale d x) = scale (c * d) x := by
  apply ext_eq <;> dsimp only [scale] <;> ring

theorem scale_one_eis (x : EisInt) : scale 1 x = x := by
  apply ext_eq <;> dsimp only [scale] <;> ring

theorem norm_mul_eis (x y : EisInt) : (mul x y).norm = x.norm * y.norm := by
  dsimp only [norm, mul]; ring

theorem norm_one_eis : one.norm = 1 := by decide

theorem norm_pi_eis : pi.norm = 7 := by decide

theorem norm_conj_eis (x : EisInt) : (conj x).norm = x.norm := by
  dsimp only [norm, conj]; ring

theorem norm_pow_eis (x : EisInt) (n : ℕ) : (pow x n).norm = x.norm ^ n := by
  induction n with
  | zero => simp [pow, norm_one_eis]
  | succ k ih => rw [pow, norm_mul_eis, ih, pow_succ]

theorem conj_mul_eis (x y : EisInt) : conj (mul x y) = mul (conj x) (conj y) := by
  apply ext_eq <;> dsimp only [conj, mul] <;> ring

theorem conj_scale_eis (c : ℤ) (x : EisInt) : conj (scale c x) = scale c (conj x) := by
  apply ext_eq <;> dsimp only [conj, scale] <;> ring

theorem conj_conj_eis (x : EisInt) : conj (conj x) = x := by
  apply ext_eq <;> dsimp only [conj] <;> ring

theorem conj_pow_eis (x : EisInt) (n : ℕ) : conj (pow x n) = pow (conj x) n := by
  induction n with
  | zero => simp only [pow]; apply ext_eq <;> decide
  | succ k ih => rw [pow, conj_mul_eis, ih, pow]

theorem mul_conj_pi_eis : mul pi (conj pi) = scale 7 one := by
  apply ext_eq <;> decide

theorem pow_add_eis (x : EisInt) (m n : ℕ) : pow x (m + n) = mul (pow x m) (pow x n) := by
  induction n with
  | zero => rw [add_zero, pow, mul_one_eis]
  | succ k ih => rw [← add_assoc, pow, pow, ih, mul_assoc_eis]

theorem pow_mul_eis (x : EisInt) (m n : ℕ) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => rw [mul_zero, pow, pow]
  | succ k ih => rw [Nat.mul_succ, pow_add_eis, ih, pow]

theorem mul_pow_eis (x y : EisInt) (n : ℕ) : pow (mul x y) n = mul (pow x n) (pow y n) := by
  induction n with
  | zero => rw [pow, pow, pow, one_mul_eis]
  | succ k ih =>
    rw [pow, pow, pow, ih]
    rw [mul_assoc_eis, ← mul_assoc_eis (pow y k), mul_comm_eis (pow y k) x, mul_assoc_eis,
      ← mul_assoc_eis]

theorem omega_pow_three_eis : pow omega 3 = one := by
  apply ext_eq <;> decide

theorem omega_pow_mod_three_eis (n : ℕ) : pow omega n = pow omega (n % 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [hdiv, pow_add_eis, pow_mul_eis, omega_pow_three_eis]
  have hone : ∀ k : ℕ, pow one k = one := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [pow, ih, one_mul_eis]
  rw [hone, one_mul_eis]

theorem pi_eq_omega_mul_eta_eis :
    pi = mul omega (add one (scale 3 (pow omega 2))) := by
  apply ext_eq <;> decide

theorem eta_pow_three_eis :
    pow (add one (scale 3 (pow omega 2))) 3 = add one (scale 9 ⟨2, 2⟩) := by
  apply ext_eq <;> decide

theorem mul_sum_eis (u : EisInt) (s : Finset ℕ) (f : ℕ → EisInt) :
    mul u (sum s f) = sum s (fun j ↦ mul u (f j)) := by
  apply ext_eq
  · dsimp only [mul, sum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  · dsimp only [mul, sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]

theorem sum_mul_eis (s : Finset ℕ) (f : ℕ → EisInt) (u : EisInt) :
    mul (sum s f) u = sum s (fun j ↦ mul (f j) u) := by
  rw [mul_comm_eis, mul_sum_eis]
  apply ext_eq <;> dsimp only [sum] <;>
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm_eis]

theorem binomial_eis (c : ℤ) (δ : EisInt) (n : ℕ) :
    pow (add one (scale c δ)) n =
      sum (Finset.range (n + 1)) (fun j ↦ scale ((n.choose j : ℤ) * c ^ j) (pow δ j)) := by
  induction n with
  | zero =>
    apply ext_eq <;> simp [pow, sum, scale, one]
  | succ k ih =>
    rw [pow, ih, mul_add_eis, mul_one_eis, sum_mul_eis]
    apply ext_eq
    · dsimp only [add, sum]
      have hterm : ∀ j : ℕ,
          (mul (scale ((k.choose j : ℤ) * c ^ j) (pow δ j)) (scale c δ)).a =
            (scale ((k.choose j : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).a := by
        intro j
        rw [scale_mul_left_eis, scale_mul_right_eis, scale_scale_eis, ← pow]
        dsimp only [scale]; rw [pow_succ]; ring
      simp_rw [hterm]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ' _ k]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ _ k]
      conv_rhs =>
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
      have h0 : (scale ((k.choose 0 : ℤ) * c ^ 0) (pow δ 0)).a =
          (scale (((k + 1).choose 0 : ℤ) * c ^ 0) (pow δ 0)).a := by
        simp only [Nat.choose_zero_right]
      have htop : (scale ((k.choose k : ℤ) * c ^ (k + 1)) (pow δ (k + 1))).a =
          (scale (((k + 1).choose (k + 1) : ℤ) * c ^ (k + 1)) (pow δ (k + 1))).a := by
        simp only [Nat.choose_self]
      have hmid : (∑ j ∈ Finset.range k, (scale ((k.choose (j + 1) : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).a) +
          (∑ j ∈ Finset.range k, (scale ((k.choose j : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).a) =
          ∑ j ∈ Finset.range k, (scale (((k + 1).choose (j + 1) : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).a := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [scale]
        rw [Nat.choose_succ_succ k j, Nat.cast_add]; ring
      linarith
    · dsimp only [add, sum]
      have hterm : ∀ j : ℕ,
          (mul (scale ((k.choose j : ℤ) * c ^ j) (pow δ j)) (scale c δ)).b =
            (scale ((k.choose j : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).b := by
        intro j
        rw [scale_mul_left_eis, scale_mul_right_eis, scale_scale_eis, ← pow]
        dsimp only [scale]; rw [pow_succ]; ring
      simp_rw [hterm]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ' _ k]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ _ k]
      conv_rhs =>
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
      have h0 : (scale ((k.choose 0 : ℤ) * c ^ 0) (pow δ 0)).b =
          (scale (((k + 1).choose 0 : ℤ) * c ^ 0) (pow δ 0)).b := by
        simp only [Nat.choose_zero_right]
      have htop : (scale ((k.choose k : ℤ) * c ^ (k + 1)) (pow δ (k + 1))).b =
          (scale (((k + 1).choose (k + 1) : ℤ) * c ^ (k + 1)) (pow δ (k + 1))).b := by
        simp only [Nat.choose_self]
      have hmid : (∑ j ∈ Finset.range k, (scale ((k.choose (j + 1) : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).b) +
          (∑ j ∈ Finset.range k, (scale ((k.choose j : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).b) =
          ∑ j ∈ Finset.range k, (scale (((k + 1).choose (j + 1) : ℤ) * c ^ (j + 1)) (pow δ (j + 1))).b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [scale]
        rw [Nat.choose_succ_succ k j, Nat.cast_add]; ring
      linarith

end EisInt

/-- **Classification of Eisenstein Integers of Norm `7 ^ m` Not Divisible by `7`**:
pure `ℤ` induction with zero UFD/ideal machinery! -/
theorem eisenstein_norm_pow_seven_classification (m : ℕ) (z : EisInt)
    (hnorm : z.norm = 7 ^ m) (hndvd7 : ¬ ((7 : ℤ) ∣ z.a ∧ (7 : ℤ) ∣ z.b)) :
    ∃ (s : ℤ) (k : ℕ), (s = 1 ∨ s = -1) ∧ k < 3 ∧
      (z = EisInt.scale s (EisInt.mul (EisInt.pow EisInt.omega k) (EisInt.pow EisInt.pi m)) ∨
       z = EisInt.scale s (EisInt.mul (EisInt.pow EisInt.omega k) (EisInt.pow (EisInt.conj EisInt.pi) m))) := by
  induction m generalizing z with
  | zero =>
    simp only [pow_zero] at hnorm
    have h4 : (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 4 := by
      dsimp only [EisInt.norm] at hnorm; nlinarith
    have hb_cases : z.b = -1 ∨ z.b = 0 ∨ z.b = 1 := by
      have hle : -1 ≤ z.b ∧ z.b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hb_cases with hb | hb | hb
    · have ha_cases : z.a = -1 ∨ z.a = 0 := by
        rw [hb] at h4
        have hle : -1 ≤ z.a ∧ z.a ≤ 0 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases ha_cases with ha | ha
      · refine ⟨1, 2, Or.inl rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.omega, EisInt.one]
      · refine ⟨-1, 1, Or.inr rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.omega, EisInt.one]
    · have ha_cases : z.a = 1 ∨ z.a = -1 := by
        rw [hb] at h4
        have hle : -1 ≤ z.a ∧ z.a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        rcases (by omega : z.a = -1 ∨ z.a = 0 ∨ z.a = 1) with h | h | h
        · exact Or.inr h
        · rw [h] at h4; norm_num at h4
        · exact Or.inl h
      rcases ha_cases with ha | ha
      · refine ⟨1, 0, Or.inl rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.one]
      · refine ⟨-1, 0, Or.inr rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.one]
    · have ha_cases : z.a = 0 ∨ z.a = 1 := by
        rw [hb] at h4
        have hle : 0 ≤ z.a ∧ z.a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases ha_cases with ha | ha
      · refine ⟨1, 1, Or.inl rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.omega, EisInt.one]
      · refine ⟨-1, 2, Or.inr rfl, by decide, Or.inl ?_⟩
        apply EisInt.ext_eq <;> simp [ha, hb, EisInt.scale, EisInt.mul, EisInt.pow, EisInt.omega, EisInt.one]
  | succ m ih =>
    have h7_norm : (7 : ℤ) ∣ z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
      change (7 : ℤ) ∣ z.norm
      rw [hnorm, pow_succ]; exact dvd_mul_left 7 _
    have hfac7 : (7 : ℤ) ∣ (z.a - 3 * z.b) * (z.a + 2 * z.b) := by
      have hid : (z.a - 3 * z.b) * (z.a + 2 * z.b) =
          (z.a ^ 2 - z.a * z.b + z.b ^ 2) - 7 * z.b ^ 2 := by ring
      rw [hid]
      exact dvd_sub h7_norm (dvd_mul_right 7 _)
    have h7_pr : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases h7_pr.dvd_or_dvd hfac7 with h1 | h2
    · -- `7 ∣ z.a - 3 * z.b`, so `z = w * pi`!
      have h7a : (7 : ℤ) ∣ 2 * z.a + z.b := by
        rcases h1 with ⟨t, ht⟩
        exact ⟨2 * t + z.b, by linarith⟩
      have h7b : (7 : ℤ) ∣ -z.a + 3 * z.b := by
        rcases h1 with ⟨t, ht⟩
        exact ⟨-t, by linarith⟩
      rcases h7a with ⟨wa, hwa⟩
      rcases h7b with ⟨wb, hwb⟩
      let w : EisInt := ⟨wa, wb⟩
      have hz_eq : z = EisInt.mul w EisInt.pi := by
        apply EisInt.ext_eq <;> dsimp only [w, EisInt.mul, EisInt.pi] <;> linarith
      have hw_norm : w.norm = 7 ^ m := by
        have h1' : w.norm * 7 = 7 ^ m * 7 := by
          rw [← pow_succ, ← hnorm, hz_eq, EisInt.norm_mul_eis, EisInt.norm_pi_eis]
        linarith
      have hw_ndvd7 : ¬ ((7 : ℤ) ∣ w.a ∧ (7 : ℤ) ∣ w.b) := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        apply hndvd7
        rw [hz_eq]
        dsimp only [w, EisInt.mul, EisInt.pi] at hu hv ⊢
        exact ⟨⟨3 * u - v, by linarith⟩, ⟨u + 2 * v, by linarith⟩⟩
      obtain ⟨s, k, hs, hk, hw_cls⟩ := ih w hw_norm hw_ndvd7
      refine ⟨s, k, hs, hk, ?_⟩
      rcases hw_cls with hw_eq | hw_eq
      · left
        rw [hz_eq, hw_eq, EisInt.scale_mul_left_eis, EisInt.mul_assoc_eis, ← EisInt.pow]
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · left
          rw [hz_eq, hw_eq, EisInt.pow, EisInt.pow, EisInt.pow, EisInt.mul_one_eis,
            EisInt.scale_mul_left_eis, EisInt.one_mul_eis]
        · exfalso
          apply hndvd7
          have hms : m = (m - 1) + 1 := by omega
          rw [hz_eq, hw_eq, hms, EisInt.pow, EisInt.scale_mul_left_eis, EisInt.mul_assoc_eis,
            EisInt.mul_assoc_eis, EisInt.mul_comm_eis (EisInt.conj EisInt.pi) EisInt.pi,
            EisInt.mul_conj_pi_eis, EisInt.scale_mul_right_eis, EisInt.mul_one_eis,
            EisInt.scale_mul_right_eis, EisInt.scale_scale_eis]
          dsimp only [EisInt.scale]
          exact ⟨⟨s * (EisInt.mul (EisInt.pow EisInt.omega k)
            (EisInt.pow (EisInt.conj EisInt.pi) (m - 1))).a, by ring⟩,
            ⟨s * (EisInt.mul (EisInt.pow EisInt.omega k)
            (EisInt.pow (EisInt.conj EisInt.pi) (m - 1))).b, by ring⟩⟩
    · -- `7 ∣ z.a + 2 * z.b`, so `z = w * conj pi`!
      have h7a : (7 : ℤ) ∣ 3 * z.a - z.b := by
        rcases h2 with ⟨t, ht⟩
        exact ⟨3 * t - z.b, by linarith⟩
      rcases h7a with ⟨wa, hwa⟩
      rcases h2 with ⟨wb, hwb⟩
      let w : EisInt := ⟨wa, wb⟩
      have hz_eq : z = EisInt.mul w (EisInt.conj EisInt.pi) := by
        apply EisInt.ext_eq <;> dsimp only [w, EisInt.mul, EisInt.conj, EisInt.pi] <;> linarith
      have hw_norm : w.norm = 7 ^ m := by
        have h1' : w.norm * 7 = 7 ^ m * 7 := by
          rw [← pow_succ, ← hnorm, hz_eq, EisInt.norm_mul_eis,
            EisInt.norm_conj_eis, EisInt.norm_pi_eis]
        linarith
      have hw_ndvd7 : ¬ ((7 : ℤ) ∣ w.a ∧ (7 : ℤ) ∣ w.b) := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        apply hndvd7
        rw [hz_eq]
        dsimp only [w, EisInt.mul, EisInt.conj, EisInt.pi] at hu hv ⊢
        exact ⟨⟨2 * u + v, by linarith⟩, ⟨-u + 3 * v, by linarith⟩⟩
      obtain ⟨s, k, hs, hk, hw_cls⟩ := ih w hw_norm hw_ndvd7
      refine ⟨s, k, hs, hk, ?_⟩
      rcases hw_cls with hw_eq | hw_eq
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · right
          rw [hz_eq, hw_eq, EisInt.pow, EisInt.pow, EisInt.pow, EisInt.mul_one_eis,
            EisInt.scale_mul_left_eis, EisInt.one_mul_eis]
        · exfalso
          apply hndvd7
          have hms : m = (m - 1) + 1 := by omega
          rw [hz_eq, hw_eq, hms, EisInt.pow, EisInt.scale_mul_left_eis, EisInt.mul_assoc_eis,
            EisInt.mul_assoc_eis, EisInt.mul_conj_pi_eis, EisInt.scale_mul_right_eis,
            EisInt.mul_one_eis, EisInt.scale_mul_right_eis, EisInt.scale_scale_eis]
          dsimp only [EisInt.scale]
          exact ⟨⟨s * (EisInt.mul (EisInt.pow EisInt.omega k)
            (EisInt.pow EisInt.pi (m - 1))).a, by ring⟩,
            ⟨s * (EisInt.mul (EisInt.pow EisInt.omega k)
            (EisInt.pow EisInt.pi (m - 1))).b, by ring⟩⟩
      · right
        rw [hz_eq, hw_eq, EisInt.scale_mul_left_eis, EisInt.mul_assoc_eis, ← EisInt.pow]

/-! ### Private $3$-adic Binomial Divisibility Lemmas for Skolem's Method -/

private theorem two_mul_add_one_le_three_pow (t : ℕ) : 2 * t + 1 ≤ 3 ^ t := by
  induction t with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem three_mul_le_three_pow (t : ℕ) (ht : 2 ≤ t) : 3 * t ≤ 3 ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => decide
  | succ k ih => rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]; omega

private theorem three_fac_add_two_le (j : ℕ) (hj : 2 ≤ j) : j.factorization 3 + 2 ≤ j := by
  have hpow : 3 ^ j.factorization 3 ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 3)
  have h2 := two_mul_add_one_le_three_pow (j.factorization 3)
  rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | hj4
  · have : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  · have : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
    omega
  · omega

private theorem pow3_dvd_pow3_mul_choose {n j : ℕ} (hn : 1 ≤ n) (hj : 2 ≤ j) :
    3 ^ (n.factorization 3 + 2) ∣ 3 ^ j * n.choose j := by
  by_cases hnj : n < j
  · rw [Nat.choose_eq_zero_of_lt hnj, mul_zero]; exact dvd_zero _
  · have hj_le_n : j ≤ n := by omega
    have habs : j * n.choose j = n * (n - 1).choose (j - 1) := by
      cases n with
      | zero => omega
      | succ n' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [Nat.add_sub_cancel]
          rw [mul_comm, ← Nat.add_one_mul_choose_eq n' j']
    set t := j.factorization 3
    set m := j / 3 ^ t
    have hjm : 3 ^ t * m = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j 3)
    have h3ndvd_m : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide) (by omega : j ≠ 0)
    have hcop : Nat.Coprime (3 ^ (n.factorization 3 + 2)) m :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3ndvd_m).pow_left _
    have hle : t + (n.factorization 3 + 2) ≤ j + n.factorization 3 := by
      have := three_fac_add_two_le j hj; omega
    have hdvd_mul : 3 ^ (t + (n.factorization 3 + 2)) ∣ j * (3 ^ j * n.choose j) := by
      have heq : j * (3 ^ j * n.choose j) = (3 ^ j * n) * (n - 1).choose (j - 1) := by
        calc j * (3 ^ j * n.choose j) = 3 ^ j * (j * n.choose j) := by ring
          _ = 3 ^ j * (n * (n - 1).choose (j - 1)) := by rw [habs]
          _ = (3 ^ j * n) * (n - 1).choose (j - 1) := by ring
      rw [heq]
      have h1 : 3 ^ (j + n.factorization 3) ∣ 3 ^ j * n := by
        rw [pow_add]; exact mul_dvd_mul_left (3 ^ j) (Nat.ordProj_dvd n 3)
      exact dvd_trans (pow_dvd_pow 3 hle) (dvd_mul_of_dvd_left h1 _)
    have hdvd_mul' : 3 ^ t * 3 ^ (n.factorization 3 + 2) ∣ 3 ^ t * (m * (3 ^ j * n.choose j)) := by
      rw [← pow_add, ← mul_assoc, hjm]; exact hdvd_mul
    have hdvd_m : 3 ^ (n.factorization 3 + 2) ∣ m * (3 ^ j * n.choose j) :=
      (mul_dvd_mul_iff_left (pow_ne_zero t (by decide : (3 : ℕ) ≠ 0))).mp hdvd_mul'
    exact hcop.dvd_of_dvd_mul_left hdvd_m

private theorem pow3_dvd_pow9_mul_choose_ge2 {q j : ℕ} (hq : 1 ≤ q) (hj : 2 ≤ j) :
    3 ^ (q.factorization 3 + 4) ∣ 9 ^ j * q.choose j := by
  have h1 : 3 ^ (q.factorization 3 + 2) ∣ 3 ^ j * q.choose j := pow3_dvd_pow3_mul_choose hq hj
  have h2 : 3 ^ 2 ∣ 3 ^ j := pow_dvd_pow 3 hj
  have hmul : 3 ^ 2 * 3 ^ (q.factorization 3 + 2) ∣ 3 ^ j * (3 ^ j * q.choose j) :=
    mul_dvd_mul h2 h1
  have hL : 3 ^ 2 * 3 ^ (q.factorization 3 + 2) = 3 ^ (q.factorization 3 + 4) := by
    rw [← pow_add]; congr 1; omega
  have hR : 3 ^ j * (3 ^ j * q.choose j) = 9 ^ j * q.choose j := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rwa [hL, hR] at hmul

private theorem pow3_dvd_pow9_mul_choose_ge3 {q j : ℕ} (hq : 2 ≤ q) (hj : 3 ≤ j) :
    3 ^ ((q * (q - 1)).factorization 3 + 5) ∣ 9 ^ j * q.choose j := by
  by_cases hqj : q < j
  · rw [Nat.choose_eq_zero_of_lt hqj, mul_zero]; exact dvd_zero _
  · have hj_le_q : j ≤ q := by omega
    have habs : j * (j - 1) * q.choose j = q * (q - 1) * (q - 2).choose (j - 2) := by
      have h1 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b * a.choose b = a * (a - 1).choose (b - 1) := by
        intro a b ha hb
        cases a with
        | zero => omega
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            simp only [Nat.add_sub_cancel]; rw [mul_comm, ← Nat.add_one_mul_choose_eq a' b']
      have ha1 := h1 q j (by omega) (by omega)
      have ha2 := h1 (q - 1) (j - 1) (by omega) (by omega)
      have hsub1 : q - 1 - 1 = q - 2 := by omega
      have hsub2 : j - 1 - 1 = j - 2 := by omega
      rw [hsub1, hsub2] at ha2
      calc j * (j - 1) * q.choose j = (j - 1) * (j * q.choose j) := by ring
        _ = (j - 1) * (q * (q - 1).choose (j - 1)) := by rw [ha1]
        _ = q * ((j - 1) * (q - 1).choose (j - 1)) := by ring
        _ = q * ((q - 1) * (q - 2).choose (j - 2)) := by rw [ha2]
        _ = q * (q - 1) * (q - 2).choose (j - 2) := by ring
    set jj := j * (j - 1)
    have hjj_pos : 0 < jj := Nat.mul_pos (by omega) (by omega)
    set t := jj.factorization 3
    set m := jj / 3 ^ t
    have hjjm : 3 ^ t * m = jj := Nat.mul_div_cancel' (Nat.ordProj_dvd jj 3)
    have h3ndvd_m : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide) hjj_pos.ne'
    have hcop : Nat.Coprime (3 ^ ((q * (q - 1)).factorization 3 + 5)) m :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3ndvd_m).pow_left _
    have ht_bound : t + 5 ≤ 2 * j := by
      have h3t_le_j : 3 ^ t ≤ j := by
        have hfac_add : t = j.factorization 3 + (j - 1).factorization 3 := by
          dsimp only [t, jj]
          rw [Nat.factorization_mul (show j ≠ 0 by omega) (show j - 1 ≠ 0 by omega), add_apply]
        by_cases h3j : 3 ∣ j
        · have hnot : ¬ 3 ∣ j - 1 := by omega
          have h0 : (j - 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
          have hteq : t = j.factorization 3 := by omega
          rw [hteq]
          exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 3)
        · have h0 : j.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3j
          have hteq : t = (j - 1).factorization 3 := by omega
          rw [hteq]
          exact le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (j - 1) 3)) (Nat.sub_le j 1)
      rcases (by omega : t ≤ 1 ∨ 2 ≤ t) with ht1 | ht2
      · omega
      · have h3t := three_mul_le_three_pow t ht2
        have h9 : 9 ≤ j := le_trans (by decide : 9 ≤ 3 ^ 2)
          (le_trans (Nat.pow_le_pow_right (by decide) ht2) h3t_le_j)
        omega
    have hdvd_mul : 3 ^ (t + ((q * (q - 1)).factorization 3 + 5)) ∣ jj * (9 ^ j * q.choose j) := by
      have heq : jj * (9 ^ j * q.choose j) =
          (3 ^ (2 * j) * (q * (q - 1))) * (q - 2).choose (j - 2) := by
        have h9 : 9 ^ j = 3 ^ (2 * j) := by rw [pow_mul]; norm_num
        rw [h9]
        calc jj * (3 ^ (2 * j) * q.choose j) = 3 ^ (2 * j) * (j * (j - 1) * q.choose j) := by
              dsimp only [jj]; ring
          _ = 3 ^ (2 * j) * (q * (q - 1) * (q - 2).choose (j - 2)) := by rw [habs]
          _ = (3 ^ (2 * j) * (q * (q - 1))) * (q - 2).choose (j - 2) := by ring
      rw [heq]
      have h1 : 3 ^ (2 * j + (q * (q - 1)).factorization 3) ∣ 3 ^ (2 * j) * (q * (q - 1)) := by
        rw [pow_add]; exact mul_dvd_mul_left (3 ^ (2 * j)) (Nat.ordProj_dvd _ 3)
      exact dvd_trans (pow_dvd_pow 3 (by omega)) (dvd_mul_of_dvd_left h1 _)
    rw [pow_add, ← hjjm, mul_assoc] at hdvd_mul
    have hdvd_m : 3 ^ ((q * (q - 1)).factorization 3 + 5) ∣ m * (9 ^ j * q.choose j) :=
      (mul_dvd_mul_iff_left (pow_ne_zero t (by decide : (3 : ℕ) ≠ 0))).mp hdvd_mul
    exact hcop.dvd_of_dvd_mul_left hdvd_m

private theorem int_pow3_not_dvd_mul_not3 {c : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hc : ¬ (3 : ℤ) ∣ c) {e : ℕ} :
    ¬ ((3 : ℤ) ^ (n.factorization 3 + e + 1) ∣ c * (3 : ℤ) ^ e * (n : ℤ)) := by
  intro hdvd
  set t := n.factorization 3
  set m := n / 3 ^ t
  have hnm : 3 ^ t * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
  have h3ndvd_m : ¬ (3 : ℤ) ∣ (m : ℤ) := by
    intro h
    exact Nat.not_dvd_ordCompl (by decide) (by omega : n ≠ 0) (Int.natCast_dvd_natCast.mp h)
  have hL : (3 : ℤ) ^ (t + e + 1) = (3 : ℤ) ^ (t + e) * 3 := by rw [pow_succ]
  have hR : c * (3 : ℤ) ^ e * (n : ℤ) = (3 : ℤ) ^ (t + e) * (c * (m : ℤ)) := by
    have hnmZ : (n : ℤ) = (3 : ℤ) ^ t * (m : ℤ) := by exact_mod_cast hnm.symm
    rw [hnmZ, pow_add]; ring
  rw [hL, hR] at hdvd
  have h3cm : (3 : ℤ) ∣ c * (m : ℤ) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (t + e) (by decide : (3 : ℤ) ≠ 0))).mp hdvd
  have h3pr : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases h3pr.dvd_or_dvd h3cm with h1 | h2
  · exact hc h1
  · exact h3ndvd_m h2

private theorem sum_range_split_two (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), f j =
      f 0 + f 1 + ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 2 ≤ j), f j := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (n + 1)).filter (fun j ↦ 2 ≤ j)) := by
    rw [Finset.disjoint_left]
    intro x hx h2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have := (Finset.mem_filter.mp h2).2; omega
  have hunion : ({0, 1} : Finset ℕ) ∪ (Finset.range (n + 1)).filter (fun j ↦ 2 ≤ j) =
      Finset.range (n + 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]; omega
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Finset.sum_singleton]

private theorem sum_range_split_three (f : ℕ → ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), f j =
      f 0 + f 1 + f 2 + ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 3 ≤ j), f j := by
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) ((Finset.range (n + 1)).filter (fun j ↦ 3 ≤ j)) := by
    rw [Finset.disjoint_left]
    intro x hx h3; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have := (Finset.mem_filter.mp h3).2; omega
  have hunion : ({0, 1, 2} : Finset ℕ) ∪ (Finset.range (n + 1)).filter (fun j ↦ 3 ≤ j) =
      Finset.range (n + 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]; omega
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  ring

/-- **Complete Elementary $3$-adic Skolem Solution of `x ^ 2 + 3 = 4 * 7 ^ b`**:
the ONLY solutions in `ℕ × ℕ` are `(1, 0)`, `(5, 1)`, and `(37, 3)`! -/
theorem ramanujan_nagell_pell7_t1_complete (x b : ℕ) :
    x ^ 2 + 3 = 4 * 7 ^ b ↔ (x = 1 ∧ b = 0) ∨ (x = 5 ∧ b = 1) ∨ (x = 37 ∧ b = 3) := by
  constructor
  · intro heq
    have hx_odd : x % 2 = 1 := by
      have h2 : x ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [Nat.pow_mod, h] at h2; norm_num at h2
      · exact h
    set y : ℕ := (x - 1) / 2
    have hx_eq : x = 2 * y + 1 := by omega
    let z : EisInt := ⟨(y : ℤ) + 1, 1⟩
    have hz_norm : z.norm = 7 ^ b := by
      dsimp only [z, EisInt.norm]
      have hZ : (4 : ℤ) * (((y : ℤ) + 1) ^ 2 - ((y : ℤ) + 1) * 1 + 1 ^ 2) = 4 * 7 ^ b := by
        have h1 : ((2 * y + 1) ^ 2 + 3 : ℤ) = 4 * 7 ^ b := by
          have : (2 * y + 1) ^ 2 + 3 = 4 * 7 ^ b := by rwa [← hx_eq]
          exact_mod_cast this
        linarith
      linarith
    have hz_ndvd7 : ¬ ((7 : ℤ) ∣ z.a ∧ (7 : ℤ) ∣ z.b) := by
      rintro ⟨_, h7⟩; dsimp only [z] at h7; omega
    obtain ⟨s, k, hs, hk, hcls⟩ := eisenstein_norm_pow_seven_classification b z hz_norm hz_ndvd7
    -- Reduce to `w = omega^r * eta^b` with `w.b = 1 ∨ w.b = -1` (absorbing conjugation & sign `s`)!
    set eta : EisInt := EisInt.add EisInt.one (EisInt.scale 3 (EisInt.pow EisInt.omega 2))
    have hex_r : ∃ r : ℕ, r < 3 ∧
        ((EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)).b = 1 ∨
         (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)).b = -1) := by
      have hfrom_pi : ∀ (s' : ℤ) (k' : ℕ), (s' = 1 ∨ s' = -1) →
          (EisInt.scale s' (EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b))).b = 1 ∨
          (EisInt.scale s' (EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b))).b = -1 →
          ∃ r : ℕ, r < 3 ∧
            ((EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)).b = 1 ∨
             (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)).b = -1) := by
        intro s' k' hs' hb_eq
        refine ⟨(k' + b) % 3, Nat.mod_lt _ (by decide), ?_⟩
        have hrew : EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b) =
            EisInt.mul (EisInt.pow EisInt.omega ((k' + b) % 3)) (EisInt.pow eta b) := by
          rw [EisInt.pi_eq_omega_mul_eta_eis, EisInt.mul_pow_eis, ← EisInt.mul_assoc_eis,
            ← EisInt.pow_add_eis, EisInt.omega_pow_mod_three_eis]
        rw [hrew] at hb_eq
        dsimp only [EisInt.scale] at hb_eq
        rcases hs' with rfl | rfl <;> omega
      rcases hcls with hpi | hconj
      · exact hfrom_pi s k hs (Or.inl (hpi ▸ rfl))
      · -- Take conjugate: `conj z` has `b = -1` and `conj(conj pi) = pi`, `conj(omega^k) = omega^(2k)`!
        have hcz : (EisInt.conj z).b = -1 := rfl
        have hconj_eq : EisInt.conj z =
            EisInt.scale s (EisInt.mul (EisInt.pow EisInt.omega (2 * k)) (EisInt.pow EisInt.pi b)) := by
          rw [hconj, EisInt.conj_scale_eis, EisInt.conj_mul_eis, EisInt.conj_pow_eis,
            EisInt.conj_pow_eis, EisInt.conj_conj_eis]
          have hcom : EisInt.conj EisInt.omega = EisInt.pow EisInt.omega 2 := by
            apply EisInt.ext_eq <;> decide
          rw [hcom, ← EisInt.pow_mul_eis]
        refine hfrom_pi s (2 * k) hs (Or.inr ?_)
        rw [← hconj_eq]; exact hcz
    obtain ⟨r, hr3, hwb⟩ := hex_r
    -- Determine `b ∈ {0, 1, 3}` via $3$-adic Skolem on `r ∈ {0, 1, 2}`!
    have hb_in : b = 0 ∨ b = 1 ∨ b = 3 := by
      have hbin := EisInt.binomial_eis 3 (EisInt.pow EisInt.omega 2) b
      have hmul_bin : EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b) =
          EisInt.sum (Finset.range (b + 1)) (fun j ↦
            EisInt.scale ((b.choose j : ℤ) * 3 ^ j)
              (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow (EisInt.pow EisInt.omega 2) j))) := by
        dsimp only [eta]; rw [hbin, EisInt.mul_sum_eis]
        apply EisInt.ext_eq <;> dsimp only [EisInt.sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by rw [EisInt.scale_mul_right_eis]
      have hmod3 : ∀ u : EisInt,
          (EisInt.mul u (EisInt.pow eta b)).b ≡ u.b [ZMOD 3] := by
        intro u
        dsimp only [eta]
        rw [hbin, EisInt.mul_sum_eis]
        dsimp only [EisInt.sum]
        rw [Finset.sum_range_succ']
        have h0 : (EisInt.mul u (EisInt.scale ((b.choose 0 : ℤ) * 3 ^ 0)
            (EisInt.pow (EisInt.pow EisInt.omega 2) 0))).b = u.b := by
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
            EisInt.pow, EisInt.scale_one_eis, EisInt.mul_one_eis]
        rw [h0]
        have hrest : (3 : ℤ) ∣ ∑ j ∈ Finset.range b,
            (EisInt.mul u (EisInt.scale ((b.choose (j + 1) : ℤ) * 3 ^ (j + 1))
              (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1)))).b := by
          refine Finset.dvd_sum fun j _ ↦ ?_
          rw [EisInt.scale_mul_right_eis]
          dsimp only [EisInt.scale]
          rw [pow_succ]
          exact ⟨(b.choose (j + 1) : ℤ) * 3 ^ j *
            (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1))).b, by ring⟩
        rw [Int.modEq_iff_dvd]
        have hsub : u.b - ((∑ j ∈ Finset.range b,
            (EisInt.mul u (EisInt.scale ((b.choose (j + 1) : ℤ) * 3 ^ (j + 1))
              (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1)))).b) + u.b) =
            -(∑ j ∈ Finset.range b,
            (EisInt.mul u (EisInt.scale ((b.choose (j + 1) : ℤ) * 3 ^ (j + 1))
              (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1)))).b) := by ring
        rw [hsub]
        exact hrest.neg_right
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · -- `r = 0`: `w.b ≡ 0 [ZMOD 3]`, impossible for `w.b = ±1`!
        exfalso
        have hm := hmod3 (EisInt.pow EisInt.omega 0)
        have h0 : (EisInt.pow EisInt.omega 0).b = 0 := rfl
        rw [h0, Int.ModEq] at hm
        rcases hwb with h1 | h1 <;> rw [h1] at hm <;> omega
      · -- `r = 1`: `w.b ≡ 1 [ZMOD 3]`, so `w.b = 1`! Split `b = 3q`, `3q + 1`, `3q + 2`!
        have hw1 : (EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b)).b = 1 := by
          have hm := hmod3 (EisInt.pow EisInt.omega 1)
          have h1 : (EisInt.pow EisInt.omega 1).b = 1 := rfl
          rw [h1, Int.ModEq] at hm
          rcases hwb with h | h
          · exact h
          · exfalso; rw [h] at hm; omega
        set q := b / 3
        set δ : EisInt := ⟨2, 2⟩
        have heta3 : EisInt.pow eta 3 = EisInt.add EisInt.one (EisInt.scale 9 δ) :=
          EisInt.eta_pow_three_eis
        rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hrem | hrem | hrem
        · -- `b = 3 * q`: prove `q = 0 ∨ q = 1` (so `b = 0 ∨ b = 3`)!
          have hb_eq : b = 3 * q := by omega
          by_cases hq2 : 2 ≤ q
          · exfalso
            have hrew : EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b) =
                EisInt.sum (Finset.range (q + 1)) (fun j ↦
                  EisInt.scale ((q.choose j : ℤ) * 9 ^ j)
                    (EisInt.mul EisInt.omega (EisInt.pow δ j))) := by
              rw [hb_eq, EisInt.pow_mul_eis, heta3, EisInt.binomial_eis 9 δ q, EisInt.mul_sum_eis]
              have hom1 : EisInt.pow EisInt.omega 1 = EisInt.omega := EisInt.one_mul_eis _
              rw [hom1]
              apply EisInt.ext_eq <;> dsimp only [EisInt.sum] <;>
                refine Finset.sum_congr rfl fun j _ ↦ by rw [EisInt.scale_mul_right_eis]
            rw [hrew] at hw1
            dsimp only [EisInt.sum] at hw1
            rw [sum_range_split_three _ hq2] at hw1
            have ht0 : (EisInt.scale ((q.choose 0 : ℤ) * 9 ^ 0)
                (EisInt.mul EisInt.omega (EisInt.pow δ 0))).b = 1 := by
              simp [EisInt.pow, EisInt.scale, EisInt.mul, EisInt.omega, EisInt.one]
            have ht1 : (EisInt.scale ((q.choose 1 : ℤ) * 9 ^ 1)
                (EisInt.mul EisInt.omega (EisInt.pow δ 1))).b = 0 := by
              have : (EisInt.mul EisInt.omega (EisInt.pow δ 1)).b = 0 := by decide
              dsimp only [EisInt.scale]; rw [this, mul_zero]
            have ht2 : (EisInt.scale ((q.choose 2 : ℤ) * 9 ^ 2)
                (EisInt.mul EisInt.omega (EisInt.pow δ 2))).b =
                (-2 : ℤ) * (3 : ℤ) ^ 4 * ((q * (q - 1) : ℕ) : ℤ) := by
              have hδ2 : (EisInt.mul EisInt.omega (EisInt.pow δ 2)).b = -4 := by decide
              dsimp only [EisInt.scale]
              rw [hδ2, Nat.choose_two_right]
              have hev : 2 ∣ q * (q - 1) := by
                cases q with
                | zero => simp
                | succ k =>
                  simp only [Nat.add_sub_cancel]
                  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
                  · exact ⟨(t + t + 1) * t, by ring⟩
                  · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
              have hdiv : (2 : ℤ) * (((q * (q - 1) / 2 : ℕ) : ℤ)) = ((q * (q - 1) : ℕ) : ℤ) := by
                exact_mod_cast Nat.mul_div_cancel' hev
              linarith
            have hdvd_tail : (3 : ℤ) ^ ((q * (q - 1)).factorization 3 + 4 + 1) ∣
                ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ 3 ≤ j),
                  (EisInt.scale ((q.choose j : ℤ) * 9 ^ j)
                    (EisInt.mul EisInt.omega (EisInt.pow δ j))).b := by
              refine Finset.dvd_sum fun j hj ↦ ?_
              have hj3 : 3 ≤ j := (Finset.mem_filter.mp hj).2
              dsimp only [EisInt.scale]
              have hnat := pow3_dvd_pow9_mul_choose_ge3 hq2 hj3
              have hz : (3 : ℤ) ^ ((q * (q - 1)).factorization 3 + 4 + 1) ∣
                  ((9 ^ j * q.choose j : ℕ) : ℤ) := by exact_mod_cast hnat
              rw [Nat.cast_mul, Nat.cast_pow, show ((9 : ℕ) : ℤ) = 9 by rfl,
                mul_comm ((9 : ℤ) ^ j)] at hz
              exact dvd_mul_of_dvd_left hz _
            rw [ht0, ht1, ht2] at hw1
            have hdvd_main : (3 : ℤ) ^ ((q * (q - 1)).factorization 3 + 4 + 1) ∣
                (-2 : ℤ) * (3 : ℤ) ^ 4 * ((q * (q - 1) : ℕ) : ℤ) := by
              rcases hdvd_tail with ⟨t, ht⟩
              refine ⟨-t, ?_⟩
              linarith
            exact int_pow3_not_dvd_mul_not3 (n := q * (q - 1)) (Nat.mul_pos (by omega) (by omega))
              (by decide : ¬ (3 : ℤ) ∣ (-2 : ℤ)) hdvd_main
          · rcases (by omega : q = 0 ∨ q = 1) with hq0 | hq1
            · left; omega
            · right; right; omega
        · -- `b = 3 * q + 1`: prove `q = 0` (so `b = 1`)!
          have hb_eq : b = 3 * q + 1 := by omega
          by_cases hq1 : 1 ≤ q
          · exfalso
            have hrew : EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b) =
                EisInt.sum (Finset.range (q + 1)) (fun j ↦
                  EisInt.scale ((q.choose j : ℤ) * 9 ^ j)
                    (EisInt.mul EisInt.pi (EisInt.pow δ j))) := by
              have h1 : EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b) =
                  EisInt.mul EisInt.pi (EisInt.pow (EisInt.pow eta 3) q) := by
                rw [hb_eq, EisInt.pow_add_eis, EisInt.pow_one_eis eta,
                  EisInt.mul_comm_eis (EisInt.pow eta (3 * q)) eta, ← EisInt.mul_assoc_eis,
                  show EisInt.mul (EisInt.pow EisInt.omega 1) eta = EisInt.pi by
                    rw [EisInt.pow_one_eis, EisInt.pi_eq_omega_mul_eta_eis],
                  EisInt.pow_mul_eis]
              rw [h1, heta3, EisInt.binomial_eis 9 δ q, EisInt.mul_sum_eis]
              apply EisInt.ext_eq <;> dsimp only [EisInt.sum] <;>
                refine Finset.sum_congr rfl fun j _ ↦ by rw [EisInt.scale_mul_right_eis]
            rw [hrew] at hw1
            dsimp only [EisInt.sum] at hw1
            rw [sum_range_split_two _ hq1] at hw1
            have ht0 : (EisInt.scale ((q.choose 0 : ℤ) * 9 ^ 0)
                (EisInt.mul EisInt.pi (EisInt.pow δ 0))).b = 1 := by
              simp [EisInt.pow, EisInt.scale, EisInt.mul, EisInt.pi, EisInt.one]
            have ht1 : (EisInt.scale ((q.choose 1 : ℤ) * 9 ^ 1)
                (EisInt.mul EisInt.pi (EisInt.pow δ 1))).b =
                (2 : ℤ) * (3 : ℤ) ^ 3 * (q : ℤ) := by
              have hδ1 : (EisInt.mul EisInt.pi (EisInt.pow δ 1)).b = 6 := by decide
              dsimp only [EisInt.scale]
              rw [hδ1, Nat.choose_one_right]; ring
            have hdvd_tail : (3 : ℤ) ^ (q.factorization 3 + 3 + 1) ∣
                ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ 2 ≤ j),
                  (EisInt.scale ((q.choose j : ℤ) * 9 ^ j)
                    (EisInt.mul EisInt.pi (EisInt.pow δ j))).b := by
              refine Finset.dvd_sum fun j hj ↦ ?_
              have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
              dsimp only [EisInt.scale]
              have hnat := pow3_dvd_pow9_mul_choose_ge2 hq1 hj2
              have hz : (3 : ℤ) ^ (q.factorization 3 + 4) ∣ ((9 ^ j * q.choose j : ℕ) : ℤ) := by
                exact_mod_cast hnat
              rw [Nat.cast_mul, Nat.cast_pow, show ((9 : ℕ) : ℤ) = 9 by rfl, mul_comm] at hz
              exact dvd_mul_of_dvd_left hz _
            rw [ht0, ht1] at hw1
            have hdvd_main : (3 : ℤ) ^ (q.factorization 3 + 3 + 1) ∣
                (2 : ℤ) * (3 : ℤ) ^ 3 * (q : ℤ) := by
              rcases hdvd_tail with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
            exact int_pow3_not_dvd_mul_not3 hq1 (by decide : ¬ (3 : ℤ) ∣ (2 : ℤ)) hdvd_main
          · right; left; omega
        · -- `b = 3 * q + 2`: `w.b ≡ -8 [ZMOD 27]`, impossible for `w.b = 1`!
          exfalso
          have hb_eq : b = 3 * q + 2 := by omega
          have hrew : EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b) =
              EisInt.sum (Finset.range (q + 1)) (fun j ↦
                EisInt.scale ((q.choose j : ℤ) * 9 ^ j)
                  (EisInt.mul ⟨-3, -8⟩ (EisInt.pow δ j))) := by
            have h1 : EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta b) =
                EisInt.mul ⟨-3, -8⟩ (EisInt.pow (EisInt.pow eta 3) q) := by
              rw [hb_eq, EisInt.pow_add_eis,
                EisInt.mul_comm_eis (EisInt.pow eta (3 * q)) (EisInt.pow eta 2),
                ← EisInt.mul_assoc_eis,
                show EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow eta 2) = ⟨-3, -8⟩ by
                  apply EisInt.ext_eq <;> decide,
                EisInt.pow_mul_eis]
            rw [h1, heta3, EisInt.binomial_eis 9 δ q, EisInt.mul_sum_eis]
            apply EisInt.ext_eq <;> dsimp only [EisInt.sum] <;>
              refine Finset.sum_congr rfl fun j _ ↦ by rw [EisInt.scale_mul_right_eis]
          rw [hrew] at hw1
          dsimp only [EisInt.sum] at hw1
          rw [Finset.sum_range_succ'] at hw1
          have ht0 : (EisInt.scale ((q.choose 0 : ℤ) * 9 ^ 0)
              (EisInt.mul ⟨-3, -8⟩ (EisInt.pow δ 0))).b = -8 := by
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]; decide
          have h27 : (27 : ℤ) ∣ ∑ j ∈ Finset.range q,
              (EisInt.scale ((q.choose (j + 1) : ℤ) * 9 ^ (j + 1))
                (EisInt.mul ⟨-3, -8⟩ (EisInt.pow δ (j + 1)))).b := by
            refine Finset.dvd_sum fun j _ ↦ ?_
            rcases Nat.eq_zero_or_pos j with rfl | hj1
            · have hδ1 : (EisInt.mul ⟨-3, -8⟩ (EisInt.pow δ 1)).b = -6 := by decide
              dsimp only [EisInt.scale]; rw [hδ1]
              exact ⟨-(q.choose 1 : ℤ) * 2, by ring⟩
            · dsimp only [EisInt.scale]
              have hpow : (27 : ℤ) ∣ (9 : ℤ) ^ (j + 1) := by
                have : j + 1 = (j - 1) + 2 := by omega
                rw [this, pow_add]; exact ⟨3 * 9 ^ (j - 1), by ring⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
          rw [ht0] at hw1
          rcases h27 with ⟨t, ht⟩
          omega
      · -- `r = 2`: `w.b ≡ -1 [ZMOD 3]`, so `w.b = -1`, forcing `b = 0`!
        have hw_neg1 : (EisInt.mul (EisInt.pow EisInt.omega 2) (EisInt.pow eta b)).b = -1 := by
          have hm := hmod3 (EisInt.pow EisInt.omega 2)
          have h2 : (EisInt.pow EisInt.omega 2).b = -1 := by decide
          rw [h2, Int.ModEq] at hm
          rcases hwb with h | h
          · exfalso; rw [h] at hm; omega
          · exact h
        by_cases hb1 : 1 ≤ b
        · exfalso
          rw [hmul_bin] at hw_neg1
          dsimp only [EisInt.sum] at hw_neg1
          rw [sum_range_split_two _ hb1] at hw_neg1
          have ht0 : (EisInt.scale ((b.choose 0 : ℤ) * 3 ^ 0)
              (EisInt.mul (EisInt.pow EisInt.omega 2) (EisInt.pow (EisInt.pow EisInt.omega 2) 0))).b = -1 := by
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]; decide
          have ht1 : (EisInt.scale ((b.choose 1 : ℤ) * 3 ^ 1)
              (EisInt.mul (EisInt.pow EisInt.omega 2) (EisInt.pow (EisInt.pow EisInt.omega 2) 1))).b =
              (1 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            have h1 : (EisInt.mul (EisInt.pow EisInt.omega 2)
                (EisInt.pow (EisInt.pow EisInt.omega 2) 1)).b = 1 := by decide
            dsimp only [EisInt.scale]; rw [h1, Nat.choose_one_right]; ring
          have hdvd_tail : (3 : ℤ) ^ (b.factorization 3 + 1 + 1) ∣
              ∑ j ∈ (Finset.range (b + 1)).filter (fun j ↦ 2 ≤ j),
                (EisInt.scale ((b.choose j : ℤ) * 3 ^ j)
                  (EisInt.mul (EisInt.pow EisInt.omega 2)
                    (EisInt.pow (EisInt.pow EisInt.omega 2) j))).b := by
            refine Finset.dvd_sum fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
            dsimp only [EisInt.scale]
            have hnat := pow3_dvd_pow3_mul_choose hb1 hj2
            have hz : (3 : ℤ) ^ (b.factorization 3 + 2) ∣ ((3 ^ j * b.choose j : ℕ) : ℤ) := by
              exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_pow, show ((3 : ℕ) : ℤ) = 3 by rfl, mul_comm] at hz
            exact dvd_mul_of_dvd_left hz _
          rw [ht0, ht1] at hw_neg1
          have hdvd_main : (3 : ℤ) ^ (b.factorization 3 + 1 + 1) ∣
              (1 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            rcases hdvd_tail with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
          exact int_pow3_not_dvd_mul_not3 hb1 (by decide : ¬ (3 : ℤ) ∣ (1 : ℤ)) hdvd_main
        · left; omega
    -- Recover `x` from `b ∈ {0, 1, 3}`!
    rcases hb_in with rfl | rfl | rfl
    · left; exact ⟨by nlinarith, rfl⟩
    · right; left; exact ⟨by nlinarith, rfl⟩
    · right; right; exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Elementary $3$-adic Skolem Solution of `x ^ 2 + 3 = 12 * 7 ^ b`**:
the ONLY solutions in `ℕ × ℕ` are `(3, 0)` and `(9, 1)`! -/
theorem ramanujan_nagell_pell7_t3_complete (x b : ℕ) :
    x ^ 2 + 3 = 12 * 7 ^ b ↔ (x = 3 ∧ b = 0) ∨ (x = 9 ∧ b = 1) := by
  constructor
  · intro heq
    have h3x : 3 ∣ x := by
      have h3x2 : 3 ∣ x ^ 2 := by omega
      exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3x2
    rcases h3x with ⟨x', rfl⟩
    have heq' : 3 * x' ^ 2 + 1 = 4 * 7 ^ b := by linarith
    have hx'_odd : x' % 2 = 1 := by
      have h2 : x' ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one x' with h | h
      · rw [Nat.pow_mod, h] at h2; norm_num at h2
      · exact h
    set a' : ℕ := (x' + 1) / 2
    have h2a : 2 * a' = x' + 1 := by omega
    let z : EisInt := ⟨(a' : ℤ), (x' : ℤ)⟩
    have hz_lin : 2 * z.a - z.b = 1 := by
      dsimp only [z]; omega
    have hz_norm : z.norm = 7 ^ b := by
      dsimp only [z, EisInt.norm]
      have h4 : (4 : ℤ) * ((a' : ℤ) ^ 2 - (a' : ℤ) * (x' : ℤ) + (x' : ℤ) ^ 2) = 4 * 7 ^ b := by
        have h1 : (2 * (a' : ℤ) - (x' : ℤ)) ^ 2 + 3 * (x' : ℤ) ^ 2 = 4 * 7 ^ b := by
          have hxZ : (1 : ℤ) + 3 * (x' : ℤ) ^ 2 = 4 * 7 ^ b := by exact_mod_cast (by linarith : 1 + 3 * x' ^ 2 = 4 * 7 ^ b)
          have h2aZ : 2 * (a' : ℤ) - (x' : ℤ) = 1 := by omega
          rw [h2aZ]; linarith
        linarith
      linarith
    have hz_ndvd7 : ¬ ((7 : ℤ) ∣ z.a ∧ (7 : ℤ) ∣ z.b) := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; omega
    obtain ⟨s, k, hs, hk, hcls⟩ := eisenstein_norm_pow_seven_classification b z hz_norm hz_ndvd7
    set eta : EisInt := EisInt.add EisInt.one (EisInt.scale 3 (EisInt.pow EisInt.omega 2))
    let fLin (w : EisInt) : ℤ := 2 * w.a - w.b
    have hf_conj : ∀ w : EisInt, fLin (EisInt.conj w) = fLin w := fun w ↦ by
      dsimp only [fLin, EisInt.conj]; ring
    have hex_r : ∃ r : ℕ, r < 3 ∧
        (fLin (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)) = 1 ∨
         fLin (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)) = -1) := by
      have hfrom_pi : ∀ (s' : ℤ) (k' : ℕ), (s' = 1 ∨ s' = -1) →
          fLin (EisInt.scale s' (EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b))) = 1 →
          ∃ r : ℕ, r < 3 ∧
            (fLin (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)) = 1 ∨
             fLin (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)) = -1) := by
        intro s' k' hs' hf1
        refine ⟨(k' + b) % 3, Nat.mod_lt _ (by decide), ?_⟩
        have hrew : EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b) =
            EisInt.mul (EisInt.pow EisInt.omega ((k' + b) % 3)) (EisInt.pow eta b) := by
          rw [EisInt.pi_eq_omega_mul_eta_eis, EisInt.mul_pow_eis, ← EisInt.mul_assoc_eis,
            ← EisInt.pow_add_eis, EisInt.omega_pow_mod_three_eis]
        rw [hrew] at hf1
        dsimp only [fLin, EisInt.scale] at hf1 ⊢
        rcases hs' with rfl | rfl <;> omega
      rcases hcls with hpi | hconj
      · exact hfrom_pi s k hs (hpi ▸ hz_lin)
      · have hcz : fLin (EisInt.conj z) = 1 := by rw [hf_conj]; exact hz_lin
        have hconj_eq : EisInt.conj z =
            EisInt.scale s (EisInt.mul (EisInt.pow EisInt.omega (2 * k)) (EisInt.pow EisInt.pi b)) := by
          rw [hconj, EisInt.conj_scale_eis, EisInt.conj_mul_eis, EisInt.conj_pow_eis,
            EisInt.conj_pow_eis, EisInt.conj_conj_eis]
          have hcom : EisInt.conj EisInt.omega = EisInt.pow EisInt.omega 2 := by
            apply EisInt.ext_eq <;> decide
          rw [hcom, ← EisInt.pow_mul_eis]
        exact hfrom_pi s (2 * k) hs (hconj_eq ▸ hcz)
    obtain ⟨r, hr3, hwf⟩ := hex_r
    -- Helper: `fLin (u * eta^n) = ∑ j, C(n, j) * 3^j * fLin (u * omega^(2j))`.
    have hf_expand : ∀ (u : EisInt) (n : ℕ),
        fLin (EisInt.mul u (EisInt.pow eta n)) =
          ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℤ) * 3 ^ j) * fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) j)) := by
      intro u n
      dsimp only [eta]
      rw [EisInt.binomial_eis 3 (EisInt.pow EisInt.omega 2) n, EisInt.mul_sum_eis]
      dsimp only [fLin, EisInt.sum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EisInt.scale_mul_right_eis]
      dsimp only [EisInt.scale]; ring
    have hf_mod3 : ∀ (u : EisInt) (n : ℕ),
        fLin (EisInt.mul u (EisInt.pow eta n)) ≡ fLin u [ZMOD 3] := by
      intro u n
      rw [hf_expand, Finset.sum_range_succ']
      have h0 : ((n.choose 0 : ℤ) * 3 ^ 0) *
          fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) 0)) = fLin u := by
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
          EisInt.pow, EisInt.mul_one_eis]
      rw [h0, Int.modEq_iff_dvd]
      have hrest : (3 : ℤ) ∣ ∑ j ∈ Finset.range n,
          ((n.choose (j + 1) : ℤ) * 3 ^ (j + 1)) *
            fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1))) := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        rw [pow_succ]
        exact ⟨(n.choose (j + 1) : ℤ) * 3 ^ j *
          fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1))), by ring⟩
      have hsub : fLin u - ((∑ j ∈ Finset.range n,
          ((n.choose (j + 1) : ℤ) * 3 ^ (j + 1)) *
            fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1)))) + fLin u) =
          -(∑ j ∈ Finset.range n,
          ((n.choose (j + 1) : ℤ) * 3 ^ (j + 1)) *
            fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) (j + 1)))) := by ring
      rw [hsub]
      exact hrest.neg_right
    -- Notice `fLin (omega^r) ≡ -1 [ZMOD 3]` for ALL `r ∈ {0, 1, 2}`!
    have hwf_neg1 : fLin (EisInt.mul (EisInt.pow EisInt.omega r) (EisInt.pow eta b)) = -1 := by
      have hm := hf_mod3 (EisInt.pow EisInt.omega r) b
      have hfr : fLin (EisInt.pow EisInt.omega r) ≡ -1 [ZMOD 3] := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide
      have hm2 := hm.trans hfr
      rw [Int.ModEq] at hm2
      rcases hwf with h | h
      · exfalso; rw [h] at hm2; omega
      · exact h
    have hb_in : b = 0 ∨ b = 1 := by
      have htail_dvd : ∀ (u : EisInt) (n : ℕ), 1 ≤ n →
          (3 : ℤ) ^ (n.factorization 3 + 1 + 1) ∣
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 2 ≤ j),
              ((n.choose j : ℤ) * 3 ^ j) *
                fLin (EisInt.mul u (EisInt.pow (EisInt.pow EisInt.omega 2) j)) := by
        intro u n hn
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
        have hnat := pow3_dvd_pow3_mul_choose hn hj2
        have hz : (3 : ℤ) ^ (n.factorization 3 + 2) ∣ ((3 ^ j * n.choose j : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_pow, show ((3 : ℕ) : ℤ) = 3 by rfl, mul_comm] at hz
        exact dvd_mul_of_dvd_left hz _
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · -- `r = 0`: `b = 0` gives `fLin 1 = 2 ≠ -1`, `b = 1` works, `b ≥ 2` impossible!
        rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
        · exfalso; revert hwf_neg1; decide
        · right; rfl
        · exfalso
          set n := b - 1
          have hn1 : 1 ≤ n := by omega
          have hrew : EisInt.mul (EisInt.pow EisInt.omega 0) (EisInt.pow eta b) =
              EisInt.mul eta (EisInt.pow eta n) := by
            have hb_s : b = 1 + n := by omega
            rw [EisInt.pow, EisInt.one_mul_eis, hb_s, EisInt.pow_add_eis, EisInt.pow_one_eis]
          rw [hrew, hf_expand, sum_range_split_two _ hn1] at hwf_neg1
          have ht0 : ((n.choose 0 : ℤ) * 3 ^ 0) *
              fLin (EisInt.mul eta (EisInt.pow (EisInt.pow EisInt.omega 2) 0)) = -1 := by
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]; decide
          have ht1 : ((n.choose 1 : ℤ) * 3 ^ 1) *
              fLin (EisInt.mul eta (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) =
              (-4 : ℤ) * (3 : ℤ) ^ 1 * (n : ℤ) := by
            have h1 : fLin (EisInt.mul eta (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) = -4 := by decide
            rw [h1, Nat.choose_one_right]; ring
          rw [ht0, ht1] at hwf_neg1
          have hdvd_main : (3 : ℤ) ^ (n.factorization 3 + 1 + 1) ∣
              (-4 : ℤ) * (3 : ℤ) ^ 1 * (n : ℤ) := by
            rcases htail_dvd eta n hn1 with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
          exact int_pow3_not_dvd_mul_not3 hn1 (by decide : ¬ (3 : ℤ) ∣ (-4 : ℤ)) hdvd_main
      · -- `r = 1`: `b = 0` works, `b ≥ 1` impossible (`j = 1` term is `6 * b`)!
        by_cases hb1 : 1 ≤ b
        · exfalso
          rw [hf_expand, sum_range_split_two _ hb1] at hwf_neg1
          have ht0 : ((b.choose 0 : ℤ) * 3 ^ 0) *
              fLin (EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow (EisInt.pow EisInt.omega 2) 0)) = -1 := by
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]; decide
          have ht1 : ((b.choose 1 : ℤ) * 3 ^ 1) *
              fLin (EisInt.mul (EisInt.pow EisInt.omega 1) (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) =
              (2 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            have h1 : fLin (EisInt.mul (EisInt.pow EisInt.omega 1)
                (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) = 2 := by decide
            rw [h1, Nat.choose_one_right]; ring
          rw [ht0, ht1] at hwf_neg1
          have hdvd_main : (3 : ℤ) ^ (b.factorization 3 + 1 + 1) ∣
              (2 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            rcases htail_dvd (EisInt.pow EisInt.omega 1) b hb1 with ⟨t, ht⟩
            exact ⟨-t, by linarith⟩
          exact int_pow3_not_dvd_mul_not3 hb1 (by decide : ¬ (3 : ℤ) ∣ (2 : ℤ)) hdvd_main
        · left; omega
      · -- `r = 2`: `b = 0` works, `b ≥ 1` impossible (`j = 1` term is `-3 * b`)!
        by_cases hb1 : 1 ≤ b
        · exfalso
          rw [hf_expand, sum_range_split_two _ hb1] at hwf_neg1
          have ht0 : ((b.choose 0 : ℤ) * 3 ^ 0) *
              fLin (EisInt.mul (EisInt.pow EisInt.omega 2) (EisInt.pow (EisInt.pow EisInt.omega 2) 0)) = -1 := by
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]; decide
          have ht1 : ((b.choose 1 : ℤ) * 3 ^ 1) *
              fLin (EisInt.mul (EisInt.pow EisInt.omega 2) (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) =
              (-1 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            have h1 : fLin (EisInt.mul (EisInt.pow EisInt.omega 2)
                (EisInt.pow (EisInt.pow EisInt.omega 2) 1)) = -1 := by decide
            rw [h1, Nat.choose_one_right]; ring
          rw [ht0, ht1] at hwf_neg1
          have hdvd_main : (3 : ℤ) ^ (b.factorization 3 + 1 + 1) ∣
              (-1 : ℤ) * (3 : ℤ) ^ 1 * (b : ℤ) := by
            rcases htail_dvd (EisInt.pow EisInt.omega 2) b hb1 with ⟨t, ht⟩
            exact ⟨-t, by linarith⟩
          exact int_pow3_not_dvd_mul_not3 hb1 (by decide : ¬ (3 : ℤ) ∣ (-1 : ℤ)) hdvd_main
        · left; omega
    rcases hb_in with rfl | rfl
    · left; exact ⟨by nlinarith, rfl⟩
    · right; exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Elimination of Pell Tower `q = 7` for `t ∈ {1, 3, 7, 9}` (ZERO odd prime `r`)**:
for every odd prime `r`, every `b : ℕ`, and every `t ∈ {1, 3, 7, 9}`:
`(2 * r + 1) ^ 2 + 3 ≠ 4 * t * 7 ^ b`. -/
theorem pell_tower_q7_no_odd_prime_t_in_1_3_7_9 (r b t : ℕ)
    (hr_pr : r.Prime) (hr_odd : Odd r) (ht : t ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    (2 * r + 1) ^ 2 + 3 ≠ 4 * t * 7 ^ b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  intro heq
  rcases ht with rfl | rfl | rfl | rfl
  · -- `t = 1`
    have h1 : (2 * r + 1) ^ 2 + 3 = 4 * 7 ^ b := by simpa only [mul_one] using heq
    rcases (ramanujan_nagell_pell7_t1_complete (2 * r + 1) b).mp h1 with
      ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
    · have : r = 0 := by omega
      subst this; exact hr_pr.ne_zero rfl
    · have : r = 2 := by omega
      subst this; exact (by decide : ¬ Odd 2) hr_odd
    · have : r = 18 := by omega
      subst this; exact (by decide : ¬ Nat.Prime 18) hr_pr
  · -- `t = 3`
    have h3 : (2 * r + 1) ^ 2 + 3 = 12 * 7 ^ b := by linarith
    rcases (ramanujan_nagell_pell7_t3_complete (2 * r + 1) b).mp h3 with
      ⟨hx, _⟩ | ⟨hx, _⟩
    · have : r = 1 := by omega
      subst this; exact hr_pr.ne_one rfl
    · have : r = 4 := by omega
      subst this; exact (by decide : ¬ Nat.Prime 4) hr_pr
  · -- `t = 7`
    have h7 : (2 * r + 1) ^ 2 + 3 = 4 * 7 ^ (b + 1) := by
      rw [pow_succ 7 b]; linarith
    rcases (ramanujan_nagell_pell7_t1_complete (2 * r + 1) (b + 1)).mp h7 with
      ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
    · have : r = 0 := by omega
      subst this; exact hr_pr.ne_zero rfl
    · have : r = 2 := by omega
      subst this; exact (by decide : ¬ Odd 2) hr_odd
    · have : r = 18 := by omega
      subst this; exact (by decide : ¬ Nat.Prime 18) hr_pr
  · -- `t = 9`: impossible mod `9` for ANY integer!
    have h3 : 3 ∣ (2 * r + 1) ^ 2 := by omega
    have h3x : 3 ∣ 2 * r + 1 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
    rcases h3x with ⟨k, hk⟩
    rw [hk] at heq
    have h9 : (3 * k) ^ 2 % 9 = 0 := by
      have : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
      omega
    omega

/-! ### Part 2 — New Dris & Lock B Closures (`EffectiveABC` at `ε = 1 / 96` + Pure `ℕ`) -/

/-- Euler-*abc* upper bound on `4 * P.v` at `ε = 1 / 96`:
`(4 * P.v) ^ 97 < K (1 / 96) ^ 96 * P.p ^ (P.α + 98)`. -/
theorem euler_eq_v_upper_of_effective_abc_96
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
  have h := (alpha_ge_five_euler_abc_four_v_param K hABC P hα5 96 (by decide)).1
  simpa only [Nat.cast_ofNat, show 96 + 1 = 97 by decide, show P.α + 96 + 2 = P.α + 98 by omega]
    using h

/-- **Unified Dris Closure of `9 ≤ P.α ∧ P.p % 3 = 2 ∧ P.m < P.p ^ P.α` via `P.p ^ P.α < 32 * P.v ^ 8`**:
under `EffectiveABC` alone (NO `Odd n` or `Nat.Perfect n` needed!), proves both
`(P.p : ℝ) ^ (89 * P.α - 784) < K (1 / 96) ^ 768` and `(n : ℝ) < K (1 / 96) ^ 2304`. -/
theorem alpha_ge_nine_mod3_eq2_bounded_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n)
    (hα9 : 9 ≤ P.α) (hp32 : P.p % 3 = 2) (hm_lt : P.m < P.p ^ P.α) :
    (P.p : ℝ) ^ (89 * P.α - 784) < K (1 / 96) ^ 768 ∧
    (n : ℝ) < K (1 / 96) ^ 2304 := by
  have hv8 : P.p ^ P.α < 32 * P.v ^ 8 :=
    (euler_prime_min_order_K_lower_bound P).2.2.2.2 hp32 hm_lt
  have hp_lt_4v8 : (P.p : ℝ) ^ P.α < (4 * (P.v : ℝ)) ^ 8 := by
    have hnat : P.p ^ P.α < (4 * P.v) ^ 8 := by
      calc P.p ^ P.α < 32 * P.v ^ 8 := hv8
        _ ≤ 4 ^ 8 * P.v ^ 8 := Nat.mul_le_mul_right _ (by decide)
        _ = (4 * P.v) ^ 8 := (mul_pow 4 P.v 8).symm
    exact_mod_cast hnat
  have h4v97 := euler_eq_v_upper_of_effective_abc_96 K hABC P (by omega)
  have hmul : (P.p : ℝ) ^ (97 * P.α) < K (1 / 96) ^ 768 * (P.p : ℝ) ^ (8 * P.α + 784) := by
    have h1 := pow_lt_pow_left₀ hp_lt_4v8 (by positivity) (by decide : 97 ≠ 0)
    have h2 := pow_lt_pow_left₀ h4v97 (by positivity) (by decide : 8 ≠ 0)
    calc (P.p : ℝ) ^ (97 * P.α)
        = ((P.p : ℝ) ^ P.α) ^ 97 := by rw [← pow_mul, mul_comm]
      _ < ((4 * (P.v : ℝ)) ^ 8) ^ 97 := h1
      _ = ((4 * (P.v : ℝ)) ^ 97) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm 8 97]
      _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)) ^ 8 := h2
      _ = K (1 / 96) ^ 768 * (P.p : ℝ) ^ (8 * P.α + 784) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 2; ring
  have hsplit : (P.p : ℝ) ^ (97 * P.α) =
      (P.p : ℝ) ^ (89 * P.α - 784) * (P.p : ℝ) ^ (8 * P.α + 784) := by
    rw [← pow_add, show 89 * P.α - 784 + (8 * P.α + 784) = 97 * P.α by omega]
  rw [hsplit] at hmul
  have hp_bd : (P.p : ℝ) ^ (89 * P.α - 784) < K (1 / 96) ^ 768 :=
    lt_of_mul_lt_mul_right hmul (by positivity)
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
              (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hn_bd : (n : ℝ) < K (1 / 96) ^ 2304 := by
    calc (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := hn_lt_p3α
      _ = ((P.p : ℝ) ^ P.α) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ ((P.p : ℝ) ^ (89 * P.α - 784)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 3
      _ < (K (1 / 96) ^ 768) ^ 3 := pow_lt_pow_left₀ hp_bd (by positivity) (by decide)
      _ = K (1 / 96) ^ 2304 := by rw [← pow_mul]
  exact ⟨hp_bd, hn_bd⟩

/-- **Single `v_p = 2, e_q = 2` Preimage *abc* Bound at `ε = 1 / 96`**:
from `1 + (q - 1) * σ 1 (q ^ 4) = q ^ 5` and `P.p ^ 2 ∣ σ 1 (q ^ 4)`, derives
`(P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102`. -/
theorem resLockBAlpha5_v2_preimage_abc_96
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) (he2 : P.m.factorization q = 2)
    (hv2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2) :
    (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102 := by
  rw [he2, show 2 * 2 = 4 by decide] at hv2
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq2 : 2 ≤ q := hq_pr.two_le
  have hσ_pos : 0 < σ 1 (q ^ 4) := by
    rw [sigma_one_prime_pow hq_pr]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (by decide)⟩
  have hgeom : 1 + (q - 1) * σ 1 (q ^ 4) = q ^ 5 := one_add_pred_mul_sigma_one_prime_pow hq_pr 4
  have hp2_dvd : P.p ^ 2 ∣ σ 1 (q ^ 4) :=
    (P.hp_prime.pow_dvd_iff_le_factorization hσ_pos.ne').mpr (by omega)
  set k := σ 1 (q ^ 4) / P.p ^ 2
  have hk_mul : P.p ^ 2 * k = σ 1 (q ^ 4) := Nat.mul_div_cancel' hp2_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, mul_zero] at hk_mul; omega
    · exact hp
  have hM_pos : 0 < q * (q - 1) * P.p * k :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq_pr.pos (by omega)) P.hp_prime.pos) hk_pos
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ 4)) * q ^ 5) ≤ q * (q - 1) * P.p * k := by
    refine radical_le_of_primeFactors_dvd hM_pos fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hdvd : r ∣ (q - 1) * (P.p ^ 2 * k) * q ^ 5 := by
      simpa only [one_mul, hk_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    rcases hr.dvd_mul.mp hdvd with hleft | hq5
    · rcases hr.dvd_mul.mp hleft with hqm1 | hp2k
      · exact dvd_trans hqm1 ⟨q * P.p * k, by ring⟩
      · rcases hr.dvd_mul.mp hp2k with hp2 | hk
        · exact dvd_trans (hr.dvd_of_dvd_pow hp2) ⟨q * (q - 1) * k, by ring⟩
        · exact dvd_trans hk ⟨q * (q - 1) * P.p, by ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hq5) ⟨(q - 1) * P.p * k, by ring⟩
  have hrad_mul_p : radical (1 * ((q - 1) * σ 1 (q ^ 4)) * q ^ 5) * P.p < q ^ 6 := by
    calc radical (1 * ((q - 1) * σ 1 (q ^ 4)) * q ^ 5) * P.p
        ≤ (q * (q - 1) * P.p * k) * P.p := Nat.mul_le_mul_right P.p hrad_le
      _ = q * ((q - 1) * (P.p ^ 2 * k)) := by ring
      _ = q * ((q - 1) * σ 1 (q ^ 4)) := by rw [hk_mul]
      _ < q * q ^ 5 := Nat.mul_lt_mul_of_pos_left (by omega) hq_pr.pos
      _ = q ^ 6 := by rw [← pow_succ']
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 96) (by norm_num)
  have habc := hbound 1 ((q - 1) * σ 1 (q ^ 4)) (q ^ 5) Nat.zero_lt_one
    (Nat.mul_pos (by omega) hσ_pos) hgeom (Nat.coprime_one_left _)
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
  set R := radical (1 * ((q - 1) * σ 1 (q ^ 4)) * q ^ 5)
  have hmul_p := mul_lt_mul_of_pos_right habc
    (Real.rpow_pos_of_pos hp_rpos (1 + 1 / 96 : ℝ))
  have hRp_r : (R : ℝ) * (P.p : ℝ) < (q : ℝ) ^ 6 := by exact_mod_cast hrad_mul_p
  have hrpow_lt : ((R : ℝ) * (P.p : ℝ)) ^ (1 + 1 / 96 : ℝ) < ((q : ℝ) ^ 6) ^ (1 + 1 / 96 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hRp_r (by norm_num)
  have hstep : ((q ^ 5 : ℕ) : ℝ) * (P.p : ℝ) ^ (1 + 1 / 96 : ℝ) <
      K (1 / 96) * ((q : ℝ) ^ 6) ^ (1 + 1 / 96 : ℝ) := by
    calc ((q ^ 5 : ℕ) : ℝ) * (P.p : ℝ) ^ (1 + 1 / 96 : ℝ)
        < K (1 / 96) * (R : ℝ) ^ (1 + 1 / 96 : ℝ) * (P.p : ℝ) ^ (1 + 1 / 96 : ℝ) := hmul_p
      _ = K (1 / 96) * ((R : ℝ) * (P.p : ℝ)) ^ (1 + 1 / 96 : ℝ) := by
            rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg R) hp_rpos.le]
      _ < K (1 / 96) * ((q : ℝ) ^ 6) ^ (1 + 1 / 96 : ℝ) :=
            mul_lt_mul_of_pos_left hrpow_lt hK_pos
  have hpow96 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 96 ≠ 0)
  have hrpow96 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 + 1 / 96 : ℝ)) ^ 96 = x ^ 97 := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ _) 96, ← Real.rpow_mul hx]
    norm_num
  rw [mul_pow, mul_pow, Nat.cast_pow, ← pow_mul, hrpow96 (P.p : ℝ) hp_rpos.le,
    hrpow96 ((q : ℝ) ^ 6) (by positivity), ← pow_mul] at hpow96
  have hrew : (q : ℝ) ^ (6 * 97) = (q : ℝ) ^ 102 * (q : ℝ) ^ (5 * 96) := by
    rw [← pow_add]
  rw [hrew] at hpow96
  have hreord : (P.p : ℝ) ^ 97 * (q : ℝ) ^ (5 * 96) <
      (K (1 / 96) ^ 96 * (q : ℝ) ^ 102) * (q : ℝ) ^ (5 * 96) := by
    linarith only [hpow96]
  exact lt_of_mul_lt_mul_right hreord (by positivity)

/-- **NEW LOCK B BREAKTHROUGH — Elimination of `|S_p| = 3` (Partition `(2, 2, 1)`) in
`ResLockBAlpha5 ∧ P.p % 3 = 2` under `EffectiveABC` alone**:
proves `(P.p : ℝ) ^ 559 < K (1 / 96) ^ 76416` and `(n : ℝ) < K (1 / 96) ^ 2051` whenever
`(eulerPreimages P).card = 3`, upgrading `ResLockBAlpha5 ∧ P.p % 3 = 2` above `K (1 / 96) ^ 2051`
to **`4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5`**! -/
theorem resLockBAlpha5_mod3_eq2_card3_bounded_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp32 : P.p % 3 = 2) :
    ((eulerPreimages P).card = 3 →
      (P.p : ℝ) ^ 559 < K (1 / 96) ^ 76416 ∧ (n : ℝ) < K (1 / 96) ^ 2051) ∧
    (K (1 / 96) ^ 2051 ≤ (n : ℝ) →
      4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5) := by
  have hcard3_bd : (eulerPreimages P).card = 3 →
      (P.p : ℝ) ^ 559 < K (1 / 96) ^ 76416 ∧ (n : ℝ) < K (1 / 96) ^ 2051 := by
    intro hcard3
    obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hSp_eq⟩ := Finset.card_eq_three.mp hcard3
    have hsum5 : ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 5 := by
      have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
      rw [hB.hα5] at h; exact h
    have hsum_xyz :
        (σ 1 (x₁ ^ (2 * P.m.factorization x₁))).factorization P.p +
        (σ 1 (x₂ ^ (2 * P.m.factorization x₂))).factorization P.p +
        (σ 1 (x₃ ^ (2 * P.m.factorization x₃))).factorization P.p = 5 := by
      rw [hSp_eq,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hx23),
        Finset.sum_singleton] at hsum5
      omega
    have hv_bd : ∀ q ∈ eulerPreimages P,
        1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∧
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2 := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_prime_pow hq_pr]
        exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact ⟨(P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hq).2,
        hB.hcandA_val q hq⟩
    have hx1_mem : x₁ ∈ eulerPreimages P := hSp_eq ▸ Finset.mem_insert_self _ _
    have hx2_mem : x₂ ∈ eulerPreimages P := hSp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hx3_mem : x₃ ∈ eulerPreimages P :=
      hSp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv1 := hv_bd x₁ hx1_mem
    have hv2 := hv_bd x₂ hx2_mem
    have hv3 := hv_bd x₃ hx3_mem
    -- Reorder `(x₁, x₂, x₃)` into `(q₁, q₂, q₃)` with `v(q₁) = 2`, `v(q₂) = 2`, `v(q₃) = 1`.
    have hex_ord : ∃ q₁ q₂ q₃ : ℕ,
        q₁ ∈ eulerPreimages P ∧ q₂ ∈ eulerPreimages P ∧ q₃ ∈ eulerPreimages P ∧
        q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
        (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization P.p = 2 ∧
        (σ 1 (q₃ ^ (2 * P.m.factorization q₃))).factorization P.p = 1 := by
      by_cases h1 : (σ 1 (x₁ ^ (2 * P.m.factorization x₁))).factorization P.p = 1
      · exact ⟨x₂, x₃, x₁, hx2_mem, hx3_mem, hx1_mem, hx23, hx12.symm, hx13.symm, by omega, by omega, h1⟩
      · by_cases h2 : (σ 1 (x₂ ^ (2 * P.m.factorization x₂))).factorization P.p = 1
        · exact ⟨x₁, x₃, x₂, hx1_mem, hx3_mem, hx2_mem, hx13, hx12, hx23.symm, by omega, by omega, h2⟩
        · exact ⟨x₁, x₂, x₃, hx1_mem, hx2_mem, hx3_mem, hx12, hx13, hx23, by omega, by omega, by omega⟩
    obtain ⟨q₁, q₂, q₃, hq1, hq2, hq3, h12, h13, h23, hvq1, hvq2, hvq3⟩ := hex_ord
    have heq1 : P.m.factorization q₁ = 2 := by
      have hge := hB.hcandA_p32 hp32 q₁ hq1
      have hle := hB.hcandA_v2 q₁ hq1 hvq1
      omega
    have heq2 : P.m.factorization q₂ = 2 := by
      have hge := hB.hcandA_p32 hp32 q₂ hq2
      have hle := hB.hcandA_v2 q₂ hq2 hvq2
      omega
    have heq3 : 2 ≤ P.m.factorization q₃ := hB.hcandA_p32 hp32 q₃ hq3
    -- Apply `resLockBAlpha5_v2_preimage_abc_96` to `q₁` and `q₂`.
    have habc1 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 :=
      resLockBAlpha5_v2_preimage_abc_96 K hABC P hq1 heq1 hvq1
    have habc2 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 102 :=
      resLockBAlpha5_v2_preimage_abc_96 K hABC P hq2 heq2 hvq2
    have hp388 : (P.p : ℝ) ^ 388 < K (1 / 96) ^ 384 * ((q₁ * q₂ : ℕ) : ℝ) ^ 204 := by
      have hmul := mul_lt_mul'' habc1 habc2 (by positivity) (by positivity)
      have hsq := pow_lt_pow_left₀ hmul (by positivity) (by decide : 2 ≠ 0)
      have hL : ((P.p : ℝ) ^ 97 * (P.p : ℝ) ^ 97) ^ 2 = (P.p : ℝ) ^ 388 := by ring
      have hR : (K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 * (K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 102)) ^ 2 =
          K (1 / 96) ^ 384 * ((q₁ * q₂ : ℕ) : ℝ) ^ 204 := by push_cast; ring
      rwa [hL, hR] at hsq
    -- Product miracle on `q₃`: `P.p < 2 * (q₃ ^ (e₃ - 1)) ^ 4`.
    have hq3_pr : q₃.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq3).1
    have hp_lt_q3 : P.p < 2 * (q₃ ^ (P.m.factorization q₃ - 1)) ^ 4 := by
      have hσ_pos : 0 < σ 1 (q₃ ^ (2 * P.m.factorization q₃)) := by
        rw [sigma_one_prime_pow hq3_pr]
        exact Finset.sum_pos (fun j _ ↦ pow_pos hq3_pr.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hp_le_σ : P.p ≤ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) :=
        Nat.le_of_dvd hσ_pos (Finset.mem_filter.mp hq3).2
      have hσ_lt_2q : σ 1 (q₃ ^ (2 * P.m.factorization q₃)) < 2 * q₃ ^ (2 * P.m.factorization q₃) := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq3_pr (2 * P.m.factorization q₃)
        have hq2 : 2 ≤ q₃ := hq3_pr.two_le
        have hmul : (q₃ - 1) * σ 1 (q₃ ^ (2 * P.m.factorization q₃)) <
            (q₃ - 1) * (2 * q₃ ^ (2 * P.m.factorization q₃)) := by
          have hq_le : q₃ ≤ 2 * (q₃ - 1) := by omega
          calc (q₃ - 1) * σ 1 (q₃ ^ (2 * P.m.factorization q₃))
              < q₃ ^ (2 * P.m.factorization q₃ + 1) := by omega
            _ = q₃ * q₃ ^ (2 * P.m.factorization q₃) := by rw [pow_succ']
            _ ≤ 2 * (q₃ - 1) * q₃ ^ (2 * P.m.factorization q₃) := Nat.mul_le_mul_right _ hq_le
            _ = (q₃ - 1) * (2 * q₃ ^ (2 * P.m.factorization q₃)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hexp : 2 * P.m.factorization q₃ ≤ 4 * (P.m.factorization q₃ - 1) := by omega
      calc P.p < 2 * q₃ ^ (2 * P.m.factorization q₃) := lt_of_le_of_lt hp_le_σ hσ_lt_2q
        _ ≤ 2 * q₃ ^ (4 * (P.m.factorization q₃ - 1)) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq3_pr.pos hexp)
        _ = 2 * (q₃ ^ (P.m.factorization q₃ - 1)) ^ 4 := by
            rw [← pow_mul, mul_comm (P.m.factorization q₃ - 1) 4]
    have hp51 : (P.p : ℝ) ^ 51 < (2 : ℝ) ^ 51 * ((q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 204 := by
      have h1 : (P.p : ℝ) < 2 * ((q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast hp_lt_q3
      have h51 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 51 ≠ 0)
      rw [mul_pow, ← pow_mul] at h51
      exact h51
    -- Divisibility: `q₁ * q₂ * q₃ ^ (e₃ - 1) ∣ P.u * P.v < 2 * P.v ^ 2`.
    have hprod_lt_2v2 : q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) < 2 * P.v ^ 2 := by
      have hq1_pr : q₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
      have hq2_pr : q₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1
      have hfac_sub1 : ∀ q : ℕ, P.m.factorization q - 1 ≤ (P.u * P.v).factorization q := by
        intro q
        have hms : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
        have hadd : P.m.factorization q = P.s.factorization q + (P.u * P.v).factorization q := by
          rw [hms, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', add_apply]
        have hs1 : P.s.factorization q ≤ 1 := by
          by_cases hqp : q.Prime
          · by_contra hgt
            have hsq : q ^ 2 ∣ P.s := (hqp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            exact hqp.not_isUnit (P.hs_squarefree q (by simpa only [sq] using hsq))
          · rw [Nat.factorization_eq_zero_of_not_prime P.s hqp]; omega
        omega
      have huv_pos : 0 < P.u * P.v := Nat.mul_pos P.hu_pos P.hv_pos
      have hd1 : q₁ ∣ P.u * P.v := by
        have hle1 : 1 ≤ (P.u * P.v).factorization q₁ := by have := hfac_sub1 q₁; omega
        have := (hq1_pr.pow_dvd_iff_le_factorization huv_pos.ne').mpr hle1
        simpa only [pow_one] using this
      have hd2 : q₂ ∣ P.u * P.v := by
        have hle2 : 1 ≤ (P.u * P.v).factorization q₂ := by have := hfac_sub1 q₂; omega
        have := (hq2_pr.pow_dvd_iff_le_factorization huv_pos.ne').mpr hle2
        simpa only [pow_one] using this
      have hd3 : q₃ ^ (P.m.factorization q₃ - 1) ∣ P.u * P.v :=
        (hq3_pr.pow_dvd_iff_le_factorization huv_pos.ne').mpr (hfac_sub1 q₃)
      have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1_pr hq2_pr).mpr h12
      have hcop13 : Nat.Coprime q₁ (q₃ ^ (P.m.factorization q₃ - 1)) :=
        ((Nat.coprime_primes hq1_pr hq3_pr).mpr h13).pow_right _
      have hcop23 : Nat.Coprime q₂ (q₃ ^ (P.m.factorization q₃ - 1)) :=
        ((Nat.coprime_primes hq2_pr hq3_pr).mpr h23).pow_right _
      have hd123 : q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) ∣ P.u * P.v :=
        (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2) hd3
      have huv_lt : P.u * P.v < 2 * P.v ^ 2 := by
        have := hB.hv_bounds.1
        calc P.u * P.v < (2 * P.v) * P.v := Nat.mul_lt_mul_of_pos_right this P.hv_pos
          _ = 2 * P.v ^ 2 := by ring
      exact lt_of_le_of_lt (Nat.le_of_dvd huv_pos hd123) huv_lt
    -- Combine `hp388`, `hp51`, `hprod_lt_2v2`, and `euler_eq_v_upper_of_effective_abc_96`!
    have hp439 : (P.p : ℝ) ^ 439 < K (1 / 96) ^ 384 * (4 * (P.v : ℝ)) ^ 408 := by
      have hmul := mul_lt_mul'' hp388 hp51 (by positivity) (by positivity)
      have hprod_r : ((q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) < 2 * (P.v : ℝ) ^ 2 := by
        exact_mod_cast hprod_lt_2v2
      have h204 : (2 : ℝ) ^ 51 * ((q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 204 <
          (4 * (P.v : ℝ)) ^ 408 := by
        have h1 := pow_lt_pow_left₀ hprod_r (by positivity) (by decide : 204 ≠ 0)
        have h255 : (2 : ℝ) ^ 255 ≤ (4 : ℝ) ^ 408 := by
          have : (4 : ℝ) ^ 408 = (2 : ℝ) ^ 816 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        calc (2 : ℝ) ^ 51 * ((q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 204
            < (2 : ℝ) ^ 51 * (2 * (P.v : ℝ) ^ 2) ^ 204 :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = (2 : ℝ) ^ 255 * (P.v : ℝ) ^ 408 := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ (4 : ℝ) ^ 408 * (P.v : ℝ) ^ 408 := mul_le_mul_of_nonneg_right h255 (by positivity)
          _ = (4 * (P.v : ℝ)) ^ 408 := (mul_pow 4 (P.v : ℝ) 408).symm
      have hL : (P.p : ℝ) ^ 388 * (P.p : ℝ) ^ 51 = (P.p : ℝ) ^ 439 := by ring
      have hR : K (1 / 96) ^ 384 * ((q₁ * q₂ : ℕ) : ℝ) ^ 204 *
          ((2 : ℝ) ^ 51 * ((q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 204) =
          K (1 / 96) ^ 384 * ((2 : ℝ) ^ 51 * ((q₁ * q₂ * q₃ ^ (P.m.factorization q₃ - 1) : ℕ) : ℝ) ^ 204) := by
        push_cast; ring
      rw [hL, hR] at hmul
      exact hmul.trans (mul_lt_mul_of_pos_left h204 (by
        have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
        positivity))
    have h4v97 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
      have h := euler_eq_v_upper_of_effective_abc_96 K hABC P (by rw [hB.hα5])
      rwa [hB.hα5] at h
    have hp559 : (P.p : ℝ) ^ 559 < K (1 / 96) ^ 76416 := by
      have h97 := pow_lt_pow_left₀ hp439 (by positivity) (by decide : 97 ≠ 0)
      have h408 := pow_lt_pow_left₀ h4v97 (by positivity) (by decide : 408 ≠ 0)
      have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
      have hcomb : (P.p : ℝ) ^ 42583 < K (1 / 96) ^ 76416 * (P.p : ℝ) ^ 42024 := by
        calc (P.p : ℝ) ^ 42583 = ((P.p : ℝ) ^ 439) ^ 97 := by rw [← pow_mul]
          _ < (K (1 / 96) ^ 384 * (4 * (P.v : ℝ)) ^ 408) ^ 97 := h97
          _ = K (1 / 96) ^ 37248 * ((4 * (P.v : ℝ)) ^ 97) ^ 408 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 37248 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 408 :=
                mul_lt_mul_of_pos_left h408 (by positivity)
          _ = K (1 / 96) ^ 76416 * (P.p : ℝ) ^ 42024 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      have hsplit : (P.p : ℝ) ^ 42583 = (P.p : ℝ) ^ 559 * (P.p : ℝ) ^ 42024 := by rw [← pow_add]
      rw [hsplit] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hK96_gt1 : 1 < K (1 / 96) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
      linarith
    have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
      have hnat : n < P.p ^ 15 := by
        calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
          _ = P.p ^ 5 * P.m ^ 2 := by rw [hB.hα5]
          _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hB.hm_lt (by decide))
                (pow_pos P.hp_prime.pos 5)
          _ = P.p ^ 15 := by ring
      exact_mod_cast hnat
    have hn_bd : (n : ℝ) < K (1 / 96) ^ 2051 := by
      have hn559 : (n : ℝ) ^ 559 < (K (1 / 96) ^ 2051) ^ 559 := by
        calc (n : ℝ) ^ 559 < ((P.p : ℝ) ^ 15) ^ 559 :=
              pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 559) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 76416) ^ 15 := pow_lt_pow_left₀ hp559 (by positivity) (by decide)
          _ = K (1 / 96) ^ 1146240 := by rw [← pow_mul]
          _ ≤ K (1 / 96) ^ 1146509 := pow_le_pow_right₀ hK96_gt1.le (by decide)
          _ = (K (1 / 96) ^ 2051) ^ 559 := by rw [← pow_mul]
      by_contra hge; push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 559) hn559
    exact ⟨hp559, hn_bd⟩
  refine ⟨hcard3_bd, fun hn_ge ↦ ?_⟩
  have hle := hB.hcandA_card
  have hne3 : (eulerPreimages P).card ≠ 3 := fun h3 ↦ by
    have := (hcard3_bd h3).2; linarith
  omega

/-- **Unconditional Pure-`ℕ` Lock B Closure for `gcd(P.p - 1, 15) = 1`** (ZERO *abc*!):
in `ResLockBAlpha5`, whenever `P.p % 3 = 2` and `¬ (5 ∣ P.p - 1)`:
every Euler preimage `q ∈ eulerPreimages P` satisfies `3 ≤ P.m.factorization q` and
`(σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1`, forcing
**`(eulerPreimages P).card = 5`**! -/
theorem resLockBAlpha5_gcd15_eq1_card5_unconditional
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp32 : P.p % 3 = 2) (hp5 : ¬ (5 ∣ P.p - 1)) :
    (∀ q ∈ eulerPreimages P,
      3 ≤ P.m.factorization q ∧
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1) ∧
    (eulerPreimages P).card = 5 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have hall : ∀ q ∈ eulerPreimages P,
      3 ≤ P.m.factorization q ∧
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 := by
    intro q hq
    have hge2 : 2 ≤ P.m.factorization q := hB.hcandA_p32 hp32 q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := (Finset.mem_filter.mp hq).2
    have hne2 : P.m.factorization q ≠ 2 := by
      intro he2
      have hgeom : (q - 1) * σ 1 (q ^ 4) = q ^ 5 - 1 := by
        have h4 := one_add_pred_mul_sigma_one_prime_pow hq_pr 4
        rw [show (4 : ℕ) + 1 = 5 by decide] at h4
        omega
      have hp_dvd4 : P.p ∣ σ 1 (q ^ 4) := by rwa [he2] at hp_dvd
      have hp_dvd5 : P.p ∣ q ^ 5 - 1 := by rw [← hgeom]; exact dvd_mul_of_dvd_right hp_dvd4 _
      have hq_ne_p : q ≠ P.p := by
        intro h
        have hdvd : P.p ∣ P.m := h ▸ Nat.dvd_of_mem_primeFactors hqm
        exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
      have hp_ndvd_q : ¬ P.p ∣ q := fun hd ↦
        hq_ne_p ((Nat.prime_dvd_prime_iff_eq P.hp_prime hq_pr).mp hd).symm
      have hq_zmod_ne : (q : ZMod P.p) ≠ 0 := fun h0 ↦
        hp_ndvd_q ((ZMod.natCast_eq_zero_iff q P.p).mp h0)
      have hq5_one : (q : ZMod P.p) ^ 5 = 1 := by
        have hmod : q ^ 5 ≡ 1 [MOD P.p] :=
          ((Nat.modEq_iff_dvd' (Nat.one_le_pow 5 q hq_pr.pos)).mpr hp_dvd5).symm
        simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr hmod
      have hd_dvd5 : orderOf (q : ZMod P.p) ∣ 5 := orderOf_dvd_of_pow_eq_one hq5_one
      have hd_dvd_pm1 : orderOf (q : ZMod P.p) ∣ P.p - 1 := ZMod.orderOf_dvd_card_sub_one hq_zmod_ne
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hd_dvd5 with hd1 | hd5
      · have hq1 : (q : ZMod P.p) = 1 := by
          have := pow_orderOf_eq_one (q : ZMod P.p); rwa [hd1, pow_one] at this
        have hσ4_z : ((σ 1 (q ^ 4) : ℕ) : ZMod P.p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ P.p).mpr hp_dvd4
        rw [sigma_one_prime_pow hq_pr 4] at hσ4_z
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.cast_add, Nat.cast_pow, Nat.cast_one, hq1, one_pow] at hσ4_z
        have h5z : ((5 : ℕ) : ZMod P.p) = 0 := by
          simpa only [show (1 : ZMod P.p) + 1 + 1 + 1 + 1 = ((5 : ℕ) : ZMod P.p) by norm_num] using hσ4_z
        have hp_dvd5' : P.p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 P.p).mp h5z
        have hle5 : P.p ≤ 5 := Nat.le_of_dvd (by decide) hp_dvd5'
        have := hB.hp13; omega
      · rw [hd5] at hd_dvd_pm1
        exact hp5 hd_dvd_pm1
    have hge3 : 3 ≤ P.m.factorization q := by omega
    have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [sigma_one_prime_pow hq_pr]
      exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hv_ge1 : 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
      (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp hp_dvd
    have hv_le2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2 := hB.hcandA_val q hq
    have hv_ne2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ 2 := fun h2 ↦ by
      have := hB.hcandA_v2 q hq h2; omega
    exact ⟨hge3, by omega⟩
  refine ⟨hall, ?_⟩
  have hsum5 : ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 5 := by
    have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
    rw [hB.hα5] at h; exact h
  have hcard_eq : (eulerPreimages P).card =
      ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    calc (eulerPreimages P).card = ∑ _q ∈ eulerPreimages P, 1 := by simp
      _ = ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
          Finset.sum_congr rfl fun q hq ↦ (hall q hq).2.symm
  omega

/-! ### Part 3 — Anti-Spoof Filter & Pure-`ℕ` Boundary Witnesses -/

/-- Pure-`ℕ` anti-spoof filter on Descartes' spoof together with Pell-7 boundary solutions
(showing why `Odd r` and `r.Prime` are sharp: `r = 2` is even prime for `t = 1`, `r = 18` is
composite for `t = 1`, `r = 1, 4` are non-prime for `t = 3`) and Lock B arithmetic witnesses. -/
theorem descartesSpoof_pell7_and_lockB_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ((2 * 0 + 1) ^ 2 + 3 = 4 * 1 * 7 ^ 0 ∧ ¬ Nat.Prime 0) ∧
    ((2 * 2 + 1) ^ 2 + 3 = 4 * 1 * 7 ^ 1 ∧ Nat.Prime 2 ∧ ¬ Odd 2) ∧
    ((2 * 18 + 1) ^ 2 + 3 = 4 * 1 * 7 ^ 3 ∧ ¬ Nat.Prime 18) ∧
    ((2 * 1 + 1) ^ 2 + 3 = 4 * 3 * 7 ^ 0 ∧ ¬ Nat.Prime 1) ∧
    ((2 * 4 + 1) ^ 2 + 3 = 4 * 3 * 7 ^ 1 ∧ ¬ Nat.Prime 4) ∧
    (Nat.Prime 17 ∧ 17 % 4 = 1 ∧ 17 % 3 = 2 ∧ ¬ (5 ∣ 17 - 1)) ∧
    (Nat.Prime 29 ∧ 29 % 4 = 1 ∧ 29 % 3 = 2 ∧ ¬ (5 ∣ 29 - 1)) ∧
    89 * 9 - 784 = 17 ∧
    439 * 97 - 103 * 408 = 559 ∧
    384 * 97 + 96 * 408 = 76416 := by
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by norm_num,
    ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    by decide, by decide, by decide⟩

end Strategy.Proofs
