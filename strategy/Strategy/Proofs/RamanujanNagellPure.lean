module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Ramanujan–Nagell Theorem (1948) and Prime-Square Mersenne Equation (Pure Mathlib)

Unconditional, completely elementary Lean `v4.37.0` formalization (zero `sorry`, zero custom
`axiom`, zero `native_decide`, zero global `instance`) of:
1. `ramanujan_nagell_nat`: for `n ≥ 3`, `x^2 + 7 = 2^n` holds iff
   `(x, n) ∈ {(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)}` (Nagell 1948);
2. `sigma_prime_sq_eq_mersenne_iff`: for prime `q` and `k ≥ 1`,
   `σ(q^2) = 2^k - 1` iff `(q, k) ∈ {(2, 3), (5, 5)}`;
3. `sigma_odd_prime_sq_eq_mersenne_iff`: for odd prime `q` and `k ≥ 1`,
   `σ(q^2) = 2^k - 1` iff `(q, k) = (5, 5)`.

### Proof Architecture
- Private pure-`ℤ` arithmetic in `ℤ[α]` (`α = (1 + √(-7))/2`, `α² = α - 2`): primality of `α`
  (`α ∣ z ↔ 2 ∣ z.re`) and `ᾱ` (`ᾱ ∣ z ↔ 2 ∣ z.re + z.im`) yields `z = ± α^m` or `± ᾱ^m`,
  forcing `(α^m).im = ± 1` without needing Euclidean division or UFD typeclasses;
- Period-2 mod-4 recurrence on `(α^m).im` locks the sign to `(α^m).im = -1` for all odd `m ≥ 3`
  (handling `n = 3` and even `n` separately first);
- Binomial expansion in `Zsqrtd (-7)` gives `-2^(m - 1) = ∑_{k odd} C(m, k) * (-7)^(k / 2)`,
  which mod 7 restricts `m % 42 ∈ {3, 5, 13}`;
- 7-adic Skolem descent via Legendre's bound `6 * multiplicity 7 k! < k` kills every `m > m₀`
  for `m₀ ∈ {3, 5, 13}`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-! ### Part 1 — Pure-`ℤ` Arithmetic in `ℤ[α]` (`α² = α - 2`) -/

private structure Q7 where
  re : ℤ
  im : ℤ

private theorem Q7.ext {z w : Q7} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hr hi; subst hr; subst hi; rfl

private def Q7.mul (z w : Q7) : Q7 :=
  ⟨z.re * w.re - 2 * z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩

private def Q7.conj (z : Q7) : Q7 :=
  ⟨z.re + z.im, -z.im⟩

private def Q7.norm (z : Q7) : ℤ :=
  z.re * z.re + z.re * z.im + 2 * z.im * z.im

private def Q7.pow (z : Q7) : ℕ → Q7
  | 0 => ⟨1, 0⟩
  | n + 1 => Q7.mul (Q7.pow z n) z

private def Q7.alpha : Q7 := ⟨0, 1⟩

private def Q7.alphaBar : Q7 := ⟨1, -1⟩

private def Q7.dvd (d z : Q7) : Prop :=
  ∃ q : Q7, z = Q7.mul q d

private theorem Q7.mul_assoc (a b c : Q7) : Q7.mul (Q7.mul a b) c = Q7.mul a (Q7.mul b c) := by
  apply Q7.ext <;> dsimp only [Q7.mul] <;> ring

private theorem Q7.mul_comm (a b : Q7) : Q7.mul a b = Q7.mul b a := by
  apply Q7.ext <;> dsimp only [Q7.mul] <;> ring

private theorem Q7.mul_one (a : Q7) : Q7.mul a ⟨1, 0⟩ = a := by
  apply Q7.ext <;> dsimp only [Q7.mul] <;> ring

private theorem Q7.norm_mul (a b : Q7) : Q7.norm (Q7.mul a b) = Q7.norm a * Q7.norm b := by
  dsimp only [Q7.norm, Q7.mul]
  ring

private theorem Q7.norm_pow (a : Q7) (k : ℕ) : Q7.norm (Q7.pow a k) = Q7.norm a ^ k := by
  induction k with
  | zero => dsimp only [Q7.pow, Q7.norm]; ring
  | succ k ih => rw [Q7.pow, Q7.norm_mul, ih, pow_succ]

private theorem Q7.mul_conj_self (z : Q7) : Q7.mul z (Q7.conj z) = ⟨Q7.norm z, 0⟩ := by
  apply Q7.ext <;> dsimp only [Q7.mul, Q7.conj, Q7.norm] <;> ring

private theorem Q7.conj_mul (a b : Q7) : Q7.conj (Q7.mul a b) = Q7.mul (Q7.conj a) (Q7.conj b) := by
  apply Q7.ext <;> dsimp only [Q7.conj, Q7.mul] <;> ring

private theorem Q7.conj_pow (a : Q7) (k : ℕ) : Q7.conj (Q7.pow a k) = Q7.pow (Q7.conj a) k := by
  induction k with
  | zero => apply Q7.ext <;> dsimp only [Q7.pow, Q7.conj] <;> ring
  | succ k ih => rw [Q7.pow, Q7.conj_mul, ih]; rfl

private theorem Q7.pow_mul_pow_conj (a : Q7) (k : ℕ) :
    Q7.mul (Q7.pow a k) (Q7.pow (Q7.conj a) k) = ⟨Q7.norm a ^ k, 0⟩ := by
  induction k with
  | zero => apply Q7.ext <;> dsimp only [Q7.pow, Q7.mul] <;> ring
  | succ k ih =>
    calc
      Q7.mul (Q7.pow a (k + 1)) (Q7.pow (Q7.conj a) (k + 1))
          = Q7.mul (Q7.mul (Q7.pow a k) (Q7.pow (Q7.conj a) k)) (Q7.mul a (Q7.conj a)) := by
              dsimp only [Q7.pow]
              rw [Q7.mul_assoc, ← Q7.mul_assoc a, Q7.mul_comm a (Q7.pow (Q7.conj a) k),
                Q7.mul_assoc, ← Q7.mul_assoc]
      _ = Q7.mul ⟨Q7.norm a ^ k, 0⟩ ⟨Q7.norm a, 0⟩ := by rw [ih, Q7.mul_conj_self]
      _ = ⟨Q7.norm a ^ (k + 1), 0⟩ := by
          apply Q7.ext <;> dsimp only [Q7.mul] <;> ring

private theorem Q7.mul_left_cancel {a b c : Q7} (ha : Q7.norm a ≠ 0)
    (h : Q7.mul a b = Q7.mul a c) : b = c := by
  have h1 := congrArg (Q7.mul (Q7.conj a)) h
  rw [← Q7.mul_assoc, ← Q7.mul_assoc, Q7.mul_comm (Q7.conj a) a, Q7.mul_conj_self] at h1
  have hre := congrArg Q7.re h1
  have him := congrArg Q7.im h1
  dsimp only [Q7.mul] at hre him
  have hre' : Q7.norm a * b.re = Q7.norm a * c.re := by linarith
  have him' : Q7.norm a * b.im = Q7.norm a * c.im := by linarith
  exact Q7.ext (mul_left_cancel₀ ha hre') (mul_left_cancel₀ ha him')

private theorem Q7.alpha_dvd_iff (z : Q7) : Q7.dvd Q7.alpha z ↔ 2 ∣ z.re := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨-q.im, ?_⟩
    dsimp only [Q7.mul, Q7.alpha]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨⟨z.im + t, -t⟩, ?_⟩
    apply Q7.ext <;> dsimp only [Q7.mul, Q7.alpha] <;> omega

private theorem Q7.alphaBar_dvd_iff (z : Q7) : Q7.dvd Q7.alphaBar z ↔ 2 ∣ z.re + z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.im, ?_⟩
    dsimp only [Q7.mul, Q7.alphaBar]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨⟨-z.im, t⟩, ?_⟩
    apply Q7.ext <;> dsimp only [Q7.mul, Q7.alphaBar] <;> omega

private theorem Q7.alpha_prime {u v : Q7} (h : Q7.dvd Q7.alpha (Q7.mul u v)) :
    Q7.dvd Q7.alpha u ∨ Q7.dvd Q7.alpha v := by
  simp only [Q7.alpha_dvd_iff] at h ⊢
  have hmod : 2 ∣ u.re * v.re := by
    have hre : (Q7.mul u v).re = u.re * v.re - 2 * u.im * v.im := rfl
    rcases h with ⟨k, hk⟩
    exact ⟨k + u.im * v.im, by linarith⟩
  exact Int.prime_two.dvd_mul.mp hmod

private theorem Q7.alphaBar_prime {u v : Q7} (h : Q7.dvd Q7.alphaBar (Q7.mul u v)) :
    Q7.dvd Q7.alphaBar u ∨ Q7.dvd Q7.alphaBar v := by
  simp only [Q7.alphaBar_dvd_iff] at h ⊢
  have hmod : 2 ∣ (u.re + u.im) * (v.re + v.im) := by
    have hsum : (Q7.mul u v).re + (Q7.mul u v).im =
        (u.re + u.im) * (v.re + v.im) - 2 * u.im * v.im := by
      dsimp only [Q7.mul]
      ring
    rcases h with ⟨k, hk⟩
    exact ⟨k + u.im * v.im, by linarith⟩
  exact Int.prime_two.dvd_mul.mp hmod

private theorem Q7.alpha_pow_dvd_of_mul {u v : Q7} (hnot : ¬ Q7.dvd Q7.alpha u) :
    ∀ k : ℕ, Q7.dvd (Q7.pow Q7.alpha k) (Q7.mul u v) → Q7.dvd (Q7.pow Q7.alpha k) v
  | 0, _ => ⟨v, (Q7.mul_one v).symm⟩
  | k + 1, ⟨q, hq⟩ => by
    have hd1 : Q7.dvd Q7.alpha (Q7.mul u v) :=
      ⟨Q7.mul q (Q7.pow Q7.alpha k), by rw [hq, Q7.pow, Q7.mul_assoc]⟩
    have hdv : Q7.dvd Q7.alpha v := (Q7.alpha_prime hd1).resolve_left hnot
    rcases hdv with ⟨v', rfl⟩
    have hcancel : Q7.mul u v' = Q7.mul q (Q7.pow Q7.alpha k) := by
      apply Q7.mul_left_cancel (a := Q7.alpha) (by dsimp only [Q7.norm, Q7.alpha]; norm_num)
      calc
        Q7.mul Q7.alpha (Q7.mul u v') = Q7.mul u (Q7.mul v' Q7.alpha) := by
          rw [Q7.mul_comm Q7.alpha, Q7.mul_assoc]
        _ = Q7.mul q (Q7.mul (Q7.pow Q7.alpha k) Q7.alpha) := hq
        _ = Q7.mul Q7.alpha (Q7.mul q (Q7.pow Q7.alpha k)) := by
          rw [Q7.mul_comm Q7.alpha, Q7.mul_assoc]
    obtain ⟨w, hw⟩ := Q7.alpha_pow_dvd_of_mul hnot k ⟨q, hcancel⟩
    refine ⟨w, ?_⟩
    rw [hw, Q7.pow, Q7.mul_assoc]

private theorem Q7.alphaBar_pow_dvd_of_mul {u v : Q7} (hnot : ¬ Q7.dvd Q7.alphaBar u) :
    ∀ k : ℕ, Q7.dvd (Q7.pow Q7.alphaBar k) (Q7.mul u v) → Q7.dvd (Q7.pow Q7.alphaBar k) v
  | 0, _ => ⟨v, (Q7.mul_one v).symm⟩
  | k + 1, ⟨q, hq⟩ => by
    have hd1 : Q7.dvd Q7.alphaBar (Q7.mul u v) :=
      ⟨Q7.mul q (Q7.pow Q7.alphaBar k), by rw [hq, Q7.pow, Q7.mul_assoc]⟩
    have hdv : Q7.dvd Q7.alphaBar v := (Q7.alphaBar_prime hd1).resolve_left hnot
    rcases hdv with ⟨v', rfl⟩
    have hcancel : Q7.mul u v' = Q7.mul q (Q7.pow Q7.alphaBar k) := by
      apply Q7.mul_left_cancel (a := Q7.alphaBar) (by dsimp only [Q7.norm, Q7.alphaBar]; norm_num)
      calc
        Q7.mul Q7.alphaBar (Q7.mul u v') = Q7.mul u (Q7.mul v' Q7.alphaBar) := by
          rw [Q7.mul_comm Q7.alphaBar, Q7.mul_assoc]
        _ = Q7.mul q (Q7.mul (Q7.pow Q7.alphaBar k) Q7.alphaBar) := hq
        _ = Q7.mul Q7.alphaBar (Q7.mul q (Q7.pow Q7.alphaBar k)) := by
          rw [Q7.mul_comm Q7.alphaBar, Q7.mul_assoc]
    obtain ⟨w, hw⟩ := Q7.alphaBar_pow_dvd_of_mul hnot k ⟨q, hcancel⟩
    refine ⟨w, ?_⟩
    rw [hw, Q7.pow, Q7.mul_assoc]

private theorem Q7.unit_of_norm_eq_one {u : Q7} (h : Q7.norm u = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ := by
  have h4 : (2 * u.re + u.im) ^ 2 + 7 * u.im ^ 2 = 4 := by
    have : 4 * Q7.norm u = (2 * u.re + u.im) ^ 2 + 7 * u.im ^ 2 := by
      dsimp only [Q7.norm]; ring
    omega
  have him0 : u.im = 0 := by nlinarith [sq_nonneg (2 * u.re + u.im), sq_nonneg u.im]
  have hre_sq : u.re ^ 2 = 1 := by rw [him0] at h4; nlinarith
  rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
  · exact Or.inl (Q7.ext h1 him0)
  · exact Or.inr (Q7.ext hm1 him0)

private theorem Q7.alpha_pow_im_pm_one_of_eq {x m : ℕ} (hodd : Odd x)
    (heq : x ^ 2 + 7 = 4 * 2 ^ m) :
    (Q7.pow Q7.alpha m).im = 1 ∨ (Q7.pow Q7.alpha m).im = -1 := by
  rcases hodd with ⟨t, rfl⟩
  let z : Q7 := ⟨(t : ℤ), 1⟩
  have hnorm_z : Q7.norm z = (2 : ℤ) ^ m := by
    have h4 : 4 * Q7.norm z = ((2 * t + 1 : ℕ) : ℤ) ^ 2 + 7 := by
      dsimp only [z, Q7.norm]
      push_cast
      ring
    have heqZ : ((2 * t + 1 : ℕ) : ℤ) ^ 2 + 7 = 4 * (2 : ℤ) ^ m := by exact_mod_cast heq
    linarith
  have hprod : Q7.mul z (Q7.conj z) = Q7.mul (Q7.pow Q7.alpha m) (Q7.pow Q7.alphaBar m) := by
    have hconj : Q7.conj Q7.alpha = Q7.alphaBar := by apply Q7.ext <;> rfl
    have hna : Q7.norm Q7.alpha = 2 := by dsimp only [Q7.norm, Q7.alpha]; norm_num
    rw [Q7.mul_conj_self, hnorm_z, ← hconj, Q7.pow_mul_pow_conj, hna]
  have hpar : ¬ Q7.dvd Q7.alpha z ∨ ¬ Q7.dvd Q7.alphaBar z := by
    rw [Q7.alpha_dvd_iff, Q7.alphaBar_dvd_iff]
    dsimp only [z]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    omega
  have h2m_ne : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rcases hpar with hna | hnab
  · have hdvd : Q7.dvd (Q7.pow Q7.alpha m) (Q7.conj z) :=
      Q7.alpha_pow_dvd_of_mul hna m ⟨Q7.pow Q7.alphaBar m, by rw [hprod, Q7.mul_comm]⟩
    rcases hdvd with ⟨u, hu⟩
    have hnu : Q7.norm u = 1 := by
      have h1 : Q7.norm (Q7.conj z) = Q7.norm u * Q7.norm (Q7.pow Q7.alpha m) := by
        rw [hu, Q7.norm_mul]
      have hnc : Q7.norm (Q7.conj z) = Q7.norm z := by dsimp only [Q7.norm, Q7.conj]; ring
      have hna_m : Q7.norm (Q7.pow Q7.alpha m) = (2 : ℤ) ^ m := by
        rw [Q7.norm_pow]; dsimp only [Q7.norm, Q7.alpha]; norm_num
      rw [hnc, hnorm_z, hna_m] at h1
      exact mul_right_cancel₀ h2m_ne (by linarith)
    rcases Q7.unit_of_norm_eq_one hnu with rfl | rfl
    · right
      have him := congrArg Q7.im hu
      dsimp only [z, Q7.conj, Q7.mul] at him
      linarith
    · left
      have him := congrArg Q7.im hu
      dsimp only [z, Q7.conj, Q7.mul] at him
      linarith
  · have hdvd : Q7.dvd (Q7.pow Q7.alphaBar m) (Q7.conj z) :=
      Q7.alphaBar_pow_dvd_of_mul hnab m ⟨Q7.pow Q7.alpha m, hprod⟩
    rcases hdvd with ⟨u, hu⟩
    have hnu : Q7.norm u = 1 := by
      have h1 : Q7.norm (Q7.conj z) = Q7.norm u * Q7.norm (Q7.pow Q7.alphaBar m) := by
        rw [hu, Q7.norm_mul]
      have hnc : Q7.norm (Q7.conj z) = Q7.norm z := by dsimp only [Q7.norm, Q7.conj]; ring
      have hnab_m : Q7.norm (Q7.pow Q7.alphaBar m) = (2 : ℤ) ^ m := by
        rw [Q7.norm_pow]; dsimp only [Q7.norm, Q7.alphaBar]; norm_num
      rw [hnc, hnorm_z, hnab_m] at h1
      exact mul_right_cancel₀ h2m_ne (by linarith)
    have hbar_im : (Q7.pow Q7.alphaBar m).im = -(Q7.pow Q7.alpha m).im := by
      have hconj : Q7.conj Q7.alpha = Q7.alphaBar := by apply Q7.ext <;> rfl
      rw [← hconj, ← Q7.conj_pow]
      rfl
    rcases Q7.unit_of_norm_eq_one hnu with rfl | rfl
    · left
      have him := congrArg Q7.im hu
      dsimp only [z, Q7.conj, Q7.mul] at him
      linarith
    · right
      have him := congrArg Q7.im hu
      dsimp only [z, Q7.conj, Q7.mul] at him
      linarith

/-! ### Part 2 — Mod-4 Sign Lock on `(α^m).im` -/

private theorem Q7.alpha_pow_succ_re_im (m : ℕ) :
    (Q7.pow Q7.alpha (m + 1)).re = -2 * (Q7.pow Q7.alpha m).im ∧
    (Q7.pow Q7.alpha (m + 1)).im = (Q7.pow Q7.alpha m).re + (Q7.pow Q7.alpha m).im := by
  constructor <;> dsimp only [Q7.pow, Q7.mul, Q7.alpha] <;> ring

private theorem Q7.alpha_pow_im_rec (m : ℕ) :
    (Q7.pow Q7.alpha (m + 2)).im =
      (Q7.pow Q7.alpha (m + 1)).im - 2 * (Q7.pow Q7.alpha m).im := by
  have h1 := Q7.alpha_pow_succ_re_im m
  have h2 := Q7.alpha_pow_succ_re_im (m + 1)
  linarith

private theorem Q7.alpha_pow_im_mod_four (k : ℕ) :
    (Q7.pow Q7.alpha (2 * k + 2)).im % 4 = 1 ∧ (Q7.pow Q7.alpha (2 * k + 3)).im % 4 = 3 := by
  induction k with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hrec1 := Q7.alpha_pow_im_rec (2 * k + 2)
    have hrec2 := Q7.alpha_pow_im_rec (2 * k + 3)
    have h1 : (Q7.pow Q7.alpha (2 * (k + 1) + 2)).im % 4 = 1 := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      have heq1 : (2 * k + 2) + 1 = 2 * k + 3 := by omega
      rw [heq, hrec1, heq1]
      omega
    have h2 : (Q7.pow Q7.alpha (2 * (k + 1) + 3)).im % 4 = 3 := by
      have heq : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
      rw [heq, hrec2]
      have heq1 : (2 * k + 3) + 1 = 2 * (k + 1) + 2 := by omega
      rw [heq1]
      omega
    exact ⟨h1, h2⟩

private theorem Q7.alpha_pow_im_eq_neg_one_of_odd_ge3 {m : ℕ} (hodd : Odd m) (hm3 : 3 ≤ m)
    (hpm : (Q7.pow Q7.alpha m).im = 1 ∨ (Q7.pow Q7.alpha m).im = -1) :
    (Q7.pow Q7.alpha m).im = -1 := by
  rcases hodd with ⟨r, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have hmod : (Q7.pow Q7.alpha (2 * (r - 1) + 3)).im % 4 = 3 :=
    (Q7.alpha_pow_im_mod_four (r - 1)).2
  have heq : 2 * (r - 1) + 3 = 2 * r + 1 := by omega
  rw [heq] at hmod
  rcases hpm with h1 | hm1
  · rw [h1] at hmod
    omega
  · exact hm1

/-! ### Part 3 — Binomial Expansion in `Zsqrtd (-7)` & Mod-42 Residues -/

private theorem zsqrtd_one_add_sq_eq (m : ℕ) (hm : 1 ≤ m) :
    ((⟨1, 1⟩ : Zsqrtd (-7)) ^ m) =
      ⟨(2 : ℤ) ^ (m - 1) * (2 * (Q7.pow Q7.alpha m).re + (Q7.pow Q7.alpha m).im),
        (2 : ℤ) ^ (m - 1) * (Q7.pow Q7.alpha m).im⟩ := by
  induction m, hm using Nat.le_induction with
  | base =>
    ext <;> dsimp only [Q7.pow, Q7.alpha, Q7.mul] <;> norm_num
  | succ k hk ih =>
    rw [pow_succ, ih]
    have hrec := Q7.alpha_pow_succ_re_im k
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    ext
    · change (2 : ℤ) ^ (k - 1) * (2 * (Q7.pow Q7.alpha k).re + (Q7.pow Q7.alpha k).im) * 1 +
          (-7) * ((2 : ℤ) ^ (k - 1) * (Q7.pow Q7.alpha k).im) * 1 =
        (2 : ℤ) ^ k * (2 * (Q7.pow Q7.alpha (k + 1)).re + (Q7.pow Q7.alpha (k + 1)).im)
      rw [hrec.1, hrec.2]
      have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [← hsub, pow_succ']
      rw [hpow]
      ring
    · change (2 : ℤ) ^ (k - 1) * (2 * (Q7.pow Q7.alpha k).re + (Q7.pow Q7.alpha k).im) * 1 +
          (2 : ℤ) ^ (k - 1) * (Q7.pow Q7.alpha k).im * 1 =
        (2 : ℤ) ^ k * (Q7.pow Q7.alpha (k + 1)).im
      rw [hrec.2]
      have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [← hsub, pow_succ']
      rw [hpow]
      ring

private theorem zsqrtd_sqrt_pow (k : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd (-7)) ^ k).im = if k % 2 = 1 then (-7 : ℤ) ^ (k / 2) else 0 := by
  have hboth : ∀ k : ℕ,
      ((⟨0, 1⟩ : Zsqrtd (-7)) ^ k) =
        if k % 2 = 0 then ⟨(-7 : ℤ) ^ (k / 2), 0⟩ else ⟨0, (-7 : ℤ) ^ (k / 2)⟩ := by
    intro k
    induction k with
    | zero => ext <;> norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      split_ifs with h0 h1 h2
      · omega
      · ext
        · change (-7 : ℤ) ^ (k / 2) * 0 + (-7) * 0 * 1 = 0
          ring
        · change (-7 : ℤ) ^ (k / 2) * 1 + 0 * 0 = (-7 : ℤ) ^ ((k + 1) / 2)
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          rw [hdiv]
          ring
      · ext
        · change 0 * 0 + (-7) * (-7 : ℤ) ^ (k / 2) * 1 = (-7 : ℤ) ^ ((k + 1) / 2)
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          rw [hdiv, pow_succ']
          ring
        · change 0 * 1 + (-7 : ℤ) ^ (k / 2) * 0 = 0
          ring
      · omega
  rw [hboth k]
  split_ifs with h0 h1 h2
  · omega
  · rfl
  · rfl
  · omega

private def nagellBinomSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), if k % 2 = 1 then (m.choose k : ℤ) * (-7 : ℤ) ^ (k / 2) else 0

private theorem two_pow_mul_alpha_im_eq_binomSum {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ (m - 1) * (Q7.pow Q7.alpha m).im = nagellBinomSum m := by
  have h1 := congrArg Zsqrtd.im (zsqrtd_one_add_sq_eq m hm)
  dsimp only at h1
  rw [← h1]
  have hsplit : (⟨1, 1⟩ : Zsqrtd (-7)) = (⟨0, 1⟩ : Zsqrtd (-7)) + 1 := by
    ext <;> norm_num
  rw [hsplit, add_pow]
  have hsum_im : ∀ (s : Finset ℕ) (f : ℕ → Zsqrtd (-7)),
      (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).im + (∑ k ∈ s, f k).im = (f a).im + ∑ k ∈ s, (f k).im
      rw [ih]
  rw [hsum_im]
  unfold nagellBinomSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one]
  have hcast : ∀ n : ℕ, ((n : Zsqrtd (-7))) = ⟨(n : ℤ), 0⟩ := by
    intro n
    induction n with
    | zero => ext <;> rfl
    | succ n ihn =>
      rw [Nat.cast_succ, ihn]
      ext
      · change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); push_cast; ring
      · change (0 : ℤ) + 0 = 0; ring
  rw [hcast]
  change ((⟨0, 1⟩ : Zsqrtd (-7)) ^ k).re * 0 + ((⟨0, 1⟩ : Zsqrtd (-7)) ^ k).im * (m.choose k : ℤ) = _
  rw [mul_zero, zero_add, zsqrtd_sqrt_pow, mul_comm]
  split_ifs <;> ring

private theorem nagellBinomSum_mod_seven {m : ℕ} (hm : 1 ≤ m) :
    nagellBinomSum m ≡ (m : ℤ) [ZMOD 7] := by
  unfold nagellBinomSum
  have h1mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hterm1 : (if 1 % 2 = 1 then (m.choose 1 : ℤ) * (-7 : ℤ) ^ (1 / 2) else 0) = (m : ℤ) := by
    rw [show 1 / 2 = 0 by decide]
    simp only [Nat.choose_one_right, pow_zero, mul_one, ↓reduceIte]
  rw [hterm1]
  have h7dvd : (7 : ℤ) ∣ ∑ k ∈ (Finset.range (m + 1)).erase 1,
      if k % 2 = 1 then (m.choose k : ℤ) * (-7 : ℤ) ^ (k / 2) else 0 := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk_ne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    split_ifs with hodd
    · have hk2 : 1 ≤ k / 2 := by omega
      have hpow : (7 : ℤ) ∣ (-7 : ℤ) ^ (k / 2) := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k / 2 ≠ 0)
        rw [hj, pow_succ']
        exact ⟨-((-7 : ℤ) ^ j), by ring⟩
      exact dvd_mul_of_dvd_right hpow _
    · exact dvd_zero 7
  rcases h7dvd with ⟨t, ht⟩
  rw [ht]
  change ((m : ℤ) + 7 * t) % 7 = (m : ℤ) % 7
  omega

private theorem two_pow_mod_seven_of_mod_three (k : ℕ) :
    (k % 3 = 0 → (2 : ℤ) ^ k % 7 = 1) ∧
    (k % 3 = 1 → (2 : ℤ) ^ k % 7 = 2) ∧
    (k % 3 = 2 → (2 : ℤ) ^ k % 7 = 4) := by
  have h3 : (2 : ℤ) ^ 3 % 7 = 1 := by norm_num
  have hdecomp : (2 : ℤ) ^ k = ((2 : ℤ) ^ 3) ^ (k / 3) * (2 : ℤ) ^ (k % 3) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hpow3 : ((2 : ℤ) ^ 3) ^ (k / 3) % 7 = 1 := by
    induction (k / 3) with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, Int.mul_emod, ih, h3]
      norm_num
  rw [hdecomp, Int.mul_emod, hpow3, one_mul, Int.emod_emod]
  refine ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by rw [h]; norm_num, fun h ↦ by rw [h]; norm_num⟩

private theorem odd_m_mod_42_of_neg_two_pow {m : ℕ} (hodd : Odd m) (hm3 : 3 ≤ m)
    (heq : -(2 : ℤ) ^ (m - 1) = nagellBinomSum m) :
    m % 42 = 3 ∨ m % 42 = 5 ∨ m % 42 = 13 := by
  have hmod7 : (-(2 : ℤ) ^ (m - 1)) % 7 = (m : ℤ) % 7 := by
    rw [heq]
    exact nagellBinomSum_mod_seven (by omega)
  have h2 := two_pow_mod_seven_of_mod_three (m - 1)
  rcases hodd with ⟨r, rfl⟩
  have hsub : (2 * r + 1) - 1 = 2 * r := by omega
  rw [hsub] at hmod7 h2
  have hrem : (2 * r) % 3 = 0 ∨ (2 * r) % 3 = 1 ∨ (2 * r) % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2'
  · have hp := h2.1 h0
    have hm7 : ((2 * r + 1 : ℕ) : ℤ) % 7 = 6 := by omega
    right; right
    omega
  · have hp := h2.2.1 h1
    have hm7 : ((2 * r + 1 : ℕ) : ℤ) % 7 = 5 := by omega
    right; left
    omega
  · have hp := h2.2.2 h2'
    have hm7 : ((2 * r + 1 : ℕ) : ℤ) % 7 = 3 := by omega
    left
    omega

/-! ### Part 4 — 7-adic Skolem Descent (`m ∈ {3, 5, 13}`) -/

private theorem descFactorial_sub_dvd_of_sub_dvd {m m₀ : ℕ} {d : ℤ}
    (hd : d ∣ (m : ℤ) - (m₀ : ℤ)) :
    ∀ k : ℕ, d ∣ (m.descFactorial k : ℤ) - (m₀.descFactorial k : ℤ)
  | 0 => by simp only [Nat.descFactorial_zero, sub_self, dvd_zero]
  | k + 1 => by
    have ih := descFactorial_sub_dvd_of_sub_dvd hd k
    have hstep : ∀ a : ℕ, (a.descFactorial (k + 1) : ℤ) =
        ((a : ℤ) - (k : ℤ)) * (a.descFactorial k : ℤ) := by
      intro a
      by_cases hka : k ≤ a
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hka]
      · have h0 : a.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h0' : a.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0, h0', Nat.cast_zero, mul_zero]
    rw [hstep m, hstep m₀]
    have halg :
        ((m : ℤ) - k) * (m.descFactorial k : ℤ) - ((m₀ : ℤ) - k) * (m₀.descFactorial k : ℤ) =
          ((m : ℤ) - (m₀ : ℤ)) * (m.descFactorial k : ℤ) +
            ((m₀ : ℤ) - k) * ((m.descFactorial k : ℤ) - (m₀.descFactorial k : ℤ)) := by ring
    rw [halg]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right ih _)

private theorem seven_pow_dvd_choose_diff_mul_pow {m m₀ r k : ℕ} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hr : (7 : ℤ) ^ r ∣ (m : ℤ) - (m₀ : ℤ)) :
    (7 : ℤ) ^ (r + 1) ∣ ((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2) := by
  have h7p : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 7) := ⟨h7p⟩
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  set v : ℕ := k.factorial.factorization 7
  have hv_eq : v = multiplicity 7 k.factorial := by
    have hfin : FiniteMultiplicity 7 k.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos k⟩
    exact le_antisymm
      (hfin.le_multiplicity_of_pow_dvd (Nat.ordProj_dvd k.factorial 7))
      ((h7p.pow_dvd_iff_le_factorization hfac_ne).mp (hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl))
  have hv_lt : 6 * v < k := by
    rw [hv_eq]
    have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero (p := 7) (n := k) (by omega)
    simpa only [Nat.reduceSub] using h
  have hv_le : v ≤ k / 2 - 1 := by omega
  set u : ℕ := ordCompl[7] k.factorial
  have hfac_eq : 7 ^ v * u = k.factorial := Nat.ordProj_mul_ordCompl_eq_self k.factorial 7
  have hu_ndvd : ¬ 7 ∣ u := Nat.not_dvd_ordCompl h7p hfac_ne
  have hcop : IsCoprime ((7 : ℤ) ^ (r + 1)) (u : ℤ) := by
    have hnat : Nat.Coprime (7 ^ (r + 1)) u :=
      (h7p.coprime_iff_not_dvd.mpr hu_ndvd).pow_left (r + 1)
    have his := Nat.isCoprime_iff_coprime.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using his
  have hdesc :
      (k.factorial : ℤ) * ((m.choose k : ℤ) - (m₀.choose k : ℤ)) =
        (m.descFactorial k : ℤ) - (m₀.descFactorial k : ℤ) := by
    have h1 : (m.descFactorial k : ℤ) = (k.factorial : ℤ) * (m.choose k : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
    have h2 : (m₀.descFactorial k : ℤ) = (k.factorial : ℤ) * (m₀.choose k : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m₀ k
    linarith
  have hd_desc : (7 : ℤ) ^ r ∣ (m.descFactorial k : ℤ) - (m₀.descFactorial k : ℤ) :=
    descFactorial_sub_dvd_of_sub_dvd hr k
  have hd_neg7 : (7 : ℤ) ^ (k / 2) ∣ (-7 : ℤ) ^ (k / 2) := by
    refine ⟨(-1 : ℤ) ^ (k / 2), ?_⟩
    rw [mul_comm, ← mul_pow]
    norm_num
  have hd_prod :
      (7 : ℤ) ^ (r + k / 2) ∣
        (k.factorial : ℤ) * (((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2)) := by
    rw [← mul_assoc, hdesc, pow_add]
    exact mul_dvd_mul hd_desc hd_neg7
  have hd_split : (7 : ℤ) ^ v * (7 : ℤ) ^ (r + 1) ∣ (7 : ℤ) ^ (r + k / 2) := by
    rw [← pow_add]
    exact pow_dvd_pow (7 : ℤ) (by omega)
  have hd_vu :
      (7 : ℤ) ^ v * (7 : ℤ) ^ (r + 1) ∣
        (7 : ℤ) ^ v * ((u : ℤ) * (((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2))) := by
    have h := dvd_trans hd_split hd_prod
    have hfacZ : (k.factorial : ℤ) = (7 : ℤ) ^ v * (u : ℤ) := by exact_mod_cast hfac_eq.symm
    rw [hfacZ, mul_assoc] at h
    exact h
  have hd_u :
      (7 : ℤ) ^ (r + 1) ∣ (u : ℤ) * (((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2)) :=
    (mul_dvd_mul_iff_left (pow_ne_zero v (by norm_num : (7 : ℤ) ≠ 0))).mp hd_vu
  exact hcop.dvd_of_dvd_mul_left hd_u

private theorem nagellBinomSum_eq_sum_of_le {m₀ m : ℕ} (hle : m₀ ≤ m) :
    nagellBinomSum m₀ =
      ∑ k ∈ Finset.range (m + 1),
        if k % 2 = 1 then (m₀.choose k : ℤ) * (-7 : ℤ) ^ (k / 2) else 0 := by
  unfold nagellBinomSum
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
  have hgt : m₀ < k := by
    rw [Finset.mem_range] at hk_not
    omega
  rw [Nat.choose_eq_zero_of_lt hgt]
  simp only [Nat.cast_zero, zero_mul, ite_self]

private theorem skolem_descent_eq {m m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hle : m₀ ≤ m)
    (hmod42 : m % 42 = m₀ % 42)
    (heq_m : -(2 : ℤ) ^ (m - 1) = nagellBinomSum m)
    (heq_m₀ : -(2 : ℤ) ^ (m₀ - 1) = nagellBinomSum m₀) :
    m = m₀ := by
  by_contra hne
  have hdiff_pos : 0 < m - m₀ := by omega
  have hdiff_ne : m - m₀ ≠ 0 := by omega
  have h7p : Nat.Prime 7 := by norm_num
  have h42_dvd : 42 ∣ m - m₀ := by omega
  have h7_dvd : 7 ∣ m - m₀ := dvd_trans (by decide : 7 ∣ 42) h42_dvd
  have h6_dvd : 6 ∣ m - m₀ := dvd_trans (by decide : 6 ∣ 42) h42_dvd
  set r : ℕ := (m - m₀).factorization 7
  have hr_pos : 1 ≤ r := h7p.factorization_pos_of_dvd hdiff_ne h7_dvd
  have hr_dvd : 7 ^ r ∣ m - m₀ := Nat.ordProj_dvd (m - m₀) 7
  have hr_ndvd : ¬ 7 ^ (r + 1) ∣ m - m₀ := by
    rw [h7p.pow_dvd_iff_le_factorization hdiff_ne]
    omega
  have hcop67 : Nat.Coprime 6 (7 ^ r) := (by decide : Nat.Coprime 6 7).pow_right r
  have h67_dvd : 6 * 7 ^ r ∣ m - m₀ := hcop67.mul_dvd_of_dvd_of_dvd h6_dvd hr_dvd
  obtain ⟨t, ht⟩ := h67_dvd
  have hphi : Nat.totient (7 ^ (r + 1)) = 6 * 7 ^ r := by
    have h := Nat.totient_prime_pow_succ h7p r
    linarith
  have h2pow_mod : 2 ^ (6 * 7 ^ r) ≡ 1 [MOD 7 ^ (r + 1)] := by
    rw [← hphi]
    exact Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 7).pow_right (r + 1))
  have h2_eq_mod : 2 ^ (m - 1) ≡ 2 ^ (m₀ - 1) [MOD 7 ^ (r + 1)] := by
    have hexp : m - 1 = (m₀ - 1) + (6 * 7 ^ r) * t := by omega
    rw [hexp, pow_add 2 (m₀ - 1), pow_mul]
    have h1 := (h2pow_mod.pow t).mul_left (2 ^ (m₀ - 1))
    simpa only [one_pow, mul_one] using h1
  have hlhs_dvd : (7 : ℤ) ^ (r + 1) ∣ (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m₀ - 1)) := by
    have hnat : (7 : ℤ) ^ (r + 1) ∣ ((2 ^ (m - 1) : ℕ) : ℤ) - ((2 ^ (m₀ - 1) : ℕ) : ℤ) := by
      have hmodZ : ((2 ^ (m - 1) : ℕ) : ℤ) ≡ ((2 ^ (m₀ - 1) : ℕ) : ℤ) [ZMOD ((7 ^ (r + 1) : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr h2_eq_mod
      have hdvd := Int.modEq_iff_dvd.mp hmodZ.symm
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdvd
    have hneg : (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m₀ - 1)) =
        -(((2 ^ (m - 1) : ℕ) : ℤ) - ((2 ^ (m₀ - 1) : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hneg]
    exact dvd_neg.mpr hnat
  have hsub_eq :
      (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m₀ - 1)) =
        ((m : ℤ) - (m₀ : ℤ)) +
          ∑ k ∈ (Finset.range (m + 1)).erase 1,
            if k % 2 = 1 then ((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2) else 0 := by
    rw [heq_m, heq_m₀, nagellBinomSum_eq_sum_of_le hle]
    unfold nagellBinomSum
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        ∑ k ∈ Finset.range (m + 1),
            ((if k % 2 = 1 then (m.choose k : ℤ) * (-7 : ℤ) ^ (k / 2) else 0) -
              (if k % 2 = 1 then (m₀.choose k : ℤ) * (-7 : ℤ) ^ (k / 2) else 0)) =
          ∑ k ∈ Finset.range (m + 1),
            if k % 2 = 1 then ((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hcongr]
    have h1mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1mem, show 1 / 2 = 0 by decide]
    simp only [Nat.choose_one_right, pow_zero, mul_one, ↓reduceIte]
  have hr_dvdZ : (7 : ℤ) ^ r ∣ (m : ℤ) - (m₀ : ℤ) := by
    rcases hr_dvd with ⟨c, hc⟩
    refine ⟨(c : ℤ), ?_⟩
    have hcZ : ((m - m₀ : ℕ) : ℤ) = (7 : ℤ) ^ r * (c : ℤ) := by exact_mod_cast hc
    rw [Nat.cast_sub hle] at hcZ
    exact hcZ
  have htail_dvd :
      (7 : ℤ) ^ (r + 1) ∣
        ∑ k ∈ (Finset.range (m + 1)).erase 1,
          if k % 2 = 1 then ((m.choose k : ℤ) - (m₀.choose k : ℤ)) * (-7 : ℤ) ^ (k / 2) else 0 := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk_ne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    split_ifs with hkodd
    · exact seven_pow_dvd_choose_diff_mul_pow (by omega) hkodd hr_dvdZ
    · exact dvd_zero _
  rw [hsub_eq] at hlhs_dvd
  have hm_dvdZ : (7 : ℤ) ^ (r + 1) ∣ (m : ℤ) - (m₀ : ℤ) :=
    (dvd_add_left htail_dvd).mp hlhs_dvd
  have hm_dvdN : 7 ^ (r + 1) ∣ m - m₀ := by
    rw [← Nat.cast_sub hle] at hm_dvdZ
    have hcast : ((7 ^ (r + 1) : ℕ) : ℤ) ∣ ((m - m₀ : ℕ) : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm_dvdZ
    exact Int.ofNat_dvd.mp hcast
  exact hr_ndvd hm_dvdN

private theorem nagell_odd_m_cases {m : ℕ} (hodd : Odd m) (hm3 : 3 ≤ m)
    (heq : -(2 : ℤ) ^ (m - 1) = nagellBinomSum m) :
    m = 3 ∨ m = 5 ∨ m = 13 := by
  have heq3 : -(2 : ℤ) ^ (3 - 1) = nagellBinomSum 3 := by
    unfold nagellBinomSum; decide
  have heq5 : -(2 : ℤ) ^ (5 - 1) = nagellBinomSum 5 := by
    unfold nagellBinomSum; decide
  have heq13 : -(2 : ℤ) ^ (13 - 1) = nagellBinomSum 13 := by
    unfold nagellBinomSum; decide
  rcases odd_m_mod_42_of_neg_two_pow hodd hm3 heq with h3 | h5 | h13
  · left
    exact skolem_descent_eq (by decide) (by omega) (by omega) heq heq3
  · right; left
    exact skolem_descent_eq (by decide) (by omega) (by omega) heq heq5
  · right; right
    exact skolem_descent_eq (by decide) (by omega) (by omega) heq heq13

/-! ### Part 5 — Main Theorems: Ramanujan–Nagell & Prime-Square Mersenne Equation -/

/-- **Ramanujan–Nagell Theorem (1948)**: for all natural numbers `x` and `n ≥ 3`,
`x^2 + 7 = 2^n` holds if and only if
`(x, n) ∈ {(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)}`. -/
theorem ramanujan_nagell_nat {x n : ℕ} (hn : 3 ≤ n) :
    x ^ 2 + 7 = 2 ^ n ↔
      (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
        (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15) := by
  constructor
  · intro heq
    rcases eq_or_ne n 3 with rfl | hn3
    · left
      have hx2 : x ^ 2 = 1 := by omega
      have hx1 : x = 1 := by nlinarith
      exact ⟨hx1, rfl⟩
    · rcases Nat.even_or_odd n with ⟨r, rfl⟩ | hodd_n
      · right; left
        have hr2 : 2 ≤ r := by omega
        have h2r_sq : 2 ^ (r + r) = (2 ^ r) ^ 2 := by rw [pow_add, sq]
        rw [h2r_sq] at heq
        have hx_le : x ≤ 2 ^ r := by
          by_contra hgt
          push Not at hgt
          have hsq : (2 ^ r) ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
          omega
        have hfac : (2 ^ r - x) * (2 ^ r + x) = 7 := by
          have hZ : ((2 ^ r - x : ℕ) : ℤ) * ((2 ^ r + x : ℕ) : ℤ) = 7 := by
            rw [Nat.cast_sub hx_le]
            push_cast
            have heqZ : (x : ℤ) ^ 2 + 7 = ((2 ^ r : ℕ) : ℤ) ^ 2 := by exact_mod_cast heq
            linarith
          exact_mod_cast hZ
        have hdvd : (2 ^ r - x) ∣ 7 := ⟨2 ^ r + x, hfac.symm⟩
        have h7p : Nat.Prime 7 := by norm_num
        rcases h7p.eq_one_or_self_of_dvd _ hdvd with h1 | h7
        · have hsum7 : 2 ^ r + x = 7 := by rw [h1, one_mul] at hfac; exact hfac
          have h2r_eq : 2 ^ r = 4 := by omega
          have hr_eq : r = 2 := by
            have hpow : 2 ^ r = 2 ^ 2 := by omega
            exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) hpow
          subst hr_eq
          exact ⟨by omega, rfl⟩
        · have hsum1 : 2 ^ r + x = 1 := by
            rw [h7] at hfac
            omega
          have hge4 : 4 ≤ 2 ^ r := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr2)
          omega
      · have hn5 : 5 ≤ n := by
          rcases hodd_n with ⟨t, rfl⟩
          omega
        set m : ℕ := n - 2
        have hm3 : 3 ≤ m := by omega
        have hodd_m : Odd m := by
          rcases hodd_n with ⟨t, ht⟩
          exact ⟨t - 1, by omega⟩
        have hx_odd : Odd x := by
          rcases Nat.even_or_odd x with ⟨s, hs⟩ | hxo
          · exfalso
            have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
            rw [← heq, hs] at h2dvd
            have hodd7 : (s + s) ^ 2 + 7 = 2 * (2 * s ^ 2 + 3) + 1 := by ring
            rw [hodd7] at h2dvd
            omega
          · exact hxo
        have heq_m : x ^ 2 + 7 = 4 * 2 ^ m := by
          have hpow : 2 ^ n = 4 * 2 ^ m := by
            have : n = m + 2 := by omega
            rw [this, pow_add]
            ring
          omega
        have hpm := Q7.alpha_pow_im_pm_one_of_eq hx_odd heq_m
        have him_neg1 := Q7.alpha_pow_im_eq_neg_one_of_odd_ge3 hodd_m hm3 hpm
        have hbinom : -(2 : ℤ) ^ (m - 1) = nagellBinomSum m := by
          have h := two_pow_mul_alpha_im_eq_binomSum (by omega : 1 ≤ m)
          rw [him_neg1] at h
          linarith
        rcases nagell_odd_m_cases hodd_m hm3 hbinom with hm3' | hm5' | hm13'
        · right; right; left
          have hn_eq : n = 5 := by omega
          subst hn_eq
          have hx2 : x ^ 2 = 25 := by omega
          exact ⟨by nlinarith, rfl⟩
        · right; right; right; left
          have hn_eq : n = 7 := by omega
          subst hn_eq
          have hx2 : x ^ 2 = 121 := by omega
          exact ⟨by nlinarith, rfl⟩
        · right; right; right; right
          have hn_eq : n = 15 := by omega
          subst hn_eq
          have hx2 : x ^ 2 = 32761 := by omega
          exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Prime-Square Mersenne Equation**: for a prime `q` and `k ≥ 1`,
`σ(q^2) = 2^k - 1` holds if and only if `(q, k) = (2, 3)` (`7 = M_3`)
or `(q, k) = (5, 5)` (`31 = M_5`). -/
theorem sigma_prime_sq_eq_mersenne_iff {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    σ 1 (q ^ 2) = mersenne k ↔ (q = 2 ∧ k = 3) ∨ (q = 5 ∧ k = 5) := by
  have hsig : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
    rw [sigma_apply_prime_pow hq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, mul_one]
  constructor
  · intro heq
    rw [hsig] at heq
    have hrn : (2 * q + 1) ^ 2 + 7 = 2 ^ (k + 2) := by
      have hsucc := succ_mersenne k
      have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      nlinarith
    have hcases := (ramanujan_nagell_nat (by omega : 3 ≤ k + 2)).mp hrn
    rcases hcases with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, hn⟩ | ⟨hx, hn⟩ | ⟨hx, _⟩
    · have hq0 : q = 0 := by omega
      exact absurd hq0 hq.ne_zero
    · have hq1 : q = 1 := by omega
      exact absurd hq1 hq.ne_one
    · left
      exact ⟨by omega, by omega⟩
    · right
      exact ⟨by omega, by omega⟩
    · exfalso
      have hq90 : q = 90 := by omega
      subst hq90
      exact (by norm_num : ¬ Nat.Prime 90) hq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [hsig] <;> norm_num [mersenne]

/-- **Odd Prime-Square Mersenne Equation**: for an odd prime `q` and `k ≥ 1`,
`σ(q^2) = 2^k - 1` has the unique solution `(q, k) = (5, 5)`. -/
theorem sigma_odd_prime_sq_eq_mersenne_iff {q k : ℕ} (hq : q.Prime) (hodd : Odd q) (hk : 1 ≤ k) :
    σ 1 (q ^ 2) = mersenne k ↔ q = 5 ∧ k = 5 := by
  rw [sigma_prime_sq_eq_mersenne_iff hq hk]
  constructor
  · rintro (⟨rfl, _⟩ | h5)
    · exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr hodd)
    · exact h5
  · exact Or.inr

end Strategy.Proofs
