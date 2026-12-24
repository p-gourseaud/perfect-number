module

public import Assumptions.OddPerfect
public import Mathlib.Data.ZMod.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
public import Strategy.Proofs.UniversalFixedExponentAndPell7
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.TopPrimesEngine

/-!
# Parametric 3-Adic Skolem Sieve on Pell-7 (`t ∈ {13, 19, 31, 61, 97}`) and Sharp OPN Upgrades

Formalizes an unconditional, reusable 3-adic Skolem + Euler-criterion sieve for the
Pell-7 Ramanujan–Nagell family `x ^ 2 + 3 = 4 * t * 7 ^ b` and sharpens the OPN bounds
of `UniversalFixedExponentAndPell7.lean`:

1. **Part 1 — Reusable Parametric 3-Adic Skolem Engine in `EisInt`**:
   - `eisenstein_skolem_mod9_killer`
   - `eisenstein_skolem_mod27_killer`
   - `eisenstein_skolem_linear_q_eq_zero`
   - `eisenstein_skolem_val1_q_eq_zero`
2. **Part 2 — Euler-Criterion `ZMod ℓ` Killer (Anti-`IMP-04`/`IMP-14`)**:
   - `zmod_sq_ne_of_euler_criterion`
   - `pell7_legendre_mod_ell_killer`
3. **Part 3 — Universal Eisenstein Norm Splitting for Prime `p = α.norm`**:
   - `eisenstein_norm_prime_factor_split`
   - `eisenstein_pell7_prime_reduce`
4. **Part 4 — Complete Unconditional Classifications (`t ∈ {13, 19, 31, 61, 97}`)**:
   - `ramanujan_nagell_pell7_t13_complete`, `pell_tower_q7_no_odd_prime_t13`
   - `ramanujan_nagell_pell7_t19_complete`, `pell_tower_q7_no_odd_prime_t19_of_b_ge_two`
   - `ramanujan_nagell_pell7_t31_complete`, `pell_tower_q7_no_odd_prime_t31`
   - `ramanujan_nagell_pell7_t61_empty`
   - `ramanujan_nagell_pell7_t97_empty`
5. **Part 5 — Headline OPN Upgrades & Anti-Spoof Filter**:
   - `pell7_locked_t_ge_19_sharp`
   - `pell7_locked_t_ge_37_of_b_ge_two`
   - `pell7_bounded_local_val_breaks_one_third_sharp`
   - `pell7_unconditional_three_tenths_dichotomy_b_ge_eight`
   - `descartesSpoof_pell7_skolem_sieve_filter`

Zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `native_decide`,
zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Part 1 — Reusable Parametric 3-Adic Skolem Engine in `EisInt` -/

private theorem two_mul_add_one_le_three_pow_p7s (t : ℕ) : 2 * t + 1 ≤ 3 ^ t := by
  induction t with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem three_fac_add_two_le_p7s (j : ℕ) (hj : 2 ≤ j) : j.factorization 3 + 2 ≤ j := by
  have hpow : 3 ^ j.factorization 3 ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 3)
  have h2 := two_mul_add_one_le_three_pow_p7s (j.factorization 3)
  rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | hj4
  · have : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  · have : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
    omega
  · omega

private theorem pow3_dvd_pow3_mul_choose_p7s {n j : ℕ} (hn : 1 ≤ n) (hj : 2 ≤ j) :
    3 ^ (n.factorization 3 + 2) ∣ 3 ^ j * n.choose j := by
  by_cases hnj : n < j
  · rw [Nat.choose_eq_zero_of_lt hnj, mul_zero]; exact dvd_zero _
  · have habs : j * n.choose j = n * (n - 1).choose (j - 1) := by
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
      have := three_fac_add_two_le_p7s j hj; omega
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

private theorem pow3_dvd_pow9_mul_choose_ge2_p7s {q j : ℕ} (hq : 1 ≤ q) (hj : 2 ≤ j) :
    3 ^ (q.factorization 3 + 4) ∣ 9 ^ j * q.choose j := by
  have h1 : 3 ^ (q.factorization 3 + 2) ∣ 3 ^ j * q.choose j := pow3_dvd_pow3_mul_choose_p7s hq hj
  have h2 : 3 ^ 2 ∣ 3 ^ j := pow_dvd_pow 3 hj
  have hmul : 3 ^ 2 * 3 ^ (q.factorization 3 + 2) ∣ 3 ^ j * (3 ^ j * q.choose j) :=
    mul_dvd_mul h2 h1
  have hL : 3 ^ 2 * 3 ^ (q.factorization 3 + 2) = 3 ^ (q.factorization 3 + 4) := by
    rw [← pow_add]; congr 1; omega
  have hR : 3 ^ j * (3 ^ j * q.choose j) = 9 ^ j * q.choose j := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rwa [hL, hR] at hmul

private theorem int_pow3_not_dvd_mul_not3_p7s {c : ℤ} {n : ℕ} (hn : 1 ≤ n)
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

private theorem sum_range_split_two_p7s (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), f j =
      f 0 + f 1 + ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 2 ≤ j), f j := by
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

private theorem eisenstein_mul_one_add_nine_delta_pow_b (u : EisInt) (q : ℕ) :
    (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b =
      ∑ j ∈ Finset.range (q + 1),
        ((q.choose j : ℤ) * 9 ^ j) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ j)).b := by
  rw [EisInt.binomial_eis 9 ⟨2, 2⟩ q, EisInt.mul_sum_eis]
  dsimp only [EisInt.sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EisInt.scale_mul_right_eis]
  rfl

private theorem eisenstein_mul_delta_b (u : EisInt) :
    (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 1)).b = 2 * u.a := by
  rw [EisInt.pow_one_eis]
  dsimp only [EisInt.mul]
  ring

/-- **Parametric 3-Adic Skolem Mod-9 Killer**:
with `δ = ⟨2, 2⟩` (`η ^ 3 = 1 + 9 * δ`), if `u.b % 9 ≠ 1` then `(u * (1 + 9 * δ) ^ q).b ≠ 1`
for every `q : ℕ`. -/
theorem eisenstein_skolem_mod9_killer (u : EisInt) (hu : u.b % 9 ≠ 1) (q : ℕ) :
    (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b ≠ 1 := by
  intro heq
  rw [eisenstein_mul_one_add_nine_delta_pow_b, Finset.sum_range_succ'] at heq
  have h0 : ((q.choose 0 : ℤ) * 9 ^ 0) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 0)).b = u.b := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      EisInt.pow, EisInt.mul_one_eis]
  have h9 : (9 : ℤ) ∣ ∑ j ∈ Finset.range q,
      ((q.choose (j + 1) : ℤ) * 9 ^ (j + 1)) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ (j + 1))).b := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [pow_succ]
    exact ⟨(q.choose (j + 1) : ℤ) * 9 ^ j * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ (j + 1))).b, by ring⟩
  rw [h0] at heq
  rcases h9 with ⟨t, ht⟩
  omega

/-- **Parametric 3-Adic Skolem Mod-27 Killer**:
if `(3 : ℤ) ∣ u.a` and `u.b % 27 ≠ 1`, then `(u * (1 + 9 * δ) ^ q).b ≠ 1` for every `q : ℕ`. -/
theorem eisenstein_skolem_mod27_killer (u : EisInt)
    (h3a : (3 : ℤ) ∣ u.a) (hu : u.b % 27 ≠ 1) (q : ℕ) :
    (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b ≠ 1 := by
  intro heq
  rw [eisenstein_mul_one_add_nine_delta_pow_b, Finset.sum_range_succ'] at heq
  have h0 : ((q.choose 0 : ℤ) * 9 ^ 0) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 0)).b = u.b := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      EisInt.pow, EisInt.mul_one_eis]
  have h27 : (27 : ℤ) ∣ ∑ j ∈ Finset.range q,
      ((q.choose (j + 1) : ℤ) * 9 ^ (j + 1)) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ (j + 1))).b := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [zero_add, pow_one, eisenstein_mul_delta_b]
      rcases h3a with ⟨a₀, ha₀⟩
      rw [ha₀]
      exact ⟨(q.choose 1 : ℤ) * 2 * a₀, by ring⟩
    · have hpow : (27 : ℤ) ∣ (9 : ℤ) ^ (j + 1) := by
        have hj2 : j + 1 = (j - 1) + 2 := by omega
        rw [hj2, pow_add]
        exact ⟨3 * (9 : ℤ) ^ (j - 1), by ring⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  rw [h0] at heq
  rcases h27 with ⟨t, ht⟩
  omega

/-- **Parametric 3-Adic Skolem Linear Valuation (`v_3(u.a) = 0`)**:
if `u.b = 1` and `¬ (3 : ℤ) ∣ u.a`, then `(u * (1 + 9 * δ) ^ q).b = 1` forces `q = 0`. -/
theorem eisenstein_skolem_linear_q_eq_zero (u : EisInt)
    (hb : u.b = 1) (h3a : ¬ ((3 : ℤ) ∣ u.a)) (q : ℕ)
    (hq : (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b = 1) :
    q = 0 := by
  by_contra hq0
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  rw [eisenstein_mul_one_add_nine_delta_pow_b, sum_range_split_two_p7s _ hq1] at hq
  have ht0 : ((q.choose 0 : ℤ) * 9 ^ 0) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 0)).b = 1 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      EisInt.pow, EisInt.mul_one_eis, hb]
  have ht1 : ((q.choose 1 : ℤ) * 9 ^ 1) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 1)).b =
      (2 * u.a) * (3 : ℤ) ^ 2 * (q : ℤ) := by
    rw [Nat.choose_one_right, pow_one, eisenstein_mul_delta_b]
    ring
  have hdvd_tail : (3 : ℤ) ^ (q.factorization 3 + 2 + 1) ∣
      ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ 2 ≤ j),
        ((q.choose j : ℤ) * 9 ^ j) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ j)).b := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have hnat : 3 ^ (q.factorization 3 + 3) ∣ 9 ^ j * q.choose j :=
      dvd_trans (pow_dvd_pow 3 (by omega)) (pow3_dvd_pow9_mul_choose_ge2_p7s hq1 hj2)
    have hz : (3 : ℤ) ^ (q.factorization 3 + 2 + 1) ∣ ((9 ^ j * q.choose j : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_pow, show ((9 : ℕ) : ℤ) = 9 by rfl, mul_comm] at hz
    exact dvd_mul_of_dvd_left hz _
  rw [ht0, ht1] at hq
  have hdvd_main : (3 : ℤ) ^ (q.factorization 3 + 2 + 1) ∣ (2 * u.a) * (3 : ℤ) ^ 2 * (q : ℤ) := by
    rcases hdvd_tail with ⟨t, ht⟩
    exact ⟨-t, by linarith⟩
  have h3_ndvd : ¬ (3 : ℤ) ∣ 2 * u.a := by
    intro hd
    have h3pr : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases h3pr.dvd_or_dvd hd with h2 | ha
    · exact (by decide : ¬ (3 : ℤ) ∣ 2) h2
    · exact h3a ha
  exact int_pow3_not_dvd_mul_not3_p7s hq1 h3_ndvd hdvd_main

/-- **Parametric 3-Adic Skolem Valuation-1 (`v_3(u.a) = 1`)**:
if `u.b = 1`, `(3 : ℤ) ∣ u.a`, and `¬ (9 : ℤ) ∣ u.a`, then `(u * (1 + 9 * δ) ^ q).b = 1`
forces `q = 0` (since `v_3(18 * u.a * q) = 3 + v_3(q)` while `3 ^ (4 + v_3(q))` divides every
`j ≥ 2` binomial term!). -/
theorem eisenstein_skolem_val1_q_eq_zero (u : EisInt)
    (hb : u.b = 1) (h3a : (3 : ℤ) ∣ u.a) (h9a : ¬ ((9 : ℤ) ∣ u.a)) (q : ℕ)
    (hq : (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b = 1) :
    q = 0 := by
  by_contra hq0
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  rcases h3a with ⟨a₀, ha₀⟩
  have h3a₀ : ¬ (3 : ℤ) ∣ a₀ := fun ⟨k, hk⟩ ↦ h9a ⟨k, by rw [ha₀, hk]; ring⟩
  rw [eisenstein_mul_one_add_nine_delta_pow_b, sum_range_split_two_p7s _ hq1] at hq
  have ht0 : ((q.choose 0 : ℤ) * 9 ^ 0) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 0)).b = 1 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      EisInt.pow, EisInt.mul_one_eis, hb]
  have ht1 : ((q.choose 1 : ℤ) * 9 ^ 1) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ 1)).b =
      (2 * a₀) * (3 : ℤ) ^ 3 * (q : ℤ) := by
    rw [Nat.choose_one_right, pow_one, eisenstein_mul_delta_b, ha₀]
    ring
  have hdvd_tail : (3 : ℤ) ^ (q.factorization 3 + 3 + 1) ∣
      ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ 2 ≤ j),
        ((q.choose j : ℤ) * 9 ^ j) * (EisInt.mul u (EisInt.pow ⟨2, 2⟩ j)).b := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have hnat := pow3_dvd_pow9_mul_choose_ge2_p7s hq1 hj2
    have hz : (3 : ℤ) ^ (q.factorization 3 + 3 + 1) ∣ ((9 ^ j * q.choose j : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_pow, show ((9 : ℕ) : ℤ) = 9 by rfl, mul_comm] at hz
    exact dvd_mul_of_dvd_left hz _
  rw [ht0, ht1] at hq
  have hdvd_main : (3 : ℤ) ^ (q.factorization 3 + 3 + 1) ∣ (2 * a₀) * (3 : ℤ) ^ 3 * (q : ℤ) := by
    rcases hdvd_tail with ⟨t, ht⟩
    exact ⟨-t, by linarith⟩
  have h3_ndvd : ¬ (3 : ℤ) ∣ 2 * a₀ := by
    intro hd
    have h3pr : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases h3pr.dvd_or_dvd hd with h2 | ha
    · exact (by decide : ¬ (3 : ℤ) ∣ 2) h2
    · exact h3a₀ ha
  exact int_pow3_not_dvd_mul_not3_p7s hq1 h3_ndvd hdvd_main

/-! ### Part 2 — Euler-Criterion `ZMod ℓ` Killer (Anti-`IMP-04`/`IMP-14`) -/

/-- **Euler-Criterion Quadratic Non-Residue Killer**:
for any odd prime `ℓ`, if `a ^ ((ℓ - 1) / 2) = -1` in `ZMod ℓ`, then `a` is not a square
in `ZMod ℓ`. -/
theorem zmod_sq_ne_of_euler_criterion {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : Odd ℓ)
    (a : ZMod ℓ) (heul : a ^ ((ℓ - 1) / 2) = -1) :
    ∀ y : ZMod ℓ, y ^ 2 ≠ a := by
  intro y hy
  have hℓ_pr : ℓ.Prime := Fact.out
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨k, hk⟩; have := hℓ_pr.two_le; omega
  have hhalf : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by rcases hℓ_odd with ⟨k, hk⟩; omega
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow (by decide : 2 ≠ 0)] at hy
    rw [← hy, zero_pow (by omega : (ℓ - 1) / 2 ≠ 0)] at heul
    have h10 : (1 : ZMod ℓ) = 0 := by
      have := congrArg (fun z : ZMod ℓ ↦ z + 1) heul
      simpa only [zero_add, neg_add_cancel] using this
    exact one_ne_zero h10
  have hflt : y ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have heq : (1 : ZMod ℓ) = -1 := by
    calc (1 : ZMod ℓ) = y ^ (ℓ - 1) := hflt.symm
      _ = y ^ (2 * ((ℓ - 1) / 2)) := by rw [hhalf]
      _ = (y ^ 2) ^ ((ℓ - 1) / 2) := by rw [pow_mul]
      _ = a ^ ((ℓ - 1) / 2) := by rw [hy]
      _ = -1 := heul
  have h20 : ((2 : ℕ) : ZMod ℓ) = 0 := by
    have := congrArg (fun z : ZMod ℓ ↦ z + 1) heq
    simpa only [Nat.cast_ofNat, neg_add_cancel, show (1 : ZMod ℓ) + 1 = 2 by ring] using this
  have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h20
  have := Nat.le_of_dvd (by decide) hℓ2
  omega

/-- **Periodic `ZMod ℓ` Killer for `x ^ 2 + 3 = 4 * t * 7 ^ b`**:
if `7 ^ d % ℓ = 1`, `b % d = r₀`, and `y ^ 2 + 3 ≠ 4 * t * 7 ^ r₀` has no solution in
`ZMod ℓ`, then `x ^ 2 + 3 ≠ 4 * t * 7 ^ b` for all `x : ℕ`. -/
theorem pell7_legendre_mod_ell_killer {ℓ d r₀ t b : ℕ}
    (h7d : 7 ^ d % ℓ = 1) (hb : b % d = r₀)
    (hno : ∀ y : ZMod ℓ, y ^ 2 + 3 ≠ 4 * (t : ZMod ℓ) * (7 : ZMod ℓ) ^ r₀) :
    ∀ x : ℕ, x ^ 2 + 3 ≠ 4 * t * 7 ^ b := by
  intro x hx
  have h1mod : 1 % ℓ = 1 := by
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with rfl | rfl | h2
    · rfl
    · simp only [Nat.mod_one] at h7d; omega
    · exact Nat.mod_eq_of_lt h2
  have hmod : 7 ^ d ≡ 1 [MOD ℓ] := by change 7 ^ d % ℓ = 1 % ℓ; rw [h7d, h1mod]
  have h7z : (7 : ZMod ℓ) ^ d = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (7 ^ d) 1 ℓ).mpr hmod
  have h7b : (7 : ZMod ℓ) ^ b = (7 : ZMod ℓ) ^ r₀ := by
    have hdiv : b = d * (b / d) + r₀ := by rw [← hb]; exact (Nat.div_add_mod b d).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, h7z, one_pow, one_mul]
  have hcast : ((x ^ 2 + 3 : ℕ) : ZMod ℓ) = ((4 * t * 7 ^ b : ℕ) : ZMod ℓ) := by rw [hx]
  push_cast at hcast
  rw [h7b] at hcast
  exact hno (x : ZMod ℓ) hcast

/-! ### Part 3 — Universal Eisenstein Norm Splitting for Prime `p = α.norm` -/

private theorem eis_mul_conj_self (x : EisInt) :
    EisInt.mul x (EisInt.conj x) = EisInt.scale x.norm EisInt.one := by
  apply EisInt.ext_eq <;> dsimp only [EisInt.mul, EisInt.conj, EisInt.scale, EisInt.norm, EisInt.one] <;>
    ring

private theorem eis_scale_cancel {c : ℤ} (hc : c ≠ 0) {x y : EisInt}
    (h : EisInt.scale c x = EisInt.scale c y) : x = y := by
  have ha : c * x.a = c * y.a := congrArg EisInt.a h
  have hb : c * x.b = c * y.b := congrArg EisInt.b h
  exact EisInt.ext_eq (mul_left_cancel₀ hc ha) (mul_left_cancel₀ hc hb)

/-- **Universal Eisenstein Norm Prime Factor Splitting**:
for ANY prime `p = α.norm` and any `z : EisInt` with `z.norm = p * 7 ^ b` and `z.b = 1`,
`z` factors as `w * α` or `w * conj α` with `w.norm = 7 ^ b` and `¬ (7 ∣ w.a ∧ 7 ∣ w.b)`. -/
theorem eisenstein_norm_prime_factor_split {p b : ℕ} (hp : p.Prime) (α z : EisInt)
    (hα : α.norm = (p : ℤ)) (hz_norm : z.norm = (p : ℤ) * 7 ^ b) (hz_b : z.b = 1) :
    ∃ w : EisInt,
      (z = EisInt.mul w α ∨ z = EisInt.mul w (EisInt.conj α)) ∧
      w.norm = 7 ^ b ∧ ¬ ((7 : ℤ) ∣ w.a ∧ (7 : ℤ) ∣ w.b) := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa only [Int.natAbs_natCast] using hp)
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set x₁ := EisInt.mul z (EisInt.conj α)
  set x₂ := EisInt.mul z α
  have hprod_id : x₁.b * x₂.b = z.b ^ 2 * α.norm - α.b ^ 2 * z.norm := by
    dsimp only [x₁, x₂, EisInt.mul, EisInt.conj, EisInt.norm]; ring
  have hp_dvd_prod : (p : ℤ) ∣ x₁.b * x₂.b := by
    rw [hprod_id, hα, hz_norm]
    exact ⟨z.b ^ 2 - α.b ^ 2 * 7 ^ b, by ring⟩
  have hnot7_of_mul : ∀ (w β : EisInt), z = EisInt.mul w β → ¬ ((7 : ℤ) ∣ w.a ∧ (7 : ℤ) ∣ w.b) := by
    intro w β hz_eq ⟨⟨ua, hua⟩, ⟨ub, hub⟩⟩
    have h7b : (7 : ℤ) ∣ z.b := by
      rw [hz_eq]; dsimp only [EisInt.mul]; rw [hua, hub]
      exact ⟨ua * β.b + ub * β.a - ub * β.b, by ring⟩
    rw [hz_b] at h7b; omega
  rcases hpZ.dvd_or_dvd hp_dvd_prod with h1 | h2
  · have hx1_norm : (p : ℤ) ∣ x₁.norm := by
      rw [show x₁.norm = z.norm * (EisInt.conj α).norm from EisInt.norm_mul_eis z (EisInt.conj α),
        EisInt.norm_conj_eis, hα]
      exact dvd_mul_left (p : ℤ) z.norm
    have hp_dvd_a2 : (p : ℤ) ∣ x₁.a ^ 2 := by
      rcases h1 with ⟨kb, hkb⟩
      rcases hx1_norm with ⟨kn, hkn⟩
      dsimp only [EisInt.norm] at hkn
      exact ⟨kn + x₁.a * kb - p * kb ^ 2, by rw [hkb] at hkn; linarith⟩
    have hp_dvd_a : (p : ℤ) ∣ x₁.a := hpZ.dvd_of_dvd_pow hp_dvd_a2
    rcases hp_dvd_a with ⟨wa, hwa⟩
    rcases h1 with ⟨wb, hwb⟩
    let w : EisInt := ⟨wa, wb⟩
    have hx1_eq : x₁ = EisInt.scale (p : ℤ) w := EisInt.ext_eq hwa hwb
    have hz_eq : z = EisInt.mul w α := by
      apply eis_scale_cancel hp_ne
      calc EisInt.scale (p : ℤ) z = EisInt.scale α.norm (EisInt.mul z EisInt.one) := by
              rw [hα, EisInt.mul_one_eis]
        _ = EisInt.mul z (EisInt.scale α.norm EisInt.one) := (EisInt.scale_mul_right_eis ..).symm
        _ = EisInt.mul z (EisInt.mul (EisInt.conj α) α) := by
              rw [EisInt.mul_comm_eis (EisInt.conj α) α, eis_mul_conj_self]
        _ = EisInt.mul x₁ α := (EisInt.mul_assoc_eis z (EisInt.conj α) α).symm
        _ = EisInt.mul (EisInt.scale (p : ℤ) w) α := by rw [hx1_eq]
        _ = EisInt.scale (p : ℤ) (EisInt.mul w α) := EisInt.scale_mul_left_eis ..
    have hw_norm : w.norm = 7 ^ b := by
      have hmul : (p : ℤ) * w.norm = (p : ℤ) * 7 ^ b := by
        calc (p : ℤ) * w.norm = w.norm * α.norm := by rw [hα, mul_comm]
          _ = (EisInt.mul w α).norm := (EisInt.norm_mul_eis w α).symm
          _ = z.norm := by rw [← hz_eq]
          _ = (p : ℤ) * 7 ^ b := hz_norm
      exact mul_left_cancel₀ hp_ne hmul
    exact ⟨w, Or.inl hz_eq, hw_norm, hnot7_of_mul w α hz_eq⟩
  · have hx2_norm : (p : ℤ) ∣ x₂.norm := by
      rw [show x₂.norm = z.norm * α.norm from EisInt.norm_mul_eis z α, hα]
      exact dvd_mul_left (p : ℤ) z.norm
    have hp_dvd_a2 : (p : ℤ) ∣ x₂.a ^ 2 := by
      rcases h2 with ⟨kb, hkb⟩
      rcases hx2_norm with ⟨kn, hkn⟩
      dsimp only [EisInt.norm] at hkn
      exact ⟨kn + x₂.a * kb - p * kb ^ 2, by rw [hkb] at hkn; linarith⟩
    have hp_dvd_a : (p : ℤ) ∣ x₂.a := hpZ.dvd_of_dvd_pow hp_dvd_a2
    rcases hp_dvd_a with ⟨wa, hwa⟩
    rcases h2 with ⟨wb, hwb⟩
    let w : EisInt := ⟨wa, wb⟩
    have hx2_eq : x₂ = EisInt.scale (p : ℤ) w := EisInt.ext_eq hwa hwb
    have hz_eq : z = EisInt.mul w (EisInt.conj α) := by
      apply eis_scale_cancel hp_ne
      calc EisInt.scale (p : ℤ) z = EisInt.scale α.norm (EisInt.mul z EisInt.one) := by
              rw [hα, EisInt.mul_one_eis]
        _ = EisInt.mul z (EisInt.scale α.norm EisInt.one) := (EisInt.scale_mul_right_eis ..).symm
        _ = EisInt.mul z (EisInt.mul α (EisInt.conj α)) := by rw [eis_mul_conj_self]
        _ = EisInt.mul x₂ (EisInt.conj α) := (EisInt.mul_assoc_eis z α (EisInt.conj α)).symm
        _ = EisInt.mul (EisInt.scale (p : ℤ) w) (EisInt.conj α) := by rw [hx2_eq]
        _ = EisInt.scale (p : ℤ) (EisInt.mul w (EisInt.conj α)) := EisInt.scale_mul_left_eis ..
    have hw_norm : w.norm = 7 ^ b := by
      have hmul : (p : ℤ) * w.norm = (p : ℤ) * 7 ^ b := by
        calc (p : ℤ) * w.norm = w.norm * (EisInt.conj α).norm := by
                rw [EisInt.norm_conj_eis, hα, mul_comm]
          _ = (EisInt.mul w (EisInt.conj α)).norm := (EisInt.norm_mul_eis w (EisInt.conj α)).symm
          _ = z.norm := by rw [← hz_eq]
          _ = (p : ℤ) * 7 ^ b := hz_norm
      exact mul_left_cancel₀ hp_ne hmul
    exact ⟨w, Or.inr hz_eq, hw_norm, hnot7_of_mul w (EisInt.conj α) hz_eq⟩

/-- **Universal Reduction of `x ^ 2 + 3 = 4 * p * 7 ^ b` to the Parametric Skolem Form**:
for any prime `p = α.norm`, any solution `(x, b)` produces `β ∈ {α, conj α}`, `s ∈ {1, -1}`,
`r < 3` such that `(u * (1 + 9 * δ) ^ (b / 3)).b = 1` where
`u = s * β * ω ^ r * η ^ (b % 3)`. -/
theorem eisenstein_pell7_prime_reduce {p : ℕ} (hp : p.Prime) (α : EisInt)
    (hα : α.norm = (p : ℤ)) {x b : ℕ} (heq : x ^ 2 + 3 = 4 * p * 7 ^ b) :
    ∃ (β : EisInt) (s : ℤ) (r : ℕ),
      (β = α ∨ β = EisInt.conj α) ∧ (s = 1 ∨ s = -1) ∧ r < 3 ∧
      let η : EisInt := EisInt.add EisInt.one (EisInt.scale 3 (EisInt.pow EisInt.omega 2))
      let u : EisInt := EisInt.scale s
        (EisInt.mul (EisInt.mul β (EisInt.pow EisInt.omega r)) (EisInt.pow η (b % 3)))
      (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) (b / 3))).b = 1 := by
  have hx_odd : x % 2 = 1 := by
    have h2 : x ^ 2 % 2 = 1 := by
      have hev : x ^ 2 + 3 = 2 * (2 * p * 7 ^ b) := by linarith
      omega
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [Nat.pow_mod, h] at h2; norm_num at h2
    · exact h
  set y : ℕ := (x - 1) / 2
  have hx_eq : x = 2 * y + 1 := by omega
  let z : EisInt := ⟨(y : ℤ) + 1, 1⟩
  have hz_norm : z.norm = (p : ℤ) * 7 ^ b := by
    dsimp only [z, EisInt.norm]
    have h4 : (4 : ℤ) * (((y : ℤ) + 1) ^ 2 - ((y : ℤ) + 1) * 1 + 1 ^ 2) = 4 * (p : ℤ) * 7 ^ b := by
      have h1 : ((2 * y + 1) ^ 2 + 3 : ℤ) = 4 * (p : ℤ) * 7 ^ b := by
        have : (2 * y + 1) ^ 2 + 3 = 4 * p * 7 ^ b := by rwa [← hx_eq]
        exact_mod_cast this
      linarith
    linarith
  obtain ⟨w, hz_fac, hw_norm, hw_ndvd7⟩ :=
    eisenstein_norm_prime_factor_split hp α z hα hz_norm rfl
  obtain ⟨s, k, hs, _, hw_cls⟩ := eisenstein_norm_pow_seven_classification b w hw_norm hw_ndvd7
  set η : EisInt := EisInt.add EisInt.one (EisInt.scale 3 (EisInt.pow EisInt.omega 2))
  have hpi_eta : ∀ (β : EisInt) (s' : ℤ) (k' : ℕ),
      (β = α ∨ β = EisInt.conj α) → (s' = 1 ∨ s' = -1) →
      (EisInt.mul (EisInt.scale s'
        (EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b))) β).b = 1 →
      ∃ (β' : EisInt) (s'' : ℤ) (r : ℕ),
        (β' = α ∨ β' = EisInt.conj α) ∧ (s'' = 1 ∨ s'' = -1) ∧ r < 3 ∧
        (EisInt.mul (EisInt.scale s''
          (EisInt.mul (EisInt.mul β' (EisInt.pow EisInt.omega r)) (EisInt.pow η (b % 3))))
          (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) (b / 3))).b = 1 := by
    intro β s' k' hβ hs' h1
    refine ⟨β, s', (k' + b) % 3, hβ, hs', Nat.mod_lt _ (by decide), ?_⟩
    have hb_div : b = b % 3 + 3 * (b / 3) := by omega
    have hηb : EisInt.pow η b =
        EisInt.mul (EisInt.pow η (b % 3))
          (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) (b / 3)) := by
      conv_lhs => rw [hb_div]
      rw [EisInt.pow_add_eis, EisInt.pow_mul_eis, EisInt.eta_pow_three_eis]
    have hrew : EisInt.mul (EisInt.scale s'
          (EisInt.mul (EisInt.pow EisInt.omega k') (EisInt.pow EisInt.pi b))) β =
        EisInt.mul (EisInt.scale s'
          (EisInt.mul (EisInt.mul β (EisInt.pow EisInt.omega ((k' + b) % 3))) (EisInt.pow η (b % 3))))
          (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) (b / 3)) := by
      rw [EisInt.pi_eq_omega_mul_eta_eis, EisInt.mul_pow_eis, ← EisInt.mul_assoc_eis,
        ← EisInt.pow_add_eis, EisInt.omega_pow_mod_three_eis, hηb,
        EisInt.scale_mul_left_eis, EisInt.scale_mul_left_eis]
      congr 1
      rw [EisInt.mul_comm_eis _ β, ← EisInt.mul_assoc_eis, ← EisInt.mul_assoc_eis,
        EisInt.mul_assoc_eis β, EisInt.mul_assoc_eis β]
    rwa [← hrew]
  -- Unify `hz_fac` into `∃ β, (β = α ∨ β = conj α) ∧ z = mul w β`.
  have hex_β : ∃ β : EisInt, (β = α ∨ β = EisInt.conj α) ∧ z = EisInt.mul w β := by
    rcases hz_fac with h | h
    · exact ⟨α, Or.inl rfl, h⟩
    · exact ⟨EisInt.conj α, Or.inr rfl, h⟩
  obtain ⟨β, hβ, hz_eq⟩ := hex_β
  rcases hw_cls with hw_pi | hw_conj
  · refine hpi_eta β s k hβ hs ?_
    rw [← hw_pi, ← hz_eq]
  · -- Take `-conj z` which has `.b = 1` and turns `conj pi` into `pi`!
    have hβ' : EisInt.conj β = α ∨ EisInt.conj β = EisInt.conj α := by
      rcases hβ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (EisInt.conj_conj_eis α)
    have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> omega
    refine hpi_eta (EisInt.conj β) (-s) (2 * k) hβ' hs' ?_
    have hcom : EisInt.conj EisInt.omega = EisInt.pow EisInt.omega 2 := by
      apply EisInt.ext_eq <;> decide
    have hcz_eq : EisInt.scale (-1) (EisInt.conj z) =
        EisInt.mul (EisInt.scale (-s)
          (EisInt.mul (EisInt.pow EisInt.omega (2 * k)) (EisInt.pow EisInt.pi b)))
          (EisInt.conj β) := by
      rw [hz_eq, hw_conj, EisInt.conj_mul_eis, EisInt.conj_scale_eis, EisInt.conj_mul_eis,
        EisInt.conj_pow_eis, EisInt.conj_pow_eis, EisInt.conj_conj_eis, hcom, ← EisInt.pow_mul_eis,
        EisInt.scale_mul_left_eis, EisInt.scale_scale_eis, EisInt.scale_mul_left_eis]
      have : (-1 : ℤ) * s = -s := by ring
      rw [this]
    rw [← hcz_eq]
    rfl

/-! ### Part 4 — Complete Unconditional Classifications (`t ∈ {13, 19, 31, 61, 97}`) -/

private theorem eisenstein_skolem_kill (u : EisInt) (q : ℕ)
    (hq : (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b = 1)
    (hkill : u.b % 9 ≠ 1 ∨ (u.a % 3 = 0 ∧ u.b % 27 ≠ 1)) : False := by
  rcases hkill with h9 | ⟨h3, h27⟩
  · exact eisenstein_skolem_mod9_killer u h9 q hq
  · exact eisenstein_skolem_mod27_killer u ⟨u.a / 3, by omega⟩ h27 q hq

private theorem eisenstein_skolem_force_zero (u : EisInt) (q : ℕ)
    (hq : (EisInt.mul u (EisInt.pow (EisInt.add EisInt.one (EisInt.scale 9 ⟨2, 2⟩)) q)).b = 1)
    (hcond : u.b % 9 ≠ 1 ∨ (u.a % 3 = 0 ∧ u.b % 27 ≠ 1) ∨ (u.b = 1 ∧ u.a % 9 ≠ 0)) :
    q = 0 := by
  rcases hcond with h9 | ⟨h3, h27⟩ | ⟨hb1, h9a⟩
  · exact False.elim (eisenstein_skolem_mod9_killer u h9 q hq)
  · exact False.elim (eisenstein_skolem_mod27_killer u ⟨u.a / 3, by omega⟩ h27 q hq)
  · by_cases h3a : (3 : ℤ) ∣ u.a
    · exact eisenstein_skolem_val1_q_eq_zero u hb1 h3a (fun ⟨k, hk⟩ ↦ h9a (by omega)) q hq
    · exact eisenstein_skolem_linear_q_eq_zero u hb1 h3a q hq

private theorem pell7_euler_killer {ℓ d r₀ t b : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (h7d : 7 ^ d % ℓ = 1) (hb : b % d = r₀)
    (heul : (4 * (t : ZMod ℓ) * (7 : ZMod ℓ) ^ r₀ - 3) ^ ((ℓ - 1) / 2) = -1) :
    ∀ x : ℕ, x ^ 2 + 3 ≠ 4 * t * 7 ^ b := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine pell7_legendre_mod_ell_killer h7d hb fun y hy ↦ ?_
  exact zmod_sq_ne_of_euler_criterion hℓ_odd (4 * (t : ZMod ℓ) * (7 : ZMod ℓ) ^ r₀ - 3) heul y
    (eq_sub_of_add_eq hy)

/-- **Complete Unconditional Classification for `t = 13`**:
the ONLY solutions in `ℕ × ℕ` to `x ^ 2 + 3 = 52 * 7 ^ b` are `(7, 0)` and `(19, 1)`. -/
theorem ramanujan_nagell_pell7_t13_complete (x b : ℕ) :
    x ^ 2 + 3 = 52 * 7 ^ b ↔ (x = 7 ∧ b = 0) ∨ (x = 19 ∧ b = 1) := by
  constructor
  · intro heq
    have h13 : x ^ 2 + 3 = 4 * 13 * 7 ^ b := by linarith
    obtain ⟨β, s, r, hβ, hs, hr3, hsk⟩ :=
      eisenstein_pell7_prime_reduce (by decide : Nat.Prime 13) ⟨4, 1⟩ (by decide) h13
    dsimp only at hsk
    have hb_in : b = 0 ∨ b = 1 := by
      rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hrem | hrem | hrem
      · rw [hrem] at hsk
        have hq0 : b / 3 = 0 := by
          rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            exact eisenstein_skolem_force_zero _ _ hsk (by decide)
        left; omega
      · rw [hrem] at hsk
        have hq0 : b / 3 = 0 := by
          rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            exact eisenstein_skolem_force_zero _ _ hsk (by decide)
        right; omega
      · rw [hrem] at hsk
        exfalso
        rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
          exact eisenstein_skolem_kill _ _ hsk (by decide)
    rcases hb_in with rfl | rfl
    · left; exact ⟨by nlinarith, rfl⟩
    · right; exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Corollary (`t = 13`, ALL `b ≥ 1`)**:
NO prime `r` satisfies `r ^ 2 + r + 1 = 13 * 7 ^ b` for any `b ≥ 1`
(since the unique `b ≥ 1` integer solution has `2 * r + 1 = 19 ⇒ r = 9`, composite!). -/
theorem pell_tower_q7_no_odd_prime_t13 (r b : ℕ) (hr : r.Prime) (hb : 1 ≤ b) :
    r ^ 2 + r + 1 ≠ 13 * 7 ^ b := by
  intro heq
  have h4 : (2 * r + 1) ^ 2 + 3 = 52 * 7 ^ b := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  rcases (ramanujan_nagell_pell7_t13_complete (2 * r + 1) b).mp h4 with ⟨_, hb0⟩ | ⟨hx, _⟩
  · omega
  · have : r = 9 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 9) hr

/-- **Complete Unconditional Classification for `t = 19`**:
the ONLY solutions in `ℕ × ℕ` to `x ^ 2 + 3 = 76 * 7 ^ b` are `(23, 1)` and `(61, 2)`. -/
theorem ramanujan_nagell_pell7_t19_complete (x b : ℕ) :
    x ^ 2 + 3 = 76 * 7 ^ b ↔ (x = 23 ∧ b = 1) ∨ (x = 61 ∧ b = 2) := by
  constructor
  · intro heq
    have h19 : x ^ 2 + 3 = 4 * 19 * 7 ^ b := by linarith
    obtain ⟨β, s, r, hβ, hs, hr3, hsk⟩ :=
      eisenstein_pell7_prime_reduce (by decide : Nat.Prime 19) ⟨5, 2⟩ (by decide) h19
    dsimp only at hsk
    have hb_in : b = 1 ∨ b = 2 := by
      rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hrem | hrem | hrem
      · rw [hrem] at hsk
        exfalso
        rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
          exact eisenstein_skolem_kill _ _ hsk (by decide)
      · rw [hrem] at hsk
        have hq0 : b / 3 = 0 := by
          rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            exact eisenstein_skolem_force_zero _ _ hsk (by decide)
        left; omega
      · rw [hrem] at hsk
        have hq0 : b / 3 = 0 := by
          rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            exact eisenstein_skolem_force_zero _ _ hsk (by decide)
        right; omega
    rcases hb_in with rfl | rfl
    · left; exact ⟨by nlinarith, rfl⟩
    · right; exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Corollary (`t = 19`, ALL `b ≥ 2`)**:
NO prime `r` satisfies `r ^ 2 + r + 1 = 19 * 7 ^ b` for any `b ≥ 2`
(sharp at `b = 1, r = 11` via `descartesSpoof`; for `b = 2`, `2 * r + 1 = 61 ⇒ r = 30`, even!). -/
theorem pell_tower_q7_no_odd_prime_t19_of_b_ge_two (r b : ℕ) (hr : r.Prime) (hb : 2 ≤ b) :
    r ^ 2 + r + 1 ≠ 19 * 7 ^ b := by
  intro heq
  have h4 : (2 * r + 1) ^ 2 + 3 = 76 * 7 ^ b := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  rcases (ramanujan_nagell_pell7_t19_complete (2 * r + 1) b).mp h4 with ⟨_, hb1⟩ | ⟨hx, _⟩
  · omega
  · have : r = 30 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 30) hr

/-- **Complete Unconditional Classification for `t = 31`**:
the ONLY solution in `ℕ × ℕ` to `x ^ 2 + 3 = 124 * 7 ^ b` is `(11, 0)`.
(`ZMod 19` kills `b % 3 ∈ {1, 2}`; 3-adic Skolem kills `b % 3 = 0`.) -/
theorem ramanujan_nagell_pell7_t31_complete (x b : ℕ) :
    x ^ 2 + 3 = 124 * 7 ^ b ↔ x = 11 ∧ b = 0 := by
  constructor
  · intro heq
    have h31 : x ^ 2 + 3 = 4 * 31 * 7 ^ b := by linarith
    have hb_rem0 : b % 3 = 0 := by
      rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
      · exact h0
      · exact False.elim (pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide)
          h1 (by decide) x h31)
      · exact False.elim (pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide)
          h2 (by decide) x h31)
    obtain ⟨β, s, r, hβ, hs, hr3, hsk⟩ :=
      eisenstein_pell7_prime_reduce (by decide : Nat.Prime 31) ⟨6, 1⟩ (by decide) h31
    dsimp only at hsk
    rw [hb_rem0] at hsk
    have hq0 : b / 3 = 0 := by
      rcases hβ with rfl | rfl <;> rcases hs with rfl | rfl <;>
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
        exact eisenstein_skolem_force_zero _ _ hsk (by decide)
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨by nlinarith, rfl⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- **Corollary (`t = 31`, ALL `b ≥ 1`)**:
NO natural number `r` satisfies `r ^ 2 + r + 1 = 31 * 7 ^ b` for any `b ≥ 1`. -/
theorem pell_tower_q7_no_odd_prime_t31 (r b : ℕ) (hb : 1 ≤ b) :
    r ^ 2 + r + 1 ≠ 31 * 7 ^ b := by
  intro heq
  have h4 : (2 * r + 1) ^ 2 + 3 = 124 * 7 ^ b := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  have ⟨_, hb0⟩ := (ramanujan_nagell_pell7_t31_complete (2 * r + 1) b).mp h4
  omega

/-- **Complete Empty Classification for `t = 61`**:
`x ^ 2 + 3 ≠ 244 * 7 ^ b` for ALL `x, b : ℕ` (killed completely by a single modulus `ZMod 19`). -/
theorem ramanujan_nagell_pell7_t61_empty (x b : ℕ) :
    x ^ 2 + 3 ≠ 244 * 7 ^ b := by
  intro heq
  have h61 : x ^ 2 + 3 = 4 * 61 * 7 ^ b := by linarith
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
  · exact pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide) h0 (by decide) x h61
  · exact pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide) h1 (by decide) x h61
  · exact pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide) h2 (by decide) x h61

/-- **Complete Empty Classification for `t = 97`**:
`x ^ 2 + 3 ≠ 388 * 7 ^ b` for ALL `x, b : ℕ`, via a covering system mod `24`
with moduli `M ∈ {25, 43, 19, 73}`. -/
theorem ramanujan_nagell_pell7_t97_empty (x b : ℕ) :
    x ^ 2 + 3 ≠ 388 * 7 ^ b := by
  intro heq
  have h97 : x ^ 2 + 3 = 4 * 97 * 7 ^ b := by linarith
  have h7_24_73 : 7 ^ 24 % 73 = 1 := by
    have h1 : 7 ^ 6 % 73 = 46 := by decide
    have h2 : (7 ^ 6) ^ 4 % 73 = 46 ^ 4 % 73 := by rw [Nat.pow_mod, h1]
    rw [← pow_mul] at h2
    exact h2.trans (by decide)
  have hcov : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 ∨
      b % 3 = 1 ∨ b % 24 = 6 ∨ b % 24 = 18 := by omega
  rcases hcov with h40 | h41 | h62 | h63 | h64 | h65 | h31 | h24_6 | h24_18
  · exact pell7_legendre_mod_ell_killer (ℓ := 25) (d := 4) (by decide) h40 (by decide) x h97
  · exact pell7_legendre_mod_ell_killer (ℓ := 25) (d := 4) (by decide) h41 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 43) (d := 6) (by decide) (by decide) (by decide) h62 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 43) (d := 6) (by decide) (by decide) (by decide) h63 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 43) (d := 6) (by decide) (by decide) (by decide) h64 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 43) (d := 6) (by decide) (by decide) (by decide) h65 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 19) (d := 3) (by decide) (by decide) (by decide) h31 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 73) (d := 24) (by decide) (by decide) h7_24_73 h24_6 (by decide) x h97
  · exact pell7_euler_killer (ℓ := 73) (d := 24) (by decide) (by decide) h7_24_73 h24_18 (by decide) x h97

/-! ### Part 5 — Headline OPN Upgrades & Anti-Spoof Filter -/

private theorem not_dvd_sq_add_add_one_of_euler_p7s {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (heul : (-3 : ZMod p) ^ ((p - 1) / 2) = -1) : ¬ p ∣ r ^ 2 + r + 1 := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have h4 : p ∣ (2 * r + 1) ^ 2 + 3 := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hd 4
  have h0 : (((2 * r + 1) ^ 2 + 3 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr h4
  push_cast at h0
  have hsq : (2 * (r : ZMod p) + 1) ^ 2 = -3 := by
    have := congrArg (fun z : ZMod p ↦ z - 3) h0
    simpa only [add_sub_cancel_right, zero_sub] using this
  exact zmod_sq_ne_of_euler_criterion hp_odd (-3 : ZMod p) heul (2 * (r : ZMod p) + 1) hsq

/-- **Sharp Upgrade (`13 ≤ t` → `19 ≤ t`) for ALL `b ≥ 1`**:
for every odd prime `r`, `b ≥ 1`, and `t` with `r ^ 2 + r + 1 = t * 7 ^ b` and `¬ 7 ∣ t`,
we have **`19 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t`**, and this bound is **SHARP** at
`(r, b, t) = (11, 1, 19)` realized inside `descartesSpoof`! -/
theorem pell7_locked_t_ge_19_sharp {r b t : ℕ} (hr : r.Prime) (hr_odd : Odd r) (hb : 1 ≤ b)
    (heq : r ^ 2 + r + 1 = t * 7 ^ b) (h7t : ¬ 7 ∣ t) :
    (19 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t) ∧
    (Nat.Prime 11 ∧ Odd 11 ∧ 11 ^ 2 + 11 + 1 = 19 * 7 ^ 1 ∧
      (11, 2) ∈ descartesSpoof ∧ IsSpoofPerfect descartesSpoof) := by
  obtain ⟨h13, ht_odd, h9t⟩ := pell7_locked_t_ge_13 hr hr_odd hb heq h7t
  have h5 : ¬ 5 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 5) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h17 : ¬ 17 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 17) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h19 : 19 ≤ t := by
    by_contra hlt
    rcases ht_odd with ⟨u, hu⟩
    have hcases : t = 13 ∨ t = 15 ∨ t = 17 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact pell_tower_q7_no_odd_prime_t13 r b hr hb heq
    · exact h5 (by decide)
    · exact h17 dvd_rfl
  exact ⟨⟨h19, ht_odd, h9t⟩,
    ⟨by norm_num, ⟨5, by decide⟩, by decide, by decide, descartesSpoof_isSpoofPerfect⟩⟩

/-- **Sharp Upgrade (`37 ≤ t`) for ALL `2 ≤ b`**:
for every odd prime `r`, `2 ≤ b`, and `t` with `r ^ 2 + r + 1 = t * 7 ^ b` and `¬ 7 ∣ t`,
we have **`37 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t`** (eliminating ALL five admissible `t ∈ {1, 3, 13, 19, 31}`
below `37` via 3-adic Skolem + `ZMod 19`!). -/
theorem pell7_locked_t_ge_37_of_b_ge_two {r b t : ℕ} (hr : r.Prime) (hr_odd : Odd r)
    (hb : 2 ≤ b) (heq : r ^ 2 + r + 1 = t * 7 ^ b) (h7t : ¬ 7 ∣ t) :
    37 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t := by
  obtain ⟨⟨h19, ht_odd, h9t⟩, _⟩ := pell7_locked_t_ge_19_sharp hr hr_odd (by omega) heq h7t
  have h5 : ¬ 5 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 5) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h11 : ¬ 11 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 11) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h23 : ¬ 23 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 23) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h29 : ¬ 29 ∣ t := fun hd ↦
    not_dvd_sq_add_add_one_of_euler_p7s (p := 29) (r := r) (by decide) (by decide) (by decide)
      (dvd_trans hd ⟨7 ^ b, heq⟩)
  have h37 : 37 ≤ t := by
    by_contra hlt
    rcases ht_odd with ⟨u, hu⟩
    have hcases : t = 19 ∨ t = 21 ∨ t = 23 ∨ t = 25 ∨ t = 27 ∨ t = 29 ∨ t = 31 ∨
        t = 33 ∨ t = 35 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pell_tower_q7_no_odd_prime_t19_of_b_ge_two r b hr hb heq
    · exact h7t (by decide)
    · exact h23 dvd_rfl
    · exact h5 (by decide)
    · exact h9t (by decide)
    · exact h29 dvd_rfl
    · exact pell_tower_q7_no_odd_prime_t31 r b (by omega) heq
    · exact h11 (by decide)
    · exact h5 (by decide)
  exact ⟨h37, ht_odd, h9t⟩

/-! #### Private Helpers for `pell7_bounded_local_val_breaks_one_third_sharp` -/

private theorem odd_of_dvd_odd_p7s {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_p7s {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem prod_pow_eq_pow_sum_p7s (T : Finset ℕ) (q : ℕ) (f : ℕ → ℕ) :
    (∏ r ∈ T, q ^ f r) = q ^ (∑ r ∈ T, f r) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert r s hrs ih =>
    rw [Finset.prod_insert hrs, Finset.sum_insert hrs, pow_add, ih]

private theorem m'_cofactor_prod_le_t_p7s {m' b : ℕ}
    (hm'_pos : 0 < m') (h7b_dvd : 7 ^ b ∣ σ 1 (m' ^ 2)) :
    let B := ∑ r ∈ m'.primeFactors, (σ 1 (r ^ (2 * m'.factorization r))).factorization 7
    let t := σ 1 (m' ^ 2) / 7 ^ b
    b ≤ B ∧
    (∀ r ∈ m'.primeFactors,
      1 ≤ σ 1 (r ^ (2 * m'.factorization r)) /
            7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7) ∧
    (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7)) ≤ t := by
  intro B t
  have h7_pr : Nat.Prime 7 := by decide
  have hσ_prod : σ 1 (m' ^ 2) = ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm'_pos.ne'), Nat.primeFactors_pow m' (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hσ_pos : 0 < σ 1 (m' ^ 2) := by
    rw [hσ_prod]
    exact Finset.prod_pos fun r hr ↦ sigma_pp_pos_p7s (Nat.prime_of_mem_primeFactors hr) _
  have hB_eq : (σ 1 (m' ^ 2)).factorization 7 = B := by
    rw [hσ_prod]
    exact Nat.factorization_prod_apply fun r hr ↦
      (sigma_pp_pos_p7s (Nat.prime_of_mem_primeFactors hr) _).ne'
  have hb_le_B : b ≤ B := by
    rw [← hB_eq]
    exact (h7_pr.pow_dvd_iff_le_factorization hσ_pos.ne').mp h7b_dvd
  have htr_pos : ∀ r ∈ m'.primeFactors,
      1 ≤ σ 1 (r ^ (2 * m'.factorization r)) /
            7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7 := by
    intro r hr
    have hpos := sigma_pp_pos_p7s (Nat.prime_of_mem_primeFactors hr) (2 * m'.factorization r)
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd _ 7)) (pow_pos h7_pr.pos _)
  have hprod_eq : (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7)) * 7 ^ B = σ 1 (m' ^ 2) := by
    rw [hσ_prod, ← prod_pow_eq_pow_sum_p7s, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ Nat.div_mul_cancel (Nat.ordProj_dvd _ 7)
  have hprod_le_t : (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7)) ≤ t := by
    have hσ_t : t * 7 ^ b = σ 1 (m' ^ 2) := Nat.div_mul_cancel h7b_dvd
    have hmul : (∏ r ∈ m'.primeFactors,
        (σ 1 (r ^ (2 * m'.factorization r)) /
          7 ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7)) * 7 ^ b ≤ t * 7 ^ b := by
      rw [hσ_t, ← hprod_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h7_pr.pos hb_le_B)
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos h7_pr.pos b)
  exact ⟨hb_le_B, htr_pos, hprod_le_t⟩

private theorem pell7_local_trichotomy_p7s {n r : ℕ}
    (P : OddPerfectParams n) (hm_eq : P.m = 7 ^ P.m.factorization 7 * (P.m / 7 ^ P.m.factorization 7))
    (hm'_pos : 0 < P.m / 7 ^ P.m.factorization 7)
    (hm'_odd : Odd (P.m / 7 ^ P.m.factorization 7))
    (hcop_7m' : Nat.Coprime 7 (P.m / 7 ^ P.m.factorization 7))
    (hr : r ∈ (P.m / 7 ^ P.m.factorization 7).primeFactors) :
    let m' := P.m / 7 ^ P.m.factorization 7
    let a_r := m'.factorization r
    let b_r := (σ 1 (r ^ (2 * a_r))).factorization 7
    let t_r := σ 1 (r ^ (2 * a_r)) / 7 ^ b_r
    r ∈ P.m.primeFactors ∧ r ≠ 7 ∧ P.m.factorization r = a_r ∧
    (b_r = 0 ∨
     (1 ≤ b_r ∧ 7 ^ (2 * b_r) < t_r) ∨
     (a_r = 1 ∧ 1 ≤ b_r ∧
       b_r = (r ^ 2 + r + 1).factorization 7 ∧
       19 ≤ t_r ∧ (2 ≤ b_r → 37 ≤ t_r))) := by
  intro m' a_r b_r t_r
  have h7_pr : Nat.Prime 7 := by decide
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
  have hr_odd : Odd r := odd_of_dvd_odd_p7s hm'_odd hr_dvd_m'
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨u, hu⟩; omega
  have hr7 : r ≠ 7 := fun heq ↦
    (h7_pr.coprime_iff_not_dvd.mp hcop_7m') (dvd_trans (dvd_of_eq heq.symm) hr_dvd_m')
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hr_m : r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, hm_eq ▸ dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
  have h7_fac_r : (7 : ℕ).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hr7 ((Nat.prime_dvd_prime_iff_eq hr_pr h7_pr).mp hd)
  have hfac_eq : P.m.factorization r = a_r := by
    conv_lhs => rw [hm_eq]
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hm'_pos.ne', add_apply,
      Nat.factorization_pow, smul_apply, h7_fac_r, smul_zero, zero_add]
  have ha1 : 1 ≤ a_r := (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
  refine ⟨hr_m, hr7, hfac_eq, ?_⟩
  rcases Nat.eq_zero_or_pos b_r with hb0 | hb1
  · exact Or.inl hb0
  · by_cases hnl : orderOf (r : ZMod 7) = 1 ∨ orderOf (r : ZMod 7) < 2 * a_r + 1
    · right; left
      exact ⟨hb1, nonlocked_local_t_gt_q_pow_two_b h7_pr (by decide) hr_pr hr3 hr7 ha1 hb1 hnl⟩
    · right; right
      have : Fact (Nat.Prime 7) := ⟨h7_pr⟩
      have h7_ndvd_r : ¬ 7 ∣ r := fun hd ↦
        hr7 ((Nat.prime_dvd_prime_iff_eq h7_pr hr_pr).mp hd).symm
      have hr_z_ne : (r : ZMod 7) ≠ 0 := fun h0 ↦
        h7_ndvd_r ((ZMod.natCast_eq_zero_iff r 7).mp h0)
      set d := orderOf (r : ZMod 7)
      have hd_ne1 : d ≠ 1 := fun h ↦ hnl (Or.inl h)
      have hd_ge : 2 * a_r + 1 ≤ d := by by_contra hlt; exact hnl (Or.inr (by omega))
      have hd_dvd_6 : d ∣ 6 := ZMod.orderOf_dvd_card_sub_one hr_z_ne
      have hσ_pos : 0 < σ 1 (r ^ (2 * a_r)) := sigma_pp_pos_p7s hr_pr (2 * a_r)
      have h7_dvd_σ : 7 ∣ σ 1 (r ^ (2 * a_r)) :=
        (h7_pr.dvd_iff_one_le_factorization hσ_pos.ne').mpr hb1
      have hgeom : (r - 1) * σ 1 (r ^ (2 * a_r)) = r ^ (2 * a_r + 1) - 1 := by
        have h := one_add_pred_mul_sigma_one_prime_pow hr_pr (2 * a_r); omega
      have h7_dvd_pow : 7 ∣ r ^ (2 * a_r + 1) - 1 := by
        rw [← hgeom]; exact dvd_mul_of_dvd_right h7_dvd_σ (r - 1)
      have hr_pow1 : (r : ZMod 7) ^ (2 * a_r + 1) = 1 := by
        have hmod : r ^ (2 * a_r + 1) ≡ 1 [MOD 7] :=
          ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hr_pr.pos)).mpr h7_dvd_pow).symm
        simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ 7).mpr hmod
      have hd_odd : Odd d := odd_of_dvd_odd_p7s ⟨a_r, by ring⟩ (orderOf_dvd_of_pow_eq_one hr_pow1)
      have hd_le_6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd_6
      have hd_eq3 : d = 3 := by
        rcases hd_odd with ⟨u, hu⟩
        have hcases : d = 1 ∨ d = 3 ∨ d = 5 := by omega
        rcases hcases with h1 | h3 | h5
        · exact absurd h1 hd_ne1
        · exact h3
        · rw [h5] at hd_dvd_6; exact absurd hd_dvd_6 (by decide)
      have ha_eq1 : a_r = 1 := by omega
      have hσ_eq_poly : σ 1 (r ^ (2 * a_r)) = r ^ 2 + r + 1 := by
        rw [ha_eq1, mul_one, sigma_one_prime_pow hr_pr, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        ring
      have hbr_poly : b_r = (r ^ 2 + r + 1).factorization 7 := by dsimp only [b_r]; rw [hσ_eq_poly]
      have hmul_eq : r ^ 2 + r + 1 = t_r * 7 ^ b_r := by
        rw [← hσ_eq_poly]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd _ 7)).symm
      have h7_ndvd_tr : ¬ 7 ∣ t_r := by
        dsimp only [t_r, b_r]
        exact Nat.not_dvd_ordCompl h7_pr hσ_pos.ne'
      have h19 : 19 ≤ t_r := (pell7_locked_t_ge_19_sharp hr_pr hr_odd hb1 hmul_eq h7_ndvd_tr).1.1
      have h37 : 2 ≤ b_r → 37 ≤ t_r := fun hb2 ↦
        (pell7_locked_t_ge_37_of_b_ge_two hr_pr hr_odd hb2 hmul_eq h7_ndvd_tr).1
      exact ⟨ha_eq1, hb1, hbr_poly, h19, h37⟩

/-- **Sharp Bounded-Valuation `1/3`-Rupture Upgrade**:
upgrades `pell7_bounded_local_val_breaks_one_third` from `13 ^ 4 > 7 ^ 5` (`5/4`) to:
- **`19 ^ 2 > 7 ^ 3`** (`3/2`) for ALL `B₀ ≥ 1`:
  `15 ^ (2 * B₀) * 5 ^ 3 * P.p ^ (6 * B₀ + 3) < 7 ^ (4 * B₀ + 3) * n ^ (2 * B₀)`;
- **`37 ^ 6 > 7 ^ 11`** (`11/6`, together with `19 ^ 12 > 7 ^ 11` for `b_r = 1`) for ALL `B₀ ≥ 2`:
  `15 ^ (6 * B₀) * 5 ^ 11 * P.p ^ (18 * B₀ + 11) < 7 ^ (12 * B₀ + 11) * n ^ (6 * B₀)`. -/
theorem pell7_bounded_local_val_breaks_one_third_sharp {n B₀ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h7_mem : 7 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7))) (hB₀ : 1 ≤ B₀)
    (hbound : ∀ r ∈ P.m.primeFactors, r ≠ 7 → P.m.factorization r = 1 →
      (r ^ 2 + r + 1).factorization 7 ≤ B₀) :
    15 ^ (2 * B₀) * 5 ^ 3 * P.p ^ (6 * B₀ + 3) < 7 ^ (4 * B₀ + 3) * n ^ (2 * B₀) ∧
    (2 ≤ B₀ →
      15 ^ (6 * B₀) * 5 ^ 11 * P.p ^ (18 * B₀ + 11) < 7 ^ (12 * B₀ + 11) * n ^ (6 * B₀)) := by
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 h7_mem hp_dvd
  have hgen := alpha_one_euler_gen_of_prime hodd hperf P hα1 h7_mem hp_dvd
  set e := P.m.factorization 7
  set f := ((P.p + 1) / 2).factorization 7
  set b := 2 * e - f
  set m' := P.m / 7 ^ e
  set t := σ 1 (m' ^ 2) / 7 ^ b
  have hm_eq : P.m = 7 ^ e * m' := hgen.2.2.2.2.1
  have hm'_pos : 0 < m' := hgen.2.2.2.2.2.1
  have hcop_7m' : Nat.Coprime 7 m' := hgen.2.2.2.2.2.2.1
  have hm'_odd : Odd m' := by
    have hm_dvd_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_p7s (odd_of_dvd_odd_p7s hodd hm_dvd_n) ⟨7 ^ e, by rw [hm_eq, mul_comm]⟩
  have h7b_dvd : 7 ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have h5p_lt : 5 * P.p < 7 * 7 ^ b := by
    simpa only [show (7 : ℕ) - 2 = 5 by decide] using hqb.2.2.1
  have h15_lt : 15 * t * P.p ^ 3 < 49 * n := by
    have h2 : 2 * (15 * t * P.p ^ 3) < 2 * (49 * n) := by
      have hL : 2 * (15 * t * P.p ^ 3) = (7 - 1) * (7 - 2) * t * P.p ^ 3 := by ring
      have hR : 2 * (49 * n) = 2 * 7 ^ 2 * n := by ring
      rw [hL, hR]
      exact hqb.2.2.2
    exact Nat.lt_of_mul_lt_mul_left h2
  obtain ⟨hb_le_B, htr_pos, hprod_le_t⟩ := m'_cofactor_prod_le_t_p7s hm'_pos h7b_dvd
  set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7
  set t_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * m'.factorization r)) / 7 ^ b_fn r
  -- Reusable assembly: if `7 ^ (c * b) ≤ t ^ d`, then
  -- `15 ^ d * 5 ^ c * P.p ^ (3 * d + c) < 7 ^ (2 * d + c) * n ^ d`.
  have hasm : ∀ c d : ℕ, 1 ≤ c → 1 ≤ d → 7 ^ (c * b) ≤ t ^ d →
      15 ^ d * 5 ^ c * P.p ^ (3 * d + c) < 7 ^ (2 * d + c) * n ^ d := by
    intro c d hc hd hpow_le
    have hA : (15 * t * P.p ^ 3) ^ d < (49 * n) ^ d := Nat.pow_lt_pow_left h15_lt (by omega)
    have hB : (5 * P.p) ^ c < (7 * 7 ^ b) ^ c := Nat.pow_lt_pow_left h5p_lt (by omega)
    have hmul : 7 ^ (c * b) * (15 ^ d * 5 ^ c * P.p ^ (3 * d + c)) <
        7 ^ (c * b) * (7 ^ (2 * d + c) * n ^ d) := by
      have hL : t ^ d * (15 ^ d * 5 ^ c * P.p ^ (3 * d + c)) =
          (15 * t * P.p ^ 3) ^ d * (5 * P.p) ^ c := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
      have hR : (49 * n) ^ d * (7 * 7 ^ b) ^ c =
          7 ^ (c * b) * (7 ^ (2 * d + c) * n ^ d) := by
        have h49 : (49 : ℕ) ^ d = 7 ^ (2 * d) := by
          rw [show (49 : ℕ) = 7 ^ 2 by decide, ← pow_mul]
        rw [mul_pow, mul_pow, h49, ← pow_mul, mul_comm b c, pow_add 7 (2 * d) c]; ring
      calc 7 ^ (c * b) * (15 ^ d * 5 ^ c * P.p ^ (3 * d + c))
          ≤ t ^ d * (15 ^ d * 5 ^ c * P.p ^ (3 * d + c)) := Nat.mul_le_mul_right _ hpow_le
        _ = (15 * t * P.p ^ 3) ^ d * (5 * P.p) ^ c := hL
        _ < (49 * n) ^ d * (7 * 7 ^ b) ^ c := Nat.mul_lt_mul_of_lt_of_lt hA hB
        _ = 7 ^ (c * b) * (7 ^ (2 * d + c) * n ^ d) := hR
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part A (`19 ^ 2 > 7 ^ 3`, ALL `1 ≤ B₀`):
  have hpartA : 15 ^ (2 * B₀) * 5 ^ 3 * P.p ^ (6 * B₀ + 3) < 7 ^ (4 * B₀ + 3) * n ^ (2 * B₀) := by
    have hloc : ∀ r ∈ m'.primeFactors, 7 ^ (3 * b_fn r) ≤ (t_fn r) ^ (2 * B₀) := by
      intro r hr
      obtain ⟨hr_m, hr7, hfac_eq, htri⟩ :=
        pell7_local_trichotomy_p7s P hm_eq hm'_pos hm'_odd hcop_7m' hr
      rcases htri with hb0 | ⟨_, hnl⟩ | ⟨ha1, _, hbr_poly, h19, _⟩
      · change b_fn r = 0 at hb0
        rw [hb0, mul_zero, pow_zero]; exact one_le_pow₀ (htr_pos r hr)
      · change 7 ^ (2 * b_fn r) < t_fn r at hnl
        have hexp : 3 * b_fn r ≤ 2 * b_fn r * (2 * B₀) := by nlinarith
        calc 7 ^ (3 * b_fn r) ≤ 7 ^ (2 * b_fn r * (2 * B₀)) := Nat.pow_le_pow_right (by decide) hexp
          _ = (7 ^ (2 * b_fn r)) ^ (2 * B₀) := by rw [pow_mul]
          _ ≤ (t_fn r) ^ (2 * B₀) := Nat.pow_le_pow_left hnl.le (2 * B₀)
      · change b_fn r = (r ^ 2 + r + 1).factorization 7 at hbr_poly
        change 19 ≤ t_fn r at h19
        have hbr_le : b_fn r ≤ B₀ := by rw [hbr_poly]; exact hbound r hr_m hr7 (hfac_eq.trans ha1)
        calc 7 ^ (3 * b_fn r) ≤ 7 ^ (3 * B₀) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hbr_le)
          _ = (7 ^ 3) ^ B₀ := by rw [pow_mul]
          _ ≤ (19 ^ 2) ^ B₀ := Nat.pow_le_pow_left (by decide) B₀
          _ = 19 ^ (2 * B₀) := by rw [← pow_mul]
          _ ≤ (t_fn r) ^ (2 * B₀) := Nat.pow_le_pow_left h19 (2 * B₀)
    have hglob : 7 ^ (3 * b) ≤ t ^ (2 * B₀) := by
      calc 7 ^ (3 * b) ≤ 7 ^ (3 * ∑ r ∈ m'.primeFactors, b_fn r) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hb_le_B)
        _ = 7 ^ (∑ r ∈ m'.primeFactors, 3 * b_fn r) := by rw [Finset.mul_sum]
        _ = ∏ r ∈ m'.primeFactors, 7 ^ (3 * b_fn r) := (prod_pow_eq_pow_sum_p7s ..).symm
        _ ≤ ∏ r ∈ m'.primeFactors, (t_fn r) ^ (2 * B₀) := Finset.prod_le_prod hloc
        _ = (∏ r ∈ m'.primeFactors, t_fn r) ^ (2 * B₀) := Finset.prod_pow m'.primeFactors (2 * B₀) t_fn
        _ ≤ t ^ (2 * B₀) := Nat.pow_le_pow_left hprod_le_t (2 * B₀)
    simpa only [show 3 * (2 * B₀) + 3 = 6 * B₀ + 3 by ring,
      show 2 * (2 * B₀) + 3 = 4 * B₀ + 3 by ring] using
      hasm 3 (2 * B₀) (by decide) (by omega) hglob
  -- Part B (`37 ^ 6 > 7 ^ 11`, ALL `2 ≤ B₀`):
  have hpartB : 2 ≤ B₀ →
      15 ^ (6 * B₀) * 5 ^ 11 * P.p ^ (18 * B₀ + 11) < 7 ^ (12 * B₀ + 11) * n ^ (6 * B₀) := by
    intro hB2
    have hloc : ∀ r ∈ m'.primeFactors, 7 ^ (11 * b_fn r) ≤ (t_fn r) ^ (6 * B₀) := by
      intro r hr
      obtain ⟨hr_m, hr7, hfac_eq, htri⟩ :=
        pell7_local_trichotomy_p7s P hm_eq hm'_pos hm'_odd hcop_7m' hr
      rcases htri with hb0 | ⟨_, hnl⟩ | ⟨ha1, hb1, hbr_poly, h19, h37⟩
      · change b_fn r = 0 at hb0
        rw [hb0, mul_zero, pow_zero]; exact one_le_pow₀ (htr_pos r hr)
      · change 7 ^ (2 * b_fn r) < t_fn r at hnl
        have hexp : 11 * b_fn r ≤ 2 * b_fn r * (6 * B₀) := by nlinarith
        calc 7 ^ (11 * b_fn r) ≤ 7 ^ (2 * b_fn r * (6 * B₀)) := Nat.pow_le_pow_right (by decide) hexp
          _ = (7 ^ (2 * b_fn r)) ^ (6 * B₀) := by rw [pow_mul]
          _ ≤ (t_fn r) ^ (6 * B₀) := Nat.pow_le_pow_left hnl.le (6 * B₀)
      · change 1 ≤ b_fn r at hb1
        change b_fn r = (r ^ 2 + r + 1).factorization 7 at hbr_poly
        change 19 ≤ t_fn r at h19
        change 2 ≤ b_fn r → 37 ≤ t_fn r at h37
        rcases (by omega : b_fn r = 1 ∨ 2 ≤ b_fn r) with hbr1 | hbr2
        · rw [hbr1, mul_one]
          calc 7 ^ 11 ≤ 7 ^ (6 * B₀) := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ 19 ^ (6 * B₀) := Nat.pow_le_pow_left (by decide) (6 * B₀)
            _ ≤ (t_fn r) ^ (6 * B₀) := Nat.pow_le_pow_left h19 (6 * B₀)
        · have hbr_le : b_fn r ≤ B₀ := by
            rw [hbr_poly]; exact hbound r hr_m hr7 (hfac_eq.trans ha1)
          have h7_37 : 7 ^ 11 ≤ 37 ^ 6 := by norm_num
          calc 7 ^ (11 * b_fn r) ≤ 7 ^ (11 * B₀) :=
                Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 11 hbr_le)
            _ = (7 ^ 11) ^ B₀ := by rw [pow_mul]
            _ ≤ (37 ^ 6) ^ B₀ := Nat.pow_le_pow_left h7_37 B₀
            _ = 37 ^ (6 * B₀) := by rw [← pow_mul]
            _ ≤ (t_fn r) ^ (6 * B₀) := Nat.pow_le_pow_left (h37 hbr2) (6 * B₀)
    have hglob : 7 ^ (11 * b) ≤ t ^ (6 * B₀) := by
      calc 7 ^ (11 * b) ≤ 7 ^ (11 * ∑ r ∈ m'.primeFactors, b_fn r) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 11 hb_le_B)
        _ = 7 ^ (∑ r ∈ m'.primeFactors, 11 * b_fn r) := by rw [Finset.mul_sum]
        _ = ∏ r ∈ m'.primeFactors, 7 ^ (11 * b_fn r) := (prod_pow_eq_pow_sum_p7s ..).symm
        _ ≤ ∏ r ∈ m'.primeFactors, (t_fn r) ^ (6 * B₀) := Finset.prod_le_prod hloc
        _ = (∏ r ∈ m'.primeFactors, t_fn r) ^ (6 * B₀) := Finset.prod_pow m'.primeFactors (6 * B₀) t_fn
        _ ≤ t ^ (6 * B₀) := Nat.pow_le_pow_left hprod_le_t (6 * B₀)
    simpa only [show 3 * (6 * B₀) + 11 = 18 * B₀ + 11 by ring,
      show 2 * (6 * B₀) + 11 = 12 * B₀ + 11 by ring] using
      hasm 11 (6 * B₀) (by decide) (by omega) hglob
  exact ⟨hpartA, hpartB⟩

private theorem not_sq_between_p7s {x k N : ℕ} (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) :
    x ^ 2 ≠ N := by
  intro h
  rcases le_or_gt x k with hle | hgt
  · have := Nat.pow_le_pow_left hle 2; omega
  · have := Nat.pow_le_pow_left (show k + 1 ≤ x by omega) 2; omega

private theorem pell7_no_b7_cube_le_p7s {r t : ℕ} (h37 : 37 ≤ t) (ht_odd : Odd t)
    (h7t : ¬ 7 ∣ t) (h9t : ¬ 9 ∣ t) (heq : r ^ 2 + r + 1 = t * 7 ^ 7) (hcube : t ^ 3 ≤ 7 ^ 7) :
    False := by
  have ht_le93 : t ≤ 93 := by
    by_contra hgt
    have : 94 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left (show 94 ≤ t by omega) 3
    have : (7 : ℕ) ^ 7 < 94 ^ 3 := by norm_num
    omega
  have hnot_p : ∀ p : ℕ, p.Prime → Odd p → (-3 : ZMod p) ^ ((p - 1) / 2) = -1 → t % p ≠ 0 := by
    intro p hp hp_odd heul hmod
    exact not_dvd_sq_add_add_one_of_euler_p7s hp hp_odd heul
      (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) ⟨7 ^ 7, heq⟩)
  have h2 : t % 2 = 1 := by rcases ht_odd with ⟨u, hu⟩; omega
  have h7m : t % 7 ≠ 0 := fun hm ↦ h7t (Nat.dvd_of_mod_eq_zero hm)
  have h9m : t % 9 ≠ 0 := fun hm ↦ h9t (Nat.dvd_of_mod_eq_zero hm)
  have hfin : ∀ m ∈ Finset.Icc 37 93,
      m % 2 = 1 → m % 5 ≠ 0 → m % 7 ≠ 0 → m % 9 ≠ 0 → m % 11 ≠ 0 → m % 17 ≠ 0 →
      m % 23 ≠ 0 → m % 29 ≠ 0 → m % 41 ≠ 0 → m % 47 ≠ 0 → m % 53 ≠ 0 → m % 59 ≠ 0 →
      m % 71 ≠ 0 → m % 83 ≠ 0 → m % 89 ≠ 0 →
      m = 37 ∨ m = 39 ∨ m = 43 ∨ m = 57 ∨ m = 61 ∨ m = 67 ∨ m = 73 ∨ m = 79 ∨ m = 93 := by
    decide
  have ht_adm : t = 37 ∨ t = 39 ∨ t = 43 ∨ t = 57 ∨ t = 61 ∨ t = 67 ∨ t = 73 ∨ t = 79 ∨ t = 93 :=
    hfin t (Finset.mem_Icc.mpr ⟨h37, ht_le93⟩) h2
      (hnot_p 5 (by decide) (by decide) (by decide)) h7m h9m
      (hnot_p 11 (by decide) (by decide) (by decide))
      (hnot_p 17 (by decide) (by decide) (by decide))
      (hnot_p 23 (by decide) (by decide) (by decide))
      (hnot_p 29 (by decide) (by decide) (by decide))
      (hnot_p 41 (by decide) (by decide) (by decide))
      (hnot_p 47 (by decide) (by decide) (by decide))
      (hnot_p 53 (by decide) (by decide) (by decide))
      (hnot_p 59 (by decide) (by decide) (by decide))
      (hnot_p 71 (by decide) (by decide) (by decide))
      (hnot_p 83 (by decide) (by decide) (by decide))
      (hnot_p 89 (by decide) (by decide) (by decide))
  have h4 : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ 7 := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  rcases ht_adm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 11040) (N := 121884361)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 11334) (N := 128472705)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 11901) (N := 141649393)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 13702) (N := 187767801)
      (by norm_num) (by norm_num) (by omega)
  · exact ramanujan_nagell_pell7_t61_empty (2 * r + 1) 7 (by linarith)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 14856) (N := 220709521)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 15507) (N := 240474553)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 16131) (N := 260239585)
      (by norm_num) (by norm_num) (by omega)
  · exact not_sq_between_p7s (x := 2 * r + 1) (k := 17503) (N := 306357993)
      (by norm_num) (by norm_num) (by omega)

/-- **Unconditional `3/10` Dichotomy Upgrade (`7 ≤ b_r, 13 ≤ t_r` → `8 ≤ b_r, 37 ≤ t_r`)**:
for an `α = 1` Euler generator `q = 7`, unconditionally (zero `B₀`, arbitrary `e ≥ 1`), either
`16875 * P.p ^ 10 < 823543 * n ^ 3` (breaking `3/10 < 1/3`), or there exists a Pell-7 locked
prime `r ∈ P.m.primeFactors` (`r ≠ 7`, `v_r(m) = 1`) with **`8 ≤ b_r`, `37 ≤ t_r`, and
`t_r ^ 3 ≤ 7 ^ b_r`**. -/
theorem pell7_unconditional_three_tenths_dichotomy_b_ge_eight {n : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h7_mem : 7 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7))) :
    16875 * P.p ^ 10 < 823543 * n ^ 3 ∨
    ∃ r ∈ P.m.primeFactors, r ≠ 7 ∧ P.m.factorization r = 1 ∧
      let b_r := (r ^ 2 + r + 1).factorization 7
      let t_r := (r ^ 2 + r + 1) / 7 ^ b_r
      8 ≤ b_r ∧ 37 ≤ t_r ∧ t_r ^ 3 ≤ 7 ^ b_r := by
  rcases pell7_unconditional_three_tenths_dichotomy hodd hperf P hα1 h7_mem hp_dvd with hlt | hex
  · exact Or.inl hlt
  · right
    obtain ⟨r, hr_mem, hr7, hfac1, hb7, _, hcube⟩ := hex
    refine ⟨r, hr_mem, hr7, hfac1, ?_⟩
    set b_r := (r ^ 2 + r + 1).factorization 7
    set t_r := (r ^ 2 + r + 1) / 7 ^ b_r
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_odd : Odd r := by
      have hm_dvd_n : P.m ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
      exact odd_of_dvd_odd_p7s hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_mem) hm_dvd_n)
    have hmul : r ^ 2 + r + 1 = t_r * 7 ^ b_r := (Nat.div_mul_cancel (Nat.ordProj_dvd _ 7)).symm
    have h7t : ¬ 7 ∣ t_r := Nat.not_dvd_ordCompl (by decide) (by positivity)
    obtain ⟨h37, ht_odd, h9t⟩ := pell7_locked_t_ge_37_of_b_ge_two hr_pr hr_odd (by omega) hmul h7t
    have hb8 : 8 ≤ b_r := by
      by_contra hlt
      have hb_eq7 : b_r = 7 := by omega
      rw [hb_eq7] at hmul hcube
      exact pell7_no_b7_cube_le_p7s h37 ht_odd h7t h9t hmul hcube
    exact ⟨hb8, h37, hcube⟩

/-- **Anti-Spoof Filter & Sharpness Witnesses (`descartesSpoof`)**:
pure-`ℕ` verification certifying Descartes' spoof `[(3, 2), (7, 2), (11, 2), (13, 2), (22021, 1)]`
with `11 ∣ 3003` and `11 ^ 2 + 11 + 1 = 19 * 7` (showing `19 ≤ t` is SHARP at `b = 1`),
`9 ^ 2 + 9 + 1 = 13 * 7` with `9` composite (why `t = 13, b = 1` fails primality),
`30 ^ 2 + 30 + 1 = 19 * 7 ^ 2` with `30` even composite (why `t = 19, b = 2` fails primality),
the `b = 0` prime witnesses `r = 3` (`t = 13`) and `r = 5` (`t = 31`),
and the breakthrough inequalities `19 ^ 2 > 7 ^ 3` and `37 ^ 6 > 7 ^ 11`. -/
theorem descartesSpoof_pell7_skolem_sieve_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    (11, 2) ∈ descartesSpoof ∧
    11 ∣ 3003 ∧
    (Nat.Prime 11 ∧ Odd 11 ∧ 11 ^ 2 + 11 + 1 = 19 * 7 ^ 1) ∧
    (9 ^ 2 + 9 + 1 = 13 * 7 ^ 1 ∧ ¬ Nat.Prime 9) ∧
    (30 ^ 2 + 30 + 1 = 19 * 7 ^ 2 ∧ ¬ Odd 30 ∧ ¬ Nat.Prime 30) ∧
    (3 ^ 2 + 3 + 1 = 13 * 7 ^ 0 ∧ Nat.Prime 3 ∧ Odd 3) ∧
    (5 ^ 2 + 5 + 1 = 31 * 7 ^ 0 ∧ Nat.Prime 5 ∧ Odd 5) ∧
    (19 ^ 2 > 7 ^ 3 ∧ 37 ^ 6 > 7 ^ 11) := by
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by decide,
    ⟨by norm_num, ⟨5, by decide⟩, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by norm_num⟩⟩

end Strategy.Proofs
