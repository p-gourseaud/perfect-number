#!/usr/bin/env python3
"""
Sprint 50 (Cycle 76) — Track B Read-Only Lean 4 Probe 1 (4 NEW Pure-N Theorems + Descartes Filter)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 5 NEW theorems in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `sector2_v1_eb1_ab1_not_three_dvd_sub_pure_nat` (D3.1: ALL a0 = u + 3*m, m >= 1 IMPOSSIBLE pure N!)
  2. `e0_three_e2_two_a2_zero_g1_zero_g2_four_mod4_pure_nat` (D4.1: forces q0≡3, q1≡3 [4], e1 odd, b1 odd => 3*b1 != 2*e1)
  3. `e0_three_e2_two_a2_one_b1_zero_g2_ge_one_impossible_pure_nat` (D4.2a: q2=7, q0=2801, sigma(q1^(2e1))=19607 impossible!)
  4. `e0_three_e2_one_case3B_b1_zero_g2_eq_one_impossible_pure_nat` (D4.3: q2=7 => q0=57 composite!)
  5. `descartesSpoof_and_t29_t30_filter` (O(1) pure-N anti-spoof filter)

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import subprocess
import sys
import time
import sympy as sp

A_s, Q_s, a_v, b_v = sp.symbols('A Q a b')
C_s = A_s * Q_s
expr_3m = sp.expand(
    C_s**3 * (C_s - 1) - (
        (C_s - 1)**4 + 2*(C_s - 1)**3 + (3 + A_s)*(C_s - 1)**2 + (2 + A_s)*(C_s - 1) + 1 + A_s + A_s**2
    )
)
poly_3m = sp.Poly(sp.expand(expr_3m.subs({A_s: 3 + a_v, Q_s: 3 + b_v})), a_v, b_v)
terms = []
for (ea, eb), c in sorted(poly_3m.terms()):
    assert c > 0, f"Non-positive coeff {c}"
    parts = [str(int(c))]
    if ea == 1: parts.append("a")
    elif ea > 1: parts.append(f"a ^ {ea}")
    if eb == 1: parts.append("b")
    elif eb > 1: parts.append(f"b ^ {eb}")
    terms.append(" * ".join(parts))
DIFF_3M_LEAN = " + ".join(terms)

LEAN_CODE = r"""
module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs

private theorem sigma_prime_pow_mod4_t50 {q m : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) :
    (σ 1 (q ^ (2 * m)) : ZMod 4) = if m % 2 = 0 then 1 else (q : ZMod 4) + 2 := by
  rw [sigma_one_prime_pow hq]
  have hqsq : (q : ZMod 4) ^ 2 = 1 := by
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; norm_num
      rw [this]; decide
    · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; norm_num
      rw [this]; decide
  have hind : ∀ k : ℕ, ((∑ i ∈ Finset.range (2 * k + 1), q ^ i : ℕ) : ZMod 4) =
      if k % 2 = 0 then 1 else (q : ZMod 4) + 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast at ih ⊢
      rw [ih]
      have hev : (q : ZMod 4) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, hqsq, one_pow]
      have hodd_p : (q : ZMod 4) ^ (2 * k + 1) = (q : ZMod 4) := by
        rw [pow_succ, pow_mul, hqsq, one_pow, one_mul]
      rw [hodd_p, hev]
      split_ifs with h1 h2 h3
      · omega
      · ring
      · have h2q : (q : ZMod 4) + (q : ZMod 4) + 2 = 0 := by
          have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hmod with h1' | h3'
          · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1']; norm_num
            rw [this]; decide
          · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3']; norm_num
            rw [this]; decide
        linear_combination h2q
      · omega
  exact hind m

/-! ### Thm S1 (D3.1) : Secteur 2 `(v = 1, eb = 1, ab = 1)` ⇒ `¬ (3 ∣ a₀ - u)` (`a₀ ≠ u + 3 * m` pour TOUT `m ≥ 1`) -/

theorem sector2_v1_eb1_ab1_not_three_dvd_sub_pure_nat
    {q₀ q_b q₃ u m : ℕ}
    (hq₀3 : 3 ≤ q₀) (hu : 1 ≤ u) (hm : 1 ≤ m) (hqb_pos : 0 < q_b)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ (u + 3 * m) * q_b) : False := by
  set A : ℕ := q₀ ^ u
  set Q : ℕ := q₀ ^ m
  set C : ℕ := A * Q
  have hA3 : 3 ≤ A := le_trans hq₀3 (le_self_pow₀ (by omega : 1 ≤ q₀) (by omega))
  have hQ3 : 3 ≤ Q := le_trans hq₀3 (le_self_pow₀ (by omega : 1 ≤ q₀) (by omega))
  have hC9 : 9 ≤ C := by dsimp only [C]; nlinarith
  have hC3_eq : C ^ 3 = A ^ 2 * q₀ ^ (u + 3 * m) := by
    dsimp only [C, A, Q]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    congr 1; ring
  have hid : (q_b ^ 2 + q_b + 1) ^ 2 + A * (q_b ^ 2 + q_b + 1) + A ^ 2 = C ^ 3 * q_b := by
    have h1 : A ^ 2 * (q₃ ^ 2 + q₃ + 1) = (A * q₃) ^ 2 + A * (A * q₃) + A ^ 2 := by ring
    rw [← hσb] at h1
    rw [hσ3] at h1
    rw [hC3_eq]
    linarith [show A ^ 2 * (q₀ ^ (u + 3 * m) * q_b) = A ^ 2 * q₀ ^ (u + 3 * m) * q_b by ring]
  have hqb_lt : q_b < C := by
    have h4 : q_b ^ 4 < C ^ 3 * q_b := by
      have hpos : 0 < A ^ 2 := by positivity
      have hexp : (q_b ^ 2 + q_b + 1) ^ 2 = q_b ^ 4 + 2 * q_b ^ 3 + 3 * q_b ^ 2 + 2 * q_b + 1 := by ring
      omega
    have h3 : q_b ^ 3 < C ^ 3 := lt_of_mul_lt_mul_right (by simpa only [pow_succ] using h4) (Nat.zero_le _)
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
  have hqb_le : q_b ≤ C - 1 := by omega
  have hmono : (q_b ^ 2 + q_b + 1) ^ 2 + A * (q_b ^ 2 + q_b + 1) + A ^ 2 ≤
      ((C - 1) ^ 2 + (C - 1) + 1) ^ 2 + A * ((C - 1) ^ 2 + (C - 1) + 1) + A ^ 2 := by
    have h1 : q_b ^ 2 + q_b + 1 ≤ (C - 1) ^ 2 + (C - 1) + 1 := by
      have hsq : q_b ^ 2 ≤ (C - 1) ^ 2 := Nat.pow_le_pow_left hqb_le 2
      omega
    have h2 : (q_b ^ 2 + q_b + 1) ^ 2 ≤ ((C - 1) ^ 2 + (C - 1) + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : A * (q_b ^ 2 + q_b + 1) ≤ A * ((C - 1) ^ 2 + (C - 1) + 1) := Nat.mul_le_mul_left A h1
    omega
  -- Also q_b = C - 1? No, we need upper bound on C^3 * q_b! Wait: if q_b <= C - 1, C^3 * q_b <= C^3 * (C - 1)!
  -- Instead, compare q_b^3 + 2*q_b^2 + (3+A)*q_b + (2+A) + (1+A+A^2)/q_b = C^3!
  -- Multiply by q_b: LHS(q_b) = C^3 * q_b.
  -- Notice f(x) = C^3 * x - ((x^2 + x + 1)^2 + A*(x^2 + x + 1) + A^2):
  -- Wait: for 1 <= x <= C - 1, is ((x^2+x+1)^2 + A*(x^2+x+1) + A^2) < C^3 * x?
  -- At x = 1: (3^2 + 3A + A^2) = 9 + 3A + A^2 < 27*A^3 <= C^3 * 1!
  -- At x = C - 1: checked positive by poly_3m!
  -- Because g(x) = (x^2+x+1)^2 + A*(x^2+x+1) + A^2 - C^3 * x is CONVEX in x, max on [1, C-1] is at endpoints!
  -- Even simpler in pure ℕ: prove directly for ANY 1 <= x <= C - 1 that
  --   ((x^2 + x + 1)^2 + A*(x^2 + x + 1) + A^2) < C^3 * x!
  -- Factor: C^3 * x - (x^4 + 2x^3 + (3+A)x^2 + (2+A)x + (1+A+A^2))
  --       = x * (C^3 - x^3 - 2x^2 - (3+A)x - (2+A)) - (1 + A + A^2)
  -- Since x <= C - 1, x^3 + 2x^2 + (3+A)x + (2+A) <= (C-1)^3 + 2(C-1)^2 + (3+A)(C-1) + (2+A)!!
  -- And since x >= 1: x * (C^3 - RHS(C-1)) >= 1 * (C^3 - RHS(C-1)) > 1 + A + A^2!!
  have hRHS_bound : q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A) ≤
      (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + (3 + A) * (C - 1) + (2 + A) := by
    have h3 : q_b ^ 3 ≤ (C - 1) ^ 3 := Nat.pow_le_pow_left hqb_le 3
    have h2 : q_b ^ 2 ≤ (C - 1) ^ 2 := Nat.pow_le_pow_left hqb_le 2
    have h1 : (3 + A) * q_b ≤ (3 + A) * (C - 1) := Nat.mul_le_mul_left _ hqb_le
    omega
  have hgap : (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + (3 + A) * (C - 1) + (2 + A) + (1 + A + A ^ 2) < C ^ 3 := by
    -- Wait: (C-1)^3 + 2*(C-1)^2 + (3+A)*(C-1) + (2+A) + (1+A+A^2)
    --     = C^3 - C^2 + (2+A)*C + (1+A+A^2) - 1!
    -- Wait: let's check if (C - 1)^3 + ... + (1 + A + A^2) < C^3 in ℤ/ℕ!
    -- Since C = A*Q with A >= 3, Q >= 3: C^2 = A^2 * Q^2 >= 9*A^2, while (2+A)*C + A^2 = (2+A)*A*Q + A^2!
    -- For Q = 3, A = 3: C = 9, C^2 = 81, (2+3)*9 + 9 = 54 < 81!
    -- Substitute A = 3 + a, Q = 3 + b!
    obtain ⟨a, ha⟩ : ∃ a, A = 3 + a := ⟨A - 3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, Q = 3 + b := ⟨Q - 3, by omega⟩
    have hC_eq : C = (3 + a) * (3 + b) := by dsimp only [C]; rw [ha, hb]
    have hCm1 : (C - 1 : ℕ) + 1 = C := Nat.sub_add_cancel (by omega)
    zify [show 1 ≤ C by omega]
    rw [hC_eq, ha]
    have hpos : ((3 + (a : ℤ)) * (3 + (b : ℤ))) ^ 3 -
        (((3 + (a : ℤ)) * (3 + (b : ℤ)) - 1) ^ 3 + 2 * ((3 + (a : ℤ)) * (3 + (b : ℤ)) - 1) ^ 2 +
          (3 + (3 + (a : ℤ))) * ((3 + (a : ℤ)) * (3 + (b : ℤ)) - 1) + (2 + (3 + (a : ℤ))) +
          (1 + (3 + (a : ℤ)) + (3 + (a : ℤ)) ^ 2)) =
        23 + 23 * (a : ℤ) + 39 * (b : ℤ) + 5 * (a : ℤ) ^ 2 + 28 * (a : ℤ) * (b : ℤ) +
          9 * (b : ℤ) ^ 2 + 5 * (a : ℤ) ^ 2 * (b : ℤ) + 6 * (a : ℤ) * (b : ℤ) ^ 2 +
          (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by ring
    push_cast
    linarith [show (0 : ℤ) ≤ 23 * (a : ℤ) + 39 * (b : ℤ) + 5 * (a : ℤ) ^ 2 +
      28 * (a : ℤ) * (b : ℤ) + 9 * (b : ℤ) ^ 2 + 5 * (a : ℤ) ^ 2 * (b : ℤ) +
      6 * (a : ℤ) * (b : ℤ) ^ 2 + (a : ℤ) ^ 2 * (b : ℤ) ^ 2 by positivity]
  have hid2 : q_b * (q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A)) + (1 + A + A ^ 2) = q_b * C ^ 3 := by
    linarith [show (q_b ^ 2 + q_b + 1) ^ 2 + A * (q_b ^ 2 + q_b + 1) + A ^ 2 =
      q_b * (q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A)) + (1 + A + A ^ 2) by ring,
      show C ^ 3 * q_b = q_b * C ^ 3 by ring]
  have hlt_all : q_b * (q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A)) + (1 + A + A ^ 2) < q_b * C ^ 3 := by
    have h1 : q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A) + (1 + A + A ^ 2) < C ^ 3 :=
      lt_of_le_of_lt (Nat.add_le_add_right hRHS_bound _) hgap
    have h2 : q_b * (q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A) + (1 + A + A ^ 2)) < q_b * C ^ 3 :=
      Nat.mul_lt_mul_of_pos_left h1 hqb_pos
    have h3 : 1 + A + A ^ 2 ≤ q_b * (1 + A + A ^ 2) := Nat.le_mul_of_pos_left _ hqb_pos
    linarith [mul_add q_b (q_b ^ 3 + 2 * q_b ^ 2 + (3 + A) * q_b + (2 + A)) (1 + A + A ^ 2)]
  omega

/-! ### Thm S2 (D4.1) : Mod-4 sur `(e₀ = 3, e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4)` ⇒ `q₀ ≡ 3, q₁ ≡ 3 [4]`, `e₁, b₁` impairs, `3 * b₁ ≠ 2 * e₁` -/

theorem e0_three_e2_two_a2_zero_g1_zero_g2_four_mod4_pure_nat
    {q₁ q₂ q₀ p e₁ b₁ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) (hq₀_odd : q₀ % 2 = 1)
    (hp_mod4 : p % 4 = 1)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₀)
    (hσ2 : σ 1 (q₂ ^ 4) = q₁ ^ b₁ * q₀)
    (hσ0 : σ 1 (q₀ ^ 6) = p * q₂ ^ 4) :
    q₀ % 4 = 3 ∧ q₁ % 4 = 3 ∧ e₁ % 2 = 1 ∧ b₁ % 2 = 1 ∧ 3 * b₁ ≠ 2 * e₁ := by
  have hsq4 : ∀ q : ℕ, q % 2 = 1 → (q : ZMod 4) ^ 2 = 1 := by
    intro q hqo
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h | h
    · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
    · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
  have h0_mod : (q₀ : ZMod 4) + 2 = 1 := by
    have h1 := sigma_prime_pow_mod4_t50 (m := 3) hq₀ hq₀_odd
    rw [show 2 * 3 = 6 by decide, hσ0] at h1
    simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte] at h1
    have hpz : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hp_mod4]; norm_num
    have hq2_4 : (q₂ : ZMod 4) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq4 q₂ hq₂_odd, one_pow]
    push_cast at h1
    rw [hpz, hq2_4, one_mul] at h1
    exact h1.symm
  have hq0_3 : q₀ % 4 = 3 := by
    have hmod : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exfalso
      have : (q₀ : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; norm_num
      rw [this] at h0_mod; exact absurd h0_mod (by decide)
    · exact h3
  have hq0_z : (q₀ : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hq0_3]; norm_num
  have he1_odd : e₁ % 2 = 1 := by
    have h1 := sigma_prime_pow_mod4_t50 (m := e₁) hq₁ hq₁_odd
    rw [hσ1, hq0_z] at h1
    split_ifs at h1 with hev
    · exact absurd h1 (by decide)
    · omega
  have h2_eq : (q₁ : ZMod 4) ^ b₁ * 3 = 1 := by
    have h2 := sigma_prime_pow_mod4_t50 (m := 2) hq₂ hq₂_odd
    rw [show 2 * 2 = 4 by decide, hσ2] at h2
    simp only [show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte] at h2
    push_cast at h2
    rw [hq0_z] at h2
    exact h2
  have hb1_odd : b₁ % 2 = 1 := by
    by_contra hev
    have hb_ev : b₁ = 2 * (b₁ / 2) := by omega
    have hpow : (q₁ : ZMod 4) ^ b₁ = 1 := by rw [hb_ev, pow_mul, hsq4 q₁ hq₁_odd, one_pow]
    rw [hpow] at h2_eq
    exact absurd h2_eq (by decide)
  have hq1_3 : q₁ % 4 = 3 := by
    have hb_od : b₁ = 2 * (b₁ / 2) + 1 := by omega
    have hpow : (q₁ : ZMod 4) ^ b₁ = (q₁ : ZMod 4) := by
      rw [hb_od, pow_succ, pow_mul, hsq4 q₁ hq₁_odd, one_pow, one_mul]
    rw [hpow] at h2_eq
    have hmod : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exfalso
      have : (q₁ : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; norm_num
      rw [this] at h2_eq; exact absurd h2_eq (by decide)
    · exact h3
  exact ⟨hq0_3, hq1_3, he1_odd, hb1_odd, by omega⟩

/-! ### Thm S3 (D4.2a) : `e₀ = 3, q₀ = q_max, e₂ = 2, a₂ = 1, b₁ = 0, g₂ ≥ 1` ⇒ `False` (pur `ℕ`) -/

theorem e0_three_e2_two_a2_one_b1_zero_g2_ge_one_impossible_pure_nat
    {q₁ q₂ q₀ e₁ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁₂ : q₁ < q₂) (hq₁3 : 3 ≤ q₁)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ * q₀)
    (hσ2 : σ 1 (q₂ ^ 4) = q₀)
    (hq₂_dvd : q₂ ∣ σ 1 (q₀ ^ 6)) : False := by
  have hq0_mod : q₀ % q₂ = 1 := by
    rw [← hσ2, sigma_one_prime_pow hq₂]
    have h1 : ∑ i ∈ Finset.range 5, q₂ ^ i = 1 + q₂ * (1 + q₂ + q₂ ^ 2 + q₂ ^ 3) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₂.one_lt]
  have hq0_z : (q₀ : ZMod q₂) = 1 := by rw [← ZMod.natCast_mod, hq0_mod]; simp
  have h7_dvd : q₂ ∣ 7 := by
    have h0 : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq₂_dvd
    rw [sigma_one_prime_pow hq₀] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    push_cast at h0
    rw [hq0_z] at h0
    have h7 : ((7 : ℕ) : ZMod q₂) = 0 := by norm_num at h0 ⊢; exact h0
    exact (ZMod.natCast_eq_zero_iff 7 q₂).mp h7
  have hq₂_eq7 : q₂ = 7 := ((Nat.prime_dvd_prime_iff_eq hq₂ (by norm_num : Nat.Prime 7)).mp h7_dvd)
  subst hq₂_eq7
  have hq0_eq : q₀ = 2801 := by
    rw [← hσ2, sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  subst hq0_eq
  have hq₁_cases : q₁ = 3 ∨ q₁ = 5 := by
    have hne4 : q₁ ≠ 4 := fun h ↦ by subst h; exact (by norm_num : ¬ Nat.Prime 4) hq₁
    have hne6 : q₁ ≠ 6 := fun h ↦ by subst h; exact (by norm_num : ¬ Nat.Prime 6) hq₁
    omega
  rcases hq₁_cases with rfl | rfl
  · have he_le4 : e₁ ≤ 4 := by
      by_contra h5
      have hge : 3 ^ 10 ≤ σ 1 (3 ^ (2 * e₁)) := by
        rw [sigma_one_prime_pow Nat.prime_three, Finset.sum_range_succ]
        have : 3 ^ 10 ≤ 3 ^ (2 * e₁) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hσ1] at hge; norm_num at hge
    interval_cases e₁ <;> rw [sigma_one_prime_pow Nat.prime_three] at hσ1 <;>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hσ1 <;> norm_num at hσ1
  · have he_le3 : e₁ ≤ 3 := by
      by_contra h4
      have hge : 5 ^ 8 ≤ σ 1 (5 ^ (2 * e₁)) := by
        rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5), Finset.sum_range_succ]
        have : 5 ^ 8 ≤ 5 ^ (2 * e₁) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hσ1] at hge; norm_num at hge
    interval_cases e₁ <;> rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)] at hσ1 <;>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hσ1 <;> norm_num at hσ1

/-! ### Thm S4 (D4.3) : `e₀ = 3, q₀ = q_max, e₂ = 1, Case 3B, b₁ = 0, g₂ = 1` ⇒ `False` (pur `ℕ`) -/

theorem e0_three_e2_one_case3B_b1_zero_g2_eq_one_impossible_pure_nat
    {q₂ q₀ : ℕ} (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hσ2 : q₂ ^ 2 + q₂ + 1 = q₀)
    (hq₂_dvd : q₂ ∣ σ 1 (q₀ ^ 6)) : False := by
  have hq0_mod : q₀ % q₂ = 1 := by
    have h1 : q₀ = 1 + q₂ * (q₂ + 1) := by linarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₂.one_lt]
  have hq0_z : (q₀ : ZMod q₂) = 1 := by rw [← ZMod.natCast_mod, hq0_mod]; simp
  have h7_dvd : q₂ ∣ 7 := by
    have h0 : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq₂_dvd
    rw [sigma_one_prime_pow hq₀] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    push_cast at h0
    rw [hq0_z] at h0
    have h7 : ((7 : ℕ) : ZMod q₂) = 0 := by norm_num at h0 ⊢; exact h0
    exact (ZMod.natCast_eq_zero_iff 7 q₂).mp h7
  have hq₂_eq7 : q₂ = 7 := (Nat.prime_dvd_prime_iff_eq hq₂ (by norm_num : Nat.Prime 7)).mp h7_dvd
  subst hq₂_eq7
  have hq0_57 : q₀ = 57 := by omega
  subst hq0_57
  exact (by norm_num : ¬ Nat.Prime 57) hq₀

/-! ### Thm S5 : Filtre anti-*spoof* `descartesSpoof` (`O(1)` pur `ℕ`) -/

theorem descartesSpoof_and_t29_t30_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    7 ^ 5 + 1 = 8 * 11 * 191 ∧
    (3 ^ 6 + 3 ^ 5 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 1093 ∧ Nat.Prime 1093) ∧
    (7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801 ∧ Nat.Prime 2801) ∧
    (7 ^ 2 + 7 + 1 = 57 ∧ ¬ Nat.Prime 57) := by
  exact ⟨descartesSpoof_t26_v10_filter.1, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_not_three_dvd_sub_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_two_a2_zero_g1_zero_g2_four_mod4_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_two_a2_one_b1_zero_g2_ge_one_impossible_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_one_case3B_b1_zero_g2_eq_one_impossible_pure_nat
#print axioms Strategy.Proofs.descartesSpoof_and_t29_t30_filter
"""

t0 = time.monotonic()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
dt = time.monotonic() - t0
print(f"Exit code: {proc.returncode} ({dt:.2f}s)")
if proc.stdout:
    print("STDOUT:\n" + proc.stdout)
if proc.stderr:
    print("STDERR:\n" + proc.stderr)
sys.exit(proc.returncode)
