module

public import Strategy.Proofs.RadicalRegimeOchemCore
import Mathlib.Tactic.Linarith

/-!
# Depth-2 Modular Bridge Resultants, Twin-Root Congruence, Quadratic Rigidity & Sign-Invariant `C2` Resultants

Pure `ℕ`/`ℤ` arithmetic engine (zero `sorry`, zero `axiom`, zero `native_decide`) supplying all
algebraic resultant, rigidity, and divisibility bounds needed for the unconditional sub-`73/122`
odd-perfect radical bound `(radical n) ^ 92 < n ^ 55`:

* **Block 1 — Depth-2 Modular Bridge Resultants**:
  - `depth2_resultant_R1_dvd`, `depth2_resultant_R1` (`p ^ 4 ≤ 7 * y ^ 7`, hence `≤ 8 * y ^ 7`),
  - `depth2_resultant_R2_dvd`, `depth2_resultant_R2` (`p ^ 2 ≤ 6 * y ^ 7`),
  - `nuclear_resultant_1B` (`p ^ 4 ≤ 5388 * y₂ ^ 7 ∨ p ^ 2 * y₂ ≤ 297 * y₁ ^ 8`),
  - `depth2_resultant_R3a_dvd`, `depth2_resultant_R3a` (`p ≤ 38 * y₀ ^ 7`),
    `depth2_resultant_R3a_r11` (`p ≤ 17 * y₀ ^ 7`),
  - `depth2_resultant_R3b_dvd`, `depth2_resultant_R3b` (`p ^ 2 ≤ 24 * y₀ ^ 7`),
    `depth2_resultant_R3b_r11` (`p ^ 2 ≤ 12 * y₀ ^ 7`).
* **Block 2 — Unified Twin-Root Congruence**:
  - `twin_root_congruence_unified` (both signs with 1-line parity kill of `Tw-0`),
  - `twin_root_disjunction`, `twin_root_disjunction_r11`,
  - `tw1_not_tw2_q5_lt_r2_pow4` (`q ^ 5 < 5037 * r₂ ^ 4`),
    `tw1_not_tw2_q5_lt_r2_pow4_of_c_ge2` (`q ^ 5 < 2187 * r₂ ^ 4`).
* **Block 3 — Quadratic Rigidity, Reciprocal Super-Rigidity & Non-Square Discriminant Rigidity**:
  - `c2_quadratic_rigidity_lin`,
  - `c2_reciprocal_super_rigidity_dvd`, `c2_reciprocal_super_rigidity` (`{SR1, SR2+QR1, QR2}`),
  - `c2_quadratic_rigidity_sq` (`a₁ * b ≠ c ^ 2`),
  - `phi3_quotient_not_sq`, `c2_nonsquare_disc_rigidity`.
* **Block 4 — Sign-Invariant Positive-Definite Modular Resultants (`Key #3`, `NTR`, `Res6`, `Res5`, `Res4`)**:
  - `c2_A1_resultant_key3` (`p ^ 2 ≤ 24 * r₁ ^ 3`),
  - `c2_no_twin_reciprocity` (`p ^ 2 < 38 * r₂ ^ 3`),
  - `c2_resultant_Res6` (`p ^ 2 < 286 * t ^ 7`), `c2_resultant_Res6_t7` (`p ^ 2 < 222 * t ^ 7`),
  - `c2_resultant_Res5_dvd`, `c2_resultant_Res5` (`p ^ 2 * u ^ 4 * r₂ ≤ 113 * r₁ ^ 8 ∨ p ^ 4 ≤ 24093 * r₂ ^ 7`),
  - `c2_resultant_Res4_dvd`, `c2_resultant_Res4` (`p ^ 2 * r₁ ^ (4 * d) ≤ 44 * t ^ 15`).
-/

public section

namespace Strategy.Proofs

/-! ### Shared Elementary `Φ₃` & Parity Helpers -/

private theorem phi3_odd_res (x : ℕ) : Odd (x ^ 2 + x + 1) := by
  rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 + t, by ring⟩
  · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩

/-- A `Φ₃` value `a^2 + a + 1` (`1 ≤ a`) can never equal `s^2 * r₁^2` (`1 ≤ r₁`). -/
theorem phi3_quotient_not_sq {a r₁ c_a : ℕ} (ha : 1 ≤ a) (_hr1 : 1 ≤ r₁)
    (h : a ^ 2 + a + 1 = c_a * r₁ ^ 2) : ¬ ∃ s : ℕ, c_a = s ^ 2 := by
  rintro ⟨s, rfl⟩
  have h1 : (2 * s * r₁) ^ 2 = (2 * a + 1) ^ 2 + 3 := by
    calc (2 * s * r₁) ^ 2 = 4 * (s ^ 2 * r₁ ^ 2) := by ring
      _ = 4 * (a ^ 2 + a + 1) := by rw [← h]
      _ = (2 * a + 1) ^ 2 + 3 := by ring
  have hgt : 2 * a + 1 < 2 * s * r₁ := by
    by_contra hle
    have hsq : (2 * s * r₁) ^ 2 ≤ (2 * a + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  nlinarith only [h1, hgt, ha]

private theorem phi3_eq_mul_sq_ge_three {x r c : ℕ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (heq : x ^ 2 + x + 1 = c * r ^ 2) : 3 ≤ c := by
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; nlinarith
  have hc1 : c ≠ 1 := by
    intro h1; exact phi3_quotient_not_sq hx hr heq ⟨1, by omega⟩
  have hc2 : c ≠ 2 := by
    intro h2
    have hodd := phi3_odd_res x
    rw [heq, h2] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨r ^ 2, by ring⟩
  omega

private theorem phi3_twin_sign_split {m x y : ℕ} (hm : m.Prime) (hxy : x < y)
    (hx : m ∣ x ^ 2 + x + 1) (hy : m ∣ y ^ 2 + y + 1) :
    ∃ c : ℕ, 1 ≤ c ∧ (x + y + 1 = c * m ∨ y = c * m + x) := by
  have hsub : (y - x) * (x + y + 1) + (x ^ 2 + x + 1) = y ^ 2 + y + 1 := by
    zify [le_of_lt hxy]; ring
  have hdvd : m ∣ (y - x) * (x + y + 1) :=
    (Nat.dvd_add_left hx).mp (hsub.symm ▸ hy)
  rcases hm.dvd_mul.mp hdvd with h1 | h2
  · obtain ⟨c, hc⟩ := h1
    have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inr (by rw [mul_comm]; omega)⟩
  · obtain ⟨c, hc⟩ := h2
    have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inl (by rw [mul_comm]; exact hc)⟩

/-! ### Block 1 — Depth-2 Modular Bridge Resultants (`R1`, `R2`, `Nuclear 1B`, `R3a`, `R3b`) -/

/-- Algebraic core of `depth2_resultant_R1`: exact `ℤ`-divisibility `(y : ℤ) ∣ R₁` and
positive-definite identity `4 * R₁ = (2 * v + b₁ * U) ^ 2 + (4 * k + 3) * U ^ 2 > 0`. -/
theorem depth2_resultant_R1_dvd
    {p q r y k j c₀ : ℕ} (hj : 1 ≤ j) (hc₀ : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r ^ 2 + r + 1 = j * q ^ 2)
    (hy_eq : y ^ 2 + y + 1 = c₀ * r ^ 2) (hy_p1 : y ∣ p + 1) :
    let A : ℤ := (c₀ : ℤ) * (j : ℤ)
    let B : ℤ := (c₀ : ℤ) + 1
    let b₁ : ℤ := 2 * (k : ℤ) + 1
    let c₁ : ℤ := ((k : ℤ) + 1) ^ 2
    let U : ℤ := A ^ 2 * b₁ + 2 * A * B
    let v : ℤ := ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) - A ^ 2 * c₁
    let R₁ : ℤ := c₁ * U ^ 2 + b₁ * U * v + v ^ 2
    (y : ℤ) ∣ R₁ ∧ 4 * R₁ = (2 * v + b₁ * U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 ∧ 0 < R₁ := by
  intro A B b₁ c₁ U v R₁
  set Q : ℤ := (q : ℤ) ^ 2
  have hQpoly : (y : ℤ) ∣ Q ^ 2 + b₁ * Q + c₁ := by
    have hp1z : (y : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hy_p1
    have hP1 : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by
      have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
      linarith
    have hid : Q ^ 2 + b₁ * Q + c₁ =
        ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) * ((q : ℤ) ^ 2 - (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [Q, b₁, c₁]; ring
    rw [hid, hP1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1z _) _
  have hP2 : (y : ℤ) ∣ (c₀ : ℤ) * (r : ℤ) ^ 2 - 1 := by
    have hyz : (y : ℤ) ^ 2 + (y : ℤ) + 1 = (c₀ : ℤ) * (r : ℤ) ^ 2 := by exact_mod_cast hy_eq
    refine ⟨(y : ℤ) + 1, ?_⟩; linarith
  have hP3 : (y : ℤ) ∣ (c₀ : ℤ) * (r : ℤ) - (A * Q - B) := by
    have hrz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (j : ℤ) * Q := by dsimp only [Q]; exact_mod_cast hr_eq
    have hid : (c₀ : ℤ) * (r : ℤ) - (A * Q - B) = -((c₀ : ℤ) * (r : ℤ) ^ 2 - 1) := by
      dsimp only [A, B]
      have : (c₀ : ℤ) * ((r : ℤ) ^ 2 + (r : ℤ) + 1) = (c₀ : ℤ) * ((j : ℤ) * Q) :=
        congrArg ((c₀ : ℤ) * ·) hrz
      linarith
    rw [hid]; exact dvd_neg.mpr hP2
  have hQuad2 : (y : ℤ) ∣ A ^ 2 * Q ^ 2 - 2 * A * B * Q + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) := by
    have hid : A ^ 2 * Q ^ 2 - 2 * A * B * Q + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) =
        (c₀ : ℤ) * ((c₀ : ℤ) * (r : ℤ) ^ 2 - 1) +
        ((c₀ : ℤ) * (r : ℤ) - (A * Q - B)) *
          (((c₀ : ℤ) * (r : ℤ) - (A * Q - B)) - 2 * (c₀ : ℤ) * (r : ℤ)) := by
      dsimp only [A, B]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hP2 _) (dvd_mul_of_dvd_left hP3 _)
  have hL : (y : ℤ) ∣ v - U * Q := by
    have hid : v - U * Q =
        (A ^ 2 * Q ^ 2 - 2 * A * B * Q + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1)) -
        A ^ 2 * (Q ^ 2 + b₁ * Q + c₁) := by
      dsimp only [U, v, b₁, c₁]; ring
    rw [hid]
    exact dvd_sub hQuad2 (dvd_mul_of_dvd_right hQpoly _)
  have hR1_dvd : (y : ℤ) ∣ R₁ := by
    have hid : R₁ = U ^ 2 * (Q ^ 2 + b₁ * Q + c₁) + (v - U * Q) * (v + U * Q + b₁ * U) := by
      dsimp only [R₁]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hQpoly _) (dvd_mul_of_dvd_left hL _)
  have h4R1 : 4 * R₁ = (2 * v + b₁ * U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by
    dsimp only [R₁, b₁, c₁]; ring
  have hU_pos : 0 < U := by
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hb1_pos : 0 < b₁ := by dsimp only [b₁]; positivity
    dsimp only [U]; positivity
  have hR1_pos : 0 < R₁ := by nlinarith [sq_nonneg (2 * v + b₁ * U)]
  exact ⟨hR1_dvd, h4R1, hR1_pos⟩

private theorem r1_poly_upper {k j c₀ : ℤ} (hk : 3 ≤ k) (hj : 3 ≤ j) (hc : 3 ≤ c₀) :
    let A : ℤ := c₀ * j
    let B : ℤ := c₀ + 1
    let C : ℤ := c₀ ^ 2 + c₀ + 1
    let b₁ : ℤ := 2 * k + 1
    let c₁ : ℤ := (k + 1) ^ 2
    let U : ℤ := A ^ 2 * b₁ + 2 * A * B
    let v : ℤ := C - A ^ 2 * c₁
    531441 * (c₁ * U ^ 2 + b₁ * U * v + v ^ 2) ≤ 2441419 * (k * j * c₀) ^ 4 := by
  intro A B C b₁ c₁ U v
  have hR1_exp : c₁ * U ^ 2 + b₁ * U * v + v ^ 2 =
      A ^ 2 * (k + 1) ^ 2 * (A ^ 2 * (k + 1) ^ 2 + 2 * A * B * (2 * k + 1) + 4 * B ^ 2) +
      C * (A ^ 2 * (2 * k ^ 2 - 1) + 2 * A * B * (2 * k + 1)) + C ^ 2 := by
    dsimp only [U, v, b₁, c₁]; ring
  have hA_eq : A = c₀ * j := rfl
  have hB_eq : B = c₀ + 1 := rfl
  have hC_eq : C = c₀ ^ 2 + c₀ + 1 := rfl
  rw [hR1_exp]
  clear U v b₁ c₁ hR1_exp
  have hA_ge : 3 * c₀ ≤ A := by rw [hA_eq]; nlinarith only [hj, hc]
  have hA_pos : 0 < A := by nlinarith only [hA_ge, hc]
  have hB_pos : 0 < B := by rw [hB_eq]; omega
  have hC_pos : 0 < C := by rw [hC_eq]; nlinarith only [hc]
  have hB_le : 9 * B ≤ 4 * A := by rw [hB_eq]; linarith only [hA_ge, hc]
  have hC_le : 81 * C ≤ 13 * A ^ 2 := by
    have h1 : 9 * C ≤ 13 * c₀ ^ 2 := by rw [hC_eq]; nlinarith only [hc]
    have h2 : 9 * c₀ ^ 2 ≤ A ^ 2 := by nlinarith only [hA_ge, hc]
    linarith only [h1, h2]
  have hk_2 : 3 * (2 * k + 1) ≤ 7 * k := by omega
  have hk_sq : 9 ≤ k ^ 2 := by nlinarith only [hk]
  have hk1_sq : 9 * (k + 1) ^ 2 ≤ 16 * k ^ 2 := by nlinarith only [hk]
  have hA2_pos : 0 ≤ A ^ 2 := sq_nonneg A
  have hterm_AB : 81 * (2 * A * B * (2 * k + 1)) ≤ 56 * A ^ 2 * k ^ 2 := by
    have ha : 2 * A * (9 * B) ≤ 2 * A * (4 * A) := by nlinarith only [hA_pos, hB_le]
    have hb : (2 * A * (9 * B)) * (3 * (2 * k + 1)) ≤ (2 * A * (4 * A)) * (7 * k) :=
      mul_le_mul ha hk_2 (by omega) (by nlinarith only [hA_pos])
    have hc' : 3 * (56 * A ^ 2 * k) ≤ 56 * A ^ 2 * k ^ 2 := by
      have : 0 ≤ A ^ 2 * k := mul_nonneg hA2_pos (by omega)
      nlinarith only [hk, this]
    linarith only [hb, hc']
  have hterm_B2 : 729 * (4 * B ^ 2) ≤ 64 * A ^ 2 * k ^ 2 := by
    have h1 : 81 * (4 * B ^ 2) ≤ 64 * A ^ 2 := by nlinarith only [hB_pos, hB_le]
    have h2 : 9 * (64 * A ^ 2) ≤ 64 * A ^ 2 * k ^ 2 := by nlinarith only [hk_sq, hA2_pos]
    linarith only [h1, h2]
  have hR1_0 : 6561 * (A ^ 2 * (k + 1) ^ 2 *
        (A ^ 2 * (k + 1) ^ 2 + 2 * A * B * (2 * k + 1) + 4 * B ^ 2)) ≤
      29824 * A ^ 4 * k ^ 4 := by
    have h1 : 9 * (A ^ 2 * (k + 1) ^ 2) ≤ 16 * A ^ 2 * k ^ 2 := by
      have := mul_le_mul_of_nonneg_left hk1_sq hA2_pos; linarith only [this]
    have hinner : 729 * (A ^ 2 * (k + 1) ^ 2 + 2 * A * B * (2 * k + 1) + 4 * B ^ 2) ≤
        1864 * A ^ 2 * k ^ 2 := by linarith only [h1, hterm_AB, hterm_B2]
    have hinner_nn : 0 ≤ 729 * (A ^ 2 * (k + 1) ^ 2 + 2 * A * B * (2 * k + 1) + 4 * B ^ 2) := by
      have : 0 ≤ A ^ 2 * (k + 1) ^ 2 := by positivity
      have : 0 ≤ 2 * A * B * (2 * k + 1) := by positivity
      have : 0 ≤ 4 * B ^ 2 := by positivity
      linarith
    have hout : (9 * (A ^ 2 * (k + 1) ^ 2)) *
        (729 * (A ^ 2 * (k + 1) ^ 2 + 2 * A * B * (2 * k + 1) + 4 * B ^ 2)) ≤
        (16 * A ^ 2 * k ^ 2) * (1864 * A ^ 2 * k ^ 2) :=
      mul_le_mul h1 hinner hinner_nn (by positivity)
    linarith only [hout]
  have hR1_1 : 59049 * (C * (A ^ 2 * (2 * k ^ 2 - 1) + 2 * A * B * (2 * k + 1))) ≤
      2834 * A ^ 4 * k ^ 4 := by
    have hinner : 81 * (A ^ 2 * (2 * k ^ 2 - 1) + 2 * A * B * (2 * k + 1)) ≤
        218 * A ^ 2 * k ^ 2 := by linarith only [hterm_AB, hA2_pos]
    have hinner_nn : 0 ≤ 81 * (A ^ 2 * (2 * k ^ 2 - 1) + 2 * A * B * (2 * k + 1)) := by
      have h2k : 0 ≤ 2 * k ^ 2 - 1 := by nlinarith only [hk]
      have : 0 ≤ A ^ 2 * (2 * k ^ 2 - 1) := mul_nonneg hA2_pos h2k
      have : 0 ≤ 2 * A * B * (2 * k + 1) := by positivity
      linarith
    have h1 : (81 * C) * (81 * (A ^ 2 * (2 * k ^ 2 - 1) + 2 * A * B * (2 * k + 1))) ≤
        (13 * A ^ 2) * (218 * A ^ 2 * k ^ 2) :=
      mul_le_mul hC_le hinner hinner_nn (by positivity)
    have h2 : 9 * (2834 * A ^ 4 * k ^ 2) ≤ 2834 * A ^ 4 * k ^ 4 := by
      have : 0 ≤ A ^ 4 * k ^ 2 := by positivity
      nlinarith only [hk_sq, this]
    linarith only [h1, h2]
  have hR1_2 : 531441 * C ^ 2 ≤ 169 * A ^ 4 * k ^ 4 := by
    have h1 : 6561 * C ^ 2 ≤ 169 * A ^ 4 := by nlinarith only [hC_pos, hC_le]
    have hk4 : 81 ≤ k ^ 4 := by nlinarith only [hk_sq]
    have h2 : 81 * (169 * A ^ 4) ≤ 169 * A ^ 4 * k ^ 4 := by
      have : 0 ≤ A ^ 4 := by positivity
      nlinarith only [hk4, this]
    linarith only [h1, h2]
  have hA4 : A ^ 4 * k ^ 4 = (k * j * c₀) ^ 4 := by rw [hA_eq]; ring
  rw [← hA4]
  linarith only [hR1_0, hR1_1, hR1_2]

/-- **[Depth-2 Resultant `R1`]**:
From `q^2 + q + 1 = k * p`, `r^2 + r + 1 = j * q^2`, `y^2 + y + 1 = c₀ * r^2`, and `y ∣ p + 1`
(`19 ≤ q`, `33 ≤ r`, `3 ≤ k`, `3 ≤ j`, `1 ≤ c₀`), we automatically obtain `3 ≤ c₀`, `57 ≤ y`,
and `p ^ 4 ≤ 7 * y ^ 7` (hence also `p ^ 4 ≤ 8 * y ^ 7`). -/
theorem depth2_resultant_R1
    {p q r y k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr33 : 33 ≤ r)
    (hk3 : 3 ≤ k) (hj3 : 3 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r ^ 2 + r + 1 = j * q ^ 2)
    (hy_eq : y ^ 2 + y + 1 = c₀ * r ^ 2) (hy_p1 : y ∣ p + 1) :
    p ^ 4 ≤ 7 * y ^ 7 := by
  have hy_ge1 : 1 ≤ y := by
    by_contra h0; have : y = 0 := by omega
    rw [this] at hy_eq; nlinarith only [hy_eq, hr33, hc₀1]
  have hc₀3 : 3 ≤ c₀ := phi3_eq_mul_sq_ge_three hy_ge1 (by omega) hy_eq
  have hy57 : 57 ≤ y := by
    have : 3 * 33 ^ 2 ≤ y ^ 2 + y + 1 := by
      rw [hy_eq]; exact Nat.mul_le_mul hc₀3 (Nat.pow_le_pow_left hr33 2)
    nlinarith only [this]
  obtain ⟨hR1_dvd, _, hR1_pos⟩ :=
    depth2_resultant_R1_dvd (by omega) hc₀1 hk hr_eq hy_eq hy_p1
  have hy_le_R1 := Int.le_of_dvd hR1_pos hR1_dvd
  have hpoly := r1_poly_upper (k := (k : ℤ)) (j := (j : ℤ)) (c₀ := (c₀ : ℤ))
    (by exact_mod_cast hk3) (by exact_mod_cast hj3) (by exact_mod_cast hc₀3)
  have hy_nat : 531441 * y ≤ 2441419 * (k * j * c₀) ^ 4 := by
    have hZ : 531441 * (y : ℤ) ≤ 2441419 * ((k : ℤ) * (j : ℤ) * (c₀ : ℤ)) ^ 4 :=
      le_trans (by linarith only [hy_le_R1]) hpoly
    exact_mod_cast hZ
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hr1089 : 1089 * (j * q ^ 2) ≤ 1123 * r ^ 2 := by rw [← hr_eq]; nlinarith only [hr33]
  have hy3249 : 3249 * (c₀ * r ^ 2) ≤ 3307 * y ^ 2 := by rw [← hy_eq]; nlinarith
  have hchain : (361 * 1089 * 3249) * (k * j * c₀ * p) ≤ (381 * 1123 * 3307) * y ^ 2 := by
    calc (361 * 1089 * 3249) * (k * j * c₀ * p)
        = 1089 * 3249 * j * c₀ * (361 * (k * p)) := by ring
      _ ≤ 1089 * 3249 * j * c₀ * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
      _ = 381 * 3249 * c₀ * (1089 * (j * q ^ 2)) := by ring
      _ ≤ 381 * 3249 * c₀ * (1123 * r ^ 2) := Nat.mul_le_mul_left _ hr1089
      _ = 381 * 1123 * (3249 * (c₀ * r ^ 2)) := by ring
      _ ≤ 381 * 1123 * (3307 * y ^ 2) := Nat.mul_le_mul_left _ hy3249
      _ = (381 * 1123 * 3307) * y ^ 2 := by ring
  have hpow4 := Nat.pow_le_pow_left hchain 4
  have hcoef : 2441419 * (381 * 1123 * 3307) ^ 4 ≤ 7 * 531441 * (361 * 1089 * 3249) ^ 4 := by
    norm_num
  have hmul : (531441 * (361 * 1089 * 3249) ^ 4 * y) * p ^ 4 ≤
      (531441 * (361 * 1089 * 3249) ^ 4 * y) * (7 * y ^ 7) := by
    calc (531441 * (361 * 1089 * 3249) ^ 4 * y) * p ^ 4
        = (361 * 1089 * 3249) ^ 4 * p ^ 4 * (531441 * y) := by ring
      _ ≤ (361 * 1089 * 3249) ^ 4 * p ^ 4 * (2441419 * (k * j * c₀) ^ 4) :=
          Nat.mul_le_mul_left _ hy_nat
      _ = 2441419 * ((361 * 1089 * 3249) * (k * j * c₀ * p)) ^ 4 := by ring
      _ ≤ 2441419 * ((381 * 1123 * 3307) * y ^ 2) ^ 4 := Nat.mul_le_mul_left _ hpow4
      _ = (2441419 * (381 * 1123 * 3307) ^ 4) * y ^ 8 := by ring
      _ ≤ (7 * 531441 * (361 * 1089 * 3249) ^ 4) * y ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = (531441 * (361 * 1089 * 3249) ^ 4 * y) * (7 * y ^ 7) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Algebraic core of `depth2_resultant_R2`: all-positive `ℕ` divisibility `y ∣ N₀`. -/
theorem depth2_resultant_R2_dvd
    {p q r y k j c₀ : ℕ}
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r ^ 2 + r + 1 = j * q ^ 2)
    (hy_eq : y ^ 2 + y + 1 = c₀ * r) (hy_p1 : y ∣ p + 1) :
    let A₀ : ℕ := c₀ ^ 2 * j
    let B₀ : ℕ := c₀ ^ 2 + c₀ + 1
    y ∣ A₀ ^ 2 * (k + 1) ^ 2 + A₀ * B₀ * (2 * k + 1) + B₀ ^ 2 := by
  intro A₀ B₀
  suffices hZ : (y : ℤ) ∣
      ((A₀ : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2 + (A₀ : ℤ) * (B₀ : ℤ) * (2 * (k : ℤ) + 1) + (B₀ : ℤ) ^ 2) by
    exact_mod_cast hZ
  set Q : ℤ := (q : ℤ) ^ 2
  set b₁ : ℤ := 2 * (k : ℤ) + 1
  set c₁ : ℤ := ((k : ℤ) + 1) ^ 2
  have hQpoly : (y : ℤ) ∣ Q ^ 2 + b₁ * Q + c₁ := by
    have hp1z : (y : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hy_p1
    have hP1 : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by
      have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
      linarith
    have hid : Q ^ 2 + b₁ * Q + c₁ =
        ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) * ((q : ℤ) ^ 2 - (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [Q, b₁, c₁]; ring
    rw [hid, hP1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1z _) _
  have hcr : (y : ℤ) ∣ (c₀ : ℤ) * (r : ℤ) - 1 := by
    have hyz : (y : ℤ) ^ 2 + (y : ℤ) + 1 = (c₀ : ℤ) * (r : ℤ) := by exact_mod_cast hy_eq
    refine ⟨(y : ℤ) + 1, ?_⟩; linarith
  have hAQ : (y : ℤ) ∣ (A₀ : ℤ) * Q - (B₀ : ℤ) := by
    have hrz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (j : ℤ) * Q := by dsimp only [Q]; exact_mod_cast hr_eq
    have hid : (A₀ : ℤ) * Q - (B₀ : ℤ) =
        ((c₀ : ℤ) * (r : ℤ) - 1) * ((c₀ : ℤ) * (r : ℤ) + 1 + (c₀ : ℤ)) := by
      have hA0 : (A₀ : ℤ) = (c₀ : ℤ) ^ 2 * (j : ℤ) := by dsimp only [A₀]; push_cast; ring
      have hB0 : (B₀ : ℤ) = (c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1 := by dsimp only [B₀]; push_cast; ring
      rw [hA0, hB0]
      have : (c₀ : ℤ) ^ 2 * ((r : ℤ) ^ 2 + (r : ℤ) + 1) = (c₀ : ℤ) ^ 2 * ((j : ℤ) * Q) :=
        congrArg ((c₀ : ℤ) ^ 2 * ·) hrz
      linarith
    rw [hid]
    exact dvd_mul_of_dvd_left hcr _
  have hid : (A₀ : ℤ) ^ 2 * c₁ + (A₀ : ℤ) * (B₀ : ℤ) * b₁ + (B₀ : ℤ) ^ 2 =
      (A₀ : ℤ) ^ 2 * (Q ^ 2 + b₁ * Q + c₁) -
      ((A₀ : ℤ) * Q - (B₀ : ℤ)) * ((A₀ : ℤ) * Q + (B₀ : ℤ) + (A₀ : ℤ) * b₁) := by ring
  change (y : ℤ) ∣ (A₀ : ℤ) ^ 2 * c₁ + (A₀ : ℤ) * (B₀ : ℤ) * b₁ + (B₀ : ℤ) ^ 2
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hQpoly _) (dvd_mul_of_dvd_left hAQ _)

/-- **[Depth-2 Resultant `R2`]**:
From `q^2 + q + 1 = k * p`, `r^2 + r + 1 = j * q^2`, `y^2 + y + 1 = c₀ * r`, and `y ∣ p + 1`
(`19 ≤ q`, `33 ≤ r`, `7 ≤ y`, `3 ≤ k`, `3 ≤ j`, `1 ≤ c₀`), we have `p ^ 2 ≤ 6 * y ^ 7`. -/
theorem depth2_resultant_R2
    {p q r y k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr33 : 33 ≤ r) (hy7 : 7 ≤ y)
    (hk3 : 3 ≤ k) (hj3 : 3 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r ^ 2 + r + 1 = j * q ^ 2)
    (hy_eq : y ^ 2 + y + 1 = c₀ * r) (hy_p1 : y ∣ p + 1) :
    p ^ 2 ≤ 6 * y ^ 7 := by
  have hdvd := depth2_resultant_R2_dvd hk hr_eq hy_eq hy_p1
  set A₀ : ℕ := c₀ ^ 2 * j
  set B₀ : ℕ := c₀ ^ 2 + c₀ + 1
  have hB₀_le : B₀ ≤ A₀ := by
    dsimp only [A₀, B₀]
    have h1 : c₀ ^ 2 + c₀ + 1 ≤ 3 * c₀ ^ 2 := by nlinarith
    have h2 : 3 * c₀ ^ 2 ≤ c₀ ^ 2 * j := by nlinarith
    omega
  have hy_le : y ≤ A₀ ^ 2 * (k + 1) ^ 2 + A₀ * B₀ * (2 * k + 1) + B₀ ^ 2 :=
    Nat.le_of_dvd (by dsimp only [B₀]; positivity) hdvd
  have h3y_le : 3 * y ≤ 8 * A₀ ^ 2 * k ^ 2 := by
    have hk1 : 9 * (k + 1) ^ 2 ≤ 16 * k ^ 2 := by nlinarith
    have hk2 : 9 * (2 * k + 1) ≤ 7 * k ^ 2 := by nlinarith
    have hB2 : 9 * B₀ ^ 2 ≤ A₀ ^ 2 * k ^ 2 := by
      have : B₀ ^ 2 ≤ A₀ ^ 2 := Nat.pow_le_pow_left hB₀_le 2
      have : 9 ≤ k ^ 2 := by nlinarith
      nlinarith
    have hAB : 9 * (A₀ * B₀ * (2 * k + 1)) ≤ 7 * A₀ ^ 2 * k ^ 2 := by
      have : A₀ * B₀ ≤ A₀ ^ 2 := by nlinarith
      nlinarith
    have hA2 : 9 * (A₀ ^ 2 * (k + 1) ^ 2) ≤ 16 * A₀ ^ 2 * k ^ 2 := by nlinarith only [hk1]
    linarith only [hy_le, hA2, hAB, hB2]
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hr1089 : 1089 * (j * q ^ 2) ≤ 1123 * r ^ 2 := by rw [← hr_eq]; nlinarith only [hr33]
  have hy49 : 49 * (c₀ * r) ≤ 57 * y ^ 2 := by rw [← hy_eq]; nlinarith
  have hchain : (361 * 1089 * 49 ^ 2) * (A₀ * k * p) ≤ (381 * 1123 * 57 ^ 2) * y ^ 4 := by
    calc (361 * 1089 * 49 ^ 2) * (A₀ * k * p)
        = 1089 * 49 ^ 2 * c₀ ^ 2 * j * (361 * (k * p)) := by dsimp only [A₀]; ring
      _ ≤ 1089 * 49 ^ 2 * c₀ ^ 2 * j * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
      _ = 381 * 49 ^ 2 * c₀ ^ 2 * (1089 * (j * q ^ 2)) := by ring
      _ ≤ 381 * 49 ^ 2 * c₀ ^ 2 * (1123 * r ^ 2) := Nat.mul_le_mul_left _ hr1089
      _ = 381 * 1123 * (49 * (c₀ * r)) ^ 2 := by ring
      _ ≤ 381 * 1123 * (57 * y ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy49 2)
      _ = (381 * 1123 * 57 ^ 2) * y ^ 4 := by ring
  have hpow2 := Nat.pow_le_pow_left hchain 2
  have hcoef : 8 * (381 * 1123 * 57 ^ 2) ^ 2 ≤ 6 * 3 * (361 * 1089 * 49 ^ 2) ^ 2 := by norm_num
  have hmul : (3 * (361 * 1089 * 49 ^ 2) ^ 2 * y) * p ^ 2 ≤
      (3 * (361 * 1089 * 49 ^ 2) ^ 2 * y) * (6 * y ^ 7) := by
    calc (3 * (361 * 1089 * 49 ^ 2) ^ 2 * y) * p ^ 2
        = (361 * 1089 * 49 ^ 2) ^ 2 * p ^ 2 * (3 * y) := by ring
      _ ≤ (361 * 1089 * 49 ^ 2) ^ 2 * p ^ 2 * (8 * A₀ ^ 2 * k ^ 2) :=
          Nat.mul_le_mul_left _ h3y_le
      _ = 8 * ((361 * 1089 * 49 ^ 2) * (A₀ * k * p)) ^ 2 := by ring
      _ ≤ 8 * ((381 * 1123 * 57 ^ 2) * y ^ 4) ^ 2 := Nat.mul_le_mul_left _ hpow2
      _ = (8 * (381 * 1123 * 57 ^ 2) ^ 2) * y ^ 8 := by ring
      _ ≤ (6 * 3 * (361 * 1089 * 49 ^ 2) ^ 2) * y ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = (3 * (361 * 1089 * 49 ^ 2) ^ 2 * y) * (6 * y ^ 7) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem nuclear_1B_poly_bounds {k j A₁ c : ℤ}
    (hk : 3 ≤ k) (hj : 3 ≤ j) (hA1 : 1 ≤ A₁) (hc : 1 ≤ c) :
    let b₁ : ℤ := 2 * k + 1
    let c₁ : ℤ := (k + 1) ^ 2
    let alpha : ℤ := c ^ 4 * j ^ 2
    let beta : ℤ := -j * (A₁ ^ 2 + A₁ * c ^ 2 + 2 * A₁ * c + 2 * c ^ 4 + c ^ 3 - c ^ 2)
    let gamma : ℤ := A₁ ^ 2 + A₁ * c ^ 2 + 2 * A₁ * c + A₁ + c ^ 4 + c ^ 3 + c + 1
    let U : ℤ := alpha * b₁ - beta
    let v : ℤ := gamma - alpha * c₁
    let res : ℤ := c₁ * U ^ 2 + b₁ * U * v + v ^ 2
    0 < res ∧ res ≤ 10 * (c ^ 2 * j * k) ^ 4 + 41 * (A₁ ^ 2 * j * k) ^ 2 := by
  intro b₁ c₁ alpha beta gamma U v res
  have h4res : 4 * res = (2 * v + b₁ * U) ^ 2 + (4 * k + 3) * U ^ 2 := by
    dsimp only [res, b₁, c₁]; ring
  set X : ℤ := c ^ 2 * j * k
  set Y : ℤ := A₁ ^ 2 * j * k
  have hc2 : c ≤ c ^ 2 := by nlinarith only [hc]
  have hc3 : c ^ 2 ≤ c ^ 3 := by nlinarith only [hc, hc2]
  have hc4 : c ^ 3 ≤ c ^ 4 := by nlinarith only [hc, hc3]
  have hA1_c : 2 * A₁ * c ^ 2 ≤ A₁ ^ 2 + c ^ 4 := by nlinarith only [sq_nonneg (A₁ - c ^ 2)]
  have hA1_c1 : A₁ * c ≤ A₁ * c ^ 2 := by nlinarith only [hA1, hc2]
  have hneg_beta_pos : 0 < -beta := by
    have h1 : 0 < A₁ ^ 2 + A₁ * c ^ 2 + 2 * A₁ * c + 2 * c ^ 4 + c ^ 3 - c ^ 2 := by
      have : 0 < A₁ * c ^ 2 := by positivity
      have : 0 < A₁ * c := by positivity
      nlinarith only [hA1, hc, hc2, hc3, hc4, ‹0 < A₁ * c ^ 2›, ‹0 < A₁ * c›]
    have hj_pos : 0 < j := by omega
    have := mul_pos hj_pos h1
    dsimp only [beta]; linarith only [this]
  have hneg_beta_le : 2 * (-beta) ≤ 5 * j * A₁ ^ 2 + 9 * j * c ^ 4 := by
    have h1 : 2 * (A₁ ^ 2 + A₁ * c ^ 2 + 2 * A₁ * c + 2 * c ^ 4 + c ^ 3 - c ^ 2) ≤
        5 * A₁ ^ 2 + 9 * c ^ 4 := by linarith only [hA1_c, hA1_c1, hc2, hc3, hc4, sq_nonneg c]
    have h2 := mul_le_mul_of_nonneg_left h1 (by omega : (0 : ℤ) ≤ j)
    dsimp only [beta]; linarith only [h2]
  have hgamma_pos : 0 < gamma := by dsimp only [gamma]; positivity
  have hgamma_le : 2 * gamma ≤ 7 * A₁ ^ 2 + 11 * c ^ 4 := by
    have hA1_le : A₁ ≤ A₁ ^ 2 := by nlinarith only [hA1]
    dsimp only [gamma]; linarith only [hA1_le, hA1_c, hA1_c1, hc, hc2, hc3, hc4]
  have hU_pos : 0 < U := by
    have h1 : 0 < alpha * b₁ := by dsimp only [alpha, b₁]; positivity
    dsimp only [U]; linarith only [h1, hneg_beta_pos]
  have hres_pos : 0 < res := by
    have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
    have h4k3 : 0 < 4 * k + 3 := by omega
    nlinarith only [h4res, sq_nonneg (2 * v + b₁ * U), mul_pos h4k3 hU2]
  have hX2 : X ^ 2 = c ^ 4 * j ^ 2 * k ^ 2 := by dsimp only [X]; ring
  have hY1 : Y = A₁ ^ 2 * j * k := rfl
  have hjk9 : 9 ≤ j * k := by nlinarith only [hj, hk]
  have hjk81 : 81 ≤ j ^ 2 * k ^ 2 := by nlinarith only [hjk9]
  have hc4_nn : 0 ≤ c ^ 4 := by positivity
  have hA1_2_nn : 0 ≤ A₁ ^ 2 := sq_nonneg A₁
  have hjc4_nn : 0 ≤ j * c ^ 4 := by positivity
  have hk2 : 3 * (2 * k + 1) ≤ 7 * k := by omega
  have hU_le : 6 * k * U ≤ 17 * X ^ 2 + 15 * Y := by
    have h1 : 6 * U = 6 * (c ^ 4 * j ^ 2) * (2 * k + 1) + 3 * (2 * (-beta)) := by
      dsimp only [U, alpha, b₁]; ring
    have ha : 6 * (c ^ 4 * j ^ 2) * (2 * k + 1) ≤ 14 * (c ^ 4 * j ^ 2) * k := by
      have : 0 ≤ c ^ 4 * j ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hk2 this
      linarith only [this]
    have h3 : 27 * (j * c ^ 4) ≤ 3 * (j * k) * (j * c ^ 4) := by
      have := mul_le_mul_of_nonneg_right hjk9 hjc4_nn; linarith only [this]
    have h4 : 6 * U ≤ 17 * (c ^ 4 * j ^ 2 * k) + 15 * (j * A₁ ^ 2) := by
      linarith only [h1, ha, hneg_beta_le, h3]
    have h5 := mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ k)
    rw [hX2, hY1]; linarith only [h5]
  set W : ℤ := 2 * v + b₁ * U
  have hW_eq : W = 2 * gamma + alpha * (2 * k ^ 2 - 1) + (2 * k + 1) * (-beta) := by
    dsimp only [W, v, U, b₁, c₁]; ring
  have hW_pos : 0 < W := by
    have ha : 0 < alpha * (2 * k ^ 2 - 1) := by
      have : 0 < 2 * k ^ 2 - 1 := by nlinarith only [hk]
      have : 0 < alpha := by dsimp only [alpha]; positivity
      exact mul_pos ‹0 < alpha› ‹0 < 2 * k ^ 2 - 1›
    have hb : 0 < (2 * k + 1) * (-beta) := mul_pos (by omega) hneg_beta_pos
    rw [hW_eq]; linarith only [hgamma_pos, ha, hb]
  have hW_le : 81 * W ≤ 268 * X ^ 2 + 536 * Y := by
    have h1 : 81 * (2 * gamma) ≤ 11 * X ^ 2 + 63 * Y := by
      have ha : 81 * (7 * A₁ ^ 2) ≤ 63 * Y := by
        rw [hY1]; have := mul_le_mul_of_nonneg_right hjk9 hA1_2_nn; linarith only [this]
      have hb : 81 * (11 * c ^ 4) ≤ 11 * X ^ 2 := by
        rw [hX2]; have := mul_le_mul_of_nonneg_right hjk81 hc4_nn; linarith only [this]
      linarith only [hgamma_le, ha, hb]
    have h2 : 81 * (alpha * (2 * k ^ 2 - 1)) ≤ 162 * X ^ 2 := by
      have : 0 ≤ c ^ 4 * j ^ 2 := by positivity
      rw [hX2]; dsimp only [alpha]; linarith only [this]
    have h3 : 81 * ((2 * k + 1) * (-beta)) ≤ 95 * X ^ 2 + 473 * Y := by
      have hprod : (3 * (2 * k + 1)) * (2 * (-beta)) ≤
          (7 * k) * (5 * j * A₁ ^ 2 + 9 * j * c ^ 4) :=
        mul_le_mul hk2 hneg_beta_le (by linarith only [hneg_beta_pos]) (by omega)
      have hcx : 9 * (j * c ^ 4 * k) ≤ X ^ 2 := by
        rw [hX2]
        have : 0 ≤ j * c ^ 4 * k := by positivity
        have := mul_le_mul_of_nonneg_right hjk9 (by positivity : 0 ≤ c ^ 4)
        have hjk_pos : 0 ≤ j * k := by positivity
        have h1' : 9 * (j * k) ≤ (j * k) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hjk9 hjk_pos; linarith only [this]
        have := mul_le_mul_of_nonneg_right h1' hc4_nn
        linarith only [this]
      have h6 : 6 * ((2 * k + 1) * (-beta)) ≤ 35 * Y + 7 * X ^ 2 := by
        rw [hY1]; linarith only [hprod, hcx]
      have hX2_nn : 0 ≤ X ^ 2 := sq_nonneg X
      have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
      linarith only [h6, hX2_nn, hY_nn]
    rw [hW_eq]; linarith only [h1, h2, h3]
  have hW2 : 6561 * W ^ 2 ≤ 107736 * X ^ 4 + 861888 * Y ^ 2 := by
    have hsq : (81 * W) ^ 2 ≤ (268 * X ^ 2 + 536 * Y) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hW_pos]) hW_le 2
    have hcs : (268 * X ^ 2 + 536 * Y) ^ 2 ≤ 107736 * X ^ 4 + 861888 * Y ^ 2 := by
      nlinarith only [sq_nonneg (268 * X ^ 2 - 2 * 536 * Y)]
    linarith only [hsq, hcs]
  have hU2 : 36 * k ^ 2 * U ^ 2 ≤ 434 * X ^ 4 + 675 * Y ^ 2 := by
    have hsq : (6 * k * U) ^ 2 ≤ (17 * X ^ 2 + 15 * Y) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hk, hU_pos]) hU_le 2
    have hcs : 2 * (17 * X ^ 2 + 15 * Y) ^ 2 ≤ 3 * (17 * X ^ 2) ^ 2 + 6 * (15 * Y) ^ 2 := by
      nlinarith only [sq_nonneg (17 * X ^ 2 - 2 * 15 * Y)]
    have hX4_nn : 0 ≤ X ^ 4 := by positivity
    linarith only [hsq, hcs, hX4_nn]
  have h4k3 : 3 * (4 * k + 3) ≤ 5 * k ^ 2 := by nlinarith only [hk]
  have htermU : 108 * ((4 * k + 3) * U ^ 2) ≤ 5 * (434 * X ^ 4 + 675 * Y ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right h4k3 (by positivity : 0 ≤ 36 * U ^ 2)
    linarith only [h1, hU2]
  have hX4_nn : 0 ≤ X ^ 4 := by positivity
  have hY2_nn : 0 ≤ Y ^ 2 := sq_nonneg Y
  refine ⟨hres_pos, ?_⟩
  linarith only [h4res, hW2, htermU, hX4_nn, hY2_nn]

/-- **[Nuclear Resultant `1B` (Sign-Invariant for `C1.4b`)]**:
Given prime `r ≥ 33`, `19 ≤ q`, `y₁ < y₂`, `3 ≤ k`, `3 ≤ j`, `q^2 + q + 1 = k * p`,
`r^2 + r + 1 = j * q^2`, `y₁^2 + y₁ + 1 = A₁ * r`, `r ∣ y₂^2 + y₂ + 1`, and `y₂ ∣ p + 1`,
both twin signs yield the identical positive-definite resultant `res > 0` divisible by `y₂`,
giving `p ^ 4 ≤ 5388 * y₂ ^ 7 ∨ p ^ 2 * y₂ ≤ 297 * y₁ ^ 8`. -/
theorem nuclear_resultant_1B
    {p q r y₁ y₂ k j A₁ : ℕ} (hr : r.Prime) (hq19 : 19 ≤ q) (hr33 : 33 ≤ r)
    (hy12 : y₁ < y₂) (hk3 : 3 ≤ k) (hj3 : 3 ≤ j)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r ^ 2 + r + 1 = j * q ^ 2)
    (hA1 : y₁ ^ 2 + y₁ + 1 = A₁ * r) (hr_y2 : r ∣ y₂ ^ 2 + y₂ + 1) (hy2_p1 : y₂ ∣ p + 1) :
    p ^ 4 ≤ 5388 * y₂ ^ 7 ∨ p ^ 2 * y₂ ≤ 297 * y₁ ^ 8 := by
  have hA1_pos : 1 ≤ A₁ := by
    by_contra h0; have : A₁ = 0 := by omega
    rw [this, zero_mul] at hA1; nlinarith only [hA1]
  have hy1_6 : 6 ≤ y₁ := by
    have : 33 ≤ y₁ ^ 2 + y₁ + 1 := by rw [hA1]; nlinarith only [hA1_pos, hr33]
    nlinarith only [this]
  have hy2_pos : 0 < y₂ := by omega
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split hr hy12 ⟨A₁, by rw [mul_comm]; exact hA1⟩ hr_y2
  set Q : ℤ := (q : ℤ) ^ 2
  set b₁ : ℤ := 2 * (k : ℤ) + 1
  set c₁ : ℤ := ((k : ℤ) + 1) ^ 2
  set D : ℤ := (c : ℤ) ^ 2 + (c : ℤ) + (A₁ : ℤ)
  set alpha : ℤ := (c : ℤ) ^ 4 * (j : ℤ) ^ 2
  set beta : ℤ := -(j : ℤ) * ((A₁ : ℤ) ^ 2 + (A₁ : ℤ) * (c : ℤ) ^ 2 + 2 * (A₁ : ℤ) * (c : ℤ) +
      2 * (c : ℤ) ^ 4 + (c : ℤ) ^ 3 - (c : ℤ) ^ 2)
  set gamma : ℤ := (A₁ : ℤ) ^ 2 + (A₁ : ℤ) * (c : ℤ) ^ 2 + 2 * (A₁ : ℤ) * (c : ℤ) + (A₁ : ℤ) +
      (c : ℤ) ^ 4 + (c : ℤ) ^ 3 + (c : ℤ) + 1
  set U : ℤ := alpha * b₁ - beta
  set v : ℤ := gamma - alpha * c₁
  set res : ℤ := c₁ * U ^ 2 + b₁ * U * v + v ^ 2
  have hQpoly : (y₂ : ℤ) ∣ Q ^ 2 + b₁ * Q + c₁ := by
    have hp1z : (y₂ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hy2_p1
    have hP1 : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by
      have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
      linarith
    have hid : Q ^ 2 + b₁ * Q + c₁ =
        ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) * ((q : ℤ) ^ 2 - (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [Q, b₁, c₁]; ring
    rw [hid, hP1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1z _) _
  have hEr : (y₂ : ℤ) ∣ (c : ℤ) ^ 2 * (r : ℤ) ^ 2 - ((c : ℤ) + (A₁ : ℤ)) * (r : ℤ) + 1 := by
    have hA1z : (y₁ : ℤ) ^ 2 + (y₁ : ℤ) + 1 = (A₁ : ℤ) * (r : ℤ) := by exact_mod_cast hA1
    refine ⟨-(y₂ : ℤ) - 1 + 2 * (c : ℤ) * (r : ℤ), ?_⟩
    rcases hsign with hp_s | hm_s
    · have hy1z : (y₁ : ℤ) = (c : ℤ) * (r : ℤ) - 1 - (y₂ : ℤ) := by
        have : (y₁ : ℤ) + (y₂ : ℤ) + 1 = (c : ℤ) * (r : ℤ) := by exact_mod_cast hp_s
        linarith
      rw [hy1z] at hA1z; linarith
    · have hy1z : (y₁ : ℤ) = (y₂ : ℤ) - (c : ℤ) * (r : ℤ) := by
        have : (y₂ : ℤ) = (c : ℤ) * (r : ℤ) + (y₁ : ℤ) := by exact_mod_cast hm_s
        linarith
      rw [hy1z] at hA1z; linarith
  have hLr : (y₂ : ℤ) ∣ D * (r : ℤ) - ((c : ℤ) ^ 2 * (j : ℤ) * Q - ((c : ℤ) ^ 2 - 1)) := by
    have hrz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (j : ℤ) * Q := by dsimp only [Q]; exact_mod_cast hr_eq
    have hid : D * (r : ℤ) - ((c : ℤ) ^ 2 * (j : ℤ) * Q - ((c : ℤ) ^ 2 - 1)) =
        -((c : ℤ) ^ 2 * (r : ℤ) ^ 2 - ((c : ℤ) + (A₁ : ℤ)) * (r : ℤ) + 1) := by
      dsimp only [D]
      have : (c : ℤ) ^ 2 * ((r : ℤ) ^ 2 + (r : ℤ) + 1) = (c : ℤ) ^ 2 * ((j : ℤ) * Q) :=
        congrArg ((c : ℤ) ^ 2 * ·) hrz
      linarith
    rw [hid]; exact dvd_neg.mpr hEr
  have hpolyQ : (y₂ : ℤ) ∣ alpha * Q ^ 2 + beta * Q + gamma := by
    have hrz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (j : ℤ) * Q := by dsimp only [Q]; exact_mod_cast hr_eq
    set Dr_sub : ℤ := (c : ℤ) ^ 2 * (j : ℤ) * Q - ((c : ℤ) ^ 2 - 1)
    have h1 : alpha * Q ^ 2 + beta * Q + gamma =
        Dr_sub ^ 2 + D * Dr_sub + D ^ 2 - D ^ 2 * (j : ℤ) * Q := by
      dsimp only [alpha, beta, gamma, D, Dr_sub]; ring
    have h2 : alpha * Q ^ 2 + beta * Q + gamma =
        -(D * (r : ℤ) - Dr_sub) * (D * (r : ℤ) + Dr_sub + D) := by
      rw [h1]
      have : D ^ 2 * ((r : ℤ) ^ 2 + (r : ℤ) + 1) = D ^ 2 * ((j : ℤ) * Q) :=
        congrArg (D ^ 2 * ·) hrz
      linarith
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hLr) _
  have hLQ : (y₂ : ℤ) ∣ v - U * Q := by
    have hid : v - U * Q = (alpha * Q ^ 2 + beta * Q + gamma) - alpha * (Q ^ 2 + b₁ * Q + c₁) := by
      dsimp only [U, v]; ring
    rw [hid]
    exact dvd_sub hpolyQ (dvd_mul_of_dvd_right hQpoly _)
  have hres_dvd : (y₂ : ℤ) ∣ res := by
    have hid : res = U ^ 2 * (Q ^ 2 + b₁ * Q + c₁) + (v - U * Q) * (v + U * Q + b₁ * U) := by
      dsimp only [res]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hQpoly _) (dvd_mul_of_dvd_left hLQ _)
  obtain ⟨hres_pos, hres_bound⟩ :=
    nuclear_1B_poly_bounds (k := (k : ℤ)) (j := (j : ℤ)) (A₁ := (A₁ : ℤ)) (c := (c : ℤ))
      (by exact_mod_cast hk3) (by exact_mod_cast hj3) (by exact_mod_cast hA1_pos)
      (by exact_mod_cast hc1)
  have hy2_le_res : (y₂ : ℤ) ≤ res := Int.le_of_dvd hres_pos hres_dvd
  have hy2_nat : y₂ ≤ 10 * (c ^ 2 * j * k) ^ 4 + 41 * (A₁ ^ 2 * j * k) ^ 2 := by
    have hZ : (y₂ : ℤ) ≤ 10 * ((c : ℤ) ^ 2 * (j : ℤ) * (k : ℤ)) ^ 4 +
        41 * ((A₁ : ℤ) ^ 2 * (j : ℤ) * (k : ℤ)) ^ 2 := le_trans hy2_le_res hres_bound
    exact_mod_cast hZ
  have hcr_le : c * r ≤ 2 * y₂ := by
    rcases hsign with hp_s | hm_s <;> omega
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hr1089 : 1089 * (j * q ^ 2) ≤ 1123 * r ^ 2 := by rw [← hr_eq]; nlinarith only [hr33]
  by_cases hsplit : 41 * (A₁ ^ 2 * j * k) ^ 2 ≤ 5 * (c ^ 2 * j * k) ^ 4
  · left
    have hy2_X : y₂ ≤ 15 * (c ^ 2 * j * k) ^ 4 := by omega
    have hchain : (361 * 1089) * (c ^ 2 * j * k * p) ≤ (381 * 1123 * 4) * y₂ ^ 2 := by
      calc (361 * 1089) * (c ^ 2 * j * k * p)
          = 1089 * c ^ 2 * j * (361 * (k * p)) := by ring
        _ ≤ 1089 * c ^ 2 * j * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
        _ = 381 * c ^ 2 * (1089 * (j * q ^ 2)) := by ring
        _ ≤ 381 * c ^ 2 * (1123 * r ^ 2) := Nat.mul_le_mul_left _ hr1089
        _ = 381 * 1123 * (c * r) ^ 2 := by ring
        _ ≤ 381 * 1123 * (2 * y₂) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcr_le 2)
        _ = (381 * 1123 * 4) * y₂ ^ 2 := by ring
    have hpow4 := Nat.pow_le_pow_left hchain 4
    have hcoef : 15 * (381 * 1123 * 4) ^ 4 ≤ 5388 * (361 * 1089) ^ 4 := by norm_num
    have hmul : ((361 * 1089) ^ 4 * y₂) * p ^ 4 ≤ ((361 * 1089) ^ 4 * y₂) * (5388 * y₂ ^ 7) := by
      calc ((361 * 1089) ^ 4 * y₂) * p ^ 4
          = (361 * 1089) ^ 4 * p ^ 4 * y₂ := by ring
        _ ≤ (361 * 1089) ^ 4 * p ^ 4 * (15 * (c ^ 2 * j * k) ^ 4) := Nat.mul_le_mul_left _ hy2_X
        _ = 15 * ((361 * 1089) * (c ^ 2 * j * k * p)) ^ 4 := by ring
        _ ≤ 15 * ((381 * 1123 * 4) * y₂ ^ 2) ^ 4 := Nat.mul_le_mul_left _ hpow4
        _ = (15 * (381 * 1123 * 4) ^ 4) * y₂ ^ 8 := by ring
        _ ≤ (5388 * (361 * 1089) ^ 4) * y₂ ^ 8 := Nat.mul_le_mul_right _ hcoef
        _ = ((361 * 1089) ^ 4 * y₂) * (5388 * y₂ ^ 7) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · right
    have hy2_Y : y₂ ≤ 123 * (A₁ ^ 2 * j * k) ^ 2 := by omega
    have hy1_36 : 36 * (A₁ * r) ≤ 43 * y₁ ^ 2 := by rw [← hA1]; nlinarith only [hy1_6]
    have hchain : (361 * 1089 * 36 ^ 2) * (A₁ ^ 2 * j * k * p) ≤ (381 * 1123 * 43 ^ 2) * y₁ ^ 4 := by
      calc (361 * 1089 * 36 ^ 2) * (A₁ ^ 2 * j * k * p)
          = 1089 * 36 ^ 2 * A₁ ^ 2 * j * (361 * (k * p)) := by ring
        _ ≤ 1089 * 36 ^ 2 * A₁ ^ 2 * j * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
        _ = 381 * 36 ^ 2 * A₁ ^ 2 * (1089 * (j * q ^ 2)) := by ring
        _ ≤ 381 * 36 ^ 2 * A₁ ^ 2 * (1123 * r ^ 2) := Nat.mul_le_mul_left _ hr1089
        _ = 381 * 1123 * (36 * (A₁ * r)) ^ 2 := by ring
        _ ≤ 381 * 1123 * (43 * y₁ ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy1_36 2)
        _ = (381 * 1123 * 43 ^ 2) * y₁ ^ 4 := by ring
    have hpow2 := Nat.pow_le_pow_left hchain 2
    have hcoef : 123 * (381 * 1123 * 43 ^ 2) ^ 2 ≤ 297 * (361 * 1089 * 36 ^ 2) ^ 2 := by norm_num
    have hmul : (361 * 1089 * 36 ^ 2) ^ 2 * (p ^ 2 * y₂) ≤
        (361 * 1089 * 36 ^ 2) ^ 2 * (297 * y₁ ^ 8) := by
      calc (361 * 1089 * 36 ^ 2) ^ 2 * (p ^ 2 * y₂)
          = (361 * 1089 * 36 ^ 2) ^ 2 * p ^ 2 * y₂ := by ring
        _ ≤ (361 * 1089 * 36 ^ 2) ^ 2 * p ^ 2 * (123 * (A₁ ^ 2 * j * k) ^ 2) :=
            Nat.mul_le_mul_left _ hy2_Y
        _ = 123 * ((361 * 1089 * 36 ^ 2) * (A₁ ^ 2 * j * k * p)) ^ 2 := by ring
        _ ≤ 123 * ((381 * 1123 * 43 ^ 2) * y₁ ^ 4) ^ 2 := Nat.mul_le_mul_left _ hpow2
        _ = (123 * (381 * 1123 * 43 ^ 2) ^ 2) * y₁ ^ 8 := by ring
        _ ≤ (297 * (361 * 1089 * 36 ^ 2) ^ 2) * y₁ ^ 8 := Nat.mul_le_mul_right _ hcoef
        _ = (361 * 1089 * 36 ^ 2) ^ 2 * (297 * y₁ ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Algebraic core of `depth2_resultant_R3a`: all-positive `ℕ` divisibility
`y₀ ∣ B₀ ^ 2 + A₀ * B₀ + (k + 1) * A₀ ^ 2`. -/
theorem depth2_resultant_R3a_dvd
    {p q r₁ y₀ k j c₀ : ℕ}
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁) (hy_p1 : y₀ ∣ p + 1) :
    let A₀ : ℕ := c₀ ^ 2 * j
    let B₀ : ℕ := c₀ ^ 2 + c₀ + 1
    y₀ ∣ B₀ ^ 2 + A₀ * B₀ + (k + 1) * A₀ ^ 2 := by
  intro A₀ B₀
  suffices hZ : (y₀ : ℤ) ∣
      ((B₀ : ℤ) ^ 2 + (A₀ : ℤ) * (B₀ : ℤ) + ((k : ℤ) + 1) * (A₀ : ℤ) ^ 2) by
    exact_mod_cast hZ
  have hQ1 : (y₀ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (y₀ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hy_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hcr : (y₀ : ℤ) ∣ (c₀ : ℤ) * (r₁ : ℤ) - 1 := by
    have hyz : (y₀ : ℤ) ^ 2 + (y₀ : ℤ) + 1 = (c₀ : ℤ) * (r₁ : ℤ) := by exact_mod_cast hy_eq
    refine ⟨(y₀ : ℤ) + 1, ?_⟩; linarith
  have hAq : (y₀ : ℤ) ∣ (A₀ : ℤ) * (q : ℤ) - (B₀ : ℤ) := by
    have hrz : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (j : ℤ) * (q : ℤ) := by exact_mod_cast hr_eq
    have hid : (A₀ : ℤ) * (q : ℤ) - (B₀ : ℤ) =
        ((c₀ : ℤ) * (r₁ : ℤ) - 1) * ((c₀ : ℤ) * (r₁ : ℤ) + 1 + (c₀ : ℤ)) := by
      have hA0 : (A₀ : ℤ) = (c₀ : ℤ) ^ 2 * (j : ℤ) := by dsimp only [A₀]; push_cast; ring
      have hB0 : (B₀ : ℤ) = (c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1 := by dsimp only [B₀]; push_cast; ring
      rw [hA0, hB0]
      have : (c₀ : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) = (c₀ : ℤ) ^ 2 * ((j : ℤ) * (q : ℤ)) :=
        congrArg ((c₀ : ℤ) ^ 2 * ·) hrz
      linarith
    rw [hid]; exact dvd_mul_of_dvd_left hcr _
  have hid : (B₀ : ℤ) ^ 2 + (A₀ : ℤ) * (B₀ : ℤ) + ((k : ℤ) + 1) * (A₀ : ℤ) ^ 2 =
      (A₀ : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
      ((A₀ : ℤ) * (q : ℤ) - (B₀ : ℤ)) * ((A₀ : ℤ) * (q : ℤ) + (B₀ : ℤ) + (A₀ : ℤ)) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hAq _)

private theorem depth2_resultant_R3a_core
    {p q r₁ y₀ k j c₀ aR bR aY bY C : ℕ}
    (hq19 : 19 ≤ q) (hy_pos : 0 < y₀) (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (haR_pos : 0 < aR) (haY_pos : 0 < aY)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁) (hy_p1 : y₀ ∣ p + 1)
    (hr_rat : aR * (r₁ ^ 2 + r₁ + 1) ≤ bR * r₁ ^ 2)
    (hy_rat : aY * (y₀ ^ 2 + y₀ + 1) ≤ bY * y₀ ^ 2)
    (hcoef : 16 * 381 * bR ^ 2 * bY ^ 4 ≤ 3 * C * 361 * aR ^ 2 * aY ^ 4) :
    p ≤ C * y₀ ^ 7 := by
  have hdvd := depth2_resultant_R3a_dvd hk hr_eq hy_eq hy_p1
  set A₀ : ℕ := c₀ ^ 2 * j
  set B₀ : ℕ := c₀ ^ 2 + c₀ + 1
  have hB₀_le : B₀ ≤ 3 * A₀ := by
    dsimp only [A₀, B₀]
    have h1 : c₀ ^ 2 + c₀ + 1 ≤ 3 * c₀ ^ 2 := by nlinarith
    have h2 : 3 * c₀ ^ 2 ≤ 3 * (c₀ ^ 2 * j) := by nlinarith
    omega
  have hy_le : y₀ ≤ B₀ ^ 2 + A₀ * B₀ + (k + 1) * A₀ ^ 2 :=
    Nat.le_of_dvd (by dsimp only [B₀]; positivity) hdvd
  have h3y_le : 3 * y₀ ≤ 16 * k * A₀ ^ 2 := by
    have hB2 : B₀ ^ 2 ≤ 9 * A₀ ^ 2 := by nlinarith
    have hAB : A₀ * B₀ ≤ 3 * A₀ ^ 2 := by nlinarith
    have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
    have h1 : 3 * (B₀ ^ 2 + A₀ * B₀) ≤ 36 * A₀ ^ 2 := by omega
    have h2 : 36 * A₀ ^ 2 ≤ 12 * k * A₀ ^ 2 := by nlinarith
    have h3 : 3 * ((k + 1) * A₀ ^ 2) ≤ 4 * k * A₀ ^ 2 := by nlinarith only [hk1]
    linarith only [hy_le, h1, h2, h3]
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith
  have hchain : (361 * aR ^ 2 * aY ^ 4) * (k * A₀ ^ 2 * p) ≤ (381 * bR ^ 2 * bY ^ 4) * y₀ ^ 8 := by
    calc (361 * aR ^ 2 * aY ^ 4) * (k * A₀ ^ 2 * p)
        = aR ^ 2 * aY ^ 4 * c₀ ^ 4 * j ^ 2 * (361 * (k * p)) := by dsimp only [A₀]; ring
      _ ≤ aR ^ 2 * aY ^ 4 * c₀ ^ 4 * j ^ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
      _ = 381 * aY ^ 4 * c₀ ^ 4 * (aR * (j * q)) ^ 2 := by ring
      _ = 381 * aY ^ 4 * c₀ ^ 4 * (aR * (r₁ ^ 2 + r₁ + 1)) ^ 2 := by rw [← hr_eq]
      _ ≤ 381 * aY ^ 4 * c₀ ^ 4 * (bR * r₁ ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_rat 2)
      _ = 381 * bR ^ 2 * (aY * (c₀ * r₁)) ^ 4 := by ring
      _ = 381 * bR ^ 2 * (aY * (y₀ ^ 2 + y₀ + 1)) ^ 4 := by rw [← hy_eq]
      _ ≤ 381 * bR ^ 2 * (bY * y₀ ^ 2) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy_rat 4)
      _ = (381 * bR ^ 2 * bY ^ 4) * y₀ ^ 8 := by ring
  have hmul : (3 * 361 * aR ^ 2 * aY ^ 4 * y₀) * p ≤
      (3 * 361 * aR ^ 2 * aY ^ 4 * y₀) * (C * y₀ ^ 7) := by
    calc (3 * 361 * aR ^ 2 * aY ^ 4 * y₀) * p
        = (361 * aR ^ 2 * aY ^ 4) * p * (3 * y₀) := by ring
      _ ≤ (361 * aR ^ 2 * aY ^ 4) * p * (16 * k * A₀ ^ 2) := Nat.mul_le_mul_left _ h3y_le
      _ = 16 * ((361 * aR ^ 2 * aY ^ 4) * (k * A₀ ^ 2 * p)) := by ring
      _ ≤ 16 * ((381 * bR ^ 2 * bY ^ 4) * y₀ ^ 8) := Nat.mul_le_mul_left _ hchain
      _ = (16 * 381 * bR ^ 2 * bY ^ 4) * y₀ ^ 8 := by ring
      _ ≤ (3 * C * 361 * aR ^ 2 * aY ^ 4) * y₀ ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = (3 * 361 * aR ^ 2 * aY ^ 4 * y₀) * (C * y₀ ^ 7) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **[Depth-2 Resultant `R3a` (`r₁ ≥ 5, y₀ ≥ 3`)]**: `p ≤ 38 * y₀ ^ 7`. -/
theorem depth2_resultant_R3a
    {p q r₁ y₀ k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr5 : 5 ≤ r₁) (hy3 : 3 ≤ y₀)
    (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁) (hy_p1 : y₀ ∣ p + 1) :
    p ≤ 38 * y₀ ^ 7 :=
  depth2_resultant_R3a_core hq19 (by omega) hk3 hj1 hc₀1 (aR := 25) (bR := 31)
    (aY := 9) (bY := 13) (C := 38) (by decide) (by decide) hk hr_eq hy_eq hy_p1
    (by nlinarith) (by nlinarith) (by norm_num)

/-- **[Depth-2 Resultant `R3a` (`r₁ ≥ 11, y₀ ≥ 5`)]**: `p ≤ 17 * y₀ ^ 7`. -/
theorem depth2_resultant_R3a_r11
    {p q r₁ y₀ k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr11 : 11 ≤ r₁) (hy5 : 5 ≤ y₀)
    (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁) (hy_p1 : y₀ ∣ p + 1) :
    p ≤ 17 * y₀ ^ 7 :=
  depth2_resultant_R3a_core hq19 (by omega) hk3 hj1 hc₀1 (aR := 121) (bR := 133)
    (aY := 25) (bY := 31) (C := 17) (by decide) (by decide) hk hr_eq hy_eq hy_p1
    (by nlinarith) (by nlinarith) (by norm_num)

/-- Algebraic core of `depth2_resultant_R3b`: `(y₀ : ℤ) ∣ R₃b` and `0 < R₃b`. -/
theorem depth2_resultant_R3b_dvd
    {p q r₁ y₀ k j c₀ : ℕ} (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁ ^ 2) (hy_p1 : y₀ ∣ p + 1) :
    let A : ℤ := (c₀ : ℤ) * (j : ℤ)
    let B : ℤ := (c₀ : ℤ) + 1
    let U₃ : ℤ := A ^ 2 + 2 * A * B
    let v₃ : ℤ := ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) - A ^ 2 * ((k : ℤ) + 1)
    let R₃b : ℤ := v₃ ^ 2 + U₃ * v₃ + ((k : ℤ) + 1) * U₃ ^ 2
    (y₀ : ℤ) ∣ R₃b ∧ 4 * R₃b = (2 * v₃ + U₃) ^ 2 + (4 * (k : ℤ) + 3) * U₃ ^ 2 ∧ 0 < R₃b := by
  intro A B U₃ v₃ R₃b
  have hQ1 : (y₀ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (y₀ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hy_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hP2 : (y₀ : ℤ) ∣ (c₀ : ℤ) * (r₁ : ℤ) ^ 2 - 1 := by
    have hyz : (y₀ : ℤ) ^ 2 + (y₀ : ℤ) + 1 = (c₀ : ℤ) * (r₁ : ℤ) ^ 2 := by exact_mod_cast hy_eq
    refine ⟨(y₀ : ℤ) + 1, ?_⟩; linarith
  have hP3 : (y₀ : ℤ) ∣ (c₀ : ℤ) * (r₁ : ℤ) - (A * (q : ℤ) - B) := by
    have hrz : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (j : ℤ) * (q : ℤ) := by exact_mod_cast hr_eq
    have hid : (c₀ : ℤ) * (r₁ : ℤ) - (A * (q : ℤ) - B) = -((c₀ : ℤ) * (r₁ : ℤ) ^ 2 - 1) := by
      dsimp only [A, B]
      have : (c₀ : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) = (c₀ : ℤ) * ((j : ℤ) * (q : ℤ)) :=
        congrArg ((c₀ : ℤ) * ·) hrz
      linarith
    rw [hid]; exact dvd_neg.mpr hP2
  have hQuad2 : (y₀ : ℤ) ∣ A ^ 2 * (q : ℤ) ^ 2 - 2 * A * B * (q : ℤ) +
      ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) := by
    have hid : A ^ 2 * (q : ℤ) ^ 2 - 2 * A * B * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) =
        (c₀ : ℤ) * ((c₀ : ℤ) * (r₁ : ℤ) ^ 2 - 1) +
        ((c₀ : ℤ) * (r₁ : ℤ) - (A * (q : ℤ) - B)) *
          (((c₀ : ℤ) * (r₁ : ℤ) - (A * (q : ℤ) - B)) - 2 * (c₀ : ℤ) * (r₁ : ℤ)) := by
      dsimp only [A, B]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hP2 _) (dvd_mul_of_dvd_left hP3 _)
  have hL : (y₀ : ℤ) ∣ v₃ - U₃ * (q : ℤ) := by
    have hid : v₃ - U₃ * (q : ℤ) =
        (A ^ 2 * (q : ℤ) ^ 2 - 2 * A * B * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1)) -
        A ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [U₃, v₃]; ring
    rw [hid]
    exact dvd_sub hQuad2 (dvd_mul_of_dvd_right hQ1 _)
  have hR_dvd : (y₀ : ℤ) ∣ R₃b := by
    have hid : R₃b = U₃ ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
        (v₃ - U₃ * (q : ℤ)) * (v₃ + U₃ * (q : ℤ) + U₃) := by
      dsimp only [R₃b]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
  have h4R : 4 * R₃b = (2 * v₃ + U₃) ^ 2 + (4 * (k : ℤ) + 3) * U₃ ^ 2 := by
    dsimp only [R₃b]; ring
  have hU_pos : 0 < U₃ := by
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    dsimp only [U₃]; positivity
  have hR_pos : 0 < R₃b := by nlinarith [sq_nonneg (2 * v₃ + U₃)]
  exact ⟨hR_dvd, h4R, hR_pos⟩

private theorem r3b_poly_upper {k j c₀ : ℤ} (hk : 3 ≤ k) (hj : 1 ≤ j) (hc : 3 ≤ c₀) :
    let A : ℤ := c₀ * j
    let B : ℤ := c₀ + 1
    let C₀ : ℤ := c₀ ^ 2 + c₀ + 1
    let U₃ : ℤ := A ^ 2 + 2 * A * B
    let v₃ : ℤ := C₀ - A ^ 2 * (k + 1)
    729 * (v₃ ^ 2 + U₃ * v₃ + (k + 1) * U₃ ^ 2) ≤ 4126 * k ^ 2 * j ^ 4 * c₀ ^ 4 := by
  intro A B C₀ U₃ v₃
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hexp : v₃ ^ 2 + U₃ * v₃ + (k + 1) * U₃ ^ 2 = c₀ ^ 4 * k ^ 2 +
        k * (6 * c₀ ^ 4 + 8 * c₀ ^ 3 + 2 * c₀ ^ 2) +
        (9 * c₀ ^ 4 + 15 * c₀ ^ 3 + 10 * c₀ ^ 2 + 4 * c₀ + 1) := by
      dsimp only [U₃, v₃, A, B, C₀]; ring
    rw [hexp]; clear U₃ v₃ A B C₀ hexp
    have hc2_nn : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
    have hc3_nn : 0 ≤ c₀ ^ 3 := by positivity
    have hc4_nn : 0 ≤ c₀ ^ 4 := by positivity
    have hc3 : 3 * c₀ ^ 3 ≤ c₀ ^ 4 := by
      have := mul_le_mul_of_nonneg_right hc hc3_nn; linarith only [this]
    have hc2 : 9 * c₀ ^ 2 ≤ c₀ ^ 4 := by
      have h1 : 9 ≤ c₀ ^ 2 := by nlinarith only [hc]
      have := mul_le_mul_of_nonneg_right h1 hc2_nn; linarith only [this]
    have hc1 : 27 * c₀ ≤ c₀ ^ 4 := by
      have h1 : 27 ≤ c₀ ^ 3 := by
        have : 9 ≤ c₀ ^ 2 := by nlinarith only [hc]
        nlinarith only [hc, this]
      have := mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ c₀); linarith only [this]
    have hc0' : 81 ≤ c₀ ^ 4 := by nlinarith only [hc, hc1]
    have hk2 : 3 * k ≤ k ^ 2 := by nlinarith only [hk]
    have hk0 : 9 ≤ k ^ 2 := by nlinarith only [hk]
    have ht1 : 9 * (6 * c₀ ^ 4 + 8 * c₀ ^ 3 + 2 * c₀ ^ 2) ≤ 80 * c₀ ^ 4 := by
      linarith only [hc3, hc2]
    have ht1k : 27 * (k * (6 * c₀ ^ 4 + 8 * c₀ ^ 3 + 2 * c₀ ^ 2)) ≤ 80 * k ^ 2 * c₀ ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left ht1 (by omega : 0 ≤ k)
      have h2 := mul_le_mul_of_nonneg_right hk2 hc4_nn
      linarith only [h1, h2]
    have ht0 : 81 * (9 * c₀ ^ 4 + 15 * c₀ ^ 3 + 10 * c₀ ^ 2 + 4 * c₀ + 1) ≤ 1237 * c₀ ^ 4 := by
      linarith only [hc3, hc2, hc1, hc0']
    have ht0k : 729 * (9 * c₀ ^ 4 + 15 * c₀ ^ 3 + 10 * c₀ ^ 2 + 4 * c₀ + 1) ≤
        1237 * k ^ 2 * c₀ ^ 4 := by
      have h2 := mul_le_mul_of_nonneg_right hk0 hc4_nn
      linarith only [ht0, h2]
    ring_nf at ht1k ht0k ⊢
    linarith only [ht1k, ht0k]
  · have hR_exp : v₃ ^ 2 + U₃ * v₃ + (k + 1) * U₃ ^ 2 =
        A ^ 2 * (k + 1) * (A ^ 2 * (k + 1) + 2 * A * B + 4 * B ^ 2) -
        C₀ * (A * (A * (2 * k + 1) - 2 * B) - C₀) := by
      dsimp only [U₃, v₃]; ring
    have hA_eq : A = c₀ * j := rfl
    have hB_eq : B = c₀ + 1 := rfl
    have hC₀_eq : C₀ = c₀ ^ 2 + c₀ + 1 := rfl
    rw [hR_exp]; clear U₃ v₃ hR_exp
    have hj2' : 2 ≤ j := by omega
    have hA_ge : 2 * c₀ ≤ A := by rw [hA_eq]; nlinarith only [hj2', hc]
    have hA_pos : 0 < A := by nlinarith only [hA_ge, hc]
    have hB_pos : 0 < B := by rw [hB_eq]; omega
    have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; nlinarith only [hc]
    have hB_le : 3 * B ≤ 2 * A := by rw [hB_eq]; linarith only [hA_ge, hc]
    have hC₀_le : 36 * C₀ ≤ 13 * A ^ 2 := by
      have h1 : 9 * C₀ ≤ 13 * c₀ ^ 2 := by rw [hC₀_eq]; nlinarith only [hc]
      have h2 : 4 * c₀ ^ 2 ≤ A ^ 2 := by nlinarith only [hA_ge, hc]
      linarith only [h1, h2]
    have hdrop : 0 ≤ C₀ * (A * (A * (2 * k + 1) - 2 * B) - C₀) := by
      have h1 : 17 * A ≤ 3 * (A * (2 * k + 1) - 2 * B) := by nlinarith only [hk, hA_pos, hB_le]
      have h2 : 17 * A ^ 2 ≤ 3 * (A * (A * (2 * k + 1) - 2 * B)) := by nlinarith only [hA_pos, h1]
      have h3 : 36 * C₀ ≤ 36 * (A * (A * (2 * k + 1) - 2 * B)) := by
        linarith only [hC₀_le, h2, sq_nonneg A]
      exact mul_nonneg (le_of_lt hC₀_pos) (by linarith only [h3])
    have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
    have hA2_nn : 0 ≤ A ^ 2 := sq_nonneg A
    have hAB : 9 * (2 * A * B) ≤ 4 * A ^ 2 * k := by
      have h1 : 3 * (2 * A * B) ≤ 4 * A ^ 2 := by nlinarith only [hA_pos, hB_le]
      have h2 : 3 * (4 * A ^ 2) ≤ 4 * A ^ 2 * k := by nlinarith only [hk, hA2_nn]
      linarith only [h1, h2]
    have hB2 : 27 * (4 * B ^ 2) ≤ 16 * A ^ 2 * k := by
      have h1 : 9 * (4 * B ^ 2) ≤ 16 * A ^ 2 := by nlinarith only [hB_pos, hB_le]
      have h2 : 3 * (16 * A ^ 2) ≤ 16 * A ^ 2 * k := by nlinarith only [hk, hA2_nn]
      linarith only [h1, h2]
    have hA2k : 3 * (A ^ 2 * (k + 1)) ≤ 4 * A ^ 2 * k := by
      have := mul_le_mul_of_nonneg_left hk1 hA2_nn; linarith only [this]
    have hinner : 27 * (A ^ 2 * (k + 1) + 2 * A * B + 4 * B ^ 2) ≤ 64 * A ^ 2 * k := by
      linarith only [hA2k, hAB, hB2]
    have hinner_nn : 0 ≤ 27 * (A ^ 2 * (k + 1) + 2 * A * B + 4 * B ^ 2) := by
      have : 0 ≤ A ^ 2 * (k + 1) := by positivity
      have : 0 ≤ 2 * A * B := by positivity
      have : 0 ≤ 4 * B ^ 2 := by positivity
      linarith
    have hout : (3 * (A ^ 2 * (k + 1))) * (27 * (A ^ 2 * (k + 1) + 2 * A * B + 4 * B ^ 2)) ≤
        (4 * A ^ 2 * k) * (64 * A ^ 2 * k) :=
      mul_le_mul hA2k hinner hinner_nn (by positivity)
    have hA4 : 256 * k ^ 2 * j ^ 4 * c₀ ^ 4 = 256 * k ^ 2 * A ^ 4 := by rw [hA_eq]; ring
    have hnn : 0 ≤ k ^ 2 * j ^ 4 * c₀ ^ 4 := by positivity
    have h81 : 81 * (A ^ 2 * (k + 1) * (A ^ 2 * (k + 1) + 2 * A * B + 4 * B ^ 2) -
        C₀ * (A * (A * (2 * k + 1) - 2 * B) - C₀)) ≤ 256 * k ^ 2 * j ^ 4 * c₀ ^ 4 := by
      rw [hA4]; linarith only [hout, hdrop]
    linarith only [h81, hnn]

private theorem depth2_resultant_R3b_core
    {p q r₁ y₀ k j c₀ aR bR aY bY C : ℕ}
    (hq19 : 19 ≤ q) (hr5 : 5 ≤ r₁) (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (haR_pos : 0 < aR) (haY_pos : 0 < aY)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁ ^ 2) (hy_p1 : y₀ ∣ p + 1)
    (hr_rat : aR * (r₁ ^ 2 + r₁ + 1) ≤ bR * r₁ ^ 2)
    (hy_rat : aY * (y₀ ^ 2 + y₀ + 1) ≤ bY * y₀ ^ 2)
    (hcoef : 4126 * 381 ^ 2 * bR ^ 4 * bY ^ 4 ≤ 729 * C * 361 ^ 2 * aR ^ 4 * aY ^ 4) :
    p ^ 2 ≤ C * y₀ ^ 7 := by
  have hy_ge1 : 1 ≤ y₀ := by
    by_contra h0; have : y₀ = 0 := by omega
    rw [this] at hy_eq; nlinarith only [hy_eq, hr5, hc₀1]
  have hc₀3 : 3 ≤ c₀ := phi3_eq_mul_sq_ge_three hy_ge1 (by omega) hy_eq
  obtain ⟨hR_dvd, _, hR_pos⟩ := depth2_resultant_R3b_dvd hj1 hc₀1 hk hr_eq hy_eq hy_p1
  have hy_le_R := Int.le_of_dvd hR_pos hR_dvd
  have hpoly := r3b_poly_upper (k := (k : ℤ)) (j := (j : ℤ)) (c₀ := (c₀ : ℤ))
    (by exact_mod_cast hk3) (by exact_mod_cast hj1) (by exact_mod_cast hc₀3)
  have h729y : 729 * y₀ ≤ 4126 * k ^ 2 * j ^ 4 * c₀ ^ 4 := by
    have hZ : 729 * (y₀ : ℤ) ≤ 4126 * (k : ℤ) ^ 2 * (j : ℤ) ^ 4 * (c₀ : ℤ) ^ 4 :=
      le_trans (by linarith only [hy_le_R]) hpoly
    exact_mod_cast hZ
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith
  have hchain : (361 * aR ^ 2 * aY ^ 2) * (k * j ^ 2 * c₀ ^ 2 * p) ≤
      (381 * bR ^ 2 * bY ^ 2) * y₀ ^ 4 := by
    calc (361 * aR ^ 2 * aY ^ 2) * (k * j ^ 2 * c₀ ^ 2 * p)
        = aR ^ 2 * aY ^ 2 * j ^ 2 * c₀ ^ 2 * (361 * (k * p)) := by ring
      _ ≤ aR ^ 2 * aY ^ 2 * j ^ 2 * c₀ ^ 2 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
      _ = 381 * aY ^ 2 * c₀ ^ 2 * (aR * (j * q)) ^ 2 := by ring
      _ = 381 * aY ^ 2 * c₀ ^ 2 * (aR * (r₁ ^ 2 + r₁ + 1)) ^ 2 := by rw [← hr_eq]
      _ ≤ 381 * aY ^ 2 * c₀ ^ 2 * (bR * r₁ ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_rat 2)
      _ = 381 * bR ^ 2 * (aY * (c₀ * r₁ ^ 2)) ^ 2 := by ring
      _ = 381 * bR ^ 2 * (aY * (y₀ ^ 2 + y₀ + 1)) ^ 2 := by rw [← hy_eq]
      _ ≤ 381 * bR ^ 2 * (bY * y₀ ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy_rat 2)
      _ = (381 * bR ^ 2 * bY ^ 2) * y₀ ^ 4 := by ring
  have hpow2 := Nat.pow_le_pow_left hchain 2
  have hmul : (729 * 361 ^ 2 * aR ^ 4 * aY ^ 4 * y₀) * p ^ 2 ≤
      (729 * 361 ^ 2 * aR ^ 4 * aY ^ 4 * y₀) * (C * y₀ ^ 7) := by
    calc (729 * 361 ^ 2 * aR ^ 4 * aY ^ 4 * y₀) * p ^ 2
        = (361 * aR ^ 2 * aY ^ 2) ^ 2 * p ^ 2 * (729 * y₀) := by ring
      _ ≤ (361 * aR ^ 2 * aY ^ 2) ^ 2 * p ^ 2 * (4126 * k ^ 2 * j ^ 4 * c₀ ^ 4) :=
          Nat.mul_le_mul_left _ h729y
      _ = 4126 * ((361 * aR ^ 2 * aY ^ 2) * (k * j ^ 2 * c₀ ^ 2 * p)) ^ 2 := by ring
      _ ≤ 4126 * ((381 * bR ^ 2 * bY ^ 2) * y₀ ^ 4) ^ 2 := Nat.mul_le_mul_left _ hpow2
      _ = (4126 * 381 ^ 2 * bR ^ 4 * bY ^ 4) * y₀ ^ 8 := by ring
      _ ≤ (729 * C * 361 ^ 2 * aR ^ 4 * aY ^ 4) * y₀ ^ 8 := Nat.mul_le_mul_right _ hcoef
      _ = (729 * 361 ^ 2 * aR ^ 4 * aY ^ 4 * y₀) * (C * y₀ ^ 7) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **[Depth-2 Resultant `R3b` (`r₁ ≥ 5`, auto-forcing `9 ≤ y₀`)]**: `p ^ 2 ≤ 24 * y₀ ^ 7`. -/
theorem depth2_resultant_R3b
    {p q r₁ y₀ k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr5 : 5 ≤ r₁)
    (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁ ^ 2) (hy_p1 : y₀ ∣ p + 1) :
    p ^ 2 ≤ 24 * y₀ ^ 7 := by
  have hy_ge1 : 1 ≤ y₀ := by
    by_contra h0; have : y₀ = 0 := by omega
    rw [this] at hy_eq; nlinarith
  have hc₀3 : 3 ≤ c₀ := phi3_eq_mul_sq_ge_three hy_ge1 (by omega) hy_eq
  have hy9 : 9 ≤ y₀ := by
    have : 3 * 5 ^ 2 ≤ y₀ ^ 2 + y₀ + 1 := by
      rw [hy_eq]; exact Nat.mul_le_mul hc₀3 (Nat.pow_le_pow_left hr5 2)
    nlinarith
  exact depth2_resultant_R3b_core hq19 hr5 hk3 hj1 hc₀1 (aR := 25) (bR := 31)
    (aY := 81) (bY := 91) (C := 24) (by decide) (by decide) hk hr_eq hy_eq hy_p1
    (by nlinarith) (by nlinarith) (by norm_num)

/-- **[Depth-2 Resultant `R3b` (`r₁ ≥ 11`, auto-forcing `19 ≤ y₀`)]**: `p ^ 2 ≤ 12 * y₀ ^ 7`. -/
theorem depth2_resultant_R3b_r11
    {p q r₁ y₀ k j c₀ : ℕ} (hq19 : 19 ≤ q) (hr11 : 11 ≤ r₁)
    (hk3 : 3 ≤ k) (hj1 : 1 ≤ j) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hr_eq : r₁ ^ 2 + r₁ + 1 = j * q)
    (hy_eq : y₀ ^ 2 + y₀ + 1 = c₀ * r₁ ^ 2) (hy_p1 : y₀ ∣ p + 1) :
    p ^ 2 ≤ 12 * y₀ ^ 7 := by
  have hy_ge1 : 1 ≤ y₀ := by
    by_contra h0; have : y₀ = 0 := by omega
    rw [this] at hy_eq; nlinarith
  have hc₀3 : 3 ≤ c₀ := phi3_eq_mul_sq_ge_three hy_ge1 (by omega) hy_eq
  have hy19 : 19 ≤ y₀ := by
    have : 3 * 11 ^ 2 ≤ y₀ ^ 2 + y₀ + 1 := by
      rw [hy_eq]; exact Nat.mul_le_mul hc₀3 (Nat.pow_le_pow_left hr11 2)
    nlinarith
  exact depth2_resultant_R3b_core hq19 (by omega) hk3 hj1 hc₀1 (aR := 121) (bR := 133)
    (aY := 361) (bY := 381) (C := 12) (by decide) (by decide) hk hr_eq hy_eq hy_p1
    (by nlinarith) (by nlinarith) (by norm_num)

/-! ### Block 2 — Unified Twin-Root Congruence & Sharp `Tw1`/`Tw2`/`Tw3` Disjunctions -/

/-- **[Unified Twin-Root Congruence (Both Signs + 1-Line Parity Kill of `Tw-0`)]**:
Given prime `q` with `Odd q, Odd r₁, Odd r₂`, `r₁ < r₂`, `q^2 + q + 1 = k * p`,
`r₁^2 + r₁ + 1 = a₁ * q`, `q ∣ r₂^2 + r₂ + 1`, and `r₂ ∣ p + 1`, both twin signs yield a
strictly nonzero resultant divisible by `r₂` (in Case `-`, `2 ∣ c` and `Odd a₁` force `L_- % 2 ≠ 0`),
giving the unified bound `r₂ ≤ (c^2 + c + a₁) * r₁ + c^3 * (k + 1) + c^2 + a₁`. -/
theorem twin_root_congruence_unified
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hr12 : r₁ < r₂)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    ∃ c : ℕ, 1 ≤ c ∧ (r₁ + r₂ + 1 = c * q ∨ (2 ∣ c ∧ r₂ = c * q + r₁)) ∧
      r₂ ≤ (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ := by
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split hq hr12 ⟨a₁, by rw [mul_comm]; exact ha1⟩ hq_r2
  have hQ1 : (r₂ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (r₂ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr2_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have ha1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
  rcases hsign with hp_s | hm_s
  · refine ⟨c, hc1, Or.inl hp_s, ?_⟩
    have hcq : (c : ℤ) * (q : ℤ) = (r₁ : ℤ) + (r₂ : ℤ) + 1 := by exact_mod_cast hp_s.symm
    have hLp_dvd : (r₂ : ℤ) ∣
        (((c : ℤ) ^ 2 + (c : ℤ) + (a₁ : ℤ)) * (r₁ : ℤ) + (c : ℤ) ^ 3 * ((k : ℤ) + 1) +
          (c : ℤ) ^ 2 + (a₁ : ℤ)) := by
      have hid : ((c : ℤ) ^ 2 + (c : ℤ) + (a₁ : ℤ)) * (r₁ : ℤ) + (c : ℤ) ^ 3 * ((k : ℤ) + 1) +
          (c : ℤ) ^ 2 + (a₁ : ℤ) =
          (c : ℤ) ^ 3 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
          (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) -
          (r₂ : ℤ) * ((a₁ : ℤ) + (c : ℤ) ^ 2 + 2 * (c : ℤ) * (r₁ : ℤ) +
            (c : ℤ) * (r₂ : ℤ) + 2 * (c : ℤ)) := by
        have h1 : (c : ℤ) ^ 3 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) =
            (c : ℤ) * ((c : ℤ) * (q : ℤ)) ^ 2 + (c : ℤ) ^ 2 * ((c : ℤ) * (q : ℤ)) +
            (c : ℤ) ^ 3 * ((k : ℤ) + 1) := by ring
        have h2 : (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) =
            (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) - (a₁ : ℤ) * ((c : ℤ) * (q : ℤ)) := by ring
        rw [h1, h2, hcq]; ring
      rw [hid, ha1z, sub_self, mul_zero, sub_zero]
      exact dvd_sub (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_right _ _)
    have hLp_nat : r₂ ∣ (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ := by
      exact_mod_cast hLp_dvd
    exact Nat.le_of_dvd (by positivity) hLp_nat
  · have h2c : 2 ∣ c := by
      have hcq_ev : Even (c * q) := by
        obtain ⟨u, hu⟩ := hr1_odd
        obtain ⟨v, hv⟩ := hr2_odd
        exact ⟨v - u, by omega⟩
      rcases Nat.even_or_odd c with hc_ev | hc_od
      · exact even_iff_two_dvd.mp hc_ev
      · exfalso
        exact (Nat.not_even_iff_odd.mpr (hc_od.mul hq_odd)) hcq_ev
    have ha1_odd : Odd a₁ := by
      have hodd := phi3_odd_res r₁
      rw [ha1] at hodd
      exact odd_of_dvd_odd_oc hodd ⟨q, rfl⟩
    refine ⟨c, hc1, Or.inr ⟨h2c, hm_s⟩, ?_⟩
    have hcq : (c : ℤ) * (q : ℤ) = (r₂ : ℤ) - (r₁ : ℤ) := by
      have : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
      linarith
    set Lm : ℤ := (c : ℤ) ^ 3 * ((k : ℤ) + 1) - (c : ℤ) -
        ((c : ℤ) ^ 2 + (c : ℤ) + (a₁ : ℤ)) * (r₁ : ℤ)
    have hLm_dvd : (r₂ : ℤ) ∣ Lm := by
      have hid : Lm = (c : ℤ) ^ 3 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) -
          (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) +
          (r₂ : ℤ) * (-(a₁ : ℤ) - (c : ℤ) ^ 2 + 2 * (c : ℤ) * (r₁ : ℤ) - (c : ℤ) * (r₂ : ℤ)) := by
        have h1 : (c : ℤ) ^ 3 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) =
            (c : ℤ) * ((c : ℤ) * (q : ℤ)) ^ 2 + (c : ℤ) ^ 2 * ((c : ℤ) * (q : ℤ)) +
            (c : ℤ) ^ 3 * ((k : ℤ) + 1) := by ring
        have h2 : (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) =
            (c : ℤ) * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) - (a₁ : ℤ) * ((c : ℤ) * (q : ℤ)) := by ring
        dsimp only [Lm]; rw [h1, h2, hcq]; ring
      rw [hid, ha1z, sub_self, mul_zero, sub_zero]
      exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_right _ _)
    have hLm_ne0 : Lm ≠ 0 := by
      obtain ⟨m, hm⟩ := h2c
      obtain ⟨u, hu⟩ := ha1_odd
      obtain ⟨v, hv⟩ := hr1_odd
      have hpar : Lm = 2 * (4 * (m : ℤ) ^ 3 * ((k : ℤ) + 1) - (m : ℤ) -
          (2 * (m : ℤ) ^ 2 + (m : ℤ)) * (2 * (v : ℤ) + 1) -
          (2 * (u : ℤ) * (v : ℤ) + (u : ℤ) + (v : ℤ))) - 1 := by
        dsimp only [Lm]
        have hcz : (c : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
        have haz : (a₁ : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
        have hrz : (r₁ : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
        rw [hcz, haz, hrz]; ring
      omega
    have hr2_dvd_nat : r₂ ∣ Lm.natAbs := Int.ofNat_dvd_left.mp hLm_dvd
    have hr2_le_abs : r₂ ≤ Lm.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hLm_ne0) hr2_dvd_nat
    have hZ_abs : (Lm.natAbs : ℤ) ≤
        ((c : ℤ) ^ 2 + (c : ℤ) + (a₁ : ℤ)) * (r₁ : ℤ) + (c : ℤ) ^ 3 * ((k : ℤ) + 1) +
        (c : ℤ) ^ 2 + (a₁ : ℤ) := by
      rw [Int.natCast_natAbs, abs_le]
      have hc2 : (c : ℤ) ≤ (c : ℤ) ^ 2 := by
        have : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
        nlinarith only [this]
      have hterm1 : 0 ≤ (c : ℤ) ^ 3 * ((k : ℤ) + 1) := by positivity
      have hterm2 : 0 ≤ ((c : ℤ) ^ 2 + (c : ℤ) + (a₁ : ℤ)) * (r₁ : ℤ) := by positivity
      have hcz : 0 ≤ (c : ℤ) := by positivity
      have ha1z0 : 0 ≤ (a₁ : ℤ) := by positivity
      dsimp only [Lm]
      constructor <;> linarith only [hc2, hterm1, hterm2, hcz, ha1z0]
    have hnat_abs : Lm.natAbs ≤ (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ := by
      exact_mod_cast hZ_abs
    exact le_trans hr2_le_abs hnat_abs

private theorem tw1_not_tw2_core
    {q r₁ r₂ a₁ c numM denM C : ℕ}
    (hr1_11 : 11 ≤ r₁) (hr12 : r₁ < r₂) (hden_pos : 0 < denM) (hnum_pos : 0 < numM)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hT1_dom : r₂ ≤ 3 * ((c ^ 2 + c) * r₁ + c ^ 2))
    (hT2_le : a₁ * (r₁ + 1) ≤ (c ^ 2 + c) * r₁ + c ^ 2)
    (hM : denM * ((c ^ 2 + c) * r₁ + c ^ 2) < numM * c ^ 2 * (r₁ + 1))
    (hcoef : 144 ^ 2 * 4 * numM ^ 3 ≤ 133 * denM ^ 3 * C) :
    q ^ 5 < C * r₂ ^ 4 := by
  have hcq_le : c * q ≤ 2 * r₂ := by
    rcases hsign with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  have hq_pos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    rw [this, mul_zero] at ha1; nlinarith only [ha1]
  have hq2_lt : denM * q ^ 2 < 12 * numM * (r₁ + 1) * r₂ := by
    have h1 : denM * r₂ < 3 * numM * c ^ 2 * (r₁ + 1) := by
      have ha : denM * r₂ ≤ 3 * (denM * ((c ^ 2 + c) * r₁ + c ^ 2)) := by
        have := Nat.mul_le_mul_left denM hT1_dom; linarith only [this]
      linarith only [ha, hM]
    have hmul : r₂ * (denM * q ^ 2) < r₂ * (12 * numM * (r₁ + 1) * r₂) := by
      calc r₂ * (denM * q ^ 2) = q ^ 2 * (denM * r₂) := by ring
        _ < q ^ 2 * (3 * numM * c ^ 2 * (r₁ + 1)) := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq_pos 2)
        _ = 3 * numM * (r₁ + 1) * (c * q) ^ 2 := by ring
        _ ≤ 3 * numM * (r₁ + 1) * (2 * r₂) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcq_le 2)
        _ = r₂ * (12 * numM * (r₁ + 1) * r₂) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ha1_lt : denM * a₁ < numM * c ^ 2 := by
    have h1 : (r₁ + 1) * (denM * a₁) < (r₁ + 1) * (numM * c ^ 2) := by
      calc (r₁ + 1) * (denM * a₁) = denM * (a₁ * (r₁ + 1)) := by ring
        _ ≤ denM * ((c ^ 2 + c) * r₁ + c ^ 2) := Nat.mul_le_mul_left denM hT2_le
        _ < numM * c ^ 2 * (r₁ + 1) := hM
        _ = (r₁ + 1) * (numM * c ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hr1q_lt : denM * (r₁ ^ 2 + r₁ + 1) * q < 4 * numM * r₂ ^ 2 := by
    calc denM * (r₁ ^ 2 + r₁ + 1) * q = (denM * a₁) * q ^ 2 := by rw [ha1]; ring
      _ < (numM * c ^ 2) * q ^ 2 := Nat.mul_lt_mul_of_pos_right ha1_lt (pow_pos hq_pos 2)
      _ = numM * (c * q) ^ 2 := by ring
      _ ≤ numM * (2 * r₂) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcq_le 2)
      _ = 4 * numM * r₂ ^ 2 := by ring
  have hr1_rat : 133 * (r₁ + 1) ^ 2 ≤ 144 * (r₁ ^ 2 + r₁ + 1) := by nlinarith only [hr1_11]
  have hq4_lt : (denM * q ^ 2) ^ 2 < (12 * numM * (r₁ + 1) * r₂) ^ 2 :=
    Nat.pow_lt_pow_left hq2_lt (by decide)
  have hmul : (133 * denM ^ 3) * q ^ 5 < (133 * denM ^ 3) * (C * r₂ ^ 4) := by
    calc (133 * denM ^ 3) * q ^ 5
        = 133 * denM * q * (denM * q ^ 2) ^ 2 := by ring
      _ < 133 * denM * q * (12 * numM * (r₁ + 1) * r₂) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hq4_lt (by positivity)
      _ = 144 * numM ^ 2 * r₂ ^ 2 * (denM * q) * (133 * (r₁ + 1) ^ 2) := by ring
      _ ≤ 144 * numM ^ 2 * r₂ ^ 2 * (denM * q) * (144 * (r₁ ^ 2 + r₁ + 1)) :=
          Nat.mul_le_mul_left _ hr1_rat
      _ = 144 ^ 2 * numM ^ 2 * r₂ ^ 2 * (denM * (r₁ ^ 2 + r₁ + 1) * q) := by ring
      _ < 144 ^ 2 * numM ^ 2 * r₂ ^ 2 * (4 * numM * r₂ ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr1q_lt (by positivity)
      _ = (144 ^ 2 * 4 * numM ^ 3) * r₂ ^ 4 := by ring
      _ ≤ (133 * denM ^ 3 * C) * r₂ ^ 4 := Nat.mul_le_mul_right _ hcoef
      _ = (133 * denM ^ 3) * (C * r₂ ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[`Tw1 ∧ ¬Tw2` Elimination (`11 ≤ r₁`, `1 ≤ c`)]**: `q ^ 5 < 5037 * r₂ ^ 4`. -/
theorem tw1_not_tw2_q5_lt_r2_pow4
    {q r₁ r₂ a₁ c : ℕ} (hr1_11 : 11 ≤ r₁) (hr12 : r₁ < r₂) (hc1 : 1 ≤ c)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hT1_dom : r₂ ≤ 3 * ((c ^ 2 + c) * r₁ + c ^ 2))
    (hT2_le : a₁ * (r₁ + 1) ≤ (c ^ 2 + c) * r₁ + c ^ 2) :
    q ^ 5 < 5037 * r₂ ^ 4 :=
  tw1_not_tw2_core hr1_11 hr12 (numM := 2) (denM := 1) (C := 5037) (by decide) (by decide)
    hsign ha1 hT1_dom hT2_le
    (by
      have hc2 : c ≤ c ^ 2 := by nlinarith only [hc1]
      have : c * r₁ < c ^ 2 * (r₁ + 1) := by nlinarith only [hc1, hc2, hr1_11]
      linarith only [this])
    (by norm_num)

/-- **[`Tw1 ∧ ¬Tw2` Elimination (`11 ≤ r₁`, `2 ≤ c`)]**: `q ^ 5 < 2187 * r₂ ^ 4`. -/
theorem tw1_not_tw2_q5_lt_r2_pow4_of_c_ge2
    {q r₁ r₂ a₁ c : ℕ} (hr1_11 : 11 ≤ r₁) (hr12 : r₁ < r₂) (hc2 : 2 ≤ c)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hT1_dom : r₂ ≤ 3 * ((c ^ 2 + c) * r₁ + c ^ 2))
    (hT2_le : a₁ * (r₁ + 1) ≤ (c ^ 2 + c) * r₁ + c ^ 2) :
    q ^ 5 < 2187 * r₂ ^ 4 :=
  tw1_not_tw2_core hr1_11 hr12 (numM := 3) (denM := 2) (C := 2187) (by decide) (by decide)
    hsign ha1 hT1_dom hT2_le
    (by
      have h2c : 2 * c ≤ c ^ 2 := by nlinarith only [hc2]
      have : 2 * c * r₁ < c ^ 2 * (r₁ + 1) := by nlinarith only [hc2, h2c, hr1_11]
      linarith only [this])
    (by norm_num)

/-- **[Twin-Root 3-Way Disjunction (`Tw1` / `Tw2` / `Tw3`)]**:
Under `19 ≤ q`, `3 ≤ r₁`, `3 ≤ k`, gives
`q ^ 2 ≤ 32 * r₁ * r₂ ∨ q * r₂ ≤ 6 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2`. -/
theorem twin_root_disjunction
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq19 : 19 ≤ q) (hr1_3 : 3 ≤ r₁) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    q ^ 2 ≤ 32 * r₁ * r₂ ∨ q * r₂ ≤ 6 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2 := by
  obtain ⟨c, hc1, hsign, hr2_le⟩ :=
    twin_root_congruence_unified hq hq_odd hr1_odd hr2_odd hr12 hk ha1 hq_r2 hr2_p1
  have hcq_le : c * q ≤ 2 * r₂ := by
    rcases hsign with hp_s | ⟨_, hm_s⟩ <;> omega
  have hr2_pos : 0 < r₂ := by omega
  set T₁ : ℕ := (c ^ 2 + c) * r₁ + c ^ 2
  set T₂ : ℕ := a₁ * (r₁ + 1)
  set T₃ : ℕ := c ^ 3 * (k + 1)
  have hsum : r₂ ≤ T₁ + T₂ + T₃ := by
    have : (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ = T₁ + T₂ + T₃ := by
      dsimp only [T₁, T₂, T₃]; ring
    omega
  by_cases h1 : T₂ ≤ T₁ ∧ T₃ ≤ T₁
  · left
    have hr2_3T1 : r₂ ≤ 3 * T₁ := by omega
    have hT1_lt : T₁ ≤ 2 * c ^ 2 * (r₁ + 1) := by
      have hc2 : c ≤ c ^ 2 := by nlinarith only [hc1]
      dsimp only [T₁]; nlinarith only [hc2]
    have hr1_43 : 3 * (r₁ + 1) ≤ 4 * r₁ := by omega
    have hmul : (3 * r₂) * q ^ 2 ≤ (3 * r₂) * (32 * r₁ * r₂) := by
      calc (3 * r₂) * q ^ 2 = 3 * q ^ 2 * r₂ := by ring
        _ ≤ 3 * q ^ 2 * (3 * T₁) := Nat.mul_le_mul_left _ hr2_3T1
        _ ≤ 3 * q ^ 2 * (3 * (2 * c ^ 2 * (r₁ + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT1_lt)
        _ = 6 * (3 * (r₁ + 1)) * (c * q) ^ 2 := by ring
        _ ≤ 6 * (4 * r₁) * (2 * r₂) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 6 hr1_43) (Nat.pow_le_pow_left hcq_le 2)
        _ = (3 * r₂) * (32 * r₁ * r₂) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · by_cases h2 : T₃ ≤ T₂ ∧ T₁ ≤ T₂
    · right; left
      have hr2_3T2 : r₂ ≤ 3 * T₂ := by omega
      have hrat : 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) ≤ 6 * r₁ ^ 3 := by
        have h1' : 9 * (r₁ ^ 2 + r₁ + 1) ≤ 13 * r₁ ^ 2 := by nlinarith only [hr1_3]
        have h2' : 3 * (r₁ + 1) ≤ 4 * r₁ := by omega
        have h3' := Nat.mul_le_mul h1' h2'
        have hL : 9 * (r₁ ^ 2 + r₁ + 1) * (3 * (r₁ + 1)) = 9 * (3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1)) := by ring
        have hR : 13 * r₁ ^ 2 * (4 * r₁) = 52 * r₁ ^ 3 := by ring
        rw [hL, hR] at h3'; omega
      calc q * r₂ ≤ q * (3 * (a₁ * (r₁ + 1))) := Nat.mul_le_mul_left q hr2_3T2
        _ = 3 * (a₁ * q) * (r₁ + 1) := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) := by rw [← ha1]
        _ ≤ 6 * r₁ ^ 3 := hrat
    · right; right
      have hr2_3T3 : r₂ ≤ 3 * T₃ := by omega
      have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
      have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
      have hmul : (361 * q ^ 2 * r₂) * (p * q) ≤ (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by
        calc (361 * q ^ 2 * r₂) * (p * q) = 361 * p * q ^ 3 * r₂ := by ring
          _ ≤ 361 * p * q ^ 3 * (3 * (c ^ 3 * (k + 1))) := Nat.mul_le_mul_left _ hr2_3T3
          _ = 361 * (3 * (k + 1)) * p * (c * q) ^ 3 := by ring
          _ ≤ 361 * (4 * k) * p * (2 * r₂) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1))
                (Nat.pow_le_pow_left hcq_le 3)
          _ = 32 * r₂ ^ 3 * (361 * (k * p)) := by ring
          _ ≤ 32 * r₂ ^ 3 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
          _ = (32 * 381) * q ^ 2 * r₂ ^ 3 := by ring
          _ ≤ (34 * 361) * q ^ 2 * r₂ ^ 3 := by
              have : 0 ≤ q ^ 2 * r₂ ^ 3 := Nat.zero_le _
              nlinarith only [this]
          _ = (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **[Sharp Twin-Root Disjunction (`11 ≤ r₁`)]**:
Directly yields `q ^ 5 < 5037 * r₂ ^ 4 ∨ q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2`. -/
theorem twin_root_disjunction_r11
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq19 : 19 ≤ q) (hr1_11 : 11 ≤ r₁) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    q ^ 5 < 5037 * r₂ ^ 4 ∨ q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2 := by
  obtain ⟨c, hc1, hsign, hr2_le⟩ :=
    twin_root_congruence_unified hq hq_odd hr1_odd hr2_odd hr12 hk ha1 hq_r2 hr2_p1
  have hsign' : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁ := by
    rcases hsign with hp_s | ⟨_, hm_s⟩
    · exact Or.inl hp_s
    · exact Or.inr hm_s
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign' with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  set T₁ : ℕ := (c ^ 2 + c) * r₁ + c ^ 2
  set T₂ : ℕ := a₁ * (r₁ + 1)
  set T₃ : ℕ := c ^ 3 * (k + 1)
  have hsum : r₂ ≤ T₁ + T₂ + T₃ := by
    have : (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ = T₁ + T₂ + T₃ := by
      dsimp only [T₁, T₂, T₃]; ring
    omega
  by_cases h1 : T₂ ≤ T₁ ∧ T₃ ≤ T₁
  · left
    exact tw1_not_tw2_q5_lt_r2_pow4 hr1_11 hr12 hc1 hsign' ha1 (by omega) h1.1
  · by_cases h2 : T₃ ≤ T₂ ∧ T₁ ≤ T₂
    · right; left
      have hr2_3T2 : r₂ ≤ 3 * T₂ := by omega
      have hrat : 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) ≤ 4 * r₁ ^ 3 := by
        have h1' : 121 * (r₁ ^ 2 + r₁ + 1) ≤ 133 * r₁ ^ 2 := by nlinarith only [hr1_11]
        have h2' : 11 * (r₁ + 1) ≤ 12 * r₁ := by omega
        have h3' := Nat.mul_le_mul h1' h2'
        nlinarith only [h3']
      calc q * r₂ ≤ q * (3 * (a₁ * (r₁ + 1))) := Nat.mul_le_mul_left q hr2_3T2
        _ = 3 * (a₁ * q) * (r₁ + 1) := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) := by rw [← ha1]
        _ ≤ 4 * r₁ ^ 3 := hrat
    · right; right
      have hr2_3T3 : r₂ ≤ 3 * T₃ := by omega
      have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
      have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
      have hmul : (361 * q ^ 2 * r₂) * (p * q) ≤ (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by
        calc (361 * q ^ 2 * r₂) * (p * q) = 361 * p * q ^ 3 * r₂ := by ring
          _ ≤ 361 * p * q ^ 3 * (3 * (c ^ 3 * (k + 1))) := Nat.mul_le_mul_left _ hr2_3T3
          _ = 361 * (3 * (k + 1)) * p * (c * q) ^ 3 := by ring
          _ ≤ 361 * (4 * k) * p * (2 * r₂) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1))
                (Nat.pow_le_pow_left hcq_le 3)
          _ = 32 * r₂ ^ 3 * (361 * (k * p)) := by ring
          _ ≤ 32 * r₂ ^ 3 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
          _ = (32 * 381) * q ^ 2 * r₂ ^ 3 := by ring
          _ ≤ (34 * 361) * q ^ 2 * r₂ ^ 3 := by
              have : 0 ≤ q ^ 2 * r₂ ^ 3 := Nat.zero_le _
              nlinarith only [this]
          _ = (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-! ### Block 3 — Quadratic Rigidity, Reciprocal Super-Rigidity & Non-Square Discriminant Rigidity -/

/-- **[Linear Quadratic Rigidity (`q * r₁ ∣ r₂^2 + r₂ + 1`)]**:
From `r₁^2 + r₁ + 1 = a₁ * q`, `(r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)`, and
`q * r₁ ∣ r₂^2 + r₂ + 1`, obtains `d ≥ 1` with `a₁^2 + a₁ * c + c^2 = d * r₁` (Case `-`) or
`a₁^2 + c^2 = d * r₁ + a₁ * c` (Case `+`), and derives
`q ^ 2 * r₁ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2`. -/
theorem c2_quadratic_rigidity_lin
    {q r₁ r₂ a₁ c : ℕ} (hq_pos : 0 < q) (hc1 : 1 ≤ c) (hr1_pos : 0 < r₁) (hr12 : r₁ < r₂)
    (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)
    (hqr1 : q * r₁ ∣ r₂ ^ 2 + r₂ + 1) :
    (∃ d : ℕ, 1 ≤ d ∧ (a₁ ^ 2 + a₁ * c + c ^ 2 = d * r₁ ∨ a₁ ^ 2 + c ^ 2 = d * r₁ + a₁ * c)) ∧
    q ^ 2 * r₁ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2 := by
  obtain ⟨b, hb⟩ := hqr1
  have ha1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
  have hbz : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 = (q : ℤ) * (r₁ : ℤ) * (b : ℤ) := by
    have : r₂ ^ 2 + r₂ + 1 = q * r₁ * b := hb
    exact_mod_cast this
  have hqz : (q : ℤ) ≠ 0 := by omega
  rcases hsign with hp_s | hm_s
  · have hr2z : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) - (r₁ : ℤ) - 1 := by
      have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
      linarith
    have hq_cancel : (r₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) +
        (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    set dz : ℤ := (a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 * (r₁ : ℤ) - (c : ℤ) ^ 2 +
        2 * (a₁ : ℤ) * (c : ℤ)
    have hdz_eq : (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 = dz * (r₁ : ℤ) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      dsimp only [dz]
      have : (c : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) = (c : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((c : ℤ) ^ 2 * ·) ha1z.symm
      linarith
    have hpos : 0 < (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
      have hc2 : (0 : ℤ) < (c : ℤ) ^ 2 := by positivity
      have hid : 4 * ((a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2) =
          (2 * (a₁ : ℤ) - (c : ℤ)) ^ 2 + 3 * (c : ℤ) ^ 2 := by ring
      nlinarith only [hid, hc2, sq_nonneg (2 * (a₁ : ℤ) - (c : ℤ))]
    have hdz_pos : 0 < dz := by
      by_contra hle; have hle' : dz ≤ 0 := not_lt.mp hle
      have : dz * (r₁ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (by positivity)
      linarith only [hdz_eq, hpos, this]
    have hd_eq : a₁ ^ 2 + c ^ 2 = dz.toNat * r₁ + a₁ * c := by
      have hto : (dz.toNat : ℤ) = dz := Int.toNat_of_nonneg (le_of_lt hdz_pos)
      have hZ : (a₁ : ℤ) ^ 2 + (c : ℤ) ^ 2 = (dz.toNat : ℤ) * (r₁ : ℤ) + (a₁ : ℤ) * (c : ℤ) := by
        rw [hto]; linarith only [hdz_eq]
      exact_mod_cast hZ
    have hd1 : 1 ≤ dz.toNat := by omega
    have hr1_le : r₁ ≤ a₁ ^ 2 + c ^ 2 := by
      have : r₁ ≤ dz.toNat * r₁ := Nat.le_mul_of_pos_left r₁ hd1
      omega
    have hcq_le : c * q ≤ 2 * r₂ := by omega
    have hbd : q ^ 2 * r₁ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2 := by
      calc q ^ 2 * r₁ ≤ q ^ 2 * (a₁ ^ 2 + c ^ 2) := Nat.mul_le_mul_left _ hr1_le
        _ = (a₁ * q) ^ 2 + (c * q) ^ 2 := by ring
        _ = (r₁ ^ 2 + r₁ + 1) ^ 2 + (c * q) ^ 2 := by rw [← ha1]
        _ ≤ (r₁ ^ 2 + r₁ + 1) ^ 2 + (2 * r₂) ^ 2 :=
            Nat.add_le_add_left (Nat.pow_le_pow_left hcq_le 2) _
        _ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2 := by nlinarith only
    exact ⟨⟨dz.toNat, hd1, Or.inr hd_eq⟩, hbd⟩
  · have hr2z : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
    have hq_cancel : (r₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 * (q : ℤ) + (c : ℤ) * (2 * (r₁ : ℤ) + 1) +
        (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((c : ℤ) ^ 2 * (q : ℤ) + (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    set dz : ℤ := (a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 * (r₁ : ℤ) - (c : ℤ) ^ 2 -
        2 * (a₁ : ℤ) * (c : ℤ)
    have hdz_eq : (a₁ : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 = dz * (r₁ : ℤ) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      dsimp only [dz]
      have : (c : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) = (c : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((c : ℤ) ^ 2 * ·) ha1z.symm
      linarith
    have hpos : 0 < (a₁ : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by positivity
    have hdz_pos : 0 < dz := by
      by_contra hle; have hle' : dz ≤ 0 := not_lt.mp hle
      have : dz * (r₁ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (by positivity)
      linarith only [hdz_eq, hpos, this]
    have hd_eq : a₁ ^ 2 + a₁ * c + c ^ 2 = dz.toNat * r₁ := by
      have hto : (dz.toNat : ℤ) = dz := Int.toNat_of_nonneg (le_of_lt hdz_pos)
      have hZ : (a₁ : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 = (dz.toNat : ℤ) * (r₁ : ℤ) := by
        rw [hto]; exact hdz_eq
      exact_mod_cast hZ
    have hd1 : 1 ≤ dz.toNat := by omega
    have hr1_le : r₁ ≤ a₁ ^ 2 + a₁ * c + c ^ 2 := by
      have : r₁ ≤ dz.toNat * r₁ := Nat.le_mul_of_pos_left r₁ hd1
      omega
    have hcq_le : c * q ≤ r₂ := by omega
    have hbd : q ^ 2 * r₁ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2 := by
      have ham : a₁ * c ≤ a₁ ^ 2 + c ^ 2 := by
        zify; nlinarith only [sq_nonneg ((a₁ : ℤ) - (c : ℤ)), sq_nonneg (a₁ : ℤ), sq_nonneg (c : ℤ)]
      have hr1_le2 : r₁ ≤ 2 * a₁ ^ 2 + 2 * c ^ 2 := by omega
      calc q ^ 2 * r₁ ≤ q ^ 2 * (2 * a₁ ^ 2 + 2 * c ^ 2) := Nat.mul_le_mul_left _ hr1_le2
        _ = 2 * (a₁ * q) ^ 2 + 2 * (c * q) ^ 2 := by ring
        _ = 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 2 * (c * q) ^ 2 := by rw [← ha1]
        _ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 2 * r₂ ^ 2 :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcq_le 2)) _
        _ ≤ 2 * (r₁ ^ 2 + r₁ + 1) ^ 2 + 4 * r₂ ^ 2 := by omega
    exact ⟨⟨dz.toNat, hd1, Or.inl hd_eq⟩, hbd⟩

/-- **[Reciprocal Super-Rigidity Divisibility]**:
From `r₁^2 + r₁ + 1 = a₁ * q` and `a₁^2 ± a₁ * c + c^2 = d * r₁`, proves the all-positive `ℕ`
divisibility `a₁ ∣ c ^ 4 + d * c ^ 2 + d ^ 2` (in 3 lines via `d * r₁ ≡ c^2 (mod a₁)`!). -/
theorem c2_reciprocal_super_rigidity_dvd
    {q r₁ a₁ c d : ℕ} (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hd : a₁ ^ 2 + a₁ * c + c ^ 2 = d * r₁ ∨ a₁ ^ 2 + c ^ 2 = d * r₁ + a₁ * c) :
    a₁ ∣ c ^ 4 + d * c ^ 2 + d ^ 2 := by
  suffices hZ : (a₁ : ℤ) ∣ (c : ℤ) ^ 4 + (d : ℤ) * (c : ℤ) ^ 2 + (d : ℤ) ^ 2 by
    exact_mod_cast hZ
  have h1 : (d : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) = (a₁ : ℤ) * ((d : ℤ) ^ 2 * (q : ℤ)) := by
    have : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
    linarith [congrArg ((d : ℤ) ^ 2 * ·) this]
  rcases hd with hplus | hminus
  · have hdr : (d : ℤ) * (r₁ : ℤ) = (a₁ : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
      exact_mod_cast hplus.symm
    refine ⟨(d : ℤ) ^ 2 * (q : ℤ) - ((a₁ : ℤ) + (c : ℤ)) *
        ((a₁ : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 + (d : ℤ)), ?_⟩
    have h2 : ((d : ℤ) * (r₁ : ℤ)) ^ 2 + (d : ℤ) * ((d : ℤ) * (r₁ : ℤ)) + (d : ℤ) ^ 2 =
        (a₁ : ℤ) * ((d : ℤ) ^ 2 * (q : ℤ)) := by linarith only [h1]
    rw [hdr] at h2; linarith only [h2]
  · have hdr : (d : ℤ) * (r₁ : ℤ) = (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
      have : (a₁ : ℤ) ^ 2 + (c : ℤ) ^ 2 = (d : ℤ) * (r₁ : ℤ) + (a₁ : ℤ) * (c : ℤ) := by
        exact_mod_cast hminus
      linarith
    refine ⟨(d : ℤ) ^ 2 * (q : ℤ) - ((a₁ : ℤ) - (c : ℤ)) *
        ((a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 + (d : ℤ)), ?_⟩
    have h2 : ((d : ℤ) * (r₁ : ℤ)) ^ 2 + (d : ℤ) * ((d : ℤ) * (r₁ : ℤ)) + (d : ℤ) ^ 2 =
        (a₁ : ℤ) * ((d : ℤ) ^ 2 * (q : ℤ)) := by linarith only [h1]
    rw [hdr] at h2; linarith only [h2]

/-- **[Reciprocal Super-Rigidity 3-Way Disjunction `{SR1, SR2+QR1, QR2}`]**:
From `r₁^2 + r₁ + 1 = a₁ * q`, `(r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)`, and
`q * r₁ ∣ r₂^2 + r₂ + 1`, obtains one of:
1. `SR1`: `q ^ 3 * r₁ ^ 2 ≤ 27 * (r₁ ^ 2 + r₁ + 1) ^ 3` (`4 x_{r₁} ≥ 3 x_q`),
2. `SR2 + QR1`: `(r₁ ^ 2 + r₁ + 1) * q ^ 3 ≤ 48 * r₂ ^ 4 ∧ q ^ 2 * r₁ ≤ 3 * (r₁ ^ 2 + r₁ + 1) ^ 2`
   (`4 x_{r₂} ≥ 3 x_q + 2 x_{r₁} ∧ 3 x_{r₁} ≥ 2 x_q`),
3. `QR2`: `q ^ 2 * r₁ ≤ 4 * r₂ ^ 2` (`2 x_{r₂} ≥ 2 x_q + x_{r₁}`). -/
theorem c2_reciprocal_super_rigidity
    {q r₁ r₂ a₁ c : ℕ} (hq_pos : 0 < q) (hc1 : 1 ≤ c) (hr1_pos : 0 < r₁) (hr12 : r₁ < r₂)
    (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)
    (hqr1 : q * r₁ ∣ r₂ ^ 2 + r₂ + 1) :
    (q ^ 3 * r₁ ^ 2 ≤ 27 * (r₁ ^ 2 + r₁ + 1) ^ 3) ∨
    ((r₁ ^ 2 + r₁ + 1) * q ^ 3 ≤ 48 * r₂ ^ 4 ∧ q ^ 2 * r₁ ≤ 3 * (r₁ ^ 2 + r₁ + 1) ^ 2) ∨
    (q ^ 2 * r₁ ≤ 4 * r₂ ^ 2) := by
  have ha1_pos : 1 ≤ a₁ := by
    by_contra h0; have : a₁ = 0 := by omega
    rw [this, zero_mul] at ha1; nlinarith only [ha1]
  obtain ⟨⟨d, hd1, hd_eq⟩, _⟩ := c2_quadratic_rigidity_lin hq_pos hc1 hr1_pos hr12 ha1 hsign hqr1
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign with hp_s | hm_s <;> omega
  by_cases hca : c ≤ a₁
  · -- `c ≤ a₁`: `d * r₁ ≤ 3 * a₁^2` (`QR1` holds!), split via `a₁ ∣ c^4 + d*c^2 + d^2`
    have hdr_le : d * r₁ ≤ 3 * a₁ ^ 2 := by
      rcases hd_eq with h1 | h2
      · nlinarith only [h1, hca]
      · nlinarith only [h2, hca]
    have hQR1 : q ^ 2 * r₁ ≤ 3 * (r₁ ^ 2 + r₁ + 1) ^ 2 := by
      have hr1_3a : r₁ ≤ 3 * a₁ ^ 2 := le_trans (Nat.le_mul_of_pos_left r₁ hd1) hdr_le
      calc q ^ 2 * r₁ ≤ q ^ 2 * (3 * a₁ ^ 2) := Nat.mul_le_mul_left _ hr1_3a
        _ = 3 * (a₁ * q) ^ 2 := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) ^ 2 := by rw [← ha1]
    have hdiv := c2_reciprocal_super_rigidity_dvd ha1 hd_eq
    have ha1_le : a₁ ≤ c ^ 4 + d * c ^ 2 + d ^ 2 := Nat.le_of_dvd (by positivity) hdiv
    have h2a1 : 2 * a₁ ≤ 3 * c ^ 4 + 3 * d ^ 2 := by
      have ham : 2 * (d * c ^ 2) ≤ c ^ 4 + d ^ 2 := by
        zify; nlinarith only [sq_nonneg ((c : ℤ) ^ 2 - (d : ℤ))]
      omega
    by_cases hcd : c ^ 4 ≤ d ^ 2
    · -- `SR1`
      left
      have ha1_3d2 : a₁ ≤ 3 * d ^ 2 := by omega
      have hr12_le : r₁ ^ 2 ≤ 27 * a₁ ^ 3 := by
        have hmul : a₁ * r₁ ^ 2 ≤ a₁ * (27 * a₁ ^ 3) := by
          calc a₁ * r₁ ^ 2 ≤ (3 * d ^ 2) * r₁ ^ 2 := Nat.mul_le_mul_right _ ha1_3d2
            _ = 3 * (d * r₁) ^ 2 := by ring
            _ ≤ 3 * (3 * a₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hdr_le 2)
            _ = a₁ * (27 * a₁ ^ 3) := by ring
        exact Nat.le_of_mul_le_mul_left hmul ha1_pos
      calc q ^ 3 * r₁ ^ 2 ≤ q ^ 3 * (27 * a₁ ^ 3) := Nat.mul_le_mul_left _ hr12_le
        _ = 27 * (a₁ * q) ^ 3 := by ring
        _ = 27 * (r₁ ^ 2 + r₁ + 1) ^ 3 := by rw [← ha1]
    · -- `SR2 + QR1`
      right; left
      have ha1_3c4 : a₁ ≤ 3 * c ^ 4 := by omega
      have hSR2 : (r₁ ^ 2 + r₁ + 1) * q ^ 3 ≤ 48 * r₂ ^ 4 := by
        calc (r₁ ^ 2 + r₁ + 1) * q ^ 3 = a₁ * q ^ 4 := by rw [ha1]; ring
          _ ≤ (3 * c ^ 4) * q ^ 4 := Nat.mul_le_mul_right _ ha1_3c4
          _ = 3 * (c * q) ^ 4 := by ring
          _ ≤ 3 * (2 * r₂) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hcq_le 4)
          _ = 48 * r₂ ^ 4 := by ring
      exact ⟨hSR2, hQR1⟩
  · -- `a₁ < c`: `QR2` holds!
    right; right
    have hac : a₁ < c := by omega
    rcases hd_eq with h1 | h2
    · -- `a₁^2 + a₁*c + c^2 = d*r₁`, so Case `-` (`r₂ = c * q + r₁`) or Case `+`?
      -- Wait: check `c * q` directly from `hsign`!
      rcases hsign with hp_s | hm_s
      · -- Even if Case `+` had `h1` (impossible, actually), check `r₁ ≤ 3*c^2`?
        -- Actually in Case `+` (`r₁ + r₂ + 1 = c * q`), `c * q ≤ 2 * r₂`, wait:
        -- Wait: from `c2_quadratic_rigidity_lin`, `h1` ONLY arises in Case `-` (`c * q < r₂`),
        -- while `h2` ONLY arises in Case `+` (`c * q ≤ 2 * r₂`, and `a₁^2 + c^2 = d*r₁ + a₁*c ⇒ r₁ < c^2`)!
        -- Let's check directly: in Case `+` with `h1`, `(r₂^2+r₂+1)/q = c^2*q - c*(2r₁+1) + a₁`,
        -- so `r₁ ∣ a₁^2 - a₁*c + c^2` STILL holds! Let's check:
        obtain ⟨b, hb⟩ := hqr1
        have ha1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
        have hbz : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 = (q : ℤ) * (r₁ : ℤ) * (b : ℤ) := by
          have : r₂ ^ 2 + r₂ + 1 = q * r₁ * b := hb; exact_mod_cast this
        have hr2z : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) - (r₁ : ℤ) - 1 := by
          have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
          linarith
        have hq_cancel : (r₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) +
            (a₁ : ℤ) := by
          refine mul_left_cancel₀ (by omega : (q : ℤ) ≠ 0) ?_
          have h' : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
              (q : ℤ) * ((c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
              ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
          rw [hbz, ha1z, sub_self, add_zero] at h'; linarith only [h']
        have hdiv_r1 : (r₁ : ℤ) ∣ (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
          refine ⟨(a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 * (r₁ : ℤ) - (c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ), ?_⟩
          have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
          have : (c : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) = (c : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
            congrArg ((c : ℤ) ^ 2 * ·) ha1z.symm
          linarith
        have hpos : 0 < (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 := by
          have hc2 : (0 : ℤ) < (c : ℤ) ^ 2 := by positivity
          have hid : 4 * ((a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2) =
              (2 * (a₁ : ℤ) - (c : ℤ)) ^ 2 + 3 * (c : ℤ) ^ 2 := by ring
          nlinarith only [hid, hc2, sq_nonneg (2 * (a₁ : ℤ) - (c : ℤ))]
        have hr1_le_c2 : r₁ ≤ c ^ 2 := by
          have hle := Int.le_of_dvd hpos hdiv_r1
          have : (a₁ : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 := by
            have : (a₁ : ℤ) ≤ (c : ℤ) := by exact_mod_cast le_of_lt hac
            nlinarith only [this, (by positivity : (0 : ℤ) ≤ (a₁ : ℤ))]
          exact_mod_cast le_trans hle this
        calc q ^ 2 * r₁ ≤ q ^ 2 * c ^ 2 := Nat.mul_le_mul_left _ hr1_le_c2
          _ = (c * q) ^ 2 := by ring
          _ ≤ (2 * r₂) ^ 2 := Nat.pow_le_pow_left hcq_le 2
          _ = 4 * r₂ ^ 2 := by ring
      · have hcq_r2 : c * q ≤ r₂ := by omega
        have hr1_le : r₁ ≤ 3 * c ^ 2 := by
          have : r₁ ≤ d * r₁ := Nat.le_mul_of_pos_left r₁ hd1
          nlinarith only [this, h1, hac]
        calc q ^ 2 * r₁ ≤ q ^ 2 * (3 * c ^ 2) := Nat.mul_le_mul_left _ hr1_le
          _ = 3 * (c * q) ^ 2 := by ring
          _ ≤ 3 * r₂ ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hcq_r2 2)
          _ ≤ 4 * r₂ ^ 2 := by omega
    · have hr1_le_c2 : r₁ ≤ c ^ 2 := by
        have : r₁ ≤ d * r₁ := Nat.le_mul_of_pos_left r₁ hd1
        have : a₁ ^ 2 ≤ a₁ * c := by nlinarith only [hac]
        omega
      calc q ^ 2 * r₁ ≤ q ^ 2 * c ^ 2 := Nat.mul_le_mul_left _ hr1_le_c2
        _ = (c * q) ^ 2 := by ring
        _ ≤ (2 * r₂) ^ 2 := Nat.pow_le_pow_left hcq_le 2
        _ = 4 * r₂ ^ 2 := by ring

/-- **[Square Quadratic Rigidity (`r₂^2 + r₂ + 1 = b * q * r₁^2`)]**:
For `2 ≤ r₁`, `1 ≤ c`, `r₁^2 + r₁ + 1 = a₁ * q`, `(r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)`,
and `r₂^2 + r₂ + 1 = b * q * r₁^2`, proves `a₁ * b ≠ c ^ 2` ALWAYS (via non-square discriminant
`4 * r₁^2 - 3` in Case `+` and strict positivity in Case `-`) and
`r₁ ^ 2 ≤ (c ^ 2 + 2 * a₁ * c) * r₁ + (c ^ 2 + a₁ * c + a₁ ^ 2)`. -/
theorem c2_quadratic_rigidity_sq
    {q r₁ r₂ a₁ b c : ℕ} (hq_pos : 0 < q) (hr1_2 : 2 ≤ r₁) (hc1 : 1 ≤ c)
    (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁)
    (hb : r₂ ^ 2 + r₂ + 1 = b * q * r₁ ^ 2) :
    a₁ * b ≠ c ^ 2 ∧
    r₁ ^ 2 ≤ (c ^ 2 + 2 * a₁ * c) * r₁ + (c ^ 2 + a₁ * c + a₁ ^ 2) := by
  have ha1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
  have hbz : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 = (b : ℤ) * (q : ℤ) * (r₁ : ℤ) ^ 2 := by exact_mod_cast hb
  have hqz : (q : ℤ) ≠ 0 := by omega
  rcases hsign with hp_s | hm_s
  · have hr2z : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) - (r₁ : ℤ) - 1 := by
      have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
      linarith
    have hq_cancel : (b : ℤ) * (r₁ : ℤ) ^ 2 =
        (c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((c : ℤ) ^ 2 * (q : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    have hmain : ((a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 =
        ((c : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
        ((c : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      have : (c : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) = (c : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((c : ℤ) ^ 2 * ·) ha1z.symm
      linarith
    have hne : a₁ * b ≠ c ^ 2 := by
      intro heq
      have heqz : (a₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast heq
      have hrhs0 : ((c : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
          ((c : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) = 0 := by
        rw [heqz, sub_self, zero_mul] at hmain; exact hmain.symm
      have hdisc : (2 * (a₁ : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1)) ^ 2 =
          (c : ℤ) ^ 2 * (4 * (r₁ : ℤ) ^ 2 - 3) := by linarith only [hrhs0]
      set m : ℕ := (2 * (a₁ : ℤ) - (c : ℤ) * (2 * (r₁ : ℤ) + 1)).natAbs
      have hm2 : m ^ 2 = c ^ 2 * (4 * r₁ ^ 2 - 3) := by
        have hZ : (m : ℤ) ^ 2 = (c : ℤ) ^ 2 * (4 * (r₁ : ℤ) ^ 2 - 3) := by
          dsimp only [m]; rw [Int.natCast_natAbs, sq_abs]; exact hdisc
        have h3le : 3 ≤ 4 * r₁ ^ 2 := by nlinarith only [hr1_2]
        zify [h3le]; exact hZ
      have hc_dvd_m : c ∣ m :=
        (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨4 * r₁ ^ 2 - 3, hm2⟩
      obtain ⟨s, hs⟩ := hc_dvd_m
      have hs2 : s ^ 2 = 4 * r₁ ^ 2 - 3 := by
        have h1 : c ^ 2 * s ^ 2 = c ^ 2 * (4 * r₁ ^ 2 - 3) := by rw [← mul_pow, ← hs]; exact hm2
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < c ^ 2) h1
      have hlo : (2 * r₁ - 1) ^ 2 < s ^ 2 := by
        have h1 : (2 * r₁ - 1) ^ 2 + 4 * r₁ = 4 * r₁ ^ 2 + 1 := by zify [show 1 ≤ 2 * r₁ by omega]; ring
        omega
      have hhi : s ^ 2 < (2 * r₁) ^ 2 := by
        have : (2 * r₁) ^ 2 = 4 * r₁ ^ 2 := by ring
        omega
      have hs_gt : 2 * r₁ - 1 < s := by
        by_contra hle
        have := Nat.pow_le_pow_left (by omega : s ≤ 2 * r₁ - 1) 2
        omega
      have hs_lt : s < 2 * r₁ := by
        by_contra hle
        have := Nat.pow_le_pow_left (by omega : 2 * r₁ ≤ s) 2
        omega
      omega
    have hbd : r₁ ^ 2 ≤ (c ^ 2 + 2 * a₁ * c) * r₁ + (c ^ 2 + a₁ * c + a₁ ^ 2) := by
      have hge1 : (1 : ℤ) ≤ |(a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2| := by
        have hneZ : (a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 ≠ 0 := by
          intro h0; apply hne
          have : (a₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 := by linarith only [h0]
          exact_mod_cast this
        exact Int.one_le_abs hneZ
      have hZ : (r₁ : ℤ) ^ 2 ≤ ((c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
          ((c : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by
        have h1 : (r₁ : ℤ) ^ 2 ≤ |((a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2) * (r₁ : ℤ) ^ 2| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (r₁ : ℤ))]
          have := mul_le_mul_of_nonneg_right hge1 (sq_nonneg (r₁ : ℤ))
          linarith only [this]
        rw [hmain] at h1
        have h2 : |((c : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
            ((c : ℤ) ^ 2 - (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2)| ≤
            ((c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
            ((c : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by
          rw [abs_le]
          have ht1 : 0 ≤ (c : ℤ) ^ 2 * (r₁ : ℤ) := by positivity
          have ht2 : 0 ≤ 2 * (a₁ : ℤ) * (c : ℤ) * (r₁ : ℤ) := by positivity
          have ht3 : 0 ≤ (c : ℤ) ^ 2 := sq_nonneg _
          have ht4 : 0 ≤ (a₁ : ℤ) * (c : ℤ) := by positivity
          have ht5 : 0 ≤ (a₁ : ℤ) ^ 2 := sq_nonneg _
          constructor <;> linarith only [ht1, ht2, ht3, ht4, ht5]
        exact le_trans h1 h2
      exact_mod_cast hZ
    exact ⟨hne, hbd⟩
  · have hr2z : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
    have hq_cancel : (b : ℤ) * (r₁ : ℤ) ^ 2 =
        (c : ℤ) ^ 2 * (q : ℤ) + (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((c : ℤ) ^ 2 * (q : ℤ) + (c : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    have hmain : ((a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 =
        ((c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
        ((c : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      have : (c : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) = (c : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((c : ℤ) ^ 2 * ·) ha1z.symm
      linarith
    have hrhs_pos : 0 < ((c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
        ((c : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by positivity
    have hpos : 0 < (a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 := by
      by_contra hle; have hle' : (a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2 ≤ 0 := not_lt.mp hle
      have : ((a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle' (sq_nonneg _)
      linarith only [hmain, hrhs_pos, this]
    have hne : a₁ * b ≠ c ^ 2 := by
      intro heq
      have : (a₁ : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast heq
      omega
    have hbd : r₁ ^ 2 ≤ (c ^ 2 + 2 * a₁ * c) * r₁ + (c ^ 2 + a₁ * c + a₁ ^ 2) := by
      have hZ : (r₁ : ℤ) ^ 2 ≤ ((c : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (c : ℤ)) * (r₁ : ℤ) +
          ((c : ℤ) ^ 2 + (a₁ : ℤ) * (c : ℤ) + (a₁ : ℤ) ^ 2) := by
        have h1 : (1 : ℤ) * (r₁ : ℤ) ^ 2 ≤ ((a₁ : ℤ) * (b : ℤ) - (c : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
        linarith only [h1, hmain]
      exact_mod_cast hZ
    exact ⟨hne, hbd⟩

/-- **[Non-Square Discriminant Rigidity]**:
For `r₁^2 + r₁ + 1 = a₁ * q`, `a^2 + a + 1 = c_a * r₁^2`, `r₂^2 + r₂ + 1 = b * q * a^2`, and
`(r₁ + r₂ + 1 = t * q ∨ r₂ = t * q + r₁)` (`1 ≤ a, 1 ≤ r₁, 1 ≤ t`), handles BOTH
`a₁ * b * c_a ≠ t^2` (generic non-cancellation bound) AND `a₁ * b * c_a = t^2` (resonance branch,
where `t < 2 * a₁`, `t^2 < c_a * (2 * a₁ - t)^2`, and one of the 3 sharp explicit bounds holds). -/
theorem c2_nonsquare_disc_rigidity
    {q r₁ r₂ a a₁ b c_a t : ℕ} (hq_pos : 0 < q) (ha : 1 ≤ a) (hr1 : 1 ≤ r₁) (ht1 : 1 ≤ t)
    (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q) (hca : a ^ 2 + a + 1 = c_a * r₁ ^ 2)
    (hb : r₂ ^ 2 + r₂ + 1 = b * q * a ^ 2)
    (hsign : r₁ + r₂ + 1 = t * q ∨ r₂ = t * q + r₁) :
    (r₁ ^ 2 ≤ a₁ * b * (a + 1) + (t ^ 2 + 2 * a₁ * t) * r₁ + (t ^ 2 + a₁ * t + a₁ ^ 2)) ∨
    (a₁ * b * c_a = t ^ 2 ∧ r₁ + r₂ + 1 = t * q ∧ t < 2 * a₁ ∧ t ^ 2 < c_a * (2 * a₁ - t) ^ 2 ∧
      (t * r₁ < 10 * a₁ ∨ (r₁ < 6 * t ∧ a₁ < t) ∨ (r₁ ^ 2 < 11 * c_a * t ^ 4 ∧ a₁ < t))) := by
  have hca3 : 3 ≤ c_a := phi3_eq_mul_sq_ge_three ha hr1 hca
  have ha1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (a₁ : ℤ) * (q : ℤ) := by exact_mod_cast ha1
  have hcaz : (a : ℤ) ^ 2 + (a : ℤ) + 1 = (c_a : ℤ) * (r₁ : ℤ) ^ 2 := by exact_mod_cast hca
  have hbz : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 = (b : ℤ) * (q : ℤ) * (a : ℤ) ^ 2 := by exact_mod_cast hb
  have hqz : (q : ℤ) ≠ 0 := by omega
  rcases hsign with hp_s | hm_s
  · have hr2z : (r₂ : ℤ) = (t : ℤ) * (q : ℤ) - (r₁ : ℤ) - 1 := by
      have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (t : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
      linarith
    have hq_cancel : (b : ℤ) * (a : ℤ) ^ 2 =
        (t : ℤ) ^ 2 * (q : ℤ) - (t : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((t : ℤ) ^ 2 * (q : ℤ) - (t : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    have hmain : ((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 =
        (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) + ((t : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
        ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      have h1 : (t : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) =
          (t : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((t : ℤ) ^ 2 * ·) ha1z.symm
      have h2 : (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) ^ 2 + (a : ℤ) + 1) =
          (a₁ : ℤ) * (b : ℤ) * ((c_a : ℤ) * (r₁ : ℤ) ^ 2) :=
        congrArg ((a₁ : ℤ) * (b : ℤ) * ·) hcaz
      linarith
    by_cases hres : a₁ * b * c_a = t ^ 2
    · right
      have hresz : (a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) = (t : ℤ) ^ 2 := by exact_mod_cast hres
      have hrhs0 : (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
          ((t : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
          ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) = 0 := by
        rw [hresz, sub_self, zero_mul] at hmain; exact hmain.symm
      set Xr : ℤ := 2 * (c_a : ℤ) * (t : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ))
      set Yc : ℤ := 2 * (c_a : ℤ) * ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) + (t : ℤ) ^ 2
      have hlin : (t : ℤ) ^ 2 * (2 * (a : ℤ) + 1) = Xr * (r₁ : ℤ) - Yc := by
        have hmul := congrArg (2 * (c_a : ℤ) * ·) hrhs0
        have hsub : 2 * (c_a : ℤ) * ((a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1)) =
            2 * ((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ)) * ((a : ℤ) + 1) := by ring
        rw [hresz] at hsub
        dsimp only [Xr, Yc]; linarith
      have hquad_pos : 0 < (t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2 := by
        have ht2 : (0 : ℤ) < (t : ℤ) ^ 2 := by positivity
        have hid : 4 * ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) =
            (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 + 3 * (t : ℤ) ^ 2 := by ring
        nlinarith only [hid, ht2, sq_nonneg (2 * (a₁ : ℤ) - (t : ℤ))]
      have hYc_ge : (t : ℤ) ^ 2 < Yc := by
        have : 0 < 2 * (c_a : ℤ) * ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) :=
          mul_pos (by positivity) hquad_pos
        dsimp only [Yc]; linarith only [this]
      have hLHS_pos : 0 < (t : ℤ) ^ 2 * (2 * (a : ℤ) + 1) := by positivity
      have hXr_pos : 0 < Xr := by
        by_contra hle; have hle' : Xr ≤ 0 := not_lt.mp hle
        have : Xr * (r₁ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (by positivity)
        have : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
        linarith only [hlin, hLHS_pos, hYc_ge, this, ‹Xr * (r₁ : ℤ) ≤ 0›]
      have ht_lt_2a1 : t < 2 * a₁ := by
        by_contra hle
        have hleZ : 2 * (a₁ : ℤ) - (t : ℤ) ≤ 0 := by omega
        have : Xr ≤ 0 := by
          dsimp only [Xr]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hleZ
        linarith only [hXr_pos, this]
      have h2a_sq : (2 * (a : ℤ) + 1) ^ 2 + 3 = 4 * (c_a : ℤ) * (r₁ : ℤ) ^ 2 := by
        linarith only [hcaz]
      have hsq_id1 : 4 * (c_a : ℤ) * (t : ℤ) ^ 2 *
          ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 =
          2 * Xr * Yc * (r₁ : ℤ) - Yc ^ 2 - 3 * (t : ℤ) ^ 4 := by
        have hsq := congrArg (· ^ 2) hlin
        have h1 : ((t : ℤ) ^ 2 * (2 * (a : ℤ) + 1)) ^ 2 =
            (t : ℤ) ^ 4 * (4 * (c_a : ℤ) * (r₁ : ℤ) ^ 2 - 3) := by
          calc ((t : ℤ) ^ 2 * (2 * (a : ℤ) + 1)) ^ 2 = (t : ℤ) ^ 4 * (2 * (a : ℤ) + 1) ^ 2 := by ring
            _ = (t : ℤ) ^ 4 * (4 * (c_a : ℤ) * (r₁ : ℤ) ^ 2 - 3) := by rw [show (2 * (a : ℤ) + 1) ^ 2 = 4 * (c_a : ℤ) * (r₁ : ℤ) ^ 2 - 3 by linarith only [h2a_sq]]
        have h2 : Xr ^ 2 - 4 * (c_a : ℤ) * (t : ℤ) ^ 4 =
            4 * (c_a : ℤ) * (t : ℤ) ^ 2 *
              ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) := by
          dsimp only [Xr]; ring
        have h3 : (Xr * (r₁ : ℤ) - Yc) ^ 2 = Xr ^ 2 * (r₁ : ℤ) ^ 2 - 2 * Xr * Yc * (r₁ : ℤ) + Yc ^ 2 := by ring
        rw [h1, h3] at hsq
        have h4 : (Xr ^ 2 - 4 * (c_a : ℤ) * (t : ℤ) ^ 4) * (r₁ : ℤ) ^ 2 =
            2 * Xr * Yc * (r₁ : ℤ) - Yc ^ 2 - 3 * (t : ℤ) ^ 4 := by linarith only [hsq]
        rw [h2] at h4; exact h4
      have hsq_pos : 0 < 2 * Xr * Yc * (r₁ : ℤ) - Yc ^ 2 - 3 * (t : ℤ) ^ 4 := by
        have h1 : 2 * Xr * Yc * (r₁ : ℤ) - Yc ^ 2 =
            Yc * (2 * ((t : ℤ) ^ 2 * (2 * (a : ℤ) + 1)) + Yc) := by
          have : Xr * (r₁ : ℤ) = (t : ℤ) ^ 2 * (2 * (a : ℤ) + 1) + Yc := by linarith only [hlin]
          rw [show 2 * Xr * Yc * (r₁ : ℤ) - Yc ^ 2 = Yc * (2 * (Xr * (r₁ : ℤ)) - Yc) by ring, this]
          ring
        have h2 : 3 * (t : ℤ) ^ 2 ≤ (t : ℤ) ^ 2 * (2 * (a : ℤ) + 1) := by
          have : (3 : ℤ) ≤ 2 * (a : ℤ) + 1 := by omega
          have := mul_le_mul_of_nonneg_left this (sq_nonneg (t : ℤ))
          linarith only [this]
        have h3 : 7 * (t : ℤ) ^ 2 ≤ 2 * ((t : ℤ) ^ 2 * (2 * (a : ℤ) + 1)) + Yc := by
          linarith only [h2, hYc_ge]
        have h4 : 7 * (t : ℤ) ^ 4 < Yc * (2 * ((t : ℤ) ^ 2 * (2 * (a : ℤ) + 1)) + Yc) := by
          have h5 := mul_lt_mul_of_pos_right hYc_ge (by positivity : (0 : ℤ) < 7 * (t : ℤ) ^ 2)
          have h6 := mul_le_mul_of_nonneg_left h3 (by linarith only [hYc_ge, sq_nonneg (t : ℤ)] : 0 ≤ Yc)
          linarith only [h5, h6]
        have ht4 : (0 : ℤ) < (t : ℤ) ^ 4 := by positivity
        linarith only [h1, h4, ht4]
      have hdisc_pos : 0 < (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2 := by
        by_contra hle; have hle' : (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2 ≤ 0 := not_lt.mp hle
        have hfac : 0 ≤ 4 * (c_a : ℤ) * (t : ℤ) ^ 2 := by positivity
        have hle0 : 4 * (c_a : ℤ) * (t : ℤ) ^ 2 *
            ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac hle') (sq_nonneg _)
        linarith only [hsq_id1, hsq_pos, hle0]
      have hdisc_nat : t ^ 2 < c_a * (2 * a₁ - t) ^ 2 := by
        have hsub : ((2 * a₁ - t : ℕ) : ℤ) = 2 * (a₁ : ℤ) - (t : ℤ) := by omega
        have hZ : (t : ℤ) ^ 2 < (c_a : ℤ) * ((2 * a₁ - t : ℕ) : ℤ) ^ 2 := by
          rw [hsub]; linarith only [hdisc_pos]
        exact_mod_cast hZ
      have hkey : (t : ℤ) * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ) <
          (2 * (a₁ : ℤ) - (t : ℤ)) * Yc := by
        have hlt : 4 * (c_a : ℤ) * (t : ℤ) ^ 2 *
            ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 <
            2 * Xr * Yc * (r₁ : ℤ) := by
          have : 0 < Yc ^ 2 + 3 * (t : ℤ) ^ 4 := by positivity
          linarith only [hsq_id1, this]
        have hfac : 0 < 4 * (c_a : ℤ) * (t : ℤ) * (r₁ : ℤ) := by positivity
        have hmul : (4 * (c_a : ℤ) * (t : ℤ) * (r₁ : ℤ)) *
            ((t : ℤ) * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ)) <
            (4 * (c_a : ℤ) * (t : ℤ) * (r₁ : ℤ)) * ((2 * (a₁ : ℤ) - (t : ℤ)) * Yc) := by
          have hL : (4 * (c_a : ℤ) * (t : ℤ) * (r₁ : ℤ)) *
              ((t : ℤ) * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ)) =
              4 * (c_a : ℤ) * (t : ℤ) ^ 2 *
                ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 := by ring
          have hR : (4 * (c_a : ℤ) * (t : ℤ) * (r₁ : ℤ)) * ((2 * (a₁ : ℤ) - (t : ℤ)) * Yc) =
              2 * Xr * Yc * (r₁ : ℤ) := by dsimp only [Xr]; ring
          rw [hL, hR]; exact hlt
        exact lt_of_mul_lt_mul_left hmul (le_of_lt hfac)
      refine ⟨hres, hp_s, ht_lt_2a1, hdisc_nat, ?_⟩
      by_cases hbig : 2 * (t : ℤ) ^ 2 ≤ (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2
      · have hhalf : (t : ℤ) * (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) * (r₁ : ℤ) < 2 * Yc := by
          have h1 : (t : ℤ) * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2) * (r₁ : ℤ) ≤
              2 * ((t : ℤ) * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) * (r₁ : ℤ)) := by
            have h2 : (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 ≤
                2 * ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2) := by linarith only [hbig]
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (t : ℤ))
            have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℤ) ≤ (r₁ : ℤ))
            linarith only [h4]
          have h2 : (2 * (a₁ : ℤ) - (t : ℤ)) *
              ((t : ℤ) * (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) * (r₁ : ℤ)) <
              (2 * (a₁ : ℤ) - (t : ℤ)) * (2 * Yc) := by linarith only [h1, hkey]
          exact lt_of_mul_lt_mul_left h2 (by omega : (0 : ℤ) ≤ 2 * (a₁ : ℤ) - (t : ℤ))
        by_cases hta : t ≤ a₁
        · left
          have hquad_le : (t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2 ≤
              (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 := by
            have : (t : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast hta
            nlinarith only [this]
          have h2Yc : 2 * Yc ≤ 5 * (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : (0 : ℤ) ≤ 4 * (c_a : ℤ))
            dsimp only [Yc]; linarith only [h1, hbig]
          have htr1 : (t : ℤ) * (r₁ : ℤ) < 5 * (2 * (a₁ : ℤ) - (t : ℤ)) := by
            have hfac : 0 < (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) :=
              mul_pos (by positivity) (by omega)
            have hmul : ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ))) * ((t : ℤ) * (r₁ : ℤ)) <
                ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ))) * (5 * (2 * (a₁ : ℤ) - (t : ℤ))) := by
              linarith only [hhalf, h2Yc]
            exact lt_of_mul_lt_mul_left hmul (le_of_lt hfac)
          have hZ : (t : ℤ) * (r₁ : ℤ) < 10 * (a₁ : ℤ) := by omega
          exact_mod_cast hZ
        · right; left
          have hat : a₁ < t := by omega
          have hquad_le : (t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2 ≤ (t : ℤ) ^ 2 := by
            have : (a₁ : ℤ) ≤ (t : ℤ) := by exact_mod_cast le_of_lt hat
            nlinarith only [this, (by positivity : (0 : ℤ) ≤ (a₁ : ℤ))]
          have h2Yc : 2 * Yc ≤ 6 * (c_a : ℤ) * (t : ℤ) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : (0 : ℤ) ≤ 4 * (c_a : ℤ))
            have h2 : 2 * (t : ℤ) ^ 2 ≤ 2 * (c_a : ℤ) * (t : ℤ) ^ 2 := by
              have : (1 : ℤ) ≤ (c_a : ℤ) := by omega
              have := mul_le_mul_of_nonneg_right this (sq_nonneg (t : ℤ))
              linarith only [this]
            dsimp only [Yc]; linarith only [h1, h2]
          have hr1_lt : (2 * (a₁ : ℤ) - (t : ℤ)) * (r₁ : ℤ) < 6 * (t : ℤ) := by
            have hfac : 0 < (c_a : ℤ) * (t : ℤ) := by positivity
            have hmul : ((c_a : ℤ) * (t : ℤ)) * ((2 * (a₁ : ℤ) - (t : ℤ)) * (r₁ : ℤ)) <
                ((c_a : ℤ) * (t : ℤ)) * (6 * (t : ℤ)) := by linarith only [hhalf, h2Yc]
            exact lt_of_mul_lt_mul_left hmul (le_of_lt hfac)
          have hr1_6t : (r₁ : ℤ) < 6 * (t : ℤ) := by
            have : (1 : ℤ) ≤ 2 * (a₁ : ℤ) - (t : ℤ) := by omega
            have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ (r₁ : ℤ))
            linarith only [this, hr1_lt]
          exact ⟨by exact_mod_cast hr1_6t, hat⟩
      · right; right
        have hbig' : (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 < 2 * (t : ℤ) ^ 2 := not_le.mp hbig
        have hat : a₁ < t := by
          have h3sq : 3 * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 < 2 * (t : ℤ) ^ 2 := by
            have h3 : (3 : ℤ) ≤ (c_a : ℤ) := by exact_mod_cast hca3
            have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (2 * (a₁ : ℤ) - (t : ℤ)))
            linarith only [this, hbig']
          have hsq : (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 < (t : ℤ) ^ 2 := by
            have : 0 ≤ (t : ℤ) ^ 2 := sq_nonneg _
            linarith only [h3sq, this]
          have : 2 * (a₁ : ℤ) - (t : ℤ) < (t : ℤ) := by
            nlinarith only [hsq, (by omega : (0 : ℤ) < 2 * (a₁ : ℤ) - (t : ℤ)), (by omega : (0 : ℤ) < (t : ℤ))]
          omega
        have hquad_le : (t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2 ≤ (t : ℤ) ^ 2 := by
          have : (a₁ : ℤ) ≤ (t : ℤ) := by exact_mod_cast le_of_lt hat
          nlinarith only [this, (by positivity : (0 : ℤ) ≤ (a₁ : ℤ))]
        have h3Yc : 3 * Yc ≤ 7 * (c_a : ℤ) * (t : ℤ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : (0 : ℤ) ≤ 6 * (c_a : ℤ))
          have h2 : 3 * (t : ℤ) ^ 2 ≤ (c_a : ℤ) * (t : ℤ) ^ 2 := by
            have : (3 : ℤ) ≤ (c_a : ℤ) := by exact_mod_cast hca3
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          dsimp only [Yc]; linarith only [h1, h2]
        have htr1 : (t : ℤ) * (r₁ : ℤ) < (2 * (a₁ : ℤ) - (t : ℤ)) * Yc := by
          have h1 : (1 : ℤ) ≤ (c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2 - (t : ℤ) ^ 2 := by omega
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ (t : ℤ))
          have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℤ) ≤ (r₁ : ℤ))
          linarith only [h3, hkey]
        have hYc_pos : 0 < Yc := by linarith only [hYc_ge, (by positivity : (0 : ℤ) < (t : ℤ) ^ 2)]
        have hsq1 : (3 * (t : ℤ) * (r₁ : ℤ)) ^ 2 < ((2 * (a₁ : ℤ) - (t : ℤ)) * (3 * Yc)) ^ 2 := by
          have hlt3 : 3 * (t : ℤ) * (r₁ : ℤ) < (2 * (a₁ : ℤ) - (t : ℤ)) * (3 * Yc) := by
            linarith only [htr1]
          exact pow_lt_pow_left₀ hlt3 (by positivity) (by decide)
        have hmul : (9 * (c_a : ℤ) * (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 <
            (9 * (c_a : ℤ) * (t : ℤ) ^ 2) * (11 * (c_a : ℤ) * (t : ℤ) ^ 4) := by
          have hYc2 : (3 * Yc) ^ 2 ≤ (7 * (c_a : ℤ) * (t : ℤ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3Yc 2
          calc (9 * (c_a : ℤ) * (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2
              = (c_a : ℤ) * (3 * (t : ℤ) * (r₁ : ℤ)) ^ 2 := by ring
            _ < (c_a : ℤ) * ((2 * (a₁ : ℤ) - (t : ℤ)) * (3 * Yc)) ^ 2 :=
                mul_lt_mul_of_pos_left hsq1 (by positivity)
            _ = ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2) * (3 * Yc) ^ 2 := by ring
            _ ≤ ((c_a : ℤ) * (2 * (a₁ : ℤ) - (t : ℤ)) ^ 2) * (7 * (c_a : ℤ) * (t : ℤ) ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hYc2 (by positivity)
            _ < (2 * (t : ℤ) ^ 2) * (7 * (c_a : ℤ) * (t : ℤ) ^ 2) ^ 2 :=
                mul_lt_mul_of_pos_right hbig' (by positivity)
            _ = 98 * (c_a : ℤ) ^ 2 * (t : ℤ) ^ 6 := by ring
            _ < 99 * (c_a : ℤ) ^ 2 * (t : ℤ) ^ 6 := by
                have : 0 < (c_a : ℤ) ^ 2 * (t : ℤ) ^ 6 := by positivity
                linarith only [this]
            _ = (9 * (c_a : ℤ) * (t : ℤ) ^ 2) * (11 * (c_a : ℤ) * (t : ℤ) ^ 4) := by ring
        have hr1_Z : (r₁ : ℤ) ^ 2 < 11 * (c_a : ℤ) * (t : ℤ) ^ 4 :=
          lt_of_mul_lt_mul_left hmul (by positivity)
        exact ⟨by exact_mod_cast hr1_Z, hat⟩
    · left
      have hge1 : (1 : ℤ) ≤ |(a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2| := by
        have hneZ : (a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2 ≠ 0 := by
          intro h0; apply hres
          have : (a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) = (t : ℤ) ^ 2 := by linarith only [h0]
          exact_mod_cast this
        exact Int.one_le_abs hneZ
      have hZ : (r₁ : ℤ) ^ 2 ≤ (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
          ((t : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
          ((t : ℤ) ^ 2 + (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by
        have h1 : (r₁ : ℤ) ^ 2 ≤
            |((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (r₁ : ℤ))]
          have := mul_le_mul_of_nonneg_right hge1 (sq_nonneg (r₁ : ℤ))
          linarith only [this]
        rw [hmain] at h1
        have h2 : |(a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
            ((t : ℤ) ^ 2 - 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
            ((t : ℤ) ^ 2 - (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2)| ≤
            (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
            ((t : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
            ((t : ℤ) ^ 2 + (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by
          rw [abs_le]
          have ht0 : 0 ≤ (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) := by positivity
          have ht1' : 0 ≤ (t : ℤ) ^ 2 * (r₁ : ℤ) := by positivity
          have ht2 : 0 ≤ 2 * (a₁ : ℤ) * (t : ℤ) * (r₁ : ℤ) := by positivity
          have ht3 : 0 ≤ (t : ℤ) ^ 2 := sq_nonneg _
          have ht4 : 0 ≤ (a₁ : ℤ) * (t : ℤ) := by positivity
          have ht5 : 0 ≤ (a₁ : ℤ) ^ 2 := sq_nonneg _
          constructor <;> linarith only [ht0, ht1', ht2, ht3, ht4, ht5]
        exact le_trans h1 h2
      exact_mod_cast hZ
  · left
    have hr2z : (r₂ : ℤ) = (t : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
    have hq_cancel : (b : ℤ) * (a : ℤ) ^ 2 =
        (t : ℤ) ^ 2 * (q : ℤ) + (t : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ) := by
      refine mul_left_cancel₀ hqz ?_
      have h1 : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 =
          (q : ℤ) * ((t : ℤ) ^ 2 * (q : ℤ) + (t : ℤ) * (2 * (r₁ : ℤ) + 1) + (a₁ : ℤ)) +
          ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 - (a₁ : ℤ) * (q : ℤ)) := by rw [hr2z]; ring
      rw [hbz, ha1z, sub_self, add_zero] at h1
      linarith only [h1]
    have hmain : ((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 =
        (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) + ((t : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
        ((t : ℤ) ^ 2 + (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by
      have hmul := congrArg ((a₁ : ℤ) * ·) hq_cancel
      have h1 : (t : ℤ) ^ 2 * ((a₁ : ℤ) * (q : ℤ)) =
          (t : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
        congrArg ((t : ℤ) ^ 2 * ·) ha1z.symm
      have h2 : (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) ^ 2 + (a : ℤ) + 1) =
          (a₁ : ℤ) * (b : ℤ) * ((c_a : ℤ) * (r₁ : ℤ) ^ 2) :=
        congrArg ((a₁ : ℤ) * (b : ℤ) * ·) hcaz
      linarith
    have hrhs_pos : 0 < (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
        ((t : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
        ((t : ℤ) ^ 2 + (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by positivity
    have hpos : 0 < (a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2 := by
      by_contra hle; have hle' : (a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2 ≤ 0 := not_lt.mp hle
      have : ((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle' (sq_nonneg _)
      linarith only [hmain, hrhs_pos, this]
    have hZ : (r₁ : ℤ) ^ 2 ≤ (a₁ : ℤ) * (b : ℤ) * ((a : ℤ) + 1) +
        ((t : ℤ) ^ 2 + 2 * (a₁ : ℤ) * (t : ℤ)) * (r₁ : ℤ) +
        ((t : ℤ) ^ 2 + (a₁ : ℤ) * (t : ℤ) + (a₁ : ℤ) ^ 2) := by
      have h1 : (1 : ℤ) * (r₁ : ℤ) ^ 2 ≤
          ((a₁ : ℤ) * (b : ℤ) * (c_a : ℤ) - (t : ℤ) ^ 2) * (r₁ : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
      linarith only [h1, hmain]
    exact_mod_cast hZ

/-! ### Block 4 — Sign-Invariant Positive-Definite Modular Resultants (`Key #3`, `NTR`, `Res6`, `Res5`, `Res4`) -/

private theorem key3_plus_poly_upper {B₁ t k : ℤ} (hB1 : 1 ≤ B₁) (ht : 1 ≤ t) (hk : 3 ≤ k) :
    let U : ℤ := B₁ * (t + 1)
    let v : ℤ := -(B₁ * t * (k + 1) + 1)
    9 * (v ^ 2 + U * v + (k + 1) * U ^ 2) ≤ 31 * B₁ ^ 2 * t ^ 2 * k ^ 2 := by
  intro U v
  have hexp : v ^ 2 + U * v + (k + 1) * U ^ 2 =
      B₁ ^ 2 * k ^ 2 * t ^ 2 + 2 * B₁ ^ 2 * k * t ^ 2 + B₁ ^ 2 * k * t + B₁ ^ 2 * k +
      B₁ ^ 2 * t ^ 2 + B₁ ^ 2 * t + B₁ ^ 2 + 2 * B₁ * k * t + B₁ * t + (1 - B₁) := by
    dsimp only [U, v]; ring
  rw [hexp]; clear U v hexp
  have hB2_nn : 0 ≤ B₁ ^ 2 := sq_nonneg B₁
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hk2_nn : 0 ≤ k ^ 2 := sq_nonneg k
  have hB1_le : B₁ ≤ B₁ ^ 2 := by nlinarith only [hB1]
  have ht1_le : t ≤ t ^ 2 := by nlinarith only [ht]
  have hB0_le : 1 ≤ B₁ ^ 2 := by nlinarith only [hB1]
  have ht0_le : 1 ≤ t ^ 2 := by nlinarith only [ht]
  have hk1_le : 3 * k ≤ k ^ 2 := by nlinarith only [hk]
  have hk0_le : 9 ≤ k ^ 2 := by nlinarith only [hk]
  have h_1 : 3 * (B₁ ^ 2 * k * t ^ 2) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk1_le (mul_nonneg hB2_nn ht2_nn); linarith only [this]
  have h_2 : 3 * (B₁ ^ 2 * k * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht1_le (mul_nonneg hB2_nn (by omega : 0 ≤ k))
    linarith only [h1, h_1]
  have h_3 : 3 * (B₁ ^ 2 * k) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht0_le (mul_nonneg hB2_nn (by omega : 0 ≤ k))
    linarith only [h1, h_1]
  have h_4 : 9 * (B₁ ^ 2 * t ^ 2) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk0_le (mul_nonneg hB2_nn ht2_nn); linarith only [this]
  have h_5 : 9 * (B₁ ^ 2 * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht1_le hB2_nn
    linarith only [h1, h_4]
  have h_6 : 9 * B₁ ^ 2 ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht0_le hB2_nn
    linarith only [h1, h_4]
  have h_7 : 3 * (B₁ * k * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hB1_le (mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ t))
    linarith only [h1, h_2]
  have h_8 : 9 * (B₁ * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hB1_le (by omega : 0 ≤ t)
    linarith only [h1, h_5]
  linarith only [hB1, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8]

private theorem key3_minus_poly_upper {B₁ t k : ℤ} (hB1 : 1 ≤ B₁) (ht : 1 ≤ t) (hk : 3 ≤ k) :
    let U : ℤ := B₁ * t
    let v : ℤ := -(B₁ * t * (k + 1) + 1)
    9 * (v ^ 2 + U * v + (k + 1) * U ^ 2) ≤ 31 * B₁ ^ 2 * t ^ 2 * k ^ 2 := by
  intro U v
  have hexp : v ^ 2 + U * v + (k + 1) * U ^ 2 =
      B₁ ^ 2 * k ^ 2 * t ^ 2 + 2 * B₁ ^ 2 * k * t ^ 2 + B₁ ^ 2 * t ^ 2 +
      2 * B₁ * k * t + B₁ * t + 1 := by
    dsimp only [U, v]; ring
  rw [hexp]; clear U v hexp
  have hB2_nn : 0 ≤ B₁ ^ 2 := sq_nonneg B₁
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hB1_le : B₁ ≤ B₁ ^ 2 := by nlinarith only [hB1]
  have ht1_le : t ≤ t ^ 2 := by nlinarith only [ht]
  have hB0_le : 1 ≤ B₁ ^ 2 := by nlinarith only [hB1]
  have ht0_le : 1 ≤ t ^ 2 := by nlinarith only [ht]
  have hk1_le : 3 * k ≤ k ^ 2 := by nlinarith only [hk]
  have hk0_le : 9 ≤ k ^ 2 := by nlinarith only [hk]
  have h_1 : 3 * (B₁ ^ 2 * k * t ^ 2) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk1_le (mul_nonneg hB2_nn ht2_nn); linarith only [this]
  have h_2 : 9 * (B₁ ^ 2 * t ^ 2) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk0_le (mul_nonneg hB2_nn ht2_nn); linarith only [this]
  have h_3 : 3 * (B₁ * k * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul hB1_le ht1_le (by omega) hB2_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ k)
    linarith only [h2, h_1]
  have h_4 : 9 * (B₁ * t) ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul hB1_le ht1_le (by omega) hB2_nn
    linarith only [h1, h_2]
  have h_5 : 9 ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul hB0_le ht0_le (by decide) hB2_nn
    linarith only [h1, h_2]
  have h_nn : 0 ≤ B₁ ^ 2 * k ^ 2 * t ^ 2 := by positivity
  linarith only [h_1, h_2, h_3, h_4, h_5, h_nn]

/-- **[`C2-A1` Resultant (`Key #3`)]**:
From `q^2 + q + 1 = k * p`, `r₁^2 + r₁ + 1 = B₁ * q * r₂`, `q ∣ r₂^2 + r₂ + 1`, `r₁ < r₂`,
`r₁ ∣ p + 1` (`19 ≤ q`, `5 ≤ r₁`, `3 ≤ k`, `1 ≤ B₁`), BOTH twin signs yield a positive resultant
divisible by `r₁`, giving `p ^ 2 ≤ 24 * r₁ ^ 3`. -/
theorem c2_A1_resultant_key3
    {p q r₁ r₂ k B₁ : ℕ} (hq : q.Prime) (hq19 : 19 ≤ q) (hr1_5 : 5 ≤ r₁) (hr12 : r₁ < r₂)
    (hk3 : 3 ≤ k) (hB1_pos : 1 ≤ B₁)
    (hk : q ^ 2 + q + 1 = k * p) (hB1 : r₁ ^ 2 + r₁ + 1 = B₁ * q * r₂)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr1_p1 : r₁ ∣ p + 1) :
    p ^ 2 ≤ 24 * r₁ ^ 3 := by
  obtain ⟨t, ht1, hsign⟩ :=
    phi3_twin_sign_split hq hr12 ⟨B₁ * r₂, by rw [hB1]; ring⟩ hq_r2
  have hQ1 : (r₁ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (r₁ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr1_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hB1qr2 : (r₁ : ℤ) ∣ (B₁ : ℤ) * (q : ℤ) * (r₂ : ℤ) - 1 := by
    have hB1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (B₁ : ℤ) * (q : ℤ) * (r₂ : ℤ) := by exact_mod_cast hB1
    refine ⟨(r₁ : ℤ) + 1, ?_⟩; linarith
  have h9r1 : 9 * r₁ ≤ 31 * B₁ ^ 2 * t ^ 2 * k ^ 2 := by
    suffices hZ : 9 * (r₁ : ℤ) ≤ 31 * (B₁ : ℤ) ^ 2 * (t : ℤ) ^ 2 * (k : ℤ) ^ 2 by exact_mod_cast hZ
    rcases hsign with hp_s | hm_s
    · have hQ2 : (r₁ : ℤ) ∣ (B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - (B₁ : ℤ) * (q : ℤ) - 1 := by
        have hr2z : (r₂ : ℤ) = (t : ℤ) * (q : ℤ) - 1 - (r₁ : ℤ) := by
          have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (t : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
          linarith
        have hid : (B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - (B₁ : ℤ) * (q : ℤ) - 1 =
            ((B₁ : ℤ) * (q : ℤ) * (r₂ : ℤ) - 1) + (r₁ : ℤ) * ((B₁ : ℤ) * (q : ℤ)) := by
          rw [hr2z]; ring
        rw [hid]; exact dvd_add hB1qr2 (dvd_mul_right _ _)
      set U : ℤ := (B₁ : ℤ) * ((t : ℤ) + 1)
      set v : ℤ := -((B₁ : ℤ) * (t : ℤ) * ((k : ℤ) + 1) + 1)
      set Res : ℤ := v ^ 2 + U * v + ((k : ℤ) + 1) * U ^ 2
      have hL : (r₁ : ℤ) ∣ v - U * (q : ℤ) := by
        have hid : v - U * (q : ℤ) =
            ((B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - (B₁ : ℤ) * (q : ℤ) - 1) -
            (B₁ : ℤ) * (t : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
          dsimp only [U, v]; ring
        rw [hid]; exact dvd_sub hQ2 (dvd_mul_of_dvd_right hQ1 _)
      have hRes_dvd : (r₁ : ℤ) ∣ Res := by
        have hid : Res = U ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
            (v - U * (q : ℤ)) * (v + U * (q : ℤ) + U) := by dsimp only [Res]; ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
      have hRes_pos : 0 < Res := by
        have h4 : 4 * Res = (2 * v + U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by
          dsimp only [Res]; ring
        have hU_pos : 0 < U := by dsimp only [U]; positivity
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
        have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
        nlinarith only [h4, sq_nonneg (2 * v + U), mul_pos hk_pos hU2]
      have hle := Int.le_of_dvd hRes_pos hRes_dvd
      have hup := key3_plus_poly_upper (B₁ := (B₁ : ℤ)) (t := (t : ℤ)) (k := (k : ℤ))
        (by exact_mod_cast hB1_pos) (by exact_mod_cast ht1) (by exact_mod_cast hk3)
      exact le_trans (by linarith only [hle]) hup
    · have hQ2 : (r₁ : ℤ) ∣ (B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - 1 := by
        have hr2z : (r₂ : ℤ) = (t : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
        have hid : (B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - 1 =
            ((B₁ : ℤ) * (q : ℤ) * (r₂ : ℤ) - 1) - (r₁ : ℤ) * ((B₁ : ℤ) * (q : ℤ)) := by
          rw [hr2z]; ring
        rw [hid]; exact dvd_sub hB1qr2 (dvd_mul_right _ _)
      set U : ℤ := (B₁ : ℤ) * (t : ℤ)
      set v : ℤ := -((B₁ : ℤ) * (t : ℤ) * ((k : ℤ) + 1) + 1)
      set Res : ℤ := v ^ 2 + U * v + ((k : ℤ) + 1) * U ^ 2
      have hL : (r₁ : ℤ) ∣ v - U * (q : ℤ) := by
        have hid : v - U * (q : ℤ) =
            ((B₁ : ℤ) * (t : ℤ) * (q : ℤ) ^ 2 - 1) -
            (B₁ : ℤ) * (t : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
          dsimp only [U, v]; ring
        rw [hid]; exact dvd_sub hQ2 (dvd_mul_of_dvd_right hQ1 _)
      have hRes_dvd : (r₁ : ℤ) ∣ Res := by
        have hid : Res = U ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
            (v - U * (q : ℤ)) * (v + U * (q : ℤ) + U) := by dsimp only [Res]; ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
      have hRes_pos : 0 < Res := by
        have h4 : 4 * Res = (2 * v + U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by
          dsimp only [Res]; ring
        have hU_pos : 0 < U := by dsimp only [U]; positivity
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
        have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
        nlinarith only [h4, sq_nonneg (2 * v + U), mul_pos hk_pos hU2]
      have hle := Int.le_of_dvd hRes_pos hRes_dvd
      have hup := key3_minus_poly_upper (B₁ := (B₁ : ℤ)) (t := (t : ℤ)) (k := (k : ℤ))
        (by exact_mod_cast hB1_pos) (by exact_mod_cast ht1) (by exact_mod_cast hk3)
      exact le_trans (by linarith only [hle]) hup
  have htq_le : t * q ≤ 2 * r₂ := by rcases hsign with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  have hB1tq2 : B₁ * t * q ^ 2 ≤ 2 * (r₁ ^ 2 + r₁ + 1) := by
    have hmul : r₂ * (B₁ * t * q ^ 2) ≤ r₂ * (2 * (r₁ ^ 2 + r₁ + 1)) := by
      calc r₂ * (B₁ * t * q ^ 2) = (B₁ * q * r₂) * (t * q) := by ring
        _ = (r₁ ^ 2 + r₁ + 1) * (t * q) := by rw [← hB1]
        _ ≤ (r₁ ^ 2 + r₁ + 1) * (2 * r₂) := Nat.mul_le_mul_left _ htq_le
        _ = r₂ * (2 * (r₁ ^ 2 + r₁ + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hr2_pos
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hr1_25 : 25 * (r₁ ^ 2 + r₁ + 1) ≤ 31 * r₁ ^ 2 := by nlinarith only [hr1_5]
  have hchain : (361 * 25) * (B₁ * t * k * p) ≤ (381 * 2 * 31) * r₁ ^ 2 := by
    calc (361 * 25) * (B₁ * t * k * p) = 25 * B₁ * t * (361 * (k * p)) := by ring
      _ ≤ 25 * B₁ * t * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
      _ = 381 * 25 * (B₁ * t * q ^ 2) := by ring
      _ ≤ 381 * 25 * (2 * (r₁ ^ 2 + r₁ + 1)) := Nat.mul_le_mul_left _ hB1tq2
      _ = 381 * 2 * (25 * (r₁ ^ 2 + r₁ + 1)) := by ring
      _ ≤ 381 * 2 * (31 * r₁ ^ 2) := Nat.mul_le_mul_left _ hr1_25
      _ = (381 * 2 * 31) * r₁ ^ 2 := by ring
  have hpow2 := Nat.pow_le_pow_left hchain 2
  have hcoef : 31 * (381 * 2 * 31) ^ 2 ≤ 24 * 9 * (361 * 25) ^ 2 := by norm_num
  have hmul : (9 * (361 * 25) ^ 2 * r₁) * p ^ 2 ≤ (9 * (361 * 25) ^ 2 * r₁) * (24 * r₁ ^ 3) := by
    calc (9 * (361 * 25) ^ 2 * r₁) * p ^ 2
        = (361 * 25) ^ 2 * p ^ 2 * (9 * r₁) := by ring
      _ ≤ (361 * 25) ^ 2 * p ^ 2 * (31 * B₁ ^ 2 * t ^ 2 * k ^ 2) := Nat.mul_le_mul_left _ h9r1
      _ = 31 * ((361 * 25) * (B₁ * t * k * p)) ^ 2 := by ring
      _ ≤ 31 * ((381 * 2 * 31) * r₁ ^ 2) ^ 2 := Nat.mul_le_mul_left _ hpow2
      _ = (31 * (381 * 2 * 31) ^ 2) * r₁ ^ 4 := by ring
      _ ≤ (24 * 9 * (361 * 25) ^ 2) * r₁ ^ 4 := Nat.mul_le_mul_right _ hcoef
      _ = (9 * (361 * 25) ^ 2 * r₁) * (24 * r₁ ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem ntr_poly_upper {c k : ℤ} (hc : 1 ≤ c) (hk : 3 ≤ k) :
    let U : ℤ := c * (c + 1)
    let v : ℤ := 1 - c ^ 2 * (k + 1)
    16 * (v ^ 2 + U * v + (k + 1) * U ^ 2) ≤ 19 * c ^ 4 * (k + 1) ^ 2 := by
  intro U v
  obtain ⟨cp, hcp⟩ : ∃ cp : ℤ, 0 ≤ cp ∧ c = cp + 1 := ⟨c - 1, by omega, by omega⟩
  obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, 0 ≤ kp ∧ k = kp + 3 := ⟨k - 3, by omega, by omega⟩
  have hdiff : 19 * c ^ 4 * (k + 1) ^ 2 - 16 * (v ^ 2 + U * v + (k + 1) * U ^ 2) =
      3 * cp ^ 4 * kp ^ 2 + 24 * cp ^ 4 * kp + 48 * cp ^ 4 +
      12 * cp ^ 3 * kp ^ 2 + 80 * cp ^ 3 * kp + 128 * cp ^ 3 +
      18 * cp ^ 2 * kp ^ 2 + 112 * cp ^ 2 * kp + 144 * cp ^ 2 +
      12 * cp * kp ^ 2 + 80 * cp * kp + 80 * cp + 3 * kp ^ 2 + 24 * kp := by
    dsimp only [U, v]; rw [hcp.2, hkp.2]; ring
  have hnn : 0 ≤ 3 * cp ^ 4 * kp ^ 2 + 24 * cp ^ 4 * kp + 48 * cp ^ 4 +
      12 * cp ^ 3 * kp ^ 2 + 80 * cp ^ 3 * kp + 128 * cp ^ 3 +
      18 * cp ^ 2 * kp ^ 2 + 112 * cp ^ 2 * kp + 144 * cp ^ 2 +
      12 * cp * kp ^ 2 + 80 * cp * kp + 80 * cp + 3 * kp ^ 2 + 24 * kp := by
    have := hcp.1; have := hkp.1; positivity
  linarith only [hdiff, hnn]

/-- **[No-Twin-Reciprocity Resultant (`NTR`)]**:
From `q^2 + q + 1 = k * p`, `q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1`, `r₂ ∣ r₁^2 + r₁ + 1`,
`r₂ ∣ p + 1` (`19 ≤ q`, `5 ≤ r₁`, `r₁ < r₂`, `3 ≤ k`), proves `r₂ ∣ Res_NTR > 0`,
`16 * Res_NTR ≤ 19 * c^4 * (k + 1)^2`, and **`p ^ 2 < 38 * r₂ ^ 3`**. -/
theorem c2_no_twin_reciprocity
    {p q r₁ r₂ k : ℕ} (hq : q.Prime) (hq19 : 19 ≤ q) (_hr1_5 : 5 ≤ r₁) (hr12 : r₁ < r₂)
    (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr2_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    p ^ 2 < 38 * r₂ ^ 3 := by
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split hq hr12 hq_r1 hq_r2
  have hQ1 : (r₂ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (r₂ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr2_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hQ2 : (r₂ : ℤ) ∣ (c : ℤ) ^ 2 * (q : ℤ) ^ 2 - (c : ℤ) * (q : ℤ) + 1 := by
    have hr2_r1z : (r₂ : ℤ) ∣ (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 := Int.ofNat_dvd.mpr hr2_r1
    have hid : (c : ℤ) ^ 2 * (q : ℤ) ^ 2 - (c : ℤ) * (q : ℤ) + 1 =
        ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) - (r₂ : ℤ) * ((r₂ : ℤ) + 1 - 2 * (c : ℤ) * (q : ℤ)) := by
      rcases hsign with hp_s | hm_s
      · have hr1z : (r₁ : ℤ) = (c : ℤ) * (q : ℤ) - 1 - (r₂ : ℤ) := by
          have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
          linarith
        rw [hr1z]; ring
      · have hr1z : (r₁ : ℤ) = (r₂ : ℤ) - (c : ℤ) * (q : ℤ) := by
          have : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
          linarith
        rw [hr1z]; ring
    rw [hid]; exact dvd_sub hr2_r1z (dvd_mul_right _ _)
  set U : ℤ := (c : ℤ) * ((c : ℤ) + 1)
  set v : ℤ := 1 - (c : ℤ) ^ 2 * ((k : ℤ) + 1)
  set Res : ℤ := v ^ 2 + U * v + ((k : ℤ) + 1) * U ^ 2
  have hL : (r₂ : ℤ) ∣ v - U * (q : ℤ) := by
    have hid : v - U * (q : ℤ) = ((c : ℤ) ^ 2 * (q : ℤ) ^ 2 - (c : ℤ) * (q : ℤ) + 1) -
        (c : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by dsimp only [U, v]; ring
    rw [hid]; exact dvd_sub hQ2 (dvd_mul_of_dvd_right hQ1 _)
  have hRes_dvd : (r₂ : ℤ) ∣ Res := by
    have hid : Res = U ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
        (v - U * (q : ℤ)) * (v + U * (q : ℤ) + U) := by dsimp only [Res]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
  have hRes_pos : 0 < Res := by
    have h4 : 4 * Res = (2 * v + U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by dsimp only [Res]; ring
    have hU_pos : 0 < U := by dsimp only [U]; positivity
    have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
    have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
    nlinarith only [h4, sq_nonneg (2 * v + U), mul_pos hk_pos hU2]
  have h16r2 : 16 * r₂ ≤ 19 * c ^ 4 * (k + 1) ^ 2 := by
    have hle := Int.le_of_dvd hRes_pos hRes_dvd
    have hup := ntr_poly_upper (c := (c : ℤ)) (k := (k : ℤ))
      (by exact_mod_cast hc1) (by exact_mod_cast hk3)
    have hZ : 16 * (r₂ : ℤ) ≤ 19 * (c : ℤ) ^ 4 * ((k : ℤ) + 1) ^ 2 :=
      le_trans (by linarith only [hle]) hup
    exact_mod_cast hZ
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign with hp_s | hm_s <;> omega
  have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hkp1 : (3 * 361) * ((k + 1) * p) ≤ (4 * 381) * q ^ 2 := by
    calc (3 * 361) * ((k + 1) * p) = 361 * (3 * (k + 1)) * p := by ring
      _ ≤ 361 * (4 * k) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1)
      _ = 4 * (361 * (k * p)) := by ring
      _ ≤ 4 * (381 * q ^ 2) := Nat.mul_le_mul_left 4 hq361
      _ = (4 * 381) * q ^ 2 := by ring
  have hcoef : 19 * (4 * 381) ^ 2 < 38 * (3 * 361) ^ 2 := by norm_num
  have hr2_pos : 0 < r₂ := by omega
  have hmul : (16 * (3 * 361) ^ 2 * q ^ 4 * r₂) * p ^ 2 <
      (16 * (3 * 361) ^ 2 * q ^ 4 * r₂) * (38 * r₂ ^ 3) := by
    calc (16 * (3 * 361) ^ 2 * q ^ 4 * r₂) * p ^ 2
        = (3 * 361) ^ 2 * p ^ 2 * q ^ 4 * (16 * r₂) := by ring
      _ ≤ (3 * 361) ^ 2 * p ^ 2 * q ^ 4 * (19 * c ^ 4 * (k + 1) ^ 2) := Nat.mul_le_mul_left _ h16r2
      _ = 19 * (c * q) ^ 4 * ((3 * 361) * ((k + 1) * p)) ^ 2 := by ring
      _ ≤ 19 * (2 * r₂) ^ 4 * ((4 * 381) * q ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 19 (Nat.pow_le_pow_left hcq_le 4))
            (Nat.pow_le_pow_left hkp1 2)
      _ = (19 * (4 * 381) ^ 2) * (16 * q ^ 4 * r₂ ^ 4) := by ring
      _ < (38 * (3 * 361) ^ 2) * (16 * q ^ 4 * r₂ ^ 4) :=
          Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = (16 * (3 * 361) ^ 2 * q ^ 4 * r₂) * (38 * r₂ ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem res6_poly_upper {c c₀ k : ℤ} (hc : 1 ≤ c) (hc₀ : 1 ≤ c₀) (hk : 3 ≤ k) :
    let U₆ : ℤ := c * c₀ * (c * c₀ + c₀ + 2)
    let v₆ : ℤ := (c₀ ^ 2 + c₀ + 1) - c ^ 2 * c₀ ^ 2 * (k + 1)
    16 * (v₆ ^ 2 + U₆ * v₆ + (k + 1) * U₆ ^ 2) ≤ 61 * c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 := by
  intro U₆ v₆
  rcases eq_or_lt_of_le hc with rfl | hc2
  · obtain ⟨c0p, hc0p⟩ : ∃ c0p : ℤ, 0 ≤ c0p ∧ c₀ = c0p + 1 := ⟨c₀ - 1, by omega, by omega⟩
    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, 0 ≤ kp ∧ k = kp + 3 := ⟨k - 3, by omega, by omega⟩
    have hdiff : 61 * 1 ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 - 16 * (v₆ ^ 2 + U₆ * v₆ + (k + 1) * U₆ ^ 2) =
        45 * c0p ^ 4 * kp ^ 2 + 360 * c0p ^ 4 * kp + 672 * c0p ^ 4 +
        180 * c0p ^ 3 * kp ^ 2 + 1376 * c0p ^ 3 * kp + 2336 * c0p ^ 3 +
        270 * c0p ^ 2 * kp ^ 2 + 1936 * c0p ^ 2 * kp + 2736 * c0p ^ 2 +
        180 * c0p * kp ^ 2 + 1184 * c0p * kp + 1088 * c0p + 45 * kp ^ 2 + 264 * kp := by
      dsimp only [U₆, v₆]; rw [hc0p.2, hkp.2]; ring
    have hnn : 0 ≤ 45 * c0p ^ 4 * kp ^ 2 + 360 * c0p ^ 4 * kp + 672 * c0p ^ 4 +
        180 * c0p ^ 3 * kp ^ 2 + 1376 * c0p ^ 3 * kp + 2336 * c0p ^ 3 +
        270 * c0p ^ 2 * kp ^ 2 + 1936 * c0p ^ 2 * kp + 2736 * c0p ^ 2 +
        180 * c0p * kp ^ 2 + 1184 * c0p * kp + 1088 * c0p + 45 * kp ^ 2 + 264 * kp := by
      have := hc0p.1; have := hkp.1; positivity
    linarith only [hdiff, hnn]
  · set X : ℤ := c * c₀
    set Y : ℤ := c₀ + 2
    set Z : ℤ := c₀ ^ 2 + c₀ + 1
    have hexp : v₆ ^ 2 + U₆ * v₆ + (k + 1) * U₆ ^ 2 =
        X ^ 2 * (k + 1) * (X ^ 2 * (k + 1) + X * Y + Y ^ 2) -
        Z * (X ^ 2 * (2 * k + 1) - X * Y - Z) := by
      dsimp only [U₆, v₆, X, Y, Z]; ring
    have hX_eq : X = c * c₀ := rfl
    have hY_eq : Y = c₀ + 2 := rfl
    have hZ_eq : Z = c₀ ^ 2 + c₀ + 1 := rfl
    rw [hexp]; clear U₆ v₆ hexp
    have hc2' : 2 ≤ c := by omega
    have hX_ge : 2 * c₀ ≤ X := by rw [hX_eq]; nlinarith only [hc2', hc₀]
    have hX_pos : 0 < X := by nlinarith only [hX_ge, hc₀]
    have hY_pos : 0 < Y := by rw [hY_eq]; omega
    have hZ_pos : 0 < Z := by rw [hZ_eq]; nlinarith only [hc₀]
    have hY_le : 2 * Y ≤ 3 * X := by rw [hY_eq]; linarith only [hX_ge, hc₀]
    have hZ_le : 4 * Z ≤ 3 * X ^ 2 := by
      have h1 : Z ≤ 3 * c₀ ^ 2 := by rw [hZ_eq]; nlinarith only [hc₀]
      have h2 : 4 * c₀ ^ 2 ≤ X ^ 2 := by nlinarith only [hX_ge, hc₀]
      linarith only [h1, h2]
    have hdrop : 0 ≤ Z * (X ^ 2 * (2 * k + 1) - X * Y - Z) := by
      have h1 : 2 * (X * Y) ≤ 3 * X ^ 2 := by nlinarith only [hX_pos, hY_le]
      have h2 : 7 * X ^ 2 ≤ X ^ 2 * (2 * k + 1) := by nlinarith only [hk, sq_nonneg X]
      exact mul_nonneg (le_of_lt hZ_pos) (by linarith only [h1, h2, hZ_le, sq_nonneg X])
    have hXY : 2 * (X * Y) ≤ 3 * X ^ 2 := by nlinarith only [hX_pos, hY_le]
    have hY2 : 4 * Y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hY_pos, hY_le]
    have h4k : 4 * X ^ 2 ≤ X ^ 2 * (k + 1) := by nlinarith only [hk, sq_nonneg X]
    have hinner : 16 * (X ^ 2 * (k + 1) + X * Y + Y ^ 2) ≤ 31 * (X ^ 2 * (k + 1)) := by
      linarith only [hXY, hY2, h4k]
    have hout := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ X ^ 2 * (k + 1))
    have hnn : 0 ≤ c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 := by positivity
    have h16 : 16 * (X ^ 2 * (k + 1) * (X ^ 2 * (k + 1) + X * Y + Y ^ 2) -
        Z * (X ^ 2 * (2 * k + 1) - X * Y - Z)) ≤ 31 * c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 := by
      have hsq : X ^ 2 * (k + 1) * (31 * (X ^ 2 * (k + 1))) =
          31 * c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 := by rw [hX_eq]; ring
      linarith only [hout, hdrop, hsq]
    linarith only [h16, hnn]

private theorem c2_resultant_Res6_core
    {p q r₁ r₂ t k c₀ aT bT C : ℕ}
    (hq : q.Prime) (hq19 : 19 ≤ q) (ht_pos : 0 < t) (hr12 : r₁ < r₂)
    (hk3 : 3 ≤ k) (hc₀1 : 1 ≤ c₀) (_haT_pos : 0 < aT)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (ht_r1 : t ∣ r₁ ^ 2 + r₁ + 1) (hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂) (ht_p1 : t ∣ p + 1)
    (ht_rat : aT * (t ^ 2 + t + 1) ≤ bT * t ^ 2)
    (hcoef : 61 * (4 * 381) ^ 2 * bT ^ 4 < C * (3 * 361) ^ 2 * aT ^ 4) :
    p ^ 2 < C * t ^ 7 := by
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split hq hr12 hq_r1 hq_r2
  have hQ1 : (t : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (t : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr ht_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hcr2 : (t : ℤ) ∣ (c₀ : ℤ) * (r₂ : ℤ) - 1 := by
    have htz : (t : ℤ) ^ 2 + (t : ℤ) + 1 = (c₀ : ℤ) * (r₂ : ℤ) := by exact_mod_cast hc₀_eq
    refine ⟨(t : ℤ) + 1, ?_⟩; linarith
  have hQ2 : (t : ℤ) ∣ (c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
      (c : ℤ) * (c₀ : ℤ) * ((c₀ : ℤ) + 2) * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) := by
    have ht_r1z : (t : ℤ) ∣ (c₀ : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr ht_r1) _
    rcases hsign with hp_s | hm_s
    · set S : ℤ := (c : ℤ) * (c₀ : ℤ) * (q : ℤ) - ((c₀ : ℤ) + 1)
      have hdiff : (t : ℤ) ∣ (c₀ : ℤ) * (r₁ : ℤ) - S := by
        have hr1z : (r₁ : ℤ) = (c : ℤ) * (q : ℤ) - (r₂ : ℤ) - 1 := by
          have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
          linarith
        have hid : (c₀ : ℤ) * (r₁ : ℤ) - S = -((c₀ : ℤ) * (r₂ : ℤ) - 1) := by
          dsimp only [S]; rw [hr1z]; ring
        rw [hid]; exact dvd_neg.mpr hcr2
      have hid : (c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
          (c : ℤ) * (c₀ : ℤ) * ((c₀ : ℤ) + 2) * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) =
          (c₀ : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) -
          ((c₀ : ℤ) * (r₁ : ℤ) - S) * ((c₀ : ℤ) * (r₁ : ℤ) + S + (c₀ : ℤ)) := by
        dsimp only [S]; ring
      rw [hid]; exact dvd_sub ht_r1z (dvd_mul_of_dvd_left hdiff _)
    · set S : ℤ := 1 - (c : ℤ) * (c₀ : ℤ) * (q : ℤ)
      have hdiff : (t : ℤ) ∣ (c₀ : ℤ) * (r₁ : ℤ) - S := by
        have hr1z : (r₁ : ℤ) = (r₂ : ℤ) - (c : ℤ) * (q : ℤ) := by
          have : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
          linarith
        have hid : (c₀ : ℤ) * (r₁ : ℤ) - S = (c₀ : ℤ) * (r₂ : ℤ) - 1 := by
          dsimp only [S]; rw [hr1z]; ring
        rw [hid]; exact hcr2
      have hid : (c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
          (c : ℤ) * (c₀ : ℤ) * ((c₀ : ℤ) + 2) * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) =
          (c₀ : ℤ) ^ 2 * ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) -
          ((c₀ : ℤ) * (r₁ : ℤ) - S) * ((c₀ : ℤ) * (r₁ : ℤ) + S + (c₀ : ℤ)) := by
        dsimp only [S]; ring
      rw [hid]; exact dvd_sub ht_r1z (dvd_mul_of_dvd_left hdiff _)
  set U₆ : ℤ := (c : ℤ) * (c₀ : ℤ) * ((c : ℤ) * (c₀ : ℤ) + (c₀ : ℤ) + 2)
  set v₆ : ℤ := ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1) - (c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * ((k : ℤ) + 1)
  set Res₆ : ℤ := v₆ ^ 2 + U₆ * v₆ + ((k : ℤ) + 1) * U₆ ^ 2
  have hL : (t : ℤ) ∣ v₆ - U₆ * (q : ℤ) := by
    have hid : v₆ - U₆ * (q : ℤ) =
        ((c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * (q : ℤ) ^ 2 -
          (c : ℤ) * (c₀ : ℤ) * ((c₀ : ℤ) + 2) * (q : ℤ) + ((c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1)) -
        (c : ℤ) ^ 2 * (c₀ : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [U₆, v₆]; ring
    rw [hid]; exact dvd_sub hQ2 (dvd_mul_of_dvd_right hQ1 _)
  have hRes_dvd : (t : ℤ) ∣ Res₆ := by
    have hid : Res₆ = U₆ ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
        (v₆ - U₆ * (q : ℤ)) * (v₆ + U₆ * (q : ℤ) + U₆) := by dsimp only [Res₆]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
  have hRes_pos : 0 < Res₆ := by
    have h4 : 4 * Res₆ = (2 * v₆ + U₆) ^ 2 + (4 * (k : ℤ) + 3) * U₆ ^ 2 := by dsimp only [Res₆]; ring
    have hU_pos : 0 < U₆ := by dsimp only [U₆]; positivity
    have hU2 : 0 < U₆ ^ 2 := sq_pos_of_pos hU_pos
    have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
    nlinarith only [h4, sq_nonneg (2 * v₆ + U₆), mul_pos hk_pos hU2]
  have h16t : 16 * t ≤ 61 * c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2 := by
    have hle := Int.le_of_dvd hRes_pos hRes_dvd
    have hup := res6_poly_upper (c := (c : ℤ)) (c₀ := (c₀ : ℤ)) (k := (k : ℤ))
      (by exact_mod_cast hc1) (by exact_mod_cast hc₀1) (by exact_mod_cast hk3)
    have hZ : 16 * (t : ℤ) ≤ 61 * (c : ℤ) ^ 4 * (c₀ : ℤ) ^ 4 * ((k : ℤ) + 1) ^ 2 :=
      le_trans (by linarith only [hle]) hup
    exact_mod_cast hZ
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign with hp_s | hm_s <;> omega
  have hcc0q : aT * (c * c₀ * q) ≤ 2 * bT * t ^ 2 := by
    calc aT * (c * c₀ * q) = aT * c₀ * (c * q) := by ring
      _ ≤ aT * c₀ * (2 * r₂) := Nat.mul_le_mul_left _ hcq_le
      _ = 2 * (aT * (c₀ * r₂)) := by ring
      _ = 2 * (aT * (t ^ 2 + t + 1)) := by rw [← hc₀_eq]
      _ ≤ 2 * (bT * t ^ 2) := Nat.mul_le_mul_left 2 ht_rat
      _ = 2 * bT * t ^ 2 := by ring
  have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hkp1 : (3 * 361) * ((k + 1) * p) ≤ (4 * 381) * q ^ 2 := by
    calc (3 * 361) * ((k + 1) * p) = 361 * (3 * (k + 1)) * p := by ring
      _ ≤ 361 * (4 * k) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1)
      _ = 4 * (361 * (k * p)) := by ring
      _ ≤ 4 * (381 * q ^ 2) := Nat.mul_le_mul_left 4 hq361
      _ = (4 * 381) * q ^ 2 := by ring
  have hmul : (16 * (3 * 361) ^ 2 * aT ^ 4 * q ^ 4 * t) * p ^ 2 <
      (16 * (3 * 361) ^ 2 * aT ^ 4 * q ^ 4 * t) * (C * t ^ 7) := by
    calc (16 * (3 * 361) ^ 2 * aT ^ 4 * q ^ 4 * t) * p ^ 2
        = (3 * 361) ^ 2 * aT ^ 4 * p ^ 2 * q ^ 4 * (16 * t) := by ring
      _ ≤ (3 * 361) ^ 2 * aT ^ 4 * p ^ 2 * q ^ 4 * (61 * c ^ 4 * c₀ ^ 4 * (k + 1) ^ 2) :=
          Nat.mul_le_mul_left _ h16t
      _ = 61 * (aT * (c * c₀ * q)) ^ 4 * ((3 * 361) * ((k + 1) * p)) ^ 2 := by ring
      _ ≤ 61 * (2 * bT * t ^ 2) ^ 4 * ((4 * 381) * q ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left hcc0q 4))
            (Nat.pow_le_pow_left hkp1 2)
      _ = (61 * (4 * 381) ^ 2 * bT ^ 4) * (16 * q ^ 4 * t ^ 8) := by ring
      _ < (C * (3 * 361) ^ 2 * aT ^ 4) * (16 * q ^ 4 * t ^ 8) :=
          Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = (16 * (3 * 361) ^ 2 * aT ^ 4 * q ^ 4 * t) * (C * t ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[`C2` Resultant `Res6` (`5 ≤ t`)]**: `p ^ 2 < 286 * t ^ 7`. -/
theorem c2_resultant_Res6
    {p q r₁ r₂ t k c₀ : ℕ} (hq : q.Prime) (hq19 : 19 ≤ q) (ht5 : 5 ≤ t) (hr12 : r₁ < r₂)
    (hk3 : 3 ≤ k) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (ht_r1 : t ∣ r₁ ^ 2 + r₁ + 1) (hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂) (ht_p1 : t ∣ p + 1) :
    p ^ 2 < 286 * t ^ 7 :=
  c2_resultant_Res6_core hq hq19 (by omega) hr12 hk3 hc₀1 (aT := 25) (bT := 31) (C := 286)
    (by decide) hk hq_r1 hq_r2 ht_r1 hc₀_eq ht_p1 (by nlinarith only [ht5]) (by norm_num)

/-- **[`C2` Resultant `Res6` (`7 ≤ t`)]**: `p ^ 2 < 222 * t ^ 7`. -/
theorem c2_resultant_Res6_t7
    {p q r₁ r₂ t k c₀ : ℕ} (hq : q.Prime) (hq19 : 19 ≤ q) (ht7 : 7 ≤ t) (hr12 : r₁ < r₂)
    (hk3 : 3 ≤ k) (hc₀1 : 1 ≤ c₀)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (ht_r1 : t ∣ r₁ ^ 2 + r₁ + 1) (hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂) (ht_p1 : t ∣ p + 1) :
    p ^ 2 < 222 * t ^ 7 :=
  c2_resultant_Res6_core hq hq19 (by omega) hr12 hk3 hc₀1 (aT := 49) (bT := 57) (C := 222)
    (by decide) hk hq_r1 hq_r2 ht_r1 hc₀_eq ht_p1 (by nlinarith only [ht7]) (by norm_num)

private theorem res5_poly_bounds {k t b₁ : ℤ}
    (hk : 3 ≤ k) (hk_odd : Odd k) (ht : 1 ≤ t) (hb1 : 1 ≤ b₁) (hb1_odd : Odd b₁) :
    let B₅ : ℤ := -b₁ ^ 2 + b₁ * (-k * t ^ 2 + t + 1) + k * (2 * t ^ 4 + 2 * t ^ 3) +
        t ^ 4 - 3 * t ^ 2 - 2 * t
    let C₅ : ℤ := b₁ ^ 2 * (-k - 1) + b₁ * (k * t ^ 2 + k * t + t ^ 2 + t) +
        k ^ 2 * t ^ 4 + k * (t ^ 4 - 2 * t ^ 3 - 3 * t ^ 2) - 2 * t ^ 3 - 3 * t ^ 2 + 1
    let Res₅ : ℤ := C₅ ^ 2 - B₅ * C₅ + (k + 1) * B₅ ^ 2
    1 ≤ Res₅ ∧ Res₅ ≤ 5 * ((k + 1) * b₁ ^ 2) ^ 2 + 19 * ((k + 1) ^ 2 * t ^ 4) ^ 2 := by
  intro B₅ C₅ Res₅
  set A₂ : ℤ := 2 * C₅ - B₅
  have h4 : 4 * Res₅ = A₂ ^ 2 + (4 * k + 3) * B₅ ^ 2 := by dsimp only [Res₅, A₂]; ring
  have hRes_nn : 0 ≤ Res₅ := by
    have hk_pos : 0 < 4 * k + 3 := by omega
    nlinarith only [h4, sq_nonneg A₂, mul_nonneg (le_of_lt hk_pos) (sq_nonneg B₅)]
  -- 3-line parity proof: `2 ∣ B₅` and `Odd C₅` ⇒ `Odd Res₅` ⇒ `Res₅ ≠ 0` ⇒ `1 ≤ Res₅`!
  have hRes_ne0 : Res₅ ≠ 0 := by
    obtain ⟨K, hK⟩ := hk_odd
    obtain ⟨B, hB⟩ := hb1_odd
    have ht_ev : ∃ e : ℤ, t ^ 4 + t = 2 * e := by
      rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨8 * m ^ 4 + m, by ring⟩
      · exact ⟨8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 5 * m + 1, by ring⟩
    obtain ⟨e, he⟩ := ht_ev
    have hB₅_ev : ∃ m : ℤ, B₅ = 2 * m := by
      refine ⟨e + (-2 * B ^ 2 - 2 * B * K * t ^ 2 - B * t ^ 2 + B * t - B +
          2 * K * t ^ 4 + 2 * K * t ^ 3 - K * t ^ 2 + t ^ 4 + t ^ 3 - 2 * t ^ 2 - t), ?_⟩
      dsimp only [B₅]; rw [hK, hB]; linarith only [he]
    have hC₅_od : ∃ n : ℤ, C₅ = 2 * n + 1 := by
      refine ⟨-4 * B ^ 2 * K - 4 * B ^ 2 + 2 * B * K * t ^ 2 + 2 * B * K * t - 4 * B * K +
          2 * B * t ^ 2 + 2 * B * t - 4 * B + 2 * K ^ 2 * t ^ 4 + 3 * K * t ^ 4 -
          2 * K * t ^ 3 - 2 * K * t ^ 2 + K * t - K + t ^ 4 - 2 * t ^ 3 - 2 * t ^ 2 + t - 1, ?_⟩
      dsimp only [C₅]; rw [hK, hB]; ring
    obtain ⟨m, hm⟩ := hB₅_ev
    obtain ⟨n, hn⟩ := hC₅_od
    have hpar : Res₅ = 2 * (2 * n ^ 2 + 2 * n - m * (2 * n + 1) + 2 * (k + 1) * m ^ 2) + 1 := by
      dsimp only [Res₅]; rw [hm, hn]; ring
    omega
  have hRes_ge1 : 1 ≤ Res₅ := by omega
  -- Tight 2-term Pareto upper bound via `A₂` and `B₅`
  set X : ℤ := (k + 1) * b₁ ^ 2
  set Y : ℤ := (k + 1) ^ 2 * t ^ 4
  have ht2 : t ≤ t ^ 2 := by nlinarith only [ht]
  have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith only [ht, ht2]
  have ht4 : t ^ 3 ≤ t ^ 4 := by nlinarith only [ht, ht3]
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
  have ham : 4 * (k + 1) * b₁ * t ^ 2 ≤ X + Y := by
    have h1 : 4 * b₁ * t ^ 2 ≤ b₁ ^ 2 + 4 * t ^ 4 := by nlinarith only [sq_nonneg (b₁ - 2 * t ^ 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ k + 1)
    have h3 : 4 * (k + 1) * t ^ 4 ≤ (k + 1) ^ 2 * t ^ 4 := by
      have : 4 * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith only [hk]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    dsimp only [X, Y]; linarith only [h2, h3]
  have hA₂_split : A₂ = -b₁ ^ 2 * (2 * k + 1) +
      b₁ * (3 * k * t ^ 2 + 2 * k * t + 2 * t ^ 2 + t - 1) +
      (2 * k ^ 2 * t ^ 4 - 6 * k * t ^ 3 - 6 * k * t ^ 2 - t ^ 4 - 4 * t ^ 3 - 3 * t ^ 2 +
        2 * t + 2) := by
    dsimp only [A₂, B₅, C₅]; ring
  have hA₂_b2_lo : -2 * X ≤ -b₁ ^ 2 * (2 * k + 1) := by
    have : 2 * k + 1 ≤ 2 * (k + 1) := by omega
    have := mul_le_mul_of_nonneg_left this (sq_nonneg b₁)
    dsimp only [X]; linarith only [this]
  have hA₂_b2_hi : -b₁ ^ 2 * (2 * k + 1) ≤ 0 := by
    have : 0 ≤ b₁ ^ 2 * (2 * k + 1) := by positivity
    linarith only [this]
  have hA₂_bt_lo : 0 ≤ b₁ * (3 * k * t ^ 2 + 2 * k * t + 2 * t ^ 2 + t - 1) := by
    have h1 : 0 ≤ 3 * k * t ^ 2 + 2 * k * t + 2 * t ^ 2 + t - 1 := by
      have : 0 ≤ 3 * k * t ^ 2 := by positivity
      have : 0 ≤ 2 * k * t := by positivity
      have : 0 ≤ 2 * t ^ 2 := by positivity
      linarith only [ht, ‹0 ≤ 3 * k * t ^ 2›, ‹0 ≤ 2 * k * t›, ‹0 ≤ 2 * t ^ 2›]
    exact mul_nonneg (by omega) h1
  have hA₂_bt_hi : 4 * (b₁ * (3 * k * t ^ 2 + 2 * k * t + 2 * t ^ 2 + t - 1)) ≤ 5 * (X + Y) := by
    have h1 : 3 * k * t ^ 2 + 2 * k * t + 2 * t ^ 2 + t - 1 ≤ 5 * (k + 1) * t ^ 2 := by
      have ha : 2 * k * t ≤ 2 * k * t ^ 2 := mul_le_mul_of_nonneg_left ht2 (by omega)
      linarith only [ha, ht, ht2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ b₁)
    linarith only [h2, ham]
  have hA₂_t_hi : 2 * k ^ 2 * t ^ 4 - 6 * k * t ^ 3 - 6 * k * t ^ 2 - t ^ 4 - 4 * t ^ 3 -
      3 * t ^ 2 + 2 * t + 2 ≤ 2 * Y := by
    have h1 : 0 ≤ (4 * k + 3) * t ^ 4 + (6 * k + 4) * t ^ 3 + (6 * k + 3) * t ^ 2 - 2 * t - 2 := by
      have : 2 * t ≤ 2 * t ^ 2 := by linarith only [ht2]
      have : 2 ≤ 2 * t ^ 2 := by linarith only [ht, ht2]
      have : 0 ≤ (4 * k + 3) * t ^ 4 := by positivity
      have : 0 ≤ (6 * k + 4) * t ^ 3 := by positivity
      have : 4 * t ^ 2 ≤ (6 * k + 3) * t ^ 2 := by
        have : 4 ≤ 6 * k + 3 := by omega
        exact mul_le_mul_of_nonneg_right this (sq_nonneg t)
      linarith only [‹2 * t ≤ 2 * t ^ 2›, ‹2 ≤ 2 * t ^ 2›, ‹0 ≤ (4 * k + 3) * t ^ 4›,
        ‹0 ≤ (6 * k + 4) * t ^ 3›, ‹4 * t ^ 2 ≤ (6 * k + 3) * t ^ 2›]
    dsimp only [Y]; linarith only [h1]
  have hA₂_t_lo : -11 * Y ≤ 4 * (2 * k ^ 2 * t ^ 4 - 6 * k * t ^ 3 - 6 * k * t ^ 2 - t ^ 4 -
      4 * t ^ 3 - 3 * t ^ 2 + 2 * t + 2) := by
    have ht34 : (24 * k + 16) * t ^ 3 ≤ (24 * k + 16) * t ^ 4 :=
      mul_le_mul_of_nonneg_left ht4 (by omega)
    have ht24 : (24 * k + 12) * t ^ 2 ≤ (24 * k + 12) * t ^ 4 :=
      mul_le_mul_of_nonneg_left (le_trans ht3 ht4) (by omega)
    have hkquad : 0 ≤ 19 * k ^ 2 - 26 * k - 21 := by nlinarith only [hk]
    have hmain := mul_le_mul_of_nonneg_right hkquad (by positivity : 0 ≤ t ^ 4)
    have htail : 0 ≤ 8 * t + 8 := by omega
    dsimp only [Y]; linarith only [ht34, ht24, hmain, htail]
  have h4A₂_abs : -(8 * X + 13 * Y) ≤ 4 * A₂ ∧ 4 * A₂ ≤ 8 * X + 13 * Y := by
    constructor <;> linarith only [hA₂_split, hA₂_b2_lo, hA₂_b2_hi, hA₂_bt_lo, hA₂_bt_hi,
      hA₂_t_hi, hA₂_t_lo, hX_nn, hY_nn]
  have hA₂_sq : A₂ ^ 2 ≤ 8 * X ^ 2 + 22 * Y ^ 2 := by
    have h1 : (4 * A₂) ^ 2 ≤ (8 * X + 13 * Y) ^ 2 := by
      nlinarith only [h4A₂_abs.1, h4A₂_abs.2]
    have h2 : (8 * X + 13 * Y) ^ 2 ≤ 128 * X ^ 2 + 338 * Y ^ 2 := by
      nlinarith only [sq_nonneg (8 * X - 13 * Y)]
    have hY2_nn : 0 ≤ Y ^ 2 := sq_nonneg Y
    linarith only [h1, h2, hY2_nn]
  have hB₅_split : B₅ = -b₁ ^ 2 + b₁ * (-k * t ^ 2 + t + 1) +
      (2 * k * t ^ 4 + 2 * k * t ^ 3 + t ^ 4 - 3 * t ^ 2 - 2 * t) := by
    dsimp only [B₅]; ring
  have hB₅_bt_lo : -((k + 1) * b₁ * t ^ 2) ≤ b₁ * (-k * t ^ 2 + t + 1) := by
    have h1 : -(k + 1) * t ^ 2 ≤ -k * t ^ 2 + t + 1 := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith only [this, ht]
    have := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ b₁)
    linarith only [this]
  have hB₅_bt_hi : b₁ * (-k * t ^ 2 + t + 1) ≤ (k + 1) * b₁ * t ^ 2 := by
    have h1 : -k * t ^ 2 + t + 1 ≤ (k + 1) * t ^ 2 := by
      have : 0 ≤ k * t ^ 2 := by positivity
      have : t + 1 ≤ 2 * t ^ 2 := by linarith only [ht, ht2]
      have : 2 * t ^ 2 ≤ (k + 1) * t ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg t)
      linarith only [‹0 ≤ k * t ^ 2›, ‹t + 1 ≤ 2 * t ^ 2›, ‹2 * t ^ 2 ≤ (k + 1) * t ^ 2›]
    have := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ b₁)
    linarith only [this]
  have hB₅_t_lo : 0 ≤ 2 * k * t ^ 4 + 2 * k * t ^ 3 + t ^ 4 - 3 * t ^ 2 - 2 * t := by
    have h1 : 6 * t ^ 4 ≤ 2 * k * t ^ 4 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h2 : 0 ≤ 2 * k * t ^ 3 := by positivity
    have h3 : 0 ≤ t ^ 4 := by positivity
    linarith only [h1, h2, h3, ht2, ht3, ht4]
  have hB₅_t_hi : 2 * k * t ^ 4 + 2 * k * t ^ 3 + t ^ 4 - 3 * t ^ 2 - 2 * t ≤
      4 * (k + 1) * t ^ 4 := by
    have h1 : 2 * k * t ^ 3 ≤ 2 * k * t ^ 4 := mul_le_mul_of_nonneg_left ht4 (by omega)
    have h2 : 0 ≤ 3 * t ^ 4 + 3 * t ^ 2 + 2 * t := by positivity
    linarith only [h1, h2]
  have hB₅_abs : -(b₁ ^ 2 + (k + 1) * b₁ * t ^ 2 + 4 * (k + 1) * t ^ 4) ≤ B₅ ∧
      B₅ ≤ b₁ ^ 2 + (k + 1) * b₁ * t ^ 2 + 4 * (k + 1) * t ^ 4 := by
    have h1 : 0 ≤ b₁ ^ 2 := sq_nonneg b₁
    have h2 : 0 ≤ 4 * (k + 1) * t ^ 4 := by positivity
    constructor <;> linarith only [hB₅_split, hB₅_bt_lo, hB₅_bt_hi, hB₅_t_lo, hB₅_t_hi, h1, h2]
  have hB₅_sq : (4 * k + 3) * B₅ ^ 2 ≤ 9 * X ^ 2 + 54 * Y ^ 2 := by
    have h1 : B₅ ^ 2 ≤ (b₁ ^ 2 + (k + 1) * b₁ * t ^ 2 + 4 * (k + 1) * t ^ 4) ^ 2 := by
      nlinarith only [hB₅_abs.1, hB₅_abs.2]
    have h3 : (b₁ ^ 2 + (k + 1) * b₁ * t ^ 2 + 4 * (k + 1) * t ^ 4) ^ 2 ≤
        3 * ((b₁ ^ 2) ^ 2 + ((k + 1) * b₁ * t ^ 2) ^ 2 + (4 * (k + 1) * t ^ 4) ^ 2) := by
      set u₁ : ℤ := b₁ ^ 2
      set u₂ : ℤ := (k + 1) * b₁ * t ^ 2
      set u₃ : ℤ := 4 * (k + 1) * t ^ 4
      nlinarith only [sq_nonneg (u₁ - u₂), sq_nonneg (u₂ - u₃), sq_nonneg (u₃ - u₁)]
    have hB_le : B₅ ^ 2 ≤ 3 * b₁ ^ 4 + 3 * (k + 1) ^ 2 * b₁ ^ 2 * t ^ 4 + 48 * (k + 1) ^ 2 * t ^ 8 := by
      linarith only [h1, h3]
    have h4k_le : 4 * k + 3 ≤ 4 * (k + 1) := by omega
    have hmul : (4 * k + 3) * B₅ ^ 2 ≤
        12 * (k + 1) * b₁ ^ 4 + 12 * (k + 1) ^ 3 * b₁ ^ 2 * t ^ 4 + 192 * (k + 1) ^ 3 * t ^ 8 := by
      have ha := mul_le_mul_of_nonneg_right h4k_le (sq_nonneg B₅)
      have hb := mul_le_mul_of_nonneg_left hB_le (by omega : 0 ≤ 4 * (k + 1))
      linarith only [ha, hb]
    have ht1' : 12 * (k + 1) * b₁ ^ 4 ≤ 3 * X ^ 2 := by
      have hX2 : X ^ 2 = (k + 1) ^ 2 * b₁ ^ 4 := by dsimp only [X]; ring
      have : 4 * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith only [hk]
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ b₁ ^ 4)
      rw [hX2]; linarith only [this]
    have ht2' : 12 * (k + 1) ^ 3 * b₁ ^ 2 * t ^ 4 ≤ 6 * X ^ 2 + 6 * Y ^ 2 := by
      have hXY : (k + 1) ^ 3 * b₁ ^ 2 * t ^ 4 = X * Y := by dsimp only [X, Y]; ring
      rw [show 12 * (k + 1) ^ 3 * b₁ ^ 2 * t ^ 4 = 12 * (X * Y) by rw [← hXY]; ring]
      nlinarith only [sq_nonneg (X - Y)]
    have ht3' : 192 * (k + 1) ^ 3 * t ^ 8 ≤ 48 * Y ^ 2 := by
      have hY2 : Y ^ 2 = (k + 1) ^ 4 * t ^ 8 := by dsimp only [Y]; ring
      have : 4 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by
        have h4k' : 4 ≤ k + 1 := by omega
        have := mul_le_mul_of_nonneg_right h4k' (by positivity : 0 ≤ (k + 1) ^ 3)
        linarith only [this]
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ t ^ 8)
      rw [hY2]; linarith only [this]
    linarith only [hmul, ht1', ht2', ht3']
  have hX2_nn : 0 ≤ X ^ 2 := sq_nonneg X
  exact ⟨hRes_ge1, by linarith only [h4, hA₂_sq, hB₅_sq, hX2_nn]⟩

/-- Algebraic core of `c2_resultant_Res5`: exact `ℤ`-divisibility `(r₂ : ℤ) ∣ Res₅`,
strict positivity `1 ≤ Res₅` via 3-line parity kill, and tight Pareto bound
`Res₅ ≤ 5 * ((k + 1) * b₁^2)^2 + 19 * ((k + 1)^2 * t^4)^2`. -/
theorem c2_resultant_Res5_dvd
    {p q r₁ r₂ u k t b₁ : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k) (ht1 : 1 ≤ t) (hb1_pos : 1 ≤ b₁)
    (hk : q ^ 2 + q + 1 = k * p) (hsign : r₁ + r₂ + 1 = t * q ∨ r₂ = t * q + r₁)
    (hb1 : r₁ ^ 2 + r₁ + 1 = b₁ * q * u) (hr2_u : r₂ ∣ u ^ 2 + u + 1) (hr2_p1 : r₂ ∣ p + 1) :
    let B₅ : ℤ := -(b₁ : ℤ) ^ 2 + (b₁ : ℤ) * (-(k : ℤ) * (t : ℤ) ^ 2 + (t : ℤ) + 1) +
        (k : ℤ) * (2 * (t : ℤ) ^ 4 + 2 * (t : ℤ) ^ 3) + (t : ℤ) ^ 4 - 3 * (t : ℤ) ^ 2 - 2 * (t : ℤ)
    let C₅ : ℤ := (b₁ : ℤ) ^ 2 * (-(k : ℤ) - 1) +
        (b₁ : ℤ) * ((k : ℤ) * (t : ℤ) ^ 2 + (k : ℤ) * (t : ℤ) + (t : ℤ) ^ 2 + (t : ℤ)) +
        (k : ℤ) ^ 2 * (t : ℤ) ^ 4 + (k : ℤ) * ((t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 3 - 3 * (t : ℤ) ^ 2) -
        2 * (t : ℤ) ^ 3 - 3 * (t : ℤ) ^ 2 + 1
    let Res₅ : ℤ := C₅ ^ 2 - B₅ * C₅ + ((k : ℤ) + 1) * B₅ ^ 2
    (r₂ : ℤ) ∣ Res₅ ∧ 1 ≤ Res₅ ∧
      Res₅ ≤ 5 * (((k : ℤ) + 1) * (b₁ : ℤ) ^ 2) ^ 2 + 19 * (((k : ℤ) + 1) ^ 2 * (t : ℤ) ^ 4) ^ 2 := by
  intro B₅ C₅ Res₅
  have hb1_odd : Odd b₁ := by
    have hodd := phi3_odd_res r₁
    rw [hb1] at hodd
    exact odd_of_dvd_odd_oc hodd ⟨q * u, by ring⟩
  have hQ1 : (r₂ : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (r₂ : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr2_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  set S : ℤ := (t : ℤ) ^ 2 * (q : ℤ) ^ 2 - (t : ℤ) * (q : ℤ) + 1
  have hS_dvd : (r₂ : ℤ) ∣ (b₁ : ℤ) * (q : ℤ) * (u : ℤ) - S := by
    have hb1z : (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 = (b₁ : ℤ) * (q : ℤ) * (u : ℤ) := by exact_mod_cast hb1
    refine ⟨(r₂ : ℤ) + 1 - 2 * (t : ℤ) * (q : ℤ), ?_⟩
    rcases hsign with hp_s | hm_s
    · have hr1z : (r₁ : ℤ) = (t : ℤ) * (q : ℤ) - (r₂ : ℤ) - 1 := by
        have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (t : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
        linarith
      dsimp only [S]; rw [← hb1z, hr1z]; ring
    · have hr1z : (r₁ : ℤ) = (r₂ : ℤ) - (t : ℤ) * (q : ℤ) := by
        have : (r₂ : ℤ) = (t : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
        linarith
      dsimp only [S]; rw [← hb1z, hr1z]; ring
  have hpoly5 : (r₂ : ℤ) ∣ S ^ 2 + (b₁ : ℤ) * (q : ℤ) * S + (b₁ : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
    have hu_dvd : (r₂ : ℤ) ∣ ((b₁ : ℤ) * (q : ℤ)) ^ 2 * ((u : ℤ) ^ 2 + (u : ℤ) + 1) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hr2_u) _
    have hid : S ^ 2 + (b₁ : ℤ) * (q : ℤ) * S + (b₁ : ℤ) ^ 2 * (q : ℤ) ^ 2 =
        ((b₁ : ℤ) * (q : ℤ)) ^ 2 * ((u : ℤ) ^ 2 + (u : ℤ) + 1) -
        ((b₁ : ℤ) * (q : ℤ) * (u : ℤ) - S) * ((b₁ : ℤ) * (q : ℤ) * (u : ℤ) + S + (b₁ : ℤ) * (q : ℤ)) := by
      ring
    rw [hid]; exact dvd_sub hu_dvd (dvd_mul_of_dvd_left hS_dvd _)
  have hrem5 : (r₂ : ℤ) ∣ B₅ * (q : ℤ) + C₅ := by
    set quo5 : ℤ := (b₁ : ℤ) ^ 2 - (b₁ : ℤ) * (t : ℤ) ^ 2 - (b₁ : ℤ) * (t : ℤ) -
        (k : ℤ) * (t : ℤ) ^ 4 + (q : ℤ) ^ 2 * (t : ℤ) ^ 4 +
        (q : ℤ) * ((b₁ : ℤ) * (t : ℤ) ^ 2 - (t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 3) +
        2 * (t : ℤ) ^ 3 + 3 * (t : ℤ) ^ 2
    have hid : B₅ * (q : ℤ) + C₅ =
        (S ^ 2 + (b₁ : ℤ) * (q : ℤ) * S + (b₁ : ℤ) ^ 2 * (q : ℤ) ^ 2) -
        quo5 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
      dsimp only [B₅, C₅, S, quo5]; ring
    rw [hid]; exact dvd_sub hpoly5 (dvd_mul_of_dvd_right hQ1 _)
  have hRes_dvd : (r₂ : ℤ) ∣ Res₅ := by
    have hid : Res₅ = B₅ ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
        (C₅ - B₅ * (q : ℤ) - B₅) * (B₅ * (q : ℤ) + C₅) := by dsimp only [Res₅]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_right hrem5 _)
  have hk_odZ : Odd (k : ℤ) := by
    obtain ⟨m, hm⟩ := hk_odd; exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have hb1_odZ : Odd (b₁ : ℤ) := by
    obtain ⟨m, hm⟩ := hb1_odd; exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  obtain ⟨hge1, hle⟩ := res5_poly_bounds (k := (k : ℤ)) (t := (t : ℤ)) (b₁ := (b₁ : ℤ))
    (by exact_mod_cast hk3) hk_odZ (by exact_mod_cast ht1) (by exact_mod_cast hb1_pos) hb1_odZ
  exact ⟨hRes_dvd, hge1, hle⟩

/-- **[`C2` Resultant `Res5` (Sign-Invariant, Parity-Protected)]**:
From `q^2 + q + 1 = k * p`, `q ∣ r₂^2 + r₂ + 1`, `r₁^2 + r₁ + 1 = b₁ * q * u`, `r₂ ∣ u^2 + u + 1`,
`r₂ ∣ p + 1` (`Odd r₁, Odd r₂, Odd u, Odd k`, `19 ≤ q`, `r₁ < r₂`, `3 ≤ k`, `1 ≤ b₁`), obtains
`p ^ 2 * u ^ 4 * r₂ ≤ 113 * r₁ ^ 8 ∨ p ^ 4 ≤ 24093 * r₂ ^ 7`. -/
theorem c2_resultant_Res5
    {p q r₁ r₂ u k b₁ : ℕ} (hq : q.Prime)
    (hr1_odd : Odd r₁) (_hr2_odd : Odd r₂) (hu_odd : Odd u)
    (hq19 : 19 ≤ q) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k) (hk_odd : Odd k) (hb1_pos : 1 ≤ b₁)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hb1 : r₁ ^ 2 + r₁ + 1 = b₁ * q * u) (hr2_u : r₂ ∣ u ^ 2 + u + 1) (hr2_p1 : r₂ ∣ p + 1) :
    p ^ 2 * u ^ 4 * r₂ ≤ 113 * r₁ ^ 8 ∨ p ^ 4 ≤ 24093 * r₂ ^ 7 := by
  have hu1 : 1 ≤ u := by obtain ⟨m, hm⟩ := hu_odd; omega
  have hr1_5 : 5 ≤ r₁ := by
    have h19 : 19 ≤ r₁ ^ 2 + r₁ + 1 := by
      rw [hb1]
      have : 1 * 19 * 1 ≤ b₁ * q * u := Nat.mul_le_mul (Nat.mul_le_mul hb1_pos hq19) hu1
      omega
    obtain ⟨m, hm⟩ := hr1_odd
    by_contra hlt
    have hle3 : r₁ ≤ 3 := by omega
    nlinarith only [h19, hle3]
  have hr2_pos : 0 < r₂ := by omega
  obtain ⟨t, ht1, hsign⟩ :=
    phi3_twin_sign_split hq hr12 ⟨b₁ * u, by rw [hb1]; ring⟩ hq_r2
  obtain ⟨hRes_dvd, hRes_ge1, hRes_le⟩ :=
    c2_resultant_Res5_dvd hk3 hk_odd ht1 hb1_pos hk hsign hb1 hr2_u hr2_p1
  have hr2_nat : r₂ ≤ 5 * ((k + 1) * b₁ ^ 2) ^ 2 + 19 * ((k + 1) ^ 2 * t ^ 4) ^ 2 := by
    have hle := Int.le_of_dvd (by omega) hRes_dvd
    have hZ : (r₂ : ℤ) ≤ 5 * (((k : ℤ) + 1) * (b₁ : ℤ) ^ 2) ^ 2 +
        19 * (((k : ℤ) + 1) ^ 2 * (t : ℤ) ^ 4) ^ 2 := le_trans hle hRes_le
    exact_mod_cast hZ
  have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hkp1 : (3 * 361) * ((k + 1) * p) ≤ (4 * 381) * q ^ 2 := by
    calc (3 * 361) * ((k + 1) * p) = 361 * (3 * (k + 1)) * p := by ring
      _ ≤ 361 * (4 * k) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1)
      _ = 4 * (361 * (k * p)) := by ring
      _ ≤ 4 * (381 * q ^ 2) := Nat.mul_le_mul_left 4 hq361
      _ = (4 * 381) * q ^ 2 := by ring
  by_cases hsplit : ((k + 1) * b₁ ^ 2) ^ 2 ≤ ((k + 1) ^ 2 * t ^ 4) ^ 2
  · right
    have hr2_Y : r₂ ≤ 24 * ((k + 1) ^ 2 * t ^ 4) ^ 2 := by omega
    have htq_le : t * q ≤ 2 * r₂ := by rcases hsign with hp_s | hm_s <;> omega
    have hcoef : 24 * (4 * 381) ^ 4 * 2 ^ 8 ≤ 24093 * (3 * 361) ^ 4 := by norm_num
    have hmul : ((3 * 361) ^ 4 * q ^ 8 * r₂) * p ^ 4 ≤
        ((3 * 361) ^ 4 * q ^ 8 * r₂) * (24093 * r₂ ^ 7) := by
      calc ((3 * 361) ^ 4 * q ^ 8 * r₂) * p ^ 4
          = (3 * 361) ^ 4 * p ^ 4 * q ^ 8 * r₂ := by ring
        _ ≤ (3 * 361) ^ 4 * p ^ 4 * q ^ 8 * (24 * ((k + 1) ^ 2 * t ^ 4) ^ 2) :=
            Nat.mul_le_mul_left _ hr2_Y
        _ = 24 * ((3 * 361) * ((k + 1) * p)) ^ 4 * (t * q) ^ 8 := by ring
        _ ≤ 24 * ((4 * 381) * q ^ 2) ^ 4 * (2 * r₂) ^ 8 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hkp1 4))
              (Nat.pow_le_pow_left htq_le 8)
        _ = (24 * (4 * 381) ^ 4 * 2 ^ 8) * (q ^ 8 * r₂ ^ 8) := by ring
        _ ≤ (24093 * (3 * 361) ^ 4) * (q ^ 8 * r₂ ^ 8) := Nat.mul_le_mul_right _ hcoef
        _ = ((3 * 361) ^ 4 * q ^ 8 * r₂) * (24093 * r₂ ^ 7) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · left
    have hr2_X : r₂ ≤ 24 * ((k + 1) * b₁ ^ 2) ^ 2 := by omega
    have hr1_25 : 25 * (b₁ * q * u) ≤ 31 * r₁ ^ 2 := by rw [← hb1]; nlinarith only [hr1_5]
    have hcoef : 24 * (4 * 381) ^ 2 * 31 ^ 4 ≤ 113 * (3 * 361) ^ 2 * 25 ^ 4 := by norm_num
    have hmul : ((3 * 361) ^ 2 * 25 ^ 4 * q ^ 4) * (p ^ 2 * u ^ 4 * r₂) ≤
        ((3 * 361) ^ 2 * 25 ^ 4 * q ^ 4) * (113 * r₁ ^ 8) := by
      calc ((3 * 361) ^ 2 * 25 ^ 4 * q ^ 4) * (p ^ 2 * u ^ 4 * r₂)
          = (3 * 361) ^ 2 * 25 ^ 4 * p ^ 2 * q ^ 4 * u ^ 4 * r₂ := by ring
        _ ≤ (3 * 361) ^ 2 * 25 ^ 4 * p ^ 2 * q ^ 4 * u ^ 4 * (24 * ((k + 1) * b₁ ^ 2) ^ 2) :=
            Nat.mul_le_mul_left _ hr2_X
        _ = 24 * ((3 * 361) * ((k + 1) * p)) ^ 2 * (25 * (b₁ * q * u)) ^ 4 := by ring
        _ ≤ 24 * ((4 * 381) * q ^ 2) ^ 2 * (31 * r₁ ^ 2) ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hkp1 2))
              (Nat.pow_le_pow_left hr1_25 4)
        _ = (24 * (4 * 381) ^ 2 * 31 ^ 4) * (q ^ 4 * r₁ ^ 8) := by ring
        _ ≤ (113 * (3 * 361) ^ 2 * 25 ^ 4) * (q ^ 4 * r₁ ^ 8) := Nat.mul_le_mul_right _ hcoef
        _ = ((3 * 361) ^ 2 * 25 ^ 4 * q ^ 4) * (113 * r₁ ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem res4_poly_bounds {k b c₀ : ℤ} (hk : 3 ≤ k) (hb : 1 ≤ b) (hc₀ : 1 ≤ c₀) :
    let M : ℤ := b * c₀ ^ 2
    let N : ℤ := c₀ ^ 2 + c₀ + 1
    let U₄ : ℤ := M * (N - M)
    let v₄ : ℤ := N ^ 2 - M ^ 2 * (k + 1)
    let Res₄ : ℤ := v₄ ^ 2 - U₄ * v₄ + (k + 1) * U₄ ^ 2
    0 < Res₄ ∧ 9 * Res₄ ≤ 31 * k ^ 2 * b ^ 4 * c₀ ^ 8 := by
  intro M N U₄ v₄ Res₄
  have h4 : 4 * Res₄ = (2 * v₄ - U₄) ^ 2 + (4 * k + 3) * U₄ ^ 2 := by dsimp only [Res₄]; ring
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hRes_pos : 0 < Res₄ := by
    by_cases hU : U₄ = 0
    · have hNM : N = M := by
        have : M * (N - M) = 0 := hU
        rcases mul_eq_zero.mp this with hM0 | hsub
        · linarith only [hM_pos, hM0]
        · linarith only [hsub]
      have hv : v₄ = -k * M ^ 2 := by dsimp only [v₄]; rw [hNM]; ring
      have hv_ne : 2 * v₄ - U₄ ≠ 0 := by
        rw [hU, hv]
        have : 0 < k * M ^ 2 := mul_pos (by omega) (sq_pos_of_pos hM_pos)
        linarith only [this]
      have hsq : 0 < (2 * v₄ - U₄) ^ 2 := sq_pos_of_ne_zero hv_ne
      rw [hU] at h4 hsq; linarith only [h4, hsq]
    · have hU2 : 0 < U₄ ^ 2 := sq_pos_of_ne_zero hU
      have hk_pos : 0 < 4 * k + 3 := by omega
      nlinarith only [h4, sq_nonneg (2 * v₄ - U₄), mul_pos hk_pos hU2]
  have hN_le : N ≤ 3 * M := by
    have h1 : N ≤ 3 * c₀ ^ 2 := by dsimp only [N]; nlinarith only [hc₀]
    have h2 : c₀ ^ 2 ≤ M := by
      dsimp only [M]; have := mul_le_mul_of_nonneg_right hb (sq_nonneg c₀); linarith only [this]
    linarith only [h1, h2]
  have hRes_exp : Res₄ = M ^ 4 * (k + 1) ^ 2 +
      (N ^ 4 - M * N ^ 3 - 3 * M ^ 2 * N ^ 2 - 4 * M ^ 3 * N) -
      (k - 3) * (M ^ 2 * N ^ 2 + M ^ 3 * N) := by
    dsimp only [Res₄, U₄, v₄]; ring
  have hfac : 15 * M ^ 4 - (N ^ 4 - M * N ^ 3 - 3 * M ^ 2 * N ^ 2 - 4 * M ^ 3 * N) =
      (3 * M - N) * (5 * M ^ 3 + 3 * M ^ 2 * N + 2 * M * N ^ 2 + N ^ 3) := by ring
  have hN_part : N ^ 4 - M * N ^ 3 - 3 * M ^ 2 * N ^ 2 - 4 * M ^ 3 * N ≤ 15 * M ^ 4 := by
    have h1 : 0 ≤ 3 * M - N := by linarith only [hN_le]
    have h2 : 0 ≤ 5 * M ^ 3 + 3 * M ^ 2 * N + 2 * M * N ^ 2 + N ^ 3 := by positivity
    have := mul_nonneg h1 h2
    linarith only [hfac, this]
  have hk_drop : 0 ≤ (k - 3) * (M ^ 2 * N ^ 2 + M ^ 3 * N) :=
    mul_nonneg (by omega) (by positivity)
  have hM4_nn : 0 ≤ M ^ 4 := by positivity
  have hk1 : 9 * (k + 1) ^ 2 ≤ 16 * k ^ 2 := by nlinarith only [hk]
  have hk0 : 9 ≤ k ^ 2 := by nlinarith only [hk]
  have h1 := mul_le_mul_of_nonneg_left hk1 hM4_nn
  have h2 := mul_le_mul_of_nonneg_right hk0 hM4_nn
  have hM4_eq : 31 * k ^ 2 * b ^ 4 * c₀ ^ 8 = 31 * k ^ 2 * M ^ 4 := by dsimp only [M]; ring
  refine ⟨hRes_pos, ?_⟩
  rw [hM4_eq]
  linarith only [hRes_exp, hN_part, hk_drop, h1, h2]

/-- Algebraic core of `c2_resultant_Res4`: works uniformly for `d = 1` and `d = 2`, proving
`(t : ℤ) ∣ Res₄`, `0 < Res₄`, and `9 * Res₄ ≤ 31 * k^2 * b^4 * c₀^8`. -/
theorem c2_resultant_Res4_dvd
    {p q r₁ r₂ t k b c₀ d : ℕ} (hk3 : 3 ≤ k) (hb1 : 1 ≤ b) (hc₀1 : 1 ≤ c₀) (hd : d = 1 ∨ d = 2)
    (hk : q ^ 2 + q + 1 = k * p) (ht_r1 : t ∣ r₁ ^ 2 + r₁ + 1)
    (hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂) (hb_eq : r₂ ^ 2 + r₂ + 1 = b * q * r₁ ^ d)
    (ht_p1 : t ∣ p + 1) :
    let M : ℤ := (b : ℤ) * (c₀ : ℤ) ^ 2
    let N : ℤ := (c₀ : ℤ) ^ 2 + (c₀ : ℤ) + 1
    let U₄ : ℤ := M * (N - M)
    let v₄ : ℤ := N ^ 2 - M ^ 2 * ((k : ℤ) + 1)
    let Res₄ : ℤ := v₄ ^ 2 - U₄ * v₄ + ((k : ℤ) + 1) * U₄ ^ 2
    (t : ℤ) ∣ Res₄ ∧ 0 < Res₄ ∧ 9 * Res₄ ≤ 31 * (k : ℤ) ^ 2 * (b : ℤ) ^ 4 * (c₀ : ℤ) ^ 8 := by
  intro M N U₄ v₄ Res₄
  have hQ1 : (t : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (t : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr ht_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  set R : ℤ := (r₁ : ℤ) ^ d
  have hR_phi3 : (t : ℤ) ∣ R ^ 2 + R + 1 := by
    have ht_r1z : (t : ℤ) ∣ (r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1 := Int.ofNat_dvd.mpr ht_r1
    rcases hd with rfl | rfl
    · simpa only [R, pow_one] using ht_r1z
    · have hid : R ^ 2 + R + 1 = ((r₁ : ℤ) ^ 2 + (r₁ : ℤ) + 1) * ((r₁ : ℤ) ^ 2 - (r₁ : ℤ) + 1) := by
        dsimp only [R]; ring
      rw [hid]; exact dvd_mul_of_dvd_left ht_r1z _
  have hcr2 : (t : ℤ) ∣ (c₀ : ℤ) * (r₂ : ℤ) - 1 := by
    have htz : (t : ℤ) ^ 2 + (t : ℤ) + 1 = (c₀ : ℤ) * (r₂ : ℤ) := by exact_mod_cast hc₀_eq
    refine ⟨(t : ℤ) + 1, ?_⟩; linarith
  have hMqR : (t : ℤ) ∣ M * (q : ℤ) * R - N := by
    have hbz : (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 = (b : ℤ) * (q : ℤ) * R := by
      dsimp only [R]; exact_mod_cast hb_eq
    have hid : M * (q : ℤ) * R - N =
        ((c₀ : ℤ) * (r₂ : ℤ) - 1) * ((c₀ : ℤ) * (r₂ : ℤ) + 1 + (c₀ : ℤ)) := by
      dsimp only [M, N]
      have : (c₀ : ℤ) ^ 2 * ((r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1) = (c₀ : ℤ) ^ 2 * ((b : ℤ) * (q : ℤ) * R) :=
        congrArg ((c₀ : ℤ) ^ 2 * ·) hbz
      linarith
    rw [hid]; exact dvd_mul_of_dvd_left hcr2 _
  have hQ2 : (t : ℤ) ∣ M ^ 2 * (q : ℤ) ^ 2 + M * N * (q : ℤ) + N ^ 2 := by
    have hid : M ^ 2 * (q : ℤ) ^ 2 + M * N * (q : ℤ) + N ^ 2 =
        (M * (q : ℤ)) ^ 2 * (R ^ 2 + R + 1) -
        (M * (q : ℤ) * R - N) * (M * (q : ℤ) * R + N + M * (q : ℤ)) := by ring
    rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hR_phi3 _) (dvd_mul_of_dvd_left hMqR _)
  have hL : (t : ℤ) ∣ U₄ * (q : ℤ) + v₄ := by
    have hid : U₄ * (q : ℤ) + v₄ = (M ^ 2 * (q : ℤ) ^ 2 + M * N * (q : ℤ) + N ^ 2) -
        M ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by dsimp only [U₄, v₄]; ring
    rw [hid]; exact dvd_sub hQ2 (dvd_mul_of_dvd_right hQ1 _)
  have hRes_dvd : (t : ℤ) ∣ Res₄ := by
    have hid : Res₄ = U₄ ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
        (U₄ * (q : ℤ) + v₄) * (v₄ - U₄ * (q : ℤ) - U₄) := by dsimp only [Res₄]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
  obtain ⟨hpos, hup⟩ := res4_poly_bounds (k := (k : ℤ)) (b := (b : ℤ)) (c₀ := (c₀ : ℤ))
    (by exact_mod_cast hk3) (by exact_mod_cast hb1) (by exact_mod_cast hc₀1)
  exact ⟨hRes_dvd, hpos, hup⟩

/-- **[`C2` Resultant `Res4` (`d ∈ {1, 2}`)]**:
From `q^2 + q + 1 = k * p`, `t ∣ r₁^2 + r₁ + 1`, `t^2 + t + 1 = c₀ * r₂`,
`r₂^2 + r₂ + 1 = b * q * r₁^d`, `t ∣ p + 1` (`d ∈ {1, 2}`, `19 ≤ q`, `5 ≤ t`, `3 ≤ k`,
`1 ≤ b`, `1 ≤ c₀`), obtains `p ^ 2 * r₁ ^ (4 * d) ≤ 44 * t ^ 15`. -/
theorem c2_resultant_Res4
    {p q r₁ r₂ t k b c₀ d : ℕ} (hq19 : 19 ≤ q) (ht5 : 5 ≤ t) (hk3 : 3 ≤ k)
    (hb1 : 1 ≤ b) (hc₀1 : 1 ≤ c₀) (hd : d = 1 ∨ d = 2)
    (hk : q ^ 2 + q + 1 = k * p) (ht_r1 : t ∣ r₁ ^ 2 + r₁ + 1)
    (hc₀_eq : t ^ 2 + t + 1 = c₀ * r₂) (hb_eq : r₂ ^ 2 + r₂ + 1 = b * q * r₁ ^ d)
    (ht_p1 : t ∣ p + 1) :
    p ^ 2 * r₁ ^ (4 * d) ≤ 44 * t ^ 15 := by
  have hr1_2 : 2 ≤ r₁ := by
    have hge5 : 5 ≤ r₁ ^ 2 + r₁ + 1 := le_trans ht5 (Nat.le_of_dvd (by positivity) ht_r1)
    nlinarith only [hge5]
  have hr2_6 : 6 ≤ r₂ := by
    have hr1d : 2 ≤ r₁ ^ d := by
      rcases hd with rfl | rfl
      · simpa using hr1_2
      · nlinarith only [hr1_2]
    have hge38 : 38 ≤ r₂ ^ 2 + r₂ + 1 := by
      rw [hb_eq]
      have : 1 * 19 * 2 ≤ b * q * r₁ ^ d := Nat.mul_le_mul (Nat.mul_le_mul hb1 hq19) hr1d
      omega
    nlinarith only [hge38]
  obtain ⟨hRes_dvd, hRes_pos, hRes_le⟩ :=
    c2_resultant_Res4_dvd hk3 hb1 hc₀1 hd hk ht_r1 hc₀_eq hb_eq ht_p1
  have h9t : 9 * t ≤ 31 * k ^ 2 * b ^ 4 * c₀ ^ 8 := by
    have hle := Int.le_of_dvd hRes_pos hRes_dvd
    have hZ : 9 * (t : ℤ) ≤ 31 * (k : ℤ) ^ 2 * (b : ℤ) ^ 4 * (c₀ : ℤ) ^ 8 :=
      le_trans (by linarith only [hle]) hRes_le
    exact_mod_cast hZ
  have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
  have hr2_36 : 36 * (b * q * r₁ ^ d) ≤ 43 * r₂ ^ 2 := by rw [← hb_eq]; nlinarith only [hr2_6]
  have ht25 : 25 * (c₀ * r₂) ≤ 31 * t ^ 2 := by rw [← hc₀_eq]; nlinarith only [ht5]
  have hbc : (36 * 25 ^ 2) * (b * c₀ ^ 2 * q * r₁ ^ d) ≤ (43 * 31 ^ 2) * t ^ 4 := by
    calc (36 * 25 ^ 2) * (b * c₀ ^ 2 * q * r₁ ^ d)
        = 25 ^ 2 * c₀ ^ 2 * (36 * (b * q * r₁ ^ d)) := by ring
      _ ≤ 25 ^ 2 * c₀ ^ 2 * (43 * r₂ ^ 2) := Nat.mul_le_mul_left _ hr2_36
      _ = 43 * (25 * (c₀ * r₂)) ^ 2 := by ring
      _ ≤ 43 * (31 * t ^ 2) ^ 2 := Nat.mul_le_mul_left 43 (Nat.pow_le_pow_left ht25 2)
      _ = (43 * 31 ^ 2) * t ^ 4 := by ring
  have hcoef : 31 * 381 ^ 2 * (43 * 31 ^ 2) ^ 4 ≤ 44 * 9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4 := by
    norm_num
  have hpow4 := Nat.pow_le_pow_left hbc 4
  have hpow2 := Nat.pow_le_pow_left hq361 2
  have hr1_4d : (r₁ ^ d) ^ 4 = r₁ ^ (4 * d) := by rw [← pow_mul, mul_comm d 4]
  have hmul : (9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * t) * (p ^ 2 * r₁ ^ (4 * d)) ≤
      (9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * t) * (44 * t ^ 15) := by
    calc (9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * t) * (p ^ 2 * r₁ ^ (4 * d))
        = 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * p ^ 2 * r₁ ^ (4 * d) * (9 * t) := by ring
      _ ≤ 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * p ^ 2 * r₁ ^ (4 * d) * (31 * k ^ 2 * b ^ 4 * c₀ ^ 8) :=
          Nat.mul_le_mul_left _ h9t
      _ = 31 * (361 * (k * p)) ^ 2 * ((36 * 25 ^ 2) * (b * c₀ ^ 2 * q * r₁ ^ d)) ^ 4 := by
          rw [← hr1_4d]; ring
      _ ≤ 31 * (381 * q ^ 2) ^ 2 * ((43 * 31 ^ 2) * t ^ 4) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 31 hpow2) hpow4
      _ = (31 * 381 ^ 2 * (43 * 31 ^ 2) ^ 4) * (q ^ 4 * t ^ 16) := by ring
      _ ≤ (44 * 9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4) * (q ^ 4 * t ^ 16) := Nat.mul_le_mul_right _ hcoef
      _ = (9 * 361 ^ 2 * (36 * 25 ^ 2) ^ 4 * q ^ 4 * t) * (44 * t ^ 15) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end Strategy.Proofs
