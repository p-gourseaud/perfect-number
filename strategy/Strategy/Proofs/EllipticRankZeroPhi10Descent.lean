module

public import Strategy.CanonicalForm
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.RadicalAndSpoof

/-!
# Pure-`ℤ` Rank-0 Fermat Infinite Descent on `E_5 : W² = U⁴ + 50 U² V² + 125 V⁴`

Unconditionally proves (pure `ℕ`/`ℤ`, self-contained, no elliptic-curve library):
1. `coprime_mul_eq_125_mul_fourth`: coprime factorization of `P * Q = 125 * V ^ 4`;
2. `quartic_E5_mod32_and_mod4_contra`: mod-32 and mod-8 obstructions on the 2-isogeny quartics;
3. `fermat_descent_E5_quartic`: `∀ V U W, 0 < V → W ^ 2 ≠ U ^ 4 + 50 * U ^ 2 * V ^ 2 + 125 * V ^ 4`;
4. `phi10_and_phi5_ne_five_mul_sq`: eliminates `Φ₁₀(x) = 5 * y ^ 2` (`x ≠ -1`) and `Φ₅(x) = 5 * y ^ 2` (`x ≠ 1`);
5. `sigma_prime_pow_four_ne_five_pow_mul_sq`: for every prime `q ≥ 5`, `σ 1 (q ^ 4) ≠ 5 ^ a * y ^ 2`;
6. `opn_alpha_nine_sA_sB_lower_bounds`: for every OPN with `P.α = 9`, `11 ≤ s_A ∧ 11 ≤ s_B ∧ 341 ≤ P.s ∧ 2 ≤ omega P.s`;
7. `descartesSpoof_elliptic_E5_filter`: anti-spoof and edge-case certification.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Section 1 — Coprime fourth-power factorization (`P * Q = 125 * V ^ 4`) -/

private theorem eq_fourth_of_coprime_mul {X Y V : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hcop : Nat.Coprime X Y) (hEq : X * Y = V ^ 4) :
    X = (∏ q ∈ X.primeFactors, q ^ (X.factorization q / 4)) ^ 4 := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX.ne']
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [← pow_mul]; congr 1
  have hqY : Y.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hq_Y ↦
    (Nat.prime_of_mem_primeFactors hq).not_dvd_one
      (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hq_Y)
  have hsum := congrArg (fun z ↦ z.factorization q) hEq
  rw [Nat.factorization_mul hX.ne' hY.ne', Nat.factorization_pow, FunLike.coe_add,
    Pi.add_apply, hqY, add_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hsum; omega

private theorem coprime_mul_eq_125_mul_fourth_left {P Q V : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hV : 0 < V)
    (hcop : Nat.Coprime P Q) (h5nQ : ¬ (5 ∣ Q)) (hEq : P * Q = 125 * V ^ 4) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ ¬ (5 ∣ n) ∧ m * n = V ∧
      P = 125 * m ^ 4 ∧ Q = n ^ 4 := by
  obtain ⟨P', hP'⟩ := (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5nQ).pow_left 3).dvd_of_dvd_mul_right ⟨V ^ 4, hEq⟩
  have hP'_pos : 0 < P' := by omega
  have hcop' : Nat.Coprime P' Q := (Nat.coprime_mul_iff_left.mp (hP' ▸ hcop)).2
  have hmul' : P' * Q = V ^ 4 := Nat.mul_left_cancel (by decide : 0 < 125) (by rw [← mul_assoc, ← hP', hEq])
  set m := ∏ q ∈ P'.primeFactors, q ^ (P'.factorization q / 4)
  set n := ∏ q ∈ Q.primeFactors, q ^ (Q.factorization q / 4)
  have hm : P' = m ^ 4 := eq_fourth_of_coprime_mul hP'_pos hQ hcop' hmul'
  have hn : Q = n ^ 4 := eq_fourth_of_coprime_mul hQ hP'_pos hcop'.symm (by rwa [mul_comm])
  have hmn : m * n = V := Nat.pow_left_injective (by decide : 4 ≠ 0) (by dsimp only; rw [mul_pow, ← hm, ← hn, hmul'])
  have hcop_mn : Nat.Coprime m n := Nat.coprime_of_dvd fun r hr hrm hrn ↦ hr.not_dvd_one (by
    rw [← hcop'.gcd_eq_one, hm, hn]; exact Nat.dvd_gcd (dvd_pow hrm (by decide)) (dvd_pow hrn (by decide)))
  exact ⟨m, n, Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmn; omega,
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmn; omega, hcop_mn,
    fun h5n ↦ h5nQ (by rw [hn]; exact dvd_pow h5n (by decide)), hmn, by rw [hP', hm], hn⟩

theorem coprime_mul_eq_125_mul_fourth {P Q V : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hV : 0 < V)
    (hcop : Nat.Coprime P Q) (hEq : P * Q = 125 * V ^ 4) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ ¬ (5 ∣ n) ∧ m * n = V ∧
      ((P = 125 * m ^ 4 ∧ Q = n ^ 4) ∨ (P = n ^ 4 ∧ Q = 125 * m ^ 4)) := by
  by_cases h5P : 5 ∣ P
  · obtain ⟨m, n, hm, hn, hc, h5n, hmn, h1, h2⟩ := coprime_mul_eq_125_mul_fourth_left hP hQ hV hcop
      (fun h5Q ↦ (by decide : Nat.Prime 5).not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h5P h5Q)) hEq
    exact ⟨m, n, hm, hn, hc, h5n, hmn, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨m, n, hm, hn, hc, h5n, hmn, h1, h2⟩ :=
      coprime_mul_eq_125_mul_fourth_left hQ hP hV hcop.symm h5P (by rwa [mul_comm])
    exact ⟨m, n, hm, hn, hc, h5n, hmn, Or.inr ⟨h2, h1⟩⟩

/-! ### Section 2 — Modular obstructions (`mod 32`, `mod 16`, `mod 8`) -/

private theorem sq_mod_eight_cases (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]; have hlt := Nat.mod_lt n (by decide : 0 < 8); interval_cases (n % 8) <;> decide

private theorem odd_sq_eq_one_add_eight_mul {a : ℕ} (ha : Odd a) : ∃ α : ℕ, a ^ 2 = 1 + 8 * α := by
  rcases ha with ⟨k, rfl⟩; rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
  exact ⟨t, by have : k * (k + 1) = 2 * t := by omega
               calc (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) := by ring
                 _ = 1 + 8 * t := by rw [this]; ring⟩

private theorem four_mul_odd_sq_ne_E5_odd {a b n : ℕ} (ha : Odd a) (hb : Odd b) (hn : Odd n) :
    4 * n ^ 2 ≠ b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 := by
  intro hEq
  obtain ⟨α, hα⟩ := odd_sq_eq_one_add_eight_mul ha; obtain ⟨β, hβ⟩ := odd_sq_eq_one_add_eight_mul hb
  obtain ⟨γ, hγ⟩ := odd_sq_eq_one_add_eight_mul hn
  rw [show 4 * n ^ 2 = 4 + 32 * γ by rw [hγ]; ring,
      show b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 =
        16 * (11 + 150 * α + 26 * β + 200 * α * β + 500 * α ^ 2 + 4 * β ^ 2) by
        rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, hα, hβ]; ring] at hEq
  omega

theorem quartic_E5_mod32_and_mod4_contra :
    (∀ a b n : ℕ, Odd a → Odd b → 4 * n ^ 2 + 125 * a ^ 4 + b ^ 4 ≠ 50 * a ^ 2 * b ^ 2) ∧
    (∀ a b n : ℕ, Odd n → Nat.Coprime a b → n ^ 2 + 125 * a ^ 4 + b ^ 4 ≠ 50 * a ^ 2 * b ^ 2) := by
  constructor
  · intro a b n ha hb hEq
    obtain ⟨α, hα⟩ := odd_sq_eq_one_add_eight_mul ha; obtain ⟨β, hβ⟩ := odd_sq_eq_one_add_eight_mul hb
    have hZ : 4 * (n : ℤ) ^ 2 + 125 * ((a : ℤ) ^ 2) ^ 2 + ((b : ℤ) ^ 2) ^ 2 = 50 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      have hc : ((4 * n ^ 2 + 125 * a ^ 4 + b ^ 4 : ℕ) : ℤ) = ((50 * a ^ 2 * b ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hEq
      push_cast at hc
      linarith [show (a : ℤ) ^ 4 = ((a : ℤ) ^ 2) ^ 2 by ring, show (b : ℤ) ^ 4 = ((b : ℤ) ^ 2) ^ 2 by ring]
    rw [show (a : ℤ) ^ 2 = 1 + 8 * (α : ℤ) by exact_mod_cast hα,
        show (b : ℤ) ^ 2 = 1 + 8 * (β : ℤ) by exact_mod_cast hβ] at hZ
    set M : ℤ := -3 - 50 * α + 12 * β + 100 * α * β - 250 * α ^ 2 - 2 * β ^ 2
    have h4 : 4 * (n : ℤ) ^ 2 = 4 * (5 + 8 * M) := by dsimp only [M]; linarith
    have hnZ : (n : ℤ) ^ 2 = 5 + 8 * M := by omega
    have hmod : n ^ 2 % 8 = 5 := by
      have hz : ((n ^ 2 % 8 : ℕ) : ℤ) = 5 := by rw [Int.natCast_emod, Nat.cast_pow, hnZ]; omega
      exact_mod_cast hz
    rcases sq_mod_eight_cases n with h0 | h1 | h4' <;> omega
  · intro a b n hn hcop hEq
    obtain ⟨γ, hγ⟩ := odd_sq_eq_one_add_eight_mul hn
    rcases Nat.even_or_odd a with haE | haO <;> rcases Nat.even_or_odd b with hbE | hbO
    · have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp haE) (even_iff_two_dvd.mp hbE)
      rw [hcop.gcd_eq_one] at h2; omega
    · rcases even_iff_two_dvd.mp haE with ⟨k, rfl⟩; obtain ⟨β, hβ⟩ := odd_sq_eq_one_add_eight_mul hbO
      rw [show n ^ 2 + 125 * (2 * k) ^ 4 + b ^ 4 = 2 + 8 * (γ + 250 * k ^ 4 + 2 * β + 8 * β ^ 2) by
            rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hγ, hβ]; ring,
          show 50 * (2 * k) ^ 2 * b ^ 2 = 8 * (25 * k ^ 2 * (1 + 8 * β)) by rw [hβ]; ring] at hEq; omega
    · rcases even_iff_two_dvd.mp hbE with ⟨k, rfl⟩; obtain ⟨α, hα⟩ := odd_sq_eq_one_add_eight_mul haO
      rw [show n ^ 2 + 125 * a ^ 4 + (2 * k) ^ 4 = 6 + 8 * (γ + 15 + 250 * α + 1000 * α ^ 2 + 2 * k ^ 4) by
            rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, hγ, hα]; ring,
          show 50 * a ^ 2 * (2 * k) ^ 2 = 8 * (25 * k ^ 2 * (1 + 8 * α)) by rw [hα]; ring] at hEq; omega
    · obtain ⟨α, hα⟩ := odd_sq_eq_one_add_eight_mul haO; obtain ⟨β, hβ⟩ := odd_sq_eq_one_add_eight_mul hbO
      rw [show n ^ 2 + 125 * a ^ 4 + b ^ 4 = 7 + 8 * (γ + 15 + 250 * α + 1000 * α ^ 2 + 2 * β + 8 * β ^ 2) by
            rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, hγ, hα, hβ]; ring,
          show 50 * a ^ 2 * b ^ 2 = 2 + 8 * (6 + 50 * α + 50 * β + 400 * α * β) by rw [hα, hβ]; ring] at hEq; omega

/-! ### Section 3 — Fermat infinite descent on `E_5 : W² = U⁴ + 50 U² V² + 125 V⁴` -/

private theorem natAbs_sub_cases (x y : ℕ) :
    x + ((x : ℤ) - (y : ℤ)).natAbs = y ∨ x = y + ((x : ℤ) - (y : ℤ)).natAbs := by
  by_cases h : y ≤ x
  · right; have := Int.natAbs_of_nonneg (show 0 ≤ (x : ℤ) - (y : ℤ) by omega); omega
  · left
    have : (((x : ℤ) - (y : ℤ)).natAbs : ℤ) = (y : ℤ) - (x : ℤ) := by
      rw [← Int.natAbs_neg, neg_sub]; exact Int.natAbs_of_nonneg (by omega)
    omega

private theorem sub_mul_add_add_sq {C X : ℕ} (h : X ≤ C) : (C - X) * (C + X) + X ^ 2 = C ^ 2 := by
  have hZ : ((C - X : ℕ) : ℤ) * ((C + X : ℕ) : ℤ) + (X : ℤ) ^ 2 = (C : ℤ) ^ 2 := by
    rw [Nat.cast_sub h, Nat.cast_add]; ring
  exact_mod_cast hZ

private theorem not_dvd_of_dvd_125_pow_four {r U V X : ℕ} (hr : r.Prime) (hcop : Nat.Coprime U V)
    (h5U : ¬ (5 ∣ U)) (hXV : X ∣ V) (hrU : r ∣ U) (hr125 : r ∣ 5 ^ 3 * X ^ 4) : False := by
  rcases hr.dvd_mul.mp hr125 with hr5p | hrX4
  · exact h5U (((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hr5p)) ▸ hrU)
  · exact hr.not_dvd_one
      (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrU (dvd_trans (hr.dvd_of_dvd_pow hrX4) hXV))

private theorem half_diff_sum_of_sq_eq_add_500 {A W V : ℕ} (hV : 0 < V)
    (hEq : A ^ 2 = W ^ 2 + 500 * V ^ 4) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ P + Q = A ∧ P + W = Q ∧ P * Q = 125 * V ^ 4 := by
  have hW_lt : W < A := by
    have : 0 < 500 * V ^ 4 := Nat.mul_pos (by decide) (pow_pos hV 4)
    by_contra hle; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2; omega
  have hpar : A % 2 = W % 2 := by
    have h2 : (A % 2) ^ 2 % 2 = (W % 2) ^ 2 % 2 := by rw [← Nat.pow_mod, ← Nat.pow_mod, hEq]; omega
    have hA : A % 2 = 0 ∨ A % 2 = 1 := by omega
    have hW : W % 2 = 0 ∨ W % 2 = 1 := by omega
    rcases hA with hA | hA <;> rcases hW with hW | hW <;> rw [hA, hW] at h2 <;> omega
  refine ⟨(A - W) / 2, (A + W) / 2, by omega, by omega, by omega, by omega, ?_⟩
  have h2P : 2 * ((A - W) / 2) = A - W := by omega
  have h2Q : 2 * ((A + W) / 2) = A + W := by omega
  have := sub_mul_add_add_sq hW_lt.le
  exact Nat.mul_left_cancel (by decide : 0 < 4) (by
    calc 4 * (((A - W) / 2) * ((A + W) / 2)) = (2 * ((A - W) / 2)) * (2 * ((A + W) / 2)) := by ring
      _ = 4 * (125 * V ^ 4) := by rw [h2P, h2Q]; omega)

private theorem not_five_dvd_of_E5_coprime {U V W : ℕ} (hV : 0 < V)
    (hcop : Nat.Coprime U V) (hEq : W ^ 2 = U ^ 4 + 50 * U ^ 2 * V ^ 2 + 125 * V ^ 4) :
    ¬ (5 ∣ U) := fun h5U ↦ by
  have h5p : Nat.Prime 5 := by decide
  have h5nV : ¬ (5 ∣ V) := fun h5V ↦ h5p.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h5U h5V)
  rcases h5U with ⟨u, rfl⟩; set R := 5 * u ^ 4 + 10 * u ^ 2 * V ^ 2 + V ^ 4
  have hR_pos : 0 < R := by have := pow_pos hV 4; dsimp only [R]; omega
  have h5nR : ¬ (5 ∣ R) := fun h5R ↦ h5nV (h5p.dvd_of_dvd_pow
    ((Nat.dvd_add_right ⟨u ^ 4 + 2 * u ^ 2 * V ^ 2, by ring⟩).mp h5R))
  have hfact := congrArg (fun x ↦ x.factorization 5) (show W ^ 2 = 5 ^ 3 * R by dsimp only [R]; rw [hEq]; ring)
  rw [Nat.factorization_pow, Nat.factorization_mul (by decide) hR_pos.ne', h5p.factorization_pow,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h5nR, add_zero] at hfact; omega

private theorem E5_pas1 {U V W : ℕ} (hV : 0 < V) (hcop : Nat.Coprime U V) (h5U : ¬ (5 ∣ U))
    (hEq : W ^ 2 = U ^ 4 + 50 * U ^ 2 * V ^ 2 + 125 * V ^ 4) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m * n = V ∧
      U ^ 2 + 25 * m ^ 2 * n ^ 2 = 125 * m ^ 4 + n ^ 4 := by
  obtain ⟨P, Q, hP, hQ, hPQ_add, _, hPQ_mul⟩ :=
    half_diff_sum_of_sq_eq_add_500 hV (show (U ^ 2 + 25 * V ^ 2) ^ 2 = W ^ 2 + 500 * V ^ 4 by rw [hEq]; ring)
  have hPQ_cop : Nat.Coprime P Q := Nat.coprime_of_dvd fun r hr hrP hrQ ↦ by
    have hrA : r ∣ U ^ 2 + 25 * V ^ 2 := hPQ_add ▸ dvd_add hrP hrQ
    have hr125 : r ∣ 5 ^ 3 * V ^ 4 := by have : r ∣ P * Q := dvd_mul_of_dvd_left hrP Q; rwa [hPQ_mul] at this
    rcases hr.dvd_mul.mp hr125 with hr5p | hrV4
    · have hr5 : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hr5p)
      exact h5U ((by decide : Nat.Prime 5).dvd_of_dvd_pow ((Nat.dvd_add_left ⟨5 * V ^ 2, by ring⟩).mp (hr5 ▸ hrA)))
    · have hrV : r ∣ V := hr.dvd_of_dvd_pow hrV4
      have hrU : r ∣ U := hr.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hrV (by decide)) 25)).mp hrA)
      exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrU hrV)
  obtain ⟨m, n, hm, hn, hmn_cop, _, hmn, hcases⟩ := coprime_mul_eq_125_mul_fourth hP hQ hV hPQ_cop hPQ_mul
  refine ⟨m, n, hm, hn, hmn_cop, hmn, ?_⟩
  have hsum : P + Q = 125 * m ^ 4 + n ^ 4 := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  calc U ^ 2 + 25 * m ^ 2 * n ^ 2 = U ^ 2 + 25 * (m * n) ^ 2 := by ring
    _ = 125 * m ^ 4 + n ^ 4 := by rw [hmn, ← hPQ_add, hsum]

private theorem E5_pas2_even_m {U V m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcopUV : Nat.Coprime U V) (h5U : ¬ (5 ∣ U))
    (hmn_cop : Nat.Coprime m n) (hmn : m * n = V) (hmE : Even m)
    (hEq : U ^ 2 + 25 * m ^ 2 * n ^ 2 = 125 * m ^ 4 + n ^ 4) :
    ∃ a b : ℕ, 0 < a ∧ a < V ∧ n ^ 2 = b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 := by
  rcases even_iff_two_dvd.mp hmE with ⟨m₁, hm1_eq⟩; have hm1_pos : 0 < m₁ := by omega
  have hnO : Odd n := (Nat.even_or_odd n).resolve_left fun hnE ↦ by
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hmE) (even_iff_two_dvd.mp hnE); rw [hmn_cop.gcd_eq_one] at h2; omega
  set C := ((n ^ 2 : ℕ) - (50 * m₁ ^ 2 : ℕ) : ℤ).natAbs
  have hC2 : C ^ 2 = U ^ 2 + 500 * m₁ ^ 4 := by
    have hZ : (U : ℤ) ^ 2 + 25 * (2 * (m₁ : ℤ)) ^ 2 * (n : ℤ) ^ 2 = 125 * (2 * (m₁ : ℤ)) ^ 4 + (n : ℤ) ^ 4 := by
      have hc := congrArg (Nat.cast (R := ℤ)) hEq; rw [hm1_eq] at hc; push_cast at hc; exact hc
    have hCZ : (C : ℤ) ^ 2 = (U : ℤ) ^ 2 + 500 * (m₁ : ℤ) ^ 4 := by dsimp only [C]; rw [Int.natAbs_sq]; push_cast; linarith
    exact_mod_cast hCZ
  obtain ⟨R, S, hR, hS, hRS_add, hRS_sub, hRS_mul⟩ := half_diff_sum_of_sq_eq_add_500 hm1_pos hC2
  have hRS_cop : Nat.Coprime R S := Nat.coprime_of_dvd fun r hr hrR hrS ↦
    not_dvd_of_dvd_125_pow_four hr hcopUV h5U ⟨2 * n, by rw [← hmn, hm1_eq]; ring⟩
      ((Nat.dvd_add_right hrR).mp (hRS_sub ▸ hrS)) (by have : r ∣ R * S := dvd_mul_of_dvd_left hrR S; rwa [hRS_mul] at this)
  obtain ⟨a, b, ha, hb, hab_cop, _, hab, hcases⟩ := coprime_mul_eq_125_mul_fourth hR hS hm1_pos hRS_cop hRS_mul
  have hC_val : C = 125 * a ^ 4 + b ^ 4 := by rw [← hRS_add]; rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  rcases natAbs_sub_cases (n ^ 2) (50 * m₁ ^ 2) with hminus | hplus
  · exact absurd (by calc n ^ 2 + 125 * a ^ 4 + b ^ 4 = n ^ 2 + C := by rw [hC_val]; ring
      _ = 50 * a ^ 2 * b ^ 2 := by rw [hminus, ← hab]; ring) (quartic_E5_mod32_and_mod4_contra.2 a b n hnO hab_cop)
  · refine ⟨a, b, ha, ?_, by rw [hplus, show ((n ^ 2 : ℕ) - (50 * m₁ ^ 2 : ℕ) : ℤ).natAbs = C from rfl, hC_val, ← hab]; ring⟩
    have := Nat.le_mul_of_pos_right a hb; have := Nat.le_mul_of_pos_right m hn; omega

private theorem E5_pas2_odd_m {U V m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcopUV : Nat.Coprime U V) (h5U : ¬ (5 ∣ U)) (hmn : m * n = V) (hmO : Odd m)
    (hEq : U ^ 2 + 25 * m ^ 2 * n ^ 2 = 125 * m ^ 4 + n ^ 4) :
    ∃ a b : ℕ, 0 < a ∧ a < V ∧ (2 * n) ^ 2 = b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 := by
  set C := ((2 * n ^ 2 : ℕ) - (25 * m ^ 2 : ℕ) : ℤ).natAbs
  have hC2 : C ^ 2 = (2 * U) ^ 2 + 125 * m ^ 4 := by
    have hZ : (U : ℤ) ^ 2 + 25 * (m : ℤ) ^ 2 * (n : ℤ) ^ 2 = 125 * (m : ℤ) ^ 4 + (n : ℤ) ^ 4 := by exact_mod_cast hEq
    have hCZ : (C : ℤ) ^ 2 = (2 * (U : ℤ)) ^ 2 + 125 * (m : ℤ) ^ 4 := by dsimp only [C]; rw [Int.natAbs_sq]; push_cast; linarith
    exact_mod_cast hCZ
  have h2U_lt : 2 * U < C := by
    have : 0 < 125 * m ^ 4 := Nat.mul_pos (by decide) (pow_pos hm 4)
    by_contra hle; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2; omega
  have hRS_mul : (C - 2 * U) * (C + 2 * U) = 125 * m ^ 4 := by have := sub_mul_add_add_sq h2U_lt.le; omega
  have hRS_cop : Nat.Coprime (C - 2 * U) (C + 2 * U) := Nat.coprime_of_dvd fun r hr hrR hrS ↦ by
    have hr125 : r ∣ 5 ^ 3 * m ^ 4 := by have : r ∣ (C - 2 * U) * (C + 2 * U) := dvd_mul_of_dvd_left hrR _; rwa [hRS_mul] at this
    have hr_ne2 : r ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr ((by decide : Odd (5 ^ 3)).mul hmO.pow)) (even_iff_two_dvd.mpr (h2 ▸ hr125))
    have hrU : r ∣ U := (((Nat.coprime_primes hr Nat.prime_two).mpr hr_ne2).pow_right 2).dvd_of_dvd_mul_left
      ((Nat.dvd_add_right hrR).mp (by rwa [show C - 2 * U + 4 * U = C + 2 * U by omega]))
    exact not_dvd_of_dvd_125_pow_four hr hcopUV h5U ⟨n, hmn.symm⟩ hrU hr125
  obtain ⟨a, b, ha, hb, _, _, hab, hcases⟩ := coprime_mul_eq_125_mul_fourth (by omega) (by omega) hm hRS_cop hRS_mul
  have haO : Odd a := (Nat.even_or_odd a).resolve_left fun haE ↦ (Nat.not_even_iff_odd.mpr hmO) (hab ▸ haE.mul_right b)
  have hbO : Odd b := (Nat.even_or_odd b).resolve_left fun hbE ↦ (Nat.not_even_iff_odd.mpr hmO) (hab ▸ hbE.mul_left a)
  have h2C : 2 * C = 125 * a ^ 4 + b ^ 4 := by
    have hadd : (C - 2 * U) + (C + 2 * U) = 2 * C := by omega
    rw [← hadd]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  rcases natAbs_sub_cases (2 * n ^ 2) (25 * m ^ 2) with hminus | hplus
  · exact absurd (by calc 4 * n ^ 2 + 125 * a ^ 4 + b ^ 4 = 2 * (2 * n ^ 2 + C) := by rw [add_assoc, ← h2C]; ring
      _ = 50 * a ^ 2 * b ^ 2 := by rw [hminus, ← hab]; ring) (quartic_E5_mod32_and_mod4_contra.1 a b n haO hbO)
  · have h4n : 4 * n ^ 2 = b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 := by
      calc 4 * n ^ 2 = 2 * (25 * m ^ 2 + C) := by rw [← hplus]; ring
        _ = b ^ 4 + 50 * b ^ 2 * a ^ 2 + 125 * a ^ 4 := by rw [mul_add, h2C, ← hab]; ring
    have hnE : Even n := (Nat.even_or_odd n).resolve_right fun hnO ↦ four_mul_odd_sq_ne_E5_odd haO hbO hnO h4n
    have hn2 : 2 ≤ n := by rcases even_iff_two_dvd.mp hnE with ⟨k, rfl⟩; omega
    refine ⟨a, b, ha, ?_, by rw [← h4n]; ring⟩
    have := Nat.le_mul_of_pos_right a hb
    have : 2 * m ≤ m * n := by rw [mul_comm 2 m]; exact Nat.mul_le_mul_left m hn2
    omega

theorem fermat_descent_E5_quartic :
    ∀ V U W : ℕ, 0 < V → W ^ 2 ≠ U ^ 4 + 50 * U ^ 2 * V ^ 2 + 125 * V ^ 4 := by
  intro V; induction V using Nat.strong_induction_on with
  | ind V ih =>
    intro U W hV hEq
    set d := Nat.gcd U V; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right U hV
    by_cases hd1 : 1 < d
    · obtain ⟨U', hU'⟩ : d ∣ U := Nat.gcd_dvd_left U V
      obtain ⟨V', hV'⟩ : d ∣ V := Nat.gcd_dvd_right U V
      have hV'_pos : 0 < V' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hV'; omega
      obtain ⟨W', hW'⟩ : d ^ 2 ∣ W := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        ⟨U' ^ 4 + 50 * U' ^ 2 * V' ^ 2 + 125 * V' ^ 4, by rw [hEq, hU', hV']; ring⟩
      have hEq' : W' ^ 2 = U' ^ 4 + 50 * U' ^ 2 * V' ^ 2 + 125 * V' ^ 4 :=
        Nat.mul_left_cancel (pow_pos hd_pos 4) (by
          calc d ^ 4 * W' ^ 2 = W ^ 2 := by rw [hW']; ring
            _ = d ^ 4 * (U' ^ 4 + 50 * U' ^ 2 * V' ^ 2 + 125 * V' ^ 4) := by rw [hEq, hU', hV']; ring)
      exact ih V' (by rw [hV']; exact lt_mul_of_one_lt_left hV'_pos hd1) U' W' hV'_pos hEq'
    · have hcop : Nat.Coprime U V := by change d = 1; omega
      have h5U := not_five_dvd_of_E5_coprime hV hcop hEq
      obtain ⟨m, n, hm, hn, hmn_cop, hmn, hpas1⟩ := E5_pas1 hV hcop h5U hEq
      rcases Nat.even_or_odd m with hmE | hmO
      · obtain ⟨a, b, ha, ha_lt, hdesc⟩ := E5_pas2_even_m hm hn hcop h5U hmn_cop hmn hmE hpas1
        exact ih a ha_lt b n ha hdesc
      · obtain ⟨a, b, ha, ha_lt, hdesc⟩ := E5_pas2_odd_m hm hn hcop h5U hmn hmO hpas1
        exact ih a ha_lt b (2 * n) ha hdesc

/-! ### Section 4 — Elimination of `Φ₁₀(x) = 5 * y ^ 2` and `Φ₅(x) = 5 * y ^ 2` over `ℤ` -/

theorem phi10_and_phi5_ne_five_mul_sq :
    (∀ x y : ℤ, x ≠ -1 → x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ≠ 5 * y ^ 2) ∧
    (∀ x y : ℤ, x ≠ 1 → x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≠ 5 * y ^ 2) := by
  have habs4 : ∀ z : ℤ, |z| ^ 4 = z ^ 4 := fun z ↦ by rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hphi10 : ∀ x y : ℤ, x ≠ -1 → x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ≠ 5 * y ^ 2 := by
    intro x y hx hEq
    have h5_pow : (5 : ℤ) ∣ (x + 1) ^ 4 := ⟨y ^ 2 + x * (x ^ 2 + x + 1), by
      rw [show (x + 1) ^ 4 = (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) + 5 * x * (x ^ 2 + x + 1) by ring, hEq]; ring⟩
    have h5_nat : 5 ∣ (x + 1).natAbs ^ 4 := Int.natCast_dvd_natCast.mp (by
      rw [Nat.cast_pow, Int.natCast_natAbs, habs4]; exact h5_pow)
    obtain ⟨v, hv⟩ : (5 : ℤ) ∣ x + 1 := Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5_nat)
    have hx_eq : x = 5 * v - 1 := by omega
    have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr fun hv0 ↦ by rw [hv0] at hx_eq; omega
    have hid5 : 5 * ((2 - 5 * v) ^ 4 + 50 * (2 - 5 * v) ^ 2 * v ^ 2 + 125 * v ^ 4) = 5 * (4 * y) ^ 2 := by
      calc 5 * ((2 - 5 * v) ^ 4 + 50 * (2 - 5 * v) ^ 2 * v ^ 2 + 125 * v ^ 4)
          = 16 * ((5 * v - 1) ^ 4 - (5 * v - 1) ^ 3 + (5 * v - 1) ^ 2 - (5 * v - 1) + 1) := by ring
        _ = 5 * (4 * y) ^ 2 := by rw [← hx_eq, hEq]; ring
    have hE5Z : (4 * y) ^ 2 = (2 - 5 * v) ^ 4 + 50 * (2 - 5 * v) ^ 2 * v ^ 2 + 125 * v ^ 4 := by omega
    refine fermat_descent_E5_quartic v.natAbs (2 - 5 * v).natAbs (4 * y).natAbs hv_pos (Int.ofNat.inj ?_)
    change (((4 * y).natAbs ^ 2 : ℕ) : ℤ) = (((2 - 5 * v).natAbs ^ 4 + 50 * (2 - 5 * v).natAbs ^ 2 *
      v.natAbs ^ 2 + 125 * v.natAbs ^ 4 : ℕ) : ℤ)
    push_cast; rw [sq_abs, sq_abs, sq_abs, habs4, habs4]; exact hE5Z
  exact ⟨hphi10, fun x y hx hEq ↦ hphi10 (-x) y (by omega) (by rw [← hEq]; ring)⟩

/-! ### Section 5 — Elimination of `σ 1 (q ^ 4) = 5 ^ a * y ^ 2` for every prime `q ≥ 5` -/

private theorem sigma_one_prime_pow_four {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_one_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring

theorem sigma_prime_pow_four_ne_five_pow_mul_sq (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (a y : ℕ) : σ 1 (q ^ 4) ≠ 5 ^ a * y ^ 2 := by
  intro hEq; rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact no_sq_sigma_prime_pow_even_of_prime_ge_five (k := 5) hq hq5 (by decide) (by decide)
      (by calc σ 1 (q ^ (5 - 1)) = 5 ^ (b + b) * y ^ 2 := hEq
        _ = (5 ^ b * y) ^ 2 := by rw [pow_add]; ring)
  · have hN : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = 5 * (5 ^ b * y) ^ 2 := by
      calc q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = 5 ^ (2 * b + 1) * y ^ 2 := (sigma_one_prime_pow_four hq).symm.trans hEq
        _ = 5 * (5 ^ b * y) ^ 2 := by rw [pow_succ, mul_comm 2 b, pow_mul]; ring
    exact phi10_and_phi5_ne_five_mul_sq.2 (q : ℤ) ((5 ^ b * y : ℕ) : ℤ) (by omega) (by exact_mod_cast hN)

/-! ### Section 6 — Application to `α = 9` OPNs (`11 ≤ s_A`, `11 ≤ s_B`, `341 ≤ P.s`) -/

private theorem phi10_nat_cast {p : ℕ} (hp : 1 ≤ p) :
    ((p ^ 3 * (p - 1) + p * (p - 1) + 1 : ℕ) : ℤ) =
      (p : ℤ) ^ 4 - (p : ℤ) ^ 3 + (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  push_cast [hp1]; ring

private theorem prime_dvd_phi5_int {x : ℤ} {r : ℕ} (hr : r.Prime)
    (hdvd : (r : ℤ) ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) : r = 5 ∨ r % 10 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr_ne2 : r ≠ 2 := fun h2 ↦ by
    subst h2; rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) ^ 4 + (k + k) ^ 3 + (k + k) ^ 2 + (k + k) + 1 =
          2 * (8 * k ^ 4 + 4 * k ^ 3 + 2 * k ^ 2 + k) + 1 by ring] at hdvd; omega
    · rw [show (2 * k + 1) ^ 4 + (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 + (2 * k + 1) + 1 =
          2 * (8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2) + 1 by ring] at hdvd; omega
  have ha : (x : ZMod r) ^ 4 + (x : ZMod r) ^ 3 + (x : ZMod r) ^ 2 + (x : ZMod r) + 1 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hdvd; push_cast at h0; exact h0
  have ha5 : (x : ZMod r) ^ 5 = 1 := sub_eq_zero.mp (by
    calc (x : ZMod r) ^ 5 - 1 = ((x : ZMod r) - 1) * ((x : ZMod r) ^ 4 + (x : ZMod r) ^ 3 +
            (x : ZMod r) ^ 2 + (x : ZMod r) + 1) := by ring
      _ = 0 := by rw [ha, mul_zero])
  have ha0 : (x : ZMod r) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at ha5; exact zero_ne_one ha5
  set u : (ZMod r)ˣ := Units.mk0 (x : ZMod r) ha0
  have hu5 : u ^ 5 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact ha5)
  rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hu5) with h1 | h5
  · left
    rw [show (x : ZMod r) = 1 from congrArg Units.val (orderOf_eq_one_iff.mp h1)] at ha
    have h5z : ((5 : ℕ) : ZMod r) = 0 := by calc ((5 : ℕ) : ZMod r) = 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 := by norm_num
      _ = 0 := ha
    exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ((ZMod.natCast_eq_zero_iff 5 r).mp h5z)
  · right
    have h5_dvd : 5 ∣ r - 1 := by have hord := orderOf_dvd_card (x := u); rwa [h5, ZMod.card_units r] at hord
    have := Nat.odd_iff.mp (hr.odd_of_ne_two hr_ne2); rcases h5_dvd with ⟨t, ht⟩; have := hr.two_le; omega

private theorem exists_prime_mod10_in_oddPart {M : ℕ} (hM : 0 < M)
    (hdiv : ∀ r, r.Prime → r ∣ M → r = 5 ∨ r % 10 = 1)
    (hne1 : ∀ y, M ≠ y ^ 2) (hne5 : ∀ y, M ≠ 5 * y ^ 2) :
    ∃ r ∈ M.primeFactors.filter (fun r ↦ Odd (M.factorization r)), r % 10 = 1 := by
  by_contra hnone; set S := M.primeFactors.filter (fun r ↦ Odd (M.factorization r))
  have hsub : S ⊆ {5} := fun r hr ↦ Finset.mem_singleton.mpr (by
    have hm := (Finset.mem_filter.mp hr).1
    exact (hdiv r (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)).resolve_right
      fun h10 ↦ hnone ⟨r, hr, h10⟩)
  have hfac : M = (∏ r ∈ S, r) * (∏ r ∈ M.primeFactors, r ^ (M.factorization r / 2)) ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM.ne']
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← pow_mul]; split_ifs with hodd
    · rw [← pow_succ']; congr 1; rcases hodd with ⟨k, hk⟩; omega
    · rw [one_mul]; congr 1; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega
  rcases Finset.subset_singleton_iff.mp hsub with hE | h5
  · rw [hE, Finset.prod_empty, one_mul] at hfac; exact hne1 _ hfac
  · rw [h5, Finset.prod_singleton] at hfac; exact hne5 _ hfac

private theorem phi10_ne_sq_of_ge_five {p y : ℕ} (hp5 : 5 ≤ p) :
    p ^ 3 * (p - 1) + p * (p - 1) + 1 ≠ y ^ 2 := by
  intro hEq
  have hZ : (p : ℤ) ^ 4 - (p : ℤ) ^ 3 + (p : ℤ) ^ 2 - (p : ℤ) + 1 = (y : ℤ) ^ 2 := by
    rw [← phi10_nat_cast (by omega)]; exact_mod_cast hEq
  have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hL : (2 * (p : ℤ) ^ 2 - (p : ℤ)) ^ 2 < (2 * (y : ℤ)) ^ 2 := by
    have : (2 * (y : ℤ)) ^ 2 - (2 * (p : ℤ) ^ 2 - (p : ℤ)) ^ 2 = (p : ℤ) * (3 * (p : ℤ) - 4) + 4 := by linarith
    have := mul_pos (show (0 : ℤ) < p by omega) (show (0 : ℤ) < 3 * p - 4 by omega); omega
  have hU : (2 * (y : ℤ)) ^ 2 < (2 * (p : ℤ) ^ 2 - (p : ℤ) + 1) ^ 2 := by
    have : (2 * (p : ℤ) ^ 2 - (p : ℤ) + 1) ^ 2 - (2 * (y : ℤ)) ^ 2 = ((p : ℤ) - 1) * ((p : ℤ) + 3) := by linarith
    have := mul_pos (show (0 : ℤ) < p - 1 by omega) (show (0 : ℤ) < p + 3 by omega); omega
  have hlo : 2 * (p : ℤ) ^ 2 - (p : ℤ) < 2 * (y : ℤ) := by
    by_contra hle; have := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ 2 * (y : ℤ)) (by omega : 2 * (y : ℤ) ≤ 2 * (p : ℤ) ^ 2 - (p : ℤ)) 2; omega
  have hhi : 2 * (y : ℤ) < 2 * (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
    by_contra hle; have : (p : ℤ) ≤ (p : ℤ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by omega) (by omega)
    have := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 2 - (p : ℤ) + 1) (by omega : 2 * (p : ℤ) ^ 2 - (p : ℤ) + 1 ≤ 2 * (y : ℤ)) 2; omega
  omega

private theorem dvd_of_odd_factorization_coprime_mul {A B s v r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (hv : 0 < v)
    (hcop : Nat.Coprime A B) (hsf : Squarefree s) (hEq : A * B = s * v ^ 2)
    (hr : r.Prime) (hrA : r ∣ A) (hodd : Odd (A.factorization r)) : r ∣ s := by
  have hrB : ¬ (r ∣ B) := fun h ↦ hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrA h)
  have hfact := congrArg (fun x ↦ x.factorization r) hEq
  rw [Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_mul hs.ne' (pow_ne_zero 2 hv.ne'),
    Nat.factorization_pow, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hrB, add_zero] at hfact
  have hs_le := (Nat.squarefree_iff_factorization_le_one hs.ne').mp hsf r
  have hs1 : s.factorization r = 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hpow : r ^ 1 ∣ s := (hr.pow_dvd_iff_le_factorization hs.ne').mpr (by omega)
  rwa [pow_one] at hpow

theorem opn_alpha_nine_sA_sB_lower_bounds (n : ℕ) (P : OddPerfectParams n) (hα9 : P.α = 9) :
    let A := σ 1 (P.p ^ 4)
    let B := (P.p ^ 5 + 1) / 2
    let s_A := ∏ r ∈ A.primeFactors.filter (fun r ↦ Odd (A.factorization r)), r
    let s_B := ∏ r ∈ B.primeFactors.filter (fun r ↦ Odd (B.factorization r)), r
    (∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₁ % 10 = 1 ∧ r₁ ∣ s_A ∧ r₂.Prime ∧ r₂ % 10 = 1 ∧ r₂ ∣ s_B ∧ r₁ ≠ r₂) ∧
    11 ≤ s_A ∧ 11 ≤ s_B ∧ 341 ≤ P.s ∧ 2 ≤ omega P.s := by
  intro A B s_A s_B
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hA_eq : A = P.p ^ 4 + P.p ^ 3 + P.p ^ 2 + P.p + 1 := sigma_one_prime_pow_four P.hp_prime
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have h2B : 2 * B = P.p ^ 5 + 1 := by
    rcases even_iff_two_dvd.mp ((hp_odd.pow).add_one) with ⟨k, hk⟩; dsimp only [B]; rw [hk]; omega
  have hB_pos : 0 < B := by have := Nat.one_le_pow 5 P.p P.hp_prime.pos; omega
  have hAB_eq : A * B = P.s * P.v ^ 2 := by
    have hσ9 : σ 1 (P.p ^ 9) = A * (P.p ^ 5 + 1) := by
      rw [sigma_one_prime_pow P.hp_prime, hA_eq]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
    have : 2 * (A * B) = 2 * (P.s * P.v ^ 2) := by
      calc 2 * (A * B) = σ 1 (P.p ^ P.α) := by rw [hα9, hσ9, ← h2B]; ring
        _ = 2 * (P.s * P.v ^ 2) := by rw [P.hsigma_p]; ring
    omega
  have hcopAB : Nat.Coprime A B := Nat.coprime_of_dvd fun q hq hqA hqB ↦ by
    have h1 : 1 + (P.p - 1) * A = P.p ^ 5 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime 4
    have hq2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqA (P.p - 1))).mp
      (by rw [show (P.p - 1) * A + 2 = 2 * B by omega]; exact dvd_mul_of_dvd_right hqB 2)
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2, hA_eq] at hqA
    rcases hp_odd with ⟨k, hk⟩; rw [hk] at hqA
    rw [show (2 * k + 1) ^ 4 + (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 + (2 * k + 1) + 1 =
        2 * (8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2) + 1 by ring] at hqA; omega
  obtain ⟨r₁, hr₁_S, hr₁_mod10⟩ := exists_prime_mod10_in_oddPart hA_pos
    (fun r hr hd ↦ prime_dvd_phi5_int (x := (P.p : ℤ)) hr (by exact_mod_cast (hA_eq ▸ hd)))
    (fun y h ↦ sigma_prime_pow_four_ne_five_pow_mul_sq P.p P.hp_prime hp5 0 y (by rw [pow_zero, one_mul]; exact h))
    (fun y h ↦ sigma_prime_pow_four_ne_five_pow_mul_sq P.p P.hp_prime hp5 1 y (by rw [pow_one]; exact h))
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₁_S).1
  have hr₁_dvd_A : r₁ ∣ A := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr₁_S).1
  set C := P.p ^ 3 * (P.p - 1) + P.p * (P.p - 1) + 1; set D := (P.p + 1) / 2
  have hC_pos : 0 < C := by dsimp only [C]; omega
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have h2D : 2 * D = P.p + 1 := by have := Nat.odd_iff.mp hp_odd; dsimp only [D]; omega
  have hB_DC : B = D * C := by
    have hN : P.p ^ 5 + 1 = (P.p + 1) * C := by
      have hZ : ((P.p ^ 5 + 1 : ℕ) : ℤ) = ((P.p + 1 : ℕ) : ℤ) * (C : ℤ) := by
        dsimp only [C]; rw [phi10_nat_cast (by omega)]; push_cast; ring
      exact_mod_cast hZ
    have : 2 * B = 2 * (D * C) := by rw [h2B, hN, ← h2D]; ring
    omega
  obtain ⟨r₂, hr₂_SC, hr₂_mod10⟩ := exists_prime_mod10_in_oddPart hC_pos
    (fun r hr hd ↦ prime_dvd_phi5_int (x := -(P.p : ℤ)) hr (by
      have hZ : (r : ℤ) ∣ (P.p : ℤ) ^ 4 - (P.p : ℤ) ^ 3 + (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 := by
        rw [← phi10_nat_cast (by omega)]; exact Int.natCast_dvd_natCast.mpr hd
      rwa [show (-(P.p : ℤ)) ^ 4 + (-(P.p : ℤ)) ^ 3 + (-(P.p : ℤ)) ^ 2 + (-(P.p : ℤ)) + 1 =
        (P.p : ℤ) ^ 4 - (P.p : ℤ) ^ 3 + (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 by ring]))
    (fun _ ↦ phi10_ne_sq_of_ge_five hp5)
    (fun y h ↦ phi10_and_phi5_ne_five_mul_sq.1 (P.p : ℤ) (y : ℤ) (by omega)
      (by rw [← phi10_nat_cast (by omega)]; exact_mod_cast h))
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₂_SC).1
  have hr₂_dvd_C : r₂ ∣ C := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr₂_SC).1
  have hr₂_ndvd_D : ¬ (r₂ ∣ D) := fun hr₂D ↦ by
    have hr₂_p1 : (r₂ : ℤ) ∣ (P.p : ℤ) + 1 := by exact_mod_cast (h2D ▸ dvd_mul_of_dvd_right hr₂D 2)
    have hr₂_CZ : (r₂ : ℤ) ∣ (P.p : ℤ) ^ 4 - (P.p : ℤ) ^ 3 + (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 := by
      rw [← phi10_nat_cast (by omega)]; exact Int.natCast_dvd_natCast.mpr hr₂_dvd_C
    have hr₂_5Z : (r₂ : ℤ) ∣ (5 : ℤ) := (dvd_add_right (dvd_mul_of_dvd_left hr₂_p1
      ((P.p : ℤ) ^ 3 - 2 * (P.p : ℤ) ^ 2 + 3 * (P.p : ℤ) - 4))).mp (by
      rwa [show ((P.p : ℤ) + 1) * ((P.p : ℤ) ^ 3 - 2 * (P.p : ℤ) ^ 2 + 3 * (P.p : ℤ) - 4) + 5 =
        (P.p : ℤ) ^ 4 - (P.p : ℤ) ^ 3 + (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 by ring])
    have := (Nat.prime_dvd_prime_iff_eq hr₂_p (by decide : Nat.Prime 5)).mp (by exact_mod_cast hr₂_5Z); omega
  have hr₂_dvd_B : r₂ ∣ B := by rw [hB_DC]; exact dvd_mul_of_dvd_right hr₂_dvd_C D
  have hr₂_oddB : Odd (B.factorization r₂) := by
    rw [hB_DC, Nat.factorization_mul hD_pos.ne' hC_pos.ne', FunLike.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hr₂_ndvd_D, zero_add]
    exact (Finset.mem_filter.mp hr₂_SC).2
  have hr₂_dvd_sB : r₂ ∣ s_B := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr₂_p, hr₂_dvd_B, hB_pos.ne'⟩, hr₂_oddB⟩)
  have hr₁_ne_r₂ : r₁ ≠ r₂ := fun heq ↦ hr₂_p.not_dvd_one
    (by rw [← hcopAB.gcd_eq_one]; exact Nat.dvd_gcd (heq ▸ hr₁_dvd_A) hr₂_dvd_B)
  have hsA_pos : 0 < s_A := Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hsB_pos : 0 < s_B := Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hr₁_ge11 : 11 ≤ r₁ := by have := hr₁_p.ne_one; omega
  have hr₂_ge11 : 11 ≤ r₂ := by have := hr₂_p.ne_one; omega
  have hr₁_dvd_s := dvd_of_odd_factorization_coprime_mul hA_pos hB_pos P.hs_pos P.hv_pos hcopAB P.hs_squarefree hAB_eq hr₁_p hr₁_dvd_A (Finset.mem_filter.mp hr₁_S).2
  have hr₂_dvd_s := dvd_of_odd_factorization_coprime_mul hB_pos hA_pos P.hs_pos P.hv_pos hcopAB.symm P.hs_squarefree (by rwa [mul_comm]) hr₂_p hr₂_dvd_B hr₂_oddB
  have h341 : 341 ≤ P.s := by
    have hprod_dvd := ((Nat.coprime_primes hr₁_p hr₂_p).mpr hr₁_ne_r₂).mul_dvd_of_dvd_of_dvd hr₁_dvd_s hr₂_dvd_s
    have hge31 : ∀ {r : ℕ}, r.Prime → r % 10 = 1 → 11 < r → 31 ≤ r := fun {r} hr h10 h11 ↦ by
      by_contra hlt; have h21 : r = 21 := by omega
      subst h21; exact absurd hr (by decide)
    have h341_le : 341 ≤ r₁ * r₂ := by
      rcases lt_or_gt_of_ne hr₁_ne_r₂ with hlt | hgt
      · exact le_trans (by decide : 341 ≤ 11 * 31) (Nat.mul_le_mul hr₁_ge11 (hge31 hr₂_p hr₂_mod10 (by omega)))
      · exact le_trans (by decide : 341 ≤ 31 * 11) (Nat.mul_le_mul (hge31 hr₁_p hr₁_mod10 (by omega)) hr₂_ge11)
    exact le_trans h341_le (Nat.le_of_dvd P.hs_pos hprod_dvd)
  have homega2 : 2 ≤ omega P.s := calc 2 = ({r₁, r₂} : Finset ℕ).card := (Finset.card_pair hr₁_ne_r₂).symm
    _ ≤ P.s.primeFactors.card := Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hr₁_p, hr₁_dvd_s, P.hs_pos.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hr₂_p, hr₂_dvd_s, P.hs_pos.ne'⟩
  exact ⟨⟨r₁, r₂, hr₁_p, hr₁_mod10, Finset.dvd_prod_of_mem _ hr₁_S, hr₂_p, hr₂_mod10,
    hr₂_dvd_sB, hr₁_ne_r₂⟩, le_trans hr₁_ge11 (Nat.le_of_dvd hsA_pos (Finset.dvd_prod_of_mem _ hr₁_S)),
    le_trans hr₂_ge11 (Nat.le_of_dvd hsB_pos hr₂_dvd_sB), h341, homega2⟩

/-! ### Section 7 — Anti-spoof and edge-case certification -/

theorem descartesSpoof_elliptic_E5_filter :
    ((-1 : ℤ) ^ 4 - (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 - (-1 : ℤ) + 1 = 5 * (1 : ℤ) ^ 2) ∧
    ((1 : ℤ) ^ 4 + (1 : ℤ) ^ 3 + (1 : ℤ) ^ 2 + (1 : ℤ) + 1 = 5 * (1 : ℤ) ^ 2) ∧
    σ 1 (3 ^ 4) = 11 ^ 2 ∧
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Prime 22021 := by
  refine ⟨by decide, by decide, sq_sigma_three_pow_even_iff.mpr (Or.inr ⟨rfl, rfl⟩),
    descartesSpoof_isSpoofPerfect, fun h ↦ ?_⟩
  rcases h.eq_one_or_self_of_dvd 19 ⟨1159, by decide⟩ with h1 | h2 <;> omega

end Strategy.Proofs
