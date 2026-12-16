module

public import Strategy.EulerExponentTrack
public import Strategy.Proofs.CanonicalForm

/-!
# Preuves de l'Axe 1 (`Strategy.EulerExponentTrack`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
1. `abc_bound_on_euler_equation` (`GoalABCBoundOnEulerEquationStmt K`) ;
2. `abc_lower_bound_on_s_for_alpha_ge_five` (`GoalABCLowerBoundOnSForAlphaGeFiveStmt K`) ;
3. `abc_lower_bound_on_s_pow_seven` : élimination complète de `v` donnant
   `(p : ℝ) ^ (5 * α - 16) < 16384 * (K (1 / 6)) ^ 12 * s ^ 7` pour `5 ≤ α` ;
4. Analyse complète du régime Nagell–Ljunggren (`s = 1`, `5 ≤ α`) :
   - `squarefree_one_two_squares` : factorisation coprime en deux carrés simultanés
     `σ 1 (p ^ (k - 1)) = x ^ 2` et `p ^ k + 1 = 2 * y ^ 2` (`k = (α + 1) / 2` impair) ;
   - `squarefree_one_alpha_mod_16` : obstruction inconditionnelle `p % 8 = 1`, `α % 16 = 1`
     (donc `17 ≤ α`, éliminant `α = 5, 9, 13`) ;
   - `squarefree_one_effective_abc_bound` : borne effective `(p : ℝ) ^ 69 < 16384 * (K (1 / 6)) ^ 12`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-- Si tout facteur premier de `M` divise `B` (avec `0 < B`), alors `radical M ≤ B`. -/
theorem radical_le_of_primeFactors_dvd {M B : ℕ} (hB : 0 < B)
    (hdvd : ∀ q ∈ M.primeFactors, q ∣ B) : radical M ≤ B := by
  have hsub : M.primeFactors ⊆ B.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdvd q hq, hB.ne'⟩
  have hrad_le : radical M ≤ radical B := by
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦
      (Nat.prime_of_mem_primeFactors hq).one_le
  have hrad_dvd : radical B ∣ B := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hB.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    have hne : B.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    exact dvd_pow_self q hne
  exact le_trans hrad_le (Nat.le_of_dvd hB hrad_dvd)

/-- **[Axe 1 — Théorème 1]** Application de la conjecture *abc* effective au triplet
`1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`. -/
theorem abc_bound_on_euler_equation (K : ℝ → ℝ) : GoalABCBoundOnEulerEquationStmt K := by
  intro hABC n P ε hε
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
  obtain ⟨heq, hcop⟩ := euler_abc_equation n P
  have hp5 : 5 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h4 := P.hp4
    omega
  have hb_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 := by
    have h1 : 0 < P.p - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) P.hs_pos) (pow_pos P.hv_pos 2)
  have h1 := hABC_ineq 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq hcop
  have hB_pos : 0 < 2 * P.p * (P.p - 1) * P.s * P.v := by
    have h1 : 0 < P.p - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) h1)
      P.hs_pos) P.hv_pos
  have hrad_le :
      radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) ≤
        2 * P.p * (P.p - 1) * P.s * P.v := by
    refine radical_le_of_primeFactors_dvd hB_pos fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1) :=
      Nat.dvd_of_mem_primeFactors hq
    rw [one_mul] at hq_dvd
    rcases hq_prime.dvd_mul.mp hq_dvd with hleft | hp_pow
    · rcases hq_prime.dvd_mul.mp hleft with hleft | hv2
      · rcases hq_prime.dvd_mul.mp hleft with hleft | hs
        · rcases hq_prime.dvd_mul.mp hleft with h2 | hp1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hp1 _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _
      · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hv2) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hp_pow) _) _) _) _
  have hrad_real :
      (radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) : ℝ) ≤
        ((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) :=
    Nat.cast_le.mpr hrad_le
  have hpow_le :
      (radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) : ℝ) ^ (1 + ε) ≤
        ((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_real (by linarith)
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hpow_le hK_pos.le)

instance (K : ℝ → ℝ) : GoalABCBoundOnEulerEquation K := ⟨abc_bound_on_euler_equation K⟩

/-- **[Axe 1 — Théorème 2]** Spécialisation à `ε = 1 / 6` pour `5 ≤ α` (majorant `p - 1 ≤ p`). -/
theorem abc_lower_bound_on_s_for_alpha_ge_five (K : ℝ → ℝ) :
    GoalABCLowerBoundOnSForAlphaGeFiveStmt K := by
  intro hABC n P _
  have h1 := abc_bound_on_euler_equation K hABC n P (1 / 6) (by norm_num)
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hle_nat : 2 * P.p * (P.p - 1) * P.s * P.v ≤ 2 * P.p ^ 2 * P.s * P.v := by
    have hp_sub : P.p - 1 ≤ P.p := Nat.sub_le P.p 1
    have hmul : 2 * P.p * (P.p - 1) ≤ 2 * P.p ^ 2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_left (2 * P.p) hp_sub
    exact Nat.mul_le_mul_right P.v (Nat.mul_le_mul_right P.s hmul)
  have hle_real :
      ((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ≤ ((2 * P.p ^ 2 * P.s * P.v : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle_nat
  have hpow_le :
      ((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ^ ((7 : ℝ) / 6) ≤
        ((2 * P.p ^ 2 * P.s * P.v : ℕ) : ℝ) ^ ((7 : ℝ) / 6) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle_real (by norm_num)
  have h1' : ((P.p ^ (P.α + 1) : ℕ) : ℝ) <
      K (1 / 6) * ((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ^ ((7 : ℝ) / 6) := by
    convert h1 using 2
    norm_num
  exact lt_of_lt_of_le h1' (mul_le_mul_of_nonneg_left hpow_le hK_pos.le)

instance (K : ℝ → ℝ) : GoalABCLowerBoundOnSForAlphaGeFive K :=
  ⟨abc_lower_bound_on_s_for_alpha_ge_five K⟩

/-- **[Axe 1 — Théorème 3 (élimination complète de `v`)]** :
Sous `EffectiveABCConjectureStmt K`, pour tout nombre parfait impair avec `5 ≤ α`,
on a la minoration explicite sur `s ^ 7` :
`(p : ℝ) ^ (5 * α - 16) < 16384 * (K (1 / 6)) ^ 12 * s ^ 7`. -/
theorem abc_lower_bound_on_s_pow_seven (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (P.p : ℝ) ^ (5 * P.α - 16) < 16384 * (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7 := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hp5 : 5 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h4 := P.hp4
    omega
  have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by
    have heq := (euler_abc_equation n P).1
    have h1 : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p * P.p ^ P.α := by
      have : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p * P.p ^ P.α := by
        rw [← pow_succ', ← heq]
        ring
      omega
    have h2 : P.p ≤ 2 * (P.p - 1) := by omega
    have h3 : (P.p - 1) * (2 * P.s * P.v ^ 2) < (P.p - 1) * (2 * P.p ^ P.α) := by
      calc
        (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p * P.p ^ P.α := h1
        _ ≤ (2 * (P.p - 1)) * P.p ^ P.α := Nat.mul_le_mul_right _ h2
        _ = (P.p - 1) * (2 * P.p ^ P.α) := by ring
    have h4 : 2 * (P.s * P.v ^ 2) < 2 * P.p ^ P.α := by
      have := Nat.lt_of_mul_lt_mul_left h3
      rwa [mul_assoc] at this
    exact Nat.lt_of_mul_lt_mul_left h4
  have hX2_lt_nat : (2 * P.p ^ 2 * P.s * P.v) ^ 2 < 4 * P.p ^ (P.α + 4) * P.s := by
    calc
      (2 * P.p ^ 2 * P.s * P.v) ^ 2 = 4 * P.p ^ 4 * P.s * (P.s * P.v ^ 2) := by ring
      _ < 4 * P.p ^ 4 * P.s * P.p ^ P.α :=
        Nat.mul_lt_mul_of_pos_left hsv2_lt
          (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 4)) P.hs_pos)
      _ = 4 * (P.p ^ P.α * P.p ^ 4) * P.s := by ring
      _ = 4 * P.p ^ (P.α + 4) * P.s := by rw [← pow_add]
  set X : ℕ := 2 * P.p ^ 2 * P.s * P.v
  have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have h1 := abc_lower_bound_on_s_for_alpha_ge_five K hABC n P hα5
  have h1_pow12 :
      (((P.p ^ (P.α + 1) : ℕ) : ℝ)) ^ 12 <
        (K (1 / 6) * (X : ℝ) ^ ((7 : ℝ) / 6)) ^ 12 :=
    pow_lt_pow_left₀ h1 (Nat.cast_nonneg _) (by decide)
  have hLHS : (((P.p ^ (P.α + 1) : ℕ) : ℝ)) ^ 12 = (P.p : ℝ) ^ (12 * P.α + 12) := by
    rw [Nat.cast_pow, ← pow_mul]
    congr 1
    omega
  have hX_rpow12 : ((X : ℝ) ^ ((7 : ℝ) / 6)) ^ (12 : ℕ) = ((X : ℝ) ^ 2) ^ 7 := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ ((7 : ℝ) / 6)) 12, ← Real.rpow_mul hX_nonneg]
    have h14 : (7 : ℝ) / 6 * (12 : ℕ) = (14 : ℕ) := by norm_num
    rw [h14, Real.rpow_natCast, ← pow_mul]
  have hX2_lt_real : (X : ℝ) ^ 2 < 4 * (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ) := by
    have hcast : ((X ^ 2 : ℕ) : ℝ) < ((4 * P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hX2_lt_nat
    push_cast at hcast
    exact hcast
  have hX14_lt : ((X : ℝ) ^ 2) ^ 7 < 16384 * (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7 := by
    have hpow7 : ((X : ℝ) ^ 2) ^ 7 < (4 * (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ)) ^ 7 :=
      pow_lt_pow_left₀ hX2_lt_real (sq_nonneg _) (by decide)
    have hrhs :
        (4 * (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ)) ^ 7 =
          16384 * (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7 := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have h47 : (4 : ℝ) ^ 7 = 16384 := by norm_num
      have hexp : (P.α + 4) * 7 = 7 * P.α + 28 := by omega
      rw [h47, hexp]
    rwa [hrhs] at hpow7
  have hcomb :
      (P.p : ℝ) ^ (12 * P.α + 12) <
        (K (1 / 6)) ^ 12 * (16384 * (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7) := by
    rw [hLHS, mul_pow, hX_rpow12] at h1_pow12
    exact lt_trans h1_pow12 (mul_lt_mul_of_pos_left hX14_lt (pow_pos hK_pos 12))
  have hsplit : (P.p : ℝ) ^ (12 * P.α + 12) =
      (P.p : ℝ) ^ (5 * P.α - 16) * (P.p : ℝ) ^ (7 * P.α + 28) := by
    rw [← pow_add]
    congr 1
    omega
  have hcomb' :
      (P.p : ℝ) ^ (5 * P.α - 16) * (P.p : ℝ) ^ (7 * P.α + 28) <
        (16384 * (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * P.α + 28) := by
    rw [← hsplit]
    calc
      (P.p : ℝ) ^ (12 * P.α + 12)
        < (K (1 / 6)) ^ 12 * (16384 * (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7) := hcomb
      _ = (16384 * (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * P.α + 28) := by ring
  have hp_pow_pos : (0 : ℝ) < (P.p : ℝ) ^ (7 * P.α + 28) :=
    pow_pos (Nat.cast_pos.mpr P.hp_prime.pos) _
  exact lt_of_mul_lt_mul_right hcomb' hp_pow_pos.le

private theorem exists_sq_of_coprime_mul_eq_sq {A B v : ℕ}
    (hcop : Nat.Coprime A B) (hposA : 0 < A) (hposB : 0 < B) (hmul : A * B = v ^ 2) :
    ∃ x y : ℕ, A = x ^ 2 ∧ B = y ^ 2 ∧ v = x * y := by
  have hv_pos : 0 < v := by
    by_contra hv0
    have : v = 0 := by omega
    rw [this] at hmul
    have : 0 < A * B := Nat.mul_pos hposA hposB
    omega
  have hA_even : ∀ q : ℕ, Even (A.factorization q) := by
    intro q
    by_cases hqA : A.factorization q = 0
    · rw [hqA]; exact ⟨0, rfl⟩
    · have hq_prime : q.Prime := by
        by_contra hnp
        exact hqA (Nat.factorization_eq_zero_of_not_prime A hnp)
      have hqB : B.factorization q = 0 := by
        have hq_dvd_A : q ∣ A := by
          have : 1 ≤ A.factorization q := Nat.pos_of_ne_zero hqA
          simpa using (hq_prime.pow_dvd_iff_le_factorization hposA.ne').mpr this
        have hq_ndvd_B : ¬ (q ∣ B) := fun hq_dvd_B ↦
          hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_A hq_dvd_B)
        exact Nat.factorization_eq_zero_of_not_dvd hq_ndvd_B
      have hsum : A.factorization q + B.factorization q = 2 * v.factorization q := by
        have h1 : (A * B).factorization q = (v ^ 2).factorization q := by rw [hmul]
        rw [Nat.factorization_mul hposA.ne' hposB.ne', Nat.factorization_pow] at h1
        simpa using h1
      rw [hqB, add_zero] at hsum
      exact ⟨v.factorization q, by omega⟩
  have hB_even : ∀ q : ℕ, Even (B.factorization q) := by
    intro q
    by_cases hqB : B.factorization q = 0
    · rw [hqB]; exact ⟨0, rfl⟩
    · have hq_prime : q.Prime := by
        by_contra hnp
        exact hqB (Nat.factorization_eq_zero_of_not_prime B hnp)
      have hqA : A.factorization q = 0 := by
        have hq_dvd_B : q ∣ B := by
          have : 1 ≤ B.factorization q := Nat.pos_of_ne_zero hqB
          simpa using (hq_prime.pow_dvd_iff_le_factorization hposB.ne').mpr this
        have hq_ndvd_A : ¬ (q ∣ A) := fun hq_dvd_A ↦
          hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_A hq_dvd_B)
        exact Nat.factorization_eq_zero_of_not_dvd hq_ndvd_A
      have hsum : A.factorization q + B.factorization q = 2 * v.factorization q := by
        have h1 : (A * B).factorization q = (v ^ 2).factorization q := by rw [hmul]
        rw [Nat.factorization_mul hposA.ne' hposB.ne', Nat.factorization_pow] at h1
        simpa using h1
      rw [hqA, zero_add] at hsum
      exact ⟨v.factorization q, by omega⟩
  let x : ℕ := ∏ q ∈ A.primeFactors, q ^ (A.factorization q / 2)
  let y : ℕ := ∏ q ∈ B.primeFactors, q ^ (B.factorization q / 2)
  have hx : A = x ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposA.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [x]
    rw [← prod_pow]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hA_even q with ⟨r, hr⟩
    omega
  have hy : B = y ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposB.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [y]
    rw [← prod_pow]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hB_even q with ⟨r, hr⟩
    omega
  have hxy : v = x * y := by
    have hsq : v ^ 2 = (x * y) ^ 2 := by
      calc
        v ^ 2 = A * B := hmul.symm
        _ = x ^ 2 * y ^ 2 := by rw [hx, hy]
        _ = (x * y) ^ 2 := by ring
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨x, y, hx, hy, hxy⟩

private theorem sigma_one_prime_pow_factor_half {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    simpa [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    simpa [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
  have hp_gt1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hmul_eq : (p - 1) * σ 1 (p ^ (2 * k - 1)) = (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) := by
    have hz1 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = (p : ℤ) ^ (2 * k) := by
      exact_mod_cast h1
    have hz2 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) = (p : ℤ) ^ k := by
      exact_mod_cast h2
    have hpow2k : (p : ℤ) ^ (2 * k) = ((p : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
    have hz : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) =
        ((p - 1 : ℕ) : ℤ) * ((σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1)) := by
      have hA : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = (p : ℤ) ^ (2 * k) - 1 := by
        linarith
      have hB : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) = (p : ℤ) ^ k - 1 := by
        linarith
      calc
        ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = ((p : ℤ) ^ k) ^ 2 - 1 := by
          rw [hA, hpow2k]
        _ = ((p : ℤ) ^ k - 1) * ((p : ℤ) ^ k + 1) := by ring
        _ = ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1) := by rw [← hB]
        _ = ((p - 1 : ℕ) : ℤ) * ((σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1)) := by ring
    exact_mod_cast hz
  exact Nat.mul_left_cancel hp_gt1 hmul_eq

/-- **[Axe 1 — Régime Nagell–Ljunggren (`s = 1`)]** :
Lorsque `s = 1`, en posant `k = (α + 1) / 2` (impair), les deux facteurs `σ 1 (p ^ (k - 1))`
et `(p ^ k + 1) / 2` sont premiers entre eux et **tous deux des carrés parfaits** :
`σ 1 (p ^ (k - 1)) = x ^ 2` et `p ^ k + 1 = 2 * y ^ 2` avec `v = x * y`. -/
theorem squarefree_one_two_squares (n : ℕ) (P : OddPerfectParams n) (hs1 : P.s = 1) :
    let k := (P.α + 1) / 2
    Odd k ∧ ∃ x y : ℕ, σ 1 (P.p ^ (k - 1)) = x ^ 2 ∧ P.p ^ k + 1 = 2 * y ^ 2 ∧ P.v = x * y := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk_pos : 1 ≤ k := by omega
  refine ⟨hk_odd, ?_⟩
  have hα_eq : P.α = 2 * k - 1 := by omega
  have hfac : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    rw [hα_eq]
    exact sigma_one_prime_pow_factor_half P.hp_prime hk_pos
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hpk_even : Even (P.p ^ k + 1) := by
    have : Odd (P.p ^ k) := hp_odd.pow
    exact this.add_one
  obtain ⟨B, hB_eq⟩ := even_iff_two_dvd.mp hpk_even
  set A : ℕ := σ 1 (P.p ^ (k - 1))
  have hAB_eq : A * B = P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * P.v ^ 2 := by
      calc
        2 * (A * B) = A * (2 * B) := by ring
        _ = A * (P.p ^ k + 1) := by rw [← hB_eq]
        _ = σ 1 (P.p ^ P.α) := hfac.symm
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = 2 * P.v ^ 2 := by rw [hs1, mul_one]
    omega
  have hA_odd : Odd A := by
    have hkm1_even : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hk_odd
      omega
    have hnot_ev : ¬ Even A := by
      rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd (k - 1)]
      exact hkm1_even
    exact Nat.not_even_iff_odd.mp hnot_ev
  have hcop : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [hB_eq]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * A = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      simpa [A, hsub] using one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    have hq_lhs : q ∣ (P.p - 1) * A := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * A + 2 = P.p ^ k + 1 := by omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  have hA_pos : 0 < A := by
    dsimp only [A]
    rw [sigma_one_prime_pow P.hp_prime]
    exact Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, by simp⟩
  have hB_pos : 0 < B := by
    have : 0 < P.p ^ k + 1 := Nat.succ_pos _
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_sq_of_coprime_mul_eq_sq hcop hA_pos hB_pos hAB_eq
  refine ⟨x, y, hx, ?_, hxy⟩
  rw [hB_eq, hy]

private theorem sigma_one_prime_pow_mod_eight_of_mod_eight_eq_one
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 8 = (e + 1) % 8 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp8, one_pow]
    omega

/-- **[Axe 1 — Obstruction inconditionnelle mod 8 / mod 16 lorsque `s = 1`]** :
Si `s = 1`, alors `p ≡ 1 [MOD 8]` et `α ≡ 1 [MOD 16]`.
En particulier, si `5 ≤ α`, alors nécessairement `17 ≤ α` (élimine inconditionnellement
`α = 5, 9, 13`). -/
theorem squarefree_one_alpha_mod_16 (n : ℕ) (P : OddPerfectParams n) (hs1 : P.s = 1) :
    P.p % 8 = 1 ∧ P.α % 16 = 1 ∧ (5 ≤ P.α → 17 ≤ P.α) := by
  obtain ⟨hk_odd, x, y, hx, hy, _⟩ := squarefree_one_two_squares n P hs1
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hy_odd : Odd y := by
    have hpk4 : P.p ^ k % 4 = 1 := by
      rw [Nat.pow_mod, P.hp4, one_pow]
      rfl
    have h2y2_4 : (2 * y ^ 2) % 4 = 2 := by
      rw [← hy]
      omega
    rcases Nat.even_or_odd y with hyev | hyod
    · exfalso
      rcases hyev with ⟨r, rfl⟩
      have : (2 * (r + r) ^ 2) % 4 = 0 := by
        have : 2 * (r + r) ^ 2 = 4 * (2 * r ^ 2) := by ring
        rw [this]
        exact Nat.mul_mod_right 4 _
      omega
    · exact hyod
  have hy2_8 : y ^ 2 % 8 = 1 := by
    have hym2 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    rw [sq, Nat.mul_mod]
    have hcases : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  have hpk8 : P.p ^ k % 8 = 1 := by
    have h2y2_8 : (2 * y ^ 2) % 8 = 2 := by
      rw [Nat.mul_mod, hy2_8]
    omega
  have hp8 : P.p % 8 = 1 := by
    have hcases : P.p % 8 = 1 ∨ P.p % 8 = 5 := by
      have := P.hp4
      omega
    rcases hcases with h1 | h5
    · exact h1
    · exfalso
      rcases hk_odd with ⟨j, hj⟩
      have h5pow : ∀ m : ℕ, 5 ^ (2 * m + 1) % 8 = 5 := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [hsplit, pow_add, Nat.mul_mod, ih]
          decide
      have : P.p ^ k % 8 = 5 := by
        rw [Nat.pow_mod, h5, hj]
        exact h5pow j
      omega
  have hx2_8_eq : x ^ 2 % 8 = k % 8 := by
    have hmod := sigma_one_prime_pow_mod_eight_of_mod_eight_eq_one P.hp_prime hp8 (k - 1)
    have hsub : k - 1 + 1 = k := by omega
    rw [hx, hsub] at hmod
    exact hmod
  have hx_odd : Odd x := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hx2_2 : x ^ 2 % 2 = 1 := by omega
    rcases Nat.even_or_odd x with hxev | hxod
    · exfalso
      rcases hxev with ⟨r, rfl⟩
      have : (r + r) ^ 2 % 2 = 0 := by
        have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
        rw [this]
        exact Nat.mul_mod_right 2 _
      omega
    · exact hxod
  have hx2_8 : x ^ 2 % 8 = 1 := by
    have hxm2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
    rw [sq, Nat.mul_mod]
    have hcases : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  have hk8 : k % 8 = 1 := by omega
  have hα16 : P.α % 16 = 1 := by omega
  refine ⟨hp8, hα16, fun hα5 ↦ by omega⟩

/-- **[Axe 1 — Corollaire effectif sous `EffectiveABC K` lorsque `s = 1` et `5 ≤ α`]** :
En combinant l'obstruction inconditionnelle `17 ≤ α` et la borne *abc* sans `v`,
on obtient la borne explicite de finitude effective `(p : ℝ) ^ 69 < 16384 * (K (1 / 6)) ^ 12`. -/
theorem squarefree_one_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hs1 : P.s = 1) :
    (P.p : ℝ) ^ 69 < 16384 * (K (1 / 6)) ^ 12 := by
  have hα17 : 17 ≤ P.α := (squarefree_one_alpha_mod_16 n P hs1).2.2 hα5
  have h1 := abc_lower_bound_on_s_pow_seven K hABC n P hα5
  rw [hs1] at h1
  have h1' : (P.p : ℝ) ^ (5 * P.α - 16) < 16384 * (K (1 / 6)) ^ 12 := by
    simpa using h1
  have h69_le : 69 ≤ 5 * P.α - 16 := by omega
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  exact lt_of_le_of_lt (pow_le_pow_right₀ hp1 h69_le) h1'

end Strategy.Proofs
