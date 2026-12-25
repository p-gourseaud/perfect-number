module

public import Strategy.Proofs.RadicalRegimeInnerC2CSub73CoreBase
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! #### Unconditional `|L| ≥ 3` Closure (All Exits Simultaneously) -/

/-- Generalized `|L| ≥ 3` super-lower-bound: for ANY prime `w ≠ 3` with `w ∉ L` and
`∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1`, proves `32 * w ^ 2 * r₂ ^ 7 < 9 * L.prod ^ 4`. -/
theorem c2c_len3_dvd_Ltail_PL4_gt {n y₁ y₂ w x : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (hw_p : w.Prime) (hw_ne3 : w ≠ 3) (hw_notin : w ∉ B.r₂ :: y₁ :: y₂ :: rest)
    (hx_mem : x ∈ y₁ :: y₂ :: rest) (hw_x : w ∣ x ^ 2 + x + 1) :
    32 * w ^ 2 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have hw_ne_r2 : w ≠ B.r₂ := fun h ↦ hw_notin (by simp [h])
  have hw_ne_y1 : w ≠ y₁ := fun h ↦ hw_notin (by simp [h])
  have hcop3_w : Nat.Coprime 3 w := (Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm
  have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1 hcop3_r2
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge3 : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos
    calc B.r₂ * y₁ * y₂ = B.r₂ * (y₁ * (y₂ * 1)) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hwpos := hw_p.pos; have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  rcases List.mem_cons.mp hx_mem with hxy1 | hx2
  · rw [hxy1] at hw_x
    have hcop_wr2 : Nat.Coprime w B.r₂ := (Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2
    have h2wr2 : 2 * w * B.r₂ < y₁ ^ 2 := by
      have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
        (hcop_wr2.mul_dvd_of_dvd_of_dvd hw_x hr2_y1) (hcop3_w.mul_right hcop3_r2)
      linarith
    calc 32 * w ^ 2 * B.r₂ ^ 7 ≤ 32 * w ^ 3 * B.r₂ ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hwpos (by decide)))
      _ = 4 * B.r₂ ^ 4 * (2 * w * B.r₂) ^ 3 := by ring
      _ < 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wr2 (by decide)) (by positivity)
      _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
      _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
      _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
      _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
  · rcases List.mem_cons.mp hx2 with hxy2 | hxrest
    · rw [hxy2] at hw_x
      have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
      have h2wy1 : 2 * w * y₁ < 3 * y₂ ^ 2 := by
        have hd := hcop_wy1.mul_dvd_of_dvd_of_dvd hw_x hy1_y2
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
        linarith
      calc 32 * w ^ 2 * B.r₂ ^ 7 = 4 * w ^ 2 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * w ^ 2 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
        _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * w * y₁) ^ 2 := by ring
        _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
    · have hx_val := hM.hval x (by simp [hxrest])
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
      have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
      have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
          (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
      have hy₂_mod3 : y₂ % 3 = 1 := by
        cases hrest : rest with
        | nil => simp [hrest] at hxrest
        | cons y₃ rest' =>
          have hch' : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: y₃ :: rest') := hrest ▸ hch
          have hy2_y3 : y₂ ∣ y₃ ^ 2 + y₃ + 1 := by
            cases hch' with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons h4 _ => exact h4
          exact prime_mod3_eq_one_of_dvd_quad_c2c hy₂_p hy₂_val.2.1 hy2_y3
      have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd hy₂_mod3 hy1_y2
          ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
      have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
        rw [List.prod_cons, List.prod_cons, List.prod_cons]
        have hx_le : x ≤ rest.prod := Nat.le_of_dvd
          (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
          (List.dvd_prod hxrest)
        calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
          _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
      have hxpos := hx_p.pos
      calc 32 * w ^ 2 * B.r₂ ^ 7 ≤ 128 * w ^ 2 * B.r₂ ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = 4 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
              (Nat.pow_lt_pow_left h2r2_y1 (by decide))
        _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * y₁) ^ 2 := by ring
        _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge4 4)

/-- Square `|L| ≥ 3` super-lower-bound: if `w ^ 2 ∣ σ(L.tail^2)` (`w` prime, `w ≠ 3`, `w ∉ L`),
proves `256 * w ^ 4 * r₂ ^ 7 < 81 * L.prod ^ 4`. -/
private theorem c2c_len3_sq_dvd_Ltail_PL4_gt {n y₁ y₂ w : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (hw_p : w.Prime) (hw_ne3 : w ≠ 3) (hw_notin : w ∉ B.r₂ :: y₁ :: y₂ :: rest)
    (hw2_tail : w ^ 2 ∣ ((y₁ :: y₂ :: rest).map (fun z ↦ σ 1 (z ^ 2))).prod) :
    256 * w ^ 4 * B.r₂ ^ 7 < 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have hw_ne_r2 : w ≠ B.r₂ := fun h ↦ hw_notin (by simp [h])
  have hw_ne_y1 : w ≠ y₁ := fun h ↦ hw_notin (by simp [h])
  have hcop3_w : Nat.Coprime 3 w := (Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm
  have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1 hcop3_r2
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge3 : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos
    calc B.r₂ * y₁ * y₂ = B.r₂ * (y₁ * (y₂ * 1)) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hwpos := hw_p.pos; have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
    sigma_one_prime_sq_c2c hy₁_p, sigma_one_prime_sq_c2c hy₂_p] at hw2_tail
  -- Helper for extracting `x ∈ M` with `w ∣ x^2 + x + 1` from `w ∣ (M.map (σ(·^2))).prod`
  have mem_of_dvd_rest : ∀ {M : List ℕ}, (∀ z ∈ M, z ∈ rest) →
      w ∣ (M.map (fun z ↦ σ 1 (z ^ 2))).prod → ∃ x ∈ M, w ∣ x ^ 2 + x + 1 := fun {M} hMsub hd ↦ by
    by_contra hnone; push Not at hnone
    have hcop : Nat.Coprime w (M.map (fun z ↦ σ 1 (z ^ 2))).prod :=
      coprime_prime_list_prod_c2c hw_p fun z hz ↦ by
        rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hMsub z hz])).1)]
        exact hnone z hz
    exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hd))
  have hhy2_mod3 : rest ≠ [] → y₂ % 3 = 1 := fun hne ↦ by
    cases hrest : rest with
    | nil => exact absurd hrest hne
    | cons y₃ rest' =>
      have hch' : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: y₃ :: rest') := hrest ▸ hch
      have hy2_y3 : y₂ ∣ y₃ ^ 2 + y₃ + 1 := by
        cases hch' with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons h4 _ => exact h4
      exact prime_mod3_eq_one_of_dvd_quad_c2c hy₂_p hy₂_val.2.1 hy2_y3
  by_cases hw_y1 : w ∣ y₁ ^ 2 + y₁ + 1
  · by_cases hw2_y1 : w ^ 2 ∣ y₁ ^ 2 + y₁ + 1
    · have hcop : Nat.Coprime (w ^ 2) B.r₂ := ((Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2).pow_left 2
      have h2w2r2 : 2 * w ^ 2 * B.r₂ < y₁ ^ 2 := by
        have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
          (hcop.mul_dvd_of_dvd_of_dvd hw2_y1 hr2_y1) ((hcop3_w.pow_right 2).mul_right hcop3_r2)
        linarith
      calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 6 * B.r₂ ^ 7 := by
            have h1 : 256 * w ^ 4 ≤ 288 * w ^ 6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide))
            exact Nat.mul_le_mul_right _ h1
        _ = 36 * B.r₂ ^ 4 * (2 * w ^ 2 * B.r₂) ^ 3 := by ring
        _ < 36 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2r2 (by decide)) (by positivity)
        _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
        _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
        _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
        _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
    · have hcop_wr2 : Nat.Coprime w B.r₂ := (Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2
      have h2wr2 : 2 * w * B.r₂ < y₁ ^ 2 := by
        have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
          (hcop_wr2.mul_dvd_of_dvd_of_dvd hw_y1 hr2_y1) (hcop3_w.mul_right hcop3_r2)
        linarith
      have hw_rem : w ∣ (y₂ ^ 2 + y₂ + 1) * (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
        prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_tail hw2_y1
      rcases hw_p.dvd_mul.mp hw_rem with hw_y2 | hw_rest
      · have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
        have h2wy1 : 2 * w * y₁ < 3 * y₂ ^ 2 := by
          have hd := hcop_wy1.mul_dvd_of_dvd_of_dvd hw_y2 hy1_y2
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
          linarith
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 5 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide)))
          _ = 36 * w ^ 2 * B.r₂ ^ 4 * (2 * w * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 2 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wr2 (by decide)) (by positivity)
          _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * w * y₁) ^ 2 := by ring
          _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
      · obtain ⟨x, hx_rest, hw_x⟩ := mem_of_dvd_rest (fun _ h ↦ h) hw_rest
        have hx_val := hM.hval x (by simp [hx_rest])
        have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
        have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
        have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
            (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
        have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
          two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx_rest)) hy1_y2
            ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx_rest)
          calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hxpos := hx_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 5 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide)))
          _ = 36 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * w * B.r₂) ^ 3 := by ring
          _ < 36 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2wr2 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
  · have hw2_rem : w ^ 2 ∣ (y₂ ^ 2 + y₂ + 1) * (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
      ((hw_p.coprime_iff_not_dvd.mpr hw_y1).pow_left 2).dvd_of_dvd_mul_left hw2_tail
    by_cases hw_y2 : w ∣ y₂ ^ 2 + y₂ + 1
    · by_cases hw2_y2 : w ^ 2 ∣ y₂ ^ 2 + y₂ + 1
      · have hcop : Nat.Coprime (w ^ 2) y₁ := ((Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1).pow_left 2
        have h2w2y1 : 2 * w ^ 2 * y₁ < 3 * y₂ ^ 2 := by
          have hd := hcop.mul_dvd_of_dvd_of_dvd hw2_y2 hy1_y2
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
          linarith
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * w ^ 4 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
          _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * w ^ 2 * y₁) ^ 2 := by ring
          _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2y1 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
      · have hw_rest : w ∣ (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_rem hw2_y2
        obtain ⟨x, hx_rest, hw_x⟩ := mem_of_dvd_rest (fun _ h ↦ h) hw_rest
        have hx_val := hM.hval x (by simp [hx_rest])
        have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
        have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
        have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
            (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
        have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
        have h2wy1_y2 : 2 * w * y₁ < y₂ ^ 2 := by
          have h := two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx_rest))
            (hcop_wy1.mul_dvd_of_dvd_of_dvd hw_y2 hy1_y2)
            (hcop3_w.mul_right ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm))
          linarith
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx_rest)
          calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hxpos := hx_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * w ^ 2 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 2 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2r2_y1 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * w * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
    · have hw2_rest : w ^ 2 ∣ (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
        ((hw_p.coprime_iff_not_dvd.mpr hw_y2).pow_left 2).dvd_of_dvd_mul_left hw2_rem
      obtain ⟨x₁, hx₁_rest, hw_x1⟩ := mem_of_dvd_rest (fun _ h ↦ h) (dvd_trans (dvd_pow_self w (by decide)) hw2_rest)
      have hx₁_val := hM.hval x₁ (by simp [hx₁_rest])
      have hx₁_p : x₁.Prime := Nat.prime_of_mem_primeFactors hx₁_val.1
      have hx₁_odd : Odd x₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hx₁_val.1
      have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx₁_rest)) hy1_y2
          ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
      by_cases hw2_x1 : w ^ 2 ∣ x₁ ^ 2 + x₁ + 1
      · have h2w2_3x1 : 2 * w ^ 2 < 3 * x₁ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw2_x1))
            (two_mul_quad_lt_three_sq_c2c hx₁_p hx₁_odd)
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x₁ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x₁ ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx₁_rest)
          calc B.r₂ * y₁ * y₂ * x₁ = B.r₂ * (y₁ * (y₂ * x₁)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hx1pos := hx₁_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * B.r₂ ^ 4 * (2 * w ^ 2) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * B.r₂ ^ 4 * (3 * x₁ ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2_3x1 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2r2_y1 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x₁) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
      · obtain ⟨A, C, hrest_sp⟩ := List.append_of_mem hx₁_rest
        have hprod_sp : (rest.map (fun z ↦ σ 1 (z ^ 2))).prod =
            (x₁ ^ 2 + x₁ + 1) * ((A ++ C).map (fun z ↦ σ 1 (z ^ 2))).prod := by
          rw [hrest_sp, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            List.map_append, List.prod_append, sigma_one_prime_sq_c2c hx₁_p]; ring
        have hw_AC : w ∣ ((A ++ C).map (fun z ↦ σ 1 (z ^ 2))).prod :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p (hprod_sp ▸ hw2_rest) hw2_x1
        have hAC_sub : ∀ z ∈ A ++ C, z ∈ rest := fun z hz ↦ by
          rw [hrest_sp]; rcases List.mem_append.mp hz with h | h <;> simp [h]
        obtain ⟨x₂, hx₂_AC, hw_x2⟩ := mem_of_dvd_rest hAC_sub hw_AC
        have hx₂_val := hM.hval x₂ (by simp [hAC_sub x₂ hx₂_AC])
        have hx₂_p : x₂.Prime := Nat.prime_of_mem_primeFactors hx₂_val.1
        have hx₂_odd : Odd x₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hx₂_val.1
        have h2w_3x1 : 2 * w < 3 * x₁ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x1))
            (two_mul_quad_lt_three_sq_c2c hx₁_p hx₁_odd)
        have h2w_3x2 : 2 * w < 3 * x₂ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x2))
            (two_mul_quad_lt_three_sq_c2c hx₂_p hx₂_odd)
        have hprod_ge5 : B.r₂ * y₁ * y₂ * x₁ * x₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons, hrest_sp, List.prod_append, List.prod_cons]
          have hx₂_le : x₂ ≤ A.prod * C.prod := by
            rw [← List.prod_append]
            exact Nat.le_of_dvd
              (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hAC_sub z hz])).1).pos)
              (List.dvd_prod hx₂_AC)
          calc B.r₂ * y₁ * y₂ * x₁ * x₂ = B.r₂ * y₁ * y₂ * x₁ * x₂ := rfl
            _ ≤ B.r₂ * y₁ * y₂ * x₁ * (A.prod * C.prod) := Nat.mul_le_mul_left _ hx₂_le
            _ = B.r₂ * (y₁ * (y₂ * (A.prod * (x₁ * C.prod)))) := by ring
        have hx1pos := hx₁_p.pos; have hx2pos := hx₂_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 512 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 4 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 4 * B.r₂ ^ 4 * (3 * x₁ ^ 2) ^ 2 * (3 * x₂ ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 := by
              have hA := Nat.mul_lt_mul_of_lt_of_lt
                (Nat.pow_lt_pow_left h2w_3x1 (by decide : 2 ≠ 0))
                (Nat.pow_lt_pow_left h2w_3x2 (by decide : 2 ≠ 0))
              have hB := Nat.mul_lt_mul_of_pos_left hA (by positivity : 0 < 4 * B.r₂ ^ 4)
              have hC := Nat.mul_lt_mul_of_lt_of_lt hB (Nat.pow_lt_pow_left h2r2_y1 (by decide : 3 ≠ 0))
              simpa only [mul_assoc] using hC
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * x₂ ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * x₂ ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x₁ * x₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge5 4)

/-- Shared `|L| ≥ 3` closer from `128 * r₁^2 * r₂^7 < 81 * (p + 1)^4` + `Tw2` (`P.p ≤ 10 ^ 10`). -/
private theorem c2c_len3_close_of_r12_r27 {n : ℕ} (B : C2CBase n)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hp25 : (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 <
      (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24 := by
    have h6 := Nat.pow_lt_pow_left h128 (by decide : 6 ≠ 0)
    have htw4 := Nat.pow_le_pow_left htw2 4
    have hq2 := Nat.pow_le_pow_left B.hp_q2 2
    have hr23 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 23 ≠ 0)
    have h24 := Nat.pow_le_pow_left B.hp1_le 24
    refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) ?_
    calc (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) * ((128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25)
        = 128 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 23) *
            (B.q ^ 4 * B.r₂ ^ 46) := by ring
      _ < 128 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 23) *
            (B.q ^ 4 * B.r₂ ^ 46) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr23 (by positivity)) (by positivity))
            (by positivity)
      _ = 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((B.q * B.r₂) ^ 4 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) ^ 6) := by ring
      _ < 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((4 * B.r₁ ^ 3) ^ 4 * (81 * (B.P.p + 1) ^ 4) ^ 6) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h6 (by positivity)) (by positivity)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (224 * (B.P.p + 1)) ^ 24) := by ring
      _ ≤ (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (225 * B.P.p) ^ 24) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            ((81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24) := by ring
  have hp_le : B.P.p ≤ 10 ^ 10 := by
    have h1 : (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p <
        81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
      simpa only [show B.P.p * B.P.p ^ 24 = B.P.p ^ 25 by ring, mul_assoc] using hp25
    have hcoef : 81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 ≤
        (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * 10 ^ 10 := by norm_num
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
  exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- Shared `|L| ≥ 3` closer from `256 * r₁ * r₂^7 < 27 * (p + 1)^4` and `8 * q^2 * r₁^3 < 27 * r₂^4`
under `SR1 ∨ SR2` (`P.p ≤ 10 ^ 10`). -/
private theorem c2c_len3_close_of_r1_r27_wr2 {n : ℕ} (B : C2CBase n)
    (hSR : (289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4) ∨
      (B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 ∧ B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10))
    (h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4)
    (hwr2 : 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  rcases hSR with hSR1 | ⟨hq7_r1, hq11_r2⟩
  · -- `SR1`: `(256 * r₁ * r₂^7 < 27*(p+1)^4)^4` + `(8*q^2*r₁^3 < 27*r₂^4)^7` ⇒ `q^14 * r₁^25 < C * (p+1)^16`!
    have h16 : (256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25 < (27 ^ 11) * (B.P.p + 1) ^ 16 := by
      have h4 := Nat.pow_lt_pow_left h256 (by decide : 4 ≠ 0)
      have h7 := Nat.pow_lt_pow_left hwr2 (by decide : 7 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 28) ?_
      calc (256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25 * B.r₂ ^ 28
          = (8 * B.q ^ 2 * B.r₁ ^ 3) ^ 7 * (256 * B.r₁ * B.r₂ ^ 7) ^ 4 := by ring
        _ < (27 * B.r₂ ^ 4) ^ 7 * (27 * (B.P.p + 1) ^ 4) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt h7 h4
        _ = (27 ^ 11) * (B.P.p + 1) ^ 16 * B.r₂ ^ 28 := by ring
    have hp131 : ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 131 <
        (27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128) * B.P.p ^ 128 := by
      have h8 := Nat.pow_lt_pow_left h16 (by decide : 8 ≠ 0)
      have hsr50 := Nat.pow_le_pow_left hSR1 50
      have hq131 := Nat.pow_le_pow_left B.hp_q2 131
      have h128 := Nat.pow_le_pow_left B.hp1_le 128
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 262 * B.r₁ ^ 200) ?_
      calc ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 131 * (B.q ^ 262 * B.r₁ ^ 200)
          = (256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 224 ^ 128 * B.q ^ 262 * B.r₁ ^ 200 * (5329 * B.P.p) ^ 131 := by ring
        _ ≤ (256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 224 ^ 128 * B.q ^ 262 * B.r₁ ^ 200 * (1801 * B.q ^ 2) ^ 131 :=
            Nat.mul_le_mul_left _ hq131
        _ = (256 ^ 4 * 8 ^ 7) ^ 8 * 1801 ^ 131 * 224 ^ 128 * B.q ^ 374 * B.r₁ ^ 200 * (289 ^ 3 * B.q ^ 3) ^ 50 := by ring
        _ ≤ (256 ^ 4 * 8 ^ 7) ^ 8 * 1801 ^ 131 * 224 ^ 128 * B.q ^ 374 * B.r₁ ^ 200 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 50 :=
            Nat.mul_le_mul_left _ hsr50
        _ = (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 224 ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) *
              ((256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25) ^ 8 := by ring
        _ < (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 224 ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) *
              ((27 ^ 11) * (B.P.p + 1) ^ 16) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * (224 * (B.P.p + 1)) ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) := by ring
        _ ≤ 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * (225 * B.P.p) ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h128)
        _ = (27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128) * B.P.p ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 3 <
          27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 128) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 128 = B.P.p ^ 131 by ring, mul_assoc] using hp131
      have hcoef : 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128 ≤
          ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- `SR2`: `(256 * r₁ * r₂^7 < 27*(p+1)^4)^10` + `q^7 ≤ 12288 * r₁^10` + `(q^11 ≤ 1769472 * r₂^10)^7` ⇒ `p^42 < C * p^40`!
    have hp42 : (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 42 <
        (27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40) * B.P.p ^ 40 := by
      have h10 := Nat.pow_lt_pow_left h256 (by decide : 10 ≠ 0)
      have hr2_7 := Nat.pow_le_pow_left hq11_r2 7
      have hq42 := Nat.pow_le_pow_left B.hp_q2 42
      have h40 := Nat.pow_le_pow_left B.hp1_le 40
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 10 * B.r₂ ^ 70) ?_
      calc (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70)
          = 256 ^ 10 * 224 ^ 40 * (5329 * B.P.p) ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
        _ ≤ 256 ^ 10 * 224 ^ 40 * (1801 * B.q ^ 2) ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq42)
        _ = 1801 ^ 42 * 224 ^ 40 * (B.q ^ 7 * (B.q ^ 11) ^ 7) * (256 * B.r₁ * B.r₂ ^ 7) ^ 10 := by ring
        _ < 1801 ^ 42 * 224 ^ 40 * ((12288 * B.r₁ ^ 10) * (1769472 * B.r₂ ^ 10) ^ 7) * (27 * (B.P.p + 1) ^ 4) ^ 10 :=
            Nat.mul_lt_mul_of_le_of_lt
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq7_r1 hr2_7)) h10 (by positivity)
        _ = 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * (224 * (B.P.p + 1)) ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
        _ ≤ 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * (225 * B.P.p) ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
        _ = (27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40) * B.P.p ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 2 <
          27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 40 = B.P.p ^ 42 by ring, mul_assoc] using hp42
      have hcoef : 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40 ≤
          (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- **`w^2 ∣ P.index` Chase for `|L| ≥ 3 + Tw2 + S3(SR1/SR2) + S5` (`43/72`)**:
Extracts `w ∈ D.w_rem.primeFactors` (`r₁ ∣ w^2+w+1`), chases `w^2 ∣ P.index`, and closes
every single subcase unconditionally below `43/72`. -/
private theorem c2c_len3_S3_S5_w_chase {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hSR : (289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4) ∨
      (B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 ∧ B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10))
    (hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2))
    (hPL4 : 32 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4)
    (h512_sv : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 < 9 * (B.P.p + 1) ^ 4)
    (h512 : 512 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4)
    (hn4 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 < 144 * n ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  let L : List ℕ := B.r₂ :: y₁ :: y₂ :: rest
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x :=
      (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_ne3 : w ≠ 3 := fun h3 ↦ by
    have h13 : B.r₁ ∣ 13 := by simpa [h3] using hr1_w
    have := Nat.le_of_dvd (by decide) h13; have := B.hr1_17; omega
  have hw_notin : w ∉ L := fun h ↦ hw_pf.2.2.2.2 (hM.hval w h).2.2.2.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  set w' := D.w_rem / w
  have hw_mul : w * w' = D.w_rem := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hw_mem)
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hw_mul; omega
  have hcop_ww' : Nat.Coprime w w' := hw_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hw2 : w ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw_mul, hz]; ring⟩
    exact hw_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf w (by rwa [sq] at hw2)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (w ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hw_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ww'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hw2_le : w ^ 2 ≤ σ 1 (w ^ 2) := by rw [sigma_one_prime_sq_c2c hw_p]; omega
    have hmul : w ^ 2 * σ 1 (w' ^ 2) < w ^ 2 * (2 * w' ^ 2) := by
      calc w ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (w ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hw2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = w ^ 2 * (2 * w' ^ 2) := by rw [← hw_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- `w ^ 2 ∣ P.index` after stripping coprime `σ 1 (w ^ 2)`
  have hw2_idx : w ^ 2 ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact ((hw_p.coprime_iff_not_dvd.mpr hw_pf.2.2.2.2).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hw_pf.1) 2)
  set Tail := ((y₁ :: y₂ :: rest).map (fun x ↦ σ 1 (x ^ 2))).prod
  have hw2_rest : w ^ 2 ∣ (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
      (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
    have hL_prod : (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (B.r₂ ^ 2) * Tail := by
      dsimp only [L, Tail]; rw [List.map_cons, List.prod_cons]
    have hid : B.P.index = σ 1 (w ^ 2) *
        ((B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
         (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2))) := by
      rw [D.hidx_eq, hσw_sp, hL_prod]; ring
    exact ((coprime_prime_sigma_one_prime_pow hw_p 2).pow_left 2).dvd_of_dvd_mul_left (hid ▸ hw2_idx)
  -- Dispatch single-factor `w` on the 5 quick buckets first
  by_cases hwk : w ∣ B.k
  · -- `w ∣ k`: `3 * w ≤ k` ⇒ `5329 * w * p < 7204 * r₂^2` ⇒ `P.p ≤ 10 ^ 10`!
    have h3w_k : 3 * w ≤ B.k := by
      have hq73 := B.hq73; have hp224 := B.hp224
      have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
      have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
        (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
      exact Nat.le_of_dvd (by have := B.hk3; omega)
        (((Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm).mul_dvd_of_dvd_of_dvd h3k hwk)
    have hwp_r22 : 5329 * w * B.P.p < 7204 * B.r₂ ^ 2 := by
      have h1 : 3 * w * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3w_k
      have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
      have h3 : 5329 * w * B.P.p ≤ 1801 * B.q ^ 2 := by
        have : 3 * (5329 * w * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * w * B.P.p) = 5329 * (3 * w * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left this (by decide)
      have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
        calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
          _ = 4 * B.r₂ ^ 2 := by ring
      calc 5329 * w * B.P.p ≤ 1801 * B.q ^ 2 := h3
        _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
        _ = 7204 * B.r₂ ^ 2 := by ring
    have hr1p2 : 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 < 3 * 7204 ^ 2 * B.r₂ ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hwp_r22 (by decide : 2 ≠ 0)
      calc 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 = 5329 ^ 2 * B.P.p ^ 2 * (2 * B.r₁) := by ring
        _ < 5329 ^ 2 * B.P.p ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (5329 * w * B.P.p) ^ 2 := by ring
        _ < 3 * (7204 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 3 * 7204 ^ 2 * B.r₂ ^ 4 := by ring
    have hp13 : 4 * 5329 ^ 13 * B.P.p ^ 13 < 1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22 := by
      have h3 := Nat.pow_lt_pow_left hr1p2 (by decide : 3 ≠ 0)
      have hq_r211 : 2 * 5329 ^ 6 * B.q * B.P.p ^ 6 < 27 * 7204 ^ 6 * B.r₂ ^ 11 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂) ?_
        calc 2 * 5329 ^ 6 * B.q * B.P.p ^ 6 * B.r₂ = 2 * 5329 ^ 6 * B.P.p ^ 6 * (B.q * B.r₂) := by ring
          _ ≤ 2 * 5329 ^ 6 * B.P.p ^ 6 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
          _ = (2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2) ^ 3 := by ring
          _ < (3 * 7204 ^ 2 * B.r₂ ^ 4) ^ 3 := h3
          _ = 27 * 7204 ^ 6 * B.r₂ ^ 11 * B.r₂ := by ring
      have hsq := Nat.pow_lt_pow_left hq_r211 (by decide : 2 ≠ 0)
      calc 4 * 5329 ^ 13 * B.P.p ^ 13 = 4 * 5329 ^ 12 * B.P.p ^ 12 * (5329 * B.P.p) := by ring
        _ ≤ 4 * 5329 ^ 12 * B.P.p ^ 12 * (1801 * B.q ^ 2) := Nat.mul_le_mul_left _ B.hp_q2
        _ = 1801 * (2 * 5329 ^ 6 * B.q * B.P.p ^ 6) ^ 2 := by ring
        _ < 1801 * (27 * 7204 ^ 6 * B.r₂ ^ 11) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22 := by ring
    have hp91 : (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 91 <
        (1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88) * B.P.p ^ 88 := by
      have h7 := Nat.pow_lt_pow_left hp13 (by decide : 7 ≠ 0)
      have h22 := Nat.pow_lt_pow_left h512 (by decide : 22 ≠ 0)
      have h88 := Nat.pow_le_pow_left B.hp1_le 88
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 154) ?_
      calc (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 91 * B.r₂ ^ 154
          = 224 ^ 88 * ((4 * 5329 ^ 13 * B.P.p ^ 13) ^ 7 * (512 * B.r₂ ^ 7) ^ 22) := by ring
        _ < 224 ^ 88 * ((1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22) ^ 7 * (9 * (B.P.p + 1) ^ 4) ^ 22) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 h22) (by decide)
        _ = 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * (224 * (B.P.p + 1)) ^ 88 * B.r₂ ^ 154 := by ring
        _ ≤ 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * (225 * B.P.p) ^ 88 * B.r₂ ^ 154 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h88)
        _ = (1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88) * B.P.p ^ 88 * B.r₂ ^ 154 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 3 <
          1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 88) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 88 = B.P.p ^ 91 by ring, mul_assoc] using hp91
      have hcoef : 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88 ≤
          (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  by_cases hwm2 : w ∣ σ 1 (D.m₂ ^ 2)
  · -- `w ∣ σ(m₂^2)`: `1944 * r₁ < K^8` ⇒ `(a = 42, b = 8, k = 80)`!
    have hK4_w : 54 * w < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D hw_p hwm2
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_w (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by decide)
          _ = 3 * (54 * w) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h12 : (32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7 < (144 * 81) * n ^ 4 := by
      have h4 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 4 ≠ 0)
      have hw8 : w ^ 8 ≤ D.w_rem ^ 8 := Nat.pow_le_pow_left hw_le_wrem 8
      calc (32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7
          = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁) ^ 4 := by ring
        _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 ^ 4 * D.w_rem ^ 8) :=
            Nat.mul_le_mul_left _ (by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ hw8)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (3 ^ 4 * D.w_rem ^ 8)) * D.s_rem ^ 4 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
        _ = 81 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
        _ < 81 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
        _ = (144 * 81) * n ^ 4 := by ring
    have hfinal : ((32 * 16) ^ 2 * 1944 ^ 10 * 17 * 5329 ^ 26) * B.P.p ^ 42 <
        ((144 * 81) ^ 2 * 4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * n ^ 8 * (B.P.m / radical B.P.m) ^ 80 := by
      have h2 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have hK10 := Nat.pow_lt_pow_left hK8_r1 (by decide : 10 ≠ 0)
      have htw11 := Nat.pow_le_pow_left htw2 11
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 25 ≠ 0)
      have hq26 := Nat.pow_le_pow_left B.hp_q2 26
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) ?_
      calc ((32 * 16) ^ 2 * 1944 ^ 10 * 17 * 5329 ^ 26) * B.P.p ^ 42 * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25)
          = (32 * 16) ^ 2 * 1944 ^ 10 * 17 * B.P.p ^ 16 * B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25 *
              (5329 * B.P.p) ^ 26 := by ring
        _ ≤ (32 * 16) ^ 2 * 1944 ^ 10 * 17 * B.P.p ^ 16 * B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25 *
              (1801 * B.q ^ 2) ^ 26 := Nat.mul_le_mul_left _ hq26
        _ = (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (17 * (B.q * B.r₂) ^ 11) * B.q ^ 25 := by ring
        _ ≤ (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 11) * B.q ^ 25 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw11))
        _ < (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 11) * (2 * B.r₂) ^ 25 := Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) *
              (((32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7) ^ 2 * (1944 * B.r₁) ^ 10) := by ring
        _ < (4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) *
              (((144 * 81) * n ^ 4) ^ 2 * ((B.P.m / radical B.P.m) ^ 8) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK10) (by positivity)
        _ = ((144 * 81) ^ 2 * 4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * n ^ 8 * (B.P.m / radical B.P.m) ^ 80 *
              (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 42) (b := 8) (k := 80)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hwv1 : w ∣ σ 1 (D.v₁ ^ 2)
  · -- `w ∣ σ(v₁^2)`: `L.prod * w < P.p` ⇒ `128 * r₁^2 * r₂^7 < 81 * (P.p + 1)^4`!
    have hLw_lt : L.prod * w < B.P.p := by
      have hle : w ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hwv1
      have h1 : L.prod * w ≤ L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
        calc L.prod * w ≤ L.prod * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle
          _ ≤ (L.prod * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
          _ = L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
      exact lt_of_le_of_lt h1 D.hv_sigma_lt
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hLw_lt (by decide : 4 ≠ 0)
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = (2 * B.r₁) ^ 2 * (32 * B.r₂ ^ 7) := by ring
        _ < (3 * w ^ 2) ^ 2 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2 hPL4
        _ = 81 * (L.prod * w) ^ 4 := by ring
        _ < 81 * B.P.p ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
        _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (Nat.le_succ _) 4)
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  by_cases hww' : w ∣ σ 1 (w' ^ 2)
  · -- Core 4a: `w ∣ σ(w'^2)`: `2 * r₁^3 < 27 * w_rem^4` ⇒ `128 * p^8 * q^8 * r₁^14 * r₂^7 < (144 * 729) * n^4`
    have hwpos := hw_p.pos
    have hw_lt : w < 2 * w' ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) hww') hσw'_lt
    have hw_rem4 : 2 * B.r₁ ^ 3 < 27 * D.w_rem ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 3 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.r₁ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
        calc 4 * (2 * B.r₁ ^ 3) = (2 * B.r₁) ^ 3 := by ring
          _ < (3 * w ^ 2) ^ 3 := h3
          _ = 27 * w ^ 4 * w ^ 2 := by ring
          _ < 27 * w ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 4 * (27 * (w * w') ^ 4) := by ring
          _ = 4 * (27 * D.w_rem ^ 4) := by rw [hw_mul]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h128_n4 : 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7 < (144 * 729) * n ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hw_rem4 (by decide : 2 ≠ 0)
      calc 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7
          = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁ ^ 3) ^ 2 := by ring
        _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (27 * D.w_rem ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (27 * D.w_rem ^ 4) ^ 2) * D.s_rem ^ 4 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
        _ = 729 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
        _ < 729 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
        _ = (144 * 729) * n ^ 4 := by ring
    rcases hSR with hSR1 | ⟨hq7_r1, hq11_r2⟩
    · -- `SR1`: `(a = 83, b = 16)`
      have hfinal : (128 ^ 4 * 289 ^ 42 * 5329 ^ 51) * B.P.p ^ 83 <
          ((144 * 729) ^ 4 * (27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * n ^ 16 := by
        have h4 := Nat.pow_lt_pow_left h128_n4 (by decide : 4 ≠ 0)
        have hsr14 := Nat.pow_le_pow_left hSR1 14
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 28 ≠ 0)
        have hq51 := Nat.pow_le_pow_left B.hp_q2 51
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) ?_
        calc (128 ^ 4 * 289 ^ 42 * 5329 ^ 51) * B.P.p ^ 83 * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28)
            = 128 ^ 4 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28 * (5329 * B.P.p) ^ 51 := by ring
          _ ≤ 128 ^ 4 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28 * (1801 * B.q ^ 2) ^ 51 :=
              Nat.mul_le_mul_left _ hq51
          _ = 128 ^ 4 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 56 * B.r₂ ^ 28 *
                ((289 ^ 3 * B.q ^ 3) ^ 14 * B.q ^ 28) := by ring
          _ < 128 ^ 4 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 56 * B.r₂ ^ 28 *
                ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14 * (2 * B.r₂) ^ 28) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr14 h2r2 (by positivity)) (by positivity)
          _ = ((27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) *
                (128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7) ^ 4 := by ring
          _ < ((27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) *
                ((144 * 729) * n ^ 4) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = ((144 * 729) ^ 4 * (27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * n ^ 16 *
                (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 83) (b := 16) (by decide) (by norm_num) hfinal
    · -- `SR2`: `(a = 207, b = 40)`
      have hfinal : (128 ^ 10 * 73 * 5329 ^ 127) * B.P.p ^ 207 <
          ((144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * n ^ 40 := by
        have h10 := Nat.pow_lt_pow_left h128_n4 (by decide : 10 ≠ 0)
        have hr1_14 := Nat.pow_le_pow_left hq7_r1 14
        have hr2_7 := Nat.pow_le_pow_left hq11_r2 7
        have hq127 := Nat.pow_le_pow_left B.hp_q2 127
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) ?_
        calc (128 ^ 10 * 73 * 5329 ^ 127) * B.P.p ^ 207 * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70)
            = 128 ^ 10 * B.P.p ^ 80 * B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70 * (73 * (5329 * B.P.p) ^ 127) := by ring
          _ ≤ 128 ^ 10 * B.P.p ^ 80 * B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70 * (B.q * (1801 * B.q ^ 2) ^ 127) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq127)
          _ = 128 ^ 10 * 1801 ^ 127 * B.P.p ^ 80 * B.q ^ 335 * B.r₁ ^ 140 * B.r₂ ^ 70 *
                ((B.q ^ 7) ^ 14 * (B.q ^ 11) ^ 7) := by ring
          _ ≤ 128 ^ 10 * 1801 ^ 127 * B.P.p ^ 80 * B.q ^ 335 * B.r₁ ^ 140 * B.r₂ ^ 70 *
                ((12288 * B.r₁ ^ 10) ^ 14 * (1769472 * B.r₂ ^ 10) ^ 7) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_14 hr2_7)
          _ = (12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) *
                (128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7) ^ 10 := by ring
          _ < (12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) *
                ((144 * 729) * n ^ 4) ^ 10 := Nat.mul_lt_mul_of_pos_left h10 (by positivity)
          _ = ((144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * n ^ 40 *
                (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) := by ring
      have hconst : (144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127 ≤
          (128 ^ 10 * 73 * 5329 ^ 127) * 15 ^ (2 * 207) :=
        le_trans (by norm_num : (144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127 ≤
            (128 ^ 10 * 73 * 5329 ^ 127) * 15 ^ 100)
          (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 207)))
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 207) (b := 40) (by decide) hconst hfinal
  by_cases hwr1 : w ∣ σ 1 (B.r₁ ^ 2)
  · -- Core 4b: `w ∣ r₁^2 + r₁ + 1`: `r₁^2 < 2 * w^3` AND `4 * q^3 < 27 * r₁^4`!
    have hwr1_q := hwr1
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hwr1_q
    have hw_mod3 : w % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hw_p hw_ne3 hwr1_q
    have hw7 : 7 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
    obtain ⟨j, hj_raw⟩ := hr1_w
    have hj : w ^ 2 + w + 1 = j * B.r₁ := by rw [hj_raw, mul_comm]
    have hj3 : 3 ≤ j := by
      have h3j : 3 ∣ j * B.r₁ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hw_mod3
      have h3 : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).dvd_of_dvd_mul_right h3j
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3
    have hrecip : B.r₁ ^ 2 < 2 * w ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hw7 hj3 hj hwr1_q
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hq_r1 : B.q ∣ B.r₁ ^ 2 + B.r₁ + 1 := ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
    have h2qw_3r12 : 2 * B.q * w < 3 * B.r₁ ^ 2 := by
      have hd : B.q * w ∣ B.r₁ ^ 2 + B.r₁ + 1 := hcop_qw.mul_dvd_of_dvd_of_dvd hq_r1 hwr1_q
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      linarith
    have h4q3_27r14 : 4 * B.q ^ 3 < 27 * B.r₁ ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h2qw_3r12 (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 2) ?_
      calc 4 * B.q ^ 3 * B.r₁ ^ 2 < 4 * B.q ^ 3 * (2 * w ^ 3) := Nat.mul_lt_mul_of_pos_left hrecip (by positivity)
        _ = (2 * B.q * w) ^ 3 := by ring
        _ < (3 * B.r₁ ^ 2) ^ 3 := h3
        _ = 27 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
    rcases hSR with hSR1 | ⟨_, hq11_r2⟩
    · -- `SR1`: dispatch the 2nd factor of `w` from `w ^ 2 ∣ σ(r₁^2) * σ(r₂^2) * Tail * σ(s_rem^2)`!
      have hw2_4 : w ^ 2 ∣ σ 1 (B.r₁ ^ 2) * (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
        have hcop4 : Nat.Coprime w (B.k * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) :=
          (((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right
            (hw_p.coprime_iff_not_dvd.mpr hwv1)).mul_right (hw_p.coprime_iff_not_dvd.mpr hwm2)
        have hre : (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) =
            (B.k * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (B.r₁ ^ 2) * (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2))) := by ring
        exact (hcop4.pow_left 2).dvd_of_dvd_mul_left (hre ▸ hw2_rest)
      by_cases hw2_r1 : w ^ 2 ∣ σ 1 (B.r₁ ^ 2)
      · -- `w^2 ∣ r₁^2 + r₁ + 1` ⇒ `4 * q < 9 * r₁` ⇒ `(a = 21, b = 4)`!
        rw [sigma_one_prime_sq_c2c B.hr₁_p] at hw2_r1
        have h2qw2 : 2 * B.q * w ^ 2 < 3 * B.r₁ ^ 2 := by
          have hd : B.q * w ^ 2 ∣ B.r₁ ^ 2 + B.r₁ + 1 := (hcop_qw.pow_right 2).mul_dvd_of_dvd_of_dvd hq_r1 hw2_r1
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
          linarith
        have h4q_9r1 : 4 * B.q < 9 * B.r₁ := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
          calc 4 * B.q * B.r₁ = 2 * B.q * (2 * B.r₁) := by ring
            _ < 2 * B.q * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
            _ = 3 * (2 * B.q * w ^ 2) := by ring
            _ < 3 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qw2 (by decide)
            _ = 9 * B.r₁ * B.r₁ := by ring
        have h512_n4 : 512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7 < (144 * 81) * n ^ 4 := by
          have h4 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 4 ≠ 0)
          calc 512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7
              = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁) ^ 4 := by ring
            _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 4 :=
                Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (81 * D.w_rem ^ 8) :=
                Nat.mul_le_mul_left _ (by
                  calc (3 * w ^ 2) ^ 4 = 81 * w ^ 8 := by ring
                    _ ≤ 81 * D.w_rem ^ 8 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hw_le_wrem 8))
            _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (81 * D.w_rem ^ 8)) * D.s_rem ^ 4 :=
                Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
            _ = 81 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
            _ < 81 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
            _ = (144 * 81) * n ^ 4 := by ring
        have hfinal : (512 * 4 ^ 12 * 73 * 5329 ^ 13) * B.P.p ^ 21 <
            (144 * 81 * 9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * n ^ 4 := by
          have h12 := Nat.pow_lt_pow_left h4q_9r1 (by decide : 12 ≠ 0)
          have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 7 ≠ 0)
          have hq13 := Nat.pow_le_pow_left B.hp_q2 13
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) ?_
          calc (512 * 4 ^ 12 * 73 * 5329 ^ 13) * B.P.p ^ 21 * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7)
              = 512 * 4 ^ 12 * B.P.p ^ 8 * B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7 * (73 * (5329 * B.P.p) ^ 13) := by ring
            _ ≤ 512 * 4 ^ 12 * B.P.p ^ 8 * B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7 * (B.q * (1801 * B.q ^ 2) ^ 13) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq13)
            _ = 512 * 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * B.r₁ ^ 12 * B.r₂ ^ 7 * ((4 * B.q) ^ 12 * B.q ^ 7) := by ring
            _ < 512 * 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * B.r₁ ^ 12 * B.r₂ ^ 7 * ((9 * B.r₁) ^ 12 * (2 * B.r₂) ^ 7) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h12 h2r2) (by positivity)
            _ = (9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) *
                  (512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7) := by ring
            _ < (9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) * ((144 * 81) * n ^ 4) :=
                Nat.mul_lt_mul_of_pos_left h512_n4 (by positivity)
            _ = (144 * 81 * 9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * n ^ 4 * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) := by ring
        exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
      · have hw_rem3 : w ∣ σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_4 hw2_r1
        rcases hw_p.dvd_mul.mp (by rwa [mul_assoc] at hw_rem3) with hw_r2 | hw_Ts
        · -- `w ∣ σ(r₂^2)` ⇒ `2 * q * r₁ * w < 3 * r₂^2` ⇒ `w^69` ⇒ `(a = 124, b = 24)`
          rw [sigma_one_prime_sq_c2c B.hr₂_p] at hw_r2
          have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
          have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
          have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
            (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hw_r2
          have h2qrw : 2 * B.q * B.r₁ * w < 3 * B.r₂ ^ 2 := by
            have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
              (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
            linarith
          have h69 : (32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115 < (144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24 := by
            have hn24 := Nat.pow_lt_pow_left hn4 (by decide : 6 ≠ 0)
            have h21 := Nat.pow_lt_pow_left h2qrw (by decide : 21 ≠ 0)
            have hr23 := Nat.pow_lt_pow_left hrecip (by decide : 23 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_right (a := w ^ 69) ?_
            calc (32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115 * w ^ 69
                = (32 ^ 6 * B.P.p ^ 48 * B.q ^ 48 * B.r₁ ^ 48 * w ^ 48) * ((2 * B.q * B.r₁ * w) ^ 21 * (B.r₁ ^ 2) ^ 23) := by ring
              _ < (32 ^ 6 * B.P.p ^ 48 * B.q ^ 48 * B.r₁ ^ 48 * w ^ 48) * ((3 * B.r₂ ^ 2) ^ 21 * (2 * w ^ 3) ^ 23) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h21 hr23) (by positivity)
              _ = (3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) ^ 6 := by ring
              _ ≤ (3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) ^ 6 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8)) 6)
              _ ≤ ((3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) ^ 6) *
                    D.s_rem ^ 24 := Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 24)
              _ = (3 ^ 21 * 2 ^ 23) * w ^ 69 *
                    (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) ^ 6 := by ring
              _ < (3 ^ 21 * 2 ^ 23) * w ^ 69 * (144 * n ^ 4) ^ 6 := Nat.mul_lt_mul_of_pos_left hn24 (by positivity)
              _ = (144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24 * w ^ 69 := by ring
          have hfinal : ((32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * 73 * 5329 ^ 76) * B.P.p ^ 124 <
              ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * (27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * n ^ 24 := by
            have hsr28 := Nat.pow_le_pow_left hSR1 28
            have hr1_3 : 17 ^ 3 ≤ B.r₁ ^ 3 := Nat.pow_le_pow_left B.hr1_17 3
            have hq76 := Nat.pow_le_pow_left B.hp_q2 76
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 153 * B.r₁ ^ 115) ?_
            calc ((32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * 73 * 5329 ^ 76) * B.P.p ^ 124 * (B.q ^ 153 * B.r₁ ^ 115)
                = (32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * B.P.p ^ 48 * B.q ^ 153 * B.r₁ ^ 115 *
                    (73 * (5329 * B.P.p) ^ 76) := by ring
              _ ≤ (32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * B.P.p ^ 48 * B.q ^ 153 * B.r₁ ^ 115 *
                    (B.q * (1801 * B.q ^ 2) ^ 76) := Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq76)
              _ = (32 ^ 6 * 2 ^ 21) * 1801 ^ 76 * B.P.p ^ 48 * B.q ^ 222 * B.r₁ ^ 115 *
                    (17 ^ 3 * (289 ^ 3 * B.q ^ 3) ^ 28) := by ring
              _ ≤ (32 ^ 6 * 2 ^ 21) * 1801 ^ 76 * B.P.p ^ 48 * B.q ^ 222 * B.r₁ ^ 115 *
                    (B.r₁ ^ 3 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 28) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_3 hsr28)
              _ = ((27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * (B.q ^ 153 * B.r₁ ^ 115) *
                    ((32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115) := by ring
              _ < ((27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * (B.q ^ 153 * B.r₁ ^ 115) *
                    ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24) := Nat.mul_lt_mul_of_pos_left h69 (by positivity)
              _ = ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * (27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * n ^ 24 *
                    (B.q ^ 153 * B.r₁ ^ 115) := by ring
          exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 124) (b := 24) (by decide) (by norm_num) hfinal
        · -- `w ∣ Tail ∨ w ∣ σ(s_rem^2)` ⇒ unified `w^10` bound ⇒ `(a = 63, b = 12)`!
          have hw10 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10 < 576 * n ^ 4 := by
            rcases hw_p.dvd_mul.mp hw_Ts with hw_T | hw_s
            · have hex : ∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1 := by
                by_contra hnone; push Not at hnone
                have hcop : Nat.Coprime w Tail := coprime_prime_list_prod_c2c hw_p fun x hx ↦ by
                  rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval x (by simp [hx])).1)]
                  exact hnone x hx
                exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hw_T))
              obtain ⟨x, hx_mem, hw_x⟩ := hex
              have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
              have hn4' := Nat.pow_lt_pow_left D.hn_main (by decide : 4 ≠ 0)
              calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10
                  = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * w ^ 8) * (32 * w ^ 2 * B.r₂ ^ 7) := by ring
                _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * w ^ 8) * (9 * L.prod ^ 4) :=
                    Nat.mul_lt_mul_of_pos_left hPL4_w (by positivity)
                _ ≤ (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.w_rem ^ 8) * (9 * L.prod ^ 4) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8))
                _ ≤ (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.w_rem ^ 8 * (9 * L.prod ^ 4)) * D.s_rem ^ 4 :=
                    Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
                _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 4 := by ring
                _ < 9 * (2 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left hn4' (by decide)
                _ = 144 * n ^ 4 := by ring
                _ ≤ 576 * n ^ 4 := Nat.mul_le_mul_right _ (by decide)
            · have hw_lt : w < 2 * D.s_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
              have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
              calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10
                  = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) * w ^ 2 := by ring
                _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) * (2 * D.s_rem ^ 2) ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) * (4 * D.s_rem ^ 4) := by
                    have h4 : (2 * D.s_rem ^ 2) ^ 2 = 4 * D.s_rem ^ 4 := by ring
                    rw [h4]
                    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8))
                _ = 4 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
                _ < 4 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
                _ = 576 * n ^ 4 := by ring
          have h12_44 : 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21 < (576 ^ 3 * 2 ^ 10) * n ^ 12 := by
            have h3 := Nat.pow_lt_pow_left hw10 (by decide : 3 ≠ 0)
            have hr10 := Nat.pow_lt_pow_left hrecip (by decide : 10 ≠ 0)
            calc 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21
                = (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (B.r₁ ^ 2) ^ 10 := by ring
              _ < (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (2 * w ^ 3) ^ 10 :=
                  Nat.mul_lt_mul_of_pos_left hr10 (by positivity)
              _ = 2 ^ 10 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10) ^ 3 := by ring
              _ < 2 ^ 10 * (576 * n ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
              _ = (576 ^ 3 * 2 ^ 10) * n ^ 12 := by ring
          have hfinal : (32 ^ 3 * 289 ^ 33 * 5329 ^ 39) * B.P.p ^ 63 <
              ((576 ^ 3 * 2 ^ 10) * (27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * n ^ 12 := by
            have hsr11 := Nat.pow_le_pow_left hSR1 11
            have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 21 ≠ 0)
            have hq39 := Nat.pow_le_pow_left B.hp_q2 39
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) ?_
            calc (32 ^ 3 * 289 ^ 33 * 5329 ^ 39) * B.P.p ^ 63 * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21)
                = 32 ^ 3 * 289 ^ 33 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21 * (5329 * B.P.p) ^ 39 := by ring
              _ ≤ 32 ^ 3 * 289 ^ 33 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21 * (1801 * B.q ^ 2) ^ 39 :=
                  Nat.mul_le_mul_left _ hq39
              _ = 32 ^ 3 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 44 * B.r₂ ^ 21 *
                    ((289 ^ 3 * B.q ^ 3) ^ 11 * B.q ^ 21) := by ring
              _ < 32 ^ 3 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 44 * B.r₂ ^ 21 *
                    ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 11 * (2 * B.r₂) ^ 21) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr11 h2r2 (by positivity)) (by positivity)
              _ = ((27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) *
                    (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21) := by ring
              _ < ((27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) *
                    ((576 ^ 3 * 2 ^ 10) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12_44 (by positivity)
              _ = ((576 ^ 3 * 2 ^ 10) * (27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * n ^ 12 *
                    (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) := by ring
          exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (by decide) (by norm_num) hfinal
    · -- `SR2`: closes DIRECTLY via `4 * q^3 < 27 * r₁^4` (`a = 62, b = 12`)!
      have h12 : 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21 < (144 ^ 3 * 256) * n ^ 12 := by
        have hn12 := Nat.pow_lt_pow_left hn4 (by decide : 3 ≠ 0)
        have h8 := Nat.pow_lt_pow_left hrecip (by decide : 8 ≠ 0)
        calc 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21
            = (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (B.r₁ ^ 2) ^ 8 := by ring
          _ < (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (2 * w ^ 3) ^ 8 :=
              Nat.mul_lt_mul_of_pos_left h8 (by positivity)
          _ ≤ (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (256 * D.w_rem ^ 24) :=
              Nat.mul_le_mul_left _ (by
                calc (2 * w ^ 3) ^ 8 = 256 * w ^ 24 := by ring
                  _ ≤ 256 * D.w_rem ^ 24 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hw_le_wrem 24))
          _ ≤ (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21 * (256 * D.w_rem ^ 24)) * D.s_rem ^ 12 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 12)
          _ = 256 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) ^ 3 := by ring
          _ < 256 * (144 * n ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left hn12 (by decide)
          _ = (144 ^ 3 * 256) * n ^ 12 := by ring
      have hfinal : (32 ^ 3 * 4 ^ 10 * 73 * 5329 ^ 38) * B.P.p ^ 62 <
          ((144 ^ 3 * 256) * 27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * n ^ 12 := by
        have h10 := Nat.pow_lt_pow_left h4q3_27r14 (by decide : 10 ≠ 0)
        have hr2_2 := Nat.pow_le_pow_left hq11_r2 2
        have hq38 := Nat.pow_le_pow_left B.hp_q2 38
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) ?_
        calc (32 ^ 3 * 4 ^ 10 * 73 * 5329 ^ 38) * B.P.p ^ 62 * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21)
            = 32 ^ 3 * 4 ^ 10 * B.P.p ^ 24 * B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21 * (73 * (5329 * B.P.p) ^ 38) := by ring
          _ ≤ 32 ^ 3 * 4 ^ 10 * B.P.p ^ 24 * B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21 * (B.q * (1801 * B.q ^ 2) ^ 38) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq38)
          _ = 32 ^ 3 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 101 * B.r₁ ^ 40 * B.r₂ ^ 21 *
                ((4 * B.q ^ 3) ^ 10 * ((B.q ^ 11) ^ 2 * B.q)) := by ring
          _ < 32 ^ 3 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 101 * B.r₁ ^ 40 * B.r₂ ^ 21 *
                ((27 * B.r₁ ^ 4) ^ 10 * ((1769472 * B.r₂ ^ 10) ^ 2 * (2 * B.r₂))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt h10 (Nat.mul_lt_mul_of_le_of_lt hr2_2 B.hq_2r2 (by positivity)))
                (by positivity)
          _ = (27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) *
                (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21) := by ring
          _ < (27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) *
                ((144 ^ 3 * 256) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12 (by positivity)
          _ = ((144 ^ 3 * 256) * 27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * n ^ 12 *
                (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 62) (b := 12) (by decide) (by norm_num) hfinal
  -- Now `w ^ 2 ∣ σ(r₂^2) * Tail * σ(s_rem^2)`!
  have hw2_3 : w ^ 2 ∣ σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) := by
    have hcop5 : Nat.Coprime w (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) :=
      ((((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right (hw_p.coprime_iff_not_dvd.mpr hwv1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hwm2)
    exact (hcop5.pow_left 2).dvd_of_dvd_mul_left hw2_rest
  have h512_s : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 < 9 * (B.P.p + 1) ^ 4 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 8)) h512_sv
  have h2PL : 2 * L.prod ≤ B.P.p + 1 := by
    have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
    exact le_trans (by
      calc 2 * L.prod = (2 * L.prod) * 1 := by ring
        _ ≤ (2 * L.prod) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 * L.prod * D.s_rem * D.v₁ ^ 2 := by ring) D.hh_le
  -- Subcase 1: `w ^ 2 ∣ σ(r₂^2)` ⇒ `q^5 < 2187 * r₂^4` ⇒ `c2c_tw1_len_ge3_close_49_82`
  by_cases hw2_r2 : w ^ 2 ∣ σ 1 (B.r₂ ^ 2)
  · rw [sigma_one_prime_sq_c2c B.hr₂_p] at hw2_r2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw2 : Nat.Coprime B.q (w ^ 2) := ((Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm).pow_right 2
    have hcop_r1w2 : Nat.Coprime B.r₁ (w ^ 2) := ((Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm).pow_right 2
    have hd : B.q * B.r₁ * w ^ 2 ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw2.mul_left hcop_r1w2).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hw2_r2
    have h4qr12 : 4 * B.q * B.r₁ ^ 2 < 9 * B.r₂ ^ 2 := by
      have h1 : 2 * (B.q * B.r₁ * w ^ 2) < 3 * B.r₂ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
      calc 4 * B.q * B.r₁ ^ 2 = 2 * B.q * B.r₁ * (2 * B.r₁) := by ring
        _ < 2 * B.q * B.r₁ * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (2 * (B.q * B.r₁ * w ^ 2)) := by ring
        _ < 3 * (3 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 9 * B.r₂ ^ 2 := by ring
    have htw1' : B.q ^ 5 < 2187 * B.r₂ ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h4qr12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw2 2
      refine Nat.lt_of_mul_lt_mul_left (a := 4 * B.r₂ ^ 2) ?_
      calc (4 * B.r₂ ^ 2) * B.q ^ 5 = 4 * B.q ^ 3 * (B.q * B.r₂) ^ 2 := by ring
        _ ≤ 4 * B.q ^ 3 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = (4 * B.q * B.r₁ ^ 2) ^ 3 := by ring
        _ < (9 * B.r₂ ^ 2) ^ 3 := h3
        _ = 729 * B.r₂ ^ 6 := by ring
        _ ≤ (4 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by
            calc 729 * B.r₂ ^ 6 ≤ (4 * 2187) * B.r₂ ^ 6 := Nat.mul_le_mul_right _ (by decide)
              _ = (4 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by ring
    exact c2c_tw1_len_ge3_close_37_62 B hM D htw1'
  -- Subcase 2: `w ^ 2 ∣ σ(s_rem^2)` ⇒ `128 * r₁^2 * r₂^7 < 81 * (p+1)^4`
  by_cases hw2_s : w ^ 2 ∣ σ 1 (D.s_rem ^ 2)
  · have hw2_lt : w ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw2_s) D.hσs_lt
    have hr12_9s4 : B.r₁ ^ 2 < 9 * D.s_rem ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw2_lt (by decide : 2 ≠ 0)
      have hmul : 4 * B.r₁ ^ 2 < 4 * (9 * D.s_rem ^ 4) := by
        calc 4 * B.r₁ ^ 2 = (2 * B.r₁) ^ 2 := by ring
          _ < (3 * w ^ 2) ^ 2 := h2
          _ = 9 * (w ^ 2) ^ 2 := by ring
          _ < 9 * (2 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 4 * (9 * D.s_rem ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 ≤ 512 * B.r₁ ^ 2 * B.r₂ ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = (512 * B.r₂ ^ 7) * B.r₁ ^ 2 := by ring
        _ < (512 * B.r₂ ^ 7) * (9 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr12_9s4 (by positivity)
        _ = 9 * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) := by ring
        _ < 9 * (9 * (B.P.p + 1) ^ 4) := Nat.mul_lt_mul_of_pos_left h512_s (by decide)
        _ = 81 * (B.P.p + 1) ^ 4 := by ring
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  -- Subcase 3: `w ^ 2 ∣ Tail` ⇒ `c2c_len3_sq_dvd_Ltail_PL4_gt` ⇒ `128 * r₁^2 * r₂^7 < 81 * (p+1)^4`
  by_cases hw2_T : w ^ 2 ∣ Tail
  · have hT := c2c_len3_sq_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hw2_T
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hmul : 9 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) < 9 * (81 * (B.P.p + 1) ^ 4) := by
        calc 9 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) = 1152 * (B.r₁ ^ 2 * B.r₂ ^ 7) := by ring
          _ ≤ 16384 * (B.r₁ ^ 2 * B.r₂ ^ 7) := Nat.mul_le_mul_right _ (by decide)
          _ = 16 * (256 * B.r₂ ^ 7) * (2 * B.r₁) ^ 2 := by ring
          _ < 16 * (256 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = 9 * 16 * (256 * w ^ 4 * B.r₂ ^ 7) := by ring
          _ < 9 * 16 * (81 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hT (by decide)
          _ = 9 * (81 * (2 * L.prod) ^ 4) := by ring
          _ ≤ 9 * (81 * (B.P.p + 1) ^ 4) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left h2PL 4))
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  -- Remaining 3 pairs among `{σ(r₂^2), Tail, σ(s_rem^2)}`:
  have hmem_T : w ∣ Tail → ∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1 := fun hwT ↦ by
    by_contra hnone; push Not at hnone
    have hcop : Nat.Coprime w Tail := coprime_prime_list_prod_c2c hw_p fun x hx ↦ by
      rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval x (by simp [hx])).1)]
      exact hnone x hx
    exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hwT))
  have mk_wr2 : w ∣ σ 1 (B.r₂ ^ 2) → 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4 := fun hwr2 ↦ by
    rw [sigma_one_prime_sq_c2c B.hr₂_p] at hwr2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
    have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hwr2
    have h1 : 2 * (B.q * B.r₁ * w) < 3 * B.r₂ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
    have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    calc 8 * B.q ^ 2 * B.r₁ ^ 3 = 4 * B.q ^ 2 * B.r₁ ^ 2 * (2 * B.r₁) := by ring
      _ < 4 * B.q ^ 2 * B.r₁ ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
      _ = 3 * (2 * (B.q * B.r₁ * w)) ^ 2 := by ring
      _ < 3 * (3 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * B.r₂ ^ 4 := by ring
  by_cases hw_r2 : w ∣ σ 1 (B.r₂ ^ 2)
  · have hw_Ts : w ∣ Tail * σ 1 (D.s_rem ^ 2) :=
      prime_dvd_of_sq_dvd_mul_c2c hw_p (by rwa [mul_assoc] at hw2_3) hw2_r2
    rcases hw_p.dvd_mul.mp hw_Ts with hw_T | hw_s
    · -- Pair `w ∣ σ(r₂^2) ∧ w ∣ Tail`
      obtain ⟨x, hx_mem, hw_x⟩ := hmem_T hw_T
      have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
      have h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4 := by
        calc 256 * B.r₁ * B.r₂ ^ 7 ≤ 1024 * B.r₁ * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 16 * (32 * B.r₂ ^ 7) * (2 * B.r₁) := by ring
          _ < 16 * (32 * B.r₂ ^ 7) * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ = 3 * 16 * (32 * w ^ 2 * B.r₂ ^ 7) := by ring
          _ < 3 * 16 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4_w (by decide)
          _ = 27 * (2 * L.prod) ^ 4 := by ring
          _ ≤ 27 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h2PL 4)
      exact c2c_len3_close_of_r1_r27_wr2 B hSR h256 (mk_wr2 hw_r2)
    · -- Pair `w ∣ σ(r₂^2) ∧ w ∣ σ(s_rem^2)`
      have hw_lt : w < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
      have h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4 := by
        have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
        calc 256 * B.r₁ * B.r₂ ^ 7 = (128 * B.r₂ ^ 7) * (2 * B.r₁) := by ring
          _ < (128 * B.r₂ ^ 7) * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ < (128 * B.r₂ ^ 7) * (3 * (2 * D.s_rem ^ 2) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
          _ = 3 * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) := by ring
          _ < 3 * (9 * (B.P.p + 1) ^ 4) := Nat.mul_lt_mul_of_pos_left h512_s (by decide)
          _ = 27 * (B.P.p + 1) ^ 4 := by ring
      exact c2c_len3_close_of_r1_r27_wr2 B hSR h256 (mk_wr2 hw_r2)
  · -- Remaining pair: `w ∣ Tail ∧ w ∣ σ(s_rem^2)`!
    have hw2_Ts : w ^ 2 ∣ Tail * σ 1 (D.s_rem ^ 2) :=
      ((hw_p.coprime_iff_not_dvd.mpr hw_r2).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hw2_3)
    have hw_T : w ∣ Tail := prime_dvd_of_sq_dvd_mul_c2c hw_p (by rwa [mul_comm]) hw2_s
    have hw_s : w ∣ σ 1 (D.s_rem ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_Ts hw2_T
    obtain ⟨x, hx_mem, hw_x⟩ := hmem_T hw_T
    have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
    have hw_lt : w < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have h2PLs : 2 * L.prod * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) D.hh_le
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = (32 * B.r₂ ^ 7) * (2 * B.r₁) ^ 2 := by ring
        _ < (32 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 9 * (32 * w ^ 2 * B.r₂ ^ 7) * w ^ 2 := by ring
        _ < 9 * (9 * L.prod ^ 4) * (2 * D.s_rem ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left hPL4_w (by decide)) hsq
        _ = 81 * 4 * (L.prod ^ 4 * D.s_rem ^ 4) := by ring
        _ ≤ 81 * 16 * (L.prod ^ 4 * D.s_rem ^ 4) := Nat.mul_le_mul_right _ (by decide)
        _ = 81 * (2 * L.prod * D.s_rem) ^ 4 := by ring
        _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left h2PLs 4)
    exact c2c_len3_close_of_r12_r27 B htw2 h128

/-- **[Unconditional Complete Closure of ALL `|L| ≥ 3` (Across Every Exit) — `43/72`]**:
Kills `|L| ≥ 3` before even dispatching on the exit prime `u`! -/
theorem c2c_close_len_ge3_37_62 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 62 < n ^ 37 := by
  set L := B.r₂ :: y₁ :: y₂ :: rest
  rcases B.htwin with htw1 | htw2 | htw3
  · exact c2c_tw1_len_ge3_close_37_62 B hM D htw1
  · have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
    have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
    have hPL4 : 32 * B.r₂ ^ 7 < 9 * L.prod ^ 4 := c2c_len3_PL4_gt B hM
    have h512_sv : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 < 9 * (B.P.p + 1) ^ 4 := by
      have hspos := D.hs_pos; have hvpos := D.hv_pos
      calc 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 = (16 * D.s_rem ^ 4 * D.v₁ ^ 8) * (32 * B.r₂ ^ 7) := by ring
        _ < (16 * D.s_rem ^ 4 * D.v₁ ^ 8) * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
        _ = 9 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ^ 4 := by ring
        _ ≤ 9 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left D.hh_le 4)
    have h512 : 512 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4 := by
      have h1 : 1 ≤ D.s_rem ^ 4 * D.v₁ ^ 8 := Nat.mul_pos (pow_pos D.hs_pos 4) (pow_pos D.hv_pos 8)
      refine lt_of_le_of_lt ?_ h512_sv
      calc 512 * B.r₂ ^ 7 = (512 * B.r₂ ^ 7) * 1 := by ring
        _ ≤ (512 * B.r₂ ^ 7) * (D.s_rem ^ 4 * D.v₁ ^ 8) := Nat.mul_le_mul_left _ h1
        _ = 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 := by ring
    have hn4 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 < 144 * n ^ 4 := by
      have hn4' := Nat.pow_lt_pow_left D.hn_main (by decide : 4 ≠ 0)
      have hspos := D.hs_pos; have hwpos := D.hw_pos
      calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8
          = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.s_rem ^ 4 * D.w_rem ^ 8) * (32 * B.r₂ ^ 7) := by ring
        _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.s_rem ^ 4 * D.w_rem ^ 8) * (9 * L.prod ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
        _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 4 := by ring
        _ < 9 * (2 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left hn4' (by decide)
        _ = 144 * n ^ 4 := by ring
    have close_S4 : B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod → (radical n) ^ 62 < n ^ 37 := fun hS4 ↦ by
      obtain ⟨x, hx_mem, hr₁_x⟩ := B.r1_dvd_sigma_Ltail_mem hM hS4
      exact absurd (c2c_len3_S4_exfalso B hM D htw2 hx_mem hr₁_x) False.elim
    have close_S6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS6 ↦ by
      obtain ⟨_, _, _, _, hr3a, _, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h512_s : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 < 9 * (B.P.p + 1) ^ 4 := by
        refine lt_of_le_of_lt ?_ h512_sv
        exact Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 8)
      have hspos := D.hs_pos
      have hp57 : (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p ^ 57 <
          (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56) * B.P.p ^ 56 := by
        have h14 := Nat.pow_lt_pow_left h512_s (by decide : 14 ≠ 0)
        have hr8 := Nat.pow_le_pow_left hr3a 8
        have hr49 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 49 ≠ 0)
        have h56 := Nat.pow_le_pow_left B.hp1_le 56
        refine Nat.lt_of_mul_lt_mul_left (a := B.r₂ ^ 98 * D.s_rem ^ 56) ?_
        calc (B.r₂ ^ 98 * D.s_rem ^ 56) * ((512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p ^ 57)
            = 512 ^ 14 * 224 ^ 56 * B.r₂ ^ 98 * D.s_rem ^ 56 * (B.P.p ^ 8 * (5329 * B.P.p) ^ 49) := by ring
          _ < 512 ^ 14 * 224 ^ 56 * B.r₂ ^ 98 * D.s_rem ^ 56 * ((17 * D.s_rem ^ 7) ^ 8 * (7204 * B.r₂ ^ 2) ^ 49) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hr8 hr49 (by positivity)) (by positivity)
          _ = 17 ^ 8 * 7204 ^ 49 * 224 ^ 56 * (B.r₂ ^ 98 * D.s_rem ^ 56) * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) ^ 14 := by ring
          _ < 17 ^ 8 * 7204 ^ 49 * 224 ^ 56 * (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 * (B.P.p + 1) ^ 4) ^ 14 :=
              Nat.mul_lt_mul_of_pos_left h14 (by positivity)
          _ = (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * (224 * (B.P.p + 1)) ^ 56) := by ring
          _ ≤ (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * (225 * B.P.p) ^ 56) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h56)
          _ = (B.r₂ ^ 98 * D.s_rem ^ 56) * ((9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56) * B.P.p ^ 56) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p < 9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 56) ?_
          simpa only [show B.P.p * B.P.p ^ 56 = B.P.p ^ 57 by ring, mul_assoc] using hp57
        have hcoef : 9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56 ≤ (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * 10 ^ 10 := by
          norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
      have hr1_lt : L.prod * B.r₁ < B.P.p := by
        have hle1 : B.r₁ ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7
        have h1 : L.prod * B.r₁ ≤ L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
          calc L.prod * B.r₁ ≤ L.prod * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle1
            _ ≤ (L.prod * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
        exact lt_of_le_of_lt h1 D.hv_sigma_lt
      have h32 : 32 * B.r₁ ^ 4 * B.r₂ ^ 7 < 9 * B.P.p ^ 4 := by
        calc 32 * B.r₁ ^ 4 * B.r₂ ^ 7 = B.r₁ ^ 4 * (32 * B.r₂ ^ 7) := by ring
          _ < B.r₁ ^ 4 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
          _ = 9 * (L.prod * B.r₁) ^ 4 := by ring
          _ < 9 * B.P.p ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hr1_lt (by decide)) (by decide)
      have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
        have h4 : 4 * B.r₁ ^ 2 ≤ B.r₁ ^ 4 := by
          have : 4 ≤ B.r₁ ^ 2 := by have := B.hr1_17; nlinarith
          calc 4 * B.r₁ ^ 2 ≤ B.r₁ ^ 2 * B.r₁ ^ 2 := Nat.mul_le_mul_right _ this
            _ = B.r₁ ^ 4 := by ring
        calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = 32 * (4 * B.r₁ ^ 2) * B.r₂ ^ 7 := by ring
          _ ≤ 32 * B.r₁ ^ 4 * B.r₂ ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 h4)
          _ < 9 * B.P.p ^ 4 := h32
          _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_succ _) 4)
      exact c2c_len3_close_of_r12_r27 B htw2 h128
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨_, hS4⟩ | ⟨hS3, hS5⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `r₁ ∣ k` ⇒ `5329 * r₁ * p < 7204 * r₂^2` ⇒ `(r₂^7 < p^4)^6` + `Tw2` ⇒ `p^25 < C * p^24`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have hq73 := B.hq73; have hp224 := B.hp224
        have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
        have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
          (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
        exact Nat.le_of_dvd (by have := B.hk3; omega)
          (((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_r22 : 5329 * B.r₁ * B.P.p < 7204 * B.r₂ ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
          have : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
            calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
              _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
              _ ≤ 5403 * B.q ^ 2 := h2
              _ = 3 * (1801 * B.q ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_left this (by decide)
        have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
          calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
            _ = 4 * B.r₂ ^ 2 := by ring
        calc 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := h3
          _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
          _ = 7204 * B.r₂ ^ 2 := by ring
      -- `5329 * r₁ * p < 7204 * r₂^2` + `r₁^3 ≥ q*r₂/4` ⇒ `r₂^7` gives `p^{28/3} > p^8`!
      -- Even simpler: `5329 * r₁ * p < 7204 * r₂^2` ⇒ `128 * r₁^2 * r₂^7`? No, cube `hr1p_r22`:
      -- `5329^3 * r₁^3 * p^3 < 7204^3 * r₂^6`, use `q*r₂ ≤ 4*r₁^3` ⇒ `5329^3 * q * p^3 < 4 * 7204^3 * r₂^5`!
      -- Square: `5329^6 * q^2 * p^6 < 16 * 7204^6 * r₂^10` ⇒ `5329^7 * p^7 < 16 * 1801 * 7204^6 * r₂^10`!
      -- Combine with `(512 * r₂^7 < 9 * (p+1)^4)^10` and `(...)^7`:
      -- `512^10 * 5329^49 * p^49 < 9^10 * (16*1801*7204^6)^7 * (p+1)^40` ⇒ `p^9 < C` (`p < 10^5`)!
      have hp7_r210 : 5329 ^ 7 * B.P.p ^ 7 < 16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10 := by
        have h3 := Nat.pow_lt_pow_left hr1p_r22 (by decide : 3 ≠ 0)
        have hq_r25 : 5329 ^ 3 * B.q * B.P.p ^ 3 < 4 * 7204 ^ 3 * B.r₂ ^ 5 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₂) ?_
          calc 5329 ^ 3 * B.q * B.P.p ^ 3 * B.r₂ = 5329 ^ 3 * B.P.p ^ 3 * (B.q * B.r₂) := by ring
            _ ≤ 5329 ^ 3 * B.P.p ^ 3 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
            _ = 4 * (5329 * B.r₁ * B.P.p) ^ 3 := by ring
            _ < 4 * (7204 * B.r₂ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
            _ = 4 * 7204 ^ 3 * B.r₂ ^ 5 * B.r₂ := by ring
        have hsq := Nat.pow_lt_pow_left hq_r25 (by decide : 2 ≠ 0)
        calc 5329 ^ 7 * B.P.p ^ 7 = 5329 ^ 6 * B.P.p ^ 6 * (5329 * B.P.p) := by ring
          _ ≤ 5329 ^ 6 * B.P.p ^ 6 * (1801 * B.q ^ 2) := Nat.mul_le_mul_left _ B.hp_q2
          _ = 1801 * (5329 ^ 3 * B.q * B.P.p ^ 3) ^ 2 := by ring
          _ < 1801 * (4 * 7204 ^ 3 * B.r₂ ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10 := by ring
      have hp49 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 <
          (9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40) * B.P.p ^ 40 := by
        have h10 := Nat.pow_lt_pow_left h512 (by decide : 10 ≠ 0)
        have h7 := Nat.pow_lt_pow_left hp7_r210 (by decide : 7 ≠ 0)
        have h40 := Nat.pow_le_pow_left B.hp1_le 40
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 70) ?_
        calc (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 * B.r₂ ^ 70
            = 224 ^ 40 * ((5329 ^ 7 * B.P.p ^ 7) ^ 7 * (512 * B.r₂ ^ 7) ^ 10) := by ring
          _ < 224 ^ 40 * ((16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10) ^ 7 * (9 * (B.P.p + 1) ^ 4) ^ 10) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 h10) (by decide)
          _ = 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * (224 * (B.P.p + 1)) ^ 40 * B.r₂ ^ 70 := by ring
          _ ≤ 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * (225 * B.P.p) ^ 40 * B.r₂ ^ 70 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
          _ = (9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40) * B.P.p ^ 40 * B.r₂ ^ 70 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 9 <
            9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
          simpa only [show B.P.p ^ 9 * B.P.p ^ 40 = B.P.p ^ 49 by ring, mul_assoc] using hp49
        have hcoef : 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40 ≤
            (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * (10 ^ 10) ^ 9 := by norm_num
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `S2`: `54 * r₁ < K^4`, combine with `hn4` (`a=43, b=8, k=84`)!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
      have hn4_d : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 < 144 * n ^ 4 := by
        have hsw : 1 ≤ D.s_rem ^ 4 * D.w_rem ^ 8 := Nat.mul_pos (pow_pos D.hs_pos 4) (pow_pos D.hw_pos 8)
        refine lt_of_le_of_lt ?_ hn4
        calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7
            = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * 1 := by ring
          _ ≤ _ * (D.s_rem ^ 4 * D.w_rem ^ 8) := Nat.mul_le_mul_left _ hsw
          _ = _ := by ring
      have hfinal : (32 ^ 2 * 54 ^ 21 * 17 * 5329 ^ 27) * B.P.p ^ 43 <
          (144 ^ 2 * 4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * n ^ 8 * (B.P.m / radical B.P.m) ^ 84 := by
        have h2 := Nat.pow_lt_pow_left hn4_d (by decide : 2 ≠ 0)
        have hK21 := Nat.pow_lt_pow_left hK4_r1 (by decide : 21 ≠ 0)
        have htw12 := Nat.pow_le_pow_left htw2 12
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 26 ≠ 0)
        have hq27 := Nat.pow_le_pow_left B.hp_q2 27
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) ?_
        calc (32 ^ 2 * 54 ^ 21 * 17 * 5329 ^ 27) * B.P.p ^ 43 * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26)
            = 32 ^ 2 * 54 ^ 21 * 17 * B.P.p ^ 16 * B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26 * (5329 * B.P.p) ^ 27 := by ring
          _ ≤ 32 ^ 2 * 54 ^ 21 * 17 * B.P.p ^ 16 * B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26 * (1801 * B.q ^ 2) ^ 27 :=
              Nat.mul_le_mul_left _ hq27
          _ = 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (17 * (B.q * B.r₂) ^ 12) * B.q ^ 26 := by ring
          _ ≤ 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (B.r₁ * (4 * B.r₁ ^ 3) ^ 12) * B.q ^ 26 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw12))
          _ < 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (B.r₁ * (4 * B.r₁ ^ 3) ^ 12) * (2 * B.r₂) ^ 26 :=
              Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
          _ = (4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) *
                ((32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) ^ 2 * (54 * B.r₁) ^ 21) := by ring
          _ < (4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) *
                ((144 * n ^ 4) ^ 2 * ((B.P.m / radical B.P.m) ^ 4) ^ 21) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK21) (by positivity)
          _ = (144 ^ 2 * 4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * n ^ 8 * (B.P.m / radical B.P.m) ^ 84 *
                (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) := by ring
      exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 43) (b := 8) (k := 84)
        (by decide) (by decide) (by norm_num) hfinal
    · -- `S3_sq`: `q^5 < 2187 * r₂^4` ⇒ `c2c_tw1_len_ge3_close_37_62`!
      have hcop : Nat.Coprime B.q (B.r₁ ^ 2) := ((Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm).pow_right 2
      have hqr12 : 2 * B.q * B.r₁ ^ 2 < 3 * B.r₂ ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3sq
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have htw1' : B.q ^ 5 < 2187 * B.r₂ ^ 4 := by
        have h3 := Nat.pow_lt_pow_left hqr12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 8 * B.r₂ ^ 2) ?_
        calc (8 * B.r₂ ^ 2) * B.q ^ 5 = 8 * B.q ^ 3 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 8 * B.q ^ 3 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 16 * (2 * B.q * B.r₁ ^ 2) ^ 3 := by ring
          _ < 16 * (3 * B.r₂ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 432 * B.r₂ ^ 6 := by ring
          _ ≤ (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by
              calc 432 * B.r₂ ^ 6 ≤ (8 * 2187) * B.r₂ ^ 6 := Nat.mul_le_mul_right _ (by decide)
                _ = (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by ring
      exact c2c_tw1_len_ge3_close_37_62 B hM D htw1'
    · exact close_S4 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS4sq)
    · -- Core 5: `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `p^8 * q^8 * r₁^16 * r₂^7 < 72 * n^4` ⇒ `h72^6` (`a = 125, b = 24`)!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h72 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7 < 72 * n ^ 4 := by
        have h4 := Nat.pow_lt_pow_left hw2 (by decide : 4 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
        calc 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7)
            = 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (B.r₁ ^ 2) ^ 4 := by ring
          _ < 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * D.w_rem ^ 2) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ ≤ (2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * D.w_rem ^ 2) ^ 4) * D.s_rem ^ 4 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
          _ = 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 := by ring
          _ < 144 * n ^ 4 := hn4
          _ = 2 * (72 * n ^ 4) := by ring
      have hfinal : 5329 ^ 77 * B.P.p ^ 125 < (72 ^ 6 * 4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * n ^ 24 := by
        have h6 := Nat.pow_lt_pow_left h72 (by decide : 6 ≠ 0)
        have htw32 := Nat.pow_le_pow_left htw2 32
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 74 ≠ 0)
        have hq77 := Nat.pow_le_pow_left B.hp_q2 77
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) ?_
        calc 5329 ^ 77 * B.P.p ^ 125 * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74)
            = B.P.p ^ 48 * B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74 * (5329 * B.P.p) ^ 77 := by ring
          _ ≤ B.P.p ^ 48 * B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74 * (1801 * B.q ^ 2) ^ 77 :=
              Nat.mul_le_mul_left _ hq77
          _ = 1801 ^ 77 * B.P.p ^ 48 * B.q ^ 202 * B.r₁ ^ 96 * B.r₂ ^ 42 * ((B.q * B.r₂) ^ 32 * B.q ^ 74) := by ring
          _ < 1801 ^ 77 * B.P.p ^ 48 * B.q ^ 202 * B.r₁ ^ 96 * B.r₂ ^ 42 * ((4 * B.r₁ ^ 3) ^ 32 * (2 * B.r₂) ^ 74) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw32 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) *
                (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7) ^ 6 := by ring
          _ < (4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) * (72 * n ^ 4) ^ 6 :=
              Nat.mul_lt_mul_of_pos_left h6 (by positivity)
          _ = (72 ^ 6 * 4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * n ^ 24 * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 125) (b := 24) (by decide) (by norm_num) hfinal
    · exact close_S6 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS6sq)
    · exact close_S4 hS4
    · -- **`S3 + S5` (`r₁ ∣ r₂^2+r₂+1 ∧ r₁ ∣ σ(w_rem^2)`)**: split `SR1 / SR2 / QR2`, then chase `w^2 ∣ P.index`!
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hqr1 : B.q * B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 := hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3
      have hsr := c2_reciprocal_super_rigidity B.hq_p.pos B.hc1 B.hr₁_p.pos B.hr₁_lt_r₂
        B.ha1_eq B.hsign hqr1
      have hr1_quad : 289 * (B.r₁ ^ 2 + B.r₁ + 1) ≤ 307 * B.r₁ ^ 2 := by nlinarith only [B.hr1_17]
      rcases hsr with hSR1 | ⟨hSR2, _⟩ | hQR2
      · have hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ^ 2 ≤ _ * B.r₁ ^ 2) (pow_pos hr1pos 2)
          calc 289 ^ 3 * B.q ^ 3 * B.r₁ ^ 2 = 289 ^ 3 * (B.q ^ 3 * B.r₁ ^ 2) := by ring
            _ ≤ 289 ^ 3 * (27 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 3) := Nat.mul_le_mul_left _ hSR1
            _ = 27 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 3 := by ring
            _ ≤ 27 * (307 * B.r₁ ^ 2) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr1_quad 3)
            _ = 27 * 307 ^ 3 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
        exact c2c_len3_S3_S5_w_chase B hM D htw2 (Or.inl hSR1') hS3 hS5 hPL4 h512_sv h512 hn4
      · have hSR2' : B.r₁ ^ 2 * B.q ^ 3 ≤ 48 * B.r₂ ^ 4 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : B.r₁ ^ 2 ≤ B.r₁ ^ 2 + B.r₁ + 1)) hSR2
        have hq7_r1 : B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 := by
          have h4 := Nat.pow_le_pow_left htw2 4
          refine Nat.le_of_mul_le_mul_right (?_ : _ * (B.r₁ ^ 2 * B.r₂ ^ 4) ≤ _ * (B.r₁ ^ 2 * B.r₂ ^ 4))
            (by positivity)
          calc B.q ^ 7 * (B.r₁ ^ 2 * B.r₂ ^ 4) = (B.r₁ ^ 2 * B.q ^ 3) * (B.q * B.r₂) ^ 4 := by ring
            _ ≤ (48 * B.r₂ ^ 4) * (4 * B.r₁ ^ 3) ^ 4 := Nat.mul_le_mul hSR2' h4
            _ = 12288 * B.r₁ ^ 10 * (B.r₁ ^ 2 * B.r₂ ^ 4) := by ring
        have hq11_r2 : B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10 := by
          have h2 := Nat.pow_le_pow_left htw2 2
          have h3 := Nat.pow_le_pow_left hSR2' 3
          refine Nat.le_of_mul_le_mul_right (?_ : _ * (B.r₁ ^ 6 * B.r₂ ^ 2) ≤ _ * (B.r₁ ^ 6 * B.r₂ ^ 2))
            (by positivity)
          calc B.q ^ 11 * (B.r₁ ^ 6 * B.r₂ ^ 2) = (B.q * B.r₂) ^ 2 * (B.r₁ ^ 2 * B.q ^ 3) ^ 3 := by ring
            _ ≤ (4 * B.r₁ ^ 3) ^ 2 * (48 * B.r₂ ^ 4) ^ 3 := Nat.mul_le_mul h2 h3
            _ = 1769472 * B.r₂ ^ 10 * (B.r₁ ^ 6 * B.r₂ ^ 2) := by ring
        exact c2c_len3_S3_S5_w_chase B hM D htw2 (Or.inr ⟨hq7_r1, hq11_r2⟩) hS3 hS5 hPL4 h512_sv h512 hn4
      · -- `QR2`: `q^2 * r₁ ≤ 4 * r₂^2` + `Tw2` ⇒ `q^7 ≤ 256 * r₂^5` ⇒ `P.p ≤ 10 ^ 10`!
        have hq7 : B.q ^ 7 ≤ 256 * B.r₂ ^ 5 := by
          have h3 := Nat.pow_le_pow_left hQR2 3
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₂ ≤ _ * B.r₂) hr2pos
          calc B.q ^ 7 * B.r₂ = B.q ^ 6 * (B.q * B.r₂) := by ring
            _ ≤ B.q ^ 6 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
            _ = 4 * (B.q ^ 2 * B.r₁) ^ 3 := by ring
            _ ≤ 4 * (4 * B.r₂ ^ 2) ^ 3 := Nat.mul_le_mul_left 4 h3
            _ = 256 * B.r₂ ^ 5 * B.r₂ := by ring
        have hp49 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 <
            (9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40) * B.P.p ^ 40 := by
          have h10 := Nat.pow_lt_pow_left h512 (by decide : 10 ≠ 0)
          have h14 := Nat.pow_le_pow_left hq7 14
          have h49 := Nat.pow_le_pow_left B.hp_q2 49
          have h40 := Nat.pow_le_pow_left B.hp1_le 40
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 70) ?_
          calc (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 * B.r₂ ^ 70
              = 512 ^ 10 * 224 ^ 40 * (5329 * B.P.p) ^ 49 * B.r₂ ^ 70 := by ring
            _ ≤ 512 ^ 10 * 224 ^ 40 * (1801 * B.q ^ 2) ^ 49 * B.r₂ ^ 70 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h49)
            _ = 1801 ^ 49 * 224 ^ 40 * ((B.q ^ 7) ^ 14 * (512 * B.r₂ ^ 7) ^ 10) := by ring
            _ < 1801 ^ 49 * 224 ^ 40 * ((256 * B.r₂ ^ 5) ^ 14 * (9 * (B.P.p + 1) ^ 4) ^ 10) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt h14 h10 (by positivity)) (by decide)
            _ = 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * (224 * (B.P.p + 1)) ^ 40 * B.r₂ ^ 70 := by ring
            _ ≤ 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * (225 * B.P.p) ^ 40 * B.r₂ ^ 70 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
            _ = (9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40) * B.P.p ^ 40 * B.r₂ ^ 70 := by ring
        have hp_le : B.P.p ≤ 10 ^ 10 := by
          have h1 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 9 <
              9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40 := by
            refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
            simpa only [show B.P.p ^ 9 * B.P.p ^ 40 = B.P.p ^ 49 by ring, mul_assoc] using hp49
          have hcoef : 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40 ≤
              (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * (10 ^ 10) ^ 9 := by norm_num
          exact le_of_lt (lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _)
            (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
        exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_37_62 B hM (by simp [L]) htw3

/-- Legacy `49/82` wrapper for `|L| ≥ 3` closure. -/
theorem c2c_close_len_ge3_43_72 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2 (c2c_close_len_ge3_37_62 B hM D)

theorem c2c_close_len_ge3_49_82 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len_ge3_43_72 B hM D)

/-! #### Exit 7b (`|L| = 2`, `L = [r₂, t]`) Complete Closure -/

/-- Exact `d_B` formula for any squarefree prime set `S₀` with `∀ x ∈ S₀, ¬ (x^2 ∣ h)`:
`(∏ S₀)^2 / gcd(h, (∏ S₀)^2) = (∏ S₀.filter (· ∣ h)) * (∏ S₀.filter (¬ · ∣ h))^2`. -/
theorem dB_eq_of_S0_split {h : ℕ} (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x.Prime ∧ ¬ (x ^ 2 ∣ h)) :
    let B₀ := ∏ x ∈ S₀, x
    let S_h := S₀.filter (· ∣ h)
    let S_nh := S₀.filter (fun x ↦ ¬ (x ∣ h))
    B₀ ^ 2 / Nat.gcd h (B₀ ^ 2) = (∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2 := by
  classical
  intro B₀ S_h S_nh
  have hB₀_sp : B₀ = (∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) :=
    (Finset.prod_filter_mul_prod_filter_not S₀ (· ∣ h) id).symm
  have hSh_pos : 0 < ∏ x ∈ S_h, x := Finset.prod_pos fun x hx ↦ (hS₀ x (Finset.mem_filter.mp hx).1).1.pos
  have hSh_dvd_h : (∏ x ∈ S_h, x) ∣ h :=
    finset_prod_dvd_of_primes_c2c fun x hx ↦ ⟨(hS₀ x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hSh_dvd_B2 : (∏ x ∈ S_h, x) ∣ B₀ ^ 2 := by
    rw [hB₀_sp, mul_pow, sq]; exact ⟨(∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2, by ring⟩
  have hgcd_eq : Nat.gcd h (B₀ ^ 2) = ∏ x ∈ S_h, x := by
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hSh_dvd_h hSh_dvd_B2)
    set g := Nat.gcd h (B₀ ^ 2)
    have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h (B₀ ^ 2)
    have hg_dvd_B2 : g ∣ (∏ x ∈ S_nh, x) ^ 2 * ((∏ x ∈ S_h, x) ^ 2) := by
      have : (∏ x ∈ S_nh, x) ^ 2 * (∏ x ∈ S_h, x) ^ 2 = B₀ ^ 2 := by rw [hB₀_sp]; ring
      rw [this]; exact Nat.gcd_dvd_right h (B₀ ^ 2)
    have hcop_g_Snh : Nat.Coprime g ((∏ x ∈ S_nh, x) ^ 2) :=
      (Nat.Coprime.prod_right fun x hx ↦
        have hx' : x ∈ S₀ ∧ ¬ (x ∣ h) := Finset.mem_filter.mp (show x ∈ S₀.filter (fun y ↦ ¬ (y ∣ h)) from hx)
        (((hS₀ x hx'.1).1.coprime_iff_not_dvd.mpr
          (fun hxg ↦ hx'.2 (dvd_trans hxg hg_dvd_h))).symm)).pow_right 2
    have hg_dvd_Sh2 : g ∣ (∏ x ∈ S_h, x) ^ 2 * 1 := by
      simpa only [mul_one] using hcop_g_Snh.dvd_of_dvd_mul_left hg_dvd_B2
    have hstrip := strip_finset_c2c (h := g) (S := S_h) 1
      (fun x hx ↦ ⟨(hS₀ x (Finset.mem_filter.mp hx).1).1,
        fun hsq ↦ (hS₀ x (Finset.mem_filter.mp hx).1).2 (dvd_trans hsq hg_dvd_h)⟩) hg_dvd_Sh2
    simpa only [mul_one] using hstrip
  rw [hgcd_eq, hB₀_sp, mul_pow, show (∏ x ∈ S_h, x) ^ 2 * (∏ x ∈ S_nh, x) ^ 2 =
      (∏ x ∈ S_h, x) * ((∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2) by ring,
    Nat.mul_div_cancel_left _ hSh_pos]

private theorem c2c_sat_contra_p {n q z : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1) (hp_q : P.p ∣ q ^ 2 + q + 1)
    (hz_mem : z ∈ P.m.primeFactors) (hq_ne : q ≠ z) (hp_z : P.p ∣ σ 1 (z ^ (2 * P.m.factorization z))) :
    False := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hσm : σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 (m_pos_oc P).ne'), Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  have hp_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [he1, mul_one, sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors hq_mem)]; exact hp_q
  have hp2 : P.p ^ 2 ∣ P.p * P.index := by
    rw [← hσm_eq, sq, hσm, ← Finset.mul_prod_erase _ _ hq_mem]
    exact mul_dvd_mul hp_σq (dvd_trans hp_z (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hq_ne.symm, hz_mem⟩)))
  have hp_idx : P.p ∣ P.index := (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp (by rwa [sq] at hp2)
  have hp_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hp_idx ⟨P.s * P.v ^ 2, by rw [hm2_eq, mul_comm]⟩)
  exact (omega_and_radical_eq_of_params n P).2.1 (Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_m, (m_pos_oc P).ne'⟩)

private theorem c2c_sat_contra_two {n x s₁ s₂ z : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hx_mem : x ∈ P.m.primeFactors) (hx_e1 : P.m.factorization x = 1)
    (hs1_mem : s₁ ∈ P.m.primeFactors) (hs1_e1 : P.m.factorization s₁ = 1) (hxs1 : x ∣ s₁ ^ 2 + s₁ + 1)
    (hs2_mem : s₂ ∈ P.m.primeFactors) (hs2_e1 : P.m.factorization s₂ = 1) (hxs2 : x ∣ s₂ ^ 2 + s₂ + 1)
    (hz_mem : z ∈ P.m.primeFactors) (h12 : s₁ ≠ s₂) (h1z : s₁ ≠ z) (h2z : s₂ ≠ z)
    (hxz : x ∣ σ 1 (z ^ (2 * P.m.factorization z))) : False := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hσm : σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 (m_pos_oc P).ne'), Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx3_σ : x ^ 3 ∣ P.p * P.m ^ 2 := by
    have h1 : x ^ 3 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm, ← Finset.mul_prod_erase _ _ hs1_mem,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, hs2_mem⟩),
        show x ^ 3 = x * (x * x) by ring]
      refine mul_dvd_mul (by rw [hs1_e1, mul_one, sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors hs1_mem)]; exact hxs1)
        (mul_dvd_mul (by rw [hs2_e1, mul_one, sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors hs2_mem)]; exact hxs2)
          (dvd_trans hxz (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h2z.symm, Finset.mem_erase.mpr ⟨h1z.symm, hz_mem⟩⟩))))
    rw [hσm_eq] at h1
    exact dvd_trans h1 (mul_dvd_mul_left P.p ⟨P.s * P.v ^ 2, by rw [hm2_eq, mul_comm]⟩)
  have hx_nep : x ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hx_mem)
  have hx3_m2 : x ^ 3 ∣ P.m ^ 2 :=
    (((Nat.coprime_primes hx_p P.hp_prime).mpr hx_nep).pow_left 3).dvd_of_dvd_mul_left hx3_σ
  have hle := (hx_p.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_oc P).ne')).mp hx3_m2
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hx_e1] at hle; omega

private theorem c2c_sat_contra_h {n x s z : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hx_mem : x ∈ P.m.primeFactors) (hx_e1 : P.m.factorization x = 1) (hx_h : x ∣ P.s * P.v ^ 2)
    (hs_mem : s ∈ P.m.primeFactors) (hs_e1 : P.m.factorization s = 1) (hxs : x ∣ s ^ 2 + s + 1)
    (hz_mem : z ∈ P.m.primeFactors) (hsz : s ≠ z)
    (hxz : x ∣ σ 1 (z ^ (2 * P.m.factorization z))) : False := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hσm : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 (m_pos_oc P).ne'), Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx2_σ : x ^ 2 ∣ P.p * P.index := by
    rw [← hσm_eq, sq, hσm, ← Finset.mul_prod_erase _ _ hs_mem]
    exact mul_dvd_mul (by rw [hs_e1, mul_one, sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors hs_mem)]; exact hxs)
      (dvd_trans hxz (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hsz.symm, hz_mem⟩)))
  have hx_nep : x ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hx_mem)
  have hx2_idx : x ^ 2 ∣ P.index :=
    (((Nat.coprime_primes hx_p P.hp_prime).mpr hx_nep).pow_left 2).dvd_of_dvd_mul_left hx2_σ
  have hx3_m2 : x ^ 3 ∣ P.m ^ 2 := by
    rw [hm2_eq, show x ^ 3 = x * x ^ 2 by ring]; exact mul_dvd_mul hx_h hx2_idx
  have hle := (hx_p.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_oc P).ne')).mp hx3_m2
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hx_e1] at hle; omega

private theorem c2c_exit7b_len2_tw2_S4S5 {n t j₀ : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_val : t ∈ B.P.m.primeFactors ∧ t ≠ 3 ∧ B.P.m.factorization t = 1 ∧
      t ∣ B.P.s * B.P.v ^ 2 ∧ ¬ (t ^ 2 ∣ B.P.s * B.P.v ^ 2))
    (ht_p : t.Prime) (ht_odd : Odd t) (ht_mod3 : t % 3 = 1) (ht7 : 7 ≤ t)
    (hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1)
    (hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n)
    (h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hS4 : B.r₁ ∣ t ^ 2 + t + 1) (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have h2r1r2_3t2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
    have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
    linarith
  have hRes : B.P.p ^ 2 * B.r₁ ^ 4 < 108 * t ^ 7 := by
    obtain ⟨j₁, hj₁_raw⟩ := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
    have hj₁_eq : t ^ 2 + t + 1 = j₁ * (B.r₁ * B.r₂) := by rw [hj₁_raw, mul_comm]
    have hj₁1 : 1 ≤ j₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj₁_eq; omega
    have ht_p1 : t ∣ B.P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right ht_val.2.2.2.1 2
    exact c2c_7b2_S4_resultant B.hq_p B.hq_odd B.hr₁_odd B.hr₂_odd B.hq73 ht7 B.hr₁_lt_r₂ B.hk3 hj₁1
      B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 (by rw [hj₁_eq]; ring) ht_r2 ht_p1
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  let S₀ : Finset ℕ := {B.q, B.r₁, B.r₂, t, w}
  have ht_ne_r2 : t ≠ B.r₂ := by have hnd := hM.hnodup; simp only [List.nodup_cons, List.mem_singleton] at hnd; exact Ne.symm hnd.1
  have hS₀_ok : ∀ x ∈ S₀, x ∈ B.P.m.primeFactors ∧ B.P.m.factorization x = 1 ∧ ¬ (x ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨B.hq_mem, B.he1, fun h ↦ B.hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₁_mem, B.hf₁1, fun h ↦ B.hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₂_mem, B.hf₂1, B.hr₂_sq_nh⟩
    · exact ⟨ht_val.1, ht_val.2.2.1, ht_val.2.2.2.2⟩
    · exact ⟨hw_pf.1, hw_pf.2.2.2.1, fun h ↦ hw_pf.2.2.2.2 (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hSh_eq : S₀.filter (· ∣ B.P.s * B.P.v ^ 2) = {B.r₂, t} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact absurd hxh B.hq_nh
      · exact absurd hxh B.hr₁_nh
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxh hw_pf.2.2.2.2
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), B.hr₂_h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ht_val.2.2.2.1⟩
  have hSnh_eq : S₀.filter (fun x ↦ ¬ (x ∣ B.P.s * B.P.v ^ 2)) = {B.q, B.r₁, w} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd B.hr₂_h hxh
      · exact absurd ht_val.2.2.2.1 hxh
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, B.hq_nh⟩
      · exact ⟨Or.inr (Or.inl rfl), B.hr₁_nh⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hw_pf.2.2.2.2⟩
  have hSh_prod : ∏ y ∈ S₀.filter (· ∣ B.P.s * B.P.v ^ 2), y = B.r₂ * t := by
    rw [hSh_eq, Finset.prod_pair ht_ne_r2.symm]
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * w ^ 2 := by
    have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₀
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS₀_ok x hx).1, (hS₀_ok x hx).2.2⟩)
    dsimp only at hd
    rw [hd, hSh_prod, hSnh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
      Finset.prod_pair hw_pf.2.2.1.symm]
    ring
  have hx_r1_or_w : ∀ x ∈ insert B.P.p S₀, x = w ∨ B.r₁ ≤ x := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · right
      have : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      have h2r2 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      omega
    · right
      by_contra hlt
      have hqr1 : B.q < B.r₁ := by omega
      have hqr2 : B.q < B.r₂ := lt_trans hqr1 B.hr₁_lt_r₂
      have h2q2 : 2 * B.q ^ 2 < 3 * t ^ 2 := by
        have : B.q ^ 2 < B.r₁ * B.r₂ := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.r₁ * B.r₂ := Nat.mul_lt_mul_of_lt_of_lt hqr1 hqr2
        linarith
      have hsq := Nat.pow_le_pow_left h2r2t_le 2
      have hcontra : (8 * 5329 ^ 2 * 224 ^ 2) * B.P.p ^ 2 < (3 * 1801 ^ 2 * 225 ^ 2) * B.P.p ^ 2 := by
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have h2 := Nat.pow_le_pow_left B.hp1_le 2
        calc (8 * 5329 ^ 2 * 224 ^ 2) * B.P.p ^ 2 = 8 * 224 ^ 2 * (5329 * B.P.p) ^ 2 := by ring
          _ ≤ 8 * 224 ^ 2 * (1801 * B.q ^ 2) ^ 2 := Nat.mul_le_mul_left _ hq2
          _ = 1801 ^ 2 * 224 ^ 2 * (4 * B.q ^ 2 * (2 * B.q ^ 2)) := by ring
          _ < 1801 ^ 2 * 224 ^ 2 * (4 * B.r₂ ^ 2 * (3 * t ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqr2 (by decide)) (by decide)) h2q2) (by decide)
          _ = 3 * 1801 ^ 2 * 224 ^ 2 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 3 * 1801 ^ 2 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 3 * 1801 ^ 2 * (224 * (B.P.p + 1)) ^ 2 := by ring
          _ ≤ 3 * 1801 ^ 2 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left _ h2
          _ = (3 * 1801 ^ 2 * 225 ^ 2) * B.P.p ^ 2 := by ring
      have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
    · exact Or.inr le_rfl
    · exact Or.inr (le_of_lt B.hr₁_lt_r₂)
    · right
      have hcop3_r1 : Nat.Coprime 3 B.r₁ := (Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)
      have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
      have h2r1r2_t2 : 2 * (B.r₁ * B.r₂) < t ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c ht_p ht_odd ht_mod3
          (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩) (hcop3_r1.mul_right hcop3_r2)
      have hr12_lt : B.r₁ ^ 2 < t ^ 2 := by
        have : B.r₁ ^ 2 < B.r₁ * B.r₂ := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ hr1pos
        omega
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le t) hr12_lt)
    · exact Or.inl rfl
  obtain ⟨x, hx_mem, z, hz_mem, hz_not_S0, h3way⟩ :=
    master_unitary_v1_escape_3way B.hodd B.hperf B.P B.hα1 S₀ hS₀_ok
  have h2r1_3x2 : 2 * B.r₁ < 3 * x ^ 2 := by
    rcases hx_r1_or_w x hx_mem with rfl | hle
    · exact h2r1_3w2
    · have hx_pos : 0 < x := lt_of_lt_of_le hr1pos hle
      have h1 : B.r₁ ≤ x ^ 2 := le_trans hle (by rw [sq]; exact Nat.le_mul_of_pos_left x hx_pos)
      omega
  rcases h3way with ⟨_, hK4_x⟩ | ⟨_, _, _, hxz, h2S0hz, _⟩ | ⟨hz_e1, hz_nh, hxz, hbound⟩
  · -- **Escape 1 (`54 * x < K^4`)**: `1944 * r₁ < K^8` ⇒ `(a = 63, b = 12, k = 112)`!
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_x (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
          _ = 3 * (54 * x) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h2_73 : 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3 < 108 * n ^ 2 := by
      have h2 := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hw4 : w ^ 4 ≤ D.w_rem ^ 4 := Nat.pow_le_pow_left hw_le_wrem 4
      calc 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3
          = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2) * (2 * B.r₁ * B.r₂) * (2 * B.r₁) ^ 2 := by ring
        _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2) * (3 * t ^ 2) * (3 * w ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2r1r2_3t2 (by positivity)) hw2
        _ = 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * w ^ 4 := by ring
        _ ≤ 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * D.w_rem ^ 4 :=
            Nat.mul_le_mul_left _ hw4
        _ ≤ (27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * D.w_rem ^ 4) * D.s_rem ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 2)
        _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by decide)
        _ = 108 * n ^ 2 := by ring
    have hfinal : (8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * 5329 ^ 39) * B.P.p ^ 63 <
        (108 ^ 6 * 4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * n ^ 12 * (B.P.m / radical B.P.m) ^ 112 := by
      have h6 := Nat.pow_lt_pow_left h2_73 (by decide : 6 ≠ 0)
      have hK14 := Nat.pow_lt_pow_left hK8_r1 (by decide : 14 ≠ 0)
      have htw18 := Nat.pow_le_pow_left htw2 18
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 36 ≠ 0)
      have hq39 := Nat.pow_le_pow_left B.hp_q2 39
      have hr1_2 : 17 ^ 2 ≤ B.r₁ ^ 2 := Nat.pow_le_pow_left B.hr1_17 2
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) ?_
      calc (8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * 5329 ^ 39) * B.P.p ^ 63 * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36)
          = 8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36 * (5329 * B.P.p) ^ 39 := by ring
        _ ≤ 8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36 * (1801 * B.q ^ 2) ^ 39 :=
            Nat.mul_le_mul_left _ hq39
        _ = 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (17 ^ 2 * (B.q * B.r₂) ^ 18) * B.q ^ 36 := by ring
        _ ≤ 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (B.r₁ ^ 2 * (4 * B.r₁ ^ 3) ^ 18) * B.q ^ 36 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_2 htw18))
        _ < 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (B.r₁ ^ 2 * (4 * B.r₁ ^ 3) ^ 18) * (2 * B.r₂) ^ 36 :=
            Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) *
              ((8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) ^ 6 * (1944 * B.r₁) ^ 14) := by ring
        _ < (4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) *
              ((108 * n ^ 2) ^ 6 * ((B.P.m / radical B.P.m) ^ 8) ^ 14) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK14) (by positivity)
        _ = (108 ^ 6 * 4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * n ^ 12 * (B.P.m / radical B.P.m) ^ 112 *
              (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (k := 112)
      (by decide) (by decide) (by norm_num) hfinal
  · -- **Escape 2 (`z ∣ h`, `2 * r₂ * t * z ≤ p + 1`)**: `8 * r₁ < 27 * z^4` + `hRes` ⇒ `P.p ≤ 10 ^ 10`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    rw [hSh_prod] at h2S0hz
    have h28 : (2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28 <
        (108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28 := by
      have hm28 := Nat.pow_le_pow_left h2S0hz 28
      have hR4 := Nat.pow_lt_pow_left hRes (by decide : 4 ≠ 0)
      have hz7 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 7 ≠ 0)
      calc (2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28
          = 2 ^ 28 * B.r₂ ^ 28 * ((B.P.p ^ 2 * B.r₁ ^ 4) ^ 4 * (8 * B.r₁) ^ 7) := by ring
        _ < 2 ^ 28 * B.r₂ ^ 28 * ((108 * t ^ 7) ^ 4 * (27 * z ^ 4) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hR4 hz7) (by positivity)
        _ = (108 ^ 4 * 27 ^ 7) * (2 * (B.r₂ * t) * z) ^ 28 := by ring
        _ ≤ (108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28 := Nat.mul_le_mul_left _ hm28
    have hp58 : ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 58 <
        ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56) * B.P.p ^ 56 := by
      have h2 := Nat.pow_lt_pow_left h28 (by decide : 2 ≠ 0)
      have htw15 := Nat.pow_le_pow_left htw2 15
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have hr35 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 35 ≠ 0)
      have h56 := Nat.pow_le_pow_left B.hp1_le 56
      have h1le : 1 ≤ B.q * B.r₁ * B.r₂ := Nat.mul_pos (Nat.mul_pos hqpos hr1pos) hr2pos
      refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) ?_
      calc (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              (((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 58)
          = (2 ^ 28 * 8 ^ 7) ^ 2 * 224 ^ 56 * B.P.p ^ 16 * B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71 *
              ((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 35) := by ring
        _ < (2 ^ 28 * 8 ^ 7) ^ 2 * 224 ^ 56 * B.P.p ^ 16 * B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71 *
              ((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 35) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq7 hr35 (by positivity)) (by positivity)
        _ = 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              (1 * (B.q * B.r₂) ^ 15) * ((2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28) ^ 2 := by ring
        _ ≤ 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              ((B.q * B.r₁ * B.r₂) * (4 * B.r₁ ^ 3) ^ 15) *
              ((2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1le htw15))
        _ < 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              ((B.q * B.r₁ * B.r₂) * (4 * B.r₁ ^ 3) ^ 15) *
              ((108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * (224 * (B.P.p + 1)) ^ 56) := by ring
        _ ≤ (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * (225 * B.P.p) ^ 56) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h56)
        _ = (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              (((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56) * B.P.p ^ 56) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 2 <
          (108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 56) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 56 = B.P.p ^ 58 by ring, mul_assoc] using hp58
      have hcoef : (108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56 ≤
          ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- **Escape 3 (`z ∤ h`)**: split `x = w` (2nd escape on `S₁ = insert z S₀`, `a=145,b=28,k=56`) vs `B.r₁ ≤ x` (`a=74,b=14`)!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have hz_pos : 0 < z := hz_p.pos
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    rcases hx_r1_or_w x hx_mem with hx_eq | hle
    · -- `x = w`: `2 * w < 3 * z ^ 2`; escape on `S₁ = insert z S₀` ⇒ `x' ∈ {w, z}` ⇒ `(a=145, b=28, k=56)`!
      rw [hx_eq] at h2x_3z2
      let S₁ : Finset ℕ := insert z S₀
      have hS₁_ok : ∀ y ∈ S₁, y ∈ B.P.m.primeFactors ∧ B.P.m.factorization y = 1 ∧
          ¬ (y ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with hyz | hy0
        · rw [hyz]; exact ⟨hz_mem, hz_e1, fun h ↦ hz_nh (dvd_trans (dvd_pow_self z (by decide)) h)⟩
        · exact hS₀_ok y hy0
      have hdB₁_val : (∏ y ∈ S₁, y) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ y ∈ S₁, y) ^ 2) =
          B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * w ^ 2 * z ^ 2 := by
        have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₁
          (fun y hy ↦ ⟨Nat.prime_of_mem_primeFactors (hS₁_ok y hy).1, (hS₁_ok y hy).2.2⟩)
        dsimp only at hd
        have hSh₁ : S₁.filter (· ∣ B.P.s * B.P.v ^ 2) = S₀.filter (· ∣ B.P.s * B.P.v ^ 2) := by
          dsimp only [S₁]; simp only [Finset.filter_insert, hz_nh, ↓reduceIte]
        have hSnh₁ : S₁.filter (fun y ↦ ¬ (y ∣ B.P.s * B.P.v ^ 2)) =
            insert z (S₀.filter (fun y ↦ ¬ (y ∣ B.P.s * B.P.v ^ 2))) := by
          dsimp only [S₁]; simp only [Finset.filter_insert, hz_nh, not_false_eq_true, ↓reduceIte]
        have hz_not_Snh : z ∉ S₀.filter (fun y ↦ ¬ (y ∣ B.P.s * B.P.v ^ 2)) :=
          fun h ↦ hz_not_S0 (Finset.mem_filter.mp h).1
        rw [hd, hSh₁, hSh_prod, hSnh₁, Finset.prod_insert hz_not_Snh, hSnh_eq,
          Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
          Finset.prod_pair hw_pf.2.2.1.symm]
        ring
      obtain ⟨⟨hcop_BA, hBA, _⟩, hdB₁_eq, ⟨x', hx'_mem, z₂, hz₂_A, hx'_z₂⟩, hbound₁, _⟩ :=
        master_unitary_v1_escape_bound B.hodd B.hperf B.P B.hα1 S₁ hS₁_ok
      have hz₂_p : z₂.Prime := Nat.prime_of_mem_primeFactors hz₂_A
      have hz₂_mem : z₂ ∈ B.P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hz₂_p, dvd_trans (Nat.dvd_of_mem_primeFactors hz₂_A) ⟨_, by rw [mul_comm, hBA]⟩, (m_pos_oc B.P).ne'⟩
      have hz₂_notS₁ : z₂ ∉ S₁ := fun h ↦
        hz₂_p.not_dvd_one (hcop_BA.gcd_eq_one ▸ Nat.dvd_gcd
          (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun y ↦ y) h) _) (Nat.dvd_of_mem_primeFactors hz₂_A))
      have hx'_wz : x' = w ∨ x' = z := by
        simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton] at hx'_mem
        rcases hx'_mem with hp | hz' | hq | hr1 | hr2 | ht' | hw'
        · exfalso; rw [hp] at hx'_z₂
          exact c2c_sat_contra_p B.P B.hα1 B.hq_mem B.he1 ⟨B.k, by rw [B.hk_eq, mul_comm]⟩
            hz₂_mem (fun h ↦ hz₂_notS₁ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self B.q _))) hx'_z₂
        · exact Or.inr hz'
        · exfalso; rw [hq] at hx'_z₂
          exact c2c_sat_contra_two B.P B.hα1 B.hq_mem B.he1 B.hr₁_mem B.hf₁1 ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
            B.hr₂_mem B.hf₂1 B.hq_r2 hz₂_mem (ne_of_lt B.hr₁_lt_r₂)
            (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) hx'_z₂
        · exfalso; rw [hr1] at hx'_z₂
          have ht_ne_w : t ≠ w := fun h ↦ hw_pf.2.2.2.2 (h ▸ ht_val.2.2.2.1)
          exact c2c_sat_contra_two B.P B.hα1 B.hr₁_mem B.hf₁1 ht_val.1 ht_val.2.2.1 hS4
            hw_pf.1 hw_pf.2.2.2.1 hr1_w hz₂_mem ht_ne_w
            (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) hx'_z₂
        · exfalso; rw [hr2] at hx'_z₂
          exact c2c_sat_contra_h B.P B.hα1 B.hr₂_mem B.hf₂1 B.hr₂_h ht_val.1 ht_val.2.2.1 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
            hz₂_mem (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) hx'_z₂
        · exfalso; rw [ht'] at hx'_z₂
          exact c2c_sat_contra_h B.P B.hα1 ht_val.1 ht_val.2.2.1 ht_val.2.2.2.1 B.hr₂_mem B.hf₂1 ht_r2
            hz₂_mem (fun h ↦ hz₂_notS₁ (h ▸ by simp [S₁, S₀])) hx'_z₂
        · exact Or.inl hw'
      have hesc_raw := (hbound₁ x' z₂ hz₂_A hx'_z₂).1
      rw [hdB₁_eq, hdB₁_val] at hesc_raw
      have hesc : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (w ^ 4 * z ^ 4 * x') <
          6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4 := by
        have hp_le : B.P.p ^ 2 ≤ B.P.p * (B.P.p + 1) := by nlinarith only [hPpos]
        calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (w ^ 4 * z ^ 4 * x')
            = (B.P.p ^ 2 * (B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * w ^ 2 * z ^ 2)) ^ 2 * x' := by ring
          _ ≤ (B.P.p * (B.P.p + 1) * (B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * w ^ 2 * z ^ 2)) ^ 2 * x' :=
              Nat.mul_le_mul_right x' (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
          _ < 6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4 := hesc_raw
      have hx'_pos : 0 < x' := by
        rcases hx'_wz with hxw | hxz
        · rw [hxw]; exact hw_pos
        · rw [hxz]; exact hz_p.pos
      have h80_r1 : 2 ^ 80 * B.r₁ ^ 45 < 3 ^ 80 * (w ^ 4 * z ^ 4 * x') ^ 14 := by
        rcases hx'_wz with hxw | hxz
        · rw [hxw]
          have h45 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 45 ≠ 0)
          have h28 := Nat.pow_lt_pow_left h2x_3z2 (by decide : 28 ≠ 0)
          have h7 : 2 ^ 7 ≤ 3 ^ 7 := Nat.pow_le_pow_left (by decide) 7
          have hw8 : 1 ≤ w ^ 8 := Nat.one_le_pow 8 w hw_pos
          refine Nat.lt_of_mul_lt_mul_left (a := w ^ 28) ?_
          calc w ^ 28 * (2 ^ 80 * B.r₁ ^ 45) = 2 ^ 7 * ((2 * B.r₁) ^ 45 * (2 * w) ^ 28) := by ring
            _ ≤ 3 ^ 7 * ((2 * B.r₁) ^ 45 * (2 * w) ^ 28) := Nat.mul_le_mul_right _ h7
            _ < 3 ^ 7 * ((3 * w ^ 2) ^ 45 * (3 * z ^ 2) ^ 28) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h45 h28) (by positivity)
            _ = (w ^ 28 * (3 ^ 80 * w ^ 62 * z ^ 56)) * 1 := by ring
            _ ≤ (w ^ 28 * (3 ^ 80 * w ^ 62 * z ^ 56)) * w ^ 8 := Nat.mul_le_mul_left _ hw8
            _ = w ^ 28 * (3 ^ 80 * (w ^ 4 * z ^ 4 * w) ^ 14) := by ring
        · rw [hxz]
          have h45 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 45 ≠ 0)
          have h35 := Nat.pow_lt_pow_left h2x_3z2 (by decide : 35 ≠ 0)
          have hw1 : 1 ≤ w := hw_pos
          refine Nat.lt_of_mul_lt_mul_left (a := w ^ 35) ?_
          calc w ^ 35 * (2 ^ 80 * B.r₁ ^ 45) = (2 * B.r₁) ^ 45 * (2 * w) ^ 35 := by ring
            _ < (3 * w ^ 2) ^ 45 * (3 * z ^ 2) ^ 35 := Nat.mul_lt_mul_of_lt_of_lt h45 h35
            _ = (w ^ 35 * (3 ^ 80 * w ^ 55 * z ^ 70)) * 1 := by ring
            _ ≤ (w ^ 35 * (3 ^ 80 * w ^ 55 * z ^ 70)) * w := Nat.mul_le_mul_left _ hw1
            _ = w ^ 35 * (3 ^ 80 * (w ^ 4 * z ^ 4 * z) ^ 14) := by ring
      have h28 : 2 ^ 80 * B.P.p ^ 64 * B.q ^ 56 * B.r₁ ^ 117 * B.r₂ ^ 28 <
          (6 ^ 14 * 108 ^ 4 * 3 ^ 80) * n ^ 28 * (B.P.m / radical B.P.m) ^ 56 := by
        have he14 := Nat.pow_lt_pow_left hesc (by decide : 14 ≠ 0)
        have hR4 := Nat.pow_lt_pow_left hRes (by decide : 4 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) ?_
        calc (t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) * (2 ^ 80 * B.P.p ^ 64 * B.q ^ 56 * B.r₁ ^ 117 * B.r₂ ^ 28)
            = (B.P.p ^ 56 * B.q ^ 56 * B.r₁ ^ 56 * B.r₂ ^ 28 * t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) *
                ((B.P.p ^ 2 * B.r₁ ^ 4) ^ 4 * (2 ^ 80 * B.r₁ ^ 45)) := by ring
          _ < (B.P.p ^ 56 * B.q ^ 56 * B.r₁ ^ 56 * B.r₂ ^ 28 * t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) *
                ((108 * t ^ 7) ^ 4 * (3 ^ 80 * (w ^ 4 * z ^ 4 * x') ^ 14)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hR4 h80_r1) (by positivity)
          _ = (108 ^ 4 * 3 ^ 80) * (t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) *
                (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (w ^ 4 * z ^ 4 * x')) ^ 14 := by ring
          _ < (108 ^ 4 * 3 ^ 80) * (t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) *
                (6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4) ^ 14 :=
              Nat.mul_lt_mul_of_pos_left he14 (by positivity)
          _ = (t ^ 28 * (w ^ 4 * z ^ 4 * x') ^ 14) *
                ((6 ^ 14 * 108 ^ 4 * 3 ^ 80) * n ^ 28 * (B.P.m / radical B.P.m) ^ 56) := by ring
      have hfinal : (2 ^ 80 * 5329 ^ 81) * B.P.p ^ 145 <
          (6 ^ 14 * 108 ^ 4 * 3 ^ 80 * 4 ^ 39 * 2 ^ 67 * 1801 ^ 81) * n ^ 28 * (B.P.m / radical B.P.m) ^ 56 := by
        have htw39 := Nat.pow_le_pow_left htw2 39
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 67 ≠ 0)
        have hq81 := Nat.pow_le_pow_left B.hp_q2 81
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67) ?_
        calc (2 ^ 80 * 5329 ^ 81) * B.P.p ^ 145 * (B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67)
            = 2 ^ 80 * B.P.p ^ 64 * B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67 * (5329 * B.P.p) ^ 81 := by ring
          _ ≤ 2 ^ 80 * B.P.p ^ 64 * B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67 * (1801 * B.q ^ 2) ^ 81 :=
              Nat.mul_le_mul_left _ hq81
          _ = 2 ^ 80 * 1801 ^ 81 * B.P.p ^ 64 * B.q ^ 218 * B.r₁ ^ 117 * B.r₂ ^ 28 *
                ((B.q * B.r₂) ^ 39 * B.q ^ 67) := by ring
          _ < 2 ^ 80 * 1801 ^ 81 * B.P.p ^ 64 * B.q ^ 218 * B.r₁ ^ 117 * B.r₂ ^ 28 *
                ((4 * B.r₁ ^ 3) ^ 39 * (2 * B.r₂) ^ 67) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw39 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 39 * 2 ^ 67 * 1801 ^ 81) * (B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67) *
                (2 ^ 80 * B.P.p ^ 64 * B.q ^ 56 * B.r₁ ^ 117 * B.r₂ ^ 28) := by ring
          _ < (4 ^ 39 * 2 ^ 67 * 1801 ^ 81) * (B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67) *
                ((6 ^ 14 * 108 ^ 4 * 3 ^ 80) * n ^ 28 * (B.P.m / radical B.P.m) ^ 56) :=
              Nat.mul_lt_mul_of_pos_left h28 (by positivity)
          _ = (6 ^ 14 * 108 ^ 4 * 3 ^ 80 * 4 ^ 39 * 2 ^ 67 * 1801 ^ 81) * n ^ 28 * (B.P.m / radical B.P.m) ^ 56 *
                (B.q ^ 162 * B.r₁ ^ 117 * B.r₂ ^ 67) := by ring
      have hconst : 6 ^ 14 * 108 ^ 4 * 3 ^ 80 * 4 ^ 39 * 2 ^ 67 * 1801 ^ 81 ≤
          (2 ^ 80 * 5329 ^ 81) * 15 ^ (2 * 145 - 56) :=
        le_trans (by norm_num : 6 ^ 14 * 108 ^ 4 * 3 ^ 80 * 4 ^ 39 * 2 ^ 67 * 1801 ^ 81 ≤
            (2 ^ 80 * 5329 ^ 81) * 15 ^ 100)
          (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 145 - 56)))
      exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 145) (b := 28) (k := 56)
        (by decide) (by decide) hconst hfinal
    · -- `B.r₁ ≤ x`: `4 * r₁^2 < 9 * w^2 * z^2` ⇒ `(a = 74, b = 14)` (`22/37`)!
      have h2r1_3z2 : 2 * B.r₁ < 3 * z ^ 2 := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) h2x_3z2
      have h4r12 : 4 * B.r₁ ^ 2 < 9 * (w ^ 2 * z ^ 2) := by
        calc 4 * B.r₁ ^ 2 = (2 * B.r₁) * (2 * B.r₁) := by ring
          _ < (3 * w ^ 2) * (3 * z ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2r1_3w2 h2r1_3z2
          _ = 9 * (w ^ 2 * z ^ 2) := by ring
      have hmain_z : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * (w ^ 2 * z ^ 2) < 2 * n := by
        rw [hdB_val] at hbound; simpa only [mul_assoc] using hbound
      have h14 : 4 ^ 14 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 63 * B.r₂ ^ 14 <
          (2 ^ 14 * 9 ^ 14 * 108 ^ 2) * n ^ 14 := by
        have hm14 := Nat.pow_lt_pow_left hmain_z (by decide : 14 ≠ 0)
        have hRes2 := Nat.pow_lt_pow_left hRes (by decide : 2 ≠ 0)
        have hwz14 := Nat.pow_lt_pow_left h4r12 (by decide : 14 ≠ 0)
        have hr1_le : B.r₁ ^ 63 ≤ B.r₁ ^ 64 := Nat.pow_le_pow_right hr1pos (by decide)
        calc 4 ^ 14 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 63 * B.r₂ ^ 14
            ≤ 4 ^ 14 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 64 * B.r₂ ^ 14 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr1_le)
          _ = B.P.p ^ 28 * B.q ^ 28 * B.r₁ ^ 28 * B.r₂ ^ 14 *
                ((B.P.p ^ 2 * B.r₁ ^ 4) ^ 2 * (4 * B.r₁ ^ 2) ^ 14) := by ring
          _ < B.P.p ^ 28 * B.q ^ 28 * B.r₁ ^ 28 * B.r₂ ^ 14 *
                ((108 * t ^ 7) ^ 2 * (9 * (w ^ 2 * z ^ 2)) ^ 14) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hRes2 hwz14) (by positivity)
          _ = (9 ^ 14 * 108 ^ 2) * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * (w ^ 2 * z ^ 2)) ^ 14 := by ring
          _ < (9 ^ 14 * 108 ^ 2) * (2 * n) ^ 14 := Nat.mul_lt_mul_of_pos_left hm14 (by decide)
          _ = (2 ^ 14 * 9 ^ 14 * 108 ^ 2) * n ^ 14 := by ring
      have hfinal : (4 ^ 14 * 5329 ^ 42) * B.P.p ^ 74 <
          (2 ^ 14 * 9 ^ 14 * 108 ^ 2 * 4 ^ 21 * 2 ^ 35 * 1801 ^ 42) * n ^ 14 := by
        have htw21 := Nat.pow_le_pow_left htw2 21
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 35 ≠ 0)
        have hq42 := Nat.pow_le_pow_left B.hp_q2 42
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35) ?_
        calc (4 ^ 14 * 5329 ^ 42) * B.P.p ^ 74 * (B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35)
            = 4 ^ 14 * B.P.p ^ 32 * B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35 * (5329 * B.P.p) ^ 42 := by ring
          _ ≤ 4 ^ 14 * B.P.p ^ 32 * B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35 * (1801 * B.q ^ 2) ^ 42 :=
              Nat.mul_le_mul_left _ hq42
          _ = 4 ^ 14 * 1801 ^ 42 * B.P.p ^ 32 * B.q ^ 112 * B.r₁ ^ 63 * B.r₂ ^ 14 *
                ((B.q * B.r₂) ^ 21 * B.q ^ 35) := by ring
          _ < 4 ^ 14 * 1801 ^ 42 * B.P.p ^ 32 * B.q ^ 112 * B.r₁ ^ 63 * B.r₂ ^ 14 *
                ((4 * B.r₁ ^ 3) ^ 21 * (2 * B.r₂) ^ 35) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw21 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 21 * 2 ^ 35 * 1801 ^ 42) * (B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35) *
                (4 ^ 14 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 63 * B.r₂ ^ 14) := by ring
          _ < (4 ^ 21 * 2 ^ 35 * 1801 ^ 42) * (B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35) *
                ((2 ^ 14 * 9 ^ 14 * 108 ^ 2) * n ^ 14) := Nat.mul_lt_mul_of_pos_left h14 (by positivity)
          _ = (2 ^ 14 * 9 ^ 14 * 108 ^ 2 * 4 ^ 21 * 2 ^ 35 * 1801 ^ 42) * n ^ 14 *
                (B.q ^ 84 * B.r₁ ^ 63 * B.r₂ ^ 35) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 74) (b := 14) (by decide) (by norm_num) hfinal

private theorem c2c_exit7b_len2_tw2_S5S6 {n t j₀ : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_val : t ∈ B.P.m.primeFactors ∧ t ≠ 3 ∧ B.P.m.factorization t = 1 ∧
      t ∣ B.P.s * B.P.v ^ 2 ∧ ¬ (t ^ 2 ∣ B.P.s * B.P.v ^ 2))
    (ht_p : t.Prime) (ht_odd : Odd t)
    (hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂) (hr22_2t3 : B.r₂ ^ 2 < 2 * t ^ 3)
    (hn3 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6 < 16 * n ^ 3)
    (h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  obtain ⟨y₀, hy₀_mem, _, _, _, h2r1_3y02, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
    (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
    (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
  have hy₀_pf := D.hs_pf y₀ hy₀_mem
  have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd D.hs_pos (Nat.dvd_of_mem_primeFactors hy₀_mem)
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  let S₀ : Finset ℕ := {B.q, B.r₁, B.r₂, t, y₀, w}
  have ht_ne_r2 : t ≠ B.r₂ := by have hnd := hM.hnodup; simp only [List.nodup_cons, List.mem_singleton] at hnd; exact Ne.symm hnd.1
  have hy₀_ne_r2 : y₀ ≠ B.r₂ := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hy₀_ne_t : y₀ ≠ t := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hS₀_ok : ∀ x ∈ S₀, x ∈ B.P.m.primeFactors ∧ B.P.m.factorization x = 1 ∧ ¬ (x ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
    intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨B.hq_mem, B.he1, fun h ↦ B.hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₁_mem, B.hf₁1, fun h ↦ B.hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₂_mem, B.hf₂1, B.hr₂_sq_nh⟩
    · exact ⟨ht_val.1, ht_val.2.2.1, ht_val.2.2.2.2⟩
    · exact ⟨hy₀_pf.1, hy₀_pf.2.2.1, hy₀_pf.2.2.2.2⟩
    · exact ⟨hw_pf.1, hw_pf.2.2.2.1, fun h ↦ hw_pf.2.2.2.2 (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hSh_eq : S₀.filter (· ∣ B.P.s * B.P.v ^ 2) = {B.r₂, t, y₀} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact absurd hxh B.hq_nh
      · exact absurd hxh B.hr₁_nh
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxh hw_pf.2.2.2.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), B.hr₂_h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ht_val.2.2.2.1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hy₀_pf.2.2.2.1⟩
  have hSnh_eq : S₀.filter (fun x ↦ ¬ (x ∣ B.P.s * B.P.v ^ 2)) = {B.q, B.r₁, w} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd B.hr₂_h hxh
      · exact absurd ht_val.2.2.2.1 hxh
      · exact absurd hy₀_pf.2.2.2.1 hxh
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, B.hq_nh⟩
      · exact ⟨Or.inr (Or.inl rfl), B.hr₁_nh⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hw_pf.2.2.2.2⟩
  have hSh_prod : ∏ y ∈ S₀.filter (· ∣ B.P.s * B.P.v ^ 2), y = B.r₂ * t * y₀ := by
    rw [hSh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨ht_ne_r2.symm, hy₀_ne_r2.symm⟩),
      Finset.prod_pair hy₀_ne_t.symm]; ring
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 := by
    have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₀
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS₀_ok x hx).1, (hS₀_ok x hx).2.2⟩)
    dsimp only at hd
    rw [hd, hSh_prod, hSnh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
      Finset.prod_pair hw_pf.2.2.1.symm]
    ring
  have hx_2r1 : ∀ x ∈ insert B.P.p S₀, 2 * B.r₁ < 3 * x ^ 2 := by
    intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx <;> rw [hx]
    · have h1 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      have h2 : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      nlinarith only [h1, h2, B.hp224]
    · have h1 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      have h2 : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      have h3 : 5329 * B.P.p ≤ 1801 * B.q ^ 2 := B.hp_q2
      nlinarith only [h1, h2, h3, B.hp224]
    · nlinarith only [B.hr1_17]
    · have := B.hr₁_lt_r₂; nlinarith only [this, B.hr1_17]
    · have h2r2_3t2 : 2 * B.r₂ < 3 * t ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨j₀, by rw [hj₀_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      have := B.hr₁_lt_r₂; omega
    · exact h2r1_3y02
    · exact h2r1_3w2
  obtain ⟨x, hx_mem, z, hz_mem, _, h3way⟩ :=
    master_unitary_v1_escape_3way B.hodd B.hperf B.P B.hα1 S₀ hS₀_ok
  have h2r1_3x2 := hx_2r1 x hx_mem
  rcases h3way with ⟨_, hK4_x⟩ | ⟨_, _, _, hxz, h2S0hz, _⟩ | ⟨_, _, hxz, hbound⟩
  · -- **Escape 1**: `1944 * r₁ < K^8` ⇒ `(a = 32, b = 6, k = 56)`!
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_x (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
          _ = 3 * (54 * x) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h6 : 2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10 < (256 * 3 ^ 9) * n ^ 6 := by
      have hn6 := Nat.pow_lt_pow_left hn3 (by decide : 2 ≠ 0)
      have hy3 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 3 ≠ 0)
      have hw6 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 6 ≠ 0)
      calc 2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10
          = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10) * ((2 * B.r₁) ^ 3 * (2 * B.r₁) ^ 6) := by ring
        _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10) * ((3 * y₀ ^ 2) ^ 3 * (3 * w ^ 2) ^ 6) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hy3 hw6) (by positivity)
        _ = 3 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10 * (y₀ ^ 6 * w ^ 12) := by ring
        _ ≤ 3 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10 * (D.s_rem ^ 6 * D.w_rem ^ 12) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hy₀_le 6) (Nat.pow_le_pow_left hw_le 12))
        _ = 3 ^ 9 * (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6) ^ 2 := by ring
        _ < 3 ^ 9 * (16 * n ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hn6 (by decide)
        _ = (256 * 3 ^ 9) * n ^ 6 := by ring
    have hfinal : (2 ^ 9 * 1944 ^ 7 * 17 * 5329 ^ 20) * B.P.p ^ 32 <
        (256 * 3 ^ 9 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 56 := by
      have hK7 := Nat.pow_lt_pow_left hK8_r1 (by decide : 7 ≠ 0)
      have htw9 := Nat.pow_le_pow_left htw2 9
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
      have hq20 := Nat.pow_le_pow_left B.hp_q2 20
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) ?_
      calc (2 ^ 9 * 1944 ^ 7 * 17 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19)
          = 2 ^ 9 * 1944 ^ 7 * 17 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 20 := by ring
        _ ≤ 2 ^ 9 * 1944 ^ 7 * 17 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 20 :=
            Nat.mul_le_mul_left _ hq20
        _ = 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (17 * (B.q * B.r₂) ^ 9) * B.q ^ 19 := by ring
        _ ≤ 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 9) * B.q ^ 19 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw9))
        _ < 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 9) * (2 * B.r₂) ^ 19 := Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) *
              ((2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10) * (1944 * B.r₁) ^ 7) := by ring
        _ < (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) *
              (((256 * 3 ^ 9) * n ^ 6) * ((B.P.m / radical B.P.m) ^ 8) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK7) (by positivity)
        _ = (256 * 3 ^ 9 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 56 *
              (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 56)
      (by decide) (by decide) (by norm_num) hfinal
  · -- **Escape 2 (`2 * r₂ * t * y₀ * z ≤ p + 1`)**: `8 * r₁ < 27 * z^4` ⇒ `P.p ≤ 10 ^ 10`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    rw [hSh_prod] at h2S0hz
    have h12 : (2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20 < (16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12 := by
      have hm12 := Nat.pow_le_pow_left h2S0hz 12
      have ht4 := Nat.pow_lt_pow_left hr22_2t3 (by decide : 4 ≠ 0)
      have hy6 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 6 ≠ 0)
      have hz3 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 3 ≠ 0)
      calc (2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20
          = 2 ^ 12 * B.r₂ ^ 12 * ((B.r₂ ^ 2) ^ 4 * ((2 * B.r₁) ^ 6 * (8 * B.r₁) ^ 3)) := by ring
        _ < 2 ^ 12 * B.r₂ ^ 12 * ((2 * t ^ 3) ^ 4 * ((3 * y₀ ^ 2) ^ 6 * (27 * z ^ 4) ^ 3)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt ht4 (Nat.mul_lt_mul_of_lt_of_lt hy6 hz3)) (by positivity)
        _ = (16 * 3 ^ 6 * 27 ^ 3) * (2 * (B.r₂ * t * y₀) * z) ^ 12 := by ring
        _ ≤ (16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12 := Nat.mul_le_mul_left _ hm12
    have hp26 : ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 26 <
        ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24 := by
      have h2 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have htw6 := Nat.pow_le_pow_left htw2 6
      have hq3 := Nat.pow_le_pow_left B.hp_q2 3
      have hr23 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 23 ≠ 0)
      have h24 := Nat.pow_le_pow_left B.hp1_le 24
      refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) ?_
      calc (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) * (((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 26)
          = (2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 224 ^ 24 * B.r₁ ^ 18 * ((5329 * B.P.p) ^ 3 * (5329 * B.P.p) ^ 23) *
              (B.q ^ 6 * B.r₂ ^ 46) := by ring
        _ < (2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 224 ^ 24 * B.r₁ ^ 18 * ((1801 * B.q ^ 2) ^ 3 * (7204 * B.r₂ ^ 2) ^ 23) *
              (B.q ^ 6 * B.r₂ ^ 46) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq3 hr23 (by positivity)) (by positivity))
              (by positivity)
        _ = 1801 ^ 3 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 6 * B.r₂ ^ 46 *
              ((B.q * B.r₂) ^ 6 * ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20) ^ 2) := by ring
        _ < 1801 ^ 3 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 6 * B.r₂ ^ 46 *
              ((4 * B.r₁ ^ 3) ^ 6 * ((16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw6 h2 (by positivity)) (by positivity)
        _ = (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * (224 * (B.P.p + 1)) ^ 24) := by ring
        _ ≤ (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * (225 * B.P.p) ^ 24) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
        _ = (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              (((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 2 <
          (16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 24 = B.P.p ^ 26 by ring, mul_assoc] using hp26
      have hcoef : (16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24 ≤
          ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- **Escape 3 (`z ∤ h`)**: `(a = 62, b = 12)`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    have hmain_z : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 * z ^ 2 < 2 * n := by
      rw [hdB_val] at hbound; simpa only [mul_assoc] using hbound
    have h12 : (2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20 <
        (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12 := by
      have hm12 := Nat.pow_lt_pow_left hmain_z (by decide : 12 ≠ 0)
      have ht4 := Nat.pow_lt_pow_left hr22_2t3 (by decide : 4 ≠ 0)
      have hy6 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 6 ≠ 0)
      have hw12 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 12 ≠ 0)
      have hz6 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 6 ≠ 0)
      calc (2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20
          = B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              (((B.r₂ ^ 2) ^ 4 * (2 * B.r₁) ^ 6) * ((2 * B.r₁) ^ 12 * (8 * B.r₁) ^ 6)) := by ring
        _ < B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              (((2 * t ^ 3) ^ 4 * (3 * y₀ ^ 2) ^ 6) * ((3 * w ^ 2) ^ 12 * (27 * z ^ 4) ^ 6)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt ht4 hy6) (Nat.mul_lt_mul_of_lt_of_lt hw12 hz6))
              (by positivity)
        _ = (16 * 3 ^ 18 * 27 ^ 6) * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 * z ^ 2) ^ 12 := by ring
        _ < (16 * 3 ^ 18 * 27 ^ 6) * (2 * n) ^ 12 := Nat.mul_lt_mul_of_pos_left hm12 (by decide)
        _ = (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12 := by ring
    have hfinal : (2 ^ 18 * 8 ^ 6 * 5329 ^ 38) * B.P.p ^ 62 <
        (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6 * 4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * n ^ 12 := by
      have htw16 := Nat.pow_le_pow_left htw2 16
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 36 ≠ 0)
      have hq38 := Nat.pow_le_pow_left B.hp_q2 38
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) ?_
      calc (2 ^ 18 * 8 ^ 6 * 5329 ^ 38) * B.P.p ^ 62 * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36)
          = 2 ^ 18 * 8 ^ 6 * B.P.p ^ 24 * B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36 * (5329 * B.P.p) ^ 38 := by ring
        _ ≤ 2 ^ 18 * 8 ^ 6 * B.P.p ^ 24 * B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36 * (1801 * B.q ^ 2) ^ 38 :=
            Nat.mul_le_mul_left _ hq38
        _ = 2 ^ 18 * 8 ^ 6 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 100 * B.r₁ ^ 48 * B.r₂ ^ 20 *
              ((B.q * B.r₂) ^ 16 * B.q ^ 36) := by ring
        _ < 2 ^ 18 * 8 ^ 6 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 100 * B.r₁ ^ 48 * B.r₂ ^ 20 *
              ((4 * B.r₁ ^ 3) ^ 16 * (2 * B.r₂) ^ 36) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw16 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) *
              ((2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20) := by ring
        _ < (4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) *
              ((2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12 (by positivity)
        _ = (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6 * 4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * n ^ 12 *
              (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 62) (b := 12) (by decide) (by norm_num) hfinal

/-- **[Complete Closure of Exit 7b on `|L| = 2` (`L = [r₂, t]`, `r₂ ∣ t^2+t+1`, `t ∣ r₂^2+r₂+1`) — `43/72`]**: -/
theorem c2c_close_exit7b_len2_37_62 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have ht_mod3 : t % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c ht_p ht_val.2.1 ht_r2
  have ht7 : 7 ≤ t := by have h2 := ht_p.two_le; have hmod := Nat.odd_iff.mp ht_odd; omega
  have hr2_mod3 : B.r₂ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hr₂_p (by have := B.hr2_19; omega) hr2_t
  obtain ⟨j₀, hj₀_raw⟩ := hr2_t
  have hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂ := by rw [hj₀_raw, mul_comm]
  have hj₀3 : 3 ≤ j₀ := by
    have h3 : 3 ∣ j₀ * B.r₂ := hj₀_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c ht_mod3
    have h3j : 3 ∣ j₀ := ((Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)).dvd_of_dvd_mul_right h3
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj₀_eq; omega) h3j
  have hr22_2t3 : B.r₂ ^ 2 < 2 * t ^ 3 := c2c_phi3_mutual_reciprocity_lt2 ht7 hj₀3 hj₀_eq ht_r2
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have h4r25_sv : 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 < (B.P.p + 1) ^ 3 := by
    have h3 := Nat.pow_le_pow_left hh_le 3
    have hspos := D.hs_pos; have hvpos := D.hv_pos
    calc 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 = (4 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.v₁ ^ 6) * B.r₂ ^ 2 := by ring
      _ < (4 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.v₁ ^ 6) * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
      _ = (2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2) ^ 3 := by ring
      _ ≤ (B.P.p + 1) ^ 3 := h3
  have h4r25 : 4 * B.r₂ ^ 5 < (B.P.p + 1) ^ 3 := by
    have h1 : 1 ≤ D.s_rem ^ 3 * D.v₁ ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hv_pos 6)
    refine lt_of_le_of_lt ?_ h4r25_sv
    calc 4 * B.r₂ ^ 5 = (4 * B.r₂ ^ 5) * 1 := by ring
      _ ≤ (4 * B.r₂ ^ 5) * (D.s_rem ^ 3 * D.v₁ ^ 6) := Nat.mul_le_mul_left _ h1
      _ = 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 := by ring
  have hn3 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6 < 16 * n ^ 3 := by
    have h3 := Nat.pow_lt_pow_left hn_main (by decide : 3 ≠ 0)
    have hspos := D.hs_pos; have hwpos := D.hw_pos
    calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6
        = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.w_rem ^ 6) * B.r₂ ^ 2 := by ring
      _ < (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.w_rem ^ 6) * (2 * t ^ 3) :=
          Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
      _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 3 := by ring
      _ < 2 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = 16 * n ^ 3 := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- **`7b2 + Tw1`**: `p < p_max ≈ 7e16` AND `p^109 < D₁ * n^24` ⇒ `p^123 < D * n^24` (+38 dec margin!)
    have hp_bound : (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 <
        (2187 ^ 10 * 1801 ^ 25 * 225 ^ 24) * B.P.p ^ 24 := by
      have h8 := Nat.pow_lt_pow_left h4r25 (by decide : 8 ≠ 0)
      have htw10 := Nat.pow_lt_pow_left htw1 (by decide : 10 ≠ 0)
      have hq25 := Nat.pow_le_pow_left B.hp_q2 25
      have h24 := Nat.pow_le_pow_left B.hp1_le 24
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 40) ?_
      calc (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 * B.r₂ ^ 40
          = 65536 * 224 ^ 24 * (5329 * B.P.p) ^ 25 * B.r₂ ^ 40 := by ring
        _ ≤ 65536 * 224 ^ 24 * (1801 * B.q ^ 2) ^ 25 * B.r₂ ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq25)
        _ = 1801 ^ 25 * 224 ^ 24 * ((B.q ^ 5) ^ 10 * (4 * B.r₂ ^ 5) ^ 8) := by ring
        _ < 1801 ^ 25 * 224 ^ 24 * ((2187 * B.r₂ ^ 4) ^ 10 * ((B.P.p + 1) ^ 3) ^ 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt htw10 h8) (by decide)
        _ = 2187 ^ 10 * 1801 ^ 25 * (224 * (B.P.p + 1)) ^ 24 * B.r₂ ^ 40 := by ring
        _ ≤ 2187 ^ 10 * 1801 ^ 25 * (225 * B.P.p) ^ 24 * B.r₂ ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h24)
        _ = (2187 ^ 10 * 1801 ^ 25 * 225 ^ 24) * B.P.p ^ 24 * B.r₂ ^ 40 := by ring
    have hp_le17 : B.P.p < 10 ^ 17 := by
      have h1 : (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p < 2187 ^ 10 * 1801 ^ 25 * 225 ^ 24 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
        simpa only [show B.P.p * B.P.p ^ 24 = B.P.p ^ 25 by ring, mul_assoc] using hp_bound
      have hcoef : 2187 ^ 10 * 1801 ^ 25 * 225 ^ 24 ≤ (65536 * 5329 ^ 25 * 224 ^ 24) * 10 ^ 17 := by
        norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)
    have hn3_d : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 < 16 * n ^ 3 := by
      have hsw : 1 ≤ D.s_rem ^ 3 * D.w_rem ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hw_pos 6)
      refine lt_of_le_of_lt ?_ hn3
      calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * 1 := by ring
        _ ≤ _ * (D.s_rem ^ 3 * D.w_rem ^ 6) := Nat.mul_le_mul_left _ hsw
        _ = _ := by ring
    have hp109 : (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109 < (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24 := by
      have h8 := Nat.pow_lt_pow_left hn3_d (by decide : 8 ≠ 0)
      have hr24 := Nat.pow_le_pow_left B.hq_r12 24
      have htw10 := Nat.pow_lt_pow_left htw1 (by decide : 10 ≠ 0)
      have hq61 := Nat.pow_le_pow_left B.hp_q2 61
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) ?_
      calc (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109 * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40)
          = 289 ^ 24 * B.P.p ^ 48 * B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40 * (5329 * B.P.p) ^ 61 := by ring
        _ ≤ 289 ^ 24 * B.P.p ^ 48 * B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40 * (1801 * B.q ^ 2) ^ 61 :=
            Nat.mul_le_mul_left _ hq61
        _ = 1801 ^ 61 * B.P.p ^ 48 * B.q ^ 170 * B.r₁ ^ 48 * B.r₂ ^ 40 * ((289 * B.q) ^ 24 * (B.q ^ 5) ^ 10) := by ring
        _ < 1801 ^ 61 * B.P.p ^ 48 * B.q ^ 170 * B.r₁ ^ 48 * B.r₂ ^ 40 * ((307 * B.r₁ ^ 2) ^ 24 * (2187 * B.r₂ ^ 4) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hr24 htw10 (by positivity)) (by positivity)
        _ = (307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) *
              (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) ^ 8 := by ring
        _ < (307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) * (16 * n ^ 3) ^ 8 :=
            Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24 * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) := by ring
    have hp124 : (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 124 <
        ((10 ^ 17) ^ 15 * (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61)) * n ^ 24 := by
      have h15 := Nat.pow_lt_pow_left hp_le17 (by decide : 15 ≠ 0)
      calc (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 124 = B.P.p ^ 15 * ((289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109) := by ring
        _ < (10 ^ 17) ^ 15 * ((16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24) := Nat.mul_lt_mul_of_lt_of_lt h15 hp109
        _ = ((10 ^ 17) ^ 15 * (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61)) * n ^ 24 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 124) (b := 24) (by decide) (by norm_num) hp124
  · -- **`7b2 + Tw2`**: dispatch on `c2c_r1_sq_source_split`!
    have close_S3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 → (radical n) ^ 62 < n ^ 37 := fun hS3 ↦ by
      have ht_ne_q : t ≠ B.q := fun h ↦ B.hq_nh (h ▸ ht_val.2.2.2.1)
      have ht_ne_r1 : t ≠ B.r₁ := fun h ↦ B.hr₁_nh (h ▸ ht_val.2.2.2.1)
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hcop_qt : Nat.Coprime B.q t := (Nat.coprime_primes B.hq_p ht_p).mpr ht_ne_q.symm
      have hcop_r1t : Nat.Coprime B.r₁ t := (Nat.coprime_primes B.hr₁_p ht_p).mpr ht_ne_r1.symm
      have hd : B.q * B.r₁ * t ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
        (hcop_qt.mul_left hcop_r1t).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) ht_r2
      have h2qr1t : 2 * B.q * B.r₁ * t < 3 * B.r₂ ^ 2 := by
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have hq4_r23 : B.q ^ 4 < 27 * B.r₂ ^ 3 := by
        have h3 := Nat.pow_lt_pow_left h2qr1t (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 3) ?_
        calc B.q ^ 4 * B.r₂ ^ 3 = B.q ^ 3 * (B.q * B.r₂) * B.r₂ ^ 2 := by ring
          _ ≤ B.q ^ 3 * (4 * B.r₁ ^ 3) * B.r₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2)
          _ = 4 * B.q ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 := by ring
          _ < 4 * B.q ^ 3 * B.r₁ ^ 3 * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
          _ = (2 * B.q * B.r₁ * t) ^ 3 := by ring
          _ < (3 * B.r₂ ^ 2) ^ 3 := h3
          _ = 27 * B.r₂ ^ 3 * B.r₂ ^ 3 := by ring
      have hp10 : (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p ^ 10 < (27 ^ 5 * 1801 ^ 10 * 225 ^ 9) * B.P.p ^ 9 := by
        have h3 := Nat.pow_lt_pow_left h4r25 (by decide : 3 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hq4_r23 (by decide : 5 ≠ 0)
        have hq10 := Nat.pow_le_pow_left B.hp_q2 10
        have h9 := Nat.pow_le_pow_left B.hp1_le 9
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 15) ?_
        calc (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p ^ 10 * B.r₂ ^ 15
            = 64 * 224 ^ 9 * (5329 * B.P.p) ^ 10 * B.r₂ ^ 15 := by ring
          _ ≤ 64 * 224 ^ 9 * (1801 * B.q ^ 2) ^ 10 * B.r₂ ^ 15 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq10)
          _ = 1801 ^ 10 * 224 ^ 9 * ((B.q ^ 4) ^ 5 * (4 * B.r₂ ^ 5) ^ 3) := by ring
          _ < 1801 ^ 10 * 224 ^ 9 * ((27 * B.r₂ ^ 3) ^ 5 * ((B.P.p + 1) ^ 3) ^ 3) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h5 h3) (by decide)
          _ = 27 ^ 5 * 1801 ^ 10 * (224 * (B.P.p + 1)) ^ 9 * B.r₂ ^ 15 := by ring
          _ ≤ 27 ^ 5 * 1801 ^ 10 * (225 * B.P.p) ^ 9 * B.r₂ ^ 15 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
          _ = (27 ^ 5 * 1801 ^ 10 * 225 ^ 9) * B.P.p ^ 9 * B.r₂ ^ 15 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p < 27 ^ 5 * 1801 ^ 10 * 225 ^ 9 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 9) ?_
          simpa only [show B.P.p * B.P.p ^ 9 = B.P.p ^ 10 by ring, mul_assoc] using hp10
        have hcoef : 27 ^ 5 * 1801 ^ 10 * 225 ^ 9 ≤ (64 * 5329 ^ 10 * 224 ^ 9) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
      have hr1_lt : B.r₂ * t * B.r₁ < B.P.p := by
        have hle : B.r₁ ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7
        have h1 : B.r₂ * t * B.r₁ ≤ ([B.r₂, t] : List ℕ).prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
          rw [hPL_eq]
          calc B.r₂ * t * B.r₁ ≤ B.r₂ * t * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle
            _ ≤ (B.r₂ * t * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = B.r₂ * t * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
        exact lt_of_le_of_lt h1 D.hv_sigma_lt
      have hqr26 : B.q * B.r₂ ^ 6 < 8 * B.P.p ^ 3 := by
        have h3 := Nat.pow_lt_pow_left hr1_lt (by decide : 3 ≠ 0)
        calc B.q * B.r₂ ^ 6 = B.r₂ ^ 5 * (B.q * B.r₂) := by ring
          _ ≤ B.r₂ ^ 5 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
          _ = 4 * B.r₂ ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 := by ring
          _ < 4 * B.r₂ ^ 3 * B.r₁ ^ 3 * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
          _ = 8 * (B.r₂ * t * B.r₁) ^ 3 := by ring
          _ < 8 * B.P.p ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      have hp7 : 5329 ^ 7 * B.P.p ^ 7 < (64 * 1801 * 7204 ^ 6) * B.P.p ^ 6 := by
        have hsq := Nat.pow_lt_pow_left hqr26 (by decide : 2 ≠ 0)
        have hr6 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 6 ≠ 0)
        calc 5329 ^ 7 * B.P.p ^ 7 = (5329 * B.P.p) * (5329 * B.P.p) ^ 6 := by ring
          _ < (1801 * B.q ^ 2) * (7204 * B.r₂ ^ 2) ^ 6 := Nat.mul_lt_mul_of_le_of_lt B.hp_q2 hr6 (by positivity)
          _ = (1801 * 7204 ^ 6) * (B.q * B.r₂ ^ 6) ^ 2 := by ring
          _ < (1801 * 7204 ^ 6) * (8 * B.P.p ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = (64 * 1801 * 7204 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : 5329 ^ 7 * B.P.p < 64 * 1801 * 7204 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 64 * 1801 * 7204 ^ 6 ≤ 5329 ^ 7 * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_16r12 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 → (radical n) ^ 62 < n ^ 37 := fun h16 ↦ by
      have hp13 : (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 <
          (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
        have h6 := Nat.pow_lt_pow_left h16 (by decide : 6 ≠ 0)
        have htw4 := Nat.pow_le_pow_left htw2 4
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) ?_
        calc (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * ((16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13)
            = 16 ^ 6 * 224 ^ 12 * B.r₁ ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) * (B.q ^ 4 * B.r₂ ^ 22) := by ring
          _ < 16 ^ 6 * 224 ^ 12 * B.r₁ ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) * (B.q ^ 4 * B.r₂ ^ 22) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by positivity))
                (by positivity)
          _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * B.q ^ 4 * B.r₂ ^ 22 *
                ((B.q * B.r₂) ^ 4 * (16 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 6) := by ring
          _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * B.q ^ 4 * B.r₂ ^ 22 *
                ((4 * B.r₁ ^ 3) ^ 4 * (9 * (B.P.p + 1) ^ 2) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h6 (by positivity)) (by positivity)
          _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12) := by ring
          _ ≤ (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12)
          _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * ((9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p < 9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
        have hcoef : 9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤
            (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1 := by
      have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
      exact le_trans (by
        calc 2 * B.r₂ * t = (2 * B.r₂ * t) * 1 := by ring
          _ ≤ (2 * B.r₂ * t) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 := by ring) hh_le
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `5329 * r₁ * p < 7204 * r₂^2` and `5329 * p < 14408 * r₁^2` ⇒ `p^15 < C * p^12`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have hq73 := B.hq73; have hp224 := B.hp224
        have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
        have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
          (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
        exact Nat.le_of_dvd (by have := B.hk3; omega)
          (((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_q2 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      have hr1p_r22 : 5329 * B.r₁ * B.P.p < 7204 * B.r₂ ^ 2 := by
        have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
          calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
            _ = 4 * B.r₂ ^ 2 := by ring
        calc 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
          _ = 7204 * B.r₂ ^ 2 := by ring
      have hp_r12 : 5329 * B.P.p < 14408 * B.r₁ ^ 2 := by
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
        calc 5329 * B.P.p * B.r₁ = 5329 * B.r₁ * B.P.p := by ring
          _ ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (8 * B.r₁ ^ 3) := Nat.mul_lt_mul_of_pos_left hq2_8r1 (by decide)
          _ = 14408 * B.r₁ ^ 2 * B.r₁ := by ring
      have hp15 : (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 15 < (7204 ^ 10 * 14408 ^ 5 * 225 ^ 12) * B.P.p ^ 12 := by
        have h4 := Nat.pow_lt_pow_left h4r25 (by decide : 4 ≠ 0)
        have hr10 := Nat.pow_lt_pow_left hr1p_r22 (by decide : 10 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hp_r12 (by decide : 5 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 10 * B.r₂ ^ 20) ?_
        calc (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 15 * (B.r₁ ^ 10 * B.r₂ ^ 20)
            = 256 * 224 ^ 12 * ((5329 * B.r₁ * B.P.p) ^ 10 * (5329 * B.P.p) ^ 5) * B.r₂ ^ 20 := by ring
          _ < 256 * 224 ^ 12 * ((7204 * B.r₂ ^ 2) ^ 10 * (14408 * B.r₁ ^ 2) ^ 5) * B.r₂ ^ 20 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr10 h5) (by decide)) (by positivity)
          _ = 7204 ^ 10 * 14408 ^ 5 * 224 ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) * (4 * B.r₂ ^ 5) ^ 4 := by ring
          _ < 7204 ^ 10 * 14408 ^ 5 * 224 ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) * ((B.P.p + 1) ^ 3) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = 7204 ^ 10 * 14408 ^ 5 * (224 * (B.P.p + 1)) ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) := by ring
          _ ≤ 7204 ^ 10 * 14408 ^ 5 * (225 * B.P.p) ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h12)
          _ = (7204 ^ 10 * 14408 ^ 5 * 225 ^ 12) * B.P.p ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 3 < 7204 ^ 10 * 14408 ^ 5 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p ^ 3 * B.P.p ^ 12 = B.P.p ^ 15 by ring, mul_assoc] using hp15
        have hcoef : 7204 ^ 10 * 14408 ^ 5 * 225 ^ 12 ≤ (256 * 5329 ^ 15 * 224 ^ 12) * (10 ^ 10) ^ 3 := by norm_num
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `S2`: `54 * r₁ < K^4` ⇒ `(a = 32, b = 6, k = 60)`!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
      have hn3_d : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 < 16 * n ^ 3 := by
        have hsw : 1 ≤ D.s_rem ^ 3 * D.w_rem ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hw_pos 6)
        refine lt_of_le_of_lt ?_ hn3
        calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * 1 := by ring
          _ ≤ _ * (D.s_rem ^ 3 * D.w_rem ^ 6) := Nat.mul_le_mul_left _ hsw
          _ = _ := by ring
      have hfinal : (54 ^ 15 * 5329 ^ 20) * B.P.p ^ 32 <
          (256 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 := by
        have h2 := Nat.pow_lt_pow_left hn3_d (by decide : 2 ≠ 0)
        have hK15 := Nat.pow_lt_pow_left hK4_r1 (by decide : 15 ≠ 0)
        have htw9 := Nat.pow_le_pow_left htw2 9
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
        have hq20 := Nat.pow_le_pow_left B.hp_q2 20
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) ?_
        calc (54 ^ 15 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19)
            = 54 ^ 15 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 20 := by ring
          _ ≤ 54 ^ 15 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 20 :=
              Nat.mul_le_mul_left _ hq20
          _ = 54 ^ 15 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 27 * B.r₂ ^ 10 *
                ((B.q * B.r₂) ^ 9 * B.q ^ 19) := by ring
          _ < 54 ^ 15 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 27 * B.r₂ ^ 10 *
                ((4 * B.r₁ ^ 3) ^ 9 * (2 * B.r₂) ^ 19) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw9 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) *
                ((B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) ^ 2 * (54 * B.r₁) ^ 15) := by ring
          _ < (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) *
                ((16 * n ^ 3) ^ 2 * ((B.P.m / radical B.P.m) ^ 4) ^ 15) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK15) (by positivity)
          _ = (256 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 *
                (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) := by ring
      exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 60)
        (by decide) (by decide) (by norm_num) hfinal
    · exact close_S3 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS3sq)
    · -- `S4_sq`: `r₁^2 * r₂ ∣ t^2+t+1` ⇒ `16 * r₁^2 * r₂^3 < 9 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4sq
      have hcop : Nat.Coprime (B.r₁ ^ 2) B.r₂ :=
        ((Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)).pow_left 2
      have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd hS4sq ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t_le 2
        calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 ≤ 24 * B.r₁ ^ 2 * B.r₂ ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 12 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 12 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by positivity)
          _ = 9 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
      exact close_16r12 h16
    · -- `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `(a = 31, b = 6)`!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h128 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5 < 128 * n ^ 3 := by
        have h3 := Nat.pow_lt_pow_left hw2 (by decide : 3 ≠ 0)
        calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * (B.r₁ ^ 2) ^ 3 := by ring
          _ < (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * (2 * D.w_rem ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ ≤ (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * (2 * D.w_rem ^ 2) ^ 3) * D.s_rem ^ 3 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 3)
          _ = 8 * (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6) := by ring
          _ < 8 * (16 * n ^ 3) := Nat.mul_lt_mul_of_pos_left hn3 (by decide)
          _ = 128 * n ^ 3 := by ring
      have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (128 ^ 2 * 4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * n ^ 6 := by
        have h2 := Nat.pow_lt_pow_left h128 (by decide : 2 ≠ 0)
        have htw8 := Nat.pow_le_pow_left htw2 8
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 18 ≠ 0)
        have hq19 := Nat.pow_le_pow_left B.hp_q2 19
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) ?_
        calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18)
            = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18 * (5329 * B.P.p) ^ 19 := by ring
          _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
          _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 24 * B.r₂ ^ 10 * ((B.q * B.r₂) ^ 8 * B.q ^ 18) := by ring
          _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 24 * B.r₂ ^ 10 * ((4 * B.r₁ ^ 3) ^ 8 * (2 * B.r₂) ^ 18) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw8 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) *
                (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5) ^ 2 := by ring
          _ < (4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) * (128 * n ^ 3) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (128 ^ 2 * 4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
    · -- `S6_sq`: `r₁^2 < 2 * s_rem^2` ⇒ `q^2 * r₂^12 < 8 * (p+1)^6` ⇒ `P.p ≤ 10 ^ 10`!
      have hs2 : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
      have h4r25_s : 4 * B.r₂ ^ 5 * D.s_rem ^ 3 < (B.P.p + 1) ^ 3 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 6)) h4r25_sv
      have hq2_r212 : B.q ^ 2 * B.r₂ ^ 12 < 8 * (B.P.p + 1) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h4r25_s (by decide : 2 ≠ 0)
        have hs3 := Nat.pow_lt_pow_left hs2 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
        calc 2 * (B.q ^ 2 * B.r₂ ^ 12) = 2 * B.r₂ ^ 10 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 2 * B.r₂ ^ 10 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 32 * B.r₂ ^ 10 * (B.r₁ ^ 2) ^ 3 := by ring
          _ < 32 * B.r₂ ^ 10 * (2 * D.s_rem ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hs3 (by positivity)
          _ = 16 * (4 * B.r₂ ^ 5 * D.s_rem ^ 3) ^ 2 := by ring
          _ < 16 * ((B.P.p + 1) ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (8 * (B.P.p + 1) ^ 6) := by ring
      have hp7 : (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 < (8 * 1801 * 7204 ^ 6 * 225 ^ 6) * B.P.p ^ 6 := by
        have hr6 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 6 ≠ 0)
        have h6 := Nat.pow_le_pow_left B.hp1_le 6
        calc (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 = 224 ^ 6 * ((5329 * B.P.p) * (5329 * B.P.p) ^ 6) := by ring
          _ < 224 ^ 6 * ((1801 * B.q ^ 2) * (7204 * B.r₂ ^ 2) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt B.hp_q2 hr6 (by positivity)) (by decide)
          _ = 1801 * 7204 ^ 6 * 224 ^ 6 * (B.q ^ 2 * B.r₂ ^ 12) := by ring
          _ < 1801 * 7204 ^ 6 * 224 ^ 6 * (8 * (B.P.p + 1) ^ 6) := Nat.mul_lt_mul_of_pos_left hq2_r212 (by decide)
          _ = 8 * 1801 * 7204 ^ 6 * (224 * (B.P.p + 1)) ^ 6 := by ring
          _ ≤ 8 * 1801 * 7204 ^ 6 * (225 * B.P.p) ^ 6 := Nat.mul_le_mul_left _ h6
          _ = (8 * 1801 * 7204 ^ 6 * 225 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 7 * 224 ^ 6) * B.P.p < 8 * 1801 * 7204 ^ 6 * 225 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 8 * 1801 * 7204 ^ 6 * 225 ^ 6 ≤ (5329 ^ 7 * 224 ^ 6) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · exact close_S3 hS3
    · exact close_S3 hS3
    · exact close_S3 hS3
    · exact close_S3 hS3
    · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      exact c2c_exit7b_len2_tw2_S4S5 B hM D ht_val ht_p ht_odd ht_mod3 ht7 hj₀_eq ht_r2 hn_main h2r2t_le htw2 hS4 hS5
    · -- `S4 + S6`: `16 * r₁^2 * r₂^3 < 9 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      obtain ⟨y₀, hy₀_mem, _, _, _, h2r1_3y02, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd D.hs_pos (Nat.dvd_of_mem_primeFactors hy₀_mem)
      have hs1 : 2 * B.r₁ < 3 * D.s_rem ^ 2 :=
        lt_of_lt_of_le h2r1_3y02 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
      have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
      have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2ts 2
        calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
          _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 hs1) (by positivity)
          _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
      exact close_16r12 h16
    · exact close_S7 hS7
    · exact c2c_exit7b_len2_tw2_S5S6 B hM D ht_val ht_p ht_odd hj₀_eq hr22_2t3 hn3 h2r2t_le htw2 hS5 hS6
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_37_62 B hM (by simp) htw3

/-- Legacy `49/82` wrapper for Exit 7b on `|L| = 2`. -/
theorem c2c_close_exit7b_len2_43_72 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2 (c2c_close_exit7b_len2_37_62 B hM D hr2_t ht_r2)

theorem c2c_close_exit7b_len2_49_82 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_exit7b_len2_43_72 B hM D hr2_t ht_r2)

/-! ### Block 4 — Exits 4 & 5 (Non-`S3` Sources on `|L| ∈ {1, 2}`) and Master Reduction Theorem -/

/-- **[Complete Closure of Exit 4 (`r₂ ∣ r₁^2 + r₁ + 1`) on `|L| = 1`, Non-`S3` — `43/72`]**:
Uses `c2_no_twin_reciprocity` (`p^2 < 38 * r₂^3`) — zero `Tw` split needed! -/
theorem c2c_close_len1_exit4_nonS3_37_62 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hr2_p1 : B.r₂ ∣ B.P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right B.hr₂_h 2
  have hNTR : B.P.p ^ 2 < 38 * B.r₂ ^ 3 :=
    c2_no_twin_reciprocity B.hq_p (by have := B.hq73; omega) (by have := B.hr1_17; omega)
      B.hr₁_lt_r₂ B.hk3 B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 hr2_r1 hr2_p1
  have hcop_qr2 : Nat.Coprime B.q B.r₂ :=
    (Nat.coprime_primes B.hq_p B.hr₂_p).mpr fun h ↦ B.hq_nh (h ▸ B.hr₂_h)
  have h2qr2 : 2 * B.q * B.r₂ < 3 * B.r₁ ^ 2 := by
    have hd := hcop_qr2.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ hr2_r1
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    linarith
  have h2q_3r1 : 2 * B.q < 3 * B.r₁ := by
    have h1 : 2 * B.q * B.r₁ < 3 * B.r₁ * B.r₁ := by
      calc 2 * B.q * B.r₁ < 2 * B.q * B.r₂ := Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ (by positivity)
        _ < 3 * B.r₁ ^ 2 := h2qr2
        _ = 3 * B.r₁ * B.r₁ := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ < 2 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)))
      (by simpa only [mul_assoc] using hn_main)
  -- `EXFALSO` closer for `S7` (`r₁ ∣ σ(v₁^2)`)
  have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
    have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
    have h2r2v : 2 * B.r₂ * D.v₁ ^ 2 ≤ B.P.p + 1 := by
      have : 2 * B.r₂ * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ D.hs_pos)
      linarith
    have hr1r2 : B.r₁ * B.r₂ < B.P.p + 1 := by
      have : B.r₁ * B.r₂ < 2 * B.r₂ * D.v₁ ^ 2 := by
        calc B.r₁ * B.r₂ < (2 * D.v₁ ^ 2) * B.r₂ := Nat.mul_lt_mul_of_pos_right hr1_lt hr2pos
          _ = 2 * B.r₂ * D.v₁ ^ 2 := by ring
      omega
    have hcontra : (2 * 73 * 224 ^ 2) * B.P.p ^ 2 < (114 * 225 ^ 2) * B.P.p ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hr1r2 (by decide : 2 ≠ 0)
      have hp12 := Nat.pow_le_pow_left B.hp1_le 2
      calc (2 * 73 * 224 ^ 2) * B.P.p ^ 2 ≤ (2 * B.q * 224 ^ 2) * B.P.p ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 B.hq73))
        _ < (2 * B.q * 224 ^ 2) * (38 * B.r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hNTR (by positivity)
        _ = 38 * 224 ^ 2 * B.r₂ ^ 2 * (2 * B.q * B.r₂) := by ring
        _ < 38 * 224 ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qr2 (by positivity)
        _ = 114 * 224 ^ 2 * (B.r₁ * B.r₂) ^ 2 := by ring
        _ < 114 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 114 * (224 * (B.P.p + 1)) ^ 2 := by ring
        _ ≤ 114 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left 114 hp12
        _ = (114 * 225 ^ 2) * B.P.p ^ 2 := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  have hnot_tail : ¬ (B.r₁ ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
    simp only [List.tail_cons, List.map_nil, List.prod_nil]; exact fun h ↦ by have := Nat.le_of_dvd (by decide) h; have := B.hr1_17; omega
  have hnot_tail2 : ¬ (B.r₁ ^ 2 ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
    fun h ↦ hnot_tail (dvd_trans (dvd_pow_self _ (by decide)) h)
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
  · -- `S1`: `10658 * p < 16209 * q` ⇒ `(a = 20, b = 3)`
    have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by
      rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp_q : 10658 * B.P.p < 16209 * B.q := by
      have hmul : 10658 * B.P.p * B.q < 16209 * B.q * B.q := by
        calc 10658 * B.P.p * B.q = 5329 * B.P.p * (2 * B.q) := by ring
          _ < 5329 * B.P.p * (3 * B.r₁) := Nat.mul_lt_mul_of_pos_left h2q_3r1 (by positivity)
          _ = 3 * (5329 * (B.r₁ * B.P.p)) := by ring
          _ ≤ 3 * (5329 * (B.k * B.P.p)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k))
          _ ≤ 3 * (5403 * B.q ^ 2) := Nat.mul_le_mul_left 3 hq_kp
          _ = 16209 * B.q * B.q := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (2 ^ 6 * 10658 ^ 12) * B.P.p ^ 20 < (8 * 38 * 3 ^ 6 * 16209 ^ 12) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_base (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 6 ≠ 0)
      have hp12 := Nat.pow_lt_pow_left hp_q (by decide : 12 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := 16209 ^ 12) ?_
      calc (2 ^ 6 * 10658 ^ 12) * B.P.p ^ 20 * 16209 ^ 12
          = 2 ^ 6 * 16209 ^ 12 * B.P.p ^ 6 * (B.P.p ^ 2 * (10658 * B.P.p) ^ 12) := by ring
        _ < 2 ^ 6 * 16209 ^ 12 * B.P.p ^ 6 * ((38 * B.r₂ ^ 3) * (16209 * B.q) ^ 12) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hNTR hp12) (by positivity)
        _ = 38 * 16209 ^ 12 * 16209 ^ 12 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (2 * B.q) ^ 6 := by ring
        _ < 38 * 16209 ^ 12 * 16209 ^ 12 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (3 * B.r₁) ^ 6 :=
            Nat.mul_lt_mul_of_pos_left hq6 (by positivity)
        _ = 38 * 3 ^ 6 * 16209 ^ 12 * 16209 ^ 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) ^ 3 := by ring
        _ < 38 * 3 ^ 6 * 16209 ^ 12 * 16209 ^ 12 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (8 * 38 * 3 ^ 6 * 16209 ^ 12) * n ^ 3 * 16209 ^ 12 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 20) (b := 3) (by decide) (by norm_num) hfinal
  · -- `S2`: `36 * q < K^4` + `p^10 * q^9 < 27 * 38^2 * n^3` ⇒ `(a = 16, b = 3, k = 12)`
    have hK4_r1 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
    have hK4_q : 36 * B.q < (B.P.m / radical B.P.m) ^ 4 := by
      have h1 : 3 * (36 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 4 := by
        calc 3 * (36 * B.q) = 54 * (2 * B.q) := by ring
          _ < 54 * (3 * B.r₁) := Nat.mul_lt_mul_of_pos_left h2q_3r1 (by decide)
          _ = 3 * (54 * B.r₁) := by ring
          _ < 3 * (B.P.m / radical B.P.m) ^ 4 := Nat.mul_lt_mul_of_pos_left hK4_r1 (by decide)
      exact Nat.lt_of_mul_lt_mul_left h1
    have hp10q9 : B.P.p ^ 10 * B.q ^ 9 < (27 * 38 ^ 2) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_base (by decide : 3 ≠ 0)
      have hqr3 := Nat.pow_lt_pow_left h2qr2 (by decide : 3 ≠ 0)
      have hN2 := Nat.pow_lt_pow_left hNTR (by decide : 2 ≠ 0)
      have hmul : 8 * (B.P.p ^ 10 * B.q ^ 9) < 8 * ((27 * 38 ^ 2) * n ^ 3) := by
        calc 8 * (B.P.p ^ 10 * B.q ^ 9) = B.P.p ^ 6 * B.q ^ 6 * (2 * B.q) ^ 3 * (B.P.p ^ 2) ^ 2 := by ring
          _ < B.P.p ^ 6 * B.q ^ 6 * (2 * B.q) ^ 3 * (38 * B.r₂ ^ 3) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hN2 (by positivity)
          _ = 38 ^ 2 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (2 * B.q * B.r₂) ^ 3 := by ring
          _ < 38 ^ 2 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (3 * B.r₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left hqr3 (by positivity)
          _ = 27 * 38 ^ 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) ^ 3 := by ring
          _ < 27 * 38 ^ 2 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 8 * ((27 * 38 ^ 2) * n ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (36 ^ 3 * 5329 ^ 6) * B.P.p ^ 16 < (27 * 38 ^ 2 * 1801 ^ 6) * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 := by
      have hK3 := Nat.pow_lt_pow_left hK4_q (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_le_pow_left B.hp_q2 6
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 12) ?_
      calc (36 ^ 3 * 5329 ^ 6) * B.P.p ^ 16 * B.q ^ 12
          = 36 ^ 3 * B.P.p ^ 10 * B.q ^ 12 * (5329 * B.P.p) ^ 6 := by ring
        _ ≤ 36 ^ 3 * B.P.p ^ 10 * B.q ^ 12 * (1801 * B.q ^ 2) ^ 6 := Nat.mul_le_mul_left _ hq6
        _ = 1801 ^ 6 * B.q ^ 12 * ((B.P.p ^ 10 * B.q ^ 9) * (36 * B.q) ^ 3) := by ring
        _ < 1801 ^ 6 * B.q ^ 12 * (((27 * 38 ^ 2) * n ^ 3) * ((B.P.m / radical B.P.m) ^ 4) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hp10q9 hK3) (by positivity)
        _ = (27 * 38 ^ 2 * 1801 ^ 6) * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 * B.q ^ 12 := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (k := 12)
      (by decide) (by decide) (by norm_num) hfinal
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · exact absurd hS4sq hnot_tail2
  · -- `S5_sq`: `p^2 * q^2 * r₁^4 * r₂ < 4 * n` ⇒ `(a = 18, b = 3)`
    have hr1sq_w : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
    have hn_s5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ < 4 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * B.r₁ ^ 2 := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1sq_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem :=
            Nat.le_mul_of_pos_right _ D.hs_pos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
    have hfinal : 5329 ^ 6 * B.P.p ^ 18 < (729 * 38 ^ 3 * 1801 ^ 6) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_s5 (by decide : 3 ≠ 0)
      have hqr6 := Nat.pow_lt_pow_left h2qr2 (by decide : 6 ≠ 0)
      have hN3 := Nat.pow_lt_pow_left hNTR (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_le_pow_left B.hp_q2 6
      refine Nat.lt_of_mul_lt_mul_right (a := 64 * B.q ^ 12) ?_
      calc 5329 ^ 6 * B.P.p ^ 18 * (64 * B.q ^ 12)
          = 64 * B.P.p ^ 12 * B.q ^ 12 * (5329 * B.P.p) ^ 6 := by ring
        _ ≤ 64 * B.P.p ^ 12 * B.q ^ 12 * (1801 * B.q ^ 2) ^ 6 := Nat.mul_le_mul_left _ hq6
        _ = 1801 ^ 6 * B.P.p ^ 6 * B.q ^ 18 * (2 * B.q) ^ 6 * (B.P.p ^ 2) ^ 3 := by ring
        _ < 1801 ^ 6 * B.P.p ^ 6 * B.q ^ 18 * (2 * B.q) ^ 6 * (38 * B.r₂ ^ 3) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hN3 (by positivity)
        _ = 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3) * (2 * B.q * B.r₂) ^ 6 := by ring
        _ < 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3) * (3 * B.r₁ ^ 2) ^ 6 :=
            Nat.mul_lt_mul_of_pos_left hqr6 (by positivity)
        _ = 729 * 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂) ^ 3 := by ring
        _ < 729 * 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (4 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (729 * 38 ^ 3 * 1801 ^ 6) * n ^ 3 * (64 * B.q ^ 12) := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 18) (b := 3) (by decide) (by norm_num) hfinal
  · -- `S6_sq`: `EXFALSO` (`4 * 73 * 224^2 ≥ 114 * 225^2`)
    have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
    have h2r2s : 2 * B.r₂ * D.s_rem ≤ B.P.p + 1 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
    have hcontra : (4 * 73 * 224 ^ 2) * B.P.p ^ 2 < (114 * 225 ^ 2) * B.P.p ^ 2 := by
      have hsq := Nat.pow_le_pow_left h2r2s 2
      have hp12 := Nat.pow_le_pow_left B.hp1_le 2
      calc (4 * 73 * 224 ^ 2) * B.P.p ^ 2 ≤ (4 * B.q * 224 ^ 2) * B.P.p ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 B.hq73))
        _ < (4 * B.q * 224 ^ 2) * (38 * B.r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hNTR (by positivity)
        _ = 76 * 224 ^ 2 * B.r₂ ^ 2 * (2 * B.q * B.r₂) := by ring
        _ < 76 * 224 ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qr2 (by positivity)
        _ = 228 * 224 ^ 2 * B.r₂ ^ 2 * B.r₁ ^ 2 := by ring
        _ < 228 * 224 ^ 2 * B.r₂ ^ 2 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
        _ = 114 * 224 ^ 2 * (2 * B.r₂ * D.s_rem) ^ 2 := by ring
        _ ≤ 114 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = 114 * (224 * (B.P.p + 1)) ^ 2 := by ring
        _ ≤ 114 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left 114 hp12
        _ = (114 * 225 ^ 2) * B.P.p ^ 2 := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · -- `S5 + S6`: `8 * p^4 * q^4 * r₁^7 * r₂^2 < 108 * n^2` ⇒ `(a = 33, b = 6)`
    have h2r1_3s : 2 * B.r₁ < 3 * D.s_rem ^ 2 := by
      obtain ⟨_, _, _, _, _, _, h⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      exact h
    have h2r1_3w : 2 * B.r₁ < 3 * D.w_rem ^ 2 := by
      have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
      have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
        have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
        have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
        have hf1 : D.w_rem.factorization x = 1 := by omega
        rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
        exact sigma_one_prime_sq_c2c hxp
      rw [hσw_eq] at hS5
      obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
      have hw_p := Nat.prime_of_mem_primeFactors hw_mem
      have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hw_pf w hw_mem).1
      have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
        (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le 2))
    have hn2 : 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2 < 108 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w (by decide : 2 ≠ 0)
      calc 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2
          = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * B.r₁) * (2 * B.r₁) ^ 2) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * D.s_rem ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1_3s hw2) (by positivity)
        _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 108 * n ^ 2 := by ring
    have hfinal : (512 * 17 * 17 * 2 ^ 10 * 5329 ^ 11) * B.P.p ^ 33 <
        (108 ^ 3 * 3 ^ 10 * 38 ^ 5 * 1801 ^ 11) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hn2 (by decide : 3 ≠ 0)
      have hqr10 := Nat.pow_lt_pow_left h2qr2 (by decide : 10 ≠ 0)
      have hN5 := Nat.pow_lt_pow_left hNTR (by decide : 5 ≠ 0)
      have hq11 := Nat.pow_le_pow_left B.hp_q2 11
      have hr2_17 : 17 ≤ B.r₂ := le_trans B.hr1_17 (le_of_lt B.hr₁_lt_r₂)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 22) ?_
      calc (512 * 17 * 17 * 2 ^ 10 * 5329 ^ 11) * B.P.p ^ 33 * B.q ^ 22
          = 512 * 2 ^ 10 * B.P.p ^ 22 * B.q ^ 22 * (17 * 17) * (5329 * B.P.p) ^ 11 := by ring
        _ ≤ 512 * 2 ^ 10 * B.P.p ^ 22 * B.q ^ 22 * (B.r₁ * B.r₂) * (1801 * B.q ^ 2) ^ 11 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 hr2_17)) hq11
        _ = 512 * 1801 ^ 11 * B.P.p ^ 12 * B.q ^ 34 * B.r₁ * B.r₂ * (2 * B.q) ^ 10 * (B.P.p ^ 2) ^ 5 := by ring
        _ < 512 * 1801 ^ 11 * B.P.p ^ 12 * B.q ^ 34 * B.r₁ * B.r₂ * (2 * B.q) ^ 10 * (38 * B.r₂ ^ 3) ^ 5 :=
            Nat.mul_lt_mul_of_pos_left hN5 (by positivity)
        _ = 512 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (B.P.p ^ 12 * B.q ^ 12 * B.r₁ * B.r₂ ^ 6) * (2 * B.q * B.r₂) ^ 10 := by ring
        _ < 512 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (B.P.p ^ 12 * B.q ^ 12 * B.r₁ * B.r₂ ^ 6) * (3 * B.r₁ ^ 2) ^ 10 :=
            Nat.mul_lt_mul_of_pos_left hqr10 (by positivity)
        _ = 3 ^ 10 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2) ^ 3 := by ring
        _ < 3 ^ 10 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (108 * n ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (108 ^ 3 * 3 ^ 10 * 38 ^ 5 * 1801 ^ 11) * n ^ 6 * B.q ^ 22 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 33) (b := 6) (by decide) (by norm_num) hfinal
  · exact close_S7 hS7
  · exact close_S7 hS7

/-- Legacy `49/82` wrapper for Exit 4 on `|L| = 1`, Non-`S3`. -/
theorem c2c_close_len1_exit4_nonS3_43_72 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2 (c2c_close_len1_exit4_nonS3_37_62 B hM D hr2_r1 hnotS3)

theorem c2c_close_len1_exit4_nonS3_49_82 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len1_exit4_nonS3_43_72 B hM D hr2_r1 hnotS3)

private theorem c2c_len2_exit4_S4S6 {n t c₀ : ℕ} (B : C2CBase n)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_p : t.Prime) (ht_odd : Odd t)
    (hc₀_eq : t ^ 2 + t + 1 = c₀ * B.r₂) (hRes6 : B.P.p ^ 2 < 286 * t ^ 7)
    (h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2) (hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1)
    (hS4 : B.r₁ ∣ t ^ 2 + t + 1) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
    have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
    linarith
  obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
    (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
    (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
  have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
  have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left h2r2ts 2
    calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
      _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 h2r1_3s) (by positivity)
      _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
      _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
  have h1024 : 1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6 < 729 * (B.P.p + 1) ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
    have h2 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
    calc 1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6 = 256 * B.r₂ ^ 6 * (2 * B.q * t) ^ 2 := by ring
      _ < 256 * B.r₂ ^ 6 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 9 * (16 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 2 := by ring
      _ < 9 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 729 * (B.P.p + 1) ^ 4 := by ring
  have hp32 : ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 32 <
      ((729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28) * B.P.p ^ 28 := by
    have h7 := Nat.pow_lt_pow_left h1024 (by decide : 7 ≠ 0)
    have hR2 := Nat.pow_lt_pow_left hRes6 (by decide : 2 ≠ 0)
    have hq7 := Nat.pow_le_pow_left B.hp_q2 7
    have hr21 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 21 ≠ 0)
    have h28 := Nat.pow_le_pow_left B.hp1_le 28
    calc ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 32
        = (1024 ^ 7 * 224 ^ 28) * (((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 21) * (B.P.p ^ 2) ^ 2) := by ring
      _ < (1024 ^ 7 * 224 ^ 28) * (((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 21) * (286 * t ^ 7) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_le_of_lt hq7 hr21 (by positivity)) hR2) (by decide)
      _ = (1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 224 ^ 28 * (1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6) ^ 7 := by ring
      _ < (1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 224 ^ 28 * (729 * (B.P.p + 1) ^ 4) ^ 7 :=
          Nat.mul_lt_mul_of_pos_left h7 (by positivity)
      _ = (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * (224 * (B.P.p + 1)) ^ 28 := by ring
      _ ≤ (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * (225 * B.P.p) ^ 28 := Nat.mul_le_mul_left _ h28
      _ = ((729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28) * B.P.p ^ 28 := by ring
  have hp_le : B.P.p ≤ 10 ^ 10 := by
    have h1 : ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 4 < (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 28) ?_
      simpa only [show B.P.p ^ 4 * B.P.p ^ 28 = B.P.p ^ 32 by ring, mul_assoc] using hp32
    have hcoef : (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28 ≤ ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * (10 ^ 10) ^ 4 := by norm_num
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _)
      (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
  exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

private theorem c2c_len2_exit4_S5S6 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_val : t ∈ B.P.m.primeFactors ∧ t ≠ 3 ∧ B.P.m.factorization t = 1 ∧
      t ∣ B.P.s * B.P.v ^ 2 ∧ ¬ (t ^ 2 ∣ B.P.s * B.P.v ^ 2))
    (ht_p : t.Prime) (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hRes6 : B.P.p ^ 2 < 286 * t ^ 7) (h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  -- Extract `y₀ ∈ D.s_rem.primeFactors` and `w ∈ D.w_rem.primeFactors` dividing `r₁` in `σ(·^2)`
  have hs0 : D.s_rem ≠ 0 := D.hs_pos.ne'
  have hσs_eq : σ 1 (D.s_rem ^ 2) = ∏ x ∈ D.s_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hs0), Nat.primeFactors_pow D.s_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hle1 := (Nat.squarefree_iff_factorization_le_one hs0).mp D.hs_sf x
    have hge1 := (hxp.dvd_iff_one_le_factorization hs0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.s_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσs_eq] at hS6
  obtain ⟨y₀, hy₀_mem, hr1_y0⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS6
  have hy₀_p := Nat.prime_of_mem_primeFactors hy₀_mem
  have hy₀_pf := D.hs_pf y₀ hy₀_mem
  have hy₀_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₀_pf.1
  have h2r1_3y0 : 2 * B.r₁ < 3 * y₀ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_y0))
      (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hle1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have h2r1_3w : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  -- Oracle-2 `S`-escape on `S₀ = {q, r₁, r₂, t, y₀, w}` (100% `hnotS3`-valid, zero `Tw` split!)
  let S₀ : Finset ℕ := {B.q, B.r₁, B.r₂, t, y₀, w}
  have ht_ne_r2 : t ≠ B.r₂ := by have hnd := hM.hnodup; simp only [List.nodup_cons, List.mem_singleton] at hnd; exact Ne.symm hnd.1
  have hy₀_ne_r2 : y₀ ≠ B.r₂ := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hy₀_ne_t : y₀ ≠ t := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hy₀_ne_w : y₀ ≠ w := fun h ↦ hw_pf.2.2.2.2 (h ▸ hy₀_pf.2.2.2.1)
  have hS₀_ok : ∀ x ∈ S₀, x ∈ B.P.m.primeFactors ∧ B.P.m.factorization x = 1 ∧ ¬ (x ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨B.hq_mem, B.he1, fun h ↦ B.hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₁_mem, B.hf₁1, fun h ↦ B.hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₂_mem, B.hf₂1, B.hr₂_sq_nh⟩
    · exact ⟨ht_val.1, ht_val.2.2.1, ht_val.2.2.2.2⟩
    · exact ⟨hy₀_pf.1, hy₀_pf.2.2.1, hy₀_pf.2.2.2.2⟩
    · exact ⟨hw_pf.1, hw_pf.2.2.2.1, fun h ↦ hw_pf.2.2.2.2 (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hSh_eq : S₀.filter (· ∣ B.P.s * B.P.v ^ 2) = {B.r₂, t, y₀} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact absurd hxh B.hq_nh
      · exact absurd hxh B.hr₁_nh
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxh hw_pf.2.2.2.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, B.hr₂_h⟩
      · exact ⟨by simp, ht_val.2.2.2.1⟩
      · exact ⟨by simp, hy₀_pf.2.2.2.1⟩
  have hSnh_eq : S₀.filter (fun x ↦ ¬ (x ∣ B.P.s * B.P.v ^ 2)) = {B.q, B.r₁, w} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd B.hr₂_h hxh
      · exact absurd ht_val.2.2.2.1 hxh
      · exact absurd hy₀_pf.2.2.2.1 hxh
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, B.hq_nh⟩
      · exact ⟨by simp, B.hr₁_nh⟩
      · exact ⟨by simp, hw_pf.2.2.2.2⟩
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 := by
    have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₀
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS₀_ok x hx).1, (hS₀_ok x hx).2.2⟩)
    dsimp only at hd
    rw [hd, hSh_eq, hSnh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨ht_ne_r2.symm, hy₀_ne_r2.symm⟩),
      Finset.prod_pair hy₀_ne_t.symm,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
      Finset.prod_pair hw_pf.2.2.1.symm]
    ring
  obtain ⟨⟨hcop_BA, hBA, _⟩, hdB_eq, ⟨x, hx_mem, z, hz_A, hxz⟩, hbound, _⟩ :=
    master_unitary_v1_escape_bound B.hodd B.hperf B.P B.hα1 S₀ hS₀_ok
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_A
  have hz_mem : z ∈ B.P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz_p, dvd_trans (Nat.dvd_of_mem_primeFactors hz_A) ⟨_, by rw [mul_comm, hBA]⟩, (m_pos_oc B.P).ne'⟩
  have hz_notS₀ : z ∉ S₀ := fun h ↦
    hz_p.not_dvd_one (hcop_BA.gcd_eq_one ▸ Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun y ↦ y) h) _) (Nat.dvd_of_mem_primeFactors hz_A))
  have hx_yw : x = y₀ ∨ x = w := by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with hp | hq | hr1 | hr2 | ht' | hy' | hw'
    · exfalso; rw [hp] at hxz
      exact c2c_sat_contra_p B.P B.hα1 B.hq_mem B.he1 ⟨B.k, by rw [B.hk_eq, mul_comm]⟩
        hz_mem (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) hxz
    · exfalso; rw [hq] at hxz
      exact c2c_sat_contra_two B.P B.hα1 B.hq_mem B.he1 B.hr₁_mem B.hf₁1 ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
        B.hr₂_mem B.hf₂1 B.hq_r2 hz_mem (ne_of_lt B.hr₁_lt_r₂)
        (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) hxz
    · exfalso; rw [hr1] at hxz
      exact c2c_sat_contra_two B.P B.hα1 B.hr₁_mem B.hf₁1 hy₀_pf.1 hy₀_pf.2.2.1 hr1_y0
        hw_pf.1 hw_pf.2.2.2.1 hr1_w hz_mem hy₀_ne_w
        (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) hxz
    · exfalso; rw [hr2] at hxz
      exact c2c_sat_contra_h B.P B.hα1 B.hr₂_mem B.hf₂1 B.hr₂_h ht_val.1 ht_val.2.2.1 hr2_t
        hz_mem (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) hxz
    · exfalso; rw [ht'] at hxz
      exact c2c_sat_contra_h B.P B.hα1 ht_val.1 ht_val.2.2.1 ht_val.2.2.2.1 B.hr₁_mem B.hf₁1 ht_r1
        hz_mem (fun h ↦ hz_notS₀ (h ▸ by simp [S₀])) hxz
    · exact Or.inl hy'
    · exact Or.inr hw'
  have hesc_raw := (hbound x z hz_A hxz).1
  rw [hdB_eq, hdB_val] at hesc_raw
  have hesc : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (y₀ ^ 2 * w ^ 4 * x) <
      6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4 := by
    have hp_le : B.P.p ^ 2 ≤ B.P.p * (B.P.p + 1) := by nlinarith only [hPpos]
    calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (y₀ ^ 2 * w ^ 4 * x)
        = (B.P.p ^ 2 * (B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2)) ^ 2 * x := by ring
      _ ≤ (B.P.p * (B.P.p + 1) * (B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2)) ^ 2 * x :=
          Nat.mul_le_mul_right x (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp_le) 2)
      _ < 6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4 := hesc_raw
  have huni_r15 : 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 15 * B.r₂ ^ 4 * t ^ 4 <
      (3 ^ 7 * 36) * n ^ 4 * (B.P.m / radical B.P.m) ^ 8 := by
    have he2 := Nat.pow_lt_pow_left hesc (by decide : 2 ≠ 0)
    have h7 : 128 * B.r₁ ^ 7 < 3 ^ 7 * (y₀ ^ 2 * w ^ 4 * x) ^ 2 := by
      rcases hx_yw with hxy | hxw
      · rw [hxy]
        have hy3 := Nat.pow_lt_pow_left h2r1_3y0 (by decide : 3 ≠ 0)
        have hw4 := Nat.pow_lt_pow_left h2r1_3w (by decide : 4 ≠ 0)
        calc 128 * B.r₁ ^ 7 = (2 * B.r₁) ^ 3 * (2 * B.r₁) ^ 4 := by ring
          _ < (3 * y₀ ^ 2) ^ 3 * (3 * w ^ 2) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt hy3 hw4
          _ = 3 ^ 7 * (y₀ ^ 2 * w ^ 4 * y₀) ^ 2 := by ring
      · rw [hxw]
        have hy2 := Nat.pow_lt_pow_left h2r1_3y0 (by decide : 2 ≠ 0)
        have hw5 := Nat.pow_lt_pow_left h2r1_3w (by decide : 5 ≠ 0)
        calc 128 * B.r₁ ^ 7 = (2 * B.r₁) ^ 2 * (2 * B.r₁) ^ 5 := by ring
          _ < (3 * y₀ ^ 2) ^ 2 * (3 * w ^ 2) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt hy2 hw5
          _ = 3 ^ 7 * (y₀ ^ 2 * w ^ 4 * w) ^ 2 := by ring
    calc 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 15 * B.r₂ ^ 4 * t ^ 4
        = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 4 * t ^ 4) * (128 * B.r₁ ^ 7) := by ring
      _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 4 * t ^ 4) * (3 ^ 7 * (y₀ ^ 2 * w ^ 4 * x) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left h7 (by positivity)
      _ = 3 ^ 7 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * (y₀ ^ 2 * w ^ 4 * x)) ^ 2 := by ring
      _ < 3 ^ 7 * (6 * n ^ 2 * (B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left he2 (by decide)
      _ = (3 ^ 7 * 36) * n ^ 4 * (B.P.m / radical B.P.m) ^ 8 := by ring
  have hfinal : (128 ^ 4 * 2 ^ 30 * 5329 ^ 39) * B.P.p ^ 83 <
      ((3 ^ 7 * 36) ^ 4 * 3 ^ 30 * 286 ^ 6 * 2 ^ 16 * 1801 ^ 39) * n ^ 16 *
        (B.P.m / radical B.P.m) ^ 32 := by
    have hu4 := Nat.pow_lt_pow_left huni_r15 (by decide : 4 ≠ 0)
    have hqt30 := Nat.pow_lt_pow_left h2qt (by decide : 30 ≠ 0)
    have hR6 := Nat.pow_lt_pow_left hRes6 (by decide : 6 ≠ 0)
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 16 ≠ 0)
    have hq39 := Nat.pow_le_pow_left B.hp_q2 39
    have ht4 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t htpos
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) ?_
    calc (128 ^ 4 * 2 ^ 30 * 5329 ^ 39) * B.P.p ^ 83 * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42)
        = (128 ^ 4 * 2 ^ 30 * B.P.p ^ 32 * B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            ((B.P.p ^ 2) ^ 6 * (5329 * B.P.p) ^ 39) := by ring
      _ < (128 ^ 4 * 2 ^ 30 * B.P.p ^ 32 * B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            ((286 * t ^ 7) ^ 6 * (1801 * B.q ^ 2) ^ 39) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le' hR6 hq39 (by positivity)) (by positivity)
      _ ≤ (128 ^ 4 * 2 ^ 30 * B.P.p ^ 32 * B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42 *
            ((286 * t ^ 7) ^ 6 * (1801 * B.q ^ 2) ^ 39)) * t ^ 4 := Nat.le_mul_of_pos_right _ ht4
      _ = 286 ^ 6 * 1801 ^ 39 * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            (128 ^ 4 * B.P.p ^ 32 * B.q ^ 32 * t ^ 16) *
            ((2 * B.q * t) ^ 30 * B.q ^ 16) := by ring
      _ < 286 ^ 6 * 1801 ^ 39 * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            (128 ^ 4 * B.P.p ^ 32 * B.q ^ 32 * t ^ 16) *
            ((3 * B.r₁ ^ 2) ^ 30 * (2 * B.r₂) ^ 16) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hqt30 h2r2) (by positivity)
      _ = (3 ^ 30 * 286 ^ 6 * 2 ^ 16 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            (128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 15 * B.r₂ ^ 4 * t ^ 4) ^ 4 := by ring
      _ < (3 ^ 30 * 286 ^ 6 * 2 ^ 16 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) *
            ((3 ^ 7 * 36) * n ^ 4 * (B.P.m / radical B.P.m) ^ 8) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left hu4 (by positivity)
      _ = ((3 ^ 7 * 36) ^ 4 * 3 ^ 30 * 286 ^ 6 * 2 ^ 16 * 1801 ^ 39) * n ^ 16 *
            (B.P.m / radical B.P.m) ^ 32 * (B.q ^ 78 * B.r₁ ^ 60 * B.r₂ ^ 16 * t ^ 42) := by ring
  exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 83) (b := 16) (k := 32)
    (by decide) (by decide) (by norm_num) hfinal

/-- **[Complete Closure of Exit 4 (`t ∣ r₁^2 + r₁ + 1`) on `|L| = 2`, Non-`S3` — `43/72`]**:
Uses `c2_resultant_Res6` (`p^2 < 286 * t^7`) — zero `Tw` split needed! -/
theorem c2c_close_len2_exit4_nonS3_37_62 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have ht5 : 5 ≤ t := by have h2 := ht_p.two_le; have hmod := Nat.odd_iff.mp ht_odd; have := ht_val.2.1; omega
  obtain ⟨c₀, hc₀_raw⟩ := hr2_t
  have hc₀_eq : t ^ 2 + t + 1 = c₀ * B.r₂ := by rw [hc₀_raw, mul_comm]
  have hc₀1 : 1 ≤ c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hc₀_eq; omega
  have ht_p1 : t ∣ B.P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right ht_val.2.2.2.1 2
  have hRes6 : B.P.p ^ 2 < 286 * t ^ 7 :=
    c2_resultant_Res6 B.hq_p (by have := B.hq73; omega) ht5 B.hr₁_lt_r₂ B.hk3 hc₀1
      B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 ht_r1 hc₀_eq ht_p1
  have hcop_qt : Nat.Coprime B.q t :=
    (Nat.coprime_primes B.hq_p ht_p).mpr fun h ↦ B.hq_nh (h ▸ ht_val.2.2.2.1)
  have h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2 := by
    have hd := hcop_qt.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ ht_r1
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    linarith
  have h2qt_r2 : 2 * B.q * t < 3 * B.r₂ ^ 2 :=
    lt_of_lt_of_le h2qt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (le_of_lt B.hr₁_lt_r₂) 2))
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1 :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
      (by simpa only [mul_assoc] using hh_le)
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t < 2 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)))
      (by simpa only [mul_assoc] using hn_main)
  have h8qt : 8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5 < 108 * n ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hn_base (by decide : 2 ≠ 0)
    have h1 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
    calc 8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5 = B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((2 * B.q * t) ^ 2 * (2 * B.q * t)) := by ring
      _ < B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((3 * B.r₁ ^ 2) ^ 2 * (3 * B.r₂ ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2qt_r2) (by positivity)
      _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) ^ 2 := by ring
      _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 108 * n ^ 2 := by ring
  -- `S7` closer: `p^15 < C * p^14` ⇒ `p ≤ 10^11`
  have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
    have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
    have h2r2tv : 2 * B.r₂ * t * D.v₁ ^ 2 ≤ B.P.p + 1 := by
      have : 2 * B.r₂ * t * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ D.hs_pos)
      linarith
    have hr1r2t : B.r₁ * B.r₂ * t < B.P.p + 1 := by
      have : B.r₁ * B.r₂ * t < 2 * B.r₂ * t * D.v₁ ^ 2 := by
        calc B.r₁ * B.r₂ * t < (2 * D.v₁ ^ 2) * (B.r₂ * t) := by
              rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hr1_lt (by positivity)
          _ = 2 * B.r₂ * t * D.v₁ ^ 2 := by ring
      omega
    have h4q2 : 4 * B.q ^ 2 * t ^ 4 < 9 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hr1r2t (by decide : 2 ≠ 0)
      calc 4 * B.q ^ 2 * t ^ 4 = t ^ 2 * ((2 * B.q * t) * (2 * B.q * t)) := by ring
        _ < t ^ 2 * ((3 * B.r₁ ^ 2) * (3 * B.r₂ ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2qt h2qt_r2) (by positivity)
        _ = 9 * (B.r₁ * B.r₂ * t) ^ 2 := by ring
        _ < 9 * (B.P.p + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
    have hp15 : ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p ^ 15 < ((9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14) * B.P.p ^ 14 := by
      have h7 := Nat.pow_lt_pow_left h4q2 (by decide : 7 ≠ 0)
      have hR4 := Nat.pow_lt_pow_left hRes6 (by decide : 4 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have h14 := Nat.pow_le_pow_left B.hp1_le 14
      calc ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p ^ 15
          = (4 ^ 7 * 224 ^ 14) * ((5329 * B.P.p) ^ 7 * (B.P.p ^ 2) ^ 4) := by ring
        _ < (4 ^ 7 * 224 ^ 14) * ((1801 * B.q ^ 2) ^ 7 * (286 * t ^ 7) ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq7 hR4 (by positivity)) (by decide)
        _ = 1801 ^ 7 * 286 ^ 4 * 224 ^ 14 * (4 * B.q ^ 2 * t ^ 4) ^ 7 := by ring
        _ < 1801 ^ 7 * 286 ^ 4 * 224 ^ 14 * (9 * (B.P.p + 1) ^ 2) ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = (9 * 1801) ^ 7 * 286 ^ 4 * (224 * (B.P.p + 1)) ^ 14 := by ring
        _ ≤ (9 * 1801) ^ 7 * 286 ^ 4 * (225 * B.P.p) ^ 14 := Nat.mul_le_mul_left _ h14
        _ = ((9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14) * B.P.p ^ 14 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p < (9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 14) ?_
        simpa only [show B.P.p * B.P.p ^ 14 = B.P.p ^ 15 by ring, mul_assoc] using hp15
      have hcoef : (9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14 ≤ ((4 * 5329) ^ 7 * 224 ^ 14) * 10 ^ 10 := by norm_num
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
  · -- `S1`: `2 * 5329^2 * p^2 * t < 3 * 5403^2 * q^3` ⇒ `(a = 32, b = 6)`
    have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp2t_q3 : (2 * 5329 ^ 2) * B.P.p ^ 2 * t < (3 * 5403 ^ 2) * B.q ^ 3 := by
      have hmul : ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) * (B.q * B.r₁ ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by
        have hr1p : (5329 * (B.r₁ * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k)) hq_kp) 2
        calc ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) * (B.q * B.r₁ ^ 2)
            = (5329 * (B.r₁ * B.P.p)) ^ 2 * (2 * B.q * t) := by ring
          _ < (5403 * B.q ^ 2) ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_le_of_lt hr1p h2qt (by positivity)
          _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (512 * 5 * (2 * 5329 ^ 2) ^ 7) * B.P.p ^ 32 <
        (108 ^ 3 * (3 * 5403 ^ 2) ^ 7 * 286 ^ 3) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left h8qt (by decide : 3 ≠ 0)
      have h7 := Nat.pow_lt_pow_left hp2t_q3 (by decide : 7 ≠ 0)
      have hR3 := Nat.pow_lt_pow_left hRes6 (by decide : 3 ≠ 0)
      calc (512 * 5 * (2 * 5329 ^ 2) ^ 7) * B.P.p ^ 32
          = 512 * B.P.p ^ 12 * (5 * (B.P.p ^ 2) ^ 3) * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 7 := by ring
        _ < 512 * B.P.p ^ 12 * (t * (286 * t ^ 7) ^ 3) * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 7 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt ht5 hR3 (by positivity)) (by positivity))
              (by positivity)
        _ = 512 * 286 ^ 3 * B.P.p ^ 12 * t ^ 15 * ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) ^ 7 := by ring
        _ < 512 * 286 ^ 3 * B.P.p ^ 12 * t ^ 15 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 7 :=
            Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = (3 * 5403 ^ 2) ^ 7 * 286 ^ 3 * (8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5) ^ 3 := by ring
        _ < (3 * 5403 ^ 2) ^ 7 * 286 ^ 3 * (108 * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (108 ^ 3 * (3 * 5403 ^ 2) ^ 7 * 286 ^ 3) * n ^ 6 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (by decide) (by norm_num) hfinal
  · -- `S2`: `1944 * q * t < K^8` ⇒ `(a = 73, b = 14, k = 112)`
    have hK4_r1 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
    have hK8_qt : 1944 * B.q * t < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_r1 (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.q * t) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.q * t) = 54 ^ 2 * (2 * B.q * t) := by ring
          _ < 54 ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by decide)
          _ = 3 * (54 * B.r₁) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hfinal : (8 ^ 7 * 1944 ^ 14 * 73 * 5329 ^ 31) * B.P.p ^ 73 <
        (108 ^ 7 * 286 ^ 7 * 1801 ^ 31) * n ^ 14 * (B.P.m / radical B.P.m) ^ 112 := by
      have h7 := Nat.pow_lt_pow_left h8qt (by decide : 7 ≠ 0)
      have hK14 := Nat.pow_lt_pow_left hK8_qt (by decide : 14 ≠ 0)
      have hR7 := Nat.pow_lt_pow_left hRes6 (by decide : 7 ≠ 0)
      have hq31 := Nat.pow_le_pow_left B.hp_q2 31
      calc (8 ^ 7 * 1944 ^ 14 * 73 * 5329 ^ 31) * B.P.p ^ 73
          = (8 ^ 7 * 1944 ^ 14 * B.P.p ^ 28) * ((73 * (5329 * B.P.p) ^ 31) * (B.P.p ^ 2) ^ 7) := by ring
        _ < (8 ^ 7 * 1944 ^ 14 * B.P.p ^ 28) * ((B.q * (1801 * B.q ^ 2) ^ 31) * (286 * t ^ 7) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul B.hq73 hq31) hR7 (by positivity)) (by positivity)
        _ = 286 ^ 7 * 1801 ^ 31 * ((8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5) ^ 7 * (1944 * B.q * t) ^ 14) := by ring
        _ < 286 ^ 7 * 1801 ^ 31 * ((108 * n ^ 2) ^ 7 * ((B.P.m / radical B.P.m) ^ 8) ^ 14) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 hK14) (by positivity)
        _ = (108 ^ 7 * 286 ^ 7 * 1801 ^ 31) * n ^ 14 * (B.P.m / radical B.P.m) ^ 112 := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 73) (b := 14) (k := 112)
      (by decide) (by decide) (by norm_num) hfinal
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · -- `S4_sq`: `EXFALSO` (`8 * 73 * 5329 * 224 ≥ 9 * 7204 * 225`)
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4sq
    have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
      have hd := (hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS4sq ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      linarith
    have h4qr2_9t : 4 * B.q * B.r₂ < 9 * t := by
      have hmul : (4 * B.q * B.r₂) * t < (9 * t) * t := by
        calc (4 * B.q * B.r₂) * t = 2 * B.r₂ * (2 * B.q * t) := by ring
          _ < 2 * B.r₂ * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by positivity)
          _ = 3 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 3 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by decide)
          _ = (9 * t) * t := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hcontra : (8 * 73 * 5329 * 224) * B.P.p < (9 * 7204 * 225) * B.P.p := by
      calc (8 * 73 * 5329 * 224) * B.P.p ≤ (8 * B.q * 224) * (5329 * B.P.p) := by
            have := Nat.mul_le_mul_right (5329 * B.P.p) (Nat.mul_le_mul_right 224 (Nat.mul_le_mul_left 8 B.hq73))
            linarith
        _ < (8 * B.q * 224) * (7204 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left B.hp_r22 (by positivity)
        _ = 7204 * 224 * (2 * B.r₂) * (4 * B.q * B.r₂) := by ring
        _ < 7204 * 224 * (2 * B.r₂) * (9 * t) := Nat.mul_lt_mul_of_pos_left h4qr2_9t (by positivity)
        _ = 9 * 7204 * 224 * (2 * B.r₂ * t) := by ring
        _ ≤ 9 * 7204 * 224 * (B.P.p + 1) := Nat.mul_le_mul_left _ h2r2t_le
        _ = 9 * 7204 * (224 * (B.P.p + 1)) := by ring
        _ ≤ 9 * 7204 * (225 * B.P.p) := Nat.mul_le_mul_left _ B.hp1_le
        _ = (9 * 7204 * 225) * B.P.p := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  · -- `S5_sq`: `(a = 21, b = 4)`
    have hr1sq_w : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
    have hn_s5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t < 4 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t
          = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * B.r₁ ^ 2 := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1sq_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem :=
            Nat.le_mul_of_pos_right _ D.hs_pos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
    have h2_97 : 2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7 < 243 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_s5 (by decide : 2 ≠ 0)
      have h4 := Nat.pow_lt_pow_left h2qt (by decide : 4 ≠ 0)
      have hmul : 16 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7) < 16 * (243 * n ^ 2) := by
        calc 16 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7)
            = B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((2 * B.q * t) ^ 4 * (2 * B.q * t)) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((3 * B.r₁ ^ 2) ^ 4 * (3 * B.r₂ ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4 h2qt_r2) (by positivity)
          _ = 243 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t) ^ 2 := by ring
          _ < 243 * (4 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 16 * (243 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (4 * 5329 ^ 9) * B.P.p ^ 21 < (243 ^ 2 * 286 ^ 2 * 1801 ^ 9) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2_97 (by decide : 2 ≠ 0)
      have hR2 := Nat.pow_lt_pow_left hRes6 (by decide : 2 ≠ 0)
      have hq9 := Nat.pow_le_pow_left B.hp_q2 9
      calc (4 * 5329 ^ 9) * B.P.p ^ 21 = (4 * B.P.p ^ 8) * ((5329 * B.P.p) ^ 9 * (B.P.p ^ 2) ^ 2) := by ring
        _ < (4 * B.P.p ^ 8) * ((1801 * B.q ^ 2) ^ 9 * (286 * t ^ 7) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq9 hR2 (by positivity)) (by positivity)
        _ = 286 ^ 2 * 1801 ^ 9 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7) ^ 2 := by ring
        _ < 286 ^ 2 * 1801 ^ 9 * (243 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (243 ^ 2 * 286 ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `S6_sq`: `p^33 < C * p^28` ⇒ `p ≤ 10^11`
    have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
    have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
    have h4qr2 : 4 * B.q * B.r₂ ^ 2 * t ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_le_pow_left h2r2ts 2
      have hmul : 2 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) < 2 * (3 * (B.P.p + 1) ^ 2) := by
        calc 2 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) = 4 * B.r₂ ^ 2 * t ^ 2 * (2 * B.q * t) := by ring
          _ < 4 * B.r₂ ^ 2 * t ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by positivity)
          _ = 12 * B.r₂ ^ 2 * t ^ 2 * B.r₁ ^ 2 := by ring
          _ < 12 * B.r₂ ^ 2 * t ^ 2 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
          _ = 6 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
          _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
          _ = 2 * (3 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp33 : ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 33 <
        ((9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28) * B.P.p ^ 28 := by
      have h14 := Nat.pow_lt_pow_left h4qr2 (by decide : 14 ≠ 0)
      have hR6 := Nat.pow_lt_pow_left hRes6 (by decide : 6 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have hr14 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 14 ≠ 0)
      have h28 := Nat.pow_le_pow_left B.hp1_le 28
      calc ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 33
          = (16 ^ 7 * 224 ^ 28) * (((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 14) * (B.P.p ^ 2) ^ 6) := by ring
        _ < (16 ^ 7 * 224 ^ 28) * (((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 14) * (286 * t ^ 7) ^ 6) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_le_of_lt hq7 hr14 (by positivity)) hR6) (by decide)
        _ = (1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 224 ^ 28 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) ^ 14 := by ring
        _ < (1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 224 ^ 28 * (3 * (B.P.p + 1) ^ 2) ^ 14 :=
            Nat.mul_lt_mul_of_pos_left h14 (by positivity)
        _ = (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * (224 * (B.P.p + 1)) ^ 28 := by ring
        _ ≤ (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * (225 * B.P.p) ^ 28 := Nat.mul_le_mul_left _ h28
        _ = ((9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28) * B.P.p ^ 28 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 5 < (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 28) ?_
        simpa only [show B.P.p ^ 5 * B.P.p ^ 28 = B.P.p ^ 33 by ring, mul_assoc] using hp33
      have hcoef : (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28 ≤ ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * (10 ^ 10) ^ 5 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · -- `S4 + S5`: `2 * p^4 * q^4 * r₁^7 * r₂^3 < 27 * n^2` ⇒ `(a = 41, b = 8)`
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4
    have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
      have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      linarith
    have h2r1_3w : 2 * B.r₁ < 3 * D.w_rem ^ 2 := by
      have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
      have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
        have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
        have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
        have hf1 : D.w_rem.factorization x = 1 := by omega
        rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
        exact sigma_one_prime_sq_c2c hxp
      rw [hσw_eq] at hS5
      obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
      have hw_p := Nat.prime_of_mem_primeFactors hw_mem
      have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hw_pf w hw_mem).1
      have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
        (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le 2))
    have h2_73 : 2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3 < 27 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) < 4 * (27 * n ^ 2) := by
        calc 4 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁) ^ 2) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 hw2) (by positivity)
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.w_rem ^ 2) ^ 2) * D.s_rem ^ 2 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 2)
          _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
          _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 4 * (27 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Core 8: `2 * r₁^2 < 3 * t^2` (from `2*r₁*r₂ < 3*t^2` & `r₁ < r₂`) + `2*q*t < 3*r₁^2` ⇒ `8 * q^2 < 27 * r₁^2` (`a = 22, b = 4`)!
    have h8q2_27r12 : 8 * B.q ^ 2 < 27 * B.r₁ ^ 2 := by
      have h2r12 : 2 * B.r₁ ^ 2 < 3 * t ^ 2 := by
        calc 2 * B.r₁ ^ 2 = 2 * B.r₁ * B.r₁ := by ring
          _ < 2 * B.r₁ * B.r₂ := Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ (by positivity)
          _ < 3 * t ^ 2 := h2r1r2
      have hsq := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 2) ?_
      calc 8 * B.q ^ 2 * B.r₁ ^ 2 = 4 * B.q ^ 2 * (2 * B.r₁ ^ 2) := by ring
        _ < 4 * B.q ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12 (by positivity)
        _ = 3 * (2 * B.q * t) ^ 2 := by ring
        _ < 3 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₁ ^ 2 * B.r₁ ^ 2 := by ring
    have hfinal : (4 * 8 ^ 7 * 5329 ^ 14) * B.P.p ^ 22 < (729 * 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2_73 (by decide : 2 ≠ 0)
      have h7 := Nat.pow_lt_pow_left h8q2_27r12 (by decide : 7 ≠ 0)
      have hq11 := Nat.pow_le_pow_left B.hp_q2 11
      have hr3 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 14) ?_
      calc (4 * 8 ^ 7 * 5329 ^ 14) * B.P.p ^ 22 * B.q ^ 14
          = (4 * 8 ^ 7 * B.P.p ^ 8 * B.q ^ 14) * ((5329 * B.P.p) ^ 11 * (5329 * B.P.p) ^ 3) := by ring
        _ < (4 * 8 ^ 7 * B.P.p ^ 8 * B.q ^ 14) * ((1801 * B.q ^ 2) ^ 11 * (7204 * B.r₂ ^ 2) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq11 hr3 (by positivity)) (by positivity)
        _ = 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (4 * B.P.p ^ 8 * B.q ^ 8 * B.r₂ ^ 6) * (8 * B.q ^ 2) ^ 7 := by ring
        _ < 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (4 * B.P.p ^ 8 * B.q ^ 8 * B.r₂ ^ 6) * (27 * B.r₁ ^ 2) ^ 7 :=
            Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) ^ 2 := by ring
        _ < 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (27 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (729 * 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3) * n ^ 4 * B.q ^ 14 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 22) (b := 4) (by decide) (by norm_num) hfinal
  · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4
    exact c2c_len2_exit4_S4S6 B D ht_p ht_odd hc₀_eq hRes6 h2qt hh_le hS4 hS6
  · exact close_S7 hS7
  · exact c2c_len2_exit4_S5S6 B hM D ht_val ht_p ⟨c₀, by rw [hc₀_eq, mul_comm]⟩ ht_r1 hRes6 h2qt hS5 hS6
  · exact close_S7 hS7
  · exact close_S7 hS7

/-- Legacy `49/82` wrapper for Exit 4 on `|L| = 2`, Non-`S3`. -/
theorem c2c_close_len2_exit4_nonS3_43_72 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2 (c2c_close_len2_exit4_nonS3_37_62 B hM D hr2_t ht_r1 hnotS3)

theorem c2c_close_len2_exit4_nonS3_49_82 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len2_exit4_nonS3_43_72 B hM D hr2_t ht_r1 hnotS3)

/-! #### Shared Exit-5 Helpers (Reusable across both `|L| = 1` and `|L| = 2`) -/

private theorem dvd_w_rem_of_exit5 {n u : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2)) :
    u ∣ D.w_rem := by
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_m : u ∣ B.P.m := Nat.dvd_of_mem_primeFactors hu_mem
  rw [D.hm_eq] at hu_m
  have hcop_q : Nat.Coprime u B.q := (Nat.coprime_primes hu_p B.hq_p).mpr hu_neq
  have hcop_r1 : Nat.Coprime u B.r₁ := (Nat.coprime_primes hu_p B.hr₁_p).mpr hu_ner1
  have hcop_L : Nat.Coprime u L.prod := by
    have : ∀ M : List ℕ, (∀ x ∈ M, x.Prime ∧ x ∣ B.P.s * B.P.v ^ 2) → Nat.Coprime u M.prod := by
      intro M hMp; induction M with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons]
        have ha := hMp a (List.mem_cons_self ..)
        exact ((Nat.coprime_primes hu_p ha.1).mpr (fun h ↦ hu_nh (h ▸ ha.2))).mul_right
          (ih fun x hx ↦ hMp x (List.mem_cons_of_mem _ hx))
    exact this L fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1, (hM.hval x hx).2.2.2.1⟩
  have hcop_s : Nat.Coprime u D.s_rem := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.s_rem.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hs_pos.ne'⟩
    exact hu_nh (D.hs_pf u hmem).2.2.2.1
  have hcop_v : Nat.Coprime u D.v₁ := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.v₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hv_pos.ne'⟩
    exact hu_nh (dvd_trans (dvd_pow_self u (by decide)) (D.hv_pf u hmem).2.2)
  have hcop_m2 : Nat.Coprime u D.m₂ := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hm₂_pos.ne'⟩
    have := (D.hm₂_pf u hmem).2.1; omega
  have h1 : u ∣ (B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.m₂) * D.w_rem := by
    simpa only [show (B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.m₂) * D.w_rem =
      B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.w_rem * D.m₂ by ring] using hu_m
  exact (((((hcop_q.mul_right hcop_r1).mul_right hcop_L).mul_right hcop_s).mul_right hcop_v).mul_right hcop_m2).dvd_of_dvd_mul_left h1

private theorem c2c_e5_close_S1 {n : ℕ} (B : C2CBase n)
    (hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n) (hS1 : B.r₁ ∣ B.k) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
  have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
  have hp2_q3 : (2 * 5329 ^ 2) * B.P.p ^ 2 < (3 * 5403 ^ 2) * B.q ^ 3 := by
    have hmul : ((2 * 5329 ^ 2) * B.P.p ^ 2) * (B.q * B.r₁ ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by
      have hr1p : (5329 * (B.r₁ * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k)) hq_kp) 2
      calc ((2 * 5329 ^ 2) * B.P.p ^ 2) * (B.q * B.r₁ ^ 2) = (5329 * (B.r₁ * B.P.p)) ^ 2 * (2 * B.q) := by ring
        _ < (5403 * B.q ^ 2) ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_le_of_lt hr1p h2q_3r12 (by positivity)
        _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp2q5 : B.P.p ^ 2 * B.q ^ 5 < 27 * n := by
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 2 ≠ 0)
    have hmul : 4 * (B.P.p ^ 2 * B.q ^ 5) < 4 * (27 * n) := by
      calc 4 * (B.P.p ^ 2 * B.q ^ 5) = 2 * B.P.p ^ 2 * B.q ^ 2 * ((2 * B.q) * B.q ^ 2) := by ring
        _ < 2 * B.P.p ^ 2 * B.q ^ 2 * ((3 * B.r₁ ^ 2) * (2 * B.r₂) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_3r12 h2r2) (by positivity)
        _ = 12 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
        _ < 12 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
        _ = 4 * (27 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hfinal : (2 * 5329 ^ 2) ^ 5 * B.P.p ^ 16 < (27 ^ 3 * (3 * 5403 ^ 2) ^ 5) * n ^ 3 := by
    have h3 := Nat.pow_lt_pow_left hp2q5 (by decide : 3 ≠ 0)
    have h5 := Nat.pow_lt_pow_left hp2_q3 (by decide : 5 ≠ 0)
    calc (2 * 5329 ^ 2) ^ 5 * B.P.p ^ 16 = B.P.p ^ 6 * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 5 := by ring
      _ < B.P.p ^ 6 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 5 := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
      _ = (3 * 5403 ^ 2) ^ 5 * (B.P.p ^ 2 * B.q ^ 5) ^ 3 := by ring
      _ < (3 * 5403 ^ 2) ^ 5 * (27 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = (27 ^ 3 * (3 * 5403 ^ 2) ^ 5) * n ^ 3 := by ring
  exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_S2 {n : ℕ} (B : C2CBase n)
    (hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n)
    (hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hK8_q : 1944 * B.q < (B.P.m / radical B.P.m) ^ 8 := by
    have hsq := Nat.pow_lt_pow_left hK4_r1 (by decide : 2 ≠ 0)
    have h1 : 3 * (1944 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
      calc 3 * (1944 * B.q) = 54 ^ 2 * (2 * B.q) := by ring
        _ < 54 ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by decide)
        _ = 3 * (54 * B.r₁) ^ 2 := by ring
        _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have h4q3r2 : 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 < 27 * n := by
    calc 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) := by ring
      _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
      _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
      _ < 3 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
      _ = 27 * n := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- `Tw1`: `(a = 31, b = 6, k = 40)`
    have h16 : 16 * B.P.p ^ 4 * B.q ^ 11 < (729 * 2187) * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h4q3r2 (by decide : 2 ≠ 0)
      calc 16 * B.P.p ^ 4 * B.q ^ 11 = 16 * B.P.p ^ 4 * B.q ^ 6 * B.q ^ 5 := by ring
        _ < 16 * B.P.p ^ 4 * B.q ^ 6 * (2187 * B.r₂ ^ 4) := Nat.mul_lt_mul_of_pos_left htw1 (by positivity)
        _ = 2187 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) ^ 2 := by ring
        _ < 2187 * (27 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = (729 * 2187) * n ^ 2 := by ring
    have hfinal : (16 ^ 3 * 1944 ^ 5 * 5329 ^ 19) * B.P.p ^ 31 <
        ((729 * 2187) ^ 3 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 40 := by
      have h3 := Nat.pow_lt_pow_left h16 (by decide : 3 ≠ 0)
      have hK5 := Nat.pow_lt_pow_left hK8_q (by decide : 5 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      calc (16 ^ 3 * 1944 ^ 5 * 5329 ^ 19) * B.P.p ^ 31
          = 16 ^ 3 * 1944 ^ 5 * B.P.p ^ 12 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ 16 ^ 3 * 1944 ^ 5 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * ((16 * B.P.p ^ 4 * B.q ^ 11) ^ 3 * (1944 * B.q) ^ 5) := by ring
        _ < 1801 ^ 19 * (((729 * 2187) * n ^ 2) ^ 3 * ((B.P.m / radical B.P.m) ^ 8) ^ 5) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h3 hK5) (by positivity)
        _ = ((729 * 2187) ^ 3 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 40 := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (k := 40)
      (by decide) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 32, b = 6, k = 48)`
    have hfinal : (64 * 54 ^ 12 * 5329 ^ 20) * B.P.p ^ 32 <
        (9 ^ 6 * 4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 48 := by
      have h6 := Nat.pow_lt_pow_left hE5 (by decide : 6 ≠ 0)
      have hK12 := Nat.pow_lt_pow_left hK4_r1 (by decide : 12 ≠ 0)
      have htw8 := Nat.pow_le_pow_left htw2 8
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 20 ≠ 0)
      have hq20 := Nat.pow_le_pow_left B.hp_q2 20
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) ?_
      calc (64 * 54 ^ 12 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20)
          = 64 * 54 ^ 12 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20 * (5329 * B.P.p) ^ 20 := by ring
        _ ≤ 64 * 54 ^ 12 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20 * (1801 * B.q ^ 2) ^ 20 :=
            Nat.mul_le_mul_left _ hq20
        _ = 64 * 54 ^ 12 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              ((B.q * B.r₂) ^ 8 * B.q ^ 20) := by ring
        _ < 64 * 54 ^ 12 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              ((4 * B.r₁ ^ 3) ^ 8 * (2 * B.r₂) ^ 20) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw8 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) *
              ((2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) ^ 6 * (54 * B.r₁) ^ 12) := by ring
        _ < (4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) *
              ((9 * n) ^ 6 * ((B.P.m / radical B.P.m) ^ 4) ^ 12) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK12) (by positivity)
        _ = (9 ^ 6 * 4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 48 *
              (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 48)
      (by decide) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 11, b = 2, k = 16)`
    have h4p3q4 : 4 * B.P.p ^ 3 * B.q ^ 4 < (27 * 34) * n := by
      calc 4 * B.P.p ^ 3 * B.q ^ 4 = 4 * B.P.p ^ 2 * B.q ^ 3 * (B.P.p * B.q) := by ring
        _ ≤ 4 * B.P.p ^ 2 * B.q ^ 3 * (34 * B.r₂ ^ 2) := Nat.mul_le_mul_left _ htw3
        _ = 34 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) := by ring
        _ < 34 * (27 * n) := Nat.mul_lt_mul_of_pos_left h4q3r2 (by decide)
        _ = (27 * 34) * n := by ring
    have hfinal : (16 * 1944 ^ 2 * 5329 ^ 5) * B.P.p ^ 11 <
        ((27 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by
      have h2 := Nat.pow_lt_pow_left h4p3q4 (by decide : 2 ≠ 0)
      have hK2 := Nat.pow_lt_pow_left hK8_q (by decide : 2 ≠ 0)
      have hq5 := Nat.pow_le_pow_left B.hp_q2 5
      calc (16 * 1944 ^ 2 * 5329 ^ 5) * B.P.p ^ 11 = 16 * 1944 ^ 2 * B.P.p ^ 6 * (5329 * B.P.p) ^ 5 := by ring
        _ ≤ 16 * 1944 ^ 2 * B.P.p ^ 6 * (1801 * B.q ^ 2) ^ 5 := Nat.mul_le_mul_left _ hq5
        _ = 1801 ^ 5 * ((4 * B.P.p ^ 3 * B.q ^ 4) ^ 2 * (1944 * B.q) ^ 2) := by ring
        _ < 1801 ^ 5 * (((27 * 34) * n) ^ 2 * ((B.P.m / radical B.P.m) ^ 8) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK2) (by positivity)
        _ = ((27 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (k := 16)
      (by decide) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_S5sq {n : ℕ} (B : C2CBase n)
    (hS5sq : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have h4q4r2 : 4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2 < 54 * n := by
    have hsq := Nat.pow_lt_pow_left h2q_3r12 (by decide : 2 ≠ 0)
    calc 4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2 = B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) ^ 2 := by ring
      _ < B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) := by ring
      _ < 9 * (6 * n) := Nat.mul_lt_mul_of_pos_left hS5sq (by decide)
      _ = 54 * n := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- `Tw1`: `(a = 21, b = 4)`
    have hfinal : (256 * 5329 ^ 13) * B.P.p ^ 21 < ((54 ^ 2 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h4 := Nat.pow_lt_pow_left h4q4r2 (by decide : 4 ≠ 0)
      have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc (256 * 5329 ^ 13) * B.P.p ^ 21 = 256 * B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ 256 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (256 * B.P.p ^ 8 * B.q ^ 16) * (B.q ^ 5) ^ 2 := by ring
        _ < 1801 ^ 13 * (256 * B.P.p ^ 8 * B.q ^ 16) * (2187 * B.r₂ ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
        _ = 2187 ^ 2 * 1801 ^ 13 * (4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2) ^ 4 := by ring
        _ < 2187 ^ 2 * 1801 ^ 13 * (54 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = ((54 ^ 2 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 16, b = 3)`
    have hfinal : 5329 ^ 10 * B.P.p ^ 16 < (216 * 256 * 1024 * 1801 ^ 10) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hS5sq (by decide : 3 ≠ 0)
      have htw4 := Nat.pow_le_pow_left htw2 4
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 10 ≠ 0)
      have hq10 := Nat.pow_le_pow_left B.hp_q2 10
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) ?_
      calc 5329 ^ 10 * B.P.p ^ 16 * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10)
          = B.P.p ^ 6 * B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10 * (5329 * B.P.p) ^ 10 := by ring
        _ ≤ B.P.p ^ 6 * B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10 * (1801 * B.q ^ 2) ^ 10 := Nat.mul_le_mul_left _ hq10
        _ = 1801 ^ 10 * B.P.p ^ 6 * B.q ^ 26 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((B.q * B.r₂) ^ 4 * B.q ^ 10) := by ring
        _ < 1801 ^ 10 * B.P.p ^ 6 * B.q ^ 26 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((4 * B.r₁ ^ 3) ^ 4 * (2 * B.r₂) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h2r2 (by positivity)) (by positivity)
        _ = (256 * 1024 * 1801 ^ 10) * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) *
              (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) ^ 3 := by ring
        _ < (256 * 1024 * 1801 ^ 10) * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) * (6 * n) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (216 * 256 * 1024 * 1801 ^ 10) * n ^ 3 * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 11, b = 2)`
    have hfinal : (16 * 5329 ^ 5) * B.P.p ^ 11 < ((54 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 := by
      have h2 := Nat.pow_lt_pow_left h4q4r2 (by decide : 2 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw3 2
      have hq5 := Nat.pow_le_pow_left B.hp_q2 5
      calc (16 * 5329 ^ 5) * B.P.p ^ 11 = 16 * B.P.p ^ 6 * (5329 * B.P.p) ^ 5 := by ring
        _ ≤ 16 * B.P.p ^ 6 * (1801 * B.q ^ 2) ^ 5 := Nat.mul_le_mul_left _ hq5
        _ = 1801 ^ 5 * (16 * B.P.p ^ 4 * B.q ^ 8) * (B.P.p * B.q) ^ 2 := by ring
        _ ≤ 1801 ^ 5 * (16 * B.P.p ^ 4 * B.q ^ 8) * (34 * B.r₂ ^ 2) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = 34 ^ 2 * 1801 ^ 5 * (4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2) ^ 2 := by ring
        _ < 34 ^ 2 * 1801 ^ 5 * (54 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((54 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_r17 {n : ℕ} (B : C2CBase n)
    (hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  rcases B.htwin_sharp with ⟨_, htw1a⟩ | htw2 | htw3
  · -- Core 9: `Tw1` via sharp `Tw1A` (`q^2 ≤ 24 * r₁ * r₂`) ⇒ `(a = 21, b = 4)`!
    have hfinal : (8 * 73 * 5329 ^ 13) * B.P.p ^ 21 < (54 ^ 2 * 24 ^ 8 * 27 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left hr17 (by decide : 2 ≠ 0)
      have hta8 := Nat.pow_le_pow_left htw1a 8
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 27) ?_
      calc (8 * 73 * 5329 ^ 13) * B.P.p ^ 21 * B.q ^ 27
          = 8 * B.P.p ^ 8 * B.q ^ 27 * (73 * (5329 * B.P.p) ^ 13) := by ring
        _ ≤ 8 * B.P.p ^ 8 * B.q ^ 27 * (B.q * (1801 * B.q ^ 2) ^ 13) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq13)
        _ = 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * ((B.q ^ 2) ^ 8 * (2 * B.q) ^ 3) := by ring
        _ < 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * ((24 * B.r₁ * B.r₂) ^ 8 * (3 * B.r₁ ^ 2) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hta8 hq3 (by positivity)) (by positivity)
        _ = (24 ^ 8 * 27 * 1801 ^ 13) * B.q ^ 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 2 := by ring
        _ < (24 ^ 8 * 27 * 1801 ^ 13) * B.q ^ 27 * (54 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (54 ^ 2 * 24 ^ 8 * 27 * 1801 ^ 13) * n ^ 4 * B.q ^ 27 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 31, b = 6)`
    have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (54 ^ 3 * 4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hr17 (by decide : 3 ≠ 0)
      have htw7 := Nat.pow_le_pow_left htw2 7
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) ?_
      calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19)
          = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 * ((B.q * B.r₂) ^ 7 * B.q ^ 19) := by ring
        _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 * ((4 * B.r₁ ^ 3) ^ 7 * (2 * B.r₂) ^ 19) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw7 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) *
              (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 3 := by ring
        _ < (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) * (54 * n ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (54 ^ 3 * 4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 21, b = 4)`
    have h8_17 : (8 * 17) * B.P.p ^ 6 * B.q ^ 9 < (27 * 54 * 34 ^ 2) * n ^ 2 := by
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw3 2
      calc (8 * 17) * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (17 * (B.P.p * B.q) ^ 2) * (2 * B.q) ^ 3 := by ring
        _ ≤ B.P.p ^ 4 * B.q ^ 4 * (B.r₁ * (34 * B.r₂ ^ 2) ^ 2) * (2 * B.q) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw2'))
        _ < B.P.p ^ 4 * B.q ^ 4 * (B.r₁ * (34 * B.r₂ ^ 2) ^ 2) * (3 * B.r₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
        _ = 27 * 34 ^ 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) := by ring
        _ < 27 * 34 ^ 2 * (54 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr17 (by decide)
        _ = (27 * 54 * 34 ^ 2) * n ^ 2 := by ring
    have hfinal : ((8 * 17) ^ 2 * 5329 ^ 9) * B.P.p ^ 21 < ((27 * 54 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h8_17 (by decide : 2 ≠ 0)
      have hq9 := Nat.pow_le_pow_left B.hp_q2 9
      calc ((8 * 17) ^ 2 * 5329 ^ 9) * B.P.p ^ 21 = (8 * 17) ^ 2 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
        _ ≤ (8 * 17) ^ 2 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
        _ = 1801 ^ 9 * ((8 * 17) * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
        _ < 1801 ^ 9 * ((27 * 54 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((27 * 54 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal

/-- **[Complete Closure of Exit 5 (`t ∣ u^2 + u + 1`, `u ∤ h`) on `|L| = 2`, Non-`S3` — `43/72`]**: -/
theorem c2c_close_len2_exit5_nonS3_37_62 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd D.hw_pos hu_w
  have h2r2_3t2 : 2 * B.r₂ < 3 * t ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_t))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
  have h2t_3w2 : 2 * t < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ht_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have ht_σw : t ∣ σ 1 (D.w_rem ^ 2) := by
    have hσu : σ 1 (u ^ 2) ∣ σ 1 (D.w_rem ^ 2) := by
      have hw' : u * (D.w_rem / u) = D.w_rem := Nat.mul_div_cancel' hu_w
      have hcop : Nat.Coprime u (D.w_rem / u) := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
        have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw', hz]; ring⟩
        exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
      rw [← hw', mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)]
      exact dvd_mul_right _ _
    rw [sigma_one_prime_sq_c2c hu_p] at hσu
    exact dvd_trans ht_u hσu
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  -- Base Exit-5 inequality: `2 * p^2 * q^2 * r₁^2 * r₂^2 * s_rem < 9 * n`
  have hspos := D.hs_pos
  have hE5_s : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 9 * n := by
    have h1 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem < 6 * n := by
      calc 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * (2 * t) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2t_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 6 * n := by ring
    have hmul : 2 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (9 * n) := by
      calc 2 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * t ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
        _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem) := by ring
        _ < 3 * (6 * n) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 2 * (9 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ D.hs_pos) hE5_s
  have h8r23_sv : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left hh_le 2
    have hspos := D.hs_pos; have hvpos := D.hv_pos
    calc 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 = 4 * B.r₂ ^ 2 * D.s_rem ^ 2 * D.v₁ ^ 4 * (2 * B.r₂) := by ring
      _ < 4 * B.r₂ ^ 2 * D.s_rem ^ 2 * D.v₁ ^ 4 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
      _ = 3 * (2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
      _ ≤ 3 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
  have hcop_r1t : Nat.Coprime B.r₁ t := (Nat.coprime_primes B.hr₁_p ht_p).mpr fun h ↦ B.hr₁_nh (h ▸ ht_val.2.2.2.1)
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  -- Helper: `r₁ ∣ σ(w_rem^2)` ⇒ `p^2 * q^2 * r₁^3 * r₂^2 * s_rem < 6 * n`
  have mk_S5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2) → B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := fun hS5 ↦ by
    have hr1t_w : B.r₁ * t < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) (hcop_r1t.mul_dvd_of_dvd_of_dvd hS5 ht_σw)) D.hσw_lt
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) < 2 * (6 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * D.s_rem * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem) * (B.r₁ * t) := by ring
        _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1t_w (by positivity)
        _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (6 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- First kill `Tw3` immediately by `c2c_tw3_len_ge2_close_49_82`!
  rcases B.htwin with htw1 | htw2 | htw3
  · -- **`Tw1` (`q^5 < 5037 * r₂^4`)**: unified `16 * r₁ * r₂^3 < 9 * (p+1)^2` ⇒ `p ≤ 10^14` + `hE5` ⇒ `(a = 21, b = 4)`!
    have close_16r1r23 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 → (radical n) ^ 62 < n ^ 37 := fun h16 ↦ by
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h512 : 512 * B.q * B.r₂ ^ 6 < 243 * (B.P.p + 1) ^ 4 := by
        have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
        calc 512 * B.q * B.r₂ ^ 6 = 256 * B.r₂ ^ 6 * (2 * B.q) := by ring
          _ < 256 * B.r₂ ^ 6 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (16 * B.r₁ * B.r₂ ^ 3) ^ 2 := by ring
          _ < 3 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 243 * (B.P.p + 1) ^ 4 := by ring
      have hp17 : (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p ^ 17 <
          ((243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16) * B.P.p ^ 16 := by
        have h4 := Nat.pow_lt_pow_left h512 (by decide : 4 ≠ 0)
        have htw6 := Nat.pow_lt_pow_left htw1 (by decide : 6 ≠ 0)
        have hq17 := Nat.pow_le_pow_left B.hp_q2 17
        have h16p := Nat.pow_le_pow_left B.hp1_le 16
        calc (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p ^ 17 = 512 ^ 4 * 224 ^ 16 * (5329 * B.P.p) ^ 17 := by ring
          _ ≤ 512 ^ 4 * 224 ^ 16 * (1801 * B.q ^ 2) ^ 17 := Nat.mul_le_mul_left _ hq17
          _ = 1801 ^ 17 * 224 ^ 16 * (512 ^ 4 * B.q ^ 4) * (B.q ^ 5) ^ 6 := by ring
          _ < 1801 ^ 17 * 224 ^ 16 * (512 ^ 4 * B.q ^ 4) * (2187 * B.r₂ ^ 4) ^ 6 :=
              Nat.mul_lt_mul_of_pos_left htw6 (by positivity)
          _ = 2187 ^ 6 * 1801 ^ 17 * 224 ^ 16 * (512 * B.q * B.r₂ ^ 6) ^ 4 := by ring
          _ < 2187 ^ 6 * 1801 ^ 17 * 224 ^ 16 * (243 * (B.P.p + 1) ^ 4) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * (224 * (B.P.p + 1)) ^ 16 := by ring
          _ ≤ (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * (225 * B.P.p) ^ 16 := Nat.mul_le_mul_left _ h16p
          _ = ((243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16) * B.P.p ^ 16 := by ring
      have hp_le14 : B.P.p ≤ 10 ^ 14 := by
        have h1 : (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p < (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 16) ?_
          simpa only [show B.P.p * B.P.p ^ 16 = B.P.p ^ 17 by ring, mul_assoc] using hp17
        have hcoef : (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16 ≤ (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * 10 ^ 14 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      have h4q3r2 : 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 < 27 * n := by
        calc 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) := by ring
          _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
          _ < 3 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
          _ = 27 * n := by ring
      have hfinal : (256 * 5329 ^ 11) * B.P.p ^ 21 < ((729 * 2187) ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2) * n ^ 4 := by
        have h4 := Nat.pow_lt_pow_left h4q3r2 (by decide : 4 ≠ 0)
        have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
        have hq11 := Nat.pow_le_pow_left B.hp_q2 11
        have hp2 := Nat.pow_le_pow_left hp_le14 2
        calc (256 * 5329 ^ 11) * B.P.p ^ 21 = B.P.p ^ 2 * (256 * B.P.p ^ 8 * (5329 * B.P.p) ^ 11) := by ring
          _ ≤ (10 ^ 14) ^ 2 * (256 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 11) :=
              Nat.mul_le_mul hp2 (Nat.mul_le_mul_left _ hq11)
          _ = (10 ^ 14) ^ 2 * 1801 ^ 11 * (256 * B.P.p ^ 8 * B.q ^ 12) * (B.q ^ 5) ^ 2 := by ring
          _ < (10 ^ 14) ^ 2 * 1801 ^ 11 * (256 * B.P.p ^ 8 * B.q ^ 12) * (2187 * B.r₂ ^ 4) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
          _ = 2187 ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) ^ 4 := by ring
          _ < 2187 ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2 * (27 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = ((729 * 2187) ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2) * n ^ 4 := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
    have close_S4 : B.r₁ ∣ ([B.r₂, t].tail.map (fun x ↦ σ 1 (x ^ 2))).prod → (radical n) ^ 62 < n ^ 37 := fun hS4 ↦ by
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h2r2t : 2 * B.r₂ * t ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
          (by simpa only [mul_assoc] using hh_le)
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t 2
        calc 16 * B.r₁ * B.r₂ ^ 3 = 8 * B.r₂ ^ 2 * (2 * B.r₁ * B.r₂) := by ring
          _ < 8 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1r2 (by positivity)
          _ = 6 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      exact close_16r1r23 h16
    have close_S6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS6 ↦ by
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h8s : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 < 3 * (B.P.p + 1) ^ 2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 4)) h8r23_sv
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        calc 16 * B.r₁ * B.r₂ ^ 3 = 8 * B.r₂ ^ 3 * (2 * B.r₁) := by ring
          _ < 8 * B.r₂ ^ 3 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
          _ = 3 * (8 * B.r₂ ^ 3 * D.s_rem ^ 2) := by ring
          _ < 3 * (3 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h8s (by decide)
          _ = 9 * (B.P.p + 1) ^ 2 := by ring
      exact close_16r1r23 h16
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
      have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
      have h8v : 8 * B.r₂ ^ 3 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
        have h1 : 8 * B.r₂ ^ 3 * 1 * D.v₁ ^ 4 ≤ 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_pos D.hs_pos 2))
        linarith
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hr1_lt (by decide : 2 ≠ 0)
        calc 16 * B.r₁ * B.r₂ ^ 3 = 16 * (B.r₁ * B.r₂ ^ 3) := by ring
          _ ≤ 102 * (B.r₁ * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 6 * (17 * (B.r₁ * B.r₂ ^ 3)) := by ring
          _ ≤ 6 * (B.r₁ * (B.r₁ * B.r₂ ^ 3)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ B.hr1_17)
          _ = 6 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 6 * B.r₂ ^ 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 3 * (8 * B.r₂ ^ 3 * D.v₁ ^ 4) := by ring
          _ < 3 * (3 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h8v (by decide)
          _ = 9 * (B.P.p + 1) ^ 2 := by ring
      exact close_16r1r23 h16
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ | ⟨hS6, _⟩
    · exact c2c_e5_close_S1 B hE5 hS1
    · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
    · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
    · exact close_S4 (dvd_trans (dvd_pow_self _ (by decide)) hS4sq)
    · have hr12t : B.r₁ ^ 2 * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          ((hcop_r1t.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (2 * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ ^ 2 * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12t (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · exact close_S6 (dvd_trans (dvd_pow_self _ (by decide)) hS6sq)
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S6 hS6
  · -- **`Tw2` (`q * r₂ ≤ 4 * r₁^3`)**: unified `2 * r₁^2 * r₂^3 < 3 * (p+1)^2` ⇒ `p ≤ 10^11`, plus `S4+S5` → `c2c_e5_close_S5sq`!
    have close_2r12r23 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 → (radical n) ^ 62 < n ^ 37 := fun h2 ↦ by
      have hqr : B.q ^ 2 * B.r₂ ^ 11 < 54 * (B.P.p + 1) ^ 6 := by
        have h3 := Nat.pow_lt_pow_left h2 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 8 * B.r₁ ^ 6) ?_
        calc (8 * B.r₁ ^ 6) * (B.q ^ 2 * B.r₂ ^ 11) = 8 * B.r₁ ^ 6 * B.r₂ ^ 9 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 8 * B.r₁ ^ 6 * B.r₂ ^ 9 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 16 * B.r₁ ^ 6 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 3 := by ring
          _ < 16 * B.r₁ ^ 6 * (3 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (8 * B.r₁ ^ 6) * (54 * (B.P.p + 1) ^ 6) := by ring
      have hp13 : (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 < (54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
        have hsq := Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        calc (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 = 224 ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) := by ring
          _ < 224 ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by decide)
          _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (B.q ^ 2 * B.r₂ ^ 11) ^ 2 := by ring
          _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (54 * (B.P.p + 1) ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12 := by ring
          _ ≤ 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12 := Nat.mul_le_mul_left _ h12
          _ = (54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 13 * 224 ^ 12) * B.P.p < 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
        have hcoef : 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤ (5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun hS7 ↦ by
      have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
      have h8v : 8 * B.r₂ ^ 3 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
        have h1 : 8 * B.r₂ ^ 3 * 1 * D.v₁ ^ 4 ≤ 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_pos D.hs_pos 2))
        linarith
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hr1_lt (by decide : 2 ≠ 0)
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 2 * B.r₂ ^ 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 8 * B.r₂ ^ 3 * D.v₁ ^ 4 := by ring
          _ < 3 * (B.P.p + 1) ^ 2 := h8v
      exact close_2r12r23 h2
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · exact c2c_e5_close_S1 B hE5 hS1
    · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
    · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
    · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4sq
      have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
        have hd := (hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS4sq hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h2r2t : 2 * B.r₂ * t ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
          (by simpa only [mul_assoc] using hh_le)
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t 2
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ ≤ 8 * (B.r₁ ^ 2 * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 4 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by positivity)
          _ = 3 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 3 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
      exact close_2r12r23 h2
    · have hr12t : B.r₁ ^ 2 * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          ((hcop_r1t.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (2 * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ ^ 2 * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12t (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
      have h8s : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 < 3 * (B.P.p + 1) ^ 2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 4)) h8r23_sv
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ ≤ 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 4 * B.r₂ ^ 3 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
          _ = 8 * B.r₂ ^ 3 * D.s_rem ^ 2 := by ring
          _ < 3 * (B.P.p + 1) ^ 2 := h8s
      exact close_2r12r23 h2
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · -- `S4 + S5`: `p^2 * q^2 * r₁^4 * r₂^2 < 6 * n` ⇒ `c2c_e5_close_S5sq`!
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have hr1t_w : B.r₁ * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          (hcop_r1t.mul_dvd_of_dvd_of_dvd hS5 ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * (2 * B.r₁ * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1r2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hr1t_w (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem :=
                Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · -- `S4 + S6`: `16 * r₁^2 * r₂^3 < 9 * (p+1)^2` ⇒ `2 * r₁^2 * r₂^3 < 3 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2ts 2
        have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
          calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
            _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 h2r1_3s) (by positivity)
            _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
            _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
        refine Nat.lt_of_mul_lt_mul_left (a := 8) ?_
        calc 8 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) = 16 * B.r₁ ^ 2 * B.r₂ ^ 3 := by ring
          _ < 9 * (B.P.p + 1) ^ 2 := h16
          _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * (3 * (B.P.p + 1) ^ 2) := by ring
      exact close_2r12r23 h2
    · exact close_S7 hS7
    · -- `S5 + S6`: `p^4 * q^4 * r₁^7 * r₂^4 < 54 * n^2` ⇒ `c2c_e5_close_r17`!
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have hS5' := mk_S5 hS5
      have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (2 * B.r₁) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (3 * D.s_rem ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
            _ < 3 * (6 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 2 * (54 * n ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_r17 B hr17
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_37_62 B hM (by simp) htw3

/-- Legacy `49/82` wrapper for Exit 5 on `|L| = 2`, Non-`S3`. -/
theorem c2c_close_len2_exit5_nonS3_43_72 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2
    (c2c_close_len2_exit5_nonS3_37_62 B hM D hr2_t hu_mem hu_e1 hu_neq hu_ner1 hu_nh ht_u hnotS3)

theorem c2c_close_len2_exit5_nonS3_49_82 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2
    (c2c_close_len2_exit5_nonS3_43_72 B hM D hr2_t hu_mem hu_e1 hu_neq hu_ner1 hu_nh ht_u hnotS3)

/-! #### Exit 5 on `|L| = 1` (Non-`S3`): Unified `u`-Chase & Complete Closure -/

private theorem c2c_len1_e5_close_r25 {n : ℕ} (B : C2CBase n)
    (htw12 : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  rcases htw12 with htw1 | htw2
  · -- `Tw1`: `(a = 21, b = 4)`
    have h4 : 4 * B.P.p ^ 4 * B.q ^ 13 < (108 * 27 * 2187) * n ^ 2 := by
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have hmul : 2 * (4 * B.P.p ^ 4 * B.q ^ 13) < 2 * ((108 * 27 * 2187) * n ^ 2) := by
        calc 2 * (4 * B.P.p ^ 4 * B.q ^ 13) = B.P.p ^ 4 * B.q ^ 4 * ((2 * B.q) ^ 3 * (B.q ^ 5 * B.q)) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * ((3 * B.r₁ ^ 2) ^ 3 * ((2187 * B.r₂ ^ 4) * (2 * B.r₂))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hq3 (Nat.mul_lt_mul_of_lt_of_lt htw1 B.hq_2r2)) (by positivity)
          _ = 2 * (27 * 2187) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) := by ring
          _ < 2 * (27 * 2187) * (108 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr25 (by decide)
          _ = 2 * ((108 * 27 * 2187) * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (16 * 5329 ^ 13) * B.P.p ^ 21 < ((108 * 27 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h4 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc (16 * 5329 ^ 13) * B.P.p ^ 21 = 16 * B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ 16 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (4 * B.P.p ^ 4 * B.q ^ 13) ^ 2 := by ring
        _ < 1801 ^ 13 * ((108 * 27 * 2187) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((108 * 27 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 21, b = 4)`
    have h1 : B.P.p ^ 4 * B.q ^ 13 < (108 * 16 * 128) * n ^ 2 := by
      have htw2' := Nat.pow_le_pow_left htw2 2
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 7 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 6 * B.r₂ ^ 7) ?_
      calc B.P.p ^ 4 * B.q ^ 13 * (B.r₁ ^ 6 * B.r₂ ^ 7)
          = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 * ((B.q * B.r₂) ^ 2 * B.q ^ 7) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 * ((4 * B.r₁ ^ 3) ^ 2 * (2 * B.r₂) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw2' h2r2 (by positivity)) (by positivity)
        _ = (16 * 128) * (B.r₁ ^ 6 * B.r₂ ^ 7) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) := by ring
        _ < (16 * 128) * (B.r₁ ^ 6 * B.r₂ ^ 7) * (108 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr25 (by positivity)
        _ = (108 * 16 * 128) * n ^ 2 * (B.r₁ ^ 6 * B.r₂ ^ 7) := by ring
    have hfinal : 5329 ^ 13 * B.P.p ^ 21 < ((108 * 16 * 128) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc 5329 ^ 13 * B.P.p ^ 21 = B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (B.P.p ^ 4 * B.q ^ 13) ^ 2 := by ring
        _ < 1801 ^ 13 * ((108 * 16 * 128) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((108 * 16 * 128) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal

/-- Core 10a: `hr29` under sharp `Tw1A` (`q^2 ≤ 24 * r₁ * r₂`) closes at `(a = 43, b = 8)`. -/
private theorem c2c_len1_e5_close_r29_tw1a {n : ℕ} (B : C2CBase n)
    (htw1a : B.q ^ 2 ≤ 24 * B.r₁ * B.r₂)
    (hr29 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9 < 7776 * n ^ 4) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hfinal : (8 * 73 * 5329 ^ 27) * B.P.p ^ 43 < (7776 ^ 2 * 24 ^ 18 * 27 * 1801 ^ 27) * n ^ 8 := by
    have h2 := Nat.pow_lt_pow_left hr29 (by decide : 2 ≠ 0)
    have hta18 := Nat.pow_le_pow_left htw1a 18
    have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
    have hq27 := Nat.pow_le_pow_left B.hp_q2 27
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 55) ?_
    calc (8 * 73 * 5329 ^ 27) * B.P.p ^ 43 * B.q ^ 55
        = 8 * B.P.p ^ 16 * B.q ^ 55 * (73 * (5329 * B.P.p) ^ 27) := by ring
      _ ≤ 8 * B.P.p ^ 16 * B.q ^ 55 * (B.q * (1801 * B.q ^ 2) ^ 27) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq27)
      _ = 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 71 * ((B.q ^ 2) ^ 18 * (2 * B.q) ^ 3) := by ring
      _ < 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 71 * ((24 * B.r₁ * B.r₂) ^ 18 * (3 * B.r₁ ^ 2) ^ 3) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hta18 hq3 (by positivity)) (by positivity)
      _ = (24 ^ 18 * 27 * 1801 ^ 27) * B.q ^ 55 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9) ^ 2 := by ring
      _ < (24 ^ 18 * 27 * 1801 ^ 27) * B.q ^ 55 * (7776 * n ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = (7776 ^ 2 * 24 ^ 18 * 27 * 1801 ^ 27) * n ^ 8 * B.q ^ 55 := by ring
  exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 43) (b := 8) (by decide) (by norm_num) hfinal

private theorem c2c_len1_e5_close_r12r23 {n : ℕ} (B : C2CBase n)
    (htw12 : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hr12 : B.r₁ ^ 2 * B.r₂ ^ 3 < 6 * (B.P.p + 1) ^ 2) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  rcases htw12 with htw1 | htw2
  · -- `Tw1`: `p^19 < C * p^16` ⇒ `p ≤ 10^11`
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    have hqr2 : B.q * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
      have hmul : 2 * (B.q * B.r₂ ^ 3) < 2 * (9 * (B.P.p + 1) ^ 2) := by
        calc 2 * (B.q * B.r₂ ^ 3) = B.r₂ ^ 3 * (2 * B.q) := by ring
          _ < B.r₂ ^ 3 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ < 3 * (6 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hr12 (by decide)
          _ = 2 * (9 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp19 : (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 19 < ((9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16) * B.P.p ^ 16 := by
      have h8 := Nat.pow_lt_pow_left hqr2 (by decide : 8 ≠ 0)
      have htw6 := Nat.pow_lt_pow_left htw1 (by decide : 6 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      have h16 := Nat.pow_le_pow_left B.hp1_le 16
      calc (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 19 = 224 ^ 16 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ 224 ^ 16 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * 224 ^ 16 * B.q ^ 8 * (B.q ^ 5) ^ 6 := by ring
        _ < 1801 ^ 19 * 224 ^ 16 * B.q ^ 8 * (2187 * B.r₂ ^ 4) ^ 6 := Nat.mul_lt_mul_of_pos_left htw6 (by positivity)
        _ = 2187 ^ 6 * 1801 ^ 19 * 224 ^ 16 * (B.q * B.r₂ ^ 3) ^ 8 := by ring
        _ < 2187 ^ 6 * 1801 ^ 19 * 224 ^ 16 * (9 * (B.P.p + 1) ^ 2) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * (224 * (B.P.p + 1)) ^ 16 := by ring
        _ ≤ (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * (225 * B.P.p) ^ 16 := Nat.mul_le_mul_left _ h16
        _ = ((9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16) * B.P.p ^ 16 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 3 < (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 16) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 16 = B.P.p ^ 19 by ring, mul_assoc] using hp19
      have hcoef : (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16 ≤ (5329 ^ 19 * 224 ^ 16) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- `Tw2`: `p^13 < C * p^12` ⇒ `p ≤ 10^11`
    have hqr : B.q ^ 2 * B.r₂ ^ 11 < (216 * 16) * (B.P.p + 1) ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hr12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw2 2
      refine Nat.lt_of_mul_lt_mul_left (a := B.r₁ ^ 6) ?_
      calc B.r₁ ^ 6 * (B.q ^ 2 * B.r₂ ^ 11) = B.r₁ ^ 6 * B.r₂ ^ 9 * (B.q * B.r₂) ^ 2 := by ring
        _ ≤ B.r₁ ^ 6 * B.r₂ ^ 9 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = 16 * B.r₁ ^ 6 * (B.r₁ ^ 2 * B.r₂ ^ 3) ^ 3 := by ring
        _ < 16 * B.r₁ ^ 6 * (6 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = B.r₁ ^ 6 * ((216 * 16) * (B.P.p + 1) ^ 6) := by ring
    have hp13 : (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 < ((216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
      have h2 := Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)
      have hq2 := Nat.pow_le_pow_left B.hp_q2 2
      have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
      have h12 := Nat.pow_le_pow_left B.hp1_le 12
      calc (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 = 224 ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) := by ring
        _ < 224 ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by decide)
        _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (B.q ^ 2 * B.r₂ ^ 11) ^ 2 := by ring
        _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * ((216 * 16) * (B.P.p + 1) ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12 := by ring
        _ ≤ (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12 := Nat.mul_le_mul_left _ h12
        _ = ((216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (5329 ^ 13 * 224 ^ 12) * B.P.p < (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
        simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
      have hcoef : (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤ (5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
    exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- **[Unified 6-Case `u ^ 2 ∣ P.index` Chase for `L1 + E5` (`S6_sq_1p` and `S5 + S7`) — `43/72`]**: -/
private theorem c2c_len1_exit5_u_chase {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (htw12 : (B.q ^ 5 < 2187 * B.r₂ ^ 4 ∧ B.q ^ 2 ≤ 24 * B.r₁ * B.r₂) ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hcase : (∃ y₀ ∈ D.s_rem.primeFactors, B.r₁ ^ 2 ∣ y₀ ^ 2 + y₀ + 1 ∧ B.r₁ ^ 2 < 2 * y₀ ^ 2) ∨
             (B.r₁ ∣ σ 1 (D.w_rem ^ 2) ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2))) :
    (radical n) ^ 62 < n ^ 37 := by
  have htw12_old : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3 := htw12.imp And.left id
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hupos := hu_p.pos
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd hwpos hu_w
  set w' := D.w_rem / u
  have hu_mul : u * w' = D.w_rem := Nat.mul_div_cancel' hu_w
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hu_mul; omega
  have hcop_uw' : Nat.Coprime u w' := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hu_mul, hz]; ring⟩
    exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (u ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hu_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_uw'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hu2_le : u ^ 2 ≤ σ 1 (u ^ 2) := by rw [sigma_one_prime_sq_c2c hu_p]; omega
    have hmul : u ^ 2 * σ 1 (w' ^ 2) < u ^ 2 * (2 * w' ^ 2) := by
      calc u ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (u ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hu2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = u ^ 2 * (2 * w' ^ 2) := by rw [← hu_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2r2_3u2 : 2 * B.r₂ < 3 * u ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)
  have h2r2_3w2 : 2 * B.r₂ < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le h2r2_3u2 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have hr2_σw : B.r₂ ∣ σ 1 (D.w_rem ^ 2) := by
    rw [hσw_sp, sigma_one_prime_sq_c2c hu_p]; exact dvd_mul_of_dvd_left hr2_u _
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base_s : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 3 * n := by
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (3 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (3 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Shared mid-bound `p^4 * q^4 * r₁^6 * r₂^4 < 36 * n^2` AND `8 * p^4 * q^12 < 972 * 2187 * n^2`
  have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
    rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
    · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
      have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
      have hsq := Nat.pow_lt_pow_left hn_base_s (by decide : 2 ≠ 0)
      calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * B.r₁ ^ 2 := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12_s (by positivity)
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
        _ < 2 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 18 * n ^ 2 := by ring
        _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
    · have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
      have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
          (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
      have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 < 4 * n := by
        calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (B.r₁ * B.r₂) := by ring
          _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
          _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
          _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
          _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
          _ = 4 * n := by ring
      have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 2 := by ring
        _ < (4 * n) ^ 2 := hsq
        _ = 16 * n ^ 2 := by ring
        _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have h8p4q12 : 8 * B.P.p ^ 4 * B.q ^ 12 < (972 * 2187) * n ^ 2 := by
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    rcases htw12_old with htw1 | htw2
    · have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      calc 8 * B.P.p ^ 4 * B.q ^ 12 = B.P.p ^ 4 * B.q ^ 4 * ((2 * B.q) ^ 3 * B.q ^ 5) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * ((3 * B.r₁ ^ 2) ^ 3 * (2187 * B.r₂ ^ 4)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hq3 htw1) (by positivity)
        _ = (27 * 2187) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
        _ < (27 * 2187) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
        _ = (972 * 2187) * n ^ 2 := by ring
    · have htw2' := Nat.pow_le_pow_left htw2 2
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 6 ≠ 0)
      have h1 : B.P.p ^ 4 * B.q ^ 12 < (36 * 16 * 64) * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 6 * B.r₂ ^ 6) ?_
        calc B.P.p ^ 4 * B.q ^ 12 * (B.r₁ ^ 6 * B.r₂ ^ 6)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * ((B.q * B.r₂) ^ 2 * B.q ^ 6) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * ((4 * B.r₁ ^ 3) ^ 2 * (2 * B.r₂) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw2' h2r2 (by positivity)) (by positivity)
          _ = (16 * 64) * (B.r₁ ^ 6 * B.r₂ ^ 6) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (16 * 64) * (B.r₁ ^ 6 * B.r₂ ^ 6) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
          _ = (36 * 16 * 64) * n ^ 2 * (B.r₁ ^ 6 * B.r₂ ^ 6) := by ring
      calc 8 * B.P.p ^ 4 * B.q ^ 12 = 8 * (B.P.p ^ 4 * B.q ^ 12) := by ring
        _ < 8 * ((36 * 16 * 64) * n ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = (8 * 36 * 16 * 64) * n ^ 2 := by ring
        _ ≤ (972 * 2187) * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
  -- Extract single factor `u ∣ k * σ(r₁^2) * σ(s_rem^2) * σ(v₁^2) * σ(w'^2) * σ(m₂^2)`
  have hu2_idx : u ^ 2 ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact ((hu_p.coprime_iff_not_dvd.mpr hu_nh).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hu_mem) 2)
  have hu2_split : u ^ 2 ∣ σ 1 (B.r₂ ^ 2) *
      (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) := by
    have hidx := D.hidx_eq
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hidx
    rw [hσw_sp] at hidx
    have h1 : u ^ 2 ∣ σ 1 (u ^ 2) * (σ 1 (B.r₂ ^ 2) *
        (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2))) := by
      have hid : σ 1 (u ^ 2) * (σ 1 (B.r₂ ^ 2) *
          (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2))) =
          B.P.index := by rw [hidx]; ring
      rw [hid]; exact hu2_idx
    exact ((coprime_prime_sigma_one_prime_pow hu_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  have hnot_u2_r2 : ¬ (u ^ 2 ∣ σ 1 (B.r₂ ^ 2)) := by
    rw [sigma_one_prime_sq_c2c B.hr₂_p]
    exact fun h ↦ phi3_sq_mutual_reciprocity_exfalso hu_p hu_odd B.hr₂_p B.hr₂_odd hr2_u h
  have hu_rest : u ∣ B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2) :=
    prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_split hnot_u2_r2
  -- Dispatch the 6 single-factor `u` subcases!
  by_cases huk : u ∣ B.k
  · -- Subcase (1): `u ∣ k` ⇒ `(a = 12, b = 2)`
    have hu_le_k : u ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) huk
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp2_q3 : 5329 ^ 2 * B.P.p ^ 2 < (3 * 5403 ^ 2) * B.q ^ 3 := by
      have hmul : (5329 ^ 2 * B.P.p ^ 2) * (B.q * u ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * u ^ 2) := by
        have hup : (5329 * (u * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hu_le_k)) hq_kp) 2
        have hq_3u2 : B.q < 3 * u ^ 2 := lt_trans B.hq_2r2 h2r2_3u2
        calc (5329 ^ 2 * B.P.p ^ 2) * (B.q * u ^ 2) = (5329 * (u * B.P.p)) ^ 2 * B.q := by ring
          _ < (5403 * B.q ^ 2) ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_le_of_lt hup hq_3u2 (by positivity)
          _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * u ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (8 * 5329 ^ 8) * B.P.p ^ 12 < (972 * 2187 * (3 * 5403 ^ 2) ^ 4) * n ^ 2 := by
      have h4 := Nat.pow_lt_pow_left hp2_q3 (by decide : 4 ≠ 0)
      calc (8 * 5329 ^ 8) * B.P.p ^ 12 = 8 * B.P.p ^ 4 * (5329 ^ 2 * B.P.p ^ 2) ^ 4 := by ring
        _ < 8 * B.P.p ^ 4 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (3 * 5403 ^ 2) ^ 4 * (8 * B.P.p ^ 4 * B.q ^ 12) := by ring
        _ < (3 * 5403 ^ 2) ^ 4 * ((972 * 2187) * n ^ 2) := Nat.mul_lt_mul_of_pos_left h8p4q12 (by decide)
        _ = (972 * 2187 * (3 * 5403 ^ 2) ^ 4) * n ^ 2 := by ring
    exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 12) (b := 2) (by decide) (by norm_num) hfinal
  by_cases hum2 : u ∣ σ 1 (D.m₂ ^ 2)
  · -- Subcase (2): `u ∣ σ(m₂^2)` ⇒ `972 * q < K^8` ⇒ `(a = 11, b = 2, k = 16)`
    have hK4_u := c2c_K4_of_dvd_sigma_m2 B D hu_p hum2
    have hK8_q : 972 * B.q < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_u (by decide : 2 ≠ 0)
      have hq_3u2 : B.q < 3 * u ^ 2 := lt_trans B.hq_2r2 h2r2_3u2
      have h1 : 3 * (972 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (972 * B.q) = 54 ^ 2 * B.q := by ring
          _ < 54 ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left hq_3u2 (by decide)
          _ = 3 * (54 * u) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hfinal : (8 * 972 * 5329 ^ 7) * B.P.p ^ 11 < (2187 * 1801 ^ 7) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by
      have hK2 := Nat.pow_lt_pow_left hK8_q (by decide : 2 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      refine Nat.lt_of_mul_lt_mul_left (a := 972) ?_
      calc 972 * ((8 * 972 * 5329 ^ 7) * B.P.p ^ 11) = 8 * 972 ^ 2 * B.P.p ^ 4 * (5329 * B.P.p) ^ 7 := by ring
        _ ≤ 8 * 972 ^ 2 * B.P.p ^ 4 * (1801 * B.q ^ 2) ^ 7 := Nat.mul_le_mul_left _ hq7
        _ = 1801 ^ 7 * ((8 * B.P.p ^ 4 * B.q ^ 12) * (972 * B.q) ^ 2) := by ring
        _ < 1801 ^ 7 * (((972 * 2187) * n ^ 2) * ((B.P.m / radical B.P.m) ^ 8) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h8p4q12 hK2) (by decide)
        _ = 972 * ((2187 * 1801 ^ 7) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16) := by ring
    exact rad62_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (k := 16)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hur1 : u ∣ σ 1 (B.r₁ ^ 2)
  · -- Core 11: Subcase (3): `u ∣ r₁^2 + r₁ + 1` ⇒ `c2_resultant_Res5` (`Res5A: 85:16`, `Res5B: 149:28`)!
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hur1
    have hcop_qu : Nat.Coprime B.q u := (Nat.coprime_primes B.hq_p hu_p).mpr hu_neq.symm
    have hd_qu : B.q * u ∣ B.r₁ ^ 2 + B.r₁ + 1 :=
      hcop_qu.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ hur1
    have h2qu : 2 * B.q * u < 3 * B.r₁ ^ 2 := by
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd_qu))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      linarith
    have h8q2r2 : 8 * B.q ^ 2 * B.r₂ < 27 * B.r₁ ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2qu (by decide : 2 ≠ 0)
      calc 8 * B.q ^ 2 * B.r₂ = 4 * B.q ^ 2 * (2 * B.r₂) := by ring
        _ < 4 * B.q ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
        _ = 3 * (2 * B.q * u) ^ 2 := by ring
        _ < 3 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₁ ^ 4 := by ring
    obtain ⟨b₁, hb1_raw⟩ := hd_qu
    have hb1 : B.r₁ ^ 2 + B.r₁ + 1 = b₁ * B.q * u := by rw [hb1_raw]; ring
    have hb1_pos : 1 ≤ b₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hb1; omega
    have hk_odd : Odd B.k := by
      have hq_odd : Odd (B.q ^ 2 + B.q + 1) := by obtain ⟨t, ht⟩ := B.hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by rw [ht]; ring⟩
      rw [B.hk_eq] at hq_odd
      exact odd_of_dvd_odd_oc hq_odd ⟨B.P.p, rfl⟩
    have hr2_p1 : B.r₂ ∣ B.P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right B.hr₂_h 2
    rcases c2_resultant_Res5 B.hq_p B.hr₁_odd B.hr₂_odd hu_odd (by have := B.hq73; omega)
      B.hr₁_lt_r₂ B.hk3 hk_odd hb1_pos B.hk_eq B.hq_r2 hb1 hr2_u hr2_p1 with hRes5A | hRes5B
    · -- `Res5A`: `p^2 * u^4 * r₂ ≤ 113 * r₁^8` ⇒ `4 * p^2 * r₂^3 < 1017 * r₁^8` ⇒ `(a = 85, b = 16)`
      have h4p2r23 : 4 * B.P.p ^ 2 * B.r₂ ^ 3 < 1017 * B.r₁ ^ 8 := by
        have hsq := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 2 ≠ 0)
        calc 4 * B.P.p ^ 2 * B.r₂ ^ 3 = B.P.p ^ 2 * B.r₂ * (2 * B.r₂) ^ 2 := by ring
          _ < B.P.p ^ 2 * B.r₂ * (3 * u ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 9 * (B.P.p ^ 2 * u ^ 4 * B.r₂) := by ring
          _ ≤ 9 * (113 * B.r₁ ^ 8) := Nat.mul_le_mul_left 9 hRes5A
          _ = 1017 * B.r₁ ^ 8 := by ring
      have hfinal : (4 ^ 6 * 5329 ^ 41) * B.P.p ^ 85 < (36 ^ 8 * 1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * n ^ 16 := by
        have h8 := Nat.pow_lt_pow_left hmid (by decide : 8 ≠ 0)
        have h6 := Nat.pow_lt_pow_left h4p2r23 (by decide : 6 ≠ 0)
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 50 ≠ 0)
        have hq41 := Nat.pow_le_pow_left B.hp_q2 41
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) ?_
        calc (4 ^ 6 * 5329 ^ 41) * B.P.p ^ 85 * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50)
            = 4 ^ 6 * B.P.p ^ 44 * B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50 * (5329 * B.P.p) ^ 41 := by ring
          _ ≤ 4 ^ 6 * B.P.p ^ 44 * B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50 * (1801 * B.q ^ 2) ^ 41 :=
              Nat.mul_le_mul_left _ hq41
          _ = 1801 ^ 41 * B.P.p ^ 32 * B.q ^ 114 * B.r₁ ^ 48 * B.r₂ ^ 32 *
                ((4 * B.P.p ^ 2 * B.r₂ ^ 3) ^ 6 * B.q ^ 50) := by ring
          _ < 1801 ^ 41 * B.P.p ^ 32 * B.q ^ 114 * B.r₁ ^ 48 * B.r₂ ^ 32 *
                ((1017 * B.r₁ ^ 8) ^ 6 * (2 * B.r₂) ^ 50) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 h2r2) (by positivity)
          _ = (1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) *
                (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) ^ 8 := by ring
          _ < (1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) * (36 * n ^ 2) ^ 8 :=
              Nat.mul_lt_mul_of_pos_left h8 (by positivity)
          _ = (36 ^ 8 * 1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * n ^ 16 * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 85) (b := 16) (by decide) (by norm_num) hfinal
    · -- `Res5B`: `p^4 ≤ 24093 * r₂^7` ⇒ `(a = 149, b = 28)`
      have h512_r211 : 512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11 < (36 ^ 2 * 27 ^ 3) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left hmid (by decide : 2 ≠ 0)
        have h3 := Nat.pow_lt_pow_left h8q2r2 (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 12) ?_
        calc 512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11 * B.r₁ ^ 12
            = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (8 * B.q ^ 2 * B.r₂) ^ 3 := by ring
          _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (27 * B.r₁ ^ 4) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = 27 ^ 3 * B.r₁ ^ 12 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) ^ 2 := by ring
          _ < 27 ^ 3 * B.r₁ ^ 12 * (36 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (36 ^ 2 * 27 ^ 3) * n ^ 4 * B.r₁ ^ 12 := by ring
      have hfinal : (512 ^ 7 * 5329 ^ 49) * B.P.p ^ 149 <
          ((36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49) * n ^ 28 := by
        have h7 := Nat.pow_lt_pow_left h512_r211 (by decide : 7 ≠ 0)
        have hR11 := Nat.pow_le_pow_left hRes5B 11
        have hq49 := Nat.pow_le_pow_left B.hp_q2 49
        calc (512 ^ 7 * 5329 ^ 49) * B.P.p ^ 149
            = 512 ^ 7 * B.P.p ^ 56 * ((B.P.p ^ 4) ^ 11 * (5329 * B.P.p) ^ 49) := by ring
          _ ≤ 512 ^ 7 * B.P.p ^ 56 * ((24093 * B.r₂ ^ 7) ^ 11 * (1801 * B.q ^ 2) ^ 49) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hR11 hq49)
          _ = (24093 ^ 11 * 1801 ^ 49) * (512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11) ^ 7 := by ring
          _ < (24093 ^ 11 * 1801 ^ 49) * ((36 ^ 2 * 27 ^ 3) * n ^ 4) ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by decide)
          _ = ((36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49) * n ^ 28 := by ring
      have hconst : (36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49 ≤
          (512 ^ 7 * 5329 ^ 49) * 15 ^ (2 * 149) :=
        le_trans (by norm_num : (36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49 ≤
            (512 ^ 7 * 5329 ^ 49) * 15 ^ 100)
          (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 149)))
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 149) (b := 28) (by decide) hconst hfinal
  by_cases huw' : u ∣ σ 1 (w' ^ 2)
  · -- Subcase (4): `u ∣ σ(w'^2)` ⇒ `p^4 * q^4 * r₁^6 * r₂^5 < 108 * n^2` ⇒ `c2c_len1_e5_close_r25`
    have hu_lt : u < 2 * w' ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) huw') hσw'_lt
    have hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2 := by
      rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
      · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
        have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
          lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
        have h2r23 : 2 * B.r₂ ^ 3 < 27 * D.w_rem ^ 4 := by
          have h3 := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 3 ≠ 0)
          have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
          have hmul : 4 * (2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
            calc 4 * (2 * B.r₂ ^ 3) = (2 * B.r₂) ^ 3 := by ring
              _ < (3 * u ^ 2) ^ 3 := h3
              _ = 27 * u ^ 4 * u ^ 2 := by ring
              _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 4 * (27 * (u * w') ^ 4) := by ring
              _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) < 2 * (108 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * (2 * B.r₂ ^ 3)) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * D.s_rem ^ 2) * (27 * D.w_rem ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_s h2r23) (by positivity)
            _ = 54 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
            _ < 54 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 2 * (108 * n ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have h2r12r23 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 27 * D.w_rem ^ 4 := by
          rw [hσw_sp, sigma_one_prime_sq_c2c hu_p] at hS5
          rcases B.hr₁_p.dvd_mul.mp hS5 with hr1_u | hr1_w'
          · have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
            have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * u ^ 2 := by
              have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hr1_u hr2_u
              have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)
              linarith
            have h3 := Nat.pow_lt_pow_left h2r1r2 (by decide : 3 ≠ 0)
            have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
            have hmul : 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
              calc 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) ≤ 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) * B.r₁ := Nat.le_mul_of_pos_right _ hr1pos
                _ = (2 * B.r₁ * B.r₂) ^ 3 := by ring
                _ < (3 * u ^ 2) ^ 3 := h3
                _ = 27 * u ^ 4 * u ^ 2 := by ring
                _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 4 * (27 * (u * w') ^ 4) := by ring
                _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
            exact Nat.lt_of_mul_lt_mul_left hmul
          · have hcop_r1u : Nat.Coprime B.r₁ u := (Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm
            have hr1u_lt : B.r₁ * u < 2 * w' ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2))
                (hcop_r1u.mul_dvd_of_dvd_of_dvd hr1_w' huw')) hσw'_lt
            have h3 := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 3 ≠ 0)
            have hsq := Nat.pow_lt_pow_left hr1u_lt (by decide : 2 ≠ 0)
            have hmul : 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
              calc 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) = B.r₁ ^ 2 * (2 * B.r₂) ^ 3 := by ring
                _ < B.r₁ ^ 2 * (3 * u ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                _ = 27 * u ^ 4 * (B.r₁ * u) ^ 2 := by ring
                _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 4 * (27 * (u * w') ^ 4) := by ring
                _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
            exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) < 2 * (108 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (27 * D.w_rem ^ 4) :=
                Nat.mul_lt_mul_of_pos_left h2r12r23 (by positivity)
            _ ≤ B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (27 * D.w_rem ^ 4) * D.s_rem ^ 2 :=
                Nat.le_mul_of_pos_right _ (pow_pos hspos 2)
            _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
            _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 108 * n ^ 2 := by ring
            _ ≤ 2 * (108 * n ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
        exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len1_e5_close_r25 B htw12_old hr25
  -- Shared closer for `u ∣ σ(v₁^2)` (used by both Subcase (5)(Tw2) and Subcase (6))
  have close_sub6 : u ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 62 < n ^ 37 := fun huv1 ↦ by
    have hr12r23 : B.r₁ ^ 2 * B.r₂ ^ 3 < 6 * (B.P.p + 1) ^ 2 := by
      rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨_, hS7⟩
      · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
        have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
          lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
        have hu_lt : u < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2)) huv1) (B.sigma_v1_lt hM D)
        have hr2_6v4 : B.r₂ < 6 * D.v₁ ^ 4 := by
          have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
          have hmul : 2 * B.r₂ < 2 * (6 * D.v₁ ^ 4) := by
            calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
              _ < 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (6 * D.v₁ ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_le_pow_left hh_le 2
        have hmul : 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (6 * (B.P.p + 1) ^ 2) := by
          calc 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) = 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * B.r₂) := by ring
            _ < 4 * B.r₂ ^ 2 * ((2 * D.s_rem ^ 2) * (6 * D.v₁ ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_s hr2_6v4) (by positivity)
            _ = 12 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 12 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 12 hsq
            _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 4 * (6 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have hcop_r1u : Nat.Coprime B.r₁ u := (Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm
        have hr1u_lt : B.r₁ * u < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2))
            (hcop_r1u.mul_dvd_of_dvd_of_dvd hS7 huv1)) (B.sigma_v1_lt hM D)
        have hr12r2_6v4 : B.r₁ ^ 2 * B.r₂ < 6 * D.v₁ ^ 4 := by
          have hsq := Nat.pow_lt_pow_left hr1u_lt (by decide : 2 ≠ 0)
          have hmul : 2 * (B.r₁ ^ 2 * B.r₂) < 2 * (6 * D.v₁ ^ 4) := by
            calc 2 * (B.r₁ ^ 2 * B.r₂) = B.r₁ ^ 2 * (2 * B.r₂) := by ring
              _ < B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
              _ = 3 * (B.r₁ * u) ^ 2 := by ring
              _ < 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (6 * D.v₁ ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h2r2v : 2 * B.r₂ * D.v₁ ^ 2 ≤ B.P.p + 1 := by
          have : 2 * B.r₂ * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hspos)
          linarith
        have hsq := Nat.pow_le_pow_left h2r2v 2
        have hmul : 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (6 * (B.P.p + 1) ^ 2) := by
          calc 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) = 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * B.r₂) := by ring
            _ < 4 * B.r₂ ^ 2 * (6 * D.v₁ ^ 4) := Nat.mul_lt_mul_of_pos_left hr12r2_6v4 (by positivity)
            _ = 6 * (2 * B.r₂ * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
            _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 4 * (6 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len1_e5_close_r12r23 B htw12_old hr12r23
  by_cases hus : u ∣ σ 1 (D.s_rem ^ 2)
  · -- Core 10a + 10b: Subcase (5): `u ∣ σ(s_rem^2)`!
    rcases htw12 with ⟨_, htw1a⟩ | htw2
    · -- Core 10a (`Tw1` via sharp `Tw1A` + `hr29` ⇒ `43:8`)
      have hr29 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9 < 7776 * n ^ 4 := by
        rcases hcase with ⟨y₀, hy₀_mem, hr12_y0_dvd, hr12_y0⟩ | ⟨hS5, _⟩
        · have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
          have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hs_pf y₀ hy₀_mem).1
          have hy₀_dvd : y₀ ∣ D.s_rem := Nat.dvd_of_mem_primeFactors hy₀_mem
          have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos hy₀_dvd
          set s' := D.s_rem / y₀
          have hy₀_mul : y₀ * s' = D.s_rem := Nat.mul_div_cancel' hy₀_dvd
          have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy₀_mul; omega
          have hcop_ys' : Nat.Coprime y₀ s' := hy₀_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
            have hsq : y₀ ^ 2 ∣ D.s_rem := ⟨z, by rw [← hy₀_mul, hz]; ring⟩
            exact hy₀_p.ne_one (Nat.isUnit_iff.mp (D.hs_sf y₀ (by rwa [sq] at hsq)))
          have hσs_sp : σ 1 (D.s_rem ^ 2) = σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := by
            rw [← hy₀_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ys'.pow 2 2)
          have hσs'_lt : σ 1 (s' ^ 2) < 2 * s' ^ 2 := by
            have hy2_le : y₀ ^ 2 ≤ σ 1 (y₀ ^ 2) := by rw [sigma_one_prime_sq_c2c hy₀_p]; omega
            have hmul : y₀ ^ 2 * σ 1 (s' ^ 2) < y₀ ^ 2 * (2 * s' ^ 2) := by
              calc y₀ ^ 2 * σ 1 (s' ^ 2) ≤ σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := Nat.mul_le_mul_right _ hy2_le
                _ = σ 1 (D.s_rem ^ 2) := hσs_sp.symm
                _ < 2 * D.s_rem ^ 2 := D.hσs_lt
                _ = y₀ ^ 2 * (2 * s' ^ 2) := by rw [← hy₀_mul]; ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hr14r2 : B.r₁ ^ 4 * B.r₂ < 24 * D.s_rem ^ 4 := by
            rw [hσs_sp, sigma_one_prime_sq_c2c hy₀_p] at hus
            rcases hu_p.dvd_mul.mp hus with hu_y0 | hu_s'
            · have hcop_r12u : Nat.Coprime (B.r₁ ^ 2) u := ((Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm).pow_left 2
              have h2r12u : 2 * B.r₁ ^ 2 * u < 3 * D.s_rem ^ 2 := by
                have hd := hcop_r12u.mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu_y0
                have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                  (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                exact lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
              have hsq := Nat.pow_lt_pow_left h2r12u (by decide : 2 ≠ 0)
              have hmul : 8 * (B.r₁ ^ 4 * B.r₂) < 8 * (24 * D.s_rem ^ 4) := by
                calc 8 * (B.r₁ ^ 4 * B.r₂) = 4 * B.r₁ ^ 4 * (2 * B.r₂) := by ring
                  _ < 4 * B.r₁ ^ 4 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                  _ = 3 * (2 * B.r₁ ^ 2 * u) ^ 2 := by ring
                  _ < 3 * (3 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                  _ = 27 * D.s_rem ^ 4 := by ring
                  _ ≤ 192 * D.s_rem ^ 4 := Nat.mul_le_mul_right _ (by decide)
                  _ = 8 * (24 * D.s_rem ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            · have hu_lt : u < 2 * s' ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu_s') hσs'_lt
              have hr12u : B.r₁ ^ 2 * u < 4 * D.s_rem ^ 2 := by
                calc B.r₁ ^ 2 * u < (2 * y₀ ^ 2) * (2 * s' ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hr12_y0 hu_lt
                  _ = 4 * (y₀ * s') ^ 2 := by ring
                  _ = 4 * D.s_rem ^ 2 := by rw [hy₀_mul]
              have hsq := Nat.pow_lt_pow_left hr12u (by decide : 2 ≠ 0)
              have hmul : 2 * (B.r₁ ^ 4 * B.r₂) < 2 * (24 * D.s_rem ^ 4) := by
                calc 2 * (B.r₁ ^ 4 * B.r₂) = B.r₁ ^ 4 * (2 * B.r₂) := by ring
                  _ < B.r₁ ^ 4 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                  _ = 3 * (B.r₁ ^ 2 * u) ^ 2 := by ring
                  _ < 3 * (4 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                  _ = 2 * (24 * D.s_rem ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
          have h4 := Nat.pow_lt_pow_left hn_base_s (by decide : 4 ≠ 0)
          calc B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9
              = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 8) * (B.r₁ ^ 4 * B.r₂) := by ring
            _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 8) * (24 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr14r2 (by positivity)
            _ = 24 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 4 := by ring
            _ < 24 * (3 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
            _ = 1944 * n ^ 4 := by ring
            _ ≤ 7776 * n ^ 4 := Nat.mul_le_mul_right _ (by decide)
        · have hu_lt : u < 2 * D.s_rem ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hus) D.hσs_lt
          have hr2_6s4 : B.r₂ < 6 * D.s_rem ^ 4 := by
            have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
            have hmul : 2 * B.r₂ < 2 * (6 * D.s_rem ^ 4) := by
              calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
                _ < 3 * (2 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 2 * (6 * D.s_rem ^ 4) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
          have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
            lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
              (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
          have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := by
            calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
              _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
              _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
              _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
              _ = 4 * n := by ring
              _ ≤ 6 * n := Nat.mul_le_mul_right _ (by decide)
          have h4 := Nat.pow_lt_pow_left h1 (by decide : 4 ≠ 0)
          calc B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9
              = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * B.r₂ := by ring
            _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (6 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr2_6s4 (by positivity)
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 4 := by ring
            _ < 6 * (6 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
            _ = 7776 * n ^ 4 := by ring
      exact c2c_len1_e5_close_r29_tw1a B htw1a hr29
    · -- Core 10b (`Tw2`): chase 2nd factor of `u ^ 2 ∣ σ(r₂^2) * σ(s_rem^2) * σ(v₁^2)`!
      have hu2_3 : u ^ 2 ∣ σ 1 (D.s_rem ^ 2) * (σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2)) := by
        have hcop4 : Nat.Coprime u (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) :=
          (((hu_p.coprime_iff_not_dvd.mpr huk).mul_right (hu_p.coprime_iff_not_dvd.mpr hur1)).mul_right
            (hu_p.coprime_iff_not_dvd.mpr huw')).mul_right (hu_p.coprime_iff_not_dvd.mpr hum2)
        have hre : σ 1 (B.r₂ ^ 2) *
            (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) =
            (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (D.s_rem ^ 2) * (σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2))) := by ring
        exact (hcop4.pow_left 2).dvd_of_dvd_mul_left (hre ▸ hu2_split)
      by_cases hu2_s : u ^ 2 ∣ σ 1 (D.s_rem ^ 2)
      · -- `u ^ 2 ∣ σ(s_rem^2)` ⇒ `p^4 * q^4 * r₁^6 * r₂^5 < 108 * n^2` ⇒ `c2c_len1_e5_close_r25` (`21:4`)!
        have hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2 := by
          rcases hcase with ⟨y₀, hy₀_mem, hr12_y0_dvd, hr12_y0⟩ | ⟨hS5, _⟩
          · have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
            have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hs_pf y₀ hy₀_mem).1
            have hy₀_dvd : y₀ ∣ D.s_rem := Nat.dvd_of_mem_primeFactors hy₀_mem
            have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos hy₀_dvd
            set s' := D.s_rem / y₀
            have hy₀_mul : y₀ * s' = D.s_rem := Nat.mul_div_cancel' hy₀_dvd
            have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy₀_mul; omega
            have hcop_ys' : Nat.Coprime y₀ s' := hy₀_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
              have hsq : y₀ ^ 2 ∣ D.s_rem := ⟨z, by rw [← hy₀_mul, hz]; ring⟩
              exact hy₀_p.ne_one (Nat.isUnit_iff.mp (D.hs_sf y₀ (by rwa [sq] at hsq)))
            have hσs_sp : σ 1 (D.s_rem ^ 2) = σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := by
              rw [← hy₀_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ys'.pow 2 2)
            have hσs'_lt : σ 1 (s' ^ 2) < 2 * s' ^ 2 := by
              have hy2_le : y₀ ^ 2 ≤ σ 1 (y₀ ^ 2) := by rw [sigma_one_prime_sq_c2c hy₀_p]; omega
              have hmul : y₀ ^ 2 * σ 1 (s' ^ 2) < y₀ ^ 2 * (2 * s' ^ 2) := by
                calc y₀ ^ 2 * σ 1 (s' ^ 2) ≤ σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := Nat.mul_le_mul_right _ hy2_le
                  _ = σ 1 (D.s_rem ^ 2) := hσs_sp.symm
                  _ < 2 * D.s_rem ^ 2 := D.hσs_lt
                  _ = y₀ ^ 2 * (2 * s' ^ 2) := by rw [← hy₀_mul]; ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hr12r2_6s2 : B.r₁ ^ 2 * B.r₂ < 6 * D.s_rem ^ 2 := by
              rw [hσs_sp, sigma_one_prime_sq_c2c hy₀_p] at hu2_s
              have hcop_r12u : Nat.Coprime (B.r₁ ^ 2) u := ((Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm).pow_left 2
              by_cases hu2_y0 : u ^ 2 ∣ y₀ ^ 2 + y₀ + 1
              · have h2r12u2 : 2 * B.r₁ ^ 2 * u ^ 2 < 3 * D.s_rem ^ 2 := by
                  have hd := (hcop_r12u.pow_right 2).mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu2_y0
                  have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                    (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                  exact lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
                have hmul : 4 * (B.r₁ ^ 2 * B.r₂) < 4 * (6 * D.s_rem ^ 2) := by
                  calc 4 * (B.r₁ ^ 2 * B.r₂) = 2 * B.r₁ ^ 2 * (2 * B.r₂) := by ring
                    _ < 2 * B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                    _ = 3 * (2 * B.r₁ ^ 2 * u ^ 2) := by ring
                    _ < 3 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12u2 (by decide)
                    _ = 9 * D.s_rem ^ 2 := by ring
                    _ ≤ 24 * D.s_rem ^ 2 := Nat.mul_le_mul_right _ (by decide)
                    _ = 4 * (6 * D.s_rem ^ 2) := by ring
                exact Nat.lt_of_mul_lt_mul_left hmul
              · by_cases hu_y0 : u ∣ y₀ ^ 2 + y₀ + 1
                · have hu_s' : u ∣ σ 1 (s' ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_s hu2_y0
                  have h2r12u : 2 * B.r₁ ^ 2 * u < 3 * y₀ ^ 2 := by
                    have hd := hcop_r12u.mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu_y0
                    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                      (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                    linarith
                  have hu_lt : u < 2 * s' ^ 2 :=
                    lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu_s') hσs'_lt
                  have hmul : 4 * (B.r₁ ^ 2 * B.r₂) < 4 * (6 * D.s_rem ^ 2) := by
                    calc 4 * (B.r₁ ^ 2 * B.r₂) = 2 * B.r₁ ^ 2 * (2 * B.r₂) := by ring
                      _ < 2 * B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                      _ = 3 * ((2 * B.r₁ ^ 2 * u) * u) := by ring
                      _ < 3 * ((3 * y₀ ^ 2) * (2 * s' ^ 2)) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r12u hu_lt) (by decide)
                      _ = 18 * (y₀ * s') ^ 2 := by ring
                      _ = 18 * D.s_rem ^ 2 := by rw [hy₀_mul]
                      _ ≤ 24 * D.s_rem ^ 2 := Nat.mul_le_mul_right _ (by decide)
                      _ = 4 * (6 * D.s_rem ^ 2) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                · have hu2_s' : u ^ 2 ∣ σ 1 (s' ^ 2) :=
                    ((hu_p.coprime_iff_not_dvd.mpr hu_y0).pow_left 2).dvd_of_dvd_mul_left hu2_s
                  have hu2_lt : u ^ 2 < 2 * s' ^ 2 :=
                    lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu2_s') hσs'_lt
                  have hmul : 2 * (B.r₁ ^ 2 * B.r₂) < 2 * (6 * D.s_rem ^ 2) := by
                    calc 2 * (B.r₁ ^ 2 * B.r₂) = B.r₁ ^ 2 * (2 * B.r₂) := by ring
                      _ < B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                      _ = 3 * (B.r₁ ^ 2 * u ^ 2) := by ring
                      _ < 3 * ((2 * y₀ ^ 2) * (2 * s' ^ 2)) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_y0 hu2_lt) (by decide)
                      _ = 12 * (y₀ * s') ^ 2 := by ring
                      _ = 2 * (6 * D.s_rem ^ 2) := by rw [hy₀_mul]; ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
            have hsq := Nat.pow_lt_pow_left hn_base_s (by decide : 2 ≠ 0)
            calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5
                = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (B.r₁ ^ 2 * B.r₂) := by ring
              _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (6 * D.s_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr12r2_6s2 (by positivity)
              _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 6 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 54 * n ^ 2 := by ring
              _ ≤ 108 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
          · have hu2_lt : u ^ 2 < 2 * D.s_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hu2_s) D.hσs_lt
            have hr2_3s2 : B.r₂ < 3 * D.s_rem ^ 2 := by
              have hmul : 2 * B.r₂ < 2 * (3 * D.s_rem ^ 2) := by
                calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
                  _ < 3 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hu2_lt (by decide)
                  _ = 2 * (3 * D.s_rem ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
            have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
                (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
            have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 4 * n := by
              calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                  = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
                _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
                _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
                _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
                _ = 4 * n := by ring
            have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
            calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5
                = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) * B.r₂ := by ring
              _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) * (3 * D.s_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr2_3s2 (by positivity)
              _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 3 * (4 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 48 * n ^ 2 := by ring
              _ ≤ 108 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact c2c_len1_e5_close_r25 B htw12_old hr25
      · have hu_r2v1 : u ∣ σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_3 hu2_s
        rcases hu_p.dvd_mul.mp hu_r2v1 with hur2 | huv1
        · -- `u ∣ r₂^2 + r₂ + 1` ⇒ mutual reciprocity `r₂^2 < 2 * u^3` ⇒ `p^12*q^12*r₁^18*r₂^14 < 65536*n^6` ⇒ `(a = 31, b = 6)`!
          rw [sigma_one_prime_sq_c2c B.hr₂_p] at hur2
          have hu_ne3 : u ≠ 3 := fun h3 ↦ by
            have h13 : B.r₂ ∣ 13 := by simpa [h3] using hr2_u
            have := Nat.le_of_dvd (by decide) h13; have := B.hr2_19; omega
          have hu_mod3 : u % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hu_p hu_ne3 hur2
          have hu7 : 7 ≤ u := by have := hu_p.two_le; have := Nat.odd_iff.mp hu_odd; omega
          obtain ⟨j, hj_raw⟩ := hr2_u
          have hj : u ^ 2 + u + 1 = j * B.r₂ := by rw [hj_raw, mul_comm]
          have hj3 : 3 ≤ j := by
            have h3j : 3 ∣ j * B.r₂ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hu_mod3
            have h3 : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)).dvd_of_dvd_mul_right h3j
            exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3
          have hrecip : B.r₂ ^ 2 < 2 * u ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hu7 hj3 hj hur2
          have h6 : B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14 < 65536 * n ^ 6 := by
            rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
            · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
              have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
                lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
              have hn6 := Nat.pow_lt_pow_left hn_main (by decide : 6 ≠ 0)
              have hs3 := Nat.pow_lt_pow_left hr12_s (by decide : 3 ≠ 0)
              have hr4 := Nat.pow_lt_pow_left hrecip (by decide : 4 ≠ 0)
              calc B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14
                  = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((B.r₁ ^ 2) ^ 3 * (B.r₂ ^ 2) ^ 4) := by ring
                _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((2 * D.s_rem ^ 2) ^ 3 * (2 * u ^ 3) ^ 4) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hs3 hr4) (by positivity)
                _ ≤ (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((8 * D.s_rem ^ 6) * (16 * D.w_rem ^ 12)) := by
                    have hA : (2 * D.s_rem ^ 2) ^ 3 = 8 * D.s_rem ^ 6 := by ring
                    have hB : (2 * u ^ 3) ^ 4 ≤ 16 * D.w_rem ^ 12 := by
                      calc (2 * u ^ 3) ^ 4 = 16 * u ^ 12 := by ring
                        _ ≤ 16 * D.w_rem ^ 12 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hu_le_w 12)
                    rw [hA]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)
                _ = 128 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 6 := by ring
                _ < 128 * (2 * n) ^ 6 := Nat.mul_lt_mul_of_pos_left hn6 (by decide)
                _ = 8192 * n ^ 6 := by ring
                _ ≤ 65536 * n ^ 6 := Nat.mul_le_mul_right _ (by decide)
            · have hu_lt : u < 2 * D.s_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hus) D.hσs_lt
              have hr22_16s6 : B.r₂ ^ 2 < 16 * D.s_rem ^ 6 := by
                have hu3 := Nat.pow_lt_pow_left hu_lt (by decide : 3 ≠ 0)
                calc B.r₂ ^ 2 < 2 * u ^ 3 := hrecip
                  _ < 2 * (2 * D.s_rem ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hu3 (by decide)
                  _ = 16 * D.s_rem ^ 6 := by ring
              have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
              have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
                  (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
              have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 4 * n := by
                calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                    = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
                  _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
                  _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
                  _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
                  _ = 4 * n := by ring
              have h1_6 := Nat.pow_lt_pow_left h1 (by decide : 6 ≠ 0)
              calc B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14
                  = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 12) * B.r₂ ^ 2 := by ring
                _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 12) * (16 * D.s_rem ^ 6) :=
                    Nat.mul_lt_mul_of_pos_left hr22_16s6 (by positivity)
                _ = 16 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 6 := by ring
                _ < 16 * (4 * n) ^ 6 := Nat.mul_lt_mul_of_pos_left h1_6 (by decide)
                _ = 65536 * n ^ 6 := by ring
          have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (65536 * 4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * n ^ 6 := by
            have htw6 := Nat.pow_le_pow_left htw2 6
            have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 20 ≠ 0)
            have hq19 := Nat.pow_le_pow_left B.hp_q2 19
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) ?_
            calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20)
                = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20 * (5329 * B.P.p) ^ 19 := by ring
              _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
              _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 14 * ((B.q * B.r₂) ^ 6 * B.q ^ 20) := by ring
              _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 14 * ((4 * B.r₁ ^ 3) ^ 6 * (2 * B.r₂) ^ 20) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw6 h2r2 (by positivity)) (by positivity)
              _ = (4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) *
                    (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14) := by ring
              _ < (4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) * (65536 * n ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left h6 (by positivity)
              _ = (65536 * 4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) := by ring
          exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
        · exact close_sub6 huv1
  · -- Subcase (6): `u ∣ σ(v₁^2)` ⇒ `close_sub6`
    have huv1 : u ∣ σ 1 (D.v₁ ^ 2) := by
      have hcop5 : Nat.Coprime u (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) :=
        ((((hu_p.coprime_iff_not_dvd.mpr huk).mul_right (hu_p.coprime_iff_not_dvd.mpr hur1)).mul_right
          (hu_p.coprime_iff_not_dvd.mpr hus)).mul_right (hu_p.coprime_iff_not_dvd.mpr huw')).mul_right
          (hu_p.coprime_iff_not_dvd.mpr hum2)
      have h1 : u ∣ (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) * σ 1 (D.v₁ ^ 2) := by
        simpa only [show (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) * σ 1 (D.v₁ ^ 2) =
          B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2) by ring] using hu_rest
      exact hcop5.dvd_of_dvd_mul_left h1
    exact close_sub6 huv1

/-- **[Complete Closure of Exit 5 (`r₂ ∣ u^2 + u + 1`, `u ∤ h`) on `|L| = 1`, Non-`S3` — `43/72`]**: -/
theorem c2c_close_len1_exit5_nonS3_37_62 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 62 < n ^ 37 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd hwpos hu_w
  have h2r2_3w2 : 2 * B.r₂ < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have hr2_σw : B.r₂ ∣ σ 1 (D.w_rem ^ 2) := by
    have hw' : u * (D.w_rem / u) = D.w_rem := Nat.mul_div_cancel' hu_w
    have hcop : Nat.Coprime u (D.w_rem / u) := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
      have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw', hz]; ring⟩
      exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
    rw [← hw', mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2), sigma_one_prime_sq_c2c hu_p]
    exact dvd_mul_of_dvd_left hr2_u _
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hE5_s : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 3 * n := by
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (3 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (3 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n := by
    have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 3 * n :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hspos) hE5_s
    calc 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
      _ < 2 * (3 * n) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = 6 * n := by ring
      _ ≤ 9 * n := Nat.mul_le_mul_right n (by decide)
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have mk_S5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2) → B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := fun hS5 ↦ by
    have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
        (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
    calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
        = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
      _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
      _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
      _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
      _ = 4 * n := by ring
      _ ≤ 6 * n := Nat.mul_le_mul_right n (by decide)
  have hnot_tail : ¬ (B.r₁ ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
    simp only [List.tail_cons, List.map_nil, List.prod_nil]
    exact fun h ↦ by have := Nat.le_of_dvd (by decide) h; have := B.hr1_17; omega
  have hnot_tail2 : ¬ (B.r₁ ^ 2 ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
    fun h ↦ hnot_tail (dvd_trans (dvd_pow_self _ (by decide)) h)
  -- Dispatch `r₁ ^ 2` sources: shared helpers handle `S1`, `S2`, `S5_sq`, `S5+S6`!
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS5, hS6⟩ | ⟨hS5, hS7⟩ | ⟨hS6, hS7⟩
  · exact c2c_e5_close_S1 B hE5 hS1
  · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · exact absurd hS4sq hnot_tail2
  · have hr12r2_w : B.r₁ ^ 2 * B.r₂ < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
        ((hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq hr2_σw)) D.hσw_lt
    have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2
          = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (B.r₁ ^ 2 * B.r₂) := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12r2_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
        _ ≤ 6 * n := Nat.mul_le_mul_right n (by decide)
    exact c2c_e5_close_S5sq B h5
  · -- `S6_sq`: `Tw3` → `(a = 21, b = 4)`; `Tw1/Tw2`: split `1p` (u-chase) vs `2p` (`c2c_e5_close_r17`)!
    rcases B.htwin_sharp with ⟨htw1, htw1a⟩ | htw2 | htw3
    · obtain ⟨_, hsp⟩ := c2c_s6_sq_split B.hodd B.P B.hα1 (by have := B.hq73; omega) B.hr1_17 B.hk3
        B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6sq
      rcases hsp with ⟨y₀, hy₀_mem, hr12_y0_dvd, _, h2r12_y0⟩ | ⟨_, _, _, _, _, _, _, _, h2r13⟩
      · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inl ⟨htw1, htw1a⟩)
          (Or.inl ⟨y₀, hy₀_mem, hr12_y0_dvd, by omega⟩)
      · have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
          have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
            calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
                = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * B.r₁ ^ 3) := by ring
              _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (12 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r13 (by positivity)
              _ = 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 12 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (54 * n ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact c2c_e5_close_r17 B hr17
    · obtain ⟨_, hsp⟩ := c2c_s6_sq_split B.hodd B.P B.hα1 (by have := B.hq73; omega) B.hr1_17 B.hk3
        B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6sq
      rcases hsp with ⟨y₀, hy₀_mem, hr12_y0_dvd, _, h2r12_y0⟩ | ⟨_, _, _, _, _, _, _, _, h2r13⟩
      · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inr htw2)
          (Or.inl ⟨y₀, hy₀_mem, hr12_y0_dvd, by omega⟩)
      · have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
          have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
            calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
                = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * B.r₁ ^ 3) := by ring
              _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (12 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r13 (by positivity)
              _ = 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 12 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (54 * n ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact c2c_e5_close_r17 B hr17
    · -- `Tw3` + `S6_sq`: `p^4 * q^4 * r₁^6 * r₂^4 < 36 * n^2` ⇒ `(a = 21, b = 4)`
      have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hS6sq) D.hσs_lt
      have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * B.r₁ ^ 2 := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12_s (by positivity)
          _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
          _ < 2 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 18 * n ^ 2 := by ring
          _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h8 : 8 * B.P.p ^ 6 * B.q ^ 9 < (36 * 27 * 34 ^ 2) * n ^ 2 := by
        have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        calc 8 * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 * (2 * B.q) ^ 3 := by ring
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (2 * B.q) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2')
          _ < B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (3 * B.r₁ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
          _ = (27 * 34 ^ 2) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (27 * 34 ^ 2) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
          _ = (36 * 27 * 34 ^ 2) * n ^ 2 := by ring
      have hfinal : (64 * 5329 ^ 9) * B.P.p ^ 21 < ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left h8 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        calc (64 * 5329 ^ 9) * B.P.p ^ 21 = 64 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 64 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * (8 * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
          _ < 1801 ^ 9 * ((36 * 27 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · -- `S5 + S6`: `c2c_e5_close_r17`
    obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
      (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
      (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
    have hS5' := mk_S5 hS5
    have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
      have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
        calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (2 * B.r₁) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
          _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
          _ < 3 * (6 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (54 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_e5_close_r17 B hr17
  · -- `S5 + S7`: `Tw1/Tw2` → `c2c_len1_exit5_u_chase`; `Tw3` → `(a = 21, b = 4)`
    rcases B.htwin_sharp with ⟨htw1, htw1a⟩ | htw2 | htw3
    · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inl ⟨htw1, htw1a⟩) (Or.inr ⟨hS5, hS7⟩)
    · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inr htw2) (Or.inr ⟨hS5, hS7⟩)
    · have hS5' : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 < 6 * n :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hspos) (mk_S5 hS5)
      have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
        simpa only [show (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 2 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 by ring,
          show (6 * n) ^ 2 = 36 * n ^ 2 by ring] using hsq
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h8 : 8 * B.P.p ^ 6 * B.q ^ 9 < (36 * 27 * 34 ^ 2) * n ^ 2 := by
        have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        calc 8 * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 * (2 * B.q) ^ 3 := by ring
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (2 * B.q) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2')
          _ < B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (3 * B.r₁ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
          _ = (27 * 34 ^ 2) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (27 * 34 ^ 2) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
          _ = (36 * 27 * 34 ^ 2) * n ^ 2 := by ring
      have hfinal : (64 * 5329 ^ 9) * B.P.p ^ 21 < ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left h8 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        calc (64 * 5329 ^ 9) * B.P.p ^ 21 = 64 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 64 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * (8 * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
          _ < 1801 ^ 9 * ((36 * 27 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
      exact rad62_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `S6 + S7`: `c2c_twin_root_s6_s7_split` ⇒ `r₁^4 * r₂^2 < 4 * (p+1)^2` (closes `Tw1`, `Tw2`, AND `Tw3`!)
    obtain ⟨y₀, hy₀_mem, hr1_y0, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
      (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
      (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
    have hy₀_pf := D.hs_pf y₀ hy₀_mem
    have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₀_pf.1
    have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
    have hv0 : D.v₁ ≠ 0 := hvpos.ne'
    have hσv_eq : σ 1 (D.v₁ ^ 2) = ∏ x ∈ D.v₁.primeFactors, (x ^ 2 + x + 1) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hv0), Nat.primeFactors_pow D.v₁ (by decide)]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hle1 : D.v₁.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hv0).mp D.hv_sf x
      have hge1 : 1 ≤ D.v₁.factorization x := (hxp.dvd_iff_one_le_factorization hv0).mp (Nat.dvd_of_mem_primeFactors hx)
      have hf1 : D.v₁.factorization x = 1 := by omega
      rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
      exact sigma_one_prime_sq_c2c hxp
    obtain ⟨v, hv_mem, hr1_v⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p (hσv_eq ▸ hS7)
    have hv_pf := D.hv_pf v hv_mem
    have hv_odd : Odd v := odd_of_mem_m_primeFactors_oc B.hodd B.P hv_pf.1
    have hv_le : v ≤ D.v₁ := Nat.le_of_dvd hvpos (Nat.dvd_of_mem_primeFactors hv_mem)
    have hy₀_ne_v : y₀ ≠ v := fun h ↦ hy₀_pf.2.2.2.2 (h ▸ hv_pf.2.2)
    have hr14r22 : B.r₁ ^ 4 * B.r₂ ^ 2 < 4 * (B.P.p + 1) ^ 2 := by
      rcases c2c_twin_root_s6_s7_split B.hr₁_p hy₀_odd hv_odd hy₀_ne_v hr1_y0 hr1_v with hlt_y | hlt_v
      · have hr1_2s : B.r₁ < 2 * D.s_rem := lt_of_lt_of_le hlt_y (Nat.mul_le_mul_left 2 hy₀_le)
        have hr1_2v2 : B.r₁ < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2)) hS7) (B.sigma_v1_lt hM D)
        have hr12r2 : B.r₁ ^ 2 * B.r₂ < 2 * (B.P.p + 1) := by
          calc B.r₁ ^ 2 * B.r₂ = (B.r₁ * B.r₁) * B.r₂ := by ring
            _ < ((2 * D.s_rem) * (2 * D.v₁ ^ 2)) * B.r₂ :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hr1_2s hr1_2v2) hr2pos
            _ = 2 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) := by ring
            _ ≤ 2 * (B.P.p + 1) := Nat.mul_le_mul_left 2 hh_le
        have hsq := Nat.pow_lt_pow_left hr12r2 (by decide : 2 ≠ 0)
        simpa only [show (B.r₁ ^ 2 * B.r₂) ^ 2 = B.r₁ ^ 4 * B.r₂ ^ 2 by ring,
          show (2 * (B.P.p + 1)) ^ 2 = 4 * (B.P.p + 1) ^ 2 by ring] using hsq
      · have hr1_2v : B.r₁ < 2 * D.v₁ := lt_of_lt_of_le hlt_v (Nat.mul_le_mul_left 2 hv_le)
        have hr14_v4 : B.r₁ ^ 4 < 16 * D.v₁ ^ 4 := by
          have h4 := Nat.pow_lt_pow_left hr1_2v (by decide : 4 ≠ 0)
          simpa only [show (2 * D.v₁) ^ 4 = 16 * D.v₁ ^ 4 by ring] using h4
        have hsq := Nat.pow_le_pow_left hh_le 2
        have hmul : 34 * (B.r₁ ^ 4 * B.r₂ ^ 2) < 34 * (4 * (B.P.p + 1) ^ 2) := by
          calc 34 * (B.r₁ ^ 4 * B.r₂ ^ 2) = 2 * (17 * (B.r₁ ^ 4 * B.r₂ ^ 2)) := by ring
            _ ≤ 2 * (B.r₁ * (B.r₁ ^ 4 * B.r₂ ^ 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ B.hr1_17)
            _ = B.r₂ ^ 2 * ((2 * B.r₁) * B.r₁ ^ 4) := by ring
            _ < B.r₂ ^ 2 * ((3 * D.s_rem ^ 2) * (16 * D.v₁ ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1_3s hr14_v4) (by positivity)
            _ = 12 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 12 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 12 hsq
            _ ≤ 136 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 34 * (4 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    have hq2r22 : B.q ^ 2 * B.r₂ ^ 2 < 9 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h2q_3r12 (by decide : 2 ≠ 0)
      have hmul : 4 * (B.q ^ 2 * B.r₂ ^ 2) < 4 * (9 * (B.P.p + 1) ^ 2) := by
        calc 4 * (B.q ^ 2 * B.r₂ ^ 2) = B.r₂ ^ 2 * (2 * B.q) ^ 2 := by ring
          _ < B.r₂ ^ 2 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 9 * (B.r₁ ^ 4 * B.r₂ ^ 2) := by ring
          _ < 9 * (4 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hr14r22 (by decide)
          _ = 4 * (9 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    rcases B.htwin with htw1 | htw2 | htw3
    · -- `Tw1`: `p^9 < C * p^8` ⇒ `p ≤ 10^11`
      have hp9 : (5329 ^ 9 * 224 ^ 8) * B.P.p ^ 9 < ((81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8) * B.P.p ^ 8 := by
        have h4 := Nat.pow_lt_pow_left hq2r22 (by decide : 4 ≠ 0)
        have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        have h8 := Nat.pow_le_pow_left B.hp1_le 8
        calc (5329 ^ 9 * 224 ^ 8) * B.P.p ^ 9 = 224 ^ 8 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 224 ^ 8 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * 224 ^ 8 * B.q ^ 8 * (B.q ^ 5) ^ 2 := by ring
          _ < 1801 ^ 9 * 224 ^ 8 * B.q ^ 8 * (2187 * B.r₂ ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
          _ = 2187 ^ 2 * 1801 ^ 9 * 224 ^ 8 * (B.q ^ 2 * B.r₂ ^ 2) ^ 4 := by ring
          _ < 2187 ^ 2 * 1801 ^ 9 * 224 ^ 8 * (9 * (B.P.p + 1) ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (81 * 2187) ^ 2 * 1801 ^ 9 * (224 * (B.P.p + 1)) ^ 8 := by ring
          _ ≤ (81 * 2187) ^ 2 * 1801 ^ 9 * (225 * B.P.p) ^ 8 := Nat.mul_le_mul_left _ h8
          _ = ((81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8) * B.P.p ^ 8 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 9 * 224 ^ 8) * B.P.p < (81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 8) ?_
          simpa only [show B.P.p * B.P.p ^ 8 = B.P.p ^ 9 by ring, mul_assoc] using hp9
        have hcoef : (81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8 ≤ (5329 ^ 9 * 224 ^ 8) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `Tw2`: `p^7 < C * p^6` ⇒ `p ≤ 10^11`
      have hq4r10 : B.q ^ 4 * B.r₂ ^ 10 < (64 * 256) * (B.P.p + 1) ^ 6 := by
        have h3 := Nat.pow_lt_pow_left hr14r22 (by decide : 3 ≠ 0)
        have htw4 := Nat.pow_le_pow_left htw2 4
        refine Nat.lt_of_mul_lt_mul_left (a := B.r₁ ^ 12) ?_
        calc B.r₁ ^ 12 * (B.q ^ 4 * B.r₂ ^ 10) = B.r₁ ^ 12 * B.r₂ ^ 6 * (B.q * B.r₂) ^ 4 := by ring
          _ ≤ B.r₁ ^ 12 * B.r₂ ^ 6 * (4 * B.r₁ ^ 3) ^ 4 := Nat.mul_le_mul_left _ htw4
          _ = 256 * B.r₁ ^ 12 * (B.r₁ ^ 4 * B.r₂ ^ 2) ^ 3 := by ring
          _ < 256 * B.r₁ ^ 12 * (4 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = B.r₁ ^ 12 * ((64 * 256) * (B.P.p + 1) ^ 6) := by ring
      have hp7 : (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 < (64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6) * B.P.p ^ 6 := by
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr5 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 5 ≠ 0)
        have h6 := Nat.pow_le_pow_left B.hp1_le 6
        calc (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 = 224 ^ 6 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 5) := by ring
          _ < 224 ^ 6 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 5) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr5 (by positivity)) (by decide)
          _ = 1801 ^ 2 * 7204 ^ 5 * 224 ^ 6 * (B.q ^ 4 * B.r₂ ^ 10) := by ring
          _ < 1801 ^ 2 * 7204 ^ 5 * 224 ^ 6 * ((64 * 256) * (B.P.p + 1) ^ 6) := Nat.mul_lt_mul_of_pos_left hq4r10 (by positivity)
          _ = 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * (224 * (B.P.p + 1)) ^ 6 := by ring
          _ ≤ 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * (225 * B.P.p) ^ 6 := Nat.mul_le_mul_left _ h6
          _ = (64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 7 * 224 ^ 6) * B.P.p < 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6 ≤ (5329 ^ 7 * 224 ^ 6) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `Tw3`: `p^5 < C * p^4` ⇒ `p ≤ 10^11` (`p*q ≤ 34*r₂^2` + `q^2*r₂^2 < 9*(p+1)^2` ⇒ `p*q^3 < 306*(p+1)^2`)
      have hp5 : (5329 ^ 3 * 224 ^ 4) * B.P.p ^ 5 < ((9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4) * B.P.p ^ 4 := by
        have h2 := Nat.pow_lt_pow_left hq2r22 (by decide : 2 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        have hq3 := Nat.pow_le_pow_left B.hp_q2 3
        have h4 := Nat.pow_le_pow_left B.hp1_le 4
        calc (5329 ^ 3 * 224 ^ 4) * B.P.p ^ 5 = 224 ^ 4 * B.P.p ^ 2 * (5329 * B.P.p) ^ 3 := by ring
          _ ≤ 224 ^ 4 * B.P.p ^ 2 * (1801 * B.q ^ 2) ^ 3 := Nat.mul_le_mul_left _ hq3
          _ = 1801 ^ 3 * 224 ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 := by ring
          _ ≤ 1801 ^ 3 * 224 ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 34 ^ 2 * 1801 ^ 3 * 224 ^ 4 * (B.q ^ 2 * B.r₂ ^ 2) ^ 2 := by ring
          _ < 34 ^ 2 * 1801 ^ 3 * 224 ^ 4 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (9 * 34) ^ 2 * 1801 ^ 3 * (224 * (B.P.p + 1)) ^ 4 := by ring
          _ ≤ (9 * 34) ^ 2 * 1801 ^ 3 * (225 * B.P.p) ^ 4 := Nat.mul_le_mul_left _ h4
          _ = ((9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4) * B.P.p ^ 4 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 3 * 224 ^ 4) * B.P.p < (9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 4) ?_
          simpa only [show B.P.p * B.P.p ^ 4 = B.P.p ^ 5 by ring, mul_assoc] using hp5
        have hcoef : (9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4 ≤ (5329 ^ 3 * 224 ^ 4) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad62_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- Legacy `49/82` wrapper for Exit 5 on `|L| = 1`, Non-`S3`. -/
theorem c2c_close_len1_exit5_nonS3_43_72 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_rad62_c2c B.hperf.2
    (c2c_close_len1_exit5_nonS3_37_62 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u hnotS3)

theorem c2c_close_len1_exit5_nonS3_49_82 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2
    (c2c_close_len1_exit5_nonS3_43_72 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u hnotS3)

/-! ### Master Core Reduction Theorem (`odd_perfect_case_C2_C_reduce_to_tight_37_62`) -/

/-- **[Tight Residual Case of Inner `C2-C`]**:
The exact remaining case after `odd_perfect_case_C2_C_reduce_to_tight_49_82` unconditionally closes
`P.p ≤ 223`, Exits 1/2/3/6/7a/7b, all chains of length `|L| ≥ 3`, and all non-`S3` sources on
`|L| ∈ {1, 2}` under Exits 4 & 5:
- `224 ≤ P.p`, `17 ≤ r₁`, `73 ≤ q`, `¬ (q ∣ P.s * P.v ^ 2)`, `¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)`,
- **`r₁ ∣ r₂ ^ 2 + r₂ + 1`** (`S3`),
- a maximal `Φ₃`-chain `L` rooted at `r₂` of length `|L| = 1` (`L = [r₂]`) or `|L| = 2`
  (`L = [r₂, t]` with `r₂ ∣ t ^ 2 + t + 1`),
- and an exit prime `u ∈ P.m.primeFactors` (`P.m.factorization u = 1`,
  `L.getLast hM.hne ∣ u ^ 2 + u + 1`) satisfying Exit 4 (`u = r₁`) or Exit 5
  (`u ≠ q ∧ u ≠ r₁ ∧ u ∉ L ∧ ¬ (u ∣ P.s * P.v ^ 2)`). -/
structure C2CTightResidual {n : ℕ} (P : OddPerfectParams n) (q r₁ r₂ : ℕ) : Prop where
  hp224 : 224 ≤ P.p
  hr1_17 : 17 ≤ r₁
  hq73 : 73 ≤ q
  hq_nh : ¬ (q ∣ P.s * P.v ^ 2)
  hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)
  hr₁_dvd_r₂ : r₁ ∣ r₂ ^ 2 + r₂ + 1
  hexit : ∃ (L : List ℕ) (hM : IsMaximalPhi3Chain P r₂ L),
    (L = [r₂] ∨ ∃ t, L = [r₂, t] ∧ r₂ ∣ t ^ 2 + t + 1) ∧
    ∃ u ∈ P.m.primeFactors, P.m.factorization u = 1 ∧
      L.getLast hM.hne ∣ u ^ 2 + u + 1 ∧
      (u = r₁ ∨ (u ≠ q ∧ u ≠ r₁ ∧ u ∉ L ∧ ¬ (u ∣ P.s * P.v ^ 2)))

/-- **[Master Core Reduction Theorem for Inner Case `C2-C` (`55/92`, Zero `10^17`)]**:
Under the `C2-C` hypotheses (`P.α = 1`, `e_q = e_{r₁} = e_{r₂} = 1`, `P.p ∣ σ 1 (q ^ (2 * e_q))`,
`q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1`, `r₁ < r₂`, `r₂ ∣ h`, `¬ (r₁ ∣ h)`), unconditionally proves
that EITHER `(radical n) ^ 82 < n ^ 49` ALREADY holds, OR we lie in `C2CTightResidual P q r₁ r₂`
(`S3` + `|L| ∈ {1, 2}` + Exit 4 or Exit 5). -/
theorem odd_perfect_case_C2_C_reduce_to_tight_37_62
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 62 < n ^ 37 ∨ C2CTightResidual P q r₁ r₂ := by
  by_cases hp_small : P.p ≤ 223
  · exact Or.inl (rad62_of_small_p_223 hodd hperf P hα1 hp_small)
  have hp224 : 224 ≤ P.p := by omega
  obtain ⟨B, hBP, hBq, hBr1, hBr2⟩ := mkC2CBase hodd hperf P hα1 hp224 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h
  have hr2_ne3 : B.r₂ ≠ 3 := by have := B.hr2_19; omega
  obtain ⟨L, hM⟩ := exists_maximal_phi3Chain_c2c B.P B.hr₂_mem hr2_ne3 B.hf₂1 B.hr₂_h B.hr₂_sq_nh
  obtain ⟨D⟩ := exists_c2c_chain_decomp B.hodd B.hperf B.P B.hα1 B.hq_mem B.hr₁_mem B.he1 B.hf₁1
    B.hr₁_neq B.hk_eq B.hq_nh B.hr₁_nh hM
  -- Step 1: Close all `|L| ≥ 3` unconditionally across ALL exits!
  have hsplit : (L = [B.r₂] ∨ ∃ t, L = [B.r₂, t] ∧ B.r₂ ∣ t ^ 2 + t + 1) ∨
      ∃ y₁ y₂ rest, L = B.r₂ :: y₁ :: y₂ :: rest := by
    rcases maximal_chain_length_split hM with hL1 | ⟨t, hL2, hr2_t⟩ | ⟨y₁, y₂, rest, hL3, _, _, _⟩
    · exact Or.inl (Or.inl hL1)
    · exact Or.inl (Or.inr ⟨t, hL2, hr2_t⟩)
    · exact Or.inr ⟨y₁, y₂, rest, hL3⟩
  rcases hsplit with hL12 | ⟨y₁, y₂, rest, hL3⟩
  swap
  · subst hL3
    exact Or.inl (c2c_close_len_ge3_37_62 B hM D)
  -- Now `L = [B.r₂]` or `L = [B.r₂, t]`! Extract exit prime `u` of `y := L.getLast hM.hne`.
  have hy_val := hM.hval _ (List.getLast_mem hM.hne)
  obtain ⟨u, hu_mem, hu_ney, hy_σu⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_c2c B.P B.hα1 hy_val.1 hy_val.2.2.2.1 hy_val.2.2.2.2
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_e_ge1 : 1 ≤ B.P.m.factorization u :=
    (hu_p.dvd_iff_one_le_factorization (m_pos_oc B.P).ne').mp (Nat.dvd_of_mem_primeFactors hu_mem)
  -- Exit 1 (`2 ≤ e_u`)
  by_cases hu_e2 : 2 ≤ B.P.m.factorization u
  · exact Or.inl (c2c_close_exit1_of_K4_37_62 B hM D
      (uniform_fiftyfour_lt_K_pow4_c2c B.hodd B.hperf B.P hu_mem hu_e2 hy_σu))
  have hu_e1 : B.P.m.factorization u = 1 := by omega
  have hy_u : L.getLast hM.hne ∣ u ^ 2 + u + 1 := by
    rwa [hu_e1, mul_one, sigma_one_prime_sq_c2c hu_p] at hy_σu
  -- Exit 2 (`u = q`)
  by_cases hu_q : u = B.q
  · exact Or.inl (c2c_close_exit2_37_62 B hM D (hu_q ▸ hy_u))
  -- Exit 3 (`u = 3`)
  by_cases hu_3 : u = 3
  · exact Or.inl (c2c_close_exit3_37_62 B hM D (hu_3 ▸ hy_u))
  -- Exit 6 (`u ^ 2 ∣ h`): `EXFALSO`
  by_cases hu_sq_h : u ^ 2 ∣ B.P.s * B.P.v ^ 2
  · exfalso
    have h361 : 361 * B.P.p < 508 * B.r₂ ^ 2 := by
      have h1 : 5329 * (361 * B.P.p) < 5329 * (508 * B.r₂ ^ 2) := by
        calc 5329 * (361 * B.P.p) = 361 * (5329 * B.P.p) := by ring
          _ < 361 * (7204 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left B.hp_r22 (by decide)
          _ = (361 * 7204) * B.r₂ ^ 2 := by ring
          _ ≤ (5329 * 508) * B.r₂ ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = 5329 * (508 * B.r₂ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    exact c2c_exit6_exfalso B.hodd B.P B.hα1 (by have := B.hp224; omega) h361 hM hu_mem hu_3 hy_u hu_sq_h
  -- Exit 7a / 7b (`u ∣ h` ⇒ `u ∈ L` by maximality)
  by_cases hu_h : u ∣ B.P.s * B.P.v ^ 2
  · have hu_in_L : u ∈ L := hM.hmax u hu_mem hu_3 hu_e1 hu_h hu_sq_h hy_u
    rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
    · simp only [List.mem_singleton] at hu_in_L
      exact absurd hu_in_L hu_ney
    · rcases List.mem_cons.mp hu_in_L with rfl | hu_t
      · exact Or.inl (c2c_close_exit7b_len2_37_62 B hM D hr2_t hy_u)
      · simp only [List.mem_singleton] at hu_t
        exact absurd hu_t hu_ney
  -- Now `¬ (u ∣ h)` (hence `u ∉ L`). Check `S3` (`r₁ ∣ r₂^2 + r₂ + 1`)!
  have hu_notin_L : u ∉ L := fun h ↦ hu_h (hM.hval u h).2.2.2.1
  by_cases hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1
  · rw [← hBP, ← hBq, ← hBr1, ← hBr2]
    refine Or.inr ⟨B.hp224, B.hr1_17, B.hq73, B.hq_nh, B.hr₂_sq_nh, hS3, L, hM, hL12, u, hu_mem, hu_e1, hy_u, ?_⟩
    by_cases hu_r1 : u = B.r₁
    · exact Or.inl hu_r1
    · exact Or.inr ⟨hu_q, hu_r1, hu_notin_L, hu_h⟩
  · -- Non-`S3`: dispatch Exit 4 (`u = r₁`) vs Exit 5 (`u ≠ r₁`)!
    by_cases hu_r1 : u = B.r₁
    · rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
      · exact Or.inl (c2c_close_len1_exit4_nonS3_37_62 B hM D (hu_r1 ▸ hy_u) hS3)
      · exact Or.inl (c2c_close_len2_exit4_nonS3_37_62 B hM D hr2_t (hu_r1 ▸ hy_u) hS3)
    · rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
      · exact Or.inl (c2c_close_len1_exit5_nonS3_37_62 B hM D hu_mem hu_e1 hu_q hu_r1 hu_h hy_u hS3)
      · exact Or.inl (c2c_close_len2_exit5_nonS3_37_62 B hM D hr2_t hu_mem hu_e1 hu_q hu_r1 hu_h hy_u hS3)

/-- Legacy `49/82` wrapper for `odd_perfect_case_C2_C_reduce_to_tight`. -/
theorem odd_perfect_case_C2_C_reduce_to_tight_43_72
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 72 < n ^ 43 ∨ C2CTightResidual P q r₁ r₂ :=
  (odd_perfect_case_C2_C_reduce_to_tight_37_62 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h).imp_left
    (rad72_of_rad62_c2c hperf.2)

theorem odd_perfect_case_C2_C_reduce_to_tight_49_82
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 82 < n ^ 49 ∨ C2CTightResidual P q r₁ r₂ :=
  (odd_perfect_case_C2_C_reduce_to_tight_43_72 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h).imp_left
    (rad82_of_rad72_c2c hperf.2)

/-! ### Backwards-Compatible `55/92` Public Wrappers (Zero Signature Change) -/

theorem c2c_tw3_len_ge2_close {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L) (hlen2 : 2 ≤ L.length)
    (htw3 : B.P.p * B.q ≤ 34 * B.r₂ ^ 2) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_tw3_len_ge2_close_49_82 B hM hlen2 htw3)

theorem c2c_tw1_len_ge3_close {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw1 : B.q ^ 5 < 2187 * B.r₂ ^ 4) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_tw1_len_ge3_close_49_82 B hM D htw1)

theorem c2c_close_exit1_of_K4 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit1_of_K4_49_82 B hM D hK4)

theorem c2c_close_exit3 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_3 : L.getLast hM.hne ∣ 3 ^ 2 + 3 + 1) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit3_49_82 B hM D hlast_3)

theorem c2c_close_exit2 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_q : L.getLast hM.hne ∣ B.q ^ 2 + B.q + 1) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit2_49_82 B hM D hlast_q)

theorem c2c_close_len_ge3 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len_ge3_49_82 B hM D)

theorem c2c_close_exit7b_len2 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit7b_len2_49_82 B hM D hr2_t ht_r2)

theorem c2c_close_len1_exit4_nonS3 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len1_exit4_nonS3_49_82 B hM D hr2_r1 hnotS3)

theorem c2c_close_len2_exit4_nonS3 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len2_exit4_nonS3_49_82 B hM D hr2_t ht_r1 hnotS3)

theorem c2c_close_len2_exit5_nonS3 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2
    (c2c_close_len2_exit5_nonS3_49_82 B hM D hr2_t hu_mem hu_e1 hu_neq hu_ner1 hu_nh ht_u hnotS3)

theorem c2c_close_len1_exit5_nonS3 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2
    (c2c_close_len1_exit5_nonS3_49_82 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u hnotS3)

theorem odd_perfect_case_C2_C_reduce_to_tight
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 92 < n ^ 55 ∨ C2CTightResidual P q r₁ r₂ :=
  (odd_perfect_case_C2_C_reduce_to_tight_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h).imp_left
    (rad92_of_rad82_c2c hperf.2)

end Strategy.Proofs
